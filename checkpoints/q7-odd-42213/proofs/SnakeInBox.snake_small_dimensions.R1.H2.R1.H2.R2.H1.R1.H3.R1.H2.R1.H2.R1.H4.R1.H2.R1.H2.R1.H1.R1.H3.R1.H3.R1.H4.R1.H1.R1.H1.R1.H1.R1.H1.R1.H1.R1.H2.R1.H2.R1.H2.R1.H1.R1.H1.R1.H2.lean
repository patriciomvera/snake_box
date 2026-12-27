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
private def s2711343 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080971828) (lf 57349) (lf 57349)) (lf 828755251310133384) (lf 12175328519692063703106) (lf 62129856897103)) (node (node (lf 92919001325701) (lf 15772221512) (lf 92919001325701) (lf 92919001325701)) (lf 97318524493969) (lf 132506252353743) (lf 68727664771132)) (node (lf 47830433718279) (lf 1116994424628740248) (lf 68725987057755) (lf 3260715)) (node (lf 88521223381137) (lf 1728707) (lf 6913040483) (lf 138548129792016))) (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 7315628109) (lf 62129856946225)) (node (node (lf 918828892453707908) (lf 131956428636256) (lf 918828892453707908) (lf 918828892453707908)) (lf 12148170899) (lf 6107619411) (lf 140754267521214)) (node (lf 819738705199775878) (lf 4094124085) (lf 139103053766813) (lf 3227975)) (node (lf 1351717) (lf 15369543813) (lf 129757741613220) (lf 131951596797976))) (node (node (node (lf 2617319431) (lf 125356540198966) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 7449731143) (lf 1007667)) (node (node (lf 7674638247921714299016) (lf 16643981419) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366241173668) (lf 52232641470535) (lf 3187075)) (node (lf 101165808427158) (lf 139100906021021) (lf 6510338135) (lf 3318163)) (node (lf 8412490009117514285188) (lf 113812943986823) (lf 893035) (lf 15771861020))) (node (node (node (lf 13745036271623) (lf 15436636262) (lf 13745036271623) (lf 13745036271623)) (lf 11879702671) (lf 44535523123217) (lf 2039992)) (node (lf 29138736029715) (lf 855785096552530070) (lf 1794139) (lf 3227925)) (node (lf 121506840682651) (lf 12819292335) (lf 6510329936) (lf 9663963152)) (node (lf 6715398561535624495238) (lf 40136872591368) (lf 110016382146554406048989228) (lf 14362001443)))) (node (node (node (node (lf 9518817198302440767492) (lf 13423149128) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 1695939) (lf 16175194343)) (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 132503030800529) (lf 132505178579145) (lf 141304224522429)) (node (lf 47832446984211) (lf 4228358203) (lf 53332555702301) (lf 3211569)) (node (lf 88521156264080) (lf 42336097181701) (lf 59930162520101) (lf 11275534360))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 15906513101) (lf 62129789829168)) (node (node (lf 9961593105863934074886) (lf 15301697636) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 6863008549520194945170) (lf 1794259) (lf 17249050873)) (node (lf 963870385950048390) (lf 68723570860061) (lf 139103322218701) (lf 3195211)) (node (lf 10773348923200854310916) (lf 56630151028807) (lf 60480052543558) (lf 10940022812))) (node (node (node (lf 4764917767) (lf 131953610063926) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488437388) (lf 16040730831) (lf 67076786634802)) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 34638307581975) (lf 51682885648406) (lf 3260675)) (node (lf 3959660571) (lf 139100905906333) (lf 123710025195735) (lf 3342701)) (node (lf 56628540137479) (lf 127008023109831) (lf 1941739) (lf 1376291))) (node (node (node (lf 40133852274697) (lf 1925315) (lf 40133852274697) (lf 40133852274697)) (lf 16040583343) (lf 62127843418185) (lf 13946297033705294348346)) (node (lf 29138736029701) (lf 101717107974313) (lf 6241869851) (lf 3178789)) (node (lf 846764701413228684) (lf 4161241136) (lf 123710025113761) (lf 100065222246416)) (node (lf 97318121824421) (lf 110514274869385) (lf 132507057823949) (lf 15301640227)))) (node (node (node (node (lf 1597573) (lf 15436415078) (lf 1597573) (lf 1597573)) (lf 876603) (lf 1925339) (lf 16175194287)) (node (node (lf 7379454317793297612932) (lf 15772336214) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1466419) (lf 132505178579089) (lf 1153060609606779068)) (node (lf 47832446984199) (lf 12819341499) (lf 12839492374438441861148) (lf 3350935)) (node (lf 303139) (lf 13758963909) (lf 55531914428452) (lf 13087473688))) (node (node (node (lf 13221568645) (lf 131953475846196) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 13758931085) (lf 1153054011731837136)) (node (node (lf 1187857) (lf 138553766936676) (lf 1187857) (lf 1187857)) (lf 32988906012708) (lf 14698569875) (lf 17249018081)) (node (lf 1677901844) (lf 4094009373) (lf 14832738461) (lf 3342667)) (node (lf 99517145063557) (lf 56630687948871) (lf 127008828350631) (lf 10469531676))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (lf 3288719375) (lf 13893165199) (lf 1859795)) (node (lf 3025491222364862709779) (lf 34088551759894) (lf 122609976631447) (lf 3178761)) (node (lf 119857237680274) (lf 1564735) (lf 15101321423) (lf 3309935)) (node (lf 96218610196615) (lf 8486430125394151096454) (lf 1941613) (lf 12214255651))) (node (node (node (lf 92918464454791) (lf 16644595832) (lf 92918464454791) (lf 92918464454791)) (lf 3288719377) (lf 62128917192777) (lf 2056411)) (node (lf 1237015) (lf 136901614297257) (lf 14832853203) (lf 3326245)) (node (lf 990895282853224588) (lf 491568) (lf 141302345474209) (lf 117657408552976)) (node (lf 97318121824393) (lf 110514207752328) (lf 132507057627309) (lf 1925155)))) (node (node (node (node (lf 1335443) (lf 16644374648) (lf 1335443) (lf 1335443)) (lf 1532077) (lf 6241787981) (lf 16040714415)) (node (node (lf 95117487743109) (lf 125359358771296) (lf 95117487743109) (lf 95117487743109)) (lf 3959873587) (lf 132506252353681) (lf 17248936159)) (node (lf 118207768879239) (lf 12819325083) (lf 139103322218715) (lf 3260741)) (node (lf 1351843) (lf 13490495621) (lf 129757741859012) (lf 125354526933016))) (node (node (node (lf 882795696314450053) (lf 13087719478) (lf 882795696314450053) (lf 882795696314450053)) (lf 11879686285) (lf 5436465223) (lf 1153054011731607728)) (node (node (lf 360297316978098184) (lf 136354877866086) (lf 360297316978098184) (lf 360297316978098184)) (lf 101716973740197) (lf 1720516) (lf 141304224686305)) (node (lf 88520954929289) (lf 68723570810909) (lf 1826911) (lf 3195229)) (node (lf 125906229502117) (lf 98531217785703672605851654) (lf 127008761233574) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 15033983072) (lf 11208417415) (lf 11208417415)) (lf 7449468967) (lf 8781650092566125265038) (lf 2039929)) (node (lf 12013756563) (lf 101717107859607) (lf 122060220809366) (lf 3211535)) (node (lf 1286173) (lf 516151) (lf 1843297) (lf 3219847)) (node (lf 127004935774343) (lf 40136939708425) (lf 68727060930637) (lf 1335363))) (node (node (node (lf 110512261111943) (lf 123158724870216) (lf 110512261111943) (lf 110512261111943)) (lf 7583703085) (lf 101553901283135817486237712) (lf 68727732019293)) (node (lf 1677910023) (lf 136901614280857) (lf 14698569883) (lf 3326247)) (node (lf 51678791516174) (lf 680003) (lf 9445746397716005126304) (lf 9664552976)) (node (lf 101716705222793) (lf 876621) (lf 8855504637150434525356) (lf 16107462768))))) (node (node (node (node (node (lf 155653) (lf 12215189558) (lf 155653) (lf 155653)) (lf 828759099802173576) (lf 1695949) (lf 62129856897071)) (node (node (lf 110511187370117) (lf 131954818023496) (lf 110511187370117) (lf 110511187370117)) (lf 132503030849705) (lf 123709085573265) (lf 68726725247036)) (node (lf 47832447000599) (lf 1116994424628641944) (lf 53332555816989) (lf 3309867)) (node (lf 123705863938201) (lf 1859779) (lf 15504023779) (lf 85772107743256))) (node (node (node (lf 2483101701) (lf 109963242962996) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 3984911095072614285324) (lf 62129856716849)) (node (node (lf 1171471) (lf 136354475212896) (lf 1171471) (lf 1171471)) (lf 12550856883) (lf 5839151123) (lf 140754267390142)) (node (lf 963853893275631750) (lf 4094124061) (lf 15101305037) (lf 3293511)) (node (lf 55528894341157) (lf 8412634141899923931268) (lf 1892455) (lf 136349643374616))) (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 7449862223) (lf 811091)) (node (node (lf 7674638256168252850316) (lf 16644923512) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103366442524836) (lf 52232641470487) (lf 3195139)) (node (lf 101165338640520) (lf 103915996946589) (lf 6510338127) (lf 3178861)) (node (lf 8412526040113556504708) (lf 127008023060679) (lf 909419) (lf 131951865233436))) (node (node (node (lf 40133852209159) (lf 876611) (lf 40133852209159) (lf 40133852209159)) (lf 16040468655) (lf 62128917192783) (lf 2056315)) (node (lf 29139004465171) (lf 828762948696850582) (lf 6376104027) (lf 3277077)) (node (lf 121506572230797) (lf 105015844192430) (lf 6510313552) (lf 10939924496)) (node (lf 8486322024707362447522) (lf 43985364631560) (lf 110016824881924623630434348) (lf 14362632278)))) (node (node (node (node (lf 1106053) (lf 14362673238) (lf 1106053) (lf 1106053)) (lf 876589) (lf 1794255) (lf 132507192058063)) (node (node (lf 110512261177481) (lf 125358687682646) (lf 110512261177481) (lf 110512261177481)) (lf 797232803100295312) (lf 114912724066449) (lf 139104127525053)) (node (lf 3691175943) (lf 4094124083) (lf 68725987057693) (lf 3244337)) (node (lf 123156108116120) (lf 55530236715013) (lf 59930162274341) (lf 98966247473176))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 3288702989) (lf 14027432077) (lf 62129789599792)) (node (node (lf 113809185431687) (lf 15772450916) (lf 113809185431687) (lf 113809185431687)) (lf 1482805) (lf 1728659) (lf 17249050865)) (node (lf 1253401) (lf 4094074925) (lf 123709890863261) (lf 3244363)) (node (lf 99517413531813) (lf 56630687899719) (lf 60480052543526) (lf 11275567132))) (node (node (node (lf 4765048839) (lf 136351656640566) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 14027448463) (lf 2056419)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 34088551858214) (lf 47834259308566) (lf 3293443)) (node (lf 6107144219) (lf 851282596235411612) (lf 15101321435) (lf 3211631)) (node (lf 10846928735012479320070) (lf 118211393151111) (lf 1958123) (lf 1376419))) (node (node (node (lf 9739988966106397196292) (lf 16107044931) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040452239) (lf 44535388905489) (lf 2072827)) (node (lf 29139004465157) (lf 101717107974297) (lf 6376087579) (lf 3195173)) (node (lf 990879889489084556) (lf 507964) (lf 141302345490593) (lf 9664225296)) (node (lf 101716168335525) (lf 114362699792580) (lf 132507057823917) (lf 15302156388)))) (node (node (node (node (lf 1204359) (lf 1376363) (lf 1204359) (lf 1204359)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 132507191861423)) (node (node (lf 15944059559941) (lf 131955757547606) (lf 15944059559941) (lf 15944059559941)) (lf 3691421747) (lf 132506252353737) (lf 1139548160517701820)) (node (lf 100615582834835) (lf 12685107379) (lf 12839492372788972978204) (lf 3178821)) (node (lf 319523) (lf 125907840344261) (lf 59380406452260) (lf 109961363914776))) (node (node (node (lf 11074117765) (lf 136351522422836) (lf 11074117765) (lf 11074117765)) (lf 7315365933) (lf 15906611405) (lf 1153054011731837104)) (node (node (lf 26939175854089) (lf 15435915366) (lf 26939175854089) (lf 26939175854089)) (lf 32988906012692) (lf 14832787653) (lf 17248952545)) (node (lf 13745371906056) (lf 8389107757) (lf 16980353181) (lf 3178833)) (node (lf 125906229469349) (lf 47834057990151) (lf 131407143297191) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 16040845519) (lf 1859763)) (node (lf 10403111059) (lf 101717107957927) (lf 118211661586583) (lf 3211529)) (node (lf 119859250954395) (lf 4228341815) (lf 14967070935) (lf 3342703)) (node (lf 127005338443943) (lf 8486466157489704943750) (lf 68727060930661) (lf 12215148598))) (node (node (node (lf 110510650499207) (lf 16912449603) (lf 110510650499207) (lf 110510650499207)) (lf 7583703087) (lf 53331750363153) (lf 2056379)) (node (lf 1677910035) (lf 136901614297241) (lf 16846135515) (lf 3211559)) (node (lf 4228046863) (lf 1597507) (lf 1153045214564942032) (lf 123154966773776)) (node (lf 101716168335497) (lf 114362699792520) (lf 139104127590605) (lf 1335403)))) (node (node (node (node (lf 1597587) (lf 16912810108) (lf 1597587) (lf 1597587)) (lf 1925293) (lf 7315529805) (lf 8855513644349823500462)) (node (node (lf 95118293082253) (lf 126458870415456) (lf 95118293082253) (lf 95118293082253)) (lf 3691405331) (lf 8855446076609906966728) (lf 17248936127)) (node (lf 118209782161559) (lf 12550824091) (lf 123709890977949) (lf 3293509)) (node (lf 1368227) (lf 125907571875973) (lf 129757741858980) (lf 126454038577176))) (node (node (node (lf 1105927) (lf 109963377180726) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 6376005711) (lf 1153054011597390000)) (node (node (lf 360314359609671688) (lf 138553901154406) (lf 360314359609671688) (lf 360314359609671688)) (lf 846777897163571364) (lf 14765670596) (lf 141303956250849)) (node (lf 101715631349911) (lf 95509714816837451367415836) (lf 53332690034775) (lf 3244381)) (node (lf 125905692565637) (lf 98531217821735768159698950) (lf 130857387475110) (lf 125354795368476))) (node (node (node (lf 13355901063) (lf 15301640259) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 1712209) (lf 2097401)) (node (lf 14161240211) (lf 100617327796375) (lf 118211594469526) (lf 3293455)) (node (lf 51131384569877) (lf 516143) (lf 53332690051153) (lf 3277179)) (node (lf 127005875364007) (lf 44535120453641) (lf 68727060930605) (lf 1597603))) (node (node (node (lf 84122371432581) (lf 125357748158536) (lf 84122371432581) (lf 84122371432581)) (lf 62125695672337) (lf 123709085573321) (lf 68726792364093)) (node (lf 3691192343) (lf 136901614182553) (lf 16846119067) (lf 3162411)) (node (lf 51681207468054) (lf 811075) (lf 1153045214564843680) (lf 15771762704)) (node (lf 6789194545579406164104) (lf 647235) (lf 9298240007368015970476) (lf 16644333688))))) (node (node (node (node (node (lf 155655) (lf 1376323) (lf 155655) (lf 155655)) (lf 828759099802157192) (lf 1679555) (lf 13503521126143666798638)) (node (node (lf 110512261111941) (lf 136352864600136) (lf 110512261111941) (lf 110512261111941)) (lf 97318390276241) (lf 132505178595473) (lf 141304224768221)) (node (lf 3691175955) (lf 1116994424494424216) (lf 68725718605853) (lf 3326251)) (node (lf 123705863938193) (lf 1613893) (lf 8634112179769926238370) (lf 10200834072))) (node (node (node (lf 4630585349) (lf 117659824472116) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 14027432133) (lf 62129722499121)) (node (node (lf 1140973575) (lf 138553498501216) (lf 1140973575) (lf 1140973575)) (lf 12282388627) (lf 12470404365078690807826) (lf 140753462083774)) (node (lf 963870386017198226) (lf 8389107771) (lf 16980386013) (lf 3342663)) (node (lf 55528894275589) (lf 1630279) (lf 56631493189671) (lf 138548666662936))) (node (node (node (lf 4764852231) (lf 12214689846) (lf 4764852231) (lf 4764852231)) (lf 15906349229) (lf 14027448519) (lf 811059)) (node (node (lf 7674638256168252850312) (lf 16912449643) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1499191) (lf 52232641372183) (lf 3227907)) (node (lf 101165808427144) (lf 139100905971885) (lf 6376087639) (lf 3260781)) (node (lf 1368103) (lf 118210990497927) (lf 876643) (lf 136349911810076))) (node (node (node (lf 40133315338245) (lf 1925187) (lf 40133315338245) (lf 40133315338245)) (lf 12819226791) (lf 53331750412305) (lf 8389615707)) (node (lf 15944596496389) (lf 855785096552431766) (lf 6241869907) (lf 3326229)) (node (lf 121508719730843) (lf 4228358193) (lf 123710025212065) (lf 11275468816)) (node (lf 8486285992611741450374) (lf 43985364615176) (lf 110016824868412175078228012) (lf 15033172003)))) (node (node (node (node (lf 1204357) (lf 15033761888) (lf 1204357) (lf 1204357)) (lf 385059) (lf 1925327) (lf 132507192058031)) (node (node (lf 110512261243017) (lf 126458199326806) (lf 110512261243017) (lf 110512261243017)) (lf 1080961229026328744) (lf 132506252353741) (lf 1153060609606910172)) (node (lf 5838659591) (lf 4094124059) (lf 68725718491165) (lf 3326257)) (node (lf 123156108116112) (lf 11953832472922519257092) (lf 59380406698052) (lf 100065759117336))) (node (node (node (lf 9463472261) (lf 12080472116) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 14832738501) (lf 62129655382064)) (node (node (lf 113811198713999) (lf 131956697071716) (lf 113811198713999) (lf 113811198713999)) (lf 33538661834789) (lf 14698602707) (lf 17249050849)) (node (lf 13745439023113) (lf 4094074909) (lf 139103322218653) (lf 3260747)) (node (lf 95119098552453) (lf 47833655336967) (lf 56631426072614) (lf 98966515908636))) (node (node (node (lf 9597689991) (lf 138550679928886) (lf 9597689991) (lf 9597689991)) (lf 3288719399) (lf 14966972615) (lf 2056403)) (node (node (lf 1812111379) (lf 138555109113976) (lf 1812111379) (lf 1812111379)) (lf 34088551858198) (lf 51682885550102) (lf 3326211)) (node (lf 10404369013426366930962) (lf 1135011022429913260) (lf 123710025162959) (lf 3244399)) (node (lf 10847144907794593103878) (lf 127008023044231) (lf 1925347) (lf 12080021539))) (node (node (node (lf 9740205138888510980100) (lf 16107724912) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8781505959783715618958) (lf 62128917192781) (lf 16980599003)) (node (lf 10182728842672787832836) (lf 136901614297269) (lf 4501428942933745877018) (lf 3227941)) (node (lf 990895282853224602) (lf 4161241136) (lf 141302345474257) (lf 13087408144)) (node (lf 92919941079177) (lf 936859236700815496) (lf 139104396091597) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 1925288) (lf 1335431) (lf 1335431)) (lf 1433773) (lf 1679437) (lf 16040911055)) (node (node (lf 42333143965709) (lf 136353804124246) (lf 42333143965709) (lf 42333143965709)) (lf 3959857203) (lf 123709085524113) (lf 1153060608667254972)) (node (lf 118207768879251) (lf 12685107355) (lf 12839492374438441746460) (lf 3195205)) (node (lf 417827) (lf 112713432342661) (lf 130307497681093) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 138550545711156) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 15906480269) (lf 1085498367919390896)) (node (node (lf 44533509398543) (lf 15772467302) (lf 44533509398543) (lf 44533509398543)) (lf 29140413874196) (lf 14765670596) (lf 141304224751857)) (node (lf 1677901832) (lf 8389107741) (lf 139103053652125) (lf 3277139)) (node (lf 125905424130181) (lf 56630687883271) (lf 130857387704518) (lf 109961632350236))) (node (node (node (lf 10134610055) (lf 14362894422) (lf 10134610055) (lf 10134610055)) (lf 4228243495) (lf 14966972559) (lf 1728691)) (node (lf 12013723795) (lf 105015777091751) (lf 122609976533143) (lf 3227913)) (node (lf 981886983818403986) (lf 516155) (lf 14967038159) (lf 3252619)) (node (lf 100616656707719) (lf 1646665) (lf 62129722662989) (lf 548899))) (node (node (node (lf 92919001325703) (lf 16913031292) (lf 92919001325703) (lf 92919001325703)) (lf 62125695688721) (lf 62127843385361) (lf 16846119099)) (node (lf 30238247673875) (lf 101716973658265) (lf 14832853147) (lf 3227943)) (node (lf 6375858199) (lf 565315) (lf 1013431976714698912) (lf 125353990062096)) (node (lf 101716705222821) (lf 114362699776136) (lf 139104127590573) (lf 1925283)))) (node (node (node (node (lf 873787397950718084) (lf 100067638165556) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 6241755205) (lf 1974385)) (node (node (lf 112710479126669) (lf 15033262176) (lf 112710479126669) (lf 112710479126669)) (lf 12282405043) (lf 8855378520966094717072) (lf 16040845503)) (node (lf 118209782145171) (lf 16845856923) (lf 16980353243) (lf 3342661)) (node (lf 1466531) (lf 15369609413) (lf 125909249589412) (lf 10201423896))) (node (node (node (lf 1006706695) (lf 117659958689846) (lf 1006706695) (lf 1006706695)) (lf 12684992677) (lf 7449747535) (lf 1007715)) (node (node (lf 6493974569610265067656) (lf 16107044971) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103366442524850) (lf 1802436) (lf 1157563659344281824)) (node (lf 828750302635278472) (lf 103916399665309) (lf 6510338139) (lf 3277149)) (node (lf 125906229436549) (lf 118211393167559) (lf 1071983720075411622) (lf 126454307012636))) (node (node (node (lf 13356032135) (lf 15302418532) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 53331750412361) (lf 17181909176)) (node (lf 945853788618670227) (lf 105015642742935) (lf 122060220711062) (lf 3326223)) (node (lf 88521223397517) (lf 4228309039) (lf 53332622934096) (lf 83572547584016)) (node (lf 127005338427527) (lf 44535120437257) (lf 68726792429645) (lf 13422362659))) (node (node (node (lf 92918464454789) (lf 126457259802696) (lf 92918464454789) (lf 92918464454789)) (lf 7583703057) (lf 132505178595529) (lf 68727664902236)) (node (lf 5838675991) (lf 833265998702641304) (lf 9224371956933029675162) (lf 3195179)) (node (lf 51681207468046) (lf 1614019) (lf 1153045214430625952) (lf 131951059927056)) (node (lf 828759099802173604) (lf 876623) (lf 9298226494919463764140) (lf 16912449571))))) (node (node (node (node (node (lf 548871) (lf 1597608) (lf 548871) (lf 548871)) (lf 385069) (lf 1794253) (lf 13503516619794991923246)) (node (node (lf 92919001391241) (lf 138551887888456) (lf 92919001391241) (lf 92919001391241)) (lf 132503030833321) (lf 123709085556937) (lf 141304224653533)) (node (lf 5838659603) (lf 1531963) (lf 68725987057741) (lf 3178801)) (node (lf 123705863905425) (lf 55530505183301) (lf 1876069) (lf 10939990040))) (node (node (node (lf 2483200005) (lf 123157382692916) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 14832771277) (lf 62129789829200)) (node (node (lf 5301739535) (lf 126459138850916) (lf 5301739535) (lf 5301739535)) (lf 12550824083) (lf 1761491) (lf 137454927200446)) (node (lf 963870386017198214) (lf 68723570860085) (lf 15101304989) (lf 3162443)) (node (lf 10773132750418740527108) (lf 47834058006599) (lf 61029808136231) (lf 10469269532))) (node (node (node (lf 2617434119) (lf 15772074038) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 14966989007) (lf 679987)) (node (node (lf 7674638256168252833928) (lf 16913358972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307680295) (lf 51682885648454) (lf 3252619)) (node (lf 1269787) (lf 139100905971869) (lf 6376054863) (lf 3309933)) (node (lf 56628540203047) (lf 127007083520135) (lf 1007723) (lf 138548935098396))) (node (node (node (lf 40133852209157) (lf 1597547) (lf 40133852209157) (lf 40133852209157)) (lf 16040452263) (lf 53331750395977) (lf 8389615675)) (node (lf 29139004497941) (lf 855784546461073558) (lf 8255152219) (lf 3293467)) (node (lf 121508719763613) (lf 4161241136) (lf 141302345490641) (lf 98965710602256)) (node (lf 8486322024707295297670) (lf 114912455614661) (lf 139104396091621) (lf 15033720928)))) (node (node (node (node (lf 1335429) (lf 15302197348) (lf 1335429) (lf 1335429)) (lf 876591) (lf 1794243) (lf 16175194319)) (node (node (lf 7379382255801213173892) (lf 14362173526) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1080961229026328720) (lf 123709085556881) (lf 1153060609606910140)) (node (lf 5838921751) (lf 8254906427) (lf 12839366271999406604316) (lf 3277117)) (node (lf 1335331) (lf 11953940561512599404548) (lf 59380406698020) (lf 10201096216))) (node (node (node (lf 11074084997) (lf 15772057652) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 15906480325) (lf 141303419363565)) (node (node (lf 113261375774854) (lf 136354743648356) (lf 113261375774854) (lf 113261375774854)) (lf 33538661720085) (lf 14430134419) (lf 17249018097)) (node (lf 13745371906056) (lf 8389107765) (lf 16980353229) (lf 3293515)) (node (lf 125905692598437) (lf 56629748359175) (lf 60480052314150) (lf 100066027552796))) (node (node (node (lf 10134560903) (lf 13422362691) (lf 10134560903) (lf 10134560903)) (lf 4228259887) (lf 16040714439) (lf 2056371)) (node (lf 5570207763) (lf 30239925518358) (lf 423386199232135190) (lf 3350935)) (node (lf 120407060603027) (lf 1135011022429847708) (lf 15101321431) (lf 3285391)) (node (lf 100617059377319) (lf 7896134315035445444742) (lf 2056427) (lf 12080930868))) (node (node (node (lf 84122371432583) (lf 16643981379) (lf 84122371432583) (lf 84122371432583)) (lf 1450033) (lf 53331750395921) (lf 16980598971)) (node (lf 10182836931262867980292) (lf 101717107875993) (lf 14967087323) (lf 3309861)) (node (lf 990895282651873420) (lf 507952) (lf 123709890896033) (lf 109960827043856)) (node (lf 101716705222823) (lf 936859236700815496) (lf 139104396091565) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 16107503728) (lf 1597575) (lf 1597575)) (lf 1417379) (lf 5436448837) (lf 16040911023)) (node (node (lf 86321394720901) (lf 138552827412566) (lf 86321394720901) (lf 86321394720901)) (lf 3557187603) (lf 132505178546321) (lf 17249034479)) (node (lf 100615582834823) (lf 16845873339) (lf 15101305051) (lf 3227973)) (node (lf 811043) (lf 15369576645) (lf 130307497435301) (lf 123155503644696))) (node (node (node (lf 13221798021) (lf 12214362166) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 1695823) (lf 9445818464107209818288)) (node (node (lf 44533509398537) (lf 131956831289446) (lf 44533509398537) (lf 44533509398537)) (lf 32988905898004) (lf 1802450) (lf 141304224751841)) (node (lf 1677885448) (lf 68723570810925) (lf 9298167940976811278492) (lf 3178845)) (node (lf 99517413499013) (lf 98530627489893313900199942) (lf 130857387704486) (lf 117658213859356))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (lf 3154436111) (lf 16040714383) (lf 137454121795762)) (node (lf 14161207443) (lf 105015777091735) (lf 122060220809414) (lf 3326217)) (node (lf 119859250946194) (lf 4228309039) (lf 1008928926708973774) (lf 3187075)) (node (lf 127005875314855) (lf 44535120453701) (lf 62129722662957) (lf 1597475))) (node (node (node (lf 110511187370119) (lf 117661166649416) (lf 110511187370119) (lf 110511187370119)) (lf 3288702993) (lf 62128917192721) (lf 2072701)) (node (lf 47830433718291) (lf 136901614280873) (lf 14967070875) (lf 3309863)) (node (lf 34086605471758) (lf 581699) (lf 1153045214564941984) (lf 126453501706256)) (node (lf 101716168319113) (lf 745549) (lf 130307497500845) (lf 16107044899)))) (node (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 7315497029) (lf 62129856946257)) (node (node (lf 918828891648401540) (lf 15772418144) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 1728595) (lf 140754267521246)) (node (lf 118209782145159) (lf 1548349) (lf 14832853149) (lf 3211591)) (node (lf 1859747) (lf 13758931077) (lf 1062975421309026468) (lf 15771828248))) (node (node (node (lf 1543577607) (lf 123157516910646) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 6375989319) (lf 1007699)) (node (node (lf 7674566190327676371080) (lf 16108052592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101167217918116) (lf 1761367) (lf 3162371)) (node (lf 87971199107208) (lf 139100906021045) (lf 53332690001999) (lf 3293533)) (node (lf 6641602578041397330052) (lf 127007486189767) (lf 1925227) (lf 10469859356))) (node (node (node (lf 1122313) (lf 15435874371) (lf 1122313) (lf 1122313)) (lf 12819243183) (lf 62127843434569) (lf 17181909176)) (node (lf 15944596496403) (lf 855785096552530086) (lf 999917328870719638) (lf 3178773)) (node (lf 103914654638235) (lf 12819325111) (lf 6510329948) (lf 85771570872336)) (node (lf 127005875298439) (lf 43985364631620) (lf 68726792429613) (lf 13423108168))) (node (node (node (lf 110510650499205) (lf 13422649416) (lf 110510650499205) (lf 110510650499205)) (lf 11216124826914795126800) (lf 114912858284177) (lf 68727664902204)) (node (lf 30238247673863) (lf 1116994424628740264) (lf 1810525) (lf 3244331)) (node (lf 51681207435278) (lf 1630403) (lf 1859683) (lf 136349106503696)) (node (lf 792726454291169416) (lf 876635) (lf 1957999) (lf 16912769148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xdaa334c5c70cd1 0xeac26348cf86b2 0xec429f84c691a3 0x235614e82e091a7) (w 0x133204fc431013d 0x155426b48d78a82 0x236e1d583e091b3 0x23762d68645059d)) (q (w 0x157a46fc3ab0999 0x194c2db48e18a0e 0x6cc0d585f891c7 0x239632a842f0582) (w 0x12da473c64d0d3d 0xc540ab48e98952 0x4d2475c16b02e2 0x190416648ed80d2))) (q (q (w 0x23c632384c891df 0x1a34479c64d096d 0x23de14982cc91eb 0x43c26548f9821e) (w 0x23f61cc84b891f7 0x23fe19680e70565 0x3f446b49018c8e 0x24162c085a89207)) (q (w 0x1d12483c7590e51 0x19ac34847458e9e 0xbd417c88189213 0x2436354865a9217) (w 0xf0c487c1d70b71 0x244e1e184da9223 0x20ca48ac3910969 0x20ce485880105f6)))) (q (q (q (w 0x88a485c66b0d1d 0x6640d581b31156 0x24661e284dc922f 0x88a48dc6ad1211) (w 0xe4425e491d8356 0x248614982b4923f 0x248e27f85d10d25 0x100438187410e5d)) (q (w 0x184411149258426 0x75417149278b96 0x24ae15082bc9253 0x1c12496c3c50039) (w 0x12da382c2130d9e 0x754172492f894e 0x24ce32285909263 0x12da49ac3470d21))) (q (q (w 0x14c420949378a66 0xa7415e49398a3e 0x2004177881c9277 0xbd41758802927b) (w 0xbbc3d7493d927a 0x10941f9493f8f56 0x8d4111494187e2 0x1fec438801c9287)) (q (w 0x204c17788448ff7 0x14d42f6869490e3 0xe4429884bc928b 0x14cc3358934928f) (w 0x2526152801c926b 0x88a4a5c1d70b75 0x195425d494d86be 0x1aa432e494f8582))))) (q (q (q (q (w 0x24b61bf892c92a3 0xb8a4a9c183027d 0x1c0c10949558caa 0x255e292891a8e07) (w 0x256640682fb1145 0x18c24adc1d90405 0x2524171495d885e 0x104a4a4c1d7078e)) (q (w 0x13f24afc4ef085a 0x1f4a0a7c4b1029e 0x25860cd819d05c6 0x258e1e483bf10ed) (w 0x13cc32b8291059d 0x12dc25c842d0826 0x20ec0788881038a 0xcb4159496585b2))) (q (q (w 0x13624b4c29312cf 0x259633084a712ca 0x25ae28583390d01 0xaca49cc939096d) (w 0x10b425c496d8526 0x129c277841312df 0x129c4b284b71102 0x16c402e837f079e)) (q (w 0x25c6285868092cb 0xd3c1fa802f0581 0xe4425e852f084e 0x12a42558413003a) (w 0x13cc32b49738caa 0x7420982a112eb 0x12e425b83990722 0x251c209497392e6)))) (q (q (q (w 0x1a9a4bbc9390952 0x9bc1b8497989e6 0x116c02f83f492f7 0x25fe27f868092fb) (w 0x13624c0c3a10971 0x257c25b4983894e 0x198c340495f8972 0x261e1ac8368930b)) (q (w 0x17442e9859b0f31 0x1e943d0850b0d06 0x1e2c19686a90d5e 0x24e417b81eb0f06) (w 0x1984253879f0f12 0x262e13e83709313 0x195a4c6c3970b39 0x262c3d0498f8cea))) (q (q (w 0xfd424584890eba 0x25dc4b949918722 0x25ce0f08215043a 0xce43c481f31321) (w 0x1aa43d249918f16 0x190434049919322 0xbdc17689729327 0x19824b9c6610336)) (q (w 0x1e924c8c65b1322 0x25ae331866d12d6 0x265635383510595 0x195c148879f12be) (w 0x195c169878d0952 0x264420984a912d6 0x25dc3c189730f16 0x7141bf83bf0cc2)))))) (q (q (q (q (q (w 0x1e7c2d885b300ba 0x25ce1a886a692d7 0x26524c8c2d50d4d 0x26444cac78d0526) (w 0x15824c8c661038a 0x25c43d2499788e2 0x11344c88663121a 0x1741bf84bf079e)) (q (w 0x13cc25b4971865a 0xf244c44991894e 0x16cc1bf89710f2a 0x1e2c32d896b0b62) (w 0x1e94197868092e3 0x198c25b84ff0a66 0x25c43c1878b0c9a 0x1004483874a9313))) (q (q (w 0x5b60ab816c920f 0xdfc1e784a71271 0xbf4330493980ba 0x266e1c283de9333) (w 0x11343c481d71329 0x25c43c189891272 0x1e7c2d981c50f16 0x13fc25a496b92d6)) (q (w 0x262619a837092e3 0x25ac33082f70f11 0x265614982ca92d7 0x1b124cec66b0d3d) (w 0x267e00486ff0eaa 0x16642ce82410bf5 0xcfc1a282229343 0x247648e82be9347)))) (q (q (q (w 0xf7a4d2c3a11341 0xa4c15849a788e2 0x26ae31e858e9353 0x16624d6c29d057d) (w 0xc7c15e49af8be6 0xd041a482229363 0x1b3636786cc8683 0x195a367c2a101b9)) (q (w 0xa8c11149b38546 0x21042e98848936b 0x26e62e98892936f 0x18c24ddc4710ac5) (w 0x17f44dec6390476 0x19cc11149bf8c62 0x270e19783709383 0xb3a4e2c1030999))) (q (q (w 0x176c33f49c78526 0x272e07e81349393 0x158a4e6c0f10269 0x1b1400449cf88b6) (w 0xc7c34046c58d8e 0x21ec2e988828d8f 0x274e382875293a3 0x116c4eac5d10c69)) (q (w 0x276620f867c93af 0xaea4edc45b0c69 0x74c11149dd853a 0x267e4cf821293bf) (w 0x84a4f0c4730ac5 0x191416546ff8dfe 0x279631e858c93c7 0x88a395c72b0801))))) (q (q (q (q (w 0x1a0a4f3c343067a 0xc5c48e49e98ba6 0x1a9a18bc5cf0c9e 0x1abc465491d8a72) (w 0x17c09b49eb8d52 0x246017809093db 0xaa24f7c23d0579 0x26c12442a981b2)) (q (w 0x27c604b81708493 0x166a4f9c0690ec9 0x1afc00449f58bea 0x35c32b46bf8d82) (w 0x27de08184ca8d83 0x27024fcc0f10999 0x198c48e49c18b9e 0x27ee29c855e923b))) (q (q (w 0xb424fec0ff0269 0x19ac35049ff86b2 0x280e07481369403 0x2022502c067026d) (w 0xbdc3304a07932e 0x132c32382ce9413 0x202c506c1031417 0x25e42094a0f874a)) (q (w 0x257c25b84b9085a 0x16cc1bf83c9094e 0x200c1328a0f102a 0x71433082ed03c2) (w 0x28240cd805d12d6 0x25e61d0859c92bf 0xf3a507c6470995 0x25de02e837f12ee)))) (q (q (q (w 0x20f4508c3a51205 0x28564c982b29427 0xaca509c3c91425 0x19c432b8a178522) (w 0xcbc1594a198952 0x142c4c98a1b81ce 0x24e250ec32f1327 0x1ebc49cc9770786)) (q (w 0x21344238a13143a 0x27fa4bbc90d12d6 0x287e0e28a1381f6 0xb3a4bbc96b12ee) (w 0x2712510c4d901e2 0xa4c50d49c58a82 0x289607381369447 0x206a513c3a10979))) (q (q (w 0x25dc0eb8a29921a 0x157c28587aa9457 0x195c29c85cf1272 0x198416c82d309b2) (w 0x75c2d883c9094e 0x25fa169ca2b12ee 0x198c32684b7065e 0x25fc25b4a2d9456)) (q (w 0x28be1a8836a92ff 0x16cc5168a318d4e 0x16ce515832f089a 0x28b625582a50cad) (w 0x16ce4af85b31001 0x25dc41289c51039 0xe942d981d712ef 0x16ce1e4895f12d6))))))) (q (q (q (q (q (q (w 0x1abc4e2c9bb1061 0x24e43d688350a16 0xf3c4b282d3105e 0x196c4af890d06fe) (w 0x25da169c05d0b66 0xf0c4af896b074a 0x257c400496585a6 0x25de330896505e2)) (q (w 0xfd41c88a190825 0x4dc2b1805f08b6 0x16c41bf80e70a16 0xb4c2d9832f12d6) (w 0xbc449c87ab12ee 0x205433085b312ca 0xb4e330896505e2 0x257c1698a2b1069))) (q (q (w 0xbcc33042d3921a 0x2f4215849a8b63 0xbec330442b818a 0x257e25589368b67) (w 0x9f44b2c35906dd 0x25de1ac899492d7 0x195a50cc5d30cf9 0x19fa515c31d0636)) (q (w 0xd32519c5db066e 0x2340a2434d862a 0x28de07884ca946b 0x133251cc27d06d9) (w 0x7144bb4a3b821e 0xbcc17d8802947b 0x28f61698a3d0cc2 0x20ca51fc2f90cc1)))) (q (q (q (w 0x28f416988338cb2 0x28f611e834e85a7 0x2222169c2d30cc1 0x29063cb883f141a) (w 0x290e2ce842f0b35 0x1ee2522c3850979 0xb4c44f80e71272 0x24e619782930566)) (q (w 0x1982523c4a70971 0x1ac432c895992b2 0x71452082d30cb6 0x1ac440681d7074a) (w 0x2032520c2d30cb6 0x196c3588a499412 0x24e44134a4b85a6 0x20fc35488a51496))) (q (q (w 0x29041e4880d03ae 0x24e6169865b0d62 0x196449c89590f2d 0x24e632d86b105a6) (w 0x18ca4acc6450b1d 0x48a520c6390852 0x16a2525c019002a 0x293e2658a4d8c86)) (q (w 0x2492528c47507c5 0x16e20a4c1490296 0x2c0914a538b06 0x26c0b84a55801a) (w 0x295e30b82228137 0x136a52cc54d09ad 0x136a52dc11d095e 0x16042d54a5d894e))))) (q (q (q (q (w 0x1c563ac871494bf 0x298602d805d05c5 0x16b2531c23f02e1 0x160c2db4a658c86) (w 0xb8413281e494cf 0x133a534c65512aa 0x18f42d444cf8c8e 0x29b6243857c94d7)) (q (w 0x15ea537c11b12c1 0x19fa538c4810a9a 0xe942de4a738ba6 0x12e253bc5ff14eb) (w 0x13fc25e4a798062 0x29f601884bc94f7 0xafc15e83111479 0x29fe23a83e4947b))) (q (q (w 0x1642540ca650995 0x1640f04a83870a 0x1a3a542c26505ba 0x97c4a14a878bce) (w 0x2a2602985b89287 0x22545c653057d 0xeac26546cd8d9a 0x2a3e1d585ae951b)) (q (w 0xd3a4a6c3611299 0x6f415f4a91843a 0x2a562ff86a09527 0x1a8454bc26705bd) (w 0xb8a54cc66b06c2 0x99614e88d504ca 0x13624f7c9ef057d 0x2c0944a9b8a9e)))) (q (q (q (w 0x15c40a24129801a 0x2a7e23a862c953b 0x16b2550c94d11a9 0x2a961d58aa38b02) (w 0x2a6614e8a991345 0x492553c49307e5 0x29ba092c1270026 0x149425b4127858a)) (q (w 0x2aa632786a094df 0x2a9a555c5830b69 0xe941f64aad878e 0xcd43d74aaf8996) (w 0x18444e04ab1909a 0x1ef2559c6a50d46 0x1a8a55ac8bb066a 0x198c1668ab786a2))) (q (q (w 0x8fc0e04ab98c82 0xd404f4abb8066 0x2a160cd8a84813f 0x78a55dc1991575) (w 0xdfc1e941e38336 0x186e2e5861a87a7 0x16121e8c37f07a1 0xdfc1e745858706)) (q (w 0xe8e1be83a2879f 0x79a0f0c19b03c1 0x66c0f241e78336 0x17e62e485f883cb) (w 0x17f22fdc5c90bf5 0x6640e045fd8b92 0x6fe0cc81be8383 0xaa20e1c1990385)))))) (q (q (q (q (q (w 0x6644a142a98636 0x17962e085e49287 0x17822f1c5c10bc5 0x64c0e545e18b82) (w 0x7360c981cc8397 0xe3a252c3790949 0xddc1db438f86ea 0xeee1bb83ba876f)) (q (w 0x69a1dcc3770771 0x170c30241a78322 0xe361ba838c8c0b 0x6a2303c5c30c0d) (w 0x1e44ad41a98322 0x2af6178866092b7 0x23924ffc10f13fd 0xdfc4a448e58b92))) (q (q (w 0x2afe285855e9293 0x22365c6cb0011 0x1b2400446c38d86 0x1b2637d82128013) (w 0x84a37dc6fd0425 0x1c9c20042138e02 0x1c0639484008dfb 0x1002393c72d0801)) (q (w 0x1cc420047298e5e 0x129639a84a48803 0x1b22334c75b0cd1 0x1d5c37e46c98eae) (w 0x1bae3ac86ea8dfb 0x1b0a396c7590e71 0x1d6437d46c38eb2 0x1c063ac87008df7)))) (q (q (q (w 0x1b8236ac7550da9 0x1d5437646e18eaa 0x1bd63aa86f48ddb 0x1c8238bc7550e2d) (w 0x1d3c38c47218eaa 0x263a780088e33 0x1c9a109c74f0425 0x1d0436d47278e9e)) (q (w 0x1b9e3a086e68db7 0x1c8a38dc7410e35 0x1d0439f47238e82 0x1b2e3a086ca8e5f) (w 0x1b72394c7410e51 0x1c4437846dd8e22 0x1be638886f88de3 0x1b9236bc7110dad))) (q (q (w 0x1c4438646e58e22 0x1c46434801c8e1b 0x72204c4090039 0xdf400e43818702) (w 0x1cc63eb801c86fb 0x7239ac8670039 0xdfc00e437386e6 0xe0e1c1801c86ff)) (q (w 0x72202c4050039 0x201c00e440f881e 0x1cfe42e801c8e73 0x723a0c8510039) (w 0x21b400e474f90ea 0x1d5e42a801c8eab 0x723acc8390039 0x1e4400e475b90c2))))) (q (q (q (q (w 0x1f5e42c801c8f23 0x72403c8210039 0x1ecc00e476d8eda 0x6e00d8412803b) (w 0x104a3d9c7db0825 0x5c20940118022 0x104e3fa87b2802f 0x1612388c7f50e21)) (q (w 0x6741544585833e 0x1cc60c787308553 0xdca39ac7f30e69 0x67c1c143738fb2) (w 0x1ce63e587388707 0x1d0239fc7eb0e7d 0x1ffc3a747418fbe 0x1d563fc87548e9f))) (q (q (w 0x1d623abc7e30ead 0x1fbc3ad47598fa6 0x1e463c387908eb7 0x201a3d9c7e70fad) (w 0x1d8c3b647d78f9e 0x763d4801c8ec7 0xe023b6c6450569 0x183c3edc0170022)) (q (w 0x23e2403c4ab11ce 0x15443ed482186b2 0x12a42e485ed100e 0x149425b88f50956) (w 0x12ac1cc83808fb7 0x201e29284b7097a 0x20e6196832f0f8d 0x214614b8295133d)))) (q (q (q (w 0x124c42ac39707e9 0x5c00d87fa90b3 0xdf242ec8c30022 0x1fea430c1170226) (w 0xb32433c1170226 0xb7a434c359021e 0x21b614e81d7147a 0x21d62f4848d0c61)) (q (w 0x230e2a58551002d 0x17e4560c2450d21 0x2b16217864d1587 0x149447a84b7097a) (w 0x80411a81c2958f 0xaf24adc1d912b6 0x193c33989ef069e 0x6cc15082be9593))) (q (q (w 0x2b364a682e09597 0x2a7a567c32d06e1 0x2b4e13e8ad18ba6 0x1704116841f1249) (w 0x20aa56ac58f0b22 0xd8a56bc8230756 0x19ac4ce86a304d2 0x128c1d686c495b3)) (q (w 0x108a56dc4c9099a 0x14341c3809508d6 0x151439440958bba 0x20844244add8a8e) (w 0xdba570c83115bf 0xdfc1f84ae384fa 0x2186089811710c2 0xa74572c1b1057d)))))))) (q (q (q (q (q (q (q (w 0xcbc19a87ac95cf 0x25540ea838095d3 0x2b0e561868c95d7 0x2bb62a884810ae5) (w 0x12dc577c4ab06f9 0xd6441d4af1897a 0x12d42178ac295e7 0xb7c1af894295eb)) (q (w 0x182447182030402 0x18244714af783ae 0x2bee1c2858c95f3 0x2bf608b81130e71) (w 0x1f5a57fc335119d 0x233a580c1170226 0x75c2db4b03865a 0x160c583c609160b))) (q (q (w 0x2c2e1c284ba9613 0x19f2586c31f06e1 0xf92587c58f0c7a 0x11b42b14b1188e2) (w 0x2c5633586a29627 0x100258bc0f50d89 0x189a58cc46308da 0x248c3164b1b8baa)) (q (w 0x14f42af49238ac6 0x17fc29c869e963b 0x17042e18628963f 0x2c8e14d82cc9643) (w 0x154c42e4b2581ea 0x2ca632382cc964f 0x1a42595c1a10581 0x84c3874b2d8cde)))) (q (q (q (w 0x24371433b8676 0x1c3e07d81348013 0x2362597c4330d21 0x14bc48a4b31877a) (w 0x2cce06f86ca922b 0x2cd62e085c30c4d 0x6440cb858f0fd1 0x2ce62218626966f)) (q (w 0x277207fc0ff162d 0x6545104b178342 0x195a510c4a70326 0x3ec1664b3b8542) (w 0x2cfe2e9858c967b 0xdd41bd885b10e6 0x171c33f88c49683 0xd41d14b438b82))) (q (q (w 0x2d160b884bb0862 0x1a025a3c5c70cf9 0xca61948b498cce 0xc0a5a5c39907e9) (w 0x2d3616182c1053a 0x1cca5a7c6c90e0d 0x135a23cc4790dfa 0x8b42f147338786)) (q (w 0xe34366871c8bc7 0x26725a8c3750052 0x17142c74b538d56 0x2d5e3558b1496ab) (w 0x1d3a5acc6450b59 0xb425adc11f023a 0x2d1a5aec24f049a 0x8a43414b478b82))))) (q (q (q (q (w 0x2d225b0c5df16bf 0x279433e4b63864a 0x19225b2c5dd082e 0x2407745898b12) (w 0x2d9e02485ac8013 0x2da6129824d14bd 0x16a25b5c5810b1d 0x2dbe21f8b6d8886)) (q (w 0x1c2a5b3c04716cd 0x105c1c6470b8d8a 0x2dce304863896e3 0x144a5bac5810b19) (w 0x1c9c362873d01be 0x1c143a44b778e56 0xe322f1c5c10bc6 0x9440bf4b798e36))) (q (q (w 0x10842c64b7b849e 0x2dfe1e185b496fb 0x16045b34b818c12 0x2e1625384ba9707) (w 0xdaa5c3c49707dd 0x1a441a88b89863e 0x2d562e08b549717 0x2e362ef82290cfd)) (q (w 0x16445c7c4a71615 0x16225c8c191032e 0x279433f45898cf2 0x2e4e22e83e28cf3) (w 0xdaa5cac03706f9 0x2e661928b9786aa 0x2e325cdc47307c9 0x2d7a5c6c5df1356)))) (q (q (q (w 0x182435e4b5f845a 0x16ea5cec6a30d4e 0x6645ca4b9f8c12 0x10042ef8704972b) (w 0x2e8e33186a69743 0x16325d2c35b06dd 0xb3a5d3c5c10b8a 0x10b429b4ba981f6)) (q (w 0x183c4ce4bab8972 0x2ebe2f7890a975b 0x1aac4844bb1868a 0x2ed600d837e9767) (w 0x2ede39487470bc1 0x12ea5dcc41b1249 0x2bee328857f15f6 0x2ec25ddc6090b6d))) (q (q (w 0x5c3ab4bb18d56 0x2ef6448801b0022 0x15825dfc0af0181 0x32c0774bc188ba) (w 0x2f165b189249787 0x19442da4bc786b6 0x2f261e1860909be 0x2f2e192835306d5)) (q (w 0x2a145e6c64b0d4d 0x18245cf8bc90b6a 0xe141f04a858786 0x2f3e36c80a89793) (w 0xf825e8c0fb0261 0x16042c84bd38716 0x2f5e297885c97ab 0xeda399c4a70e65)))))) (q (q (q (q (q (w 0x122442e4bd98e4a 0x1abc32f4bdb88fa 0x12e421683a297bb 0x2f860068bdf896e) (w 0x196a5f1c43b0abd 0x17bc3474be58d5e 0x4825f3c2231346 0x2fa626c84d700b6)) (q (w 0x157a5e4cbc90971 0x2fb625a8beb89fe 0x10b45f7c0110745 0x16ea5f8c4b70972) (w 0x1a9a5f9c60b12c6 0x111424d4bf5889e 0x2fe6237856297ef 0xaea5fdc4730ac1))) (q (q (w 0xafa15dc19d0332 0xe9426f4bfd8c9e 0x19442dc4bff81e2 0x198c3504c0189be) (w 0xef41e28bb49807 0x6c00b837c976b 0x1f4c28f85310972 0x129c3d78847125e)) (q (w 0x6c00b8754980b 0xcd41b54c07917e 0x302e20b858c9813 0x1ccc606c6990b75) (w 0x129c47e4c0f8786 0x122c1ca83f49823 0x3056332867c9827 0x104a60bc33306e1)))) (q (q (q (w 0x306600e837f0a3e 0x16e42da826703c1 0x304e03f8c1284cf 0x1ce039849707e5) (w 0x1ef445a851f0035 0x30762e685849837 0x307e1f9803107d5 0x186a610c4770c59)) (q (w 0x2c544ce8c2384d2 0x309e2578380984b 0x5c2614c60f137d 0x14bc47a4c2b813a) (w 0xcd44c24c2d8bda 0x279c15e49858a16 0x2e6e0348b9a985f 0x30c61ef843f0ac1))) (q (q (w 0x30ce40782e91081 0x2e8a61ac4ff125d 0x279c340894d0c22 0x204261bc31f0686) (w 0x94c31a8a5f0c12 0xd6c1b7826f049a 0x1f24409853d124a 0x17442ef8c39900a)) (q (w 0x30dc5a681a1161e 0x14e45b188150f96 0x1a0c2e88c389877 0x2d8c4c4833516c2) (w 0x30e62b1845b0abe 0x119c61c8c3b0f55 0x158c2af845b08ba 0x30e609582e91012))))) (q (q (q (q (w 0xa7c15c82490445 0x1a5c4f38c1d0cae 0x92631a86110c12 0x10041c586f1034d) (w 0x18f4332822f0b1a 0x1bc633e8b0f0d06 0x26245b4853d1249 0x1f4442288370f5e)) (q (w 0x2caa61dc55f16c6 0xf5c12485910caa 0x16042d48c3b13ce 0x17fc30886091086) (w 0x1bc42e885df0c6a 0x117423387690512 0x21142b1845b08e6 0x20ec3e98847106e))) (q (q (w 0xaac61a8c391006 0x2cae61985590d7a 0x9fa618c45d1861 0x19ec1b8836b049e) (w 0xc7c5a64c398bbe 0x30e42c986790342 0x2e6c61884010e1a 0x141c2808b85070a)) (q (w 0x2014409812b09fe 0x4dc5e181349877 0x4d25e1c38b07ba 0x9c45d24c3d80c6) (w 0x10ec23c8bc5174b 0x31065b08c16987f 0x157c5b2853d187d 0xf5430e8c410ac6)))) (q (q (q (w 0x20143e488131887 0x211441b8c42988b 0xb02621c2e90fa2 0xd441b58c47863e) (w 0x3112624c6090d4e 0x30cc2ac86bd1886 0xdba595cc351656 0x310e1ac8c3396ba)) (q (w 0x14f4625cbc501f6 0x158c21d885f0fda 0xb3a626cb470abe 0x312c07d8193032a) (w 0x1812628c53d189f 0xdaa4e9c1c713a6 0x312e62583590666 0xd5c629cb6906dd))) (q (q (w 0x2db61d48b6c98ab 0x315e1c385dd0b19 0x2e865a38ba10de1 0x10ec5b28b4718a1) (w 0x314662085630abe 0x17fc30485a91899 0x163414485d10c6a 0xddc1ba837b0ed6)) (q (w 0x2d9422d8c4118a2 0x312a626c56308e6 0x1f744278c4b8a7a 0x157c5b2843b189a) (w 0x2752626cb470ac6 0x313435e49d58512 0x2cac16283030ab2 0xd641664c4d8256))))))) (q (q (q (q (q (q (w 0x312a62cc0fb18a3 0x158c2af846708ba 0x1fa442d887b1897 0x31365958c4d1152) (w 0xb4401e82570151 0x3ec1ac817f026a 0x217c45987010db2 0x30e45e1858c98b7)) (q (w 0x1c0439587090dc2 0x11cc28085070a16 0x317e5c78ba698bb 0xf841998067034d) (w 0x2f0c1d286790b26 0x1b8437685b51872 0x1c04395857f0e12 0x1404283850b18ba))) (q (q (w 0x27542c646e188e6 0x1b841ba837b0ed6 0x11cc22d861d0c12 0x275621783a28dc3) (w 0x141c15586e118b5 0x156c27f8c5f0a02 0x1c343a94bc388e6 0x16a42c686051872)) (q (w 0x315462e837706ea 0xaac2398bc30b02 0x1c3627f8c5f0c3a 0x2c9403380630011) (w 0x3ec1ac81350262 0xddc1ba83de9787 0x2e44155870d1786 0x1bea386c4ff0a16)))) (q (q (q (w 0xdac384835306ae 0x2e462ef867b1872 0x13fc3868b8f1861 0x30e61d483de8e1b) (w 0xc0c2ac870d0d79 0x31340958b2b058a 0x1045ae81cc8e1b 0xd6409a836f05a2)) (q (w 0x141c38086f301f6 0x316e427887f0a02 0x74c0f98247177d 0x16dc21785fd079a) (w 0xa2457d82490b6a 0x116c232876f1722 0x1f7c43f87dd0c3a 0x1ed45c284a71102))) (q (q (w 0x10dc30484ff0a16 0x17f62a185608493 0x92643e8c5b0492 0x119457dcb6f0ac1) (w 0x2e441b58353124a 0x31542c685df0cf6 0x141c30e82490b02 0x213c43f87dd0a02)) (q (w 0x92627f8b85070a 0x2c9402080210011 0xd6409a813105a2 0x1c341244b6f81f6) (w 0xb1418185590d7a 0x926626812b1656 0x9243f4885b16dd 0x2cac1558c4d0a16))))) (q (q (q (q (w 0x306c02d8c188493 0x260c2988b3109ae 0x5642538c110e66 0x1c36497855f0a72) (w 0xe943a986050b51 0x129c51084d70e0a 0x2d8c5a3858118aa 0x1ef2510cc410a72)) (q (w 0x194c6244b6f95fe 0x2e7c2da81eb0c96 0x2ed20f5c3c30c12 0x24bc26b85310a3e) (w 0x22ac5c8c4a71822 0x1c345108c1b8fd6 0x1c362af85390c3a 0x2884624caff0f75))) (q (q (w 0x7ac30e870d16de 0x2e420f5c55f0a72 0x313a386c8b50fde 0x1a0c33285dd0bbe) (w 0x229c42f8ab50d02 0x12c5ec4ab5968e 0x31542d48a5f0e0a 0x7ac1244b918b02)) (q (w 0xb1418185590d7a 0x158a0f5c12b1656 0x2d3c13f424997c6 0x2d3e02f81fe9657) (w 0x2f661ab81c70595 0x3fc5f1c1c9059d 0x313638186ff0d96 0x16a20f5c24903d5)))) (q (q (q (w 0x2bec627c43d0872 0x7ae61a81ea95f7 0x14f45d0824b185d 0x158c2af846708ba) (w 0x1f2c1558c3b1732 0x315640287c9102a 0x31544048c351889 0x311630e8803053a)) (q (w 0x18744048c3b1895 0x311440287c91026 0x156435e81eb101e 0x2a1451088109877) (w 0x1874124855f0a72 0x311461d8c35101e 0x203c0f585590d7a 0x177422e8ba0950b))) (q (q (w 0x1a0c2b1824f0cca 0x26241b583290d02 0x30fa5d0c50b066a 0x1a0c2b186650bba) (w 0x157c4c48b610d02 0x1eac19a850b1742 0x1f24402880f150a 0x1af430e82ab1026)) (q (w 0x1d845e34a858ab2 0x18d4137828906de 0x1bc65a386f10ba2 0x20dc1f0805f15ed) (w 0x1bc41bb886506ea 0x18245b2845b08e6 0x213c61f46f18a7a 0x187429e86f10fba)))))) (q (q (q (q (q (w 0x1632378cb65168e 0x30ba5b0c37506f6 0x297c42188b5053a 0xc7c129824d0576) (w 0x92c1ad836b06de 0x297a5e2cb47178a 0x64c10687ed0c0a 0x2d1c3948751178a)) (q (w 0x164461b8b16841b 0x21941ba837b106e 0x14f41064b178fb2 0x2c5c2af8b651882) (w 0x31042af85390de2 0x158c21d861d0556 0x9bc101420d8abe 0x2d9614889b0962f))) (q (q (w 0x2f161ac8c5906d6 0x8325e3c74b0c09 0x30dc15e420d978a 0x1fac14e855f0a72) (w 0x2f144204c379156 0xb7a106c20d186e 0x83261bc1cf06c2 0xf7c427420d986a)) (q (w 0x30a61dc37706ea 0x30ba61fc0c5005a 0x66c0e986530b9a 0xf0c3048b9f0b6a) (w 0x301408e8c18988b 0x2cc426b853100b6 0x129c608892f1306 0x30162af853902b2)))) (q (q (q (w 0x1c3260cc27706e1 0x306c2af85391442 0x9242af8539188a 0x1c3661a861d180a) (w 0x832602c1cf05bd 0x129c32b420d8e1a 0x307460dcac90e1b 0x31042af843b0de2)) (q (w 0x1eba378c29d0556 0x20dc3e8883b1742 0x2f142b182ab0de2 0x195c43685848de3) (w 0x1eec455829d130a 0x19945dc486d894e 0x1a0c2b18b5f049e 0xdc41b58b630d02))) (q (q (w 0x216c3dd83350492 0x1bc637888a90fd2 0x317437085810f79 0x1ec43df861d08ba) (w 0x18244b946e18a16 0x195c18f858506d6 0x1fa614e8ac91276 0x14e43f48bc30f5d)) (q (w 0x1eec25386e10ac2 0x1ed43e087b10f4e 0x83415586f10a16 0x156435e81eb150a) (w 0xf0c0eb8b9e8dc3 0x307414e8c1a8de3 0x307459d46f18de2 0x14e44c2873317d2))))) (q (q (q (q (w 0x1fa63d784a70abe 0x14e43998a211569 0x1bc43f482490abe 0x135a124c61d0256) (w 0x2bfc42046f18aa6 0x30d412487bb10da 0x7ac542820d0dc2 0x69a0f5c5590d7a)) (q (w 0x18242da420d8462 0x1b8631f86808493 0x16d43f4c9390b6d 0x24e6197867e90db) (w 0xf3a4c2c44f07a1 0x288602d844d09aa 0x157a0abc0d302ad 0xe5c0e04a858a82))) (q (q (w 0x31401680a0956b 0x1ac432f4b3b8186 0x115402a80ae9743 0x2ee622683d280ab) (w 0x12f25e1c539098d 0x179c3464bc58a4a 0x306e2e9867897d3 0x306a544c0511511)) (q (w 0xcbc4f44c41865e 0x312e2e8858c988b 0x136a62ac11b09b1 0x317608d8c5b92aa) (w 0xf4262fc0770701 0xea42d44c61889a 0x13c0a243a98c02 0xe6455a4c638282)))) (q (q (q (w 0xafc4f781c0956b 0x319e2fa869298cb 0x1572634c5390d45 0x29944684c6b8a82) (w 0x17ac0dc859a98db 0x16d416985b698df 0x31c62a0856085a7 0x1662639c5830b35)) (q (w 0x9a454b4c758b06 0x31de0ef8a52952f 0x18a263cc4530c35 0x160c1694c7b84de) (w 0x3dc08086cc98fb 0x31fe395840115b6 0xfaa640c581167d 0x2a5c4e04c838786))) (q (q (w 0x2a5e4a686a50d46 0x29fa642c3970969 0x124c31d4c8780d2 0x29460348a509913) (w 0x157a645c11f14b9 0x26ea646c5010a76 0x2d7c1b84c8f8a0e 0x6541654b5f8666)) (q (w 0xddc4fb4c918326 0x160c32b4c9386f2 0xaf41508b94992b 0x39c0984c978586) (w 0x326e64988529933 0xdec1bc82930c91 0x327e4fb878e993b 0x15ca650c5a910bd))))))))) (q (q (q (q (q (q (q (q (w 0xe6425e4ca38926 0xdd41bb89a6994b 0x32a627c84b6994f 0x163442d4cab89ea) (w 0xdd42e885e7195b 0xddc47d4caf86f6 0x174c5b048fb86f2 0x1bec0598bce9963)) (q (w 0x2d7409a81770666 0xfec1b7836b1732 0xd6400388630faa 0x214a5e7c14701f6) (w 0xefc2da4cb391f6 0x289c42d4cb58c2a 0x12ac1c085d116c2 0x19ac3ec84b70d26))) (q (q (w 0x32de2c8885a96c3 0xaf414f82a102a9 0xcb440f880505ea 0xc7c5b085330f62) (w 0x6cc1614b6186d6 0x182434f4cb985ea 0x32f6197836a9977 0x1ec265fc8fb106d)) (q (w 0x31437d815d0646 0x2a404386d90182 0x158422d80b50ed6 0x1c43187d507f6) (w 0x28c1b5822904de 0xdbc0a3817d04a2 0x2fba051c80506b2 0x1af4307839f0742)))) (q (q (q (w 0x1a8c3538a4711fa 0x55c1b9831d0632 0x129c5b084d901a6 0x14e41ac865910ca) (w 0x32fc42988570146 0x54205accab106e 0x2ecc43542518306 0xdbc19a827d10e6)) (q (w 0x1dac18a8359119e 0x60c0c387b102a6 0xde41bb84ca8db3 0x12f4018813e96c3) (w 0x330e02f83e09983 0x3302662c37506ee 0x214c36c8b6101e2 0x32ac41b80b5125e))) (q (q (w 0x1a9236cc7d915e2 0xdca660c60f0aa2 0x1ec2663c01b0022 0x149c4398cc995fe) (w 0x2d436c8ccb8a4a 0xddc1f040b5906e 0x9040df46d986ea 0x333e0468142999b)) (q (w 0x33461bd83750b21 0x216a669c3970971 0x2a8c42f4cd199a2 0x335e299869299ab) (w 0x6a266cc9f710a5 0x2f3c3c74cdb8dda 0x337e1498c5899bb 0x2d466e4ce1903e))))) (q (q (q (q (w 0x3342671c873106e 0xc0c668c1a10366 0x19641a382bd0582 0x6cc65b4ce581b2) (w 0xaf416083030342 0xdec1ba8153062a 0x2d467280d90cb2 0x263206cccab19c6)) (q (w 0xe5c2d04cb78b06 0x1e3c06c8ce099cb 0x326a06cc837016a 0x6c41814ce7894e) (w 0x23fa181c2bd0582 0xc0c40f88ff8526 0x5640aa831b062a 0xdcc3c786591956))) (q (q (w 0x36641b80b501b2 0x14cc18dcce7096d 0x1e3c67180d90f62 0x15ea05ac837016a) (w 0x113426d40d98906 0xbdc4024ce389b2 0x33a61498b3c99cf 0x33ae05a890d10dd)) (q (w 0x12da4b7c96f096d 0x36c0a84bab9756 0x129c6594ced9756 0x2012678c83719df) (w 0x584018814505f6 0x21bc67884b70972 0xac2678c373016a 0xa240634cf3865e)))) (q (q (q (w 0x158c4dd845b10d6 0x213c40289e10ed6 0x58c0b083990062 0xdcc25b84b909fe) (w 0x215c6558ceb19da 0x5842538cd882c3 0x33c43c7837906ee 0x20dc6558ceb19da)) (q (w 0x58e1e488d882c3 0x6c47d8ce310a5 0x58406d80d312de 0x36e655883710ca) (w 0x16a20b0c3c31281 0x148c25e4cd98bfe 0x33b6358865a99d7 0x2d605a886f01b6))) (q (q (w 0x136206dc4a709ad 0x17e2678c4d700b6 0xf2c26e4cf5885e 0x4c29681508797) (w 0x33e62538cf099ef 0x33ee02f828903fd 0x196a67ec447002d 0x179c2cd4cff8d76)) (q (w 0x340e02c84da9a03 0x131a682ccbf10a5 0xf7a683c37906ee 0x1a8a684c57d08b6) (w 0x1662611c69f1846 0x1a2415e4d0b872e 0x343625c84bd0caa 0x12dc27a8b31002d)))))) (q (q (q (q (q (w 0x2d4253886512de 0x9fa687ccbf10a6 0xa643648707194e 0xdac1668b5d0452) (w 0x213c034835906de 0x218c3ea81351a1e 0x2452688c78f106e 0x16b442f4d13894e)) (q (w 0x19bc27d81549a2b 0x1e3c07d8d1089f7 0x345e25389369a23 0xfd20a8c4f702a1) (w 0x14e40514d1988fa 0x2d4253811909b2 0x28e41b8cb3106e 0x344268dc2910cad))) (q (q (w 0x552051c8370146 0x13ec34883151952 0x55600986ad0a4a 0x13ee0518857016a) (w 0xf1c2c181d90b71 0x15dc2178cfc9953 0x335a67ec68d0afa 0x1ab467e4d118ba2)) (q (w 0x32ac25b8bc50c9a 0x14b405a88650306 0x327c051885709f6 0x13ee41b837906ee) (w 0x33c264fc6ad10ad 0x57c3484cfd8c9a 0x33f464f852d0aee 0x215c27d885302aa)))) (q (q (q (w 0x5ea0aac0b50146 0x55429c80fb06b2 0x55641b81470f1e 0x5460098d1702a1) (w 0x94467b86ad0aed 0x5540a88cab0026 0x215c05a84fb10a6 0x46426c41518146)) (q (w 0x337427b84f91966 0x2d84429415590e6 0x13e6078811909ef 0x13e627c8cc5027d) (w 0x13e227dc527096d 0x2f3c3c7801304a2 0x21cc0aa8d0f109e 0x215c41b80b502a2))) (q (q (w 0x149c2bc40a38146 0x20dc67784b6816b 0x5561cb84bc82a3 0x372128c651096d) (w 0x15e608a82a1095e 0x12da5e7c54f0ae5 0x129c4894c9f8956 0x20dc6658150998b)) (q (w 0x219400b8cc69997 0x337612f8636998f 0x17ea1e5c1190795 0x12ac6694cef848e) (w 0x343e2c1859c99ef 0x331a68ec6ad158d 0x131c4294d1f8aa2 0x348e1e185ba9a43))))) (q (q (q (q (w 0x18aa4e4c3331391 0x17ea692c27d08ea 0x12b46784d27848a 0xbe617c865e9a53) (w 0x34ae1bc88d1109d 0x12d4696c4ff0ac5 0x332c42b84a7072e 0x34be61d8cbf10a6)) (q (w 0x174c1978c350d05 0x214c697885b1a63 0x339c40f4d2f997e 0x1982697c6611a5e) (w 0x3544c14ce799ce 0xdcc4c885530cae 0xe641e28cc70b0a 0xfcc5988391072e))) (q (q (w 0xbf404584a707ea 0x1dac22d88650256 0x32fc429866108ee 0x215c6978471109e) (w 0x20122c2cce71996 0x16162c2878f0b66 0xf0c1f9808b1009 0x11c43b5884f0b0a)) (q (w 0x215c697845b08ee 0x161665f88531996 0x16162c2890d10e5 0xb324c8c4af1225) (w 0x1abc4354cbf81e2 0x31a2c2c65b0b0a 0x2caa248c491013a 0xc0a595c8630faa)))) (q (q (q (w 0xd6462c82911712 0xc0e2c288370256 0x216c0e686051721 0x6cc379874b00d2) (w 0xb0437d88051656 0x233c09a831f0452 0x284c14c836f16ba 0x374078835918b2)) (q (w 0xfec18183730542 0x28c00388630faa 0x129c25f861d106e 0x161666888048607) (w 0x13fc29c8cfd09f9 0x11f42b18561198e 0x1e44a083f308b6 0x332c42b80a3078a))) (q (q (w 0x76468a4a13894e 0x1dac14481ff038a 0x213c36c8b9b00be 0xdec1ba83771426) (w 0x16141818ccb10ae 0x338441b8c9b100a 0x25f42b14303906e 0x129c6694585826e)) (q (w 0x213c649885312fb 0x20dc181886b194e 0x20da509cccb10ae 0x2cc4663431b8636) (w 0xc6c68984a70a3a 0x284c6498b4110a6 0xc0c4358ca7109e 0xc0e41b8ccb10ae))))))) (q (q (q (q (q (q (w 0x215c6538b31109d 0x18ca18dc4a71996 0x1aac3184a138c26 0x21ac2278445195e) (w 0x331c253831b11b2 0xfca18dc52f0a3a 0xc6c6824b91877e 0x46408a83728637)) (q (w 0x16a40d189d29927 0x19242c886671546 0x1f541bc83fb06ee 0x32c41bd837510c6) (w 0x32f23eac8370526 0x326e35389d386a2 0x217c30486630a72 0x3274658886b0faa))) (q (q (w 0x332c42b855f106e 0x1f5618d887309fe 0x3276665855f10ad 0x26046494caf89fe) (w 0x14e465984a709b2 0x20dc181878f195e 0xdca3eac7d510b6 0x334c1d0884f09f2)) (q (w 0x291c0518579094e 0x4fa27cc3030f1e 0x324c1d1837300ee 0x51417a8804995f) (w 0x15e427c8caf0062 0x129c4b78a470146 0x332227cc3030f1e 0xc0c3c788370302)))) (q (q (q (w 0x324c48c8372995f 0x1dac239884f11fa 0x15e427c8563195e 0x332c42b80a3094e) (w 0x327429c83030f1e 0x1f5440f88371966 0x28e18d887309fe 0x542181c3d109ad)) (q (w 0xe5c5c240a38146 0xc6e25684d882a3 0x166227cc11b1305 0x33342cc45798ca2) (w 0xfd23b5c6510b3a 0xbbc40247d58926 0xdaa48cc0a3106f 0x149c48d4c93865a))) (q (q (w 0x32be0eb8200993b 0x50c255808115d5 0x201405187d90972 0xddc5238853146e) (w 0xd441b44a3786f2 0x28c41b8a369963 0x3c408d84f6906f 0x179c355868c89ef)) (q (w 0x9643024a378cd6 0x7140eb8cd49967 0x332e04683f49993 0x3336253811b1535) (w 0x23d2668c5250969 0x174466ac5250d5a 0x33861bd83750b1a 0x3322673c1d705c5))))) (q (q (q (q (w 0xda2664c0a306ee 0xb940fe835104de 0xdd42c881a11992 0x246440280a306f6) (w 0x34564f78aa09a0b 0x28c197893b103d 0x24ee48c8d05063e 0x213c36c805f0285)) (q (w 0x24ec42d8837072e 0x152c68f49199232 0x1ab447a86a3085e 0x9144a685250cd6) (w 0x1494356891b11ea 0x20dc05188650fb2 0x348249dc91910e6 0x114c2178cc70aa6))) (q (q (w 0x2c54350868d0a72 0x19ac41b837906ee 0xbbc66482e49a0b 0x213c1cb885b100a) (w 0x3414355886b194e 0x246443988370146 0x17442fa8cac906f 0x25341b5831f0d26)) (q (w 0x21943ec883706a2 0x215c051837b06ea 0x2464439866b1276 0x17fc30a8ca0906f) (w 0xdac29c83510d4e 0x331c3d8832d0abe 0x13fc297851d0a66 0xdec1bb866b106e)))) (q (q (q (w 0x2464439893b10ae 0xa741758d14906f 0x21943ec8837103e 0x13de05184f70146) (w 0xaf241bc5511759 0x6cc4d6491985d2 0x214100493b85d2 0x1fe03f83ec975b)) (q (w 0x1acc20184811851 0x328647882ce9853 0x137426c83cd184d 0xd4c065899e984f) (w 0x267e1658bd9059e 0xfd4227805307a5 0x138c2004cad87d6 0x9640e54cc78842))) (q (q (w 0x243a664c5a90b5a 0x6c3c84d058b06 0x34563cf8011002e 0x5a68fc4ab0d9d) (w 0x2802690c47b090e 0x23c41664d2f929a 0x88a69ac1031a67 0x1a4434682450622)) (q (w 0x22fc0088c069a6f 0xcc01681fa980f 0x214642882b2805b 0x1a02378c4ad0de1) (w 0xa140ff4d39866e 0x1bfa69dc07d035a 0x8c43414d3d99b6 0x9ac22b861a9a7f)))))) (q (q (q (q (q (w 0xcdc69f82b09a83 0xb3c02584ca9a7f 0x10e41dc4d438222 0x351e08182ce9a8b) (w 0x33ca6a4c3ab0b59 0x352e3e68191032a 0x15044cb86ab0fed 0x6344af87309a9b)) (q (w 0x50c044808300ee 0x1ff42ac8d4d0fba 0x1dc35687e480ef 0x307436040778ffa) (w 0x257e137836e8d83 0x35260cb81931a91 0x24a26a7c47118e1 0xba45734929823e))) (q (q (w 0x45c089873095cf 0xba414e8ae51aa3 0x355617489ac9aa7 0x63c6aa81ab1541) (w 0x354e1748d530fe2 0x12ea6aacae50e61 0x1b040914a839506 0xb8416f805903ae)) (q (w 0xc7c18b836b06a2 0x24ec174829d031e 0xa7415e8d53097e 0xba414e8c3705d2) (w 0x1cc40d881fc8d83 0x99416f811d04be 0xa741748929039e 0x24a408e8d5484cb)))) (q (q (q (w 0x1b043f0829d05d2 0xc644f782229aa7 0x2b9c39884af01ba 0x24a41328d5311aa) (w 0x1fc40c786c10fc2 0x1322132c2e9053a 0x1b0635383198a72 0x1f22398c1db14cd)) (q (w 0x12541fa426584ca 0x299e292892e91ab 0x351a6a9c655057d 0xb3a6a3c1950326) (w 0x35560ca8193021e 0x32426abc6091401 0x99613287d106b2 0x13fc2e8831f0d25))) (q (q (w 0x11dc2b1862d06e2 0x1c9c2524c9184fa 0x17fc29c86a4894b 0x356e28585629ab3) (w 0xf3a6aec9070c09 0x4f26afc5b7089e 0x352a6b0c11700ea 0x17fc3134d4b84ca)) (q (w 0x35966af890e9ac7 0x359e0ec83c70b71 0x32826b4c4290b31 0xa8c16f4d6b8206) (w 0x10d412385f89adb 0x1a4429987a69adf 0xac26b8c31f065a 0x35c43e64d73863e))))) (q (q (q (q (w 0x193449b4d7184ca 0x1ff41968d710f4e 0xac413287cd1a96 0x9943e68191032a) (w 0x5040408d509ae3 0xac26bac2ef028a 0x35d40c187a7065a 0x1f340c881950f92)) (q (w 0x35543e8878504ca 0x1f746528d509aeb 0x1f443c28d4d00ee 0xcb43d385331aaa) (w 0x35c46ba87e50562 0x6540c882650f9a 0x1f7203bcd4b0ffa 0x1ff403b8a351a9a))) (q (q (w 0x35c46ba87e51a96 0x35543e8878505de 0x1e1620c851280ef 0x246a03bc0770f91) (w 0x6440ca85251ae6 0x9943e68d4b0ffa 0x35465088d049a9b 0xfbc29c845b0ac1)) (q (w 0xe5c04586a71aab 0x16b43ee85ff074a 0x35443f68d490b56 0x17d44a68c910ec2) (w 0x351c3e487d1166e 0x174434886ab0fee 0xc7c3d38cd70a66 0x1f9415a82b101ce)))) (q (q (q (w 0x64c03b866b1a9a 0x6443f8818f032a 0x1f346a587fd032e 0x24dc3d3407784ca) (w 0x352c3fe418f865a 0x65e2c189108327 0x1a523b0c1151321 0x17fc4ed46958bde)) (q (w 0x1f2627f84b68f4f 0xac23e8c0810285 0x1f340c88195031e 0x1dc3f084a704ca) (w 0x13dc3c740778326 0x64621a8cee831f 0x2bb20c9c6ab1aad 0x129c67141958d66))) (q (q (w 0x13de2e08cc684cb 0x23a23c7c2ef1ac1 0x19ac56447cd8a3a 0x1f862068c288fbb) (w 0x256a3edc6b30fb5 0x89c5c647e58016 0x1fc613c8c168fdb 0x1f923fbc4ab17c1)) (q (w 0x22c3bf47e580f2 0x1e43fd47fd9032 0x39459949119032 0x107c1c6495b80ee) (w 0x1cac38b838c9323 0x2b260d282b493b7 0x1972576c6ad1339 0x3dc265465d85e2)))))))) (q (q (q (q (q (q (q (w 0x2cde1d58b338946 0x1dc13f8b2b0e15 0xc2418582ca8e17 0x93c4f185aa8617) (w 0xeac2d449e384a6 0x2c2a5c6c5811657 0x2f8626383df093e 0x195a60bc1030265)) (q (w 0x1040e54c298cd6 0x33be07b84c8998f 0x1bf435f853b0942 0x351e03b838d0e26) (w 0x352603a81d50401 0x16326a5c99b0979 0x353632183870baa 0x3546084829b059d))) (q (q (w 0x27826abc3ab07bd 0x150446f4d618a16 0x35ce28586829ae3 0x185c2dd4d758ba6) (w 0x35e634b86569aef 0x1eca6bdc5d316d5 0x26ac5394d7d8226 0x174c2c949ab8ba6)) (q (w 0x16f42e58a569aff 0x11dc239888294af 0x93412c862a9b03 0x246614e89189b07) (w 0x1fa565cacb0fed 0x1514264407f8732 0x1c941dc4d8581fa 0x362632884ba9b0f)))) (q (q (q (w 0x362e2b084190abd 0x2b520a4c0770291 0x1dc35f4ad580ee 0x1b0e03b86c28d7f) (w 0x1b12366c0770d99 0x1dc36546c580ee 0x1c0e03b87028d97 0x1bfa382c0770e09)) (q (w 0x1dc36446ff80ee 0x1bee03b86fa8d93 0x2b6a109c0770425 0x1dc4924adb80ee) (w 0xcee03b833a924b 0x2dda5a8c07716a1 0x1dc0044b7780ee 0x178e03b85e28013))) (q (q (w 0x313207fc07701fd 0x1dc63f4c4d80ee 0x267e03b899e98ff 0x34f2428c07710a1) (w 0x1174492407780ee 0x36361cc83f09a7b 0x363e36586f70399 0x1e14393c7270e79)) (q (w 0x222c65b888c9b23 0x1b2c3814d9390ee 0x1b2c37b81ca9b2b 0x36660658b671b2f) (w 0x366e23c82771249 0xb8a6cec10d0991 0x160c5824d9f91c6 0x90411a86349b43))))) (q (q (q (q (w 0x1b435f86d09b47 0x6a436586ee9b4b 0x1bfc37a81ca9b4f 0x36ae238862a9b53) (w 0x6c00880170f65 0x1b342004dad913e 0x12bc08e84d89b5f 0x80c01781fc9b63)) (q (w 0x91c12281709b67 0x277e0cd89de848f 0x143e37e87370a1d 0xac415980271b4d) (w 0x6ee0dd85a09b4f 0x36d610a821d0695 0x27726dbc1a30561 0xf342dc4db985d2))) (q (q (w 0x14ec3954dbb83b2 0x73c4da4dbd8a7e 0x2a4a4dac2e505c2 0x25343534dbf85d6) (w 0xa4c08182cc9b83 0x371607e84c89b87 0x16d26e3c053079d 0x1c426e4c5b700ba)) (q (w 0x342a6e5c113022e 0xc0a685c5cd0b92 0x23d26e6ccf9094e 0x176c4924dcf8a4a) (w 0x374e0708b509ba3 0x375646f8d0b1101 0x1c326ebc5570d4d 0x1c3614e85cd0b9e)))) (q (q (q (w 0x1f026c3c6cd1b0d 0x27da6ecc8c719ae 0x211a6edc2cf0c8e 0x7140eb83a5141a) (w 0x2dfc44885b70b6a 0x1a325bfc5cb0b9a 0x166a6eec5c90b9e 0x4540a141e983d2)) (q (w 0xfcc24a828e9bbf 0xa7417582be9bc3 0xa741758c649bc7 0x379e1a8895e9bcb) (w 0x87c45589170b35 0x245e2e685c90442 0x2c162e685cb1609 0x2ca60818b2913ed))) (q (q (w 0x25ce2e585cf12e5 0x173c197832d1bb1 0x33426ecc31f0b92 0x9bc4b24cd1894e) (w 0x37a458288469bd3 0x2a9c6f04deb902a 0xaf40fa82c09bc3 0x37644bd4ded863e)) (q (w 0x37c61ab89249bdf 0x172c2e7854f0d4d 0x37d66ec83709be7 0x1c426ebc3511bad) (w 0x41c3664df78362 0x10f43608d9d0802 0x18fc332802b083a 0x2dac341862d0c52)))))) (q (q (q (q (q (w 0x231c2e98b3f14e6 0x155c35986ad117e 0x173c35086a70a72 0x16fc208840d0b96) (w 0x1604448826f10ca 0x9bc6588deb116a 0x1b061488868887b 0xc7c48c88471bda)) (q (w 0x20bc48b8891087a 0x8cc2c7443d9bde 0x37dc1004cb1845e 0x474174829d1252) (w 0x211c174829d05c6 0x10f46f7882f1bd2 0x46c09a879e9253 0x367614e82e301e2))) (q (q (w 0x7e46ce8965108d 0x20bc21e892900be 0xda20fcc26f1bde 0xcac382443d865e) (w 0x6c410049298642 0xccc4924d9d8102 0xd4407882e69bdb 0x31b61d58c6c9bdf)) (q (w 0x2a061da81111501 0x20ba0fcc1f91029 0xd443504df59bea 0xd8a6fbc5cb0b9e) (w 0x87c2a78df309f2 0x7c40f24df98442 0x17464541f180a2 0x340a0f1c1e503c6)))) (q (q (q (w 0x2b946fa4d0380ba 0x296c26d871105b6 0x340c0f781e707a2 0x9bc206821f03c6) (w 0x78e2538deb03f2 0x7e40e2854118d9 0x7a216dcdeb116a 0x7a60fc85cd0b92)) (q (w 0x7a414686b30d3d 0x22ac32184c70a72 0x173c10d8aa50b5a 0x7e40e2821f0b96) (w 0x227c6f588b50756 0x22040f1889105b6 0xa2c039828c83c7 0x78c0f2805d0436))) (q (q (w 0x1ce10f8deb03f2 0x86c55183a51bc1 0x78c10f81f1038a 0x22ac6f588b503f2) (w 0x1d4a0f2c07303d2 0xa36302828b8e0a 0xdbc1848cb104b6 0x86c147861d06e2)) (q (w 0x160413785bf043e 0x22ac5518a5f0882 0x37ac45a807303d2 0xdb2147c1f9038a) (w 0x138c18f892506aa 0x173c2b185611246 0x110413788650b7e 0xfcc22d8a5f0c06))))) (q (q (q (q (w 0x231c2c685d50bae 0x78c1f88385167e 0x2a8c1d2821f03e2 0x7e40e281e5113e) (w 0x16041478289117e 0x22d403981e91156 0x1741e840739bd6 0x7960d082b083c7)) (q (w 0x197a0f4c6031249 0xac6a341f185e6 0xa3e13c892483f3 0xb6e66486cb0ded) (w 0x248e33082f71029 0x205417888cf108d 0x231c491882f065e 0x2caa491c661121a))) (q (q (w 0x22026a3c8d10c86 0x191c4684d4b9a96 0x195434484b69bc3 0xe1453d4deb8586) (w 0x37ee0708c4c9beb 0x3fc37f4dfd81d2 0x380607a81309bff 0x380e2c8820d0b19)) (q (w 0x1322702c2950561 0x173c64d4e0781e2 0x7ac4484c9b8b96 0x352a0f5c6771246) (w 0x245c2c381eb0756 0x13fc64d882f07aa 0x1e7c2b185610a72 0x172c31a845b102a)))) (q (q (q (w 0x7ae45f80730b92 0x2c142db8a1f108d 0x22d440a85cd0b96 0x1d0a0f5c79f03d6) (w 0x1acc44f49178d92 0x33220f5c8bf03d6 0x16045c184c50206 0x1634070820c898b)) (q (w 0x1841c686cd0b22 0x131409a81310042 0x1bdc38b892f1122 0x1ca4200872b0dde) (w 0x342c455858115f6 0x158427f85010a0e 0x220443285bf0ac6 0x8345bf88b4841b))) (q (q (w 0x124c24b889f0ef6 0x17242e5863508b6 0x22fc40a888100e6 0x18ca0f5c79f03d6) (w 0x22fc2e485cb00e6 0x1aac45f41eb83d6 0x231a106c1eb118e 0x172410681eb1b9e)) (q (w 0x158c27f8ddc892f 0x18dc22d8497113e 0x1cc2e485cb041a 0x7ae0f588c7117e) (w 0x119c1c38b7d0ac5 0x18c3618708841b 0x15d224bc27f00ce 0x172466a44c5892a))))))) (q (q (q (q (q (q (w 0x15842808b18960b 0x4043664b7d8abe 0x346c59e4c9b81ee 0x2cf62e685cf094e) (w 0x352e33383270cfd 0x37764638b05113d 0x22704c3511be5 0x10c2518e0b8042)) (q (w 0x1324098832f066a 0x272c07e8371099a 0x38363cf8ddd10ca 0x10c25180210d89) (w 0x1bfc26684c90262 0x16fc4e58b9901fa 0x9e46ee879f10ca 0x383670681eb04e6))) (q (q (w 0x38344488e09113d 0xcbc48c882e9c13 0x383e40a836b063e 0xb32708ce091bba) (w 0x346e4c180f11a36 0x384e2e685cf094e 0x3856199827906d1 0x224444f854f1c25)) (q (w 0x382470888471c1a 0x18ac11686269c13 0x16a402581f89c1b 0x2dac2c08a5f0b1a) (w 0x22ac0fcc8650b7e 0xdc431186251a16 0x173c4488693063e 0x157c27f8d8b0b92)))) (q (q (q (w 0x1584238888108c6 0x24bc70481eb0f3e 0x11c44408b7f116a 0x20542af856109fe) (w 0x231c3cf8e0903d6 0xd4435e86a08b7f 0x156430e85cb0b9e 0x248c70485bf0cee)) (q (w 0x16fc70785c983d6 0x19f428381f896ff 0x169c1d888ab0ba6 0x295c45a89971baa) (w 0x13240e283a50c7e 0x86c0818ca1099a 0x16fc2e682210fea 0x211c0f58e090f3e))) (q (q (w 0x172459e41f996fe 0x2dfc42381f91122 0x108431341f98f3e 0x172613989248b7f) (w 0x40c02180411bb5 0x37742a081f8967b 0x173c1ac8d1a96ff 0x129c0fc85390b9a)) (q (w 0x2dfc448870d108e 0x173c6ec8a308e1b 0x28c60fc85390b96 0x26aa386c70d105e) (w 0xafc18f88ab0342 0xba414e89191276 0x2dfe0f5870d102a 0x25ca685c6fb0de5))))) (q (q (q (q (w 0xcd400449738a72 0x2cf44b9836b164a 0x40c09881350042 0x7e44328b7f108e) (w 0x2244417870d0f3e 0x19f420c86268f3f 0x28c43cf48658bb2 0x7960f281fa8f3f)) (q (w 0x25ce21d843f07bd 0x384c4234a31870a 0x14e46f9835116fe 0x2dfe3cf889f03f2) (w 0x2492685cd0b0399 0x274c6f9486590ca 0x227c3cf8b7f105e 0x1af434f479f8e1a))) (q (q (w 0x14e430e85cb0b9e 0x1e7c2ac867703f2 0x7ae49181eb0e1a 0x7aa0fcc06f027d) (w 0xfa42d0470d8282 0x248e0e282d08f3f 0x22025bfc183069d 0x2340e288b5154a)) (q (w 0x7ac0a182e319ce 0x5145bf82c29103 0x22046e580810362 0xa7440a893b1156) (w 0x7ac110821b05d6 0x2bfc3e0421b960a 0x1c423e0c1eb0306 0x51451a80811596)))) (q (q (q (w 0x1f0440a82f518c6 0x2c14463821b108e 0x1dea10dc89f03d6 0x9f46e58055187e) (w 0x15ac2b388bf0e1a 0xd446fb86a70d66 0x2054177836b06e2 0x173c58288c7065e)) (q (w 0x7ac039821f0b96 0x20844234055905e 0x86c417889f00aa 0x22446fc81ea80ab) (w 0x16aa02ac89f00aa 0x173c6eb40738c7a 0x12fc208840d0b96 0x2baa10dc0550ab2))) (q (q (w 0x2b9c6e586570956 0xbbc2e687f50b9e 0x103640a829d03d6 0x20bc10d8dd906d5) (w 0x23c4434421b881a 0x10462a0840d821e 0x1522b3c50717f1 0x86e10d88470822)) (q (w 0x1b122e6c25b0c55 0x1b7c076470d8222 0x72454047118d7e 0x95412d85aa8ef7) (w 0x1fd60d081fa8f83 0x224440acbeb125d 0x249202ac0550436 0x18b2417cba508ca)))))) (q (q (q (q (q (w 0x173c35348478466 0x172e02a85390b96 0x14e410d89831121 0xd8c2e5405580aa) (w 0x15408d8221043e 0x1560f5821b1122 0x2c520f5c0fd0261 0xed4265421b8d5a)) (q (w 0x88664d86cd043f 0x172e55184410c09 0x19fa2e7c5df0cfd 0x189c45e48818cce) (w 0x227e13e862c9123 0x22ae19581a3056d 0xfaa2e7c3330b9d 0xbac17148b58926))) (q (q (w 0x231e1928880917f 0x2132540c1df0b71 0x22fa582c7a505d6 0x171432448bf853a) (w 0x11043134b7f8b8e 0x2aaa5fcc4390883 0x10842f24c3f8c12 0x372e1938e049a37)) (q (w 0x37561aa835b0dfd 0x5f612a825702f9 0x192212bc68b0b3d 0x253458a430f861e) (w 0x1a343fc88490bea 0x375e02a866b17d2 0x376635686ab1141 0x37760ce819b05bd)))) (q (q (q (w 0x2eea6f9c6090d41 0x45c3d94df78b06 0x381608b874e9bf3 0x22f2704c64b0b31) (w 0x185c5764e0f9bee 0x2c8e0848b229c23 0x20a44158df71061 0x22a470788b29c27)) (q (w 0x56e0ad836a9c1f 0x2692111c0550445 0x1541a049a580aa 0x279e02a89e68683) (w 0x26fa4d0c0551341 0x1544a149bf80aa 0x253602a894c9287 0x2a624d1c0551345))) (q (q (w 0x1545504a9980aa 0x2b3602a8acc9543 0x4257bc05515ed 0x15400b401180aa) (w 0x6e02a801a802f 0x2f9a461c0551185 0x1545f84be780aa 0x2fbe02a8bee97e3)) (q (w 0x2ed2617c055185d 0x15454b4bb580aa 0x34de02a8d36952f 0x3482697c0551a5d) (w 0x1546e04d2180aa 0x277e02a89de9b83 0x181a02ac0551369 0x26d6313862d04a6))))) (q (q (q (q (w 0x37e270bcb471189 0x3c45464df98226 0x386e00887d69c33 0x17e270ec3570e05) (w 0x10d63498435048e 0x387e008801b0eb1 0x5c2710c01b0e9d 0xe942654435886a)) (q (w 0x350e1498d429c47 0x386a712c08d0fa9 0x166a713c01b002e 0x1ce2714c1af0bd6) (w 0x2462715c0110036 0xa7c56c4e2d9532 0x38c671682bd1c5f 0x1a0a719cb671991))) (q (q (w 0x19041584e35865e 0x38e630489be9c6f 0x388600880171c41 0xac46d3822706d1) (w 0xc8419587029c77 0x38fe19a87aa9c7b 0x3452720ce370d01 0x185c30a8d370a52)) (q (w 0x19ac3c38aed162a 0xeb42654e438d5a 0x6740cc82be9c8b 0x39262ff86a49c8f) (w 0xdaa722c1111c89 0x6cc6874e4b864a 0x6c46fc8aa09c9b 0x3012550c7e70356)))) (q (q (q (w 0x292c1714c05929a 0xd044844df98336 0x18409a4e4f8d5a 0x394e1aa89249ca3) (w 0x88a498c1171261 0x326272ac283050e 0x1ba40d44e5781fa 0x396e0d98db89cb3)) (q (w 0xecc0bc814b0801 0x113c34f4045808a 0x280422985568297 0x253402a43b3962a) (w 0x6c00b801c80ab 0x24ec44c4e5d8022 0x10a41f74e5f904e 0x1ab435988ca9cc3))) (q (q (w 0xa7455082be9cc7 0x124c31c4aa185ea 0x3816702884c9ccb 0x399e2fa83490d25) (w 0x2fa26dbc32b1b6d 0x39a633588a11bb2 0x1d7a735c2a519cd 0x18ca3afc183030e)) (q (w 0x38aa736c609050e 0x5c70f4e2b802e 0x39be14e8ce69c3f 0xd5c738c27306dd) (w 0x339c329890e9ce7 0x39de12a81cc9ceb 0xb7a73ccd511646 0xfc1f04e7b83ae)))))))))) (q (q (q (q (q (q (w 0x20fa73ec3ad0996 0x339c3f74e5f9cbe 0x179c7044ce7833a 0x297c3cd4e0997d2) (w 0x39d273fc1c503ae 0x1bd439549499292 0x3a0e20c83de9d03 0x7140eb85ab1165)) (q (w 0x22a2742c5c50b86 0x3a1e0d081b316aa 0x25326afcd5f0b71 0x3a2616f81fb046e) (w 0x2532745c1010d95 0x1aa44844e8d8356 0x27d60d789f49213 0x4c2306c60d0b6d))) (q (q (w 0x184c31b4e8f8206 0x184e4d1868b0506 0x2862345c6b917d1 0x1d43a749e593ca) (w 0x10bc2fd4e918102 0x279c1614e938b36 0xb0c19f8ad89d2b 0xa7c0d5822295b3)) (q (w 0x133274bc2bd0586 0x16aa74cc53f0762 0x374274dc603038e 0x360c6c74dd18bb2) (w 0x3a760208d8e9b07 0x217274fc61515d9 0x3402750c54b0aa2 0x1a43b34ea38b06)))) (q (q (q (w 0x3a9e0c28ea5826a 0x3aa611189df0c19 0x3aae28c85291c4d 0xf4a756c3a5098d) (w 0x3abe1f883f5088a 0x36ba758cc9b0801 0x29841bf43ad875a 0x3ad60e282ce9d67)) (q (w 0x178275bc19102e1 0x336c6ea4917922e 0x3ae63628dd499b7 0x18ea75dc48d0af9) (w 0x45c3a04ebd8912 0x68c4924ebf8226 0xed41d88dae9d83 0xad419581a89d87))) (q (q (w 0xa041114ec58566 0x1bac3694281850a 0x308613e8c209d8f 0x393a70ec3531c39) (w 0x8c15b4e4f8a5a 0x3b2e23983e29d93 0x3b3608083b5149d 0x34da767c3410d21)) (q (w 0x2c547218e110a32 0x1672708c7870cd6 0x34043fc4e438342 0x114c58a4d018332) (w 0x2dda768c66b0d42 0x182c2dd4ed388c6 0xe6c0de859c9dab 0x3b5e02c85b88737))))) (q (q (q (q (w 0x3a8a76cc6170b6d 0xefc2dd4ea38366 0x4400b87409db7 0xefc76a4edd8036) (w 0x39b62f78e6c9dab 0x277e11189df1db1 0x18ca4d7c393135d 0x34ba319c5ef046e)) (q (w 0x3b661a083490c22 0x280276fc6171a5d 0x14d43464ee18c36 0x3b4477045358be6) (w 0x3b8e27f8d369dc3 0x4f2772c3110695 0x9cc71e4ee78302 0x1cc630b87309dd3))) (q (q (w 0x36fa0f4c60103d1 0xbbc4984dbf853a 0x39be1748e6e9263 0x20da6a4c2ef1a91) (w 0xbd46ce48378d5a 0x3bae0c384c49b3b 0x178a680c19f1a01 0x12846c245e3845a)) (q (w 0x361e1bb8d869b0b 0x3a5a6fcc19d1bf1 0x1aac76c42bb8576 0x38be14e8e2e9d2f) (w 0x3742716c2e91c59 0xddc7614dd18b82 0x7a62e181e89d87 0x39e24f1c1c713c5)))) (q (q (q (w 0xbd47184e79800a 0xaf432a84b69c63 0x384276cc3470a66 0x1adc32d4e118d5a) (w 0x3bb632782e68d6f 0x242a777c05b00a9 0xa2c3034b2f965e 0x1b146de855e8517)) (q (w 0x160c30a886c8c0f 0x3bce59e81349de3 0x152c461801b1c35 0x1c1277ac5511c37) (w 0xaea77bc27904e6 0x25340c942bb9346 0x18cc3474ef99762 0x64c304894d0bde))) (q (q (w 0x2532319c66b0d56 0x1a3e35581931cda 0x1a3e347819f160d 0x88a736ce970f79) (w 0x2eea596c9a3165a 0xe0a77dc19b033e 0x3bf600b801b0022 0x3bfe32982a313bd)) (q (w 0x3c060eb894d05be 0x220a603c54b180d 0x1582781c7a1011a 0x3dc0984f0587b6) (w 0xadc0d288509e0f 0x139426348ab9156 0x139639187291a8a 0x351628e852f1c55)))))) (q (q (w 0x2b063358ac111e9 0x32ec4a6853917d6 0x1e225f5c66b0326 0x3ba41b74f0983d6) (w 0x10fc6c34ee986d6 0x3c3618f891a9e17 0x7f46d982410385 0x2f5e28e8bd69b67)) (w 0x359212fc25f0445 0x37bc1b54d6583ae 0x285e1968a170262 0x3c3e2c181b512f1))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,6789194545579405975685),(34,67792777953207720921612099411744309255),(42,6789226072426266509462),(57,67627347927078),(59,32040223829836485148057604),(63,936859236700397701),(72,7379454324941129851014),(74,4612140924325849178129),(77,8117414164280642871441),(79,108313439240333),(81,1491011),(90,9445746397715199426717),(108,9445746397715132317841),(109,14899929286),(127,14647012062339038109700),(146,117659959230615),(147,968375087236669593),(148,117659959222405),(164,262466865186185465618499870747),(165,1153058958460182727),(167,9224371956933029240979),(168,125908847091913),(170,15369732297),(171,119859250946199),(173,51131451678741),(176,1040449725181534344),(177,127008023134415),(182,66498963705999737239085202),(190,51680200941594),(199,548888),(200,138554573168781),(201,139104396042430),(202,132506252443855),(203,8523427204579471057065),(211,1315079681447600132),(212,1315106069726666756),(221,1062975419295572101),(223,810742502202318980),(224,1026915284316102788),(225,1026919682631049348),(229,1324087980348203014),(230,1324114368627269638),(240,819750800968704134),(241,1035941177416278183),(242,455615133428830154069354389554),(243,1035927981531652230),(244,279808000370424893023302664236),(245,5838675988),(248,140754199961753),(252,720660063086321799),(262,454917444944371785),(265,1806001728584532012),(269,139103322226878),(271,463918595878076423),(272,1012666085185398941849200246788),(273,102266259734690),(291,1067474069577007261),(292,132506655146182),(296,1859804),(299,76473007717346079250292900),(303,860289795288826018),(306,14430101654),(307,8523413684433464918150),(320,837766848812695697),(325,33551602663459632861003820),(326,33854018603818425759678508),(327,2292174755704676234238832587186222),(340,100067639189659),(349,9334881263145949929634),(361,1121527164602957921),(365,255045269358210332626765529092),(380,140754199945369),(385,69521425950599287018160262),(389,33539064520742),(391,441397847687389234),(395,75867068878839691840135330),(396,122601385639958),(397,122060489285782),(404,68725651234845),(413,307041168527758110209454997532),(416,1139514621251829917),(422,1135011022027194523),(441,80273342496835),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(454,1459208065542299652),(455,1459221259950268420),(461,1031448572972146821),(465,1026932878649892996),(468,508963389319012425),(470,17614096576439607659686152916426702852),(473,9445872499604948959422),(475,12027664488512367419398),(476,12027736546106405347334),(477,12027736550504854511622),(485,999917328669024391),(487,963883583378350214),(488,1035941177416278150),(489,1035945575865442438),(512,15053020595190753755202),(514,923326993851793540),(516,932334193106534532),(518,6308945975),(519,986377388634980484),(520,6510272567),(521,119860593524899),(533,4868332964281059952614886513688712),(538,626473226597592430476898074781),(542,68723637919792),(544,508966136890122311),(572,2271892346101135253292025345753104),(584,72845344589573134576918664),(587,18610672720312785016853349397329739785),(594,262470492332655769768214151186),(610,8302034753246343725201),(615,423386198426673174),(626,4516045199375589387113056489969447148821430278),(635,15053034108739421585474),(636,122060220588185),(637,15101214877),(647,262472305979671133941301526556),(666,9445872513899338244253),(691,68725986926609),(700,129757741736132),(706,7416473876490692534292),(708,37782953708079925550268453),(728,16711606425),(729,16711491737),(735,508967237274173517),(740,2292174755704676234238832587186220),(741,110620845065367270690504742),(742,508950742586228783),(743,68727664844845),(752,13429734148748914294828),(753,37480832969660160073408558),(754,13429788191944442740780),(764,1080994217999302828),(765,1135039063399170220),(766,6510215247),(770,1648379043718479918),(771,2150175606163202355626892318523396),(774,1085494518957334694),(777,42540427911500931567403969048862859426),(781,1080995317645164718),(793,1139543212379529378),(814,140754199961769),(820,1801508028924248122),(828,563009333827764284),(837,9335178533710396661980),(839,1139543212379529385),(842,9445872508950931800237),(859,16980582625),(863,1751936540138848260),(864,12013199415),(865,1769950938648330244),(866,1787965337157812228),(867,103912238432348),(868,1751958533056086060),(869,1823994134176776196),(870,1842008532686258180),(871,945855437886111891),(874,3252489),(875,3350793),(876,4899495944),(877,3318031),(878,3350799),(880,68725651431484),(882,3350805),(883,3318043),(885,3219749),(886,3252517),(888,14698602694),(890,3252519),(892,3350823),(893,1769972931565568044),(894,14352044320389790793794),(895,1783483730447679532),(896,14499618272979467206722),(897,1819512527466643500),(898,1842030525603495980),(901,2271773491464582780496249394085892),(902,119989097627488584571437060),(903,3691192328),(904,19948309149407446254534660),(906,3219781),(907,3252549),(908,3285317),(909,3318085),(912,3252551),(913,3318087),(915,12876304794493026664514),(916,14942340130748496445506),(917,14610298737421724516418),(918,3219805),(919,3318109),(920,127008962437295),(921,127008492937417),(922,80273342496875),(924,92368775725188),(927,1026900988382969956),(928,900800198816596040),(930,3285357),(935,1134987379439861884),(938,1080944183911415920),(939,963850593599782998),(940,819735405523927094),(941,1035908187637710950),(943,1013398437112283152),(944,1040449724912705683),(945,657604719426961424),(949,8449559153044570308740),(950,54429382639636),(957,56630687752199),(962,12839492372788973019164),(967,824251651280019591),(968,684627416702812184),(975,8707894637619850805385),(979,1085497264380436561),(985,1008886589873487968),(992,56631426015279),(996,1720413),(998,2072795),(1000,828755250437603461),(1002,1085491218744901768),(1003,810728206269186100),(1005,139104395993250),(1006,138001058799772),(1008,1135039612551176399),(1010,69823878703367138647023751),(1012,1121527164602958023),(1014,68726255132717),(1016,8389533741),(1018,6789194545579405934629),(1019,15302459539),(1021,1116972980930379896),(1022,1117003217701371920),(1027,1139534414273069190),(1034,14429200478),(1040,5838921781),(1047,2150175605558518084890695901216785),(1049,136901614051380),(1051,139104395993295),(1052,138548934582325),(1059,508950742452011053),(1064,2150098844208105591415719610859524),(1066,125908041670792),(1068,1085493419378811016),(1070,1117012568181407864),(1072,60755274673633356132974724),(1074,170161456479589615759885613378070143942700),(1075,9150409303414520447096),(1076,5838921778),(1078,136905171460322),(1080,101715094102070),(1082,9445818464106740195533),(1088,68726724984891),(1096,1080924390957080656),(1103,62129655382033),(1109,262473816140686350512724017158),(1114,1085491218744918212),(1119,824258248752439446),(1121,123710025072775),(1123,8389492795),(1127,491575),(1128,463922444504809545),(1129,463924093772251215),(1130,1013420430231478408),(1131,53332152991766),(1132,118211594543302),(1133,463918595274473480),(1134,463909248217432086),(1135,463922444504735766),(1136,68725987065933),(1137,130857387319462),(1138,72544293883936524698296489),(1139,140753462083795),(1140,1802459),(1141,8117549265122436989068),(1142,40133852315665),(1143,67624126308374),(1144,51682885394454),(1145,2056412),(1146,140754468831452),(1147,34088551882774),(1148,47832917008437),(1149,5839020087),(1150,14094508165),(1151,30240126771225),(1152,45633289560089),(1153,53332152991769),(1154,60480052568134),(1155,13540387581146570522690),(1156,139104932823228),(1157,140754468831420),(1158,2072825),(1159,1040455772025577641),(1160,9150490364358582894712),(1161,1040449725517078678),(1162,139102315454665),(1163,277331515939669825596911108140),(1164,103366375415977),(1165,139103322210492),(1166,130854635397215),(1167,14765629641),(1168,30240126828564),(1169,91813382119446),(1170,262470492037476332793191841836),(1171,1085498914319466658),(1172,1842030525804879918),(1173,103366442524819),(1174,7933005284632488460420),(1175,1802455),(1176,855784545856987271),(1177,55529901023268),(1178,140754468380829),(1179,16980263069),(1180,68727664902197),(1181,125906363785385),(1182,101715093667892),(1183,833251703238606876),(1184,112713432350856),(1185,105015844151461),(1186,9445872508949925167261),(1187,13758963869),(1188,571989053461507392895953584260),(1189,1071983718196240553),(1190,105015642783906),(1191,990899682778980516),(1192,16980582584),(1193,1013396238090027144),(1194,950360688727212182),(1195,16980385980),(1196,59380406312996),(1197,14942159953224739758086),(1198,9445818464105330745541),(1199,1450046),(1200,101166009729078),(1201,1040445326731427912),(1202,450608),(1203,29140413816852),(1204,30240126771220),(1205,7583752209),(1206,32989040254996),(1207,1720525),(1208,14094467165),(1209,52232104517700),(1210,1017935026519163058),(1211,3691421734),(1212,125909249327237),(1213,1450044),(1214,15369691337),(1215,115457110523964),(1216,15369650309),(1217,14899929238),(1218,1076486768202145926),(1219,4026982448),(1220,8389001245),(1221,7583793169),(1222,125909249630372),(1223,1017933926403367090),(1224,1459226207484157956),(1225,4612122900580148682777),(1226,34088551882790),(1227,62128917299273),(1228,1121496374854353048),(1229,108307264643142),(1230,140754468847838),(1231,17614360195764021198591594200123359236),(1232,9298240002969432588484),(1233,1139514621721690274),(1234,9298240002969432588421),(1235,508960089106333764),(1236,32989040255012),(1237,563012082606768164),(1238,101167352160420),(1239,1139536614974398665),(1240,101167217918013),(1241,1126024165750956215),(1242,13503525628093758308430),(1243,8855464076159572877366),(1244,8855400994427634491478),(1245,62128917282889),(1246,1153054011731607725),(1247,77380550699847784177729740),(1248,138000387637410),(1249,8389042224),(1250,8855247856646000025652),(1251,30240126844950),(1252,68727664943149),(1253,5838675976),(1254,10133643272),(1255,14026547292),(1256,8855464086055177527368),(1257,12818817077),(1258,1067478469435760772),(1259,1085498363892047953),(1260,563017029805252677),(1261,262470492037476336092465086468),(1262,846777897297813668),(1263,8523413677835724071074),(1264,53332488560657),(1265,56628540219439),(1266,4612194984565687418948),(1267,851279847053607069),(1268,563012082607030332),(1269,141303955292272),(1270,9194119188),(1271,101167217918125),(1272,8117414157133615865989),(1273,756683907134595081),(1274,1139536614974136489),(1275,391858252256043033),(1276,83019436843078),(1277,14966071388),(1278,30238247550983),(1279,5838921766),(1280,140754468847806),(1281,29138735923205),(1282,40133852299269),(1283,900812292034928734),(1284,16711590057),(1285,391851654179504150),(1286,391851654179504153),(1287,47833453846550),(1288,109407917236249),(1289,9445818463005751771311),(1290,563000534983155732),(1291,6752255957654843891732),(1292,563017031214735452),(1293,562979093835128857),(1294,563003283292266521),(1295,11207630873),(1296,122608969900183),(1297,562980193548083225),(1298,29139004497928),(1299,15369732229),(1300,16711483516),(1301,124258908332187),(1302,137454121574547),(1303,1564732),(1304,108308271325257),(1305,563017031214342189),(1306,905324691513933977),(1307,139104396026076),(1308,62126568210449),(1309,51682885550135),(1310,9298019301845659697308),(1311,16711590041),(1312,1153054011731583152),(1313,125909249663140),(1314,1802309),(1315,1761476),(1316,136904231526496),(1317,117658684162199),(1318,60480052420678),(1319,495452589698629654),(1320,508946894765105169),(1321,127008962560166),(1322,117657945956485),(1323,69823804902881143901438114),(1324,1013428127752904902),(1325,118210789040275),(1326,14430027926),(1327,60480052568102),(1328,896317493198864519),(1329,8117414164280978440349),(1330,56630419439654),(1331,16980386007),(1332,569516195697485668369336287366),(1333,67627347927110),(1334,9445746396615486808224),(1335,16980386002),(1336,9445818456958974943392),(1337,563017031214735420),(1338,1071983720075149383),(1339,1040455769877504071),(1340,14093983877),(1341,1605725),(1342,14765072517),(1343,508946894630821896),(1344,1040455772025577607),(1345,990907373521223716),(1346,6510313559),(1347,9445872513900143747260),(1348,127008760733831),(1349,124806919266468),(1350,463918595878494230),(1351,495452589698654246),(1352,1135011021691650204),(1353,1031425481885761669),(1354,140754267127919),(1355,77379443638467942919012514),(1356,77380587359119061139497122),(1357,123709488251030),(1358,9482639885311252045960),(1359,508966136420106257),(1360,8264965603270832889952),(1361,56631627399206),(1362,463926292795432998),(1363,1085491218744918152),(1364,140753461821619),(1365,130857387729094),(1366,8892371098750474584199),(1367,62871559093858647918919702),(1368,1135007172124975158),(1369,9445818455308029493410),(1370,905331838540906661),(1371,140754267390015),(1372,1153043558652370966),(1373,125355601207437),(1374,16711606441),(1375,68725987065885),(1376,140754468700333),(1377,77380587633869427754893516),(1378,633901773527709959895014596805),(1379,1153060608935756001),(1380,454892702778163205),(1381,900821092691943571),(1382,6789226075725002719382),(1383,3557163037),(1384,4612194980715517313041),(1385,563012082606874641),(1386,2048766033420227578026672261546020),(1387,8486403092793753395252),(1388,77380587507737848775614628),(1389,119989355976491107170304004),(1390,14942340133497879494722),(1391,1080963973643952181),(1392,1080963978207559767),(1393,7583809553),(1394,828761849185247365),(1395,100617462030469),(1396,98966516506685),(1397,522466313918402277334697787524),(1398,139104194666718),(1399,950367834143244420),(1400,120957151789188),(1401,109963377180735),(1402,633901773896658357116427010258),(1403,8892371076209278525576),(1404,132506654761126),(1405,56631426293839),(1406,824251101054427268),(1407,8389058589),(1408,6752319063033396625460),(1409,3691421725),(1410,9297992278594801811480),(1411,1085494518957400233),(1412,1085494519158726825),(1413,14765670469),(1414,1548336),(1415,563009333827960868),(1416,508960089106317320),(1417,62128917282893),(1418,140754468716734),(1419,828755251309903921),(1420,123314603042287727034376258),(1421,508967237811044429),(1422,6510313563),(1423,140754266480735),(1424,7584178224),(1425,47832917008403),(1426,34088551653395),(1427,9150589481488167305336),(1428,391851654649405465),(1429,495452590436966473),(1430,77380587498728999716487330),(1431,1153060609606656188),(1432,118211594543305),(1433,47833453633555),(1434,7584178256),(1435,463918595274121235),(1436,508966137896763471),(1437,515044718053547161499015979150),(1438,391843405828792327),(1439,563012082607079492),(1440,138553766846531),(1441,16912310332),(1442,68916889231292180689322141),(1443,8389484636),(1444,68725651243067),(1445,114362699284613),(1446,9150431836806961201304),(1447,792726454291169289),(1448,2804229396311583113222),(1449,139104396099806),(1450,7181475876),(1451,139104395968702),(1452,56629546868774),(1453,9298127387684947132540),(1454,30239858483222),(1455,8389361709),(1456,5839020054),(1457,8389361723),(1458,101167216959539),(1459,56631425687559),(1460,56631627227183),(1461,59380540940324),(1462,463924644064911433),(1463,1035913684591624247),(1464,1459210814321369092),(1465,1153054011261845680),(1466,59380540940356),(1467,168797668150216573936684183442075429158916),(1468,1823999635359309828),(1469,51680335224854),(1470,123315045795675641727402050),(1471,7181320242),(1472,1085494518957662409),(1473,56631627014151),(1474,14765711556),(1475,8892235975917911023752),(1476,1548350),(1477,1153060609606779071),(1478,495452590638293065),(1479,14765711429),(1480,1040445877025054856),(1481,436892599463755784),(1482,108312969494662),(1483,491579),(1484,1024059),(1485,436889300592959505),(1486,76171551124778208997392574),(1487,132506654916774),(1488,16711950520),(1489,130856783429755),(1490,385041),(1491,7181475908),(1492,30239925518361),(1493,1135030266031128732),(1494,7416419872882549883013),(1495,1153060609002537133),(1496,139104395632813),(1497,139104395952316),(1498,65894390187793823386845316),(1499,2271899778577775274351287710793772),(1500,1035950524204638342),(1501,132506655146150),(1502,981902380337037398),(1503,515045322516465967765447049350),(1504,53332622827593),(1505,122601385640006),(1506,16980385988),(1507,1765472634030112814),(1508,115453620437000),(1509,8389091383),(1510,130857119236286),(1511,1153045214430683344),(1512,3691192340),(1513,454903699236519941),(1514,56631627382820),(1515,1139547059999326328),(1516,56628540227631),(1517,9150670547930928717944),(1518,16712081592),(1519,125358420066436),(1520,8116990778631300653126),(1521,463901001544548359),(1522,2040049),(1523,633901773896662832675353378978),(1524,9445872513900143747292),(1525,77380587593332080285859937),(1526,115461875048542),(1527,8412697195593711812805),(1528,1026940575902449864),(1529,8892371088852520714312),(1530,1126021966526472382),(1531,8855446076609772716231),(1532,62129655373895),(1533,53332622778385),(1534,138001058799780),(1535,999917328869679127),(1536,8523395679381877997718),(1537,140753461821563),(1538,55617340012340872215863458),(1539,8855450587906115731568),(1540,8389115933),(1541,486444291670548557),(1542,1157552112794124454),(1543,1157552112257278118),(1544,14430052485),(1545,112713431916677),(1546,68726725247067),(1547,391843405828882440),(1548,4026900497),(1549,563012082606833724),(1550,15436906723),(1551,114362699792517),(1552,62129655521297),(1553,9445858997602965242062),(1554,9445872508401847353550),(1555,8523395679379461947524),(1556,139103389237426),(1557,8117490733720645378193),(1558,140754468872397),(1559,6789217068525882196125),(1560,53331616145476),(1561,34088551833622),(1562,1761373),(1563,828762948696924329),(1564,463914747386470468),(1565,13422428227),(1566,40133852315655),(1567,132506655170758),(1568,563012082606833717),(1569,3691372566),(1570,563012082607030325),(1571,99517749035069),(1572,1026906485336866871),(1573,130298906689604),(1574,144296838723706290810476723457673614475268),(1575,56631426162767),(1576,3691397142),(1577,56631627333679),(1578,999917328870596761),(1579,563005485335814217),(1580,3691397145),(1581,7932991765588678590614),(1582,7932991765588678590617),(1583,63778253305456582278062212),(1584,1035950523265114246),(1585,101165808427143),(1586,8412544059460740776068),(1587,9335178527112722612397),(1588,140754267127903),(1589,53332488675408),(1590,463922444504735782),(1591,1085493419445756077),(1592,6510272592),(1593,129757876101284),(1594,129757876101316),(1595,1040457421293019271),(1596,1080995317645303982),(1597,97314363261036),(1598,1121527164602982497),(1599,17614177713508382658974751463701684228),(1600,563012082741321796),(1601,1040449725382860996),(1602,125908847050953),(1603,508946894630887441),(1604,9445818463006959935664),(1605,118210789040263),(1606,68725987041367),(1607,563012082338472009),(1608,1139548152262303761),(1609,4161183773),(1610,1126026915805282482),(1611,887312493034512518),(1612,29139004497942),(1613,15089828501747556081668),(1614,139103321948317),(1615,1802387),(1616,423386197419933718),(1617,9445818456959444811977),(1618,14765596805),(1619,62128917127235),(1620,1040457421494231175),(1621,1794203),(1622,8818579612809165349060),(1623,8523224525001905701000),(1624,55531914371117),(1625,1648379043718479911),(1626,127008761307337),(1627,127008962584740),(1628,1031427680908943513),(1629,1153058959735447774),(1630,8389115957),(1631,83017289097266),(1632,1153054010859184318),(1633,75321446023236),(1634,127008023060630),(1635,1324087980348203017),(1636,10847149439983603335174),(1637,936859236566376601),(1638,123709488029849),(1639,905324691513876630),(1640,139103322169540),(1641,15369650377),(1642,16980476129),(1643,1139548160517439645),(1644,131398552535110),(1645,3911160138226731360260),(1646,77380144857966262831538351),(1647,3691421721),(1648,139103321235523),(1649,118211594543254),(1650,129757741654180),(1651,6789226070776596316262),(1652,34088551882777),(1653,15101173956),(1654,2040033),(1655,423386199231766547),(1656,122060220809351),(1657,68723033915428),(1658,1080994217999245484),(1659,15369576595),(1660,14899929223),(1661,8892091843135501639689),(1662,138003609215111),(1663,16712081633),(1664,139103590178928),(1665,118211594215559),(1666,1040457421293019305),(1667,6308945987),(1668,77379554481049320330674244),(1669,32040297616812779986280454),(1670,1157564205609975989),(1671,127008962543780),(1672,1139548157295960173),(1673,139102650998985),(1674,981897982155882520),(1675,16980304029),(1676,1085481323140251784),(1677,13429788191944442880044),(1678,139104328909025),(1679,99516138307731),(1680,1013429776953188487),(1681,1071983719337238694),(1682,62129789542417),(1683,1135039063399170237),(1684,122060489285767),(1685,900776556631875651),(1686,14831853648),(1687,9445872507299181199522),(1688,968342646945521717),(1689,423386197889835030),(1690,423386197889835033),(1691,77380587633858430155210914),(1692,563017029805056045),(1693,779215655408902277),(1694,17614238560735380151456110419145769004),(1695,563000534513369133),(1696,131957436235919),(1697,391858251249393671),(1698,139103053660328),(1699,495452590168531017),(1700,824251651548455047),(1701,68726724976693),(1702,508962288800735305),(1703,62128917241929),(1704,47832447107091),(1705,116010826244260),(1706,8228153189264367091809),(1707,463918595744276548),(1708,140750239948895),(1709,68725986951197),(1710,277332120402534598015944507438),(1711,8523413693230765883526),(1712,563003284634443793),(1713,131399223705680),(1714,69823804974946435258982534),(1715,1040455772226789511),(1716,1031448573509214404),(1717,423386197419933721),(1718,855786745887121574),(1719,131957302001805),(1720,463924093772177430),(1721,563009333559263261),(1722,4612194980717128024093),(1723,127006881996966),(1724,1157556511042060466),(1725,563012082741321764),(1726,67706598095883976588689504),(1727,563012082606833700),(1728,1080973868241920017),(1729,279805279438672425981776543748),(1730,6107619353),(1731,30830486416546749686530052),(1732,15235514564),(1733,6510329933),(1734,110514207260805),(1735,30830043577577798159613956),(1736,2515281262251981717995589676318748),(1737,7895945109968381460552),(1738,262463237744553761983627837444),(1739,19949268479188366558019588),(1740,2089330845373090467388814004494340),(1741,152464114477142015958780081212700852887598),(1742,815244452427931781),(1743,8781690611767021191318),(1744,1071983720276615337),(1745,1085498366040055973),(1746,21763099804354644795244548),(1747,247607957346947703477347958790),(1748,32038674285319895036256262),(1749,508967237542551600),(1750,1008926177124515936),(1751,262470492037476332790507159556),(1752,122060220588179),(1753,71637267356225689452093606),(1754,103915929854108),(1755,55528894382125),(1756,846777347407683748),(1757,1040455773166313607),(1758,119687567288493311217205314),(1759,1031424932129742981),(1760,9224444015624163000482),(1761,391847256133115929),(1762,51682885648409),(1763,963883583378350217),(1764,130857387704455),(1765,68723436593188),(1766,1035949974515990728),(1767,140754468831457),(1768,309519165997544756919495245870),(1769,22972247214602081519443974),(1770,217710416355372),(1771,77380587539283939437707318),(1772,141304223629408),(1773,3210048751038498021398),(1774,104465954168995),(1775,968375085223272584),(1776,463922444504735795),(1777,100617461989529),(1778,8412539555860442194052),(1779,1564849),(1780,1450039),(1781,9482765965759652192420),(1782,2535563670948496279326199804018734),(1783,824256599484260375),(1784,2150158270771006118244577152786476),(1785,1153058959735447742),(1786,761925),(1787,132506655170726),(1788,963871487609299096),(1789,1182079702824601934320332160512943456423944196),(1790,144296838723706290810587421937615168020501),(1791,2150098843603716468584700197396484),(1792,30238247649299),(1793,10773353456489376153604),(1794,76167972019532010070442038),(1795,83019436843090),(1796,9445872508951536042180),(1797,19949194611137382822518790),(1798,62129789599789),(1799,747659117976141924),(1800,9335092956520913240088),(1801,6641575525653079162932),(1802,68727060545581),(1803,16912310364),(1804,680100174420918345),(1805,8302039249149591191604),(1806,1819512527802261548),(1807,981897982156128310),(1808,1135026966690889852),(1809,109407246106646),(1810,8892344063958235553945),(1811,981897982156111924),(1812,1085493419445690537),(1813,119860593524904),(1814,9445872477062477193378),(1815,1153060607727411379),(1816,633901772863406471017783378073),(1817,10847149439983603335191),(1818,68726725247029),(1819,67623992074276),(1820,77380550699843935887032524),(1821,247607957420766206619247853574),(1822,1819512527668027438),(1823,92369446740029),(1824,563000534983155748),(1825,125909249589285),(1826,391858252457369607),(1827,12349513891),(1828,140752388079727),(1829,8389115963),(1830,1040457421158785193),(1831,1139534412461129885),(1832,13745371881479),(1833,262470492037476332793527386156),(1834,1085469776657326242),(1835,47832312815641),(1836,1747451633954234372),(1837,1031427681043259561),(1838,981897982155915292),(1839,8264902508340929019956),(1840,8744680039376146169992),(1841,141302344679536),(1842,9445818464106471563440),(1843,9335178527112722489501),(1844,9335083948771768139872),(1845,8523224525001905586323),(1846,626470506145387755358886084636),(1847,1040432131384615062),(1848,7583809583),(1849,7583752239),(1850,8523287575947384266902),(1851,1324114369768120326),(1852,1324114371378864147),(1853,8523251547150365376681),(1854,391858252457476103),(1855,55314591999050906608640024),(1856,10884056434532395089986),(1857,418877101442646084),(1858,100616656707691),(1859,99517145063531),(1860,3833831032339546779526326211854472),(1861,122406949266701350246432772),(1862,7047480494406002581666),(1863,47832447000596),(1864,9297920205609078169724),(1865,76171182104325591294902436),(1866,6789217066326187851933),(1867,9335137972723360481437),(1868,463924093772226582),(1869,508963389318815791),(1870,30830043577577798159638532),(1871,1139537714419056847),(1872,1117016417612955768),(1873,9335137995816191828137),(1874,6641476425017444212758),(1875,557127425280862479029104746518),(1876,72846304045459243500118178),(1877,9335065932723052249140),(1878,109407715909714),(1879,8486466154740724072582),(1880,2150158273491163044391430960373764),(1881,60150848751903525773131908),(1882,91812912316438),(1883,76171182140351089174904989),(1884,32038969473756369778688004),(1885,9445818456959310471328),(1886,9445818463005617758384),(1887,7379521872338403491912),(1888,17614319690372888063741565640496234533),(1889,262474421489161483201370275844),(1890,10773348928149528936452),(1891,2400521),(1892,270245116042616837),(1893,436889300727111688),(1894,495452589698260999),(1895,77380587633858429014261917),(1896,140754468593854),(1897,11327897825714056946699801665292157669775748677636),(1898,1085494517682479270),(1899,1040455772025315463),(1900,139100570427549),(1901,1071983718800367782),(1902,981897982156275784),(1903,77380587548269695196299426),(1904,9445872508401847091374),(1905,77380587633842486095659101),(1906,860291444757594268),(1907,6789108968389319205000),(1908,1819516378978697269),(1909,8302034753246343667857),(1910,1130507972356915350),(1911,60150848751900227708141703),(1912,136904701681871),(1913,391843405828898823),(1914,1013432525396541492),(1915,1842034377115516977),(1916,9335137995813104820386),(1917,16175128739),(1918,124809201172684),(1919,8523220019203456442530),(1920,8523224525002107068578),(1921,8855198339041673674776),(1922,436900845800972297),(1923,47830433693715),(1924,92369177993236),(1925,30831113605845255811284996),(1926,139103322210365),(1927,127008962322565)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711343,get4 s2711343 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711343 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c461c1837f121d 0x1ab47278ac11dbd 0x38f44554f138a4a 0x4c407b8e8a9e2b) (w 0xcc43814e8b9592 0x11a42114f178646 0x24ca211c5d5070e 0x24ce0d28ac90716)) (q (w 0x2b6c2508d4d0e55 0x10941d14f198992 0x3c7601285909e37 0xacc4558045099d) (w 0xdc413c82730e0a 0xc1c20a85f30f32 0xc7c3c1834b1a2a 0x1e8429c85510a96))) (q (q (w 0x335448d8f131582 0x3c2434786ad1c22 0x1e743c3878d031e 0x1160f585250f16) (w 0x133e4a682a305cd 0x246c7898ac10696 0x149402280f10d5a 0x3c243c681d70f0e)) (q (w 0xa54159404583d6 0x3c866a787969e3f 0x3c3c6548a2d0f21 0x1cdc3c24f238b06) (w 0x128415986fd065a 0x23c42af8d8b08c6 0x1e842a08c710992 0x1e740c786770d1e)))) (q (q (q (w 0x1e82478c7970f1a 0x39c2792c68f1e42 0x139478a8f2786b6 0x31c42af8d8b08c6) (w 0x3c8c3cc810d0a82 0x1a3c3d08f250f26 0x1143cb88f10cd6 0x1e340c78f090b46)) (q (w 0x1160f5878b0f3a 0x1bcc2518b7f0df5 0x8bc18481cd1b1e 0x25b412a8023167a) (w 0x24846e182cf182e 0x40c16280a30526 0xadc1138370845f 0xd646e144e58656))) (q (q (w 0x1e2c410804491e3 0x12c266404583d6 0x3b3a60bc111059e 0x2b1447a4ecf8a66) (w 0x2b162998937097a 0x1322711ce23121d 0x6c1be4f09893e 0xe841ce8413002e)) (q (w 0x6c1c084ba9e2b 0x104c00b801117de 0xf8c1c383ac9e4b 0x4b45b0438787ca) (w 0x10c26643ad8db2 0x3ca627f8a848db3 0xf82389c713071d 0x40461e4f2b882e))))) (q (q (q (q (w 0x12a4209837e987b 0xf1c1cc83910956 0xfcc1fa84b7077e 0x2a240cd83809e5b) (w 0xfa432884ab0b72 0x3cb425b84bd0062 0x9cc0318d9487d3 0xdc409a830704f2)) (q (w 0x1a44122831f0696 0x19ac66a85250d5a 0x3cb63df87b10f72 0x160c6b280151e25) (w 0x3cbe1ea84bf158a 0x3cbe79787cb1e25 0x12f456284a91e29 0x2b044a68ed1126e))) (q (q (w 0x3cbe2998f2f0fce 0x3cc61b582791ba9 0x185c31383411a21 0x20340eb85bd0bfe) (w 0x132c09a83a507b6 0x19ac49b849f0ca2 0x3cb479786ad0fce 0x11407080e901ce)) (q (w 0x185c51786a09e5f 0x327472786ad063e 0x1f4c3d7883f0cd6 0x327602280e71e5e) (w 0x1f0c4508f131091 0x3f464e4f2f8ff2 0x327602280e71e5e 0x370c16783571b1d)))) (q (q (q (w 0x3cb449b849f1c8a 0x38407480e70b46 0x28c1498103008a 0x32741628ae1058a) (w 0x14940aa8ac695c3 0x1ee43da8c9d8d5a 0x14cc0aa8ac49e5b 0x20ec3ef8f12958b)) (q (w 0x3b3a797c6ad158a 0x19ac2998ac11dbe 0x2e9471e83709dbf 0x3cce3658da504fa) (w 0x24da79ac14f0035 0x10c2658f37893e 0x38407481351e66 0x3cb4797889d10ae))) (q (q (w 0x3f402280e715c2 0x37645624f2f99be 0x39c7968f2f1106 0x3972570cae1008a) (w 0x32ec41b85ed0a96 0x1aac3dc866b19aa 0x3b7c66f883e9e5b 0x104c4034f2f8fce)) (q (w 0x17b42a580171e4a 0x335465d8837146e 0x3cb42998f2f0cd6 0x2b84355804501ce) (w 0x251674b8944900f 0x26d63a584f71369 0x240c570c0431e65 0x118c6c34f259396)))))) (q (q (q (q (q (w 0x1b0c36689b49e5b 0x12dc1c2849f1cfa 0x26ec4cb853f097a 0x3a42d18f2508e2) (w 0x1f0c3d887bf01c2 0x13224dacf2901ce 0x24dc24f80fd0a82 0x26d60228807136a)) (q (w 0x3c2273ec0431e59 0x39f44814f098a82 0x29541734e7d98e2 0x16dc1e3837f0d36) (w 0x195432884ab121e 0x3c9676f81d7126e 0x3b4a73ece7d1395 0x4d42b08d8b0086))) (q (q (w 0x15044818d85150a 0x3ca469b4ed381fa 0x1a3c1b083051bf2 0x12fc33586ab0326) (w 0x1a42403c9b5100e 0x1ebc2998df99712 0x1aac0c983511b86 0x11407388070cd6)) (q (w 0x1f9c76f4807936a 0x3bec31949b58f72 0x3b7e478883e8c67 0x155e20184070aad) (w 0x201a796c0151abd 0x14bc7134807921a 0x14e436c895a9e5f 0x3c4c35187030f5a)))) (q (q (q (w 0xd441aa835b04f2 0xdac1b889cb103a 0x19ac40f882d119e 0x246c18f86ad01fa) (w 0x20c236cc7cf0a4a 0x1f3c02286d90fb6 0x48c17346d9900e 0x3ce61ac8d348247)) (q (w 0x1eb406f80e51cf9 0x200479c881d1e4a 0x168c25f89971046 0x209c2a087cf008a) (w 0x39f640388310db2 0x37e6355866b1bf1 0x3ca473e819306a2 0x1b6640386d9104e))) (q (q (w 0x132273ec51d1e5d 0x63c3884f2f8942 0x1b140868ada8e23 0x1e240eb82e69e73) (w 0x13243c680f1129a 0x12ec32a849f119e 0x152c18f8d15085e 0x246c56085390aa2)) (q (w 0x335429286ad1c22 0x3c84708c6d90f0e 0x12fc7924f218db2 0x1c0c20f8b789e4b) (w 0x191414a85910b1e 0x9e40ff81a10562 0xdc41b5826f049e 0x3c943c180eb065a))))) (q (q (q (q (w 0x1e64648875d0116 0x1e743c38f2303ae 0x1e243c987a10cd6 0x1e2c02287a11e42) (w 0x11636c8e110f2e 0x1e1c02286ab17d5 0x11636c8e110f2e 0x1e325bcc5091249)) (q (w 0x1b643c580451042 0x1b6613e8764808b 0x2fae17781131cd5 0x6041a88ae30ee5) (w 0x1b2a3c7c78f1262 0xa4c6284e1181c6 0x109422480169cd7 0xe5c2bc8cd29e43))) (q (q (w 0x3ac56445798bce 0x147425484b49e47 0x3cee1d589029e4b 0x84c3344f3d9172) (w 0x305c1ae8d0a8cd3 0x132424f84b6982f 0x3d0632184c69e7f 0xac415980271b31)) (q (w 0x13343238643021e 0x36661d58c6d11a2 0x2a0e24f86431505 0x30741a583131851) (w 0x14742548a371582 0x1dfc03488848627 0x3d1625486569e87 0x3d1e0ce819f0826)))) (q (q (q (w 0xeca7a4c2a31851 0x18da189c1930626 0xc4a2f7c5ef046e 0x147430886911d9e) (w 0xc4e33583b31402 0xd8a2f7c4470bdd 0x3c527a5c2150432 0x19b65f48e090cda)) (q (w 0xc4a704c6471519 0x3d3e3f38f4d929a 0x183c69785ef1339 0x3d462a58cba8bdf) (w 0x17b43e688371c55 0x191443448379b9e 0x373e25d83850b1a 0x14943ed81951e8d))) (q (q (w 0x2f1447a864d085e 0x1ee27a9c525096e 0x208441f4f559cae 0x12fc4138f4f1eaf) (w 0x14e44734f599582 0x23d42e88dcf1a66 0x2b043f38b2d0c22 0x2a8441f810f06b2)) (q (w 0x2eba6e7c8991eb2 0x3d663f38f4f0bde 0x3d6e25f88271eae 0x191414c8ad506cd) (w 0x2b64434831f0342 0x34cc29c85451c62 0x43c17a82bb0496 0x2a8441f8ad986b2))))))) (q (q (q (q (q (q (w 0x14746d684371eb6 0x22643f388571b9e 0x31643cb4dcf985a 0x20fc4138e318526) (w 0x239a7a7cac11e9e 0x40c25b849f0632 0x2cb43088d2f107e 0x1f9c25f8ac11e9e)) (q (w 0x3a3c41f4f4f8f2e 0x12fc4138f5901ce 0x2b5411387029eb3 0x36141b386450532) (w 0x92c78b835918b2 0x2b5621b889d10ae 0x18e444d84471975 0xb040d081f516d6))) (q (q (w 0x2f9c485829f0ba2 0x256c56a89a30576 0x215c0988135167a 0x34bc41f81030cd6) (w 0x2b5630787e71762 0x2f9e28e852f1b59 0x27d472a8a130445 0x19be2f3864b0cde)) (q (w 0x3840748b3d0d95 0x3d6e03489ca9427 0x1c0a7aec3ab1651 0x4d41ab83531426) (w 0x40c6e18db70262 0x19bc3364a138526 0x19be6ac8a4e8cdb 0x12da474c52511d1)))) (q (q (q (w 0x15442b9844911ce 0x3d7e2ff8a4e9ab3 0x12ec24f83191629 0x3d860818dc306a2) (w 0x39227b1c2e91531 0x40c5948a4f06a2 0x3d9641088269c93 0x3a7a7b3c4130701)) (q (w 0xc643514e9f8aa2 0x382670488688633 0x14e42664f69821e 0x34ba724c1031c92) (w 0x14242b14f6b8bfe 0x317a7b7c4671edb 0x329425b813f0956 0x37966528de49ee3))) (q (q (w 0x15041b08ee30abd 0x19ac3e584bf0626 0x3d141d94ee39006 0xa7477c894d183a) (w 0x200c771866b1762 0x20725d8c4bf0f96 0x2ec2771c7cf1e9a 0x2bec7604bb18822)) (q (w 0xc4a760c58116d6 0x203277cc7eb097e 0x3ca451b4bb19762 0xc7c4674f4d9762) (w 0x1f9c2f7883f1ee7 0x1874734890b17ce 0x2ec67a68bb10bce 0x22424f8ead07d9))))) (q (q (q (q (w 0x374c2c64ead922a 0x24141da85811156 0x3ab43c480451022 0x23d44048ac3085e) (w 0x189436c86230cd6 0x204c40b8801132e 0xdc41278805101e 0x158422d8d8b06d6)) (q (w 0x374c3358c689ba7 0x394a634c36b06a2 0x9e46e9c4630a06 0x201440988170f56) (w 0x15846c58935049e 0x31a41b8836b0abe 0x3ca42a08bb1063e 0x19ac794869098d3))) (q (q (w 0x95a634cc691e9b 0x4478a801b0706 0x95e297851d002e 0x3b4e0f580e51da5) (w 0x205a7bac49f1c0d 0xf047154f779762 0x3ab4792873907da 0xe5c67b8ca50112)) (q (w 0x158440484ff08b6 0x1b642a089970abe 0x3ddc18f8c6906e2 0x13840ac8d908113) (w 0x3b447708e2b1b6a 0x13fc23188f50be6 0x157c2b08d8b06a2 0xc7c33b804506d6)))) (q (q (q (w 0x1eaa756c813100a 0x19dc75689351da6 0x15043c48813100a 0x3ddc6348bb10112) (w 0x1582044c80d1e9a 0x20146c5855f1ba6 0x9cc13c85411026 0x20041968acf06d6)) (q (w 0x156404486ab102e 0xdac13c8e1c9763 0x15045034c6986e2 0x2ec420888031bca) (w 0x156404486ab102e 0x11b47b64a079e52 0x1aac76988169763 0x22433b8a070f12))) (q (q (w 0x281e40988050ab2 0x2262ac86ab0111 0x374e7b880f11e7d 0x15043e589971012) (w 0x1eac2998181102e 0x19ac6488765140e 0x36426f2c089102e 0x15842318ead9b0a)) (q (w 0x201433b8d8b0abe 0x1e242a088171026 0x22650380891bca 0x281e56d81071e71) (w 0x35da393c7270a25 0x14cc21a41db83b6 0x18041d88904886b 0x35de0c08dd295b7)))))) (q (q (q (q (q (w 0x18d221ac1810869 0x11fc7154dd38bfe 0x19442cf4de58916 0x13fc51b88169da7) (w 0x3ce62a08a85132e 0xeac3218e330999 0x3ce40444f3f91a2 0x14ec281855e9e73)) (q (w 0x3ce679c88089e9b 0x15042af84ff02a9 0x4d2044c0891e72 0x140c58c4f399936) (w 0x24ca7b8c5610abe 0x3ac4b4493381d6 0x3dde013871092d3 0x1caa7bcc2f50575))) (q (q (w 0xc4a7bdc933140e 0xd446cc81930fde 0xcb4567836b049e 0x36661558559097e) (w 0x1284379872d0f09 0xc4a7bec8d11e7e 0x156425f866b1716 0x1f4c58387ee9717)) (q (w 0x36647be8b8b033e 0x4ac0c780890cee 0x13fc2b082ab0822 0x210a6ccc6ab0abe) (w 0x1cac0c986f51e7e 0x2a641b5884506a2 0x1a44771831f1c8e 0x63c25f866b1582)))) (q (q (q (w 0x1eba54cc93d0256 0x25847718055126a 0x140c26480f11582 0x156425f8a990942) (w 0x117435584ff127a 0x36642b0855f1b16 0x3b0254cc4110112 0x8126ccc841108a)) (q (w 0x2dac43f81a1011a 0x3dfe095818f1d82 0x3be62ac86ab1df1 0x63c6cc82ef1efd) (w 0x64c4594d998256 0x22ac5a8858c9eff 0x131c083810d0c86 0x3dfc6cd8439099a))) (q (q (w 0xd542f18ef91b32 0x4ac0c780890cee 0x362c2b082ab0c3a 0x2b3c127826f1e9a) (w 0x2a64196836b06a2 0x6945b841078822 0x2bec37e8b55174e 0x2b044a64d998b02)) (q (w 0x1fac4208ef90d56 0x1cf438c8d989df3 0xfca38cc7850e6e 0x2daa6ccc83b011a) (w 0xdbc1568b690bc6 0xbbc170835106d6 0xe9414882951b32 0x1324263864901e2))))) (q (q (q (q (w 0x160438c84a109ce 0x4ac0c780890cee 0x116c6c5855f0c3a 0x1aac5c547198ac2) (w 0x8b44ac4b8b8fa6 0x1b241b88db70346 0xd6c1aa8f7f1c7a 0x37e4397873706a2)) (q (w 0x1c642b086770f0a 0xaac2af84ff1df2 0x1cbe2088a99020e 0x339c73a8e6d1765) (w 0x132426380f1074a 0x2e2c177872f0942 0x2a640448ef90e32 0x157c27f82ab0822))) (q (q (w 0x2b047714107820e 0x184431c47198d56 0x391c15d82830d56 0x157c22d84ff0e32) (w 0x24f42ac84bf0ac2 0x41e2088089020e 0x1c663fc8f791061 0x1ca46348e731e2d)) (q (w 0x1cde7a68f7a8e5f 0x6042508e070279 0x4ac0c787c30e4e 0xa7461b4785917a) (w 0xbbc39b88310e32 0x22f4095818f1b16 0x1e142b0845d132e 0x21243be82ef010e)))) (q (q (q (w 0x265c22e8473115a 0x362c08380890cee 0x1c66208855f0ac2 0x3b043aa8beb116d) (w 0x220c2f18931194a 0x63c45688bd1092 0x2343fa45e38256 0x22a45aa88451d0a)) (q (w 0x9e4492887110fe 0xd441aa85e308c6 0x2b3c1b5826f049e 0x178e095818f065a) (w 0x1cde57881170285 0x3afc56647f5994a 0xaec573829d042a 0x24f441d87df1046))) (q (q (w 0x12dc7ba81429533 0x178c49e8a99011a 0x1c6433b8d8b1e9a 0x41c2af84ff0822) (w 0x1fd22f1c5610112 0x2124781888305de 0x1de23fac12b0ff2 0x1fcc3df887f1aee)) (q (w 0xbbc0438ee69533 0x2d5641d876f0f6a 0xbbc49f81810ed1 0x2d54046813f0286) (w 0x1c9c25084c901e2 0x13fc095818f1532 0x1fd42318477127f 0x157c27f8d8b0ac2)))))))) (q (q (q (q (q (q (q (w 0x19dc20887190bc6 0x3c62083c1070112 0x13fc51b45e3874e 0x1fd608387198abe) (w 0x34146b289f51ddd 0x1be479f88b70b06 0x340445e82ef0802 0x265c22e85031092)) (q (w 0x12fc2b0855f1b16 0x1fd41ea812b031e 0x2a6620881070112 0x1df417780870f09) (w 0x265c22e84731092 0x1fd42b0855f1b16 0x22433b84111532 0x3c0c42a88828f0b))) (q (q (w 0xe5c66547f58256 0x3dc413c870490ab 0xd6c1aa8a370fea 0x157c27f812b031e) (w 0x158422d885510fe 0x208c567832d06d6 0x116c42a883b1276 0x41c3c285610822)) (q (w 0x118c49f4a998112 0x116c42a87f51b02 0x157c6c58a990e32 0x41c04486770ac2) (w 0x20ea083c4110f0a 0x42438647199276 0x170c5c688b28213 0x17042e188908e1b)))) (q (q (q (w 0x1c0412c8bc68f0b 0x1c345c68aa50feb 0x224678b8c688e1b 0xf8c1ef8025071d) (w 0x2a661a986fa927f 0x36f2083c541020d 0x2e4238bc93f0e2e 0x19444d74b5588fe)) (q (w 0x2e2e5d8872e935f 0x1b3261bc3ab1c91 0x1332673c0e901c2 0x3dbc6de856107b6) (w 0x10e42818b769aef 0x15842af8d8b099a 0x36f42378f6c9b03 0x1b4c6bb806d1b02))) (q (q (w 0x8406f86c50d86 0x24dc47284bc88df 0x1c8c37b4d778a66 0x3a5c77283129b03) (w 0x1e1c3558bb31582 0xdac1aa87029b33 0xcb4394827904e6 0x63c7a68df9959e)) (q (w 0xe5c1f74e4988c6 0xdc41568b6a9cdb 0x36a2156c6230c3e 0xb9c4a6817d044a) (w 0xa541568e7f0b56 0x1e642c086490522 0x3c402483a51cda 0x13a427384c9098e))))) (q (q (q (q (w 0x22c7248d910942 0x265c231875d0f26 0x19ac6cc87a11922 0x2242ac84bf0cee) (w 0x1e343ce8787031e 0xaac022879b0822 0x158422d8d8b020e 0x2baa024c55f09fe)) (q (w 0x28b4614849f1c0e 0x19ac3c38089183a 0x5f620881070f1a 0xba41a28c051345) (w 0x253416f42ad853a 0x36e40be81ab03ae 0xba43c382ad1cb6 0x1e3414e808915ce))) (q (q (w 0x1243c58411020e 0x13042d44049820e 0x1504024417d8c86 0x128c0748da48093) (w 0x341c2648131026a 0x3642260c4cd076a 0x395c6c289030762 0x188e72b8eac89cf)) (q (w 0xd447688f470625 0x30b45d9831f06d6 0x19ac2ac84bf0d56 0x23444808f7c980b) (w 0x301445e84e69203 0x157c27f8d8b1a0e 0x139e33b80490ac2 0x139c64880fd0981)))) (q (q (q (w 0x158420886771202 0x130633580490abe 0x10c23784a30011 0x4c426484cd0042) (w 0x11be07e8d07026a 0x1242608677105a 0x280c0d28f1c8983 0x22dc231862289cf)) (q (w 0x362c6838677180a 0x1242af84ff0ac2 0x114260882b1166 0x11ba083c541020e) (w 0x12433b81070556 0xb7c74689dc8093 0xab4174829d08df 0x1243f988451d0a))) (q (q (w 0x12608384110112 0x16340d08385129d 0x160434985d116d6 0x1262a080488113) (w 0x41e01180250b25 0x2672260c0450f35 0x95c309860f088e 0x6cc6808a37150e)) (q (w 0x184e355866b0c3a 0xcfc14f88e50cad 0x245219fc66b13be 0x11141e98017135e) (w 0x23442a8f2507e2 0x441c04623872e 0x23960738a1690ab 0x17bc12b823d1dc9)))))) (q (q (q (q (q (w 0x28dc48585330626 0x187468085e70d56 0x1afc43186c884af 0xa5c08081a90dd2) (w 0x139415b824f052a 0xdc41b582b30262 0x4da189c32d01ce 0x39c18988639d92)) (q (w 0x1ae441b4313865a 0x3d4a41bc049101a 0x12440649018d72 0x253c41b8ac6929f) (w 0x35644748e2a906f 0x20dc2928cd50be6 0x20de4a786ad129e 0x26be1fa805307d5))) (q (q (w 0x285e35580491b9d 0x27542ab88e70975 0x155e335868d1586 0x17e4467831f1215) (w 0xaec10a85570a5e 0x208441382f51b3a 0x2e3455285ff038a 0x285c3f384bf10f2)) (q (w 0x12444c88370f2e 0x38c3658c688577 0x1ee4196896912da 0x155e450889d158a) (w 0xaec2ab8ad9104d 0x285c4508adb0fce 0xb1441b818f0f2e 0xaee02488990ef6)))) (q (q (q (w 0x3b3c2abcc930f71 0x1f341d9835106c2 0x12fc3358aa1104e 0xaec024883f0fce) (w 0xaee02488370f2e 0x16440d08deb057d 0x209c17a8d0d070a 0x1e5c44c85811042)) (q (w 0x14e446f43b38092 0xb9435380f10f9b 0x1a4c11d8db29217 0x324c3dc85330682) (w 0x242c1a8894d06c2 0x2e3455285ff038a 0x22643f3883710f2 0x242e02488270cd6))) (q (q (w 0x63424f847f155d 0x3c42998be70972 0x28d40a18ca50732 0x23417780490f66) (w 0xd4449b855692d3 0x2c498811715d6 0x209c516890b12d2 0xecc41f82ef1542)) (q (w 0x1f9c60e82bb0cd6 0xaee41b80490f2e 0x1bfc365810917c5 0x3d1a1d9c3531c3a) (w 0x155e3ed866b185a 0xaea485c9010575 0x3d6215dc90b1a3a 0x14cc5f387b915aa))))) (q (q (q (q (w 0x226409586ab1e9e 0x384783490b8092 0x11f4244801092d3 0x28d652582e6942f) (w 0x292e0ce819b0fa6 0x20dc15d89011215 0x2a860338bd29203 0x139c26680e115c1)) (q (w 0x2abe07e81eb1396 0x297c48283b51b2d 0x4041da84cc958f 0x2b662518cee95ab) (w 0x215c44e8581155d 0xa5c0708e8a95c3 0x2f4c2738ac697a7 0x24141da81cb0dee))) (q (q (w 0x2f4e2c087c114be 0x3cfc2508d4d1d01 0x1a9c29c8ae111a2 0x215c5098bd30bfe) (w 0xd443358adb113a 0x4c44ad88909427 0x14cc1a3808895c3 0x40c3bd8ae08113)) (q (w 0xb7c0ea87b297cf 0xba414e8ae7145a 0x2243dc8be7107e 0xd443e08a13104e) (w 0x19ac44e88570b02 0x2243dc4a138092 0x3a6c6e18be7104e 0x12444e88570b02)))) (q (q (q (w 0x1bcc79f8aae8113 0x215c2c08ad90d86 0xb6a602c8a1113a 0x272a16dc3ab166e) (w 0x19a2614c8571b4a 0x1924159830d09d6 0xa5c07080d11b6e 0xb6c61484a301ee)) (q (w 0x215c2c08677180a 0x139c4508ae3113a 0x1044e540d18b02 0x34606883b51546) (w 0x180c1a08d110c51 0x1ee4068824b04e6 0x19ac04487e71926 0xaf2068c0491142))) (q (q (w 0x209c174829d055a 0x284c044883f01a2 0x1243f388a10cd6 0x2f4c6ec8a948113) (w 0x3c6455740d186a2 0x17fc352853901fa 0x2b6c1a8858117a6 0x170c4b48ac6852f)) (q (w 0x17445b581a5052e 0x16043e08cd50d5a 0x240404483590576 0xa5e15d8837183a) (w 0x12414b866b01a1 0x20c2068c3590576 0xdc214bc849055a 0xa3e6c28355051e))))))) (q (q (q (q (q (q (w 0xa3c4168e2d1089 0xc7c20a829715b6 0x19ac356891b1586 0x16043e08ce10a4a) (w 0x12fc09583511496 0x224670835901a2 0xaec4808837183a 0x14945c4891a81a3)) (q (w 0x240441b8c1d0112 0x1312044c0d10576 0x3b0c52740d1830a 0x34bc07080e90bfe) (w 0x210407e81eb1b0a 0x1ab445487eb1ec2 0x149448d8cd5048a 0x2102147c0491132))) (q (q (w 0x3d8c3dd824b17ce 0xa3c4148935165a 0x9142fc8415085e 0x149466a86ad1236) (w 0x216c3f588a9115a 0x20dc02480891132 0x3d5a044c2bb1202 0x95e15584bf04ae)) (q (w 0x3404292866d0d15 0x1aac12b828f8c3a 0x5d47af86a684af 0x375437a8f3f0a72) (w 0xd441d5837104f2 0x18b42348adc852f 0x335c37a85d11e7e 0xcac71e87b91baa)))) (q (q (q (w 0xa5c18f8365065a 0x22740c7835906b6 0x35f214bc66b0092 0x21c0c0813d13e2) (w 0xdac571831f0ee6 0x24c464987b90a66 0xd2466b42bb85de 0x25342fa8c930f72)) (q (w 0xa5c47c883f0576 0x2284335862310f2 0x95c25f87e70f2e 0x95e41b80890092) (w 0x35644748f151789 0x22414bc5250d5a 0xb242d7425784ae 0x1ae414742bb949e))) (q (q (w 0xb0c7b98e5e851f 0x1e5c41381b305ea 0x20dc04482570b0e 0x95e04482970092) (w 0x2a32186c2ad1cb5 0xc4c3dc80fd1e6e 0x87a262c0490b0e 0x3a425d8f33093e)) (q (w 0x3f40f589cb01c2 0x39a42628879072e 0x1ee4299889d10ae 0x87e02485870626) (w 0x127c57089370f71 0x1dec50689f7038e 0x12444e88570206 0x14cc6c443138756))))) (q (q (q (q (w 0x15fc74d8ae10f72 0xc4c43c8397131a 0xc3441f81030ef6 0x227442b86131142) (w 0x87c41381b30fce 0x1544603421f8092 0x33543568dd70be6 0x190c16d430d8a4a)) (q (w 0x2a3407480630627 0x2d8407e81eb1396 0x2bca262ccdf01fa 0x14941628dc302aa) (w 0x2bcc7b58ecc8bf3 0xd440aa8da51496 0x2d8407080e904fa 0x7ac4e5837106d6))) (q (q (w 0x2b0409584bf01fa 0x149448d831f0d5a 0xa3c26285f9061a 0x22441b8257043e) (w 0xc360818e08851f 0x18c03383790625 0xc4e07e89cb151a 0x3c344674379861a)) (q (w 0x17e610f84c58a4a 0x17e40aa87191045 0xa3c10f852506f2 0x22612b88370112) (w 0x12444d87db1a39 0x226a10fc0890fde 0x22410f8049052e 0x87e46788428113)))) (q (q (q (w 0x16d42db805d079d 0x209a147cd8904af 0x7921bcc0491606 0x9bc3d982910102) (w 0xd44567893105be 0xbbc0eb8beb1926 0x253c1968379107e 0x1244138089008a)) (q (w 0xde60248f6483cb 0x10d42e88a9f0ee5 0x178c266443599ae 0x12458684348bc7) (w 0x12ec25488ea886b 0xb43b98b950302 0x10d4137827d03f6 0x1ecc0408ca510f2))) (q (q (w 0x2fac3478dd90f1e 0x20fc4da82ef03ae 0x7943dc853306f2 0x114024894f0cd6) (w 0x2d94467402d8112 0x2b820f2c2f510d2 0x228409a8e73167a 0x7943cb890b0206)) (q (w 0xb44a7889d10ae 0xab423743798092 0x20fc17481d7053a 0x1243f3808906f2) (w 0x1a4a156c02d129e 0x14cc355866b1aee 0xab43dc8935068e 0xb6024894f005a)))))) (q (q (q (q (q (w 0x34743568e9f0aad 0x359a016c02d0112 0x9bc13642ad8ca2 0x256c50286ca84db) (w 0x10d6065871086f3 0x208441f82ef1e01 0x1243f38045104e 0x224016858313ea)) (q (w 0x393419f859a88df 0x27d42378ea30366 0x160c02487e7129e 0xb2024c089005a) (w 0x1c1a016c049052e 0x2322024c27f0d92 0x353c3d040899a9e 0xcfe0f587a2852f))) (q (q (w 0x69437d83210561 0x36dc0e68d8f0de6 0x265459182cd0222 0x46c489446f8526) (w 0x17e62a784d68aaf 0x184e74382e903f9 0x1ab44fa894d1629 0x184c4168939118a)) (q (w 0x171c3f985c10b06 0xb0a309c1d70a9e 0x75c0d882e91d12 0x39bc4094623853a) (w 0xf0c2dc46699166 0x1a2e2a789828cdb 0x1c6645e84710f09 0x1e3e600869d0b75)))) (q (q (q (w 0x47408f8a930e69 0x184c44e47db853a 0x2cd4590847104de 0x75c0cb8e0f10fe) (w 0x223c45988a91026 0x33444624613908a 0xe142e385c11272 0x22c1f74837974e)) (q (w 0x11dc43f87790786 0x22f43c2845b08e2 0x227449c88c50d1e 0x204c5d38385106e) (w 0x211444785c70b82 0x204a309c8b30c26 0x1cd409a805f0c46 0x46c08e811f0f3a))) (q (q (w 0x184c416866901e2 0x22cc44788450fe6 0x188e04181428c27 0xe942e285c30b51) (w 0x19a6253854f09ae 0x171c2e089391189 0xe940e28c5a8ef3 0x17142e185a90b56)) (q (w 0x24dc27f8e168f0b 0x32643df8a27094e 0x20dc3ed882c906f 0x47408f873501e2) (w 0xa7457288128fb7 0x223c08e811f0e6a 0x10c1ec8b50906f 0x38409a8ba7120a))))) (q (q (q (q (w 0x22a441b882d0262 0xfe43c280f10fb6 0x184c44788450b86 0x1f6e38c887e8f0b) (w 0x171e2e085c71271 0x20b441bc2e91025 0x240642287850ef2 0x72c379872d0a25)) (q (w 0x83c41b882d065a 0x19dc42283ff07f2 0x2dd454388a887f3 0x158c45e83d70d56) (w 0x19ac2e083f91376 0x170c2d483af0b56 0x1e14480831f0b8a 0x22a21fcc6130f3a))) (q (q (w 0x13fc1eb8be916ea 0x2d5c29c855f0ac2 0xdac1a887190d56 0x170c2e085a907f2) (w 0x184c480866b0b8a 0x1be40e543f98f3a 0x16ac02583b70e4a 0x170c10783fd0b52)) (q (w 0xfe61fc86130b8a 0x223c1fc86691139 0xe9462e43f98c26 0x170c40985a91d0a) (w 0xfe443888450b8a 0x2aaa1fcc88f0c26 0x5d409843fd8c16 0x171660f837c87ff)))) (q (q (q (w 0x1f0a309c6b11019 0x10ec7a046699606 0x1ab46124719989e 0x4d45ff83e28e5b) (w 0x6740cf86568f0b 0x21c602e82e6906f 0x24062a683bd09ad 0x242e222801707a1)) (q (w 0x48206cc54d01b1 0xf242da491b8016 0x4741be49358c2a 0x84098494f823e) (w 0xed450649b5826a 0x159c20049f18392 0x9c43828d350a7e 0xdac1b78333064a))) (q (q (w 0x2d8c37f4a05991a 0x153c10d4a0d96be 0x284e33586928437 0x12f425c84f10a6d) (w 0x30fc02e8df689e3 0x3c5429184b480bb 0x2a4e32a896e9497 0x4d402080430b59)) (q (w 0x9cc23c4a959706 0x1046ca447984e2 0xb444da81350532 0x2a7e5928c33059a) (w 0x2abe1bf838109ad 0x179638287490bc9 0x2afa3a4c46d1635 0x19946e84ac38a82))))))))) (q (q (q (q (q (q (q (q (w 0x6b40fd4ac78cce 0x2b960f4862695b7 0x2c6e5278b1f0999 0x3c4258fcc571249) (w 0x75c1008d490102 0x16e2590cbeb05de 0xf0c596c19b033e 0x154c7134b358fc6)) (q (w 0x340c2e24b518aaa 0x17161e1876107d6 0x20da5b2c02d1049 0x1ffc5d3c66b094e) (w 0x49e177812697a7 0xe8a5f3c3590eb1 0x12e44b785171e2a 0x2fa6253800f096e))) (q (q (w 0x9bc5f5cb4f0f95 0x6642388dab07c6 0x2fa43f34bff8336 0x54007874117fe) (w 0x17fc77d87f90032 0x16e42db83a50792 0x2fa63f7819f0336 0x2ffe0cf819b1e59)) (q (w 0x1f3a5f4c7ef17d2 0x67418f832f0582 0x138c2634c018332 0x10747414c058942) (w 0x174c312893e980f 0x307e600836a8c4b 0x3d1a612c54f15d9 0x332c3e54c298ce2)))) (q (q (q (w 0x19e4313838508b6 0x3bec3aa4c338ba6 0x300465b873f1866 0x66400a800f0032) (w 0x1d5a619cbe90fde 0x30cc3ff802d0cda 0x640cf819b0bfe 0x2fa43f78015001e)) (q (w 0x30ce27f868297d3 0x2fa42db4c5b897a 0x1fbe0cf819b0fde 0x1f2c046897b03fd) (w 0xb43ff8c010336 0xbd439c4be98332 0x166a62ec7cf057e 0xf8a668c19f0332))) (q (q (w 0x9bc31a845b17d6 0x1d541b8819b0332 0x30041d585d10ba6 0xb43ff8b8d0bfe) (w 0x2fae0078019002a 0x1cac37b81091c65 0x2a3426384430e52 0x19fc1c5863f0cca)) (q (w 0x2e3462b8beb16ea 0xeac3f987d90b02 0x42601687ff1802 0x187459587f50b59) (w 0x18f43328c07189e 0x19fc34183df0bf6 0x16742e88385073a 0x85c08487eb19a2))))) (q (q (q (q (w 0x1fcc3ec819f0332 0xb43ff8c010756 0x3c00c8be90e82 0x4263c387ef002a) (w 0x46c27c8c6109b5 0x162c62d46f7894e 0x313c61c458b870a 0x161c2538bde8feb)) (q (w 0x64007875707aa 0x9bc4c34be9802a 0x6643e5808d03fe 0x1ce24c3cc010336) (w 0x1d5c4c38759024e 0x2f4c00a8019001e 0x3c3ab8be90fbe 0x20da093c0150032))) (q (q (w 0x12dc27f86810cc6 0x7241bc4a71802 0x20dc3ff8d171606 0x6400786f70eb2) (w 0x49c3f5898d002a 0x1fbc2d1819f0332 0x5400780190eae 0x640cc819d18ba)) (q (w 0x104a093c015001e 0x2a1a3f7c5530aaa 0x49a41bc66b0d56 0x2632084c7870212) (w 0x137a093c19f0332 0x148c536498787a2 0x2a1e2a1855c94db 0x17ec0cf81991485)))) (q (q (q (w 0x19ac3534a438b36 0x17fc5e9c6a50d7a 0x1d5a5f4c3510a72 0x30e60168beb974e) (w 0x316e00a8019001e 0x1ffc2e98cd10fd5 0x2fa431385d118b6 0x265c23885590c3a)) (q (w 0x19ec59c892497d3 0x1fcc3ec8e4b0a0e 0x9cc13c84e306d6 0x30e43ff4b3986de) (w 0x265c4dd8b391873 0x11c400a800f0032 0x377417887389673 0x2f9c00a800f0032))) (q (q (w 0x2fa400a8019001e 0x16f259ccb3906a2 0x85c5214be79ac6 0x30a20cfc19f0332) (w 0x137a10bc40b080e 0x1c741c64a438242 0x1a0c44085070e0a 0x19e412782790052)) (q (w 0x2ce43f9836b06e2 0x311c62d87ff0ba6 0x1fce0cc819d0f9e 0x22065878df50b25) (w 0x2204157858b0cf1 0x316c3ff85d30fe6 0x22062808c148fe7 0x18743f9819f0fd5)))))) (q (q (q (q (q (w 0x49c3ef419f98b6 0x1ce23efc7eb1672 0x1fae00a8019001e 0x643ac82e912c1) (w 0x1f5a3f9c015001e 0x1d643f982e713a6 0x41c6108da501ea 0x4c409b80f1007e)) (q (w 0x4243ec819b033a 0x1ffc0cf87df0ba6 0x5400c800f18b6 0x2b22083c7eb1672) (w 0x3a40cfc1a512b2 0x1f7e29384bc8fb3 0x29ca3f5ce470f9d 0x37bc3ac47f38cc6))) (q (q (w 0x2586467813106d6 0x1d62564c527125d 0xb0418f8b39919e 0x3c00c8199033a) (w 0xba439c4be9802a 0x3c00c8e4717d2 0xcbc59c4be9802a 0x6400a802d0ffe)) (q (w 0x28bc0914b39801e 0x1ffc1978b39033a 0x3c5f487d7005a 0x42409580190336) (w 0x104a091c015097e 0x258259cc5230a2e 0x54007819d0032 0x13ec3d449618336)))) (q (q (q (w 0x41c3f3896101ce 0x1ffc1978109094e 0x1f5c0918757174e 0x64007801517d2) (w 0x48e2a78aaf020f 0x2fb227dcd5509ad 0x14e4083838106fa 0x36b41c0837f09ae)) (q (w 0x103c20284090246 0x17c27d4123820e 0x13ee26d80f1026a 0x28cc19b81a31c6d) (w 0xe041be84b88f53 0x195a519c10712c3 0x8f45314ba7853a 0x12e2531c2470b3e))) (q (q (w 0x130c2b04be98702 0x11c429d855c8987 0x305631f84ca97db 0x2682614c6711e89) (w 0x45c3ab4c479ad2 0x3843614c5d8226 0x1f045b4836698c3 0x370c00443678b02)) (q (w 0x338616280a31646 0x314e2c087c118a5 0xc0d38ec700d9 0x314c4924003800a) (w 0x3d41bc889099df 0x19c03182da9123 0x3406283856285b7 0xf241fe4d0d88ce))))) (q (q (q (q (w 0x39c19c82b687fb 0x34d601b84bc9a23 0x2f26a4c3970ed5 0x334a225c0c70896) (w 0xcbc4d44d499a92 0x355629f84cc9a9b 0x39026acc5231341 0x113478a4d6789fe)) (q (w 0x129c61384db09de 0x16d422984d69ad3 0x364676b82669aef 0x365e298851f0021) (w 0x29620abc15702d1 0x145c00841698792 0x12da52ccd350a46 0x9641464d998a2e))) (q (q (w 0xa362c085ad120a 0xdc26cec5231d75 0x27f2119c233045a 0xd4447b49fd80c6) (w 0x36e625584b89b67 0x1c240808e5104fd 0x93c38186fb0d96 0x5526e7c37106d6)) (q (w 0x6142ba4dd78a4e 0xd340b84dd98a4e 0x105c1c7416b82d6 0xe3e07086ca869b) (w 0x2aaa20bc51f096d 0x22923f4c5830fd2 0x37ae2ac89511742 0x2bba628c0f118a1)))) (q (q (q (w 0x318c0a284b70062 0x2bbe0c185270fbe 0x1a925b9c6b316e5 0x17c475e4c6385ae) (w 0x100c20585369bdf 0x382604587669c0f 0x2ed65da83bd0021 0x13bc22384271c4d)) (q (w 0x33ae1ce8cea9c1f 0x389a70bc5171c4d 0x2ba716c48f0906 0x2ba41b5426b84d6) (w 0x39362918e269c93 0x1eb4728c27d1311 0x20cc5d04e5b8ece 0x46408a87d69cbf))) (q (q (w 0x39be48688349cd3 0x209a73aca851049 0x9a41114e7f950a 0x3a166c7830a9d07) (w 0x3a1e240848d1c4d 0x3a2608f811d0fad 0x15dc2be85491c59 0x3642958e269d17)) (q (w 0x3660c28e8b0a36 0x3a1a28dcae9119d 0x14ae2bb857d0a92 0x145c2958a711c99) (w 0x914741452b8a56 0x29c6188863b0c72 0x389a741cae906e1 0x35432b4a4b9496))))))) (q (q (q (q (q (q (w 0x12e42798d691d17 0x13ce2c184a7096e 0x3c546b4c5e918e9 0x3a8e6528e689d1b) (w 0x33c2756c00d09e5 0x3aee20384a716a2 0x3ab475d89810fad 0x16624c0c4a70f9e)) (q (w 0x389c78a84b50866 0x26062c184a71302 0x26046bbc3c91aed 0x13624c0c583094e) (w 0x34a41e84ebb96a2 0x115c1354ebd8de2 0x3afe03186c484d7 0x13fc4e74ec180ce))) (q (q (w 0x1494763c827139f 0x30fc02e83ce9d93 0x3b3e63588269d9b 0x13fc22d8e2708f6) (w 0x383c3998825084e 0x3b5c28b8ece9daf 0x13fc22d8733104a 0x1bcc73b4ed79c1e)) (q (w 0x385a771c2cf059a 0x9ec58f4ee7884e 0x18f4332866704ea 0x9d62e98a190c5a) (w 0x207c13a8aab1051 0x112421b845b105a 0x3b9c2418767088a 0x3b2441a883109fe)))) (q (q (q (w 0x31aa13aced71046 0x209c27f827b88b6 0x36c4124a1984ea 0x9d45fb8a19163f) (w 0x9d676b84271c1e 0x9d450cc5171d0d 0x336435342759d8e 0x336628f8e2698d7)) (q (w 0x273c413847b1c2d 0x15bc2954e17884e 0x14ae4e788270ada 0x11242b7c8e711b1) (w 0x15b428b8e271216 0x9d470b84271c1e 0x2fdc25388d884eb 0x14ac21382750936))) (q (q (w 0x9ec41242759c2e 0x396a13dc4ff04ea 0x209c29385171c5a 0x9ee764883504f6) (w 0x9ec4188a191d9d 0x9d441284ff08b6 0x1124222856e84eb 0x1126208881c84f7)) (q (w 0x334c1cb86511341 0x2b5c37888248a57 0x231c0f4456d874a 0xe1464088288adf) (w 0x174c44f48e7872e 0x321424a88290ece 0xf7a24ac27508b6 0xe14411845b0ada))))) (q (q (q (q (w 0x12d42d184a9092a 0x12f22b6c4a904ea 0x9d42b6849b11ce 0x15b630e84070816) (w 0x126c79283e70de1 0x20d45b28b510e5a 0x101c20585a30ada 0x9d425b456d8c3a)) (q (w 0x2d9c5f1472d8952 0x1a4c317869091cf 0x273e13a81509217 0x39f250ccd1316a1) (w 0x2d9425381511662 0x2e5473e8d8897c7 0x243c2dd81ff0c2a 0xf0c08e811f03ae))) (q (q (w 0x2004045826f16ca 0x80a487c27d0ece 0x243c40e8301143e 0x9bc33b8e6f0f16) (w 0x9f43b388010116 0x2fde3998b64921f 0xdbc707c3591039 0x209c27d8395129e)) (q (w 0x2fdc2a78b5109a2 0xf0c3e7878b121e 0x2e541f8439596ca 0xdbc137880103fe) (w 0x20c1ac82d1038a 0x1d847348119103a 0x2d941e183950236 0xa6c6ca439581e2)))) (q (q (q (w 0xb4416681c90532 0xd641b7827904e6 0x46c734881d003e 0x3c45b2882d103e) (w 0xe32268c3951056 0x2dac2c887150baa 0x369403680030da6 0x160409a89b5152a)) (q (w 0x20a407883d5103e 0x13443c583951056 0xe13e827917c6 0x32c4381895b0675) (w 0x314c0988a950612 0x1e2c001836f06e2 0xe54415858109a2 0x20a4416881f01e2))) (q (q (w 0x3aea001c67717c6 0xc5b284a71a26 0xc260418c5e8007 0x9a43e78e7d1a6d) (w 0x1aac3358b5316ae 0x2d9450c80031062 0xe343078b52871b 0x2d942aa80031062)) (q (w 0x15545a94003871a 0x3a1c2b9438d8c1e 0x2d94755854f11d2 0x1aac61643958d56) (w 0xf9402183ba89a3 0x160c6dd44fb87be 0x15ec13a85768da7 0x243e1e684da8e2b)))))) (q (q (q (q (q (w 0x2866152811d05c5 0x2f8e03c83c11cd9 0x2fde41a85270a35 0x207253eca7d1cd1) (w 0x46c53e8a6717ee 0x208a5fbc4a71536 0x20c27f876713c2 0x20e7348a7d00f6)) (q (w 0x13fc25389fb09b1 0x20e497808313f7 0x20e0418bf7104d 0x5c253ecb5109ad) (w 0x25c0c080c704ea 0xdbc18f8ae904de 0x2fde40e835906d6 0x5fc0bb84eb0299))) (q (q (w 0x1c0c37386cb014a 0x1d9c5d2836b0666 0xa6c28d815917ee 0x207c1ac82cd0532) (w 0x29640e801f105a 0x2920a6c53d1249 0x20c0788e690236 0x11c41c688308107)) (q (w 0x209c27f8e7d0ac6 0x20c41a8a67096e 0x332c4004083894e 0x208c751839904ea) (w 0x3aea041ce690106 0x20e04184a712de 0xdba052cebf0e55 0x19c4611417f8452)))) (q (q (q (w 0x1b9e6b186a689d7 0x2e125fbce0b0269 0x3b0409a4c238742 0xdbc1148a9e985b) (w 0x8cc4924c5f86d6 0x37b2658cb7518a6 0x2e641b7837106b6 0x34dc134899c9997)) (q (w 0x17f269bc66b0d46 0x1aac69b4d6388ba 0x249e4938dc09bdb 0x576060815d0189) (w 0x39322e4c5c91995 0x27a441a4e178a2e 0x25f441449e98006 0x20c461a8ae913d2))) (q (q (w 0x27a6001883517ca 0x39361cc894f1989 0x16045b48a951b29 0x206c17d87a496d3) (w 0x31860748c609b2b 0x396e353864f05bd 0x97a38cc4390e31 0x248212fc311046e)) (q (w 0xc4650180e90046 0x238c2dd8a2105cd 0x39c3db4e6983ae 0x168c3864e6d8f2a) (w 0x131c3218e328e1b 0xb440d4ea3899a 0xf3c2268bf49d77 0x3cc07c8eb897eb))))) (q (q (q (q (w 0x3cc07c86c49d73 0xd6c1aa86c89d7f 0x14541fb85109d8f 0x145601688728a23) (w 0x25d2764c3c71501 0x12c44c749758962 0x12ac4e086568963 0x87400c8583053a)) (q (w 0x914160498f8432 0x88a0dcc1b90b36 0x644c781b90e62 0x2ffa122c29d0b06) (w 0x25e41be498f824e 0xdfc0de8ecf8b3a 0x160c2db85b503be 0x1d5276bc98f048a))) (q (q (w 0x3b3c0de87559466 0xb9c0dc894c9dcf 0x3b9c0ef85b900b6 0x263c122829d0b06) (w 0x1ce20dcced70c12 0x91476781b3037a 0x37dc3fc42458b06 0x916122819b020e)) (q (w 0x9144c7c3cd1501 0x1fe20dcc5830372 0x27cc09a4107820e 0x18546148016848b) (w 0xa744f78acc8ff3 0x30a678a85989503 0x133c1114ecf8bee 0x1d547678016899f)))) (q (q (q (w 0x41c39884cf0b06 0x133e3aa805b03be 0x31d2767ccbd1195 0x2a4c173894d0bee) (w 0x5c0ef81071e2a 0x12a425c45f780b6 0x145c2918e2a9daf 0x3be619786789ddf)) (q (w 0xfc24a1c2a31285 0xfd2781c37f06fa 0x2492783c3910912 0xdac341824f0836) (w 0x106e5af8b6306e2 0x282e02180411415 0x36061dc8d811ced 0x20a44188b3f1069))) (q (q (w 0x192c33989de9e1b 0xe941eb8be69e23 0x163c321857f0996 0x32cc48243d78b26) (w 0x300451745939546 0x3382517cc5b0ffe 0x3a3c16889b50096 0x34f25f3c1031652)) (q (w 0x362c2af85610a02 0xb3473b82ce9967 0x34f63568d3699c3 0x72c2d7452d8a5a) (w 0x198c31e8c6a8397 0x29d62bf8a7498d7 0x39de28b852310b9 0x317277dcefb020d)))))))) (q (q (q (q (q (q (w 0x1aac5d74c5d8236 0x9ee2aa827a975f 0x17922f7c6ab0bdd 0x97c53845e58b82) (w 0x36060258d8094e3 0x35522e2c19b0b89 0x391c5404d55874e 0x281e6838a069c8f)) (q (w 0x11e66cd820f08f1 0x178a506cb471419 0x2d1c20d45e39a0e 0x2fc13080ae8837) (w 0x124c5b94261818e 0x644123816a9a0f 0x27e04f816a848f 0x3d426b4c3931ad1))) (q (q (w 0x2a7a6cdc6b30ce2 0x25345594f198666 0x35b64a68d6c9e3b 0x26fa792ca2f1299) (w 0x9742db495d92ba 0x359212ec64b1382 0x100c2c18d050bee 0x443aa45f7880e)) (q (w 0x2a4610a8a909e5b 0x3cce33284e30d01 0x261a79bc2270b1d 0x2a7a4c3c013023a) (w 0x4643d94f4184f2 0x153c6784f45822a 0x145c2918edc9e8f 0x3d3676086fe9dbb)))) (q (q (q (w 0x31c21a0c34119ad 0x96c2d74f4f88ee 0xd341f0425584aa 0x7cc1f9425b87c6) (w 0x3d4e7a5834e9ea3 0x365417b8cdf1069 0x206c6f582f1109a 0x3d5e2938ca49bd7)) (q (w 0x2c927acc3a1148d 0x1afc14c80cf061e 0x8c470186e90d92 0x16045ea8b75004e) (w 0x12a428b8c84819f 0x1afe27f8a82861f 0x2a0e0468acb1d21 0x38121d9cbd90765))) (q (q (w 0x21345738acb8226 0x88a748c1e51c0b 0x24ac4f783151522 0xc5625582a10d9e) (w 0x2b9c51e89310e9d 0xc540f2884d053a 0x79617a8e910ffe 0x282a18acacb1099)) (q (w 0x39842cc4931807e 0x36f47b84a0b8726 0x2b2e17a881a947b 0x3aea573c4a91b31) (w 0x148c497889705ea 0x2bbc0f28c649b7b 0x12f444b839f1b7a 0x148c5498ceb125e))))) (q (q (q (q (w 0x79440d4c658ffe 0x24bc44b87ff15de 0x23626dec8a51596 0x15c454883170296) (w 0x79444b854d0ffe 0x2a0e5418144862f 0x15341e58c97062e 0x79444b8a47094e)) (q (w 0x36f42938acb1036 0x22945738c651c42 0x206c17a8a8283cb 0x225c4fd892e862f) (w 0x2a021e5c1e50822 0x1ffc1e5884d160a 0x25ec06043cb8256 0x2a4427880af084e))) (q (q (w 0x34d40b38e07031a 0xafc5ca831f1576 0x44c08b8dbf057a 0x21347028315053a) (w 0x4e409d81e50ab2 0x325a09cc3170796 0xdac5238119063e 0xd640f28411112e)) (q (w 0x4e418b83cb0276 0x29e40178d528273 0xc5614e82e283cb 0xc5e08a84af1535) (w 0x2e121e5c95b1c01 0xf041f944f18a66 0x100458c8d0093f7 0x2a065be853f0a76)))) (q (q (q (w 0xe944be828d1051 0x10ec39984d71056 0x2d7c5b1855f0a72 0x20b461a84a70ac6) (w 0x2a4673a8a839046 0x200254dc5271cfd 0x3572565c823011a 0x2f8438c847108ce)) (q (w 0x190c2508b2b04b2 0x207c41688d118da 0x3cec3c54b058756 0x3b0479583e296fb) (w 0x18143a5874d0e02 0x367477a871497c3 0x17fc31847158d66 0x190c33f85a90ba2))) (q (q (w 0x1acc1d588d10c7e 0x31964bd86368c63 0x17c433f894d1805 0x20ac3048c650ba2) (w 0x14e435987cf0c62 0x15442a58e270ad2 0x146c40e8ae9104a 0x153c5b288350306)) (q (w 0x38944004569904e 0x389c2b488230722 0x15a6413854b0aa2 0x3a0a318cacb10b1) (w 0x1a043418ac704e6 0x1acc6514c03903e 0x20a460a8a7298cb 0x1c0c4ad81550086)))))) (q (q (q (q (q (w 0xd5407e81eb1396 0x2624604827304f2 0x39443b38eeb0f16 0x1e2a636c81f105a) (w 0x2fe42634d018106 0x1c0c38d8b7097f3 0x174c4408b1896e3 0x36f607e84cc9abb)) (q (w 0x2a021d3c3a71725 0x39c47258e150e0a 0x2e4e416881f1cde 0x1408180ef0261) (w 0xcd410986e30002 0x38541b7836b04e6 0xeac0e640ef9c96 0x1bfc36a86f500da))) (q (q (w 0x392c1b7827d04e6 0x20b407789b5026a 0x39bc199881d0206 0x3bc50782cc81df) (w 0x40c168881d0206 0x12f2077c36b103a 0x90c0b641cd873e 0x12f4475809f0432)) (q (w 0x1ac432e8800813f 0x3be72f878b01de 0x3bc358865d1c1d 0x2f9441840ef9002) (w 0x26fa077c0ef02db 0x3643b34213889e 0xd641b78e4904fa 0x2094737865d103a)))) (q (q (q (w 0x200467f883101de 0x147c4f440d98d62 0x36c3e78bb5125e 0x10cc0a840ef96a2) (w 0x273c1fa81f70b42 0x3be33080ef0726 0x20aa0fbc4a712dd 0xf0c5da8b4b0ada)) (q (w 0x90e04281f70f9e 0x36322b6c65114f9 0x29f2121c0850486 0x15b46dd8123095e) (w 0x19c432b456d8786 0x48c256831b01aa 0x2d4406d83c5176a 0x7dc121856d183a))) (q (q (w 0x3be0b687cf01de 0x3644138be51389 0x3be61a80ef1046 0x20020b6c815104d) (w 0xbc4c640ef81de 0x1c12121c6510ed6 0x2e4c1a983570fe2 0x20045408abd103a)) (q (w 0x39bc40f882d1062 0x36441380ef104a 0x1abc0f840d997ca 0x7c619a8d7481df) (w 0x1b322b6c55b07c5 0x2704353465d987a 0x1fc60d68bac8dc7 0x137a40ac1af1641))))) (q (q (q (q (w 0x26a4dfc5b50d3a 0x209c57481850a4e 0x20945b28d4f106a 0x1f456d409b863e) (w 0x26c4df83cd0fae 0xdbc137827d0ece 0x1f3c02a882306d6 0xd44152865312aa)) (q (w 0xb8c57c883105ca 0x1fc44a4409b83ae 0x1f3c02a809b03ae 0x23c01881ba80ab) (w 0x32bc142823b0f3e 0x3c040d7881503fa 0x23e0eb8d0500b6 0x20403e8ea50f15))) (q (q (w 0x26e411805501e2 0x46c5b28ad11069 0xa143b388ed0f16 0x2bdc0fd883104de) (w 0x23c41480f103ae 0x1e2a0ddc7cf00aa 0x17c04d8b01026a 0x15441180f10376)) (q (w 0x6ee02f81348137 0x1e7e580878b01e2 0x2d941eb85d31069 0x47c09143d7904a) (w 0x20c407883d71432 0x6840d6879f15ee 0x208c41481d70136 0x26e3e78055011e)))) (q (q (q (w 0x295c30b8a210d4d 0x193c32982a30446 0x1f3c04d894d1cf6 0x2c5a04dc05503ae) (w 0xd4409a836f00be 0x1f5c3c582a51cf6 0x1f9478087f11602 0x154078808f0136)) (q (w 0x2a6a02ac1d70f9e 0x23e412816f09fe 0x29cc36280431829 0x39245748dd51b9e) (w 0x8fc11e8829011e 0x207c41681ff035e 0x2e6409a805f044a 0x20940018835136a))) (q (w 0x375403086c48137 0x9bc142836f0ece 0x34c09a89b50136 0x207c41680f1023a) (w 0xb1449e878b03ae 0x186064822500aa 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139101711269940),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,2072663),(34,1139537711398584407),(36,33853833920188962826453008),(42,8523224525002643939380),(46,132506655170695),(48,4685734325654326445253799078682676),(57,67627347927078),(59,32040223829836485148057604),(63,936859236700397701),(65,118209580834868),(68,9150665990447714459721),(71,64684468135888630563569716),(72,7379454324941129851014),(74,4612140924325849178129),(79,623988278763501615195526152336),(81,1491011),(82,17614096554156082378927485722017472516),(90,9445746397715199426717),(103,144296839433615389063801394304989993803782),(104,8302034753246343700625),(108,16711581748),(109,14899929286),(119,136905372393625),(127,14647012062339038109700),(131,1966243),(132,1335320),(145,968354193227153521),(146,117659959230615),(147,15369576611),(148,117659959222405),(156,138550613057660),(164,262466865186185465618499870747),(165,1153058958460182727),(166,2150175607069564678944540112306220),(167,9224371956933029240979),(168,125908847091913),(170,15369732297),(171,65893393982526506971357324),(173,51131451678741),(174,62870636581025026227159176),(176,1040449725181534344),(177,127008023134415),(180,1040455223410835663),(181,76170444013856571874582668),(182,1008924526111342644),(190,495452590235639891),(191,4161249325),(199,548888),(200,138554573168781),(201,139104396042430),(202,132506252443855),(203,8523427204579471057065),(207,486444288650149893),(211,1315079681447600132),(212,1315106069726666756),(220,127008962437301),(221,9194119190),(223,810742502202318980),(224,1026915284316102788),(225,1026919682631049348),(229,88860106489280708592648198),(230,14765629573),(237,127006882062511),(240,819750800968704134),(241,1035941177416278183),(242,101167217582213),(243,1035927981531652230),(244,279808000370424893023302664236),(245,5838675988),(248,563012082607071261),(251,1761485),(252,720660063086321799),(262,454917444944371785),(265,633901471333108000992504938695),(267,1794211),(269,139103322169534),(271,126456051843132),(272,1012666085185398941849200246788),(273,102266259734690),(279,3763527634444456501268),(281,892973),(289,69218788604267915004674185),(290,756683907134595094),(291,76171182140351088638034077),(292,132506655146182),(296,1859804),(298,56629546967087),(299,8781690634858846077128),(301,11953940559863398596612),(302,9261337508718981775522),(303,105016045478050),(304,62871743399174749788635270),(306,14430101654),(307,8523413684433464918150),(309,16040190086),(310,8781505959233355628593),(314,121510062096436),(317,140751918473423),(320,837766848812695697),(325,33551602663459632861003820),(326,277330609134629154882717171756),(327,71939609653742069299609796),(331,8855121755856098107416),(340,100067639189659),(342,1040447525889581191),(349,4058747614811174461495),(361,1121527164602957921),(365,255045269985431162929767718921),(380,140754199945369),(385,69521425950599287018160262),(388,7785431311701242953865),(389,33539064520742),(390,463918595274367001),(391,125909182669001),(392,30240126738437),(393,463918595274358809),(394,828762948898177174),(395,123709487784083),(396,9445858970105576833046),(397,122060489285782),(404,68725651234845),(413,307041168527758110209454997532),(415,1116976278525370388),(416,9335178530957926088861),(422,1459221260285812740),(435,56631627317295),(441,80273342496835),(444,122406432757869485536460806),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(451,144296506903556983148246651605430898327556),(454,139104395911375),(455,122406174444903459155132420),(458,9335137992516113432628),(461,1031448572972146821),(465,1026932878649892996),(467,436896997912944648),(468,508963389319012425),(470,391853304252145685),(473,17614360247760827874246398087079804932),(475,12027664488512367419398),(476,12027736546106405347334),(477,12027736550504854511622),(485,122406174453912857701670918),(487,963883583378350214),(488,1035941177416278150),(489,1035945575865442438),(491,38385799259653216021238124008192638998),(500,127008358662345),(508,7181353014),(510,1085494519158989007),(511,52231030382612),(512,15053020595190753755202),(514,923326993851793540),(516,932334193106534532),(518,6308945975),(519,986377388634980484),(520,6510272567),(521,119860593524899),(523,14698561693),(525,37782326469235226186367036),(529,4169419074803425943564),(533,4868332964281059952614886513688712),(538,1033125767164584837124),(542,68723637919792),(544,508966136890122311),(548,819754094738202676),(549,7637744768020833730696),(567,2150187988283678258524364139307054),(572,18611342099260499994968271632409772081),(584,72845344589573134576918664),(586,557136493995595237036408053812),(587,18610672720312785016853349397329739785),(594,262470492332655769768214151186),(600,1017933924859789459),(608,9334863232799689334808),(609,436896998181437463),(610,16980385847),(615,4868350302393597628638938247872644),(616,16980517069),(626,3557138452),(627,454917441991155717),(629,9445813956108596502734),(632,139102650925213),(633,69823915677937120580886660),(635,15053034108739421585474),(636,122060220588185),(637,98531217821736868141146180),(647,262472305979671133941301526556),(648,1567320846489067548),(650,8322211907),(653,98966516506679),(661,1135039062862299337),(662,1139534415682355357),(666,9445872513899338244253),(683,8523364151435908800665),(691,68725986926609),(692,72846008690374736117235764),(694,3579096243396443422728),(695,2535581008457013753881659217297452),(700,139104396026057),(706,7416473876490692534292),(708,37782953708079925550268453),(709,563005483389517861),(713,13503521121745284743238),(728,16711606425),(729,16711491737),(735,508967237274173517),(738,69823399128566814393819289),(739,8389484597),(740,2535581006945192283979031268245548),(741,110620845065367270690504742),(742,508950742586228783),(743,68727664844845),(752,13429734148748914294828),(753,279806489139381418888288976900),(754,37480722248663321169739820),(759,9335137982619367956642),(763,594281042772637945579015954601),(764,123709488251078),(765,1135039063399170220),(766,6510215247),(770,1648379043718479918),(771,2150175606163202355626892318523396),(774,1085494518957334694),(777,141303955652704),(781,1080995317645164718),(785,905324690440110213),(786,802222928558244470100425490481),(792,596756318240666385682344247348),(793,139104396042423),(814,123615875117863716935319556),(820,1080949679992528949),(822,1040455773166575782),(823,77378262682007271071334422),(828,563009333827764284),(837,15101255830),(839,1139543212379529385),(842,9445872508950931800237),(859,16980582625),(863,55531579007012),(864,12013199415),(865,1769950938648330244),(866,1787965337157812228),(867,103912238432348),(868,1751958533056086060),(869,1823994134176776196),(870,1842008532686258180),(871,945855437886111891),(873,1040457422433755271),(874,3252489),(875,3350793),(876,92368641335345),(877,3318031),(878,3350799),(880,68725651431484),(881,8781650082668305809570),(882,3350805),(883,9224371940433240883280),(885,3219749),(886,3252517),(888,14698602694),(890,3252519),(891,8486470657789723353222),(892,3350823),(893,1769972931565568044),(894,14352044320389790793794),(895,1783483730447679532),(896,14499618272979467206722),(897,1819512527466643500),(898,1842030525603495980),(901,2271773491464582780496249394085892),(902,2271884921785777626877429379833922),(903,3691192328),(904,1033125766064871882756),(905,1747451636101980164),(906,1085491217335320628),(907,17614299425299583302691257629165535298),(908,56630687965263),(909,3318085),(912,3252551),(913,3318087),(915,307041169708493860410606764060),(916,14942340130748496445506),(917,14610298737421724516418),(918,120410550468660),(919,279806488733480985624857468957),(920,127008962437295),(921,127008492937417),(922,80273342496875),(923,66497709304871532243255428),(924,92368775725188),(927,1026900988382969956),(928,900800198816596040),(930,3285357),(932,508967237811183693),(935,1134987379439861884),(938,131951194325124),(939,963850593599782998),(940,819735405523927094),(941,1035908187637710950),(943,1013398437112283152),(944,1040449724912705683),(945,657604719426961424),(949,8449559153044570308740),(950,54429382639636),(956,16912310325),(957,56630687752199),(962,67103316034363521415454728),(967,8523364144838167806102),(968,684627416702812184),(979,1085497264380436561),(980,563012082606710829),(985,1008886589873487968),(992,56631426015279),(996,1720413),(998,1004359347591520278),(1000,828755250437603461),(1002,1085491218744901768),(1003,810728206269186100),(1004,486444288650190853),(1005,131954817982561),(1006,138001058799772),(1007,15101100189),(1008,1135039612551176399),(1012,136905171460325),(1013,12349366324),(1014,68726255132717),(1015,122609976574115),(1017,1130472233530859580),(1018,463924642991120452),(1019,15302459539),(1020,8818584123005593862279),(1021,1116972980930379896),(1022,1117003217701371920),(1027,76473081297118850762317849),(1040,5838921781),(1047,2150175605558518084890695901216785),(1049,136901614051380),(1051,139104396026044),(1052,138548934582325),(1059,508950742452011053),(1064,2150098844208105591415719610859524),(1066,65894242622850079749456006),(1068,1085493419378811016),(1070,1117012568181407864),(1072,60755274673633356132974724),(1073,270245116378251269),(1074,170161456479589615759885613378070143942700),(1075,9150409303414520447096),(1076,5838921778),(1078,136905171460322),(1080,7342659925882862485639),(1082,9445818464106740195533),(1088,68726725288027),(1096,18777495556639118822869404287257206790),(1103,62129655382033),(1109,262473816140686350512724017158),(1114,1085491218744918212),(1119,824258248752439446),(1121,123710025072775),(1123,8389492795),(1127,491575),(1128,463922444504809545),(1129,463924093772251215),(1130,1013420430231478408),(1131,53332152991766),(1132,118211594543302),(1133,463918595274473480),(1134,463909248217432086),(1135,463922444504735766),(1136,68725987065933),(1137,130857387319462),(1138,824249994830913561),(1139,463924641380319239),(1140,16980386011),(1141,8117549265122436989068),(1142,40133852315665),(1143,67624126308374),(1144,47832447229977),(1145,2056412),(1146,140754468831452),(1147,34088551882774),(1148,47832917008437),(1149,5839020087),(1150,14094508165),(1151,30240126771225),(1152,1013428127752904905),(1153,53332152991769),(1154,60480052568134),(1155,13540387581146570522690),(1156,139104932823228),(1157,9335178533711067709628),(1158,2072825),(1159,1040449725516660871),(1160,9150490364358582894712),(1161,1040449725517078678),(1162,139102315454665),(1163,277331515939669825596911108140),(1164,103366375415977),(1165,819738705199775877),(1166,130854635397215),(1167,14765629641),(1168,30240126828564),(1169,91813382119446),(1170,262470492037476332793191841836),(1171,75566756056459235562979490),(1172,1842030525804879918),(1173,103366442524819),(1174,7933005284632488460420),(1175,1802455),(1176,47832446869511),(1177,454903698095841285),(1178,127008761372879),(1179,16980263069),(1180,68727664902197),(1181,125906363785385),(1182,101715093667892),(1183,11953940563712092479558),(1184,112713432350856),(1185,860288146155643045),(1186,77380587593317786634698909),(1187,13758963869),(1189,1071983718196240553),(1190,105015642783906),(1191,7932987261437885997188),(1192,16980582584),(1193,1013396238090027144),(1194,950360688727212182),(1195,16980385980),(1196,59380406312996),(1197,14942159953224739758086),(1198,77380550699847784177729733),(1199,1450046),(1200,89070240841860),(1201,1040445326731427912),(1202,450608),(1203,29140413816852),(1204,47832312782867),(1205,7583752209),(1206,32989040254996),(1207,1720525),(1208,14094467165),(1209,52232104517700),(1210,1017935026518900883),(1211,3691421734),(1212,125909249327237),(1213,1450044),(1214,15369691337),(1215,115457110523964),(1216,1040457422433845300),(1217,14899929238),(1218,1076486768202145926),(1219,569519521387309359252769267859),(1220,8389001245),(1221,7583793169),(1222,125909249630372),(1223,1040455773166428295),(1224,1459226207484157956),(1225,4612122900580148682777),(1226,34088551882790),(1227,62128917299273),(1228,1121496374854353048),(1229,108307264643142),(1230,140754468847838),(1231,17614360195764021198591594200123359236),(1232,9298240002969432588484),(1233,1139514621721690274),(1234,9298240002969432588421),(1235,508960089106333764),(1236,32989040255012),(1237,563012082606768164),(1238,101167352160420),(1239,114362699776135),(1240,101167217918013),(1241,1126024165750956215),(1242,1677901829),(1243,8855464076159572877366),(1244,8855400994427634491478),(1245,62128917282889),(1246,1153054011731607725),(1248,138000387637410),(1249,8389042224),(1251,30240126844950),(1252,68727664943149),(1253,5838675976),(1254,10133643272),(1256,8855464086055177527368),(1257,12818817077),(1258,1067478469435760772),(1259,1085498363892047953),(1260,563017029805252677),(1261,262470492037476336092465086468),(1262,846777897297813668),(1263,8523413677835724071074),(1264,53332488560657),(1265,56628540219439),(1266,4612194984565687418948),(1267,851279847053607069),(1269,141303955292272),(1270,9194119188),(1271,101167217918125),(1272,463918594066161671),(1273,756683907134595081),(1274,1139536614974136489),(1275,391858252256043033),(1276,83019436843078),(1277,936862535436533895),(1278,40135865606151),(1279,5838921766),(1280,140754468847806),(1281,29138735923205),(1282,2535563673064448460006931931799569),(1283,1787980734951661572),(1284,16711590057),(1285,8449626711988192723080),(1286,217711691661358),(1288,109407917236249),(1289,139104060407996),(1290,563000534983155732),(1291,1085487370991116421),(1292,968375087236694163),(1293,562979093835128857),(1294,563003283292266521),(1295,11207630873),(1296,122608969900183),(1297,562980193548083225),(1298,29139004497928),(1299,15369732229),(1300,16711483516),(1301,124258908332187),(1302,137454121574547),(1303,1564835),(1304,108308271325257),(1305,80273342496881),(1306,64684541936387269961474200),(1307,139104396026076),(1308,62126568210449),(1309,51682885550135),(1310,8276203600957061104902096953032733),(1311,16711590041),(1312,1153054011731583152),(1313,549710364954037452123342520454),(1314,1802309),(1315,1761476),(1316,136904231526496),(1317,69219305189670870863740980),(1318,60480052420678),(1319,495452589698629654),(1320,508946894765105169),(1321,127008962560166),(1322,117657945956485),(1324,123708883902597),(1325,118210789040275),(1326,14430027926),(1327,60480052568102),(1328,896317493198864519),(1329,69219342092158518741434525),(1330,56630419439654),(1331,16980386007),(1332,569516195697485668369336287366),(1333,67627347927110),(1334,1153045213423935648),(1335,16980386002),(1336,9445818447611515347106),(1337,563017031214735420),(1338,1071983716048068679),(1339,1040455769877504071),(1340,14093983877),(1341,1605725),(1343,508946894630821896),(1344,123315045795675641727344706),(1345,64986404195164386161655860),(1346,6510313559),(1347,53332488618063),(1348,127008760733831),(1349,124806919266468),(1350,463918595878494230),(1351,495452589698654246),(1352,54406274073133231003729972),(1353,1679539),(1354,463926293533237255),(1355,77379443638467942919012514),(1356,14499618258134516482092),(1358,9482639885311252045960),(1359,32038969469258819210256406),(1360,454903699236659205),(1361,56631627399206),(1362,463926292795432998),(1363,1085491218744918152),(1364,140753461821619),(1365,130857387729094),(1366,8892371098750474584199),(1367,8191322731717166416004),(1368,1135007172124975158),(1369,9445818455308029493410),(1370,905331838540906661),(1371,140754267390015),(1372,1153043558652370966),(1373,125355601207437),(1374,16711606441),(1375,68725987065885),(1376,140754468700333),(1377,68725987008541),(1378,1153060608935534749),(1379,37783470270965980770877486),(1380,15101255837),(1381,810732054760718388),(1382,6789226075725002719382),(1383,3557163037),(1385,563012082606874641),(1386,463922444504342535),(1387,8486403092793753395252),(1388,51682885181459),(1390,14942340133497879494722),(1391,1080963973643952181),(1392,2292174748450272631195334898532358),(1393,7583809553),(1394,2292179711394285029385142635282476),(1395,1843419),(1396,98966516506685),(1397,522466313918402277334697787524),(1398,139104194666718),(1399,1013411082101039257),(1400,120957151789188),(1401,109963377180735),(1402,633901773896658357116427010258),(1405,56631426293839),(1406,824251101054427268),(1407,8389058589),(1408,6752319063033396625460),(1409,3691421725),(1410,544748022747916159299384582196),(1411,1085494518957400233),(1412,1085494519158726825),(1413,14765670469),(1414,1548336),(1415,563009333827960868),(1416,508960089106317320),(1417,62128917282893),(1418,140754468716734),(1420,123314603042287727034376258),(1421,9445858922276820926486),(1422,6510313563),(1423,999907981007700020),(1425,47832917008403),(1426,34088551653395),(1427,9150589481488167305336),(1428,391851654649405465),(1429,495452590436966473),(1430,15503769763),(1431,1153060609606656188),(1432,118211594543305),(1433,47833453633555),(1434,127007083225174),(1435,463918595274121235),(1436,123709890871459),(1437,515044718053547161499015979150),(1438,391843405828792327),(1439,563012082607079492),(1440,138553766846531),(1441,16912310332),(1442,68916889231292180689322141),(1443,8389484636),(1444,68725651243067),(1446,9150431836806961201304),(1447,792726454291169289),(1449,139104396099806),(1450,1040445326866129032),(1451,139104395968702),(1452,56629546868774),(1453,9298127387684947132540),(1454,30239858483222),(1455,8389361709),(1456,5839020054),(1457,8389361723),(1458,139102583685172),(1459,56631425687559),(1460,17614360282423148789742580149585592324),(1461,59380540940324),(1462,463924644064911433),(1463,1035913684591624247),(1464,262467771732989741396790706180),(1465,1085494518890496176),(1466,59380540940356),(1467,168797668150216573936684183442075429158916),(1468,17614238568165740544017971682778382365),(1469,51680335224854),(1470,54407270156780814337646644),(1471,7181320242),(1472,1085494518957662409),(1473,56631627014151),(1474,14765711556),(1475,8892235975917911023752),(1476,1548350),(1477,279806488991789446951831265309),(1478,495452590638293065),(1479,14765711429),(1480,1040445877025054856),(1482,108312969494662),(1483,491579),(1484,1024059),(1485,436889300592959505),(1486,76171551124778208997392574),(1487,132506654916774),(1488,16711950520),(1489,130856783429755),(1490,385041),(1491,1126024165750923445),(1492,30239925518361),(1493,1135030266031128732),(1495,139104395690157),(1496,62128917159965),(1497,139104395952316),(1498,8043748802220925706402),(1499,2271899778577775274351287710793772),(1500,1035950524204638342),(1501,132506655146150),(1502,981902380337037398),(1503,515045322516465967765447049350),(1504,53332622827593),(1505,122601385640006),(1506,16980385988),(1507,1765472634030112814),(1508,115453620437000),(1509,8389091383),(1510,130857119236286),(1511,1153045214430683344),(1512,3691192340),(1513,9150666055327424430270),(1514,56631627382820),(1515,1139547059999326328),(1516,56628540227631),(1517,9150670547930928717944),(1518,16712081592),(1519,125358420066436),(1520,152464945569180218110223820248575415361554),(1521,8449545648294411444359),(1522,2040049),(1523,391847256132911129),(1524,882794597205459076),(1525,9334786668309637005398),(1526,4169401060405856100425),(1527,8412697195593711812805),(1528,1026940575902449864),(1529,8892371088852520714312),(1530,9224335917139552092294),(1531,163423802254455456680412069894),(1532,4169450601101000327247),(1533,53332622778385),(1534,138001058799780),(1535,127007955943587),(1536,10939768893),(1537,445705566861896845269548892212),(1538,51133398310982),(1539,51132458672198),(1540,8389115933),(1541,486444291670548557),(1542,1157552112794124454),(1543,1157552112257278118),(1544,14430052485),(1545,112713431916677),(1546,67625804152854),(1547,17614339982688731633137788339647512615),(1548,4026900497),(1549,563012082606833724),(1550,15436906723),(1551,10939768894),(1552,62129655521297),(1553,125908847091845),(1554,139104194666711),(1555,8523395679379461947524),(1556,1062975421309206734),(1557,8117490733720645378193),(1558,14647043593583743647762),(1559,6789217068525882196125),(1560,53331616145476),(1561,121504424362044),(1562,1761373),(1563,9445196884334564794393),(1564,734167012603887740),(1565,13422428227),(1566,47833654960135),(1567,132506655170758),(1568,563012082606833717),(1569,3691372566),(1570,563012082607030325),(1571,9298240002969432629444),(1572,1026906485336866871),(1573,130298906689604),(1574,144296838723706290810476723457673614475268),(1575,56631426162767),(1576,10133889074),(1577,6913040431),(1578,999917328870596761),(1579,563005485335814217),(1580,3691397145),(1581,2072739),(1582,824242854582845526),(1583,3911007015290383048726),(1584,14499438108649850052614),(1585,9445804944508811927703),(1586,1085491220154384585),(1587,9335178527112722612397),(1588,1819516378978680887),(1589,999903579136122950),(1590,306291020768355467637944521104749826048029),(1591,1085493419445756077),(1592,6510272592),(1593,129757876101284),(1594,129757876101316),(1595,1040457421293019271),(1596,1080995317645303982),(1597,97314363261036),(1598,1121527164602982497),(1599,17614177713508382658974751463701684228),(1600,563012082741321796),(1601,1040449725382860996),(1602,125908847050953),(1603,508946894630887441),(1604,9445818463006959935664),(1605,118210789040263),(1606,68725987041367),(1607,563012082338472009),(1608,1139548152262303761),(1609,4161183773),(1610,1126026915805282482),(1611,887312493034512518),(1612,29139004497942),(1613,15089828501747556081668),(1614,139104328884425),(1615,1802387),(1616,423386197419933718),(1617,9445818456959444811977),(1618,14765596805),(1619,62128917127235),(1620,1040457421494231175),(1621,1794203),(1622,8818579612809165349060),(1624,2150190464163867563800249177227322),(1625,2535563673064706745951360481869868),(1626,127008761307337),(1627,127008962584740),(1628,1031427680908943513),(1629,1153058959735447774),(1630,8389115957),(1631,83017289097266),(1632,1153054010859184318),(1633,75321446023236),(1634,127008023060630),(1635,1324087980348203017),(1636,10847149439983603335174),(1637,37782842978067640652152880),(1638,123709488029849),(1639,905324691513876630),(1640,15839568035),(1641,15369650377),(1642,16980476129),(1643,1139548160517439645),(1644,8154388734265127051316),(1645,3911160138226731360260),(1646,77380144857966262831538351),(1647,3691421721),(1648,10847144912743133528070),(1649,118211594543254),(1650,129757741654180),(1651,15089733919008555704326),(1652,34088551882777),(1653,15369773261),(1654,2040033),(1655,2150190464163867563800249042944044),(1656,122060220809351),(1657,68723033915428),(1658,1080994217999245484),(1659,15369576595),(1660,14899929223),(1661,8892091843135501639689),(1662,138003609215111),(1664,118209580007448),(1665,118211594215559),(1667,1085494518890438832),(1668,77379554481049320330674244),(1669,32040297616812779986280454),(1670,68725986926665),(1671,127008962543780),(1672,562979092895604761),(1673,139102650998985),(1674,981897982155882520),(1675,16980304029),(1676,1085481323140251784),(1677,13429788191944442880044),(1678,139104328909025),(1679,99516138307731),(1680,1013429776953188487),(1681,1071983719337238694),(1682,62129789542417),(1683,1135039063399170237),(1684,122060489285767),(1685,900776556631875651),(1686,14831853648),(1687,9445872507299181199522),(1688,968342646945521717),(1689,423386197889835030),(1690,14765301893),(1691,1153060607727730850),(1692,563017029805056045),(1693,779215655408902277),(1694,1139534415682830498),(1695,563000534513369133),(1696,131957436235919),(1697,391858251249393671),(1698,139103053660328),(1699,495452590168531017),(1700,1031434827667406980),(1701,68726724976693),(1702,68723168157732),(1703,62128917241929),(1704,47832447107091),(1705,116010826244260),(1706,436896997912944662),(1707,463918595744276548),(1708,76171182104325593174352068),(1709,68725986951197),(1710,1010196855158174859230102298690),(1711,8523413693230765883526),(1712,563003284634443793),(1713,6510207049),(1714,69823804974946435258982534),(1715,995364241152581668),(1716,1085494519158907081),(1717,423386197419933721),(1718,6899911046515666501794),(1719,131957302001805),(1720,463924093772177430),(1721,563009333559263261),(1723,1040455773166649551),(1724,1157556511042060466),(1725,563012082741321764),(1726,67706598095883976588689504),(1727,563012082606833700),(1728,3763487111394867273767),(1729,279805279438672425981776543748),(1730,6107619353),(1731,30830486416546749686530052),(1732,15235514564),(1733,6510329933),(1734,110514207260805),(1735,30830043577577798159613956),(1736,8523413684433464918167),(1737,7895945109968381460552),(1738,1135044007711178776),(1739,121509860581509),(1740,15101288658),(1741,132506655138011),(1742,1153054010859167904),(1743,8781690611767021191318),(1744,1071983720276615337),(1745,1085498366040055973),(1746,21763099804354644795244548),(1747,247607957346947703477347958790),(1748,32038674285319895036256262),(1749,508967237542551600),(1750,1008926177124515936),(1751,262470492037476332790507159556),(1752,122060220588179),(1753,105007051874326),(1754,103915929854108),(1755,55528894382125),(1756,1605779),(1758,51682885550105),(1759,1031424932129742981),(1760,9224444015624163000482),(1761,391847256133115929),(1762,51682885648409),(1763,963883583378350217),(1764,130857387704455),(1765,68723436593188),(1766,1035949974515990728),(1767,18611342091828325623268568280858771460),(1768,309519165997544756919495245870),(1769,1085497266528452719),(1770,217710416355372),(1771,125909182521501),(1772,1013431975908974737),(1773,3210048751038498021398),(1774,104465954168995),(1775,968375085223272584),(1776,463922444504735795),(1777,100617461989529),(1778,981899631222128785),(1779,1564849),(1780,1450039),(1781,138555177050236),(1782,1139543211775852706),(1783,9445818445962918887597),(1784,2150158270771006118244577152786476),(1785,1153058959735447742),(1786,761925),(1787,132506655170726),(1788,279806488733480985624857452573),(1789,1182079702824601934320332160512943456423944196),(1790,144296838723706290810587421937615168020501),(1791,2150098843603716468584700197396484),(1793,10773353456489376153604),(1795,1135030266232430748),(1796,7416401858482093326352),(1797,19949194611137382822518790),(1798,62129789599789),(1799,100067638239284),(1800,122406174444905658178387972),(1801,6641575525653079162932),(1802,68727060545581),(1803,1013431426019131444),(1804,680100174420918345),(1805,8302039249149591191604),(1806,1819512527802261548),(1807,981897982156128310),(1809,69823804835317797937102870),(1811,981897982156111924),(1812,1085493419445690537),(1813,119860593524904),(1814,8302016732799110881332),(1815,1153060607727411379),(1816,1008889885857603637),(1817,10847149439983603335191),(1818,68726725247029),(1819,67623992074276),(1820,77380550699843935887032524),(1821,247607957420766206619247853574),(1822,1819512527668027438),(1823,92369446740029),(1824,563000534983155748),(1825,125909249589285),(1826,391858252457369607),(1827,101167352160406),(1828,98966516506686),(1829,8389115963),(1830,8523364146487838040226),(1831,1139534412461129885),(1832,68727060275217),(1833,262470492037476332793527386156),(1834,1085469776657326242),(1835,47832312815641),(1836,1747451633954234372),(1837,8781650082668976988326),(1838,981897982155915292),(1841,141302344679536),(1842,9445818464106471563440),(1843,9335178527112722489501),(1844,71939609667245170526445737),(1845,3691421718),(1846,7895909108658213396501),(1849,7583752239),(1851,1117016417478754424),(1852,1324114371378864147),(1854,1139532215585505332),(1856,10884056434532395089986),(1858,2068969206095951766085968437755908),(1859,8892344073304956895284),(1860,7932924209393097015348),(1861,1126024165750661267),(1862,8892371100950639263949),(1863,47832447000596),(1865,76171182104325591294902436),(1866,6789217066326187851933),(1867,9335137972723360481437),(1868,463924093772226582),(1869,508963389318815791),(1870,30830043577577798159638532),(1871,139103724904655),(1872,1117016417612955768),(1873,10847149437785721061430),(1875,557127425280862479029104746518),(1876,72846304045459243500118178),(1877,9335065932723052249140),(1878,8523427206779433664659),(1879,8486466154740724072582),(1880,2150158273491163044391430960373764),(1881,60150848751903525773131908),(1882,91812912316438),(1883,76171182140351089174904989),(1884,32038969473756370248589316),(1885,11275305047),(1886,8486502193434623328456),(1887,1787965337627713540),(1888,14647043593583743614985),(1889,262474421489161483201370275844),(1890,10773348928149528936452),(1891,213862125658156),(1892,1040455772226904199),(1893,436889300727111688),(1894,8892371100950370828488),(1895,1135039055009398837),(1896,140754468593854),(1897,1062975420302393508),(1898,1085494517682479270),(1899,1794244),(1900,139100570427549),(1901,1071983718800367782),(1902,1013431426019295304),(1903,8264961052936457592857),(1904,9445872508401847091374),(1905,14462706751190205644806),(1906,860291444757594268),(1907,72543998803576541917888646),(1908,1819516378978697269),(1910,1130507972356915350),(1911,123709890871464),(1912,136904701681871),(1913,391843405828898823),(1915,1842034377115516977),(1916,563009333827764277),(1917,1892515),(1918,124809201172684),(1919,8523220019203456442530),(1921,7416320781044350500996),(1922,436900845800972297),(1923,132504910110856),(1924,116004987002902),(1925,30831113605845255811284996),(1926,76171182099796696255463476),(1927,127008962322565),(1928,1130530511607111842),(1929,9335092956518296076445),(1930,125908712800453),(1931,1819512527667970077),(1932,309517048790814330843264393238),(1933,1026935627428962436),(1934,9445818455307559731362),(1935,32989308690452),(1936,1076480171736342663),(1937,454892702778236933),(1938,12819292332),(1939,925743),(1940,14831853655),(1942,8855419053362740609158),(1943,51683154124822),(1944,1783487581959716913),(1945,68725852823612),(1946,75566055071188231870718099),(1947,486444291670286381),(1948,15089828501747555958788),(1949,463924093772177433),(1950,74961886858866202663002137),(1951,10847149437785721086006),(1952,279806487847965200946747875350),(1953,9150485859658302169097),(1954,8265109703064537825376),(1955,123709488251015),(1956,1139534964633067703),(1957,12819284141),(1958,2150116177182228783602249391816713),(1959,62128917241873),(1960,7674750867052342616231),(1961,9298019304594774343836),(1962,8264843959346145959961),(1963,123708548292741),(1964,15369691269),(1965,47833654960145),(1966,3800421132488084480025),(1971,65894242622850078675615876),(1972,56630687899703),(1975,53331481927709),(1977,1548343),(1979,1365185175439622160390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711343 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5dc059803d1b49 0x8fc11e808f028e 0x9bc0ff8e49136a 0x3f409a836f00be) (w 0x20d41ea881f104a 0x1e3a047c3510006 0x184173808f0786 0x1e2c0eb80c9054a)) (q (w 0x1861628055127a 0x12ec047c27507dd 0x2e7c2bf8f0d070a 0xf1c7648079055a) (w 0x26e00181d71952 0x7fc11c83990071 0x26c3eb81ad010a 0x2092030c1d700c2))) (q (q (w 0xf0c29c809b899a 0x185c0ed8dc1074a 0xe9404d40b38f9e 0x37044a5853909aa) (w 0x3bfc17380f11e22 0x1f3c030894d03ae 0x9e41398b708137 0x174c31486270b1a)) (q (w 0x19b40cb857f1052 0x17fc304883114aa 0x2cc11183070136 0xc41a83d5105a) (w 0x3c441628055127a 0x75c77f82e701e2 0x7c3e78061129a 0x34e304809a8167)))) (q (q (q (w 0x3c3c3eb80d71929 0x3bfc1738f111952 0x1f3c030894d03ae 0x9f470481fe81af) (w 0x2cc31481c304de 0x17fc06b88290ba6 0xc41a81d70136 0x186069883100c2)) (q (w 0x30d404dc9bb104d 0x256c05e87ad1d4e 0x9cc0ff87030066 0x207c416826f04f2) (w 0x174c10d88348167 0x2cc6d58629104e 0x185c1358223060e 0x4c400587cf0bfe))) (q (q (w 0x2ce09a806300be 0x2cc6e08a211295 0xb9c07888ed0ece 0x1f3c788894d1dfe) (w 0xb1449e878b03ae 0x2ce030882300aa 0x9f405d817306dd 0x2ee23a88ed00d2)) (q (w 0x75c0598d3b0ece 0x154162893d0f16 0x1a9a059c0611046 0x1a2c04d40bd9dda) (w 0x2cc418409b986a 0x3a2404d40b39052 0x18441188310166 0x16344eb83de8137))))) (q (q (q (q (w 0x36242988cd88167 0x392414380b3070a 0x20a441183511e4a 0x39a435340b38afe) (w 0xf2441a80b301a7 0x2e7c347864b074a 0x75c04d8b070c12 0x7fa04dc98100c2)) (q (w 0x3bfc3b38281035e 0x2a243fc8d250546 0x17dc7098d650bfe 0x161c2c18b091b42) (w 0x75c04d85a30f9e 0xf5a059c0611046 0x2a240ff80fd0342 0x1d9c14288251aca))) (q (q (w 0x208c05988290176 0x154162893d0f16 0x35e03081d70136 0x7fc0b9c05f1395) (w 0x35c2bf858f0342 0x20d42e98825050a 0x1d9c0eb809b16ca 0x208c05988290176)) (q (w 0x15449e878b00c2 0xf744e540bb858a 0xe2c2f185390dce 0x174c3c5882d1e1a) (w 0x35e41a88291062 0x35c321857f1c45 0x253477f82e701e2 0x2d943e780bb1e22)))) (q (q (q (w 0x208c0eb809b104a 0xb1402a893d00c2 0x2205dc8310166 0x30244e581eb00c6) (w 0x2a84069881f06a2 0x2e7c32583a51666 0x20a405d8b070c12 0x20945b288350166)) (q (w 0x1e2c03088230136 0xb140eb8055127a 0x127c5e186a680ab 0x15440040618c9a) (w 0x26e2388d5a80ab 0x2ce11189c11365 0x19f205dceab1bd9 0x1784126825300e6))) (q (q (w 0x24941ad8c5306de 0x1ca43a38b9916be 0x20942ad8b0480e7 0x2a14638808309fe) (w 0x32c2069c083104a 0x12f441483851732 0x13fc2808719190a 0x20b45428c711b16)) (q (w 0x15045b28835103e 0x34c4118083104a 0x34e02a882b0f16 0xed456c8abf17ed) (w 0x240c2a080fd03d6 0x14f423685c881af 0x157c2b18b5f08c6 0x35c4128c351506)))))) (q (q (q (q (q (w 0x20d440f882d1732 0x35e41588230006 0xcd40bbc41b0ac5 0x15406b41978a16) (w 0x209206bc82701a6 0x70e2af8c3516fa 0x76e6f6838d1cf9 0x117429e8073106a)) (q (w 0x26ec2b1883108ce 0x20b43e78825186a 0x35c0e18539103e 0x20ac41380d30256) (w 0x4ac06b8b7d00aa 0x154415882701a6 0x2094162831281a7 0x35e02a882b186a))) (q (q (w 0x61c1b880b70ecd 0x116c2878575066a 0xe141ef897307c2 0x20b406b878b12e2) (w 0x14e40698559103e 0x2d9441a84e309fe 0x30d441283ab180e 0xf7a05bc0551056)) (q (w 0x149469e40d79616 0xe9456b8b1e8387 0x93412985ae847b 0xa0612a836f047f) (w 0x1a04156c35118d5 0x149c3d68ae91812 0xf5405b823d096e 0x70c41a80551056)))) (q (q (q (w 0x2de3e780d30a72 0x305411ec17506d5 0x240457488250d02 0x208c27f8e170a4e) (w 0x14e40e18835016e 0x2cfa183c7cf01a6 0x20a441885811616 0xc1c189cc8518ca)) (q (w 0x70c41a80b71046 0x20ac3e780d30a72 0x291459f430780aa 0x2b1c35988308717) (w 0xdac1a8824f0d46 0xf5e331881f06e2 0x149c57486810d06 0xc1c21f831309fe))) (q (q (w 0x15441580b71046 0x34c29c81c3106a 0x1f8470b40b78f9e 0xc1e411863118ca) (w 0x149c21b8ae91805 0x333a189c4ff1c2e 0x32945808801127a 0x20c41898823058a)) (q (w 0x20c5b2883501a6 0x240470b892e8627 0x2a4066817887bb 0x18c76084370153) (w 0xf7441183d111da 0x2d7c50687030db6 0x4c409a8b990502 0x3c40e183a5106a))))) (q (q (q (q (w 0x1a2c2a78f4709ae 0x207c41687cf186a 0x2dc06980551056 0x3f446f40cd8f16) (w 0x2f20e1c0551056 0x16a42d685ff038a 0xe940b983ec817b 0x20940e188231b7a)) (q (w 0x5ce3c580cd016e 0x149c57483d70d01 0x3c345ba8c6509fe 0xf5e4148581106a) (w 0x5cc24984951061 0xec466983d7070a 0x34c0e188231b7a 0x20d4412878b016e))) (q (q (w 0x15441580cd16ca 0x70e4da8ec282e7 0x3f46c28415099a 0x5cc2a585511c4e) (w 0x1e2c066882515b2 0x34c02a882b105a 0x2b2c1f640cd816e 0x2b5c1d58391090e)) (q (w 0x34c02a882b074a 0x5ce0668083104a 0xf762ac85690e29 0xf7441885d30add) (w 0x241431f84a10b9e 0x10544148173098e 0x152c2a88e271496 0x2dc02a882b103e)))) (q (q (q (w 0x2d9441a882501a6 0x36a20b9c0cd0106 0x16b430183dd9732 0x190c5b389c91656) (w 0xeac46888df0c7e 0xb1441688310626 0x1544158825016e 0x3340418b65106a)) (q (w 0x30241a880bc8627 0x237c3d6864301e2 0xc1c0c183ab11a2 0x20ac0b983130e2a) (w 0x209406980b700aa 0x3340418b65106a 0x24f43e88aea816f 0x12ac16287cf1002))) (q (q (w 0x132c07880bd816e 0x2dc2538825093e 0x32941cc808e819b 0x23c58080bc811f) (w 0x3341d28ad70612 0x209425580550f9e 0xfca047c0b7094e 0xf5a05ec4a91d0e)) (q (w 0x3361f68385072e 0xec41d284a91a42 0x208c26485390996 0x20945b280f1151a) (w 0x20ac05b849f094e 0x9d463640d380aa 0x3d5c1f687ad15d2 0x20c406987d70732))))))) (q (q (q (q (q (q (w 0x132429c84ab017a 0x2a3441184cb074a 0x20945b2883501e2 0x20ac05b849f094e) (w 0x1e2c07881bb00aa 0xc1453440bd811e 0x2552069c00b010a 0x1f5c03c8051060a)) (q (w 0x15406c87cf01a6 0x2f404780b70956 0xec429c80cc817b 0x3f426584c9074a) (w 0x12ac24f87d71a42 0x20ac412878b0952 0x2dc2538b6500aa 0x3aba066c0bd011e))) (q (q (w 0x334069c00b0732 0x2dc2538055017a 0x208c07e8a8c817b 0x20943c5849f017a) (w 0x2dc25380551056 0x1504468408f811e 0x209424f80551056 0x23c41380b7094e)) (q (w 0x33653d8a84817b 0xe141cb8cb11051 0x2a140668d8b0a02 0x208c46985411732) (w 0x20d40478827017a 0x127c253882516ca 0x20ac40f882d016e 0x2b640e1405580aa)))) (q (q (q (w 0x23e2a0890301fa 0x20c205bc3570d91 0x15422440bd83b6 0x5b441240cd904e) (w 0x26ec05e416d819a 0x209c3e780031046 0x209461a816d0a72 0x2d746654003819a)) (q (w 0x209a05ec92501f6 0x119c05e816d0a7a 0x10ec40e881f105a 0x2d7c5b1816d0ac6) (w 0x30d43c58003106a 0x15441380cd104a 0x20a43828d5c817b 0x208c548897d1ce6))) (q (q (w 0x20d45b18b5f017a 0x20b461a85630006 0x334412881d103e 0x2094041882700aa) (w 0x20e38a8003819a 0x20d45b2838d0729 0x207404181830a36 0x2d92041c00300aa)) (q (w 0x383a05ec003184a 0x2ec41a40cd80aa 0xc2a7860f0f9e 0x233c07d8f188177) (w 0x1f3c559835102db 0x15440e881f105a 0x153c35980830f16 0x1440f341738006))))) (q (q (q (q (w 0xa1c0d781fd040a 0x24141d280da83b7 0xc040b981db1052 0x200402a80d90106) (w 0xc2a786110bfe 0x208a05dc82b0176 0x209440e882b061a 0xe4470d40d980aa)) (q (w 0x3642498cad1946 0x1e2c30780bb1c2e 0x2ee00186b30106 0x1e2c06c895f1cc9) (w 0xc35980cd0106 0x30d433e40838176 0x395474386370ba2 0x1a7c33186730ce2))) (q (q (w 0x2f441a80830a9e 0xc3e786b30176 0x257c31c40839002 0x366c3048e87019a) (w 0x20e00180830d66 0x160c33a8e291d51 0x327c0c1809e8177 0x38b43b38e510f5a)) (q (w 0x2d9441a80030e5a 0x27e13a80831062 0x121c23d872d1c4d 0x40c00188ed1046) (w 0x207404f878b104a 0x1cb4716409f80aa 0x27e001809f0ece 0x15440e8dd90a35)))) (q (q (q (w 0x27c0018b65106a 0x27c29c840c813f 0x27e4128055103a 0x20c402a896b1039) (w 0x27e04f87670106 0x3361ac8e15153d 0x33206cc40b09d5 0x15440e881f105a)) (q (w 0x27c68080831062 0xdac1988a9e8107 0x15440e881f105a 0x86c1a887ad1a02) (w 0xc04f8083106a 0x86c05e82691c9e 0xc3e78083106a 0x3c43454055813e))) (q (q (w 0xe001809f00aa 0x2ef202ac29b19c1 0x2762041c4ef0a5e 0x15445de409f883a) (w 0x3d462640bd8a96 0x3d601489da819b 0xbfa0b9c58318dd 0x76e09f8141010e)) (q (w 0x79e4928273176d 0x30210dc02d10ed 0x15545934269812e 0xf7c53b862a84eb) (w 0xc1672683f085ff 0x732183c35d1d39 0x46448743138a46 0xe563ee800286bb)))))) (q (q (q (q (q (w 0x36217cc2f90005 0x18243f440d98aa6 0x154c0a7892c87af 0xc9c5a443ef8ce2) (w 0xc6e2a9831a881b 0xfaa224c523123d 0x325c52344958782 0x10c0478d8689ab)) (q (w 0x240c2b08d8b0872 0x26d409a8541191a 0x13ae01688ca8873 0x15a608f811d0ea9) (w 0xada2b7c527193d 0x14f4200458d8462 0x172609c87a48b5f 0x22322fbcd8b0e4d))) (q (q (w 0xb44444603805a 0x19d6016888a8c63 0x387c2548c33096d 0x1744217832f1de2) (w 0x27d4687859b109a 0xbdc0018583035e 0x3a4c687467d8cc2 0x10cc25e468f8b06)) (q (w 0x13f236dc5970bf6 0x20ec51589bb09fe 0x166461483970952 0x1a6441f868f0db6) (w 0x3bc478889df10da 0x1f4c2c18ced121a 0x19f6424867d0cb6 0x12a432b82910561)))) (q (q (q (w 0x166c61481a10176 0xcbc169862f0c16 0x1ad435d884d107e 0x160c17b80030cfa) (w 0x2ee330865b0fa6 0x200a0dfc1bf0d1d 0x364448740bb8176 0x12c400d460b879a)) (q (w 0xe842198c748963 0x19f62c18a27134a 0x3846d3468f87ae 0xcbc2c388050566) (w 0x31dc02d82e70522 0x8943aa803b03be 0x2af434781bf145a 0x1a5c34d81b90006))) (q (q (w 0xf5c32d858305a6 0x16c43c48abd1036 0x6fe05d890d157a 0x196a0efc6411271) (w 0x37ac45243d78c26 0x2af40df83d68c27 0x38432e40bb8176 0x3554200813101d2)) (q (w 0x24bc6a7883c837f 0xc4268c4509fe 0x2ec420866105ee 0x243455e883f1092) (w 0xfcc04587688cbb 0x387a23bc45b08ee 0x2cc40f986f102c2 0x198460783c3094e))))) (q (q (q (q (w 0x11dc638468f8cb6 0x12dc27f8e3488ef 0x1da234bc8410ba6 0x387c609869b9316) (w 0x1a5c25584a90702 0x20f423b83c7077e 0x2434426832f0d1e 0xbdc001865d1076)) (q (w 0x2ec083883f0cc2 0x11de6768abd1092 0x19766528c9f1465 0x1c12347c4771005) (w 0x77c15946978666 0x174c35dc32f0d6b 0x1ade35b8dea8db7 0xe1a373c477102d))) (q (q (w 0x3840974387874e 0x1f64238838701ee 0x4be62285010ba6 0x4b47608d550e55) (w 0x326c540412d81c2 0x174c3ec8131070f 0x323c280812f025a 0x202c403881b188a)) (q (w 0x201440787891012 0x1b9c23b80bb1026 0x1a3c176800305e6 0x38ac6f28b90825b) (w 0x369401d865d0a3e 0x17c40283d50eca 0x39c3d589471316 0x4be19780e901c2)))) (q (q (q (w 0x3a40978f391501 0x202c403881b0db6 0x204c402880f0f12 0xbcc37384770176) (w 0x4b434782ed0006 0x4be3668a80825b 0x129c0b18d45096d 0x206a179c12d08ee)) (q (w 0x4b4179880f1a62 0x1a3c37382ed0006 0x203433080bb08ee 0x21da05dc47719da) (w 0x12da096c887008a 0x2f9405d42f39b2e 0xe4421383ea8177 0x11de15082c0874f))) (q (q (w 0x3cba347c32f12d9 0xce46b946db8a76 0x1c560b48bf08dcf 0x16ea396c5d313c9) (w 0xbcc5ef47479d6a 0x446cb81cc8ecf 0x363c0208134839b 0x38408182c50146)) (q (w 0xb3c6e1835701d2 0x2ec2d182930206 0x1e2e05d81030262 0x1e3e3c58a090005) (w 0x79a3cfc32f119d 0x1a0c5b185d30bb2 0x93423747ad84f2 0x1f3e3cf80ba88df)))))))) (q (q (q (q (q (q (q (w 0xbdc001890d1b2a 0x44401386ca8fa3 0xac41598db71c3a 0x28c4ca82cf1aa2) (w 0x1982088c293058a 0x4643aa47d18fa2 0x1f663e887888faf 0xa3ebc7d7184d)) (q (w 0x45461344d589aa 0x12a420b47d78fae 0x19e42c589aa882f 0x28fc3ec47dd8ba6) (w 0x1f6605d879f0006 0x136c2dd80f11245 0x1fa633a88b08fcb 0x1d9a3f8c65117bd))) (q (q (w 0x138c393476782c6 0xb440548018ac2 0x207629987b6902b 0x28a240fc12119c5) (w 0x21523e8c7d90fa2 0x1f66243847b1a42 0x224a411c6d906e1 0xb0418f88231396)) (q (w 0x109c1fa805f005e 0x99c1df80111826 0x1f4405d82c50702 0x12a432886551412) (w 0x41c25984ab094e 0xf1c54483f0805f 0x20960088f669047 0x12cc41186af005d)))) (q (q (q (w 0xdfa017c65b0ca2 0x4ac09248279df6 0x49605d82c50fa2 0x209c00d84f51a3e) (w 0xf0c1e384b90722 0x20a601788fd077e 0x6c1ac84530fc9 0x2ec405873309de)) (q (w 0x1f966dc83911412 0x492415ce3f1035 0x85455a4125897e 0x16ec0b281e108ee) (w 0x6c35486151756 0x1f9409286cf1956 0xb140098db90722 0xbc32d8a090176))) (q (q (w 0x104405d41259052 0x202c6818c0e82cb 0x196c5048be50eaa 0x494017816511fa) (w 0x2824406800319da 0x16d2017cced0006 0x12f432884a91e42 0x5961f48125896e)) (q (w 0x327c0b2838304cd 0x2ec1628a09194a 0x5941e3882682cb 0xc0178c9f194a) (w 0x113c169880c805f 0x12dc32884a7079e 0x194413341659412 0x282405d82c5096e))))) (q (q (q (q (w 0x2c5ef416582ca 0x1eac0f8881a83c3 0x2054133c80f102e 0x2812169ca0917ca) (w 0x2f2c6aa8c8d1be2 0x204c404881b0eca 0x30408182c50146 0xb040e08235044a)) (q (w 0x10540ee805713ce 0xe8c21885b91512 0x12f409286550ca2 0x202c01682d317be) (w 0x28243e880bb1492 0x15e0b2800b002a 0x129c06d8d031819 0x15e32d816500ae))) (q (q (w 0x195425e839d0ff1 0x15c2c18aab096e 0x27dc405405782ca 0x15c1d28165079a) (w 0x1f4405d8a09093e 0xc0178ced096e 0x12dc69a8d5280af 0x2fc11c80a0824b)) (q (w 0x5c79640a1818a 0x596133880c817f 0x129c67181e10241 0x1474297880b017e) (w 0x4ac3fb8165005a 0xb1450487d119da 0xae464a41658176 0x1a1c63a859b0966)))) (q (q (q (w 0x1eaa0e0c5830d0a 0x202440d88170136 0x59432d81c1101a 0x19845f28a0919da) (w 0x596001802f00ae 0x160c4d08ef11e29 0x202c208880c8383 0x2fc05d84b302c6)) (q (w 0x2f9450481c10fee 0x33b4299851f0a62 0x202c542880c8383 0x33b450481c1148e) (w 0xc02b816509fe 0x175c4ac402f805e 0x2fe00d80be80af 0x191c14d8e450011))) (q (q (w 0x20920b2c2c50146 0x37c76041c1802e 0x7861268d0a83bb 0x2fa11ac3211a15) (w 0xba11cc51d0a5e 0x99e3e880bb11fe 0x225a153c2a70961 0x1bc420b878b0a36)) (q (w 0x1f4405d802f0556 0x286c3db42b9921a 0x105c169c78f112e 0xaac09582c505fa) (w 0x1f4405d802f0526 0xae41e18661121a 0xa4c16942b98036 0x24343e880bb005e)))))) (q (q (q (q (q (w 0x4425488fc87d3 0x12c615c83c7104e 0x7640f98d8d1e05 0xbf42588b2d0b72) (w 0x4ac05d82c50572 0x198401782ab0fa2 0x114c3a342b9996a 0x3c405d802f0526)) (q (w 0x114e1e184d71226 0xf0c22986f11df9 0x147c16944538ca2 0x1f4405d802f0526) (w 0xb1417e84b7121a 0x114c33086510176 0xaac77e87d10256 0x28e2169c2b9005e))) (q (q (w 0x1f443c58771065e 0x9f44e144b1805e 0x1a9c1a884b08967 0x7cc1f98b55088e) (w 0xb1417e86150b76 0x2ec01782ab0256 0x114c330864b0fa2 0x111e15c82d3077e)) (q (w 0xefc76a847d1ea1 0x12c43c788928963 0x4ac05d82c505fa 0x198401782ab0fa2) (w 0x111c16982b908a6 0x111e3c5889685a7 0x1f4415c845305a6 0x111a15cc90d005e)))) (q (q (q (w 0xbc25a83a70786 0xae41c8890d0fa2 0xb4c253844685a7 0xb4e486802f0fa2) (w 0xe445c284271905 0x19b40f98160874f 0x209c255896e82c3 0x208c0f980850b72)) (q (w 0x7ce15c86610722 0x1e2c3b884b31125 0x7cc1fa84890916 0x1f4401781610722) (w 0x58633082d30572 0xe9c25a853107d1 0x58432882b90722 0xaac09582c51332))) (q (q (w 0x5863e880bb005e 0x13220f9c487017d 0x3c545f742b99e16 0x24bc25c85170a46) (w 0xb4e253816902c2 0x33e44c180d50245 0x31f432d8d790d32 0x129c48685830cfa)) (q (w 0x13cc61440d58c3a 0xff4369874f0c5e 0x1ffc2c18f0f18fa 0xb1417e865b121a) (w 0x198401782ab0176 0xbca091c7d10256 0xb14006800b103e 0x129c3e8812b0176))))) (q (q (q (q (w 0x129c0b08bde85fb 0x35446543a785fa 0x1f1c48683a70246 0x14c400d40d5921a) (w 0x1d52091c4f3193e 0x3342091c1230c12 0x2e121d3c1070c5e 0x3c5472e8c290866)) (q (w 0xe9c091801d09e6 0x129c787865b1aee 0x3521d3c6d30b06 0x35601782670f9e) (w 0x2f7a1f4c1c5173d 0xb4c3dc84a705fa 0x182c09142d382c2 0xb1425382fd074e))) (q (q (w 0x3bc443685830176 0x1ee43f382d30b06 0x35613380d519da 0x225c05d879f005d) (w 0x3b8a06ac0d5121a 0x4c4031812398c2 0xa4c16280a3026a 0x1f4406a85a30206)) (q (w 0x352017c02f0176 0xbc40487d10f1e 0x1bf4389402f82c2 0x35617b80028177) (w 0x1f620b0c69b1091 0xc3c64283f50956 0x34844fd4267872e 0xd4c05b42d3817e)))) (q (q (q (w 0xbde2998ca4816f 0x3b2a17ec51d096d 0x38aa1d3c76513e6 0x3448d44478aa6) (w 0x121e58c856288a7 0x8e4245cf151709 0x2364227899c8963 0x2d742e644f38aaa)) (q (w 0x2b6407e84388b9b 0x147c5988e2a8873 0xa2ebc4a70a62 0x193425c42bd857a) (w 0x19c07481328c17 0x15f42a88eee8267 0x256c381457d8af6 0x38ac2a585768c5f))) (q (q (w 0x36742be84811dde 0x19b607d88ec8afb 0xdac1b7823f1e2d 0x4c45bd80a8847f) (w 0x19c0318ec11d7e 0x156c5c783de8153 0xa475f467d89fe 0x2a41f08137026a)) (q (w 0x1cac66586dd0cfa 0x56460387270802 0x30d4481880a8153 0x2aec060467d874a) (w 0x200c5a681b90122 0x92c0b68003015e 0x9bc1b2831f065e 0x2d7c665841b124a))))))) (q (q (q (q (q (q (w 0x18245a9881b16c6 0x14f440583c9079a 0x11742338539150a 0x158c2af881708b6) (w 0xbc1d3867d1376 0xe940958813100a 0x119c039409187aa 0x1eac05489bb0ac6)) (q (w 0x2c40488811032e 0x240c4058d63074e 0x2be4028813074a 0x14cc4dd8ded102d) (w 0xe9c05887cb0152 0x202c40288131ac6 0x205a0dcc3a51206 0x2d5c49283a784f2))) (q (q (w 0x3c5c1a8835506e2 0x1eac7b78729047e 0x14f4057881b0372 0x24440882810a72) (w 0x201440983a51ac6 0x37b426884468123 0x2ba0dcc7cb071a 0x13fc0dc881b0a02)) (q (w 0x202c4cb855f102e 0x24604883a51206 0x2412057c5410871 0x8fe1d283e71ba6) (w 0x129c59881f71c55 0x20ac46743e78de2 0x29bc49785270837 0xd640b64447894e)))) (q (q (q (w 0x184466e86a082db 0x1a1627f8a148cfb 0x104440182ed17b9 0x251c4048471102e) (w 0xc55f85610f56 0x202c40d85411016 0x3b042b6468783ee 0x133460a872b0d02)) (q (w 0x105440988051aaa 0x280a2b6cb370756 0x10043958c9b1d82 0x1a6620a8813100a) (w 0x1a64469845d0985 0x202459b832f0ada 0x130e0178811128e 0x130a2b6c53f1781))) (q (q (w 0xcbc4c987ab191a 0xcbc2858a148987 0x205c07788028d33 0x203c2c08b3f119e) (w 0x14c425e8385073a 0xbc40886990f56 0x3be2618789065e 0xeac38880cb11ad)) (q (w 0x251c39c88090076 0xbc4088159039a 0x25bc25584070806 0xed401f84ca839b) (w 0x1eac28580e30c0e 0x844b7849f039a 0x1054409880501de 0x38e261802f1022))))) (q (q (q (q (w 0x12f4404838511b5 0x2b0c3d58531128e 0x202c071802f1022 0x38e0fb881b0d0e) (w 0x1ce2077c5d90d05 0xf14338831b1d16 0xe641f38c1d1c56 0x736253897d1662)) (q (w 0xc6e20585531d79 0x2f9440489bb102d 0x291c0e6892f09fe 0xa071c02f01c6) (w 0x14042af41cd8542 0x200c17686608543 0x1332176c0030822 0x204440985071d86))) (q (q (w 0x3a407082a1005e 0x150407e8a850262 0x233c2d88802876b 0xbb419783b50f12) (w 0x38e40d80e31016 0x1392176c02d1189 0x89c71b43b581ce 0xcac11983711272)) (q (w 0x105608c8cc4878b 0xa1a1c3430005 0x6ac00141b7836e 0xafe15f80028357) (w 0xa160c2c10005 0xbd400142c38586 0x6c60d8800285eb 0xa174c2e90005)))) (q (q (q (w 0xa7400142eb85d6 0xd2e155834a853b 0xa14fc29f0005 0x6cc001433d867a) (w 0x6f60de80028367 0xa180c2ab0601 0xd140014347868e 0x130e4ee8002868b)) (q (w 0xaa2265c9e70005 0x27bc00142a98556 0x181e4d180028b63 0xa343ca8b0005) (w 0x30bc0014699969a 0x1b4e65c80028d9f 0x1daa36ecc970005 0x24ec00146fd8556))) (q (q (w 0x1c4e4d680028e23 0xa3a3c9190005 0xaac6da476b9b7e 0x1e3e45f80028f17) (w 0xa3e7ce2f0005 0x3b6400147d19d2a 0xe6e1cd80028fcb 0x3b923fcc2ab100d)) (q (w 0xaac26048078556 0x20564d880028983 0x5aa022c2ab0089 0x2e9c001416b8556) (w 0x208e4958002903f 0xa412ce470005 0x31bc00148299dce 0x91e1558246905b)))))) (q (q (q (q (q (w 0xa28dc2ab0a35 0x4e40014315862a 0x20c65fe80028273 0xa121c2ab0485) (w 0x79400148359aa6 0x21566f1800283cb 0x76a2e4c5c90005 0x11dc00141db8556)) (q (w 0x21b61558d4888ef 0xa096c2ab0259 0x494001417382e6 0x147c29880be8007) (w 0x1e6460d87a0824b 0x1adc64e88cc8557 0x1adc33b852a8d6f 0xcd43ee48bf8892))) (q (q (w 0x22fc45788c90f8a 0x262c3bf48d38d6e 0x3a8429380d111af 0x2dac45c40d18892) (w 0x13416948db8c2a 0xf040d088db08b2 0x19543ec80170582 0x327c25b865d082e)) (q (w 0x149c068831f065e 0x1124750810711a6 0x232445f88af0ba6 0xa7c32b40d18d6e) (w 0x39443ba46b78ce6 0x34667680d08fb3 0xb020f9c47b03e5 0x54a19ec29f067a)))) (q (q (q (w 0x194466944f589ea 0xfac1fa80531052 0x64476948bf9b72 0x6f401cc0390972) (w 0x1a5a0c8cdb90ff6 0x194465a41bd864a 0x3ba192c3c309ae 0x129c59840ef8a0e)) (q (w 0x85411d8bbe8d2f 0x145c34b801a91a7 0x17e246dc92f0a46 0x5c59c801106fe) (w 0x145c29188db0d2e 0x3cda2fcc4a7125e 0x154c34f48db845a 0x7e457849018ce2))) (q (q (w 0x338c09d815683f3 0xd401b82c3067a 0x129c5238bdf17e2 0x17a42cc4157882e) (w 0x207444b43938726 0x17822f4c32f065a 0xcbc34089390842 0x207650b83f48bc3)) (q (w 0x39622d9c5b31129 0x126c130490f816e 0x25c475840b080e 0x360c0800d0016) (w 0x1da2d9c5b31015 0x34fc34186670ba6 0x3dcc41e46678d02 0x1b4e40587110da6))))) (q (q (q (q (w 0x28620184830141 0x33dc093830907e9 0x140c5bc48eb872e 0x10a422281c09227) (w 0x19441cb859907e2 0x33dc09383090952 0xcbc50a430991d6 0xc261848cd28853)) (q (w 0x14dc77e85e71851 0x1ee451287968bcf 0x17c22d84930ac6 0xc241cb83f107d6) (w 0x12a466948eb89fe 0xf4c6b485371233 0x23ac25f802d1c0e 0x16143ca491b8ab2))) (q (q (w 0xe5c48d897d1cda 0x18c22c2c4ff0612 0x684688491b8a4a 0x1e5c70383d3196e) (w 0x23ac18488a50f72 0xdfa2c2c5851236 0x90c669491f99ee 0x247c121c397010a)) (q (w 0x23ac093858510b2 0x39c342458592fa 0x216429b46858672 0x21b432880790726) (w 0x2c76b8cd30af2 0xe5c25e83970b0a 0x1e468c80168af3 0x12a437e83810726)))) (q (q (q (w 0x12d45138c9f0ca2 0x2f8a1c9c397024e 0x70437e838108fa 0x16161cb81270956) (w 0x125600b847d0929 0x14c428f858519a5 0x20722c2c5790726 0xe4c28f85850486)) (q (w 0x1022121c3970af2 0x19440e084950736 0x49c4a38cd3082e 0xe4e1cb82431b72) (w 0xfac25a84930bcd 0xdfc20284090702 0xe4c1cb8db9024e 0x125424489ae8727))) (q (q (w 0xe6c32888fc880b 0xe5c20283928737 0x20f2121c2430736 0x90a1c9c0fd01f6) (w 0x14742f342439232 0x12a40e0439b8a66 0x16c43841c18956 0x122627f8d88880b)) (q (w 0x228a24ac845015d 0x253435045798822 0x179e2a088948b0b 0x194467b88fd1221) (w 0x14c429989a08dfb 0x12f437e8243072e 0x17c51246fd872e 0xc243d186fd0f8a))))))))) (q (q (q (q (q (q (q (q (w 0x244458684768dfb 0x1ff404281b304fa 0x1bf412188c91032 0x39dc1e081908dfb) (w 0xc3c0f983ed0a4a 0x64637e83970486 0x6460c88f291145 0x22521f6c5411145)) (q (w 0x6460c887fd92fa 0x32140a88f091129 0x54444a80fd0322 0x207618487a30322) (w 0x64440e82671145 0xfd20c8c6fd024e 0x90c451830f03e6 0x29aa40ec3970dfa))) (q (q (w 0x187e34186810c3e 0xc243d18a1d1199 0x225242cc81d0322 0x1f140928697150a) (w 0x13fc40e824310b2 0x23e6c2808e90b3 0x160c4d08a111415 0x225412186fd072e)) (q (w 0x1e8c40e885902a2 0x293426346fd8612 0x131e29f86010762 0x4be56a89b5025d) (w 0x3f42a088c110de 0x225412188c9119a 0x1e8c40e885902a2 0x25a437e88b90612)))) (q (q (q (w 0x225418487a30322 0x362a37ec85902a2 0x3a409848598a82 0x3f418487a30322) (w 0x1ff63fe83090f46 0x1bf40a8869717ad 0x3b0c2368c7082a3 0x1b6c2a0890315b2)) (q (w 0x232440e87fd1182 0x1bf43fc88b90486 0x1e8c0c88151112a 0x54444a80fd0612) (w 0x20620a8c3090f46 0x18fc6e246fd921a 0x1c0a3fcc22d0cfe 0x93c1bc87f91732))) (q (q (w 0x262419a836b187a 0x3aec56c88051026 0x29c23080b88ff3 0xe2423583e4814f) (w 0x13b205cc80900ca 0x52425086650a0a 0x24c05380b9124a 0x2e6437f8a0700ca)) (q (w 0xdac3b2824f04ee 0x1acc2be818706e2 0x1e2419a8abf101a 0x20144098ebb0ff2) (w 0x200a032c7ab1012 0x3d32049c447199a 0x26245af8135049e 0x12dc27f8b631812))))) (q (q (q (q (w 0x1e24402881301be 0x206c2fc88090126 0x912053c4a714de 0x120405387ab1bb2) (w 0x17e440480f10262 0x24ba049c0930f12 0x153c04980a79dde 0x19943d640938d16)) (q (w 0x204c41589890d02 0x2e63d5881b100a 0x29bc25b84ff0a4e 0x29c21b8093102e) (w 0x270c1754093894e 0x24c4058ebb0252 0x284062814504de 0x2860c38483027e))) (q (q (w 0x29e57e841b1005 0x54c13782191675 0xa9419680dd06e2 0x100c20d8803127a) (w 0x29c0a087ab0816 0x1bc03d84090956 0x202c01687cb0142 0x1be0c384830126)) (q (w 0x54c10c831d1b81 0x29c25582a501ba 0x200c20587cb0812 0x286405802d0836) (w 0x24f41968ba30d01 0x1ec09f814505ae 0x13fc20d88030142 0x115422b80ab0aea)))) (q (q (q (w 0x3aec01687ab00de 0x61c24180931016 0x1ee2a88dd880df 0x1ea037c48300de) (w 0x2d7c6e7407b8906 0x2014409882b0172 0xe9a050c7ab0652 0x14341278925032a)) (q (w 0x26246048b9909fe 0x361407280df0142 0xb4402881303d6 0x1e2403d87ab086e) (w 0x24c4058ebb00de 0x1ee3598cc080df 0x39441b5881706a2 0x3aec01687ab1056))) (q (q (w 0x1bc3b280931016 0x203c1cb88088143 0x6841c28d7f190e 0x270c18f8699097a) (w 0x3aec32c87891316 0xbfc02c8af08173 0x2044513858312a6 0x29fc6ab880f00be)) (q (w 0x7cc31688090ba6 0x60c1c2857508b6 0x205c36c80b90fbe 0x2842938551032a) (w 0x3aec3e5806f0eca 0x1be20580931016 0x366c40883ab01ad 0x116c2468e2b0382)))))) (q (q (q (q (q (w 0x24c405806f1dde 0x1e247ad87648143 0x14e40328183030a 0x202c40480a10ae6) (w 0x15f40378eef0126 0x112471540658d66 0x3bbc0328c650a96 0x70425b406580de)) (q (w 0x1bc77784490143 0x12f421280a08173 0x382a050c06f1dde 0x7ac4e58c3d1882) (w 0x2b642a58f15101e 0x321c3b28dd90a72 0x3bbc40284bd070a 0x3aec032881700de))) (q (q (w 0x24c40580b91012 0x1f7206bc1590142 0x10c44078171063e 0x15d42a580bf1e2a) (w 0x35c3c487df0306 0x19440b806f1dde 0x284049880b1d76 0xc4c05381f881af)) (q (w 0x61c2ba854b017e 0x2840378eef0f96 0x1eac7288765005a 0x24c4058ebb01ae) (w 0x3752037c065102e 0x9e40f589cb03ba 0x1bc3c489891812 0x2e440480d70f56)))) (q (q (q (w 0x20144098065102e 0x196049880b1d76 0x204c29f856d0871 0x1be032880d1d76) (w 0x4d4049c0430d99 0x100407e84cd136a 0x2b642af8d8b0a02 0x203475d88051026)) (q (w 0x20342a0806f00ca 0x16c4566406f80ca 0x1e2449e829d0f96 0x1322050c80300de) (w 0x203c2a0855f0d7e 0x2840788afd0ed6 0x1e2440188550342 0x1044032880d00de))) (q (q (w 0x9fa037c065101a 0x1c1c492846508c6 0xa845cc8ec7049e 0xf144e1836b1b16) (w 0x204c2a0832f18e2 0x1944068ebb100a 0x25bc715406f80de 0x200c62a85550aa6)) (q (w 0x202c253836b06b2 0x358c27b40a180de 0x32cc19789390d02 0x6a2053c24f0e0a) (w 0x3a4070881116d2 0x198c67982b3173a 0x14e437680a70c82 0x20144098cb30dfe))))) (q (q (q (q (w 0x93c1a886770cb2 0xf1465e832f06e2 0x2da440740a7901a 0x1ce44da8cd30192) (w 0x260c678881101e2 0x201440987331822 0x2e6037880b094e 0x2c6423c846504fd)) (q (w 0x14e415085611b16 0x29c38388090172 0xf145cc86c90e0a 0x1e2465e8371049e) (w 0x2014409832f0142 0x2092050c065101a 0x55a053c2eb0236 0xe8447e83591712))) (q (q (w 0x129c08c81150e72 0x338c037880b148e 0x105c71580a71006 0x1bc40584a712de) (w 0x314440140a78142 0x13bc32084f909b2 0x29c4158bab0d02 0x1943e4892f0cee)) (q (w 0x29e037880b094e 0x202a05cc5311855 0x137a06bc06f125e 0x396404811f0122) (w 0x30741a1894d1739 0x103c5ca8c230d32 0x154c79a881f01ca 0x1f2c20584070ce2)))) (q (q (q (w 0x129c032880d0cb2 0x1bc4058b850f12 0x186416c826c81cb 0x137c1b8894d015a) (w 0x24418f83430996 0xdc7158699057e 0x129c32c87cb073e 0xa74032880d0f12)) (q (w 0x1bc4058b851012 0x4a44a784de8253 0x202c5c284a70f96 0x194406809100de) (w 0xeea094c8090f12 0x93412980f914be 0x1fb43908705026a 0x1cac200880f07b6))) (q (q (w 0x3c5428080a91996 0x15542af8d8b0ac2 0x2e646b181290a72 0x1bc4058b8501ca) (w 0x5b440180a10cee 0x19440680a70f12 0x2c44048813100a 0xb5c0db86e28153)) (q (w 0x1ce426586cf0d32 0x116408e811f015a 0x1214307809109be 0x26ec71588170aaa) (w 0x2a427f85310a3e 0x202c25386590f96 0x5b4401829d00de 0x203405387890142))))))) (q (q (q (q (q (q (w 0x2024409880500ca 0x194696880c8143 0x2843b2847301ae 0x286032880d1012) (w 0x202c05085d7125d 0x10ec55f40a180de 0x1a043328563032e 0x1eac41580a78a16)) (q (w 0x19440688050142 0x345c40d40a18cee 0x2a6037880b0142 0x2c60dc838d1a89) (w 0x4c45bb8a310975 0x1e14078806700c6 0x1424281853909ba 0x26ec4cb809109fe))) (q (q (w 0x204c058881708e2 0x1bc40584a7100a 0x1eac40480a11036 0x246032880d0152) (w 0x14f439784f91005 0x205c4cb85430a72 0x20144098f6f0162 0x28440d806f1016)) (q (w 0x203404887891012 0x19605487ab00ca 0xf9c048c2fd1769 0x28440d89150f96) (w 0x1bc40584a700ca 0x1be27984b080cb 0xf5a050c0650df9 0x2a603288190ab2)))) (q (q (q (w 0x2a440680a101c5 0x38ea032c0651032 0x8c431440a19646 0x2a619582790562) (w 0xa02058c04b1b51 0x117c31340d787b6 0x3960bf836a81c7 0x4a6257811d09bd)) (q (w 0x11e4ca804711ed 0x1a4a0a4c6411a7d 0x54e331863d1896 0x55e44288df1129) (w 0x2a620b8c8f10f45 0x338447b86f306ae 0x5fe14980050196 0xecc16484a31519))) (q (q (w 0x1a420cbc2c50146 0x6de3358ee10f16 0x19403e80710ff5 0x7764e188ca8373) (w 0x1e1c265874700c9 0x30243c18361197a 0x358c0a641f986a2 0x84049414d9966)) (q (w 0xb9a049c3e507be 0x185c1b1424589a6 0xb6623a889e84db 0x2ecc26885ef1779) (w 0xbf629287e311d2 0x20f217fc4c51079 0x19217ec4c505fa 0x194c15e4205840a))))) (q (q (q (q (w 0x6ce0d98064863b 0xafa194c6550579 0x2cd47814363839a 0x45408c87fa8713) (w 0xece4c286a6874f 0x50c029832909b5 0x151c26443298232 0x1a0c3708ac70777)) (q (w 0x1d403243d78d02 0xf9657a868c80eb 0x22641848a8f10f1 0x2104184883a87cf) (w 0x8061008064881f 0xe2625f87610711 0x37fa20dc10f1941 0x376a212c35706a6))) (q (q (w 0x16d42db83a5038a 0xe941f444318206 0xd4459482d107d3 0x18240818431179a) (w 0x10e6237899485a3 0x290221dc1c513fd 0x242223c6a11bce 0x582048c4a71a26)) (q (w 0x93c42841619562 0xdc401f836b076a 0x39c19681370262 0x10d60138434876b) (w 0x1eda22ac8f7008e 0x27c5ba4457805a 0x28bc6ee44618bba 0x11be3358b2e88d7)))) (q (q (q (w 0x2fa258c02d1079 0x1ea25dc5530aaa 0xdf410b8f15145e 0x1acc5e744cb8eaa) (w 0x132c1d18f1b0a46 0x1921d1c7550bf2 0x28bc51a44cb957a 0x424095819b033a)) (q (w 0x1d6a269c3a306fa 0x134c3ac8b9f186e 0x100c1e7819b0212 0xe8c3ab83910e82) (w 0xf3e3aa837d0d66 0x28bc03d82170825 0x85e1be8755079e 0xf3e1be8beb0ffd))) (q (q (w 0x1d8c0328cfb07c1 0x1d542dc8b9b074a 0x66c5ca83850706 0x1d0410b87b306fa) (w 0xa82209c37d166a 0x1c2438084d39e66 0x314c600837104fe 0xdf41b987351466)) (q (w 0x2dd42ee8bd50462 0x1d045cd85810fea 0x1ecc39f875b070a 0x1fbc26b44ed842e) (w 0x30041b8826f047e 0x2dd42e884ed0722 0x1d541e784130eb6 0x129c39f837d070a)))))) (q (q (q (q (q (w 0x8fe1be81090eae 0x31fa1e7c10906f9 0x3f42a08d85136a 0x40c17387d28827) (w 0x13b60cd819d01e2 0x9bc2768b4f0269 0x300460f837106a2 0x66c5ca802d0e9e)) (q (w 0x19411f83cf06fa 0xf3e5f28754847f 0xdf206ac0d500c9 0x30041be44ed9df6) (w 0x3b045b381348a07 0x1404200872b0d9a 0x18f434187f50a0e 0x38407485030cfe))) (q (q (w 0x424276875b0ba2 0x1ecc11f81270e82 0x1cd41b98385042e 0xb2409a450386fa) (w 0x1c440ff875900be 0x9bc30280650b56 0x1d4460f83710f82 0x140431e87f50e52)) (q (w 0xc7c341867f0a0e 0x6742e885030582 0x424276875b0336 0x1ecc11f81270e82) (w 0xe145ca837d042e 0x3344519873506e6 0x7fa0cec37d047e 0x1d54032828913da)))) (q (q (q (w 0x2e6c3b1819b172a 0x8fc1be81270e82 0x42410b87b3070a 0x1ffa0cdc37d033a) (w 0x66e1be819b18b6 0x30e44b0419d948e 0x7ce24981f2842f 0x373205ec54f0179)) (q (w 0x100c746423f805e 0xc962aa83248593 0x261a1bec2430a55 0x41c3eb44af895e) (w 0xa2e2e1828a89db 0x2e72281c5c1122d 0xcbc40a4509805e 0x15f608388288a57))) (q (q (w 0x276a2e0c5c1176d 0xdd407a45d786ea 0xdd60ac851a81eb 0xe6a093c12704cd) (w 0xbc5e942678a4a 0x146e2ec86248737 0x2a520f3c22d03cd 0xbec032422d8b02)) (q (w 0xa16142806485f7 0x192143c28700c9 0x6ac03241ad835a 0xbc617880648357) (w 0x192144c28900c9 0x7bc03242838506 0x21e043806483df 0x192045c08b00c9))))) (q (q (q (q (w 0x204032408d811a 0x1f603e80648103 0x192038c07100c9 0x6c4032407980f2) (w 0xbbe17780648363 0x192174c2e900c9 0x74403241cf839e 0x74e0e9806483a3)) (q (w 0x1920ecc1d900c9 0x6bc03241d783ae 0x6d60da8064835f 0x192042c08500c9) (w 0x7b403241f583ea 0x7560ea806483db 0x19217ac2f500c9 0x7ec03241fd83fa))) (q (q (w 0x80e101806483f7 0x2f82032c1ff00c9 0x140458e41ff8b86 0x17660d9859c8b87) (w 0x16e230bc2fb0cc1 0x2341f845b983ae 0x18a60458b868c4b 0x12d20efc1df19e5)) (q (w 0xe040d0819b1ace 0x6660cc8217065e 0x2fa21c0caa905bd 0x1a460cd812b0212) (w 0x16d234cc1d71775 0x1d543048efb06fe 0x141c6d745b58706 0x139c455817701c2)))) (q (q (q (w 0x1d6c2c0822d15f6 0xdac12784d30b6a 0x6642ce873f06e2 0x66c39a8373065e) (w 0x1a443c882170706 0x7434284bc8333 0x1a443c8819b042e 0x104a00ec19b0fbe)) (q (w 0x139e05784139ac6 0x7600e81990f65 0x2aba0ccc3cf0ff5 0xf3e00e82e908d6) (w 0xdcc1e7816d0eb1 0x1a443c882170e6a 0x2ffc1bf43cf8a9e 0xdfe0ce83830b72))) (q (q (w 0x13342508b6d0e19 0x16041d5810313ee 0x1284110875288d7 0x2cdc1d5870d0b26) (w 0xb6c1f18c4f0443 0xeac62b8aa108d6 0x1d6c2c08a3306e6 0x85c34887910b6a)) (q (w 0x1d5a235c19d0eae 0x1a443c8819d1b0a 0x27dc23081c28b73 0x1cd432086470536) (w 0x85c2da875b0b72 0x1e440ce87570206 0x3d406741c38d22 0x1d8c3d98e8f0ace)))))))) (q (q (q (q (q (q (w 0xe941d88629116a 0x740cd873506e6 0x11ac2dc87550e82 0x70c16781c70ef6) (w 0x1e442da875b0206 0x6743ab82170d22 0x11844838592819f 0x293c60a84cd0886)) (q (w 0x1cd41b98103019e 0x16d43ad85b91466 0x1d5c10b86910f22 0x1fac4b040cf833a) (w 0x74067875905d2 0xe0c00e85d90e7e 0x4cc6c740cf8336 0x1920cdc04b0756))) (q (q (w 0x6bc03241c383ae 0x20450c819c842f 0x17ac639419d85de 0x365c144818c86e7) (w 0x329410187d5028a 0xed21c1c39905de 0xed6073832d10c6 0x88a230c873118a)) (q (w 0x80a235c2870506 0x2341f945b983ae 0x1a1635589448c53 0x38a35fcadd0e05) (w 0x117c49f40e38c02 0x3b04366872b0e3a 0x30a300c06700c6 0xb02026c0c7009a)))) (q (q (q (w 0x299454640c38522 0x3f43c940c78756 0x1b8e01687a48db3 0x1bf615980270351) (w 0x1bec19382951b96 0x6b40fd46eb8dd6 0x1cd604081428e23 0x1ce628b85231a29)) (q (w 0x329239fc517017d 0x105c6d647419b2e 0x1bc428f83ee8e8f 0x20fa1f7c6970e82) (w 0xe94078889b11ba 0x2364671816318aa 0x71420b8dad0aaa 0x32f417a4741894e))) (q (q (w 0xdc1ac846b03f6 0x1a9c305867314f2 0x129c62a883f0fce 0x6c418f82c2806f) (w 0xd4465e836b05ea 0x338c3078f45006e 0x345c45284a70aaa 0x1d043a387971112)) (q (w 0x129c4b787971112 0x25bc6d640379112 0xbc18d82650e83 0x15543a04265894e) (w 0x318c32f4741894e 0x114c62288a10d5e 0x20fa357c58717be 0x2f941d085690f3e))))) (q (q (q (q (w 0x8fc22786af1132 0x24bc27f80db094e 0xbc18d8741148e 0x354330423f84ca) (w 0x8fe451823f04cb 0xe76298839d0979 0x12dc12386510b35 0x1be253806e8d5f)) (q (w 0xf1e1e381d90b75 0x21522ddc1131d65 0xa2410247418362 0x1d3e0da89788e8f) (w 0xf0c18247518b06 0x1d5e4308142860b 0x46c2ab81d712a9 0x6c4161455785de))) (q (q (w 0x1d6e0298a5c8eb3 0x1d6a3b0c031148d 0x75c0ce475b809e 0x7340d982be833b) (w 0x1f723b1c2f50fee 0x2040a24765865e 0xb8c4a182028ed7 0x73c111478785ca)) (q (w 0x2b344a682a305ca 0x1e2e14382048f13 0x1c4a3abc0d30ead 0x30c16547918366) (w 0x1eae17a82c28187 0x88c14f82f50579 0x92c3f387ab0356 0x226c04385b88f5b)))) (q (q (q (w 0x9341388a5f0ee6 0x22641b6826f04a6 0xbac3d6831f0f22 0xd5c1b542eb86b6) (w 0x1eb418f82eb107e 0x2f6421c8e3a85d7 0xa4c02383691646 0x35f43c4436d86ae)) (q (w 0x80c0d781b503aa 0x226c52f8899040a 0x9c43b980870b72 0x1f9c1378253049a) (w 0xd6c1b4427185de 0xdb441f832f04e2 0x227442b82eb065e 0x9c625f8631114a))) (q (q (w 0x2482175ca5f07cd 0x3c7a1b4c02b0052 0x1f3472d43e7864e 0x1eb65ac82b08873) (w 0x23443758443178d 0x9c444e82eb154a 0xbae25f8631114a 0xa7417586991135)) (q (w 0x226234cc61d0ca6 0x226c55282eb0f22 0x187434c82e303ae 0x1f9c1778789044a) (w 0x18240eb8d9e85d7 0xacc08684348d33 0xd441488c090562 0x1e3c17282e3065e)))))) (q (q (q (q (q (w 0x12fc31888a50256 0x2994175410d81e2 0x226c1d5810d038a 0x43617780f10d32) (w 0x7140eb80c71135 0x1bec6038b62818f 0x3c943a582250e02 0x128422184390c0a)) (q (w 0x293c54688df0bfe 0x2042dd42eb8756 0x16e434c8b9f11c6 0x31c175889b0c12) (w 0x22743f38857021a 0x9c425f8631114a 0x1d5a063c2ef0c3a 0x31c43c808d0b72))) (q (q (w 0x31e17784bf0fce 0x33c2558df717bd 0x1c742c5834c821b 0xeac36683e307c2) (w 0x324086889b0ef6 0x2340408879019e 0x215c032805f00ea 0x1a3c01381a1065e)) (q (w 0x31c41f82f51a9a 0x43625f8631114a 0x1d8a0cbc2c7032d 0x2040d080cf1a9a) (w 0x80c0fe8075011a 0x12fc31888a5021a 0x20fc21d80c7107e 0x270c3a040c7818e)))) (q (q (q (w 0x1e240ea8113019e 0x1f9c0f7843b107e 0x9bc25f8631114a 0x35b44b2883e821b) (w 0x1f9c235810d04de 0xbd2086c0c7050e 0x31c137810d1386 0x31e25f8631114a)) (q (w 0x436546823d11a1 0x226c0f7c1d714a5 0x21e428d8b2b074a 0x12fc31888a50612) (w 0x270c06388a10c42 0x19142ed87050e3a 0x33cc0ef8dcb107e 0x2284138889d1a9a))) (q (q (w 0x12fc31888a5018e 0x20fc1778204847b 0x9f43b9808704de 0x282138c0c71142) (w 0x6a437480b7008e 0x9c4149868f004e 0xcbc44e8857044e 0x68425f8631114a)) (q (w 0xc62050c899047a 0x1e24331863f01e2 0x336a138c2251392 0x45c08987b3003e) (w 0x31e43504117913a 0x85432781d70d46 0x45c3c482e105ca 0x208441f82ef04e2))))) (w 0x8f4050843d06a2 0x1af445088a50fce 0x185c25f8631018e 0xa19132)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,120958628175924),(4,19949194611137382822494212),(6,4868332968512300235693847414374533),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,80273342496821),(22,2072663),(23,2040039),(27,8892339536162640805912),(28,76171182104309096405598341),(34,1139537709519003701),(35,34088551882759),(36,33853833920188962826453008),(38,7674638256168252833927),(42,10847144912741254455302),(43,508962286652989476),(46,132506655170695),(48,1071972722542305350),(50,96768164659336),(55,9445872508401780211927),(56,9731907719),(57,2535578531065593391622490088374338),(58,10268778631),(59,32040223829836485148057604),(60,13490004103),(61,132506252337342),(62,9731907717),(63,936859236700397701),(64,10268778629),(65,9335056925524334592086),(66,13490004101),(67,10268844169),(68,9150665990447714459721),(69,13490069641),(70,13490135177),(71,3911173667720197144601),(72,1139528916715233442),(73,123615616863447787264712722),(74,4612140924325849178129),(77,563012082338439197),(79,68727664648261),(80,8264830450746891362357),(81,1491011),(82,17614096554156082378927485722017472516),(83,563003284164935709),(84,508967234589573165),(87,4612163453320042184729),(88,32039153918684608174850087),(89,8338874177855457427618),(90,9445746397715199426717),(91,1751958533391704108),(92,923341288442667153),(93,262473514794756239832709087236),(94,123710025072726),(95,131956026753228),(97,6936714396142232043558),(99,1085490665767043159),(102,144296838723706290810476723457673614516228),(103,9798992004),(104,131956496474232),(105,1035945575529382021),(106,16711622708),(107,463915296739418121),(108,1153053461439013079),(109,14899929286),(113,508966138433626185),(114,507949),(119,563012082338471996),(122,32039854985043498058162197),(127,14647012062339038109700),(131,1966243),(132,1335320),(134,463918595878494268),(136,32040260853936719080628262),(145,2068969204282341653205597420691462),(146,131956228079773),(147,1031448024491565192),(148,999917328065290387),(150,69823362190011879207272501),(151,170159960956100156623481428655716446683154),(153,328791911534084101),(156,138548733771828),(164,563017579560869933),(165,1153058958460182727),(166,2535563673064042663164706938011692),(167,9224371956933029240979),(168,136354811420792),(169,9335043396577402855492),(170,15369732297),(171,74961296923356459604623382),(173,51131451678741),(174,62870636581025026227159176),(176,9298239977126211223606),(177,127008023134415),(178,215423631761240198142985674756),(180,1040455223410835663),(181,76170443977821177584386101),(182,563008231967219737),(184,9150269673679834505269),(185,1085494519158644788),(187,37782510945688110338949180),(190,495452590235639891),(191,32040297603305829394718739),(199,548888),(200,1117018615159128116),(201,139104396042430),(202,132506252443855),(203,2150190459931999938285000047517700),(204,80273342496888),(205,14456835245869461499879549185177075730),(206,8523364136589280223366),(207,486444288650149893),(211,1315079681447600132),(212,1315106069726666756),(213,11611185204),(214,11611185285),(215,15369347237),(216,11074052148),(217,15369281588),(218,15369281669),(219,633901773527678430297562775605),(220,1116972981668618360),(221,9194119190),(222,1842040974185308206),(223,17614238560737193540185532362572111894),(224,14161658060),(225,1040432131049029768),(229,88860106489280708592648198),(230,12013690932),(231,12282355879),(232,11745419399),(233,15503581351),(234,12282290311),(235,15503646887),(236,15503515783),(237,74960116151609902194892853),(238,1135039055009325104),(239,68726724927524),(240,32040297616814429253722118),(241,1035941177416278183),(242,101164264759348),(243,2211045120312826832450082897870897),(244,279808000370424893023302664236),(245,5838675988),(246,11208532105),(247,127008962560183),(248,563012082607071261),(249,123709689569481),(250,12416589989),(251,1761485),(252,860288144343277592),(253,828759099600830600),(254,101166882275492),(255,18611443511307611374461214762048102418),(256,101166211170440),(257,101166882275464),(258,101166882259080),(262,454917444944371785),(265,633901471333108000992504938695),(267,1031421083302281352),(269,139102583849032),(271,126456051843132),(272,18611281279268183292964788331954249732),(273,102266259734690),(278,56631627030535),(279,3763527634444456501268),(281,892973),(282,262474118187642284387105824774),(284,139104328851662),(287,67707778899174425638142048),(289,16175112393),(290,64987548226606215304986790),(291,76171182140351087295832117),(292,132506655146182),(296,1859804),(298,56629546967087),(299,8781690634858846077128),(301,11953940559863398596612),(302,9261337508718981775522),(303,105016045478050),(304,62871743399174749788635270),(306,2039860),(307,9335137994716143534284),(308,62870636581019528467644549),(309,16040190086),(310,1076487317353873590),(314,1117015317564457080),(317,140751918473423),(320,6912786479),(321,16174686383),(322,11879686289),(323,16174686381),(324,16174686353),(325,4095636594410358423596),(326,277330609134629154882717171756),(327,71939609653742069299609796),(331,8855121755856098107416),(334,12282388532),(335,12550823988),(336,68725987065947),(339,1017926779175133331),(340,100067571884085),(341,72543961576791229438853144),(342,999866744154144831),(348,2069021205924941992424633714917380),(349,4058747614811174461495),(350,103366442500148),(351,101167016476724),(352,103366039732276),(353,103366442385460),(356,1085494519159013581),(360,8892371097093556068377),(361,72543851193607802223394951),(364,62129655324689),(365,255045269985431162929767718921),(372,12416639028),(374,8322375767),(375,12416639129),(376,16711622839),(377,115462546628741),(378,12416393268),(379,139101711081605),(380,140754199715892),(381,16711622809),(382,1139543211977130070),(383,1139534415145648214),(384,1116994424628510773),(385,69521425950599287018160262),(386,8523364146486898344072),(387,252559717614778690169397649412),(388,15369576601),(389,33539064520742),(390,463918595274367001),(391,125909182669001),(392,30240126738437),(393,15101173893),(394,828762947891413044),(395,123709487784083),(397,126458535796936),(398,124807187726388),(402,127008023109833),(404,7932946729590391365684),(413,307041168527758110209454997532),(414,102815344336948),(415,1116976278525370388),(416,9335178530957926088861),(417,103915459944500),(418,139100905906228),(419,139100905775156),(421,851282595698409525),(430,1040449725516685447),(433,101166076813364),(435,56631627317295),(436,37936842579973),(438,32039744250527063038402607),(441,1085494519158644900),(442,68723168157725),(444,122406432757869485536460806),(446,138553834701001),(447,8523296582594399879300),(448,9445804926916558774438),(449,596749366031678813536657670277),(451,2535581006945450578922959538413572),(452,69823399088004176815374468),(453,990860645082374242),(454,139104395911375),(455,122406174444903459155132420),(457,117659958190103),(458,138001058594868),(461,8855509139100526166206),(462,15369609373),(465,8302003215400877211780),(467,9150553418602596302968),(468,508963389319012425),(470,391853304252145685),(473,75566350228097311608127622),(474,477417847941996569),(475,12027664488512367419398),(476,12027736546106405347334),(477,47834259382294),(482,8389042221),(483,130857387499655),(485,122406174453912857701670918),(487,1013428123457339524),(488,1035941177416278150),(489,1035945575865442438),(491,309519165370341941017015861270),(494,37782842815920459733065734),(498,77380587633869427754893522),(499,68723436593172),(500,132506653876263),(502,1117015860944035927),(503,986406529384333469),(508,7181353014),(510,1085494519158989007),(511,52231030382612),(512,15053020595190753755202),(514,896320791733747847),(516,932334193106534532),(518,68725651234869),(519,819739251532431414),(520,6510272567),(521,32040113279992926705303577),(522,1040449724912705671),(523,1794205),(525,51682885427238),(529,4169419074803425943564),(530,262463237929061735117839589380),(532,68725651185684),(533,4868332964281059952614886513688712),(536,8781690634850322014233),(538,1365185175439756402694),(542,68723637919792),(544,508966136890122311),(547,1153058959735505101),(548,15101173961),(549,7637744768020833730696),(553,100065759912069),(554,18740379584585983353618453),(555,139102583488540),(560,1134975279375294489),(565,132503634845858),(567,140754468577468),(571,103365100068916),(572,18611342099260499994968271632409772081),(579,123314603042287727168667714),(580,15235317853),(581,1031445275578392782),(584,72845344589573134576918664),(586,55010736915381052280061977),(587,18610672720312785016853349397329739785),(594,262470492332655769768214151186),(599,69521425950597087592112275),(600,139102583701558),(601,68727060471825),(605,131956362371276),(608,9334737104521325355032),(609,846777897297674292),(610,16980385847),(611,508963389251969103),(613,2039991),(615,4868350302393597628638938247872644),(616,16980517069),(617,68725987041340),(618,968377286326796340),(626,3557138452),(627,37782843009597785846071321),(629,131949717749847),(630,8855477608954727702660),(632,139102650925213),(633,1153060607257886927),(634,121508518396059),(635,15053034108739421585474),(636,122060220588185),(637,98531217821736868141146180),(641,33853944789819433645621292),(644,9298285040065083850942),(647,262472305979671133941301526556),(648,1567320846489067548),(650,8322211907),(661,101167016157245),(662,1139534415682355357),(666,9445872513899338244253),(683,1040449724912951449),(691,68725986926609),(692,1080982120351064196),(694,53332153065545),(695,15100780691),(700,1117015860943970359),(702,8855468603949865549876),(706,9445858996500299088034),(708,37782953708079925550268453),(709,563005483389517861),(710,490925348289355796),(713,13503521121745284743238),(727,123314344747337198137344066),(728,101167016550452),(729,117658012811350),(730,127003392000132),(732,1040432681274704008),(735,508967237274173517),(736,277331515718263861816842534956),(737,8389402715),(738,69823399128566814393819289),(739,8389484597),(740,138546787024920),(741,110620845065367270690504742),(742,4169324483266855952406),(743,68727664844845),(747,32039854985043498058162180),(748,125909249589300),(752,110016861820450416187842604),(753,279806489139381418888288976900),(754,37480722248663321169739820),(755,1117010363385913439),(756,995413171164913717),(759,9335137982619367956642),(763,2515281263461055165612601259868188),(764,15101255881),(765,1135039063399170220),(766,6510215247),(768,153825244147672148165283821447890308579337),(769,139103657705574),(770,1648379043718479918),(771,1139514621251829812),(773,2056388),(774,1085494518957334694),(777,138555176222816),(779,2039961),(781,1080995317645164718),(783,37783101291039164658663484),(785,905324690440110213),(786,110514207752345),(788,114362699792537),(791,2150098843603384418175927833501702),(792,139103255052384),(793,139104396042423),(814,120959769034865),(819,20771479608895618989079653222183116804),(820,1080949679992528949),(822,40135865606161),(823,77378262682007271071334422),(826,139103523487844),(828,563009333827764284),(830,9445858998153123594415),(834,9335137981519453503645),(835,124806919127092),(837,15101255830),(839,68723168157716),(840,84122438516868),(842,9445872508950931800237),(843,14430101705),(845,819734304602423350),(855,623994323798608204147329310773),(858,563009331076177940),(859,124258908332084),(861,68726724927508),(863,262472003526792244406432153644),(864,12013199415),(865,1769950938648330244),(866,1787965337157812228),(867,103912238432348),(868,1751958533056086060),(869,1823994134176776196),(870,1842008532686258180),(871,6789203555527171481652),(873,1031441972680376372),(874,3252489),(875,3350793),(876,900803494196871191),(877,53332421566486),(878,887312493034127412),(880,68725651431484),(881,83571205922840),(882,3350805),(883,563009333559205917),(885,118781573940592283442593836),(886,3252517),(888,14698602694),(890,3252519),(891,8486470657789723353222),(892,3350823),(893,1769972931565568044),(894,88255274450927789720043557),(895,1783483730447679532),(897,1819512527466643500),(898,1842030525603495980),(901,2271773491464582780496249394085892),(902,2271884921785777626877429379833922),(903,3691192328),(904,6789194547778429190277),(905,101167352021044),(906,69823878811472223750734024),(907,17614299425299583302691257629165535298),(908,56630687965263),(909,3318085),(912,3252551),(913,3318087),(915,307041169708493860410606764060),(916,14942340130748496445506),(917,14610298737421724516418),(918,563012082607030340),(919,279806488733480985624857468957),(920,127008962437295),(921,127008492937417),(922,101165338640517),(923,66497709304871532243255428),(924,1013431426018902040),(927,1080987620459790540),(930,3285357),(931,1085468676273086600),(932,508967237811183693),(935,15369781381),(936,15504023685),(938,131951194325124),(940,103366442131508),(941,14429528199),(943,1013398437112283152),(944,14429528197),(945,109961431638068),(946,68727060865077),(947,8523422700980447805597),(949,101165808427141),(950,54429382639636),(956,16912310325),(957,56630687752199),(962,67103316034363521415454728),(963,6789226069127463092360),(964,828762948294164630),(965,1085468676877222024),(968,125906430910516),(975,8389058613),(979,1085497264380436561),(980,563012082606710829),(981,103365100118068),(982,3800344564146989482020),(996,1720413),(999,1153060607727394868),(1000,6789185535631103860788),(1002,1085491218744901768),(1004,8412363884684957745181),(1005,131954817982561),(1006,68727060865084),(1007,15101100189),(1008,1135039612551176399),(1010,139100570230836),(1012,125358687879268),(1014,68726255132717),(1016,125359560917124),(1017,1130472233530859580),(1024,2515281263461018213571061480964124),(1027,860291444220592181),(1040,5838921781),(1041,103366442246196),(1042,101167351906356),(1043,1040440925128540292),(1046,1085493419445690420),(1047,2150175605558518084890695901216785),(1048,138001058660404),(1049,136901614051380),(1050,116010826104884),(1051,139104396026044),(1052,138548934582325),(1059,508950742452011053),(1064,2150098844208105591415719610859524),(1066,100616321048628),(1068,6510272589),(1070,1117012568181407864),(1072,60755274673633356132974724),(1074,170161456479589615759885613378070143942700),(1075,9150409303414520447096),(1076,5838921778),(1082,9445818464106740195533),(1088,68726725288027),(1096,18777495556639118822869404287257206790),(1119,72543998722522746023329844),(1121,123710025072775),(1123,8389492795),(1127,491575),(1128,463922444504809545),(1129,586846450364727971847129333894),(1130,1013420430231478408),(1131,1116971880479072316),(1133,55531914272813),(1134,463909248217432086),(1135,463922444504735766),(1136,68725987065933),(1137,130857387319462),(1138,824249994830913561),(1139,463924641380319239),(1140,16980386011),(1142,40133852315665),(1143,67624126308374),(1144,47832447229977),(1145,2056412),(1146,140754468831452),(1147,34088551882774),(1148,47832917008437),(1149,5839020087),(1151,30240126771225),(1152,140753462059223),(1153,53332152991769),(1154,60480052568134),(1156,139104932823228),(1157,9335178533711067709628),(1158,2072825),(1159,32040223852359431087235076),(1161,2150175606465101724096830399414301),(1165,139103053725792),(1166,130854635397215),(1168,30240126828564),(1170,262470492037476332793191841836),(1171,75566756056459235562979490),(1172,1842030525804879918),(1174,7933005284632488460420),(1175,1802455),(1176,47832446869511),(1177,454903698095841285),(1178,127008761372879),(1179,16980263069),(1180,68727664902197),(1182,101715093667892),(1184,112713432350856),(1187,13758963869),(1192,16980582584),(1194,950360688727212182),(1195,16980385980),(1197,14942159953224739758086),(1198,77380550699847784177729733),(1201,1040445326731427912),(1202,450608),(1203,29140413816852),(1205,7583752209),(1206,32989040254996),(1207,1720525),(1210,1017935026518900883),(1211,3691421734),(1213,1450044),(1215,115457110523964),(1217,14899929238),(1218,1076486768202145926),(1220,8389001245),(1221,7583793169),(1222,125909249630372),(1223,1040455773166428295),(1224,1459226207484157956),(1226,34088551882790),(1227,62128917299273),(1229,108307264643142),(1231,17614360195764021198591594200123359236),(1232,9298240002969432588484),(1235,508960089106333764),(1236,32989040255012),(1237,563012082606768164),(1239,114362699776135),(1242,1677901829),(1243,8855464076159572877366),(1244,8855400994427634491478),(1245,62128917282889),(1246,1153054011731607725),(1248,138000387637410),(1249,8389042224),(1251,30240126844950),(1253,5838675976),(1254,10133643272),(1256,8855464086055177527368),(1257,12818817077),(1258,1067478469435760772),(1264,53332488560657),(1265,56628540219439),(1269,141303955292272),(1272,463918594066161671),(1275,391858252256043033),(1276,83019436843078),(1278,40135865606151),(1280,140754468847806),(1283,1787980734951661572),(1288,109407917236249),(1289,139104060407996),(1290,563000534983155732),(1291,1085487370991116421),(1292,968375087236694163),(1294,563003283292266521),(1295,11207630873),(1297,562980193548083225),(1298,29139004497928),(1299,15369732229),(1302,137454121574547),(1307,139104396026076),(1308,62126568210449),(1309,51682885550135),(1310,8276203600957061104902096953032733),(1312,1153054011731583152),(1313,549710364954037452123342520454),(1315,1761476),(1319,495452589698629654),(1320,508946894765105169),(1321,127008962560166),(1324,123708883902597),(1325,118210789040275),(1327,60480052568102),(1328,896317493198864519),(1329,69219342092158518741434525),(1331,16980386007),(1334,1153045213423935648),(1336,9445818447611515347106),(1337,563017031214735420),(1338,1071983716048068679),(1341,1605725),(1343,508946894630821896),(1344,123315045795675641727344706),(1346,6510313559),(1347,53332488618063),(1350,463918595878494230),(1353,1679539),(1355,77379443638467942919012514),(1358,9482639885311252045960),(1360,454903699236659205),(1361,56631627399206),(1362,463926292795432998),(1363,1085491218744918152),(1366,8892371098750474584199),(1368,1135007172124975158),(1371,140754267390015),(1372,1153043558652370966),(1375,68725987065885),(1376,140754468700333),(1377,68725987008541),(1378,1153060608935534749),(1380,15101255837),(1383,3557163037),(1385,563012082606874641),(1388,51682885181459),(1390,14942340133497879494722),(1391,1080963973643952181),(1392,2292174748450272631195334898532358),(1393,7583809553),(1394,2292179711394285029385142635282476),(1395,1843419),(1398,139104194666718),(1399,1013411082101039257),(1401,109963377180735),(1405,56631426293839),(1407,8389058589),(1409,3691421725),(1415,563009333827960868),(1416,508960089106317320),(1417,62128917282893),(1418,140754468716734),(1420,123314603042287727034376258),(1421,9445858922276820926486),(1426,34088551653395),(1428,391851654649405465),(1429,495452590436966473),(1432,118211594543305),(1433,47833453633555),(1435,463918595274121235),(1438,391843405828792327),(1439,563012082607079492),(1440,138553766846531),(1441,16912310332),(1442,68916889231292180689322141),(1443,8389484636),(1453,9298127387684947132540),(1454,30239858483222),(1456,5839020054),(1457,8389361723),(1460,17614360282423148789742580149585592324),(1461,59380540940324),(1463,1035913684591624247),(1465,1085494518890496176),(1466,59380540940356),(1467,168797668150216573936684183442075429158916),(1471,7181320242),(1472,1085494518957662409),(1473,56631627014151),(1474,14765711556),(1477,279806488991789446951831265309),(1478,495452590638293065),(1480,1040445877025054856),(1482,108312969494662),(1483,491579),(1484,1024059),(1485,436889300592959505),(1487,132506654916774),(1488,16711950520),(1490,385041),(1492,30239925518361),(1493,1135030266031128732),(1495,139104395690157),(1496,62128917159965),(1497,139104395952316),(1498,8043748802220925706402),(1500,1035950524204638342),(1506,16980385988),(1508,115453620437000),(1509,8389091383),(1510,130857119236286),(1512,3691192340),(1514,56631627382820),(1515,1139547059999326328),(1516,56628540227631),(1517,9150670547930928717944),(1519,125358420066436),(1522,2040049),(1523,391847256132911129),(1526,4169401060405856100425),(1529,8892371088852520714312),(1530,9224335917139552092294),(1532,4169450601101000327247),(1533,53332622778385),(1538,51133398310982),(1539,51132458672198),(1540,8389115933),(1541,486444291670548557),(1544,14430052485),(1546,67625804152854),(1547,17614339982688731633137788339647512615),(1548,4026900497),(1550,15436906723),(1552,62129655521297),(1553,125908847091845),(1556,1062975421309206734),(1558,14647043593583743647762),(1560,53331616145476),(1562,1761373),(1565,13422428227),(1566,47833654960135),(1567,132506655170758),(1568,563012082606833717),(1569,3691372566),(1570,563012082607030325),(1571,9298240002969432629444),(1572,1026906485336866871),(1577,6913040431),(1578,999917328870596761),(1579,563005485335814217),(1580,3691397145),(1581,2072739),(1582,824242854582845526),(1583,3911007015290383048726),(1584,14499438108649850052614),(1586,1085491220154384585),(1587,9335178527112722612397),(1588,1819516378978680887),(1589,999903579136122950),(1592,6510272592),(1593,129757876101284),(1597,97314363261036),(1600,563012082741321796),(1604,9445818463006959935664),(1605,118210789040263),(1606,68725987041367),(1607,563012082338472009),(1608,1139548152262303761),(1609,4161183773),(1610,1126026915805282482),(1612,29139004497942),(1613,15089828501747556081668),(1615,1802387),(1617,9445818456959444811977),(1618,14765596805),(1619,62128917127235),(1626,127008761307337),(1629,1153058959735447774),(1630,8389115957),(1631,83017289097266),(1633,75321446023236),(1635,1324087980348203017),(1636,10847149439983603335174),(1637,37782842978067640652152880),(1641,15369650377),(1642,16980476129),(1643,1139548160517439645),(1647,3691421721),(1649,118211594543254),(1650,129757741654180),(1651,15089733919008555704326),(1652,34088551882777),(1653,15369773261),(1654,2040033),(1655,2150190464163867563800249042944044),(1656,122060220809351),(1657,68723033915428),(1658,1080994217999245484),(1659,15369576595),(1662,138003609215111),(1667,1085494518890438832),(1668,77379554481049320330674244),(1669,32040297616812779986280454),(1670,68725986926665),(1673,139102650998985),(1675,16980304029),(1677,13429788191944442880044),(1678,139104328909025),(1681,1071983719337238694),(1682,62129789542417),(1683,1135039063399170237),(1684,122060489285767),(1685,900776556631875651),(1687,9445872507299181199522),(1689,423386197889835030),(1691,1153060607727730850),(1692,563017029805056045),(1696,131957436235919),(1697,391858251249393671),(1699,495452590168531017),(1701,68726724976693),(1702,68723168157732),(1703,62128917241929),(1704,47832447107091),(1706,436896997912944662),(1707,463918595744276548),(1708,76171182104325593174352068),(1711,8523413693230765883526),(1712,563003284634443793),(1713,6510207049),(1717,423386197419933721),(1718,6899911046515666501794),(1719,131957302001805),(1720,463924093772177430),(1724,1157556511042060466),(1725,563012082741321764),(1727,563012082606833700),(1728,3763487111394867273767),(1729,279805279438672425981776543748),(1730,6107619353),(1733,6510329933),(1735,30830043577577798159613956),(1737,7895945109968381460552),(1738,1135044007711178776),(1739,121509860581509),(1740,15101288658),(1741,132506655138011),(1743,8781690611767021191318),(1745,1085498366040055973),(1746,21763099804354644795244548),(1747,247607957346947703477347958790),(1749,508967237542551600),(1752,122060220588179),(1753,105007051874326),(1755,55528894382125),(1758,51682885550105),(1760,9224444015624163000482),(1761,391847256133115929),(1762,51682885648409),(1763,963883583378350217),(1764,130857387704455),(1765,68723436593188),(1767,18611342091828325623268568280858771460),(1768,309519165997544756919495245870),(1770,217710416355372),(1771,125909182521501),(1772,1013431975908974737),(1775,968375085223272584),(1776,463922444504735795),(1780,1450039),(1782,1139543211775852706),(1783,9445818445962918887597),(1785,1153058959735447742),(1786,761925),(1787,132506655170726),(1788,279806488733480985624857452573),(1789,1182079702824601934320332160512943456423944196),(1790,144296838723706290810587421937615168020501),(1793,10773353456489376153604),(1798,62129789599789),(1800,122406174444905658178387972),(1804,680100174420918345),(1806,1819512527802261548),(1816,1008889885857603637),(1817,10847149439983603335191),(1818,68726725247029),(1820,77380550699843935887032524),(1822,1819512527668027438),(1824,563000534983155748),(1825,125909249589285),(1829,8389115963),(1832,68727060275217),(1833,262470492037476332793527386156),(1835,47832312815641),(1837,8781650082668976988326),(1841,141302344679536),(1843,9335178527112722489501),(1845,3691421718),(1846,7895909108658213396501),(1849,7583752239),(1852,1324114371378864147),(1856,10884056434532395089986),(1858,2068969206095951766085968437755908),(1863,47832447000596),(1867,9335137972723360481437),(1868,463924093772226582),(1869,508963389318815791),(1871,139103724904655),(1872,1117016417612955768),(1873,10847149437785721061430),(1878,8523427206779433664659),(1879,8486466154740724072582),(1880,2150158273491163044391430960373764),(1883,76171182140351089174904989),(1884,32038969473756370248589316),(1887,1787965337627713540),(1888,14647043593583743614985),(1889,262474421489161483201370275844),(1890,10773348928149528936452),(1891,213862125658156),(1894,8892371100950370828488),(1895,1135039055009398837),(1896,140754468593854),(1898,1085494517682479270),(1901,1071983718800367782),(1902,1013431426019295304),(1903,8264961052936457592857),(1908,1819516378978697269),(1910,1130507972356915350),(1913,391843405828898823),(1915,1842034377115516977),(1916,563009333827764277),(1922,436900845800972297),(1923,132504910110856),(1929,9335092956518296076445),(1930,125908712800453),(1934,9445818455307559731362),(1937,454892702778236933),(1938,12819292332),(1939,925743),(1944,1783487581959716913),(1946,75566055071188231870718099),(1949,463924093772177433),(1950,74961886858866202663002137),(1951,10847149437785721086006),(1952,279806487847965200946747875350),(1953,9150485859658302169097),(1955,123709488251015),(1956,1139534964633067703),(1957,12819284141),(1959,62128917241873),(1961,9298019304594774343836),(1962,8264843959346145959961),(1963,123708548292741),(1964,15369691269),(1966,3800421132488084480025),(1972,56630687899703),(1975,53331481927709),(1977,1548343),(1979,1365185175439622160390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711343 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4c15f86c1107d 0x226405081b305ea 0x31c45087dd0143 0x45e25f8631114a) (w 0x6846bf8df5161d 0x45c18f832f0f56 0x31c45080a10ba6 0x28625f8631114a)) (q (w 0x1d1a063c7870401 0x384428411780fa 0xbc44a84005800a 0x177c0d1858e842b) (w 0x181c213867c847b 0x19ac2f6846f0d1a 0xb1e0d081fa84e3 0x812170c609078d))) (q (q (w 0x74402882230356 0x183c13d863880a3 0x9ee0e9860c83a3 0x4400b801b079d) (w 0xbae69b85290a32 0x18ea18cc6951e39 0xc0a1a6c5eb050e 0x882181c54f1e8e)) (q (w 0x315c55083e30e32 0x8862c083ab05b6 0x2dcc12ec9bd04b9 0x25bc39f43c78c12) (w 0x1440fe43cf896e 0x5c00880ce80a3 0x5e24080118036 0x6e24685f10c6d)))) (q (q (q (w 0x6400780150039 0xdce0d7837283fb 0x15ec2bb851703e5 0x15442a58010884f) (w 0x166a213ca6d084e 0x10ee2fa8439835e 0x110e03a80810039 0x11be11d82410409)) (q (w 0xafa28cc1ab0985 0x1b2c774451b8362 0x301a2bbceb90a53 0x47c18a457b874a) (w 0x146208fc2e903aa 0x3b121a2c2e9068a 0x28444445198c8a 0x176e77b84008b77))) (q (q (w 0x169c60345df9996 0x13dc29e86270e4e 0x265c2b1832d1252 0x28c4bb88cf1ac6) (w 0x11c41498bd9058a 0x8a611488468bdb 0x24922f8c8310d3d 0x2c9429445f595f6)) (q (w 0x317a306c2c50146 0xb14051835901f6 0xd6407d8f408c6f 0x18ee16280a312ca) (w 0x1794492843f1209 0x17fc3138e0d0842 0xd441a983570d4e 0x138c29c82c50146))))) (q (q (q (q (w 0x33f44c284d6887f 0x179635186a50c9a 0x33a066c4e50199 0xa0c02882050102) (w 0xbd41b187d1067a 0x117454340518366 0x14b429a80bc8cfb 0x1f1a296c66b0d5a)) (q (w 0x2fa29ac7a508c2 0x134062809d0156 0x123c24180be809b 0x3cd4521404d809a) (w 0x101c33884ad07a2 0x19c75c40ab8816 0xdc409b813104f2 0x3ae461640c586d6))) (q (q (w 0xf1407080e90dfe 0xf46062835506b6 0x128449c83a91ba1 0x4341aa863f0c86) (w 0x2caa12ac3ab04aa 0x190c21e89390c42 0x95608682550c7e 0x83c03380630e15)) (q (w 0x5b4387866d12ca 0x18da107c2c50146 0x2c4482440b9166 0x198c2ff85e114be) (w 0x3b1c35186a50e86 0x270c1b5824f06a2 0x7fa21ec32f1732 0x361452782810a8e)))) (q (q (q (w 0x2cdc1d580fd1b7a 0x42c0e488dc8907 0x8449041c9875e 0xda61b48b110046) (w 0x1404283867b15c9 0x12862ff8e0c891f 0xc62256c4630bf9 0x3a5c00885530a42)) (q (w 0xc66355838d0d0a 0x4c401180f900d9 0x1eb2290c137056e 0x4d40d48cc70086) (w 0x3a43658ebf16d2 0x1bb437a852101c2 0xd546ea87030daa 0x1db46644521849e))) (q (q (w 0x1c8401183b70bfb 0x3e46ea8eb90dea 0xedc37a85fc8cf7 0x369439186ff0046) (w 0xdbc5718ee904e6 0x4c407980f90cf6 0x12b4190832b026e 0x5e627481788bfb)) (q (w 0x37ea274c98b0a41 0xdc44b6835304f2 0xc44739829306d6 0xf9c28186ba8cf7) (w 0x1bb40d481de8d0b 0xf145cc8dd50a06 0x9fc2b3868501d2 0xdac12786eb0e12)))))) (q (q (q (q (q (w 0x6a619783c506e2 0x60c04682ef0289 0x3c8c7088e1c83bf 0x140e196836b12ce) (w 0x31c45428419011d 0x1a1660c8dd48833 0x3322346c70704fd 0xede2c0822d076e)) (q (w 0xb7c15e81cf0c0d 0xa7417483451e4a 0x181e0d5878a868b 0xbd434ac1830289) (w 0x97c0fd4699811a 0x362c047425f85ba 0x11c0728234811f 0xd644b288cf049a))) (q (q (w 0x16ec3cb423592ee 0xbbc0ce80c68d83 0x160c4c781d70236 0x2cc32a8244833b) (w 0x1cc42c1843b1e4a 0x369a122c1d714a6 0x2fa36ac90f008e 0x23437883251282)) (q (w 0x1bc450b43258786 0xb8404685c50712 0x19441e186091a46 0x11ac2dc42e19702) (w 0xb7c089835f0886 0x75c47182ef1b3e 0x1234008435f8c12 0x32ec32583c7126a)))) (q (q (q (w 0x16e66cd86b30a9e 0x161405e82870035 0x75c2db864b0d3e 0x360a00dc6b30c12) (w 0xb14051836908e2 0x9c448080108b0b 0x16d2138c38d0d56 0x80a2dac079010a)) (q (w 0xbaa141c28303a6 0x29d2175c54f0d5a 0x1d24603820d0bfe 0x150c28385da8e03) (w 0x158c1b8835509c6 0x1c1e238836b132e 0x3b422a80b70dbd 0x1b1205bc17f004e))) (q (q (w 0xc1a36fc6f51cf2 0x2ea44da813501c2 0xa4c5e88ce901f6 0x14c02d80c6860f) (w 0x75c2c18a531abe 0xcbc1e8836a80a7 0x18fc6a18d0a80b7 0x1ea453981111a96)) (q (w 0x532389c32f0ba6 0x39cc5cc8d0d0666 0x10bc6934721919e 0x1d0631b87a48e7f) (w 0x1a7a3a3c6b70445 0x193c14f850904da 0x19c40b4801084db 0x34340a6464d8c9a))))) (q (q (q (q (w 0x1e1e2838b128eaf 0x1e6a273c85909cd 0x341a3c5c84318aa 0x1acc3048df304ba) (w 0xc643dd425d8926 0xd540a6478f9162 0x366c43a80108f57 0x13523d6c6090d66)) (q (w 0xca649786890652 0x11c4344c7c90ac5 0x129c424883f1076 0x36c67883b28f67) (w 0x3c46d943b3894e 0x25bc25d84d90766 0xca21d9c66b094e 0x1af43d983b305ea))) (q (q (w 0x129c34447c18cb2 0xd64767868988e2 0x10d447b47cb8766 0x324c0e4868f1a9a) (w 0x1f2c44d88a506b2 0x35323e5c3b30256 0x2bcc347837508aa 0xecc09587cb110e)) (q (w 0x2e542f843b38f66 0x2fc06d8cf1089e 0xbd421687630976 0x1f041d98a47125e) (w 0x36a1d9c4a70636 0x41c68984bb0122 0x2fc1c88a468123 0x24406cc6bd01b2)))) (q (q (q (w 0x19641d984558d2e 0xd4407085288767 0x17fc07886a70262 0x10841d2862709ba) (w 0x1e140338063180e 0x1d1468d4529894e 0x38c39e85810466 0x14a439385130752)) (q (w 0xed44cb853909c6 0x20ec3c684711376 0x212441f83f91086 0x19ac33b80a3097e) (w 0x18dc2f687a08a27 0x4c2294c677046a 0x3361498bd9019a 0x14a671887db0a51))) (q (q (w 0xc841888dfb0199 0x1e4c33d8bd90656 0xa4c441887d10fe 0x128435345298a52) (w 0x28c29485128943 0x17fc2df45138766 0xd441ff86a716ee 0x14e4271866b0cee)) (q (w 0x137c2bd872a87ff 0x1372294c0f11d7e 0x16542be806500b2 0x33d42cb80c9074a) (w 0x2ddc5c28009180e 0x3d2c294813102b6 0x174431385ff0d4e 0xdbc18f826f1426))))))) (q (q (q (q (q (q (w 0x28c6b183ff06d6 0x12fc1fc866b0cee 0x18c02f84e309fe 0x265c29c878500ce) (w 0x20fc4248471094e 0x20ec3c689bb02b7 0x144c1d98849107e 0x301c2d3830a8af7)) (q (w 0x189c5c587270676 0x9cc50985d101c6 0xdac072836f063e 0x158c27f84e3087e) (w 0x11c43358677132e 0x1bd407f805481c7 0x383470e86ff0d96 0xd4c1ab86a70bfe))) (q (q (w 0x3a14381405586a2 0xdbc07286cb04e6 0x19c02a8b2506d6 0x11c4071878500c6) (w 0x137207fc66b094e 0xc2e1d283db139a 0x1e82034c069092d 0x18dc3cb433b8c6e)) (q (w 0x28c28980e2887f 0x1e343cd87a10fb6 0x1f43aa40e38766 0x1c843d2449780e2) (w 0x28c3d0878d01c6 0x16a071c3b30fb6 0x8a424744dd8146 0x2134114c7071732)))) (q (q (q (w 0x1f6c05188430af6 0x1b2a247c4711376 0x2a41b28e1d000a 0xd4435285ff1b56) (w 0x14e4149860d1ce6 0x18dc24740a9932e 0x2122071c0e30fb6 0x1f6c071833b8676)) (q (w 0x18dc3c940e38766 0xecc3ed80e31076 0x227421f883e81c7 0x19ea071c3b301c6) (w 0x18dc41f43b3865e 0x196422a80e2887f 0x1b5c27b8b7481c7 0x7c611806b0f32))) (q (q (w 0xe941d784df0ad2 0x2e141c28b1107be 0x13fc4cb818f094e 0x13e43d084710ac6) (w 0x32443c9879b095a 0x7e33584f90f42 0x1ae3d089970f25 0x1e9423882290ac5)) (q (w 0x7c3d0879b0f26 0x12fc16283f909f2 0x50a00fc0e3031e 0x1bdc177811b0eb6) (w 0x7c29c806b0453 0x38c114879701c6 0x3ba41c78130803f 0x18c03383ff0a52))))) (q (q (q (q (w 0x26ec23884e30f0a 0x12b42538ca7132e 0x21ec7338dc080d7 0x10843138b750bfe) (w 0x158c2718727083a 0x213c33586770ac2 0xdc21c7c7b50a66 0x17f4272836b0a42)) (q (w 0x31ec134445587f2 0xd0424b85690ba2 0x113c30c812909be 0x17fc3358107094e) (w 0x27413180c084d3 0x12bc05f861b092e 0x2da204ecd4104d2 0xdac1b7887b0642))) (q (q (w 0xd44112834918ce 0x14cc33586a71b82 0xfe442783b50f6a 0x5721a0c4bf058a) (w 0x13f430d849704c6 0x350404e8269029e 0x115407080e90682 0x1ed4299838f08b6)) (q (w 0x21f4427876f076a 0xfe425384ad00d6 0x41c1a284bf058a 0x15a2035c66b1922) (w 0x2dd426f88ad1846 0x10746038421074a 0x15842b184e30e4e 0x12fc16283f9094e)))) (q (q (q (w 0x38f4428414f90d6 0x3e407980670d96 0x5762728131026e 0x1d3437986050395) (w 0xf840318ec118c2 0x5740708b85070a 0x358c0a7830b0502 0xb141fc886b076a)) (q (w 0xed43e18533097e 0x1ac43588b71106 0xfe40838677068a 0x7c07184bf058a) (w 0x9e46ea8ee880d7 0x3843168ec10d96 0x118439381310842 0xfe4256805b0a52))) (q (q (w 0x138c65384bf058a 0x19c03189bb132e 0x129c0a7c4710f0a 0xf142748cca8397) (w 0x170c1978787197a 0x21f44278887095a 0x12fc16283f90396 0xba42d88a968397)) (q (w 0x72e0e58263853a 0x232c13183c50879 0x1ac35e81cb116e 0xb141fc81070cb2) (w 0x1ae00f80e3097e 0x35e09b80d702b9 0x157a0e5cb990bbd 0x129c03585390f92)))))) (q (q (q (q (q (w 0x4c4079857680d7 0x12846ea426989ca 0x3b043658ee906a2 0x18c033826901c2) (w 0x1a9a1a0c4a70f0a 0x3ba42708351013a 0x18c76086cb0e56 0x3a45c2838507c2)) (q (w 0xc2c06b877301c2 0x116c23a846908be 0x19ac43c88a10682 0xd141da87b90a66) (w 0xfe444d8857020e 0x98a04ec4bf058a 0x27435e88a500b6 0xb141fc81070cb2))) (q (q (w 0x215c00f80e3097e 0x7e03588791142 0x4dc07c806704d1 0x25bc25d406b8262) (w 0x24b200fc4a7003e 0x23431184db1bbe 0x27625382ef0236 0x24434b865901b1)) (q (w 0x1474008401f803e 0x13441c68ded01af 0x38e735884c81b3 0x2bcc1278d0d0f55) (w 0x28c4e183c506d6 0x3c407180f9865e 0x3643bc84a709b2 0x512083c01f0212)))) (q (q (q (w 0x135406781670ec2 0x33c43b1842d0a6e 0x291c49782f50636 0x278c3ab4263894e) (w 0xd644b28b9901ca 0x29e19a80a68683 0x3642e4879d0681 0x98c3c687930f36)) (q (w 0x42406c80a3020e 0xdd43dc4107803e 0x229413180370683 0x364083883f0f2e) (w 0xde00f84bf0212 0x1a2083c7411099 0x30c43c28025000a 0x3e4083400588ba))) (q (q (w 0x332084c7790256 0x336188896d0642 0x10fa131c2271c39 0x7f406c87790212) (w 0x362084c037003e 0x231431b41fd98b6 0x7c0fe8345909a 0x16426f4349806e)) (q (w 0x6cc03241e383c6 0x314c3f6814c871f 0xe3a216cb991a1a 0x3c54055807103c6) (w 0xab2055cb85094e 0x1164072867f074a 0x92c056814d037a 0x121431a85eb0446))))) (q (q (q (q (w 0x6cc19e80ab0c1e 0x1da4216884103ce 0x13fc5c283851736 0x1004665807304de) (w 0x34346b185c31732 0xfe4421883b0f5e 0x29c095861d097e 0x2ae31b80738146)) (q (w 0x21fc1ac8b25041d 0x2ac056c2110416 0x7c1a4861d00e6 0x2292039c109006e) (w 0x1cc44e883f02da 0x7c01b81fd0146 0x3c00a80ce806f 0x3d64420400f8032))) (q (q (w 0x1e343ee83170d22 0x562538f471092 0xd44353866312fd 0x129c197801511ee) (w 0x36c227868b01e2 0x2bb434580f101c6 0x25fa00ac0db089e 0x1e940fc832f18d6)) (q (w 0x5416284f90f16 0x113c57683a5094e 0x56253830301b6 0x20ec558861f07bd) (w 0x187a00cc8491086 0xc5c23b87a1063e 0x291c0d983a10746 0x129c7a384b709fe)))) (q (q (q (w 0x2f54118828c80e7 0x1e4a055cc8116ea 0x1cc1d183df062e 0x2b240558c490742) (w 0x2d1c5b18a47070a 0x129c7a384b709fe 0x129c181843716de 0x172456480191592)) (q (w 0x291c1c284b709fe 0xba428d4019894e 0x64039c569053a 0x113c1d28aed002a) (w 0x7c345830301b6 0x4ac0834015894e 0x113c576877909ba 0x7c253830301b6))) (q (q (w 0x18dc41d4019802a 0x2ac00c833a8157 0x2bb400a87790256 0x129c18180db089e) (w 0x37643c04019803e 0x2ae095853511da 0x376451387dd0ee9 0x1ec41e840e38a4e)) (q (w 0x38c197836b1932 0x3c4055832f11da 0x38c3da40ab8ef2 0x221c1978c991316) (w 0x1f0a055c0f10156 0x23b464c877d1bb2 0x642b480ab1106 0x111434580f1002a)))))))) (q (q (q (q (q (q (q (w 0xc0c06d844f15da 0x2b8200cc01f094e 0x23143e388dd038e 0x2ae051884d1176) (w 0x180416086650d8d 0x2f7c06481cd0366 0x2d1c39684530242 0xf8423480630156)) (q (w 0x2b24078812b07be 0x12dc27f8a47070a 0x2ae03980a3094e 0x32641d816d110d) (w 0x1cc05180ab10fe 0x2ac45e833a8157 0x113c576801900e6 0xc0c7a380db074a))) (q (q (w 0x4ac253801f0d16 0x28743d74015802a 0x1e1c07080a48033 0x4c42e184ad026a) (w 0x17e400f40a58266 0x8e425b4015802a 0x7e00a84a702c6 0x1c1a055c89d087d)) (q (w 0xfe442680e3865e 0x182c28441078146 0x23dc4d38351070a 0x8d44244107820e) (w 0x41e2d18107117a 0x41c41d8af311ed 0x22943b28898820f 0x1d4407881071142)))) (q (q (q (w 0x36c27684d9074a 0x5439984a7097e 0x1c843c64107803e 0x1e4c3d081098f3a) (w 0x48605187a50f2e 0x212441d805b1099 0x5439981210146 0x78e00f81070ef2)) (q (w 0x2a61b489fd0151 0x2c944ca80470b09 0x196435e80a8808f 0x1449240a98ef2) (w 0x89c2698d0d06a6 0x353465e832f049e 0x129c05488cb03ba 0x1fcc48740058ef2))) (q (q (w 0xd4407483c50a12 0x353465e832f0d1e 0x78c0028883110e 0x5439981210146) (w 0x10fc00f81070ef2 0x1ccc08381210ef2 0x3252002c01f002a 0x122c33884fd0552)) (q (w 0x3be442040a9894e 0x19a2083c84d136e 0x1274315828502d6 0x9bc09d857508b6) (w 0x1a9c2ff80650402 0x23dc4e38351038a 0x12f41c28035020e 0x296432680bf0a2e))))) (q (q (q (q (w 0x13b422183130ea2 0x5a4399831714ce 0x1a2c0788015094e 0x3c1754107800a) (w 0x12fc1fc84dc8243 0x129c0b48121109a 0x1ccc424883b0f1a 0x4ee0838005002a)) (q (w 0x2a40f1c7dd0f31 0x1e943d08739065e 0x5425381690242 0x4ec66f8107000a) (w 0x138c3808726800b 0x56425689970ac6 0x12fc16283f903ae 0x9143cc8471031e))) (q (q (w 0x1ccc3c987a10f4a 0x3c00284f9002a 0xf34152837e8153 0x75c2b484df05ce) (w 0x62c135842a820f 0xe6c083800b00fa 0xdac1b8835104de 0x1d740548783065a)) (q (w 0x129c3d2866b1922 0x1e5c00a87330f42 0x38a03ec00509f2 0x63c25f82c507f2) (w 0x15a2054c7970f42 0xb5c14284970e22 0x370409484df0eba 0x18541e48c910736)))) (q (q (q (w 0x2a43d2807d0cd6 0x129c3cb87930f42 0x13e400a81d70e66 0x2e1203ec00f000a) (w 0xdac18f8a1313aa 0x1ccc253810706a2 0x3c11c8015048a 0x4a611c892e8153)) (q (w 0x4a4452814f110d 0x1400a8733094e 0x234c67a412980fa 0x13f4130815f1426) (w 0x2e6c05f849b0efa 0xe141cf80350062 0x8e43e1800b170a 0x2394054866b048a))) (q (q (w 0x4a445088831196 0x540eb8733094e 0x2e007800500fa 0x24e45a0870713a1) (w 0x142408386630ea2 0x129c65e832f06a2 0xb141fc80150e66 0xc60028677097e)) (q (w 0x2e6401ac3c50ead 0x220c0ee8cbd049e 0x54399803110d6 0x19dc25f82c507f2) (w 0x215c02d4031800a 0x1ccc01888a110f2 0x1416283f9002a 0x158a018c07d097e)))))) (q (q (q (q (q (w 0x58c005407d9002 0x2e00a84a70062 0x1f1a018c739096d 0x1a2c2b484a705e6) (w 0x1f7443d40a98242 0x2fe1978b4100b6 0x2a405f82f30f85 0xfe40eb873311ca)) (q (w 0xc43a884bf058a 0x5a434585690242 0x5400284f90016 0x4243c94005894e) (w 0x13b2005c0a30f2e 0x9b400582f50a36 0x196435e80150e66 0x2e00f80050b92))) (q (q (w 0xbd4276826d0a35 0xc400587a08063 0x5432c801f0d7a 0x3fc0ad400b800a) (w 0x5439989bb0fb6 0x7e00580a3000a 0x1f6c00f863b1075 0x54399800b0156)) (q (w 0x1ccc05587db0676 0x7e005812b002a 0x12b442687870395 0x26ec4cb84e30c76) (w 0x28c06440318146 0x2a4018833a8153 0xc609580ab0fb6 0xc205fc89115c1)))) (q (q (q (w 0x7c00580150e66 0xba403983148017 0x5a41e7401f83ae 0x1400f800b094e) (w 0x3c01b4005802a 0xfbc4a38bb48017 0x20e44674015801e 0x1eba018c84d003f)) (q (w 0x31ac10f40378f3e 0xce41b583510d02 0x20fa01bc0370a16 0x5401880370682) (w 0x129c00584d7074a 0xc6007800501b2 0xde42688c50469 0xdac1aa835b0069))) (q (q (w 0x20ec039c32f006b 0x16da064c0a307f2 0x271c1a881c5179a 0x129c26c80f1059a) (w 0xdc06480ff8526 0x18242d180d9097e 0xde0078733000a 0x182401b80ff107d)) (q (w 0x1a3a018c0050062 0xde6a680a7016e 0x12dc0e689751755 0x135c60e892d002a) (w 0x36425382431822 0x14018800b001e 0x2de1a285c88017 0x20408b818d0289))))) (q (q (q (q (w 0x443488b95082e 0xbd40b1896f0ec6 0x326253835d148e 0x14245e6827b1381) (w 0x2f7a07fc00f0c12 0xa7c19e8c950362 0x6f412589c10446 0x129c07f835106d6)) (q (w 0x3fe007873301b2 0xd0c160864f0a11 0x100407f81ab1e96 0x1ebc6b185c31a1a) (w 0x12fc1fc883b014e 0xc406c80b70146 0x3c0058733000a 0x9340d580c2820f))) (q (q (w 0xc7c200814d01fe 0x358c2e18d0d01ca 0x25944678b990f06 0x1e743c98aff06b2) (w 0x30e39980050192 0x41c06180ad0c6d 0x36405b80a30c3a 0x14018800b0e66)) (q (w 0x5b43cb40ad801e 0x324056889d107e 0xc405180d9016e 0x3c0058733000a) (w 0xc61e583788017 0x160c0b981d30e8d 0x2d6a056c00f1bee 0x249c5e68eed0e9e)))) (q (q (q (w 0x36410e8611039e 0x13fc61140b7801e 0xc2c26f856316b6 0x13e43d284a7074a) (w 0x35e42bf85a88187 0x88c35382a30bfe 0x3c9478e80b71382 0x2de0078005094e)) (q (w 0xe142d487a707bd 0x6bc2cd85a10afe 0x30c05b82870bd6 0x2de007800501b2) (w 0x3184185874b0b25 0x314c106815d00fa 0x2dc3c78581045a 0xb141fc861d08c2))) (q (q (w 0x1e946b18873097e 0x3c27c800501b2 0x1406c88bb110e 0x30ec3d540b7801e) (w 0x1e4a061c56708e6 0x1c2413f80c30352 0x12fc1fc85870dd6 0xcbc1b8836b049e)) (q (w 0xf7455140c3878a 0xddc003885f10b6 0xb141fc80728193 0x159c2fa4073897e) (w 0x21ec2908b990b02 0x324039887d0f26 0x93c1e284d30186 0x1874197837106d6))))))) (q (q (q (q (q (q (w 0x12fc16283f9000a 0x1ce00580b709f2 0x2de10485c11a95 0x38475c80690269) (w 0x93c0ae83c501d2 0x1a619789c306d6 0x21e442b88a50f2e 0x1406c861d00e6)) (q (w 0x2c16283f909f2 0x158a039c00f097e 0x1ee2061c45b14f6 0x30c42b8797076a) (w 0x541cc808507ea 0x33c426b8db1003a 0xfe427c84a700e6 0x7625f800b058a))) (q (q (w 0x163c02f82af026d 0x18d46d185d10386 0x358c106807d08b6 0x1e94458836b08c2) (w 0xa1c4528873110e 0x2f346e08351197a 0x37dc2db864b0afe 0x74304873303ae)) (q (w 0xfe427c800501b2 0x3c25f800b058a 0x47428d80ce803b 0xa74174811f104a) (w 0x742005c00b003a 0x183c34f867308d6 0x1acc2fc84a70606 0x3c2dc401d801e)))) (q (q (q (w 0x14005801d00e7 0x63c0538782800b 0x76372871c8017 0x42018c9fd0061) (w 0x142aa855303ee 0x30e4628740800b 0xdaa064c08d1e0d 0x75c5cf40d995e6)) (q (w 0x10602083e081ff 0x41e17882ef0f45 0x3c6f684d104e9 0x1bdc5308c8a8213) (w 0x1e8c3cf884b020e 0xfbc4a3885c820f 0x47600784a71662 0x12ea08fc5830871))) (q (q (w 0x265c46541218722 0xd542ef4129910e 0x4ee4cb8cbd0a86 0x21720a6cd950cc1) (w 0x420a7c3fd0592 0x25c0cc415b8be6 0x25e0c2844b009a 0x57e2a4854d0915)) (q (w 0x2212040c081074d 0x5ce46481699376 0x62e298851f0021 0x5ce61a81731145) (w 0x22bc0488c451199 0x5cc4648c3502a2 0xe345eb810882e7 0x3dbc33e85ae8387))))) (q (q (q (q (w 0x19c07986cd0abe 0x30d40988137007e 0x1f14073886f1182 0x72e44288a30f46) (w 0x2332084c5330211 0x42608481cd8f3e 0x30b20e8cc350851 0x170c65e872b02ea)) (q (w 0x3842af8d0d0cfa 0x30d418c88cd03a2 0x2214451886f1182 0x72c00781091096) (w 0x9d2084c7a302e6 0x3c402f89831e0e 0x5d60738131026e 0x4240ba811d0f89))) (q (q (w 0x88a084c7a302e6 0x3c4304173801e 0x72e007840882eb 0x34ba0e8c00f0d9d) (w 0x3c6e041d3801e 0x79e0078e9683bb 0x17ba0fec00f1e25 0x3c39b4201801e)) (q (w 0x82e0078a708413 0x34da107c00f1d59 0x3c78e4211801e 0x2ce00780b2843b) (w 0x2bba10fc00f117d 0x3c0284223801e 0x8c6007835e80a3 0x97a122c00f0a59)))) (q (q (q (w 0x3c182425f801e 0x9ae007846a84c3 0x6a136c00f078d 0x3c3c4401b801e) (w 0xa8e0078d6c851b 0x972138c00f04e1 0x3c04e425d801e 0x27658187c4801f)) (q (w 0x2332154ca670211 0x39c61a82a9142a 0xaa63e2832d0f46 0x4261548ac90211) (w 0x8e20ccc20f0331 0x212a107c3e509e6 0x8a6084809d0452 0xaa61e68735019d))) (q (q (w 0xaa426f869d0b79 0xb9417189550ca6 0x46c17781d71432 0x8a4084809d1096) (w 0x2c0c007884a813b 0x3e08487c5013a 0xd740a78f590331 0x2f6c2e2409d894e)) (q (w 0x9245cf86f10ca2 0x2a4c13a84f88237 0x23343cf81071096 0x3c084812b1a2e) (w 0x11f41de8628820f 0x42c08286c4829f 0x3c08e8106820b 0x12dc0b18124820f)))))) (q (q (q (q (q (w 0x42e083800f094e 0x424253809d0ecd 0x3e0858107001e 0x3c08583c30235) (w 0x83a007c109020e 0x3a04ec66b094e 0x1e7c4244107921a 0x232c084c66105e2)) (q (w 0x41e00781070d12 0x1ba085cc450f31 0xbc406c406f8d52 0x2434443832f0cc2) (w 0x27206cc107001e 0xbc18d86a900de 0x8fc309406f801e 0x274c2f2409d801e))) (q (q (w 0xbc04e854f0d62 0x3c06c806f0c26 0x276291801080df 0x3a06cc54d02be) (w 0x338a037c06f0c2e 0x2352083c1cb0232 0x46e1c2808b8116 0x49406d81210969)) (q (w 0x562538697002a 0x3c037890d003e 0x2434265884c803f 0x132c00a8018823b) (w 0x132c41f4015823a 0x1e3200acced002a 0x1bc00f80150996 0x2f940078617001e)))) (q (q (q (w 0xcc0b5400f801e 0x91c1d0859f14c6 0x3c2f340158eaa 0x7e28581688033) (w 0x320407a819f0bad 0x38409740338ba6 0x10745ba406f8262 0x1b6c393411d8842)) (q (w 0x40c64c811d0243 0x4c46738486823b 0x57e07e81be825f 0x2254460886f0a02) (w 0x26ec4648c8f001e 0x11446688c9110a 0x5a63d1800f112a 0x5ae2e980f50cf1))) (q (q (w 0x5ac23184410999 0xf5446081310ba6 0xcbc0a888af191a 0x23240078895119a) (w 0x1e8c28385e701fa 0x3c44a8045119a 0x174c34188b902d2 0xcbc0b48151115e)) (q (w 0x232445c8045119a 0x22520b4c00f112a 0x5ae442800f1e76 0x6667608ce7026d) (w 0x157c64c8e990241 0x21bc00c8d8b0243 0x3f400788951182 0x1ba0cfc00f112a))))) (q (q (q (q (w 0x2254460886f0032 0x35ec0d28387001e 0x5ac0a888af033e 0x225446488c110de) (w 0x5a63d18169001e 0x3c44a81711095 0xeac562888482d7 0x6dc0078895099a)) (q (w 0x84479280fd0a72 0x1ab429288b91582 0x1e8c0078895008a 0x5ae0b581691146) (w 0x5c62c181d70b6d 0x3843628f311385 0x21bc0988c3d01d2 0x1e8c46488951182))) (q (q (w 0x5ac466832f001e 0x1e8c44a80fd110a 0x5a445180d1001e 0x3c0f5889482d3) (w 0x221479e889482d7 0x67e3d188a3001e 0x238c202864b17e9 0x141c54241cb8b6e)) (q (w 0x3f42a082a1037e 0x21bc0cf8045119a 0x3c44288951182 0x2eca0cfc7a31146) (w 0x39c0b541bf83ce 0x21720b5c7a30f8a 0x272c44a420f8ce2 0x2d2108c7a3001e)))) (q (q (q (w 0x5ac0c284911d42 0x3d0c24c82890d66 0x1e8c0cf821100be 0x1ae465140b582d2) (w 0x3c44a83ed0a4a 0x67e29c80b502d2 0x1a8a108ca250f45 0x2174032867105aa)) (q (w 0x37bc3f0824108de 0x124c143834d1912 0x84402f86b3043a 0x3c44a8e8f1096) (w 0x5a43d180e7016a 0x67c4668a1d1146 0x67e29c87a30f8a 0x228c108c52718c9))) (q (q (w 0x5a429c819f0032 0xcfc44a4019816a 0x23c4425419f801e 0x22542998bb303ce) (w 0x1e8c0b58169001e 0x75c12885b683cf 0x238476142298c12 0x23041d280ff1172)) (q (w 0x38407484cd0542 0x3f40b4819f0032 0x23343d188f11096 0x66007889503ce) (w 0x228c2248ea10421 0x5a405a816b0032 0x86427a84b68033 0x5a60468144816b))))))))) (q (q (q (q (q (q (q (q (w 0x5ae29982f70411 0x3c44a80891109 0xa3407881568113 0x74a0abc6ab1582) (w 0x2f5c100860f175e 0x2afc46686ab02ae 0xbbc04482311172 0x2c0c42585410032)) (q (w 0x2eca0abc00f112a 0x7340cfc5331ee6 0x212c0ab87c50112 0x74e29981be839b) (w 0x22542a08bfb1109 0x27e409e41e7801e 0x79c3bf8181010e 0xbbc45c83ab0a82))) (q (q (w 0x3c44a88850462 0x55c3e281cd0112 0x35bc0b740898032 0xc7c0a385331426) (w 0x1f141b5817b119a 0x2c0c1ac810f0f3e 0x212c00788950a82 0x23320a3c08902a2)) (q (w 0x2c0c3cf87c5033e 0x8220a3c84b028e 0xbbc0468157994a 0xa1404c80c082df) (w 0x113c228844d03ba 0x11fc0a1886700fe 0xbbc046816f17ae 0x5ac0c6407f8cd6)))) (q (q (q (w 0x234177814500fe 0x1f140c088d680ff 0x23417781450dce 0x1fc46685d3065e) (w 0x232400c8559028e 0x1fe0448151115e 0xbbc06988670285 0x51c007808d0462)) (q (w 0x1fe00c808900fe 0x3c42588211129 0x26630a8eda8113 0x2b041a581d70545) (w 0xd443568957036e 0x232417785251472 0x22400c87c5065a 0x50a060c07f1146))) (q (q (w 0x6d401c414785de 0x2240a388670742 0x2b4c45740398032 0x1dfc06088cd0072) (w 0x23241778145030e 0x228c0448019110a 0x2d4146403980fe 0x44c15280dd016b)) (q (w 0xbbc01c84430956 0x110a01cc0190112 0x3060a081450226 0x228c01c81518306) (w 0x6404482ef00fe 0xbbc04681428073 0x182c55b8a3882d7 0x32941cc8ea10ae2))))) (q (q (q (q (w 0x1dfc0b588670626 0xbbc0a28187065a 0x77c3e2808d1192 0x22403f88a30072) (w 0x51c04440398032 0x83c35141478032 0x6b40fd82dd00f6 0x1acc750821d050e)) (q (w 0xbbc0a388670626 0x1fc45180890072 0x60c05a40398032 0x44c15280dd0282) (w 0x228c01c84430956 0x6404482ef00fe 0x2c6a01cc90d0033 0x1fe1d5866b0d52))) (q (q (w 0x225a044cd4f0f85 0x26e00788930136 0x232a05ac0391a9e 0xe404d80b51586) (w 0x26c04487b68137 0x2b0c43b4089801e 0x22444387b5001e 0x3d5444440898072)) (q (w 0x224007809b8d82 0x1e54511883c8113 0x3c48688970b66 0x132c00c40b58032) (w 0x24340a640b5816a 0x2d400c8e5701bb 0x326c3628a3c816b 0x3de5d8810101ee)))) (q (q (q (w 0x101c21986511851 0xdf466984bd0806 0xbec0858677072e 0x40600c850b0cc2) (w 0x6408086170f41 0x22605a8089143a 0x1ebc48683b30f8d 0xbc3de87bf0f62)) (q (w 0x1e0a05ac7c30996 0x6405a80190c2e 0x3c04d8089016b 0x26e2d987948113) (w 0x40600783931931 0x1ac400c82f10cbd 0x224080810b8032 0x1e3417d8ba08203))) (q (q (w 0x40404480191606 0x61c04381448203 0x22408581008227 0x243444b4089816a) (w 0xbc48688ba816b 0x4041c9807e8203 0x1fe0078019016a 0x1fc41d8f731211)) (q (w 0x85400c80890a66 0x35c4080407f8032 0x184c443800f016a 0x2d407e801900fe) (w 0x48203fc019001e 0x4bc085c53b07ee 0x1944623411d823a 0x4861cb83f5096a)))))) (q (q (q (q (q (w 0x1e4090811d1161 0x2314051865d0076 0x132c42681031d32 0x27c4097411d8c26) (w 0x47427f810b0206 0x2314309884d0206 0x1fc26580a30072 0x6400780b50202)) (q (w 0xe406e80188073 0x1fe2fb855e8073 0xe400c89eb0cb5 0x94c3f6828a8073) (w 0x1e406740b58c5a 0xf040924085810a 0x21409083f11d5e 0x376017839719ee))) (q (q (w 0x223c429853d0275 0xe40078877191e 0x404150813a8203 0x214c4478877191e) (w 0x31a2080c00f0072 0x1504080410b865e 0x22cc0af887c823b 0x40400c802f10be)) (q (w 0xcbc08e82a101de 0x1b6403741218072 0x484695899710fe 0xe40958101023a) (w 0x22341d9883c8203 0x64017800f111e 0x1e7c421411d8146 0x42c01988408243)))) (q (q (q (w 0xcbc07780a30e52 0x3ac2019c53f0a76 0x35ec263806f034a 0xcc15083b31082) (w 0x47407781210b8e 0xf5426580dd0146 0x64017800f0202 0xe419786770112)) (q (w 0x22242658ede805f 0x42400c800f005e 0x1e32007c0390032 0x64265879f0c2e) (w 0x1e32007c00f0072 0x33b4007402f881e 0x3e00c8be50032 0x1ec30789bd1e49))) (q (q (w 0xce2ad87168033 0x17ac22d899b0b41 0xe61d5834d035e 0x28dc41b820104cd) (w 0x14fc386406f89a2 0x90c3cc40898a76 0x390c15840dd8f26 0xf4a080c6450afe)) (q (w 0xf8a084c3eb135e 0x4761d7810b80c6 0x265c4fe853900a9 0xda43358471194e) (w 0x3c00284b1008e 0x16140cd810a80ab 0x40c07082cf0b9a 0x225c1498047045e))))) (q (q (q (q (w 0x329c0028055109a 0x1c92023c00f08e2 0x1f420e84fb0126 0x239403584ad01c2) (w 0xb430181d71376 0x11c2388ca7000a 0x15600783d50fb6 0x326409b806701ed)) (q (w 0x22c2049cca701ce 0x301c38083a503de 0x26ec2b6809300fa 0x225c0eb8471194e) (w 0x1402380551176 0x11e00783d50fb6 0xf543ed8ca700b5 0x34342094047808e))) (q (q (w 0x1444988bd10d6 0x224c016800f1196 0x11e0078005008e 0x1f1a02ac6031175) (w 0x301c03e40f788ae 0x329c1d584c70126 0x3ba203ec9bb08e2 0x3a407086cb07fe)) (q (w 0x1f444b806b095a 0x1f6c00289971376 0x11c408e8ca707aa 0x224a03ec00f008e) (w 0x3c002807d09d6 0x10040cc872a80fb 0x343405284ad01e6 0xf543ed89bb0a02)))) (q (q (q (w 0x224c4298471023a 0x11c002807d1e76 0x27f40914047801e 0x1f6149822f0206) (w 0x229442b889d00b5 0x3c45080050c62 0x19bc46f4047808e 0xa5c3ca40938756)) (q (w 0x11c3cb800f000a 0x2962808bec808f 0x2c62d480b10b55 0x39b2085c1cf05bd) (w 0x233c41e806b03fa 0x223c44b8957063e 0x1ae007800510a6 0x14429888f00b5))) (q (q (w 0x1ac090c00f023b 0x3c0028047111a 0x255c18f80c480d7 0x14429888f112e) (w 0x3160238121001e 0x9e45b482451115 0xc7c1b5837106aa 0x214c447889712ae)) (q (w 0x3c08e800f000a 0x31407480e11cda 0x3c023800500d6 0x31632182da80d7) (w 0x47a08ec1eb00d5 0x12a40c280b3048e 0x4c52884cf0f02 0x5c46af83a50c2a))))))) (q (q (q (q (q (q (w 0x160c3a881ef0e62 0x47e0eb852707aa 0x108c6ea822b0c59 0x3ba428884690baa) (w 0x339c365873b0802 0x178c0318ec10a8e 0x22c46c280fd1396 0x156403e884d023e)) (q (w 0x3a428a82ed005a 0x15407380f701c2 0x11c035811d097e 0x272c0628a8c808f) (w 0x145418680fd018b 0x2102023c06b008e 0x68408fc84318e6 0x1aec15b85d10ba6))) (q (q (w 0xa1410b4121865e 0x4c26784a90166 0x357c39886151b8e 0x160c3a8817103de) (w 0x171c02d401383ae 0x11c035811d075a 0x16e002800e808f 0x232c45e886b00d1)) (q (w 0x11c02d8893005a 0x1ae0028892808f 0x11c059c0050f29 0x89403b411d801e) (w 0x174421788c70bf6 0x1e642c18c730b3a 0xdb40d080270e26 0x1e840c7868f1a9a)))) (q (q (q (w 0x1e94197879b0f3a 0x31cc3cc40778982 0xadc2e885d30342 0x1d72091c32f0d76) (w 0x5c400985ff1a4a 0x1e340f187a107aa 0x13043d2832f00ee 0x1e843cd811d097e)) (q (w 0x2cc0074013808e 0x63c197825480ef 0x47400987a10dc6 0x144464013808e) (w 0x476002883c808f 0x4be051800f060e 0x11c02d8633112d 0x4be009812f001e))) (q (q (w 0x225a09dc005111d 0x10c44264147800a 0x1f20a6c58302e2 0x284407f407d8a2a) (w 0x12fc02a807d109a 0x44325844680fb 0x398c6cd87e104ae 0x18240a6807d114a)) (q (w 0x4bc25f802d00aa 0x1f6009861d07aa 0x2222097c4a50b11 0x214c034414d800a) (w 0x3c002861d111e 0x3fa0afc07d0026 0x3c1409a40ff8396 0x5ae07e89030a82))))) (q (q (q (q (w 0xf14070835b0e15 0x18c5cc836b06e2 0x272c0f5813311da 0x4c30e832f01fa) (w 0x37f203ec15f00fa 0x4bc05b41338526 0x372c6a5840d0a02 0x123400b40b7852a)) (q (w 0xebc116825a802f 0x1bfc38d86cb1d82 0x17a45d9412f8e06 0x1bbc28c85aa82bf) (w 0xdbc365824d04a6 0x57475c80f318a6 0x4c409b806300ce 0x3c09d807d09ca))) (q (q (w 0x3ce002885280cf 0x26a41b8826306d5 0x2f644fe86cb1c7a 0x3c079813b0526) (w 0x93c1aa812e82bb 0x57a097c37106d6 0x384097831f00b6 0x4ec079814701d2)) (q (w 0x1bc33a412f801e 0xdc41138b6b00b6 0x51c097832b0466 0x3a4070815d023a) (w 0x3cc0338069001e 0x1f4009861d0276 0xb44524067801e 0x1be258884c80d3)))) (q (q (q (w 0x4be19b858d0d69 0x18120aec61d0905 0x38cc12c86f90ea6 0x23ec5b08b2b0b5a) (w 0xeac0ae83fb06f6 0x1f4009861d00ce 0x1f600780b300cf 0x7e407f415d9042)) (q (w 0x1e3207fc60903ae 0x13043d280ff02ba 0xf543cd807d097e 0x32f207fc0670026) (w 0x3534013899f032e 0x63c149877b0d1e 0x1b84603803282bb 0x5be1d588df151a))) (q (q (w 0xacc019c0331bc1 0x39020b8c3ab142a 0xeac21a8da70066 0x63c0b781710196) (w 0x18401f8bc882f7 0x105c008860f02f6 0x63c0b783ab073a 0xf7c20f868280c3)) (q (w 0x1e620cbc4670a0e 0x5743c681f900c2 0x29c00580130f3a 0x1b8c1978197031e) (w 0x3fc03e83ab00ce 0x33cc7bb82b280c3 0x237c32384a31706 0x65c030808911a2)))))) (q (q (q (q (q (w 0x1b8c19783ab014e 0x19c0c780ff00fa 0x21d2030c0130c3a 0x152c6a380110bfe) (w 0x1acc01c821d0a72 0x71477686a08073 0x1e645c68aa50bfe 0x1ec04980f10072)) (q (w 0x7e403087970d66 0x1e74009815d0f1a 0x3fc03e80670dc6 0x1f403386e3078a) (w 0xe629780d68027 0x186098803f026d 0x19e2ea8c0b0c4d 0x3c9203ec0051115))) (q (q (w 0xb9c03e85830876 0xad43b685910522 0x3c41348023004a 0x75c098813700c2) (w 0x3c0238637023a 0x157a044c00f028e 0x1d24394853d02f2 0x4d401e81551116)) (q (w 0x1bfc14586cb1d7e 0x2e5a01ec4ad0e06 0x7f4444803d0642 0x1443b87b70a66) (w 0x239404480e901c2 0x51c31b811d03ae 0x4c793800f008e 0xdac18f815e807b)))) (q (q (q (w 0x11c02d819306a2 0x3c0a3806b001e 0xf6007813b007a 0xf0c52d808504c1) (w 0x28c42f884f10a6 0xf6009803d0113 0xd5c06bcef31b1d 0x370c07480e1138e)) (q (w 0x3fe28a822f0206 0x160c0aa8cb50249 0x12b403f41258486 0xed44658d850a82) (w 0x8a203fc2ed0a2a 0x5760eb8ed50316 0x112404c84170021 0x75c0ae807f00d2))) (q (q (w 0xed407b80ff00de 0x14540168055025a 0x4c01e84bf05da 0x26a40d08d92807b) (w 0x4c01e832b1b6e 0xa4c02d8055008a 0xcac13c837080d3 0x20f479281931126)) (q (w 0xf4112804500d2 0x271a034c05b00aa 0x40c07480e101ae 0x225c4398207045e) (w 0x68c02b8db680ff 0x4940ae88b11196 0x1a403f806f0a6a 0xf402d8055025a))))) (q (q (q (q (w 0x4ec31b403d8026 0x1a638f83b680af 0xeda03fc2ed07f1 0x4ca06bc58115f6) (w 0xb14051832b0642 0x4ca07fc29317b2 0xdac4d4822706a6 0x28c06680ff06e2)) (q (w 0x3361498bd9058a 0x1f207fc2ed111d 0x8c0128bd502aa 0x21dc09b806104d2) (w 0x8e007802d0a66 0x1a2030c53302a9 0x222c1168c610de6 0x33401184ad00c2))) (q (q (w 0x6fc449802d10ee 0x1bc01680f70a66 0x214c07f83b5019a 0xf4009805b005a) (w 0x2f544c8858e8047 0x160471e82af0e36 0x1a640381b680c3 0x7cc2b984490179)) (q (w 0xb448d88e90d5a 0x3c00286310436 0x23a011c0130046 0x8c0a38541118a) (w 0xdaa047c00f007a 0x1843628da50d0a 0x49c458822d18a6 0x7ac4da805f01c2)))) (q (q (q (w 0x1f1c29380fd1396 0x221c04788a5076a 0x51c46288730026 0x8e007803d0046) (w 0x1eda01ec00510ed 0x109409a4061800a 0x81402f8cbd0622 0xdc40d0826f044e)) (q (w 0x19641628d4d0602 0x23e011832f001e 0x1aec26984ad01e9 0x1f407785d30cf2) (w 0x140ae81251126 0x184197808f023a 0x224023813b007a 0x3c0118a1d0026))) (q (q (w 0x23e2e380ae8113 0x22601180130112 0x16042e98afb016d 0x6842e88ce500fa) (w 0x372c6a580e10a0e 0x3c07983e7081a 0x13a406b81a8816f 0x1c0c37d87230de6)) (q (w 0x93c079803d016e 0x171c1b883c5019a 0x8c009832f197a 0x3392044c00f0112) (w 0x1c642b040b78342 0x52469c40cd8a7e 0x4c047808881af 0xe4400840898046)))))))) (q (q (q (q (q (w 0x24e2047c1090a96 0x133460a85471ba2 0x1b4403680070086 0xf141b582731d8e) (w 0x3f46c280211386 0x171c4e58b9903d6 0x373a003c32f1316 0x2e6407e83c516c2)) (q (w 0x38407485c7065e 0x7ac0098023000e 0x31944dc8678800f 0x12f405e807d070a) (w 0x14293844902aa 0x3c009803d00c2 0x39c0038023065e 0x1c044800f029a))) (q (q (w 0x1f8428b809c8043 0x1dc2021c24318ca 0x174c25986790236 0x3562036c5f9065e) (w 0x1f42c18155072e 0x224c011867700da 0xf4044814d0bf2 0x276003800f0026)) (q (w 0x6c08483910179 0x124c12187e10086 0x1914058401b8bf2 0xd540f482b3017b) (w 0x4bc282850d049e 0x11c50a8c0906e2 0x47400d8893013a 0xcbc33b85f911fe)))) (q (q (q (w 0x3cc09d80210046 0x1c0a68013007a 0x1f204ec00f0112 0x6c449812500da) (w 0x3c197896d023a 0x2f2036c5f90cee 0xd5435d82b30c42 0xdc41b5812f04e6)) (q (w 0x6c449806d008e 0x19dc2fc896d023a 0x184007813b065e 0x8401e814d013a) (w 0x3c0098089000e 0x6e03b80078046 0x1f545568399019d 0x251c0c44021810a))) (q (q (w 0x1f8400884270512 0x90c6cd86b31a0e 0x1e940ae800a8047 0x1e4c02280230f2e) (w 0x2e00d80070026 0x1e740c78db7006d 0x2c3c68293000e 0x1e9406e80230f2e)) (q (w 0x1e4c00d85a3008a 0x23a005c013000e 0xb412180430fc2 0x6c25f87970926) (w 0x1c00580130f26 0x2e642838478806f 0x31c406685c306e2 0x4c022c32f150a))))) (q (q (q (q (w 0xdc30e879d031e 0x1c371800b0f36 0x33dc042400b8036 0xe5c18781f307ea) (w 0x1e843b28799006f 0x1b8c00987930016 0x1c3cb801b000e 0x2684219815480db)) (q (w 0x2c2c183970b32 0x4c00387930cee 0x3d429c8bf880ef 0x198c31f85070a12) (w 0x48c49c8e351882 0x19dc2ac879d03f2 0x1e842e988810026 0x1dc3cc801b0016))) (q (q (w 0xeea044c06d000e 0x141c2eb8d43086a 0x1a0c15580290c7e 0x4c4b689a914e6) (w 0x174c44086e70f3a 0xa600387990f42 0x150420d8c1711f1 0x352c044878d0526)) (q (w 0x1dc3cc85d30f52 0x1c00587a10f3a 0x1de2d1801b00da 0x27c2ae85ff1239) (w 0x175c283846d00ce 0x32042c78881034a 0x1e7400985810ba6 0x2da033c00703f2)))) (q (q (q (w 0x13fc71a8e410ba2 0x19c3cc832f02aa 0x1dc3cd806d098e 0x1e4c00587a10036) (w 0xa2033c013000e 0x199a014c587065e 0x9c74d898d0912 0x25b44d481010342)) (q (w 0x1e4c1cb82930f3a 0x1e3401487990026 0x1dc3cd806d00ce 0x1c00587a10036) (w 0x169c31f88648027 0x28ec36d84c9038e 0xc9c08785410836 0x19c3c68013066e))) (q (w 0x63c03b879b098e 0x1c00587a10f3a 0x6c371801b00da 0x2fcc1c14007800e) (w 0x155c063889318ba 0x75c17783d5011a 0x17 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,120958628175924),(2,1761401),(3,1245237),(4,19949194611137382822494212),(5,8523301086194496831574),(6,4868332968512300235693847414374533),(7,983093),(8,14631420108),(10,41875550212574576816172116885353054261),(11,132506252427473),(12,9445818456958505181367),(14,2662677),(15,74960780076752424355504157),(16,1085494518890438802),(17,9298244507668504453272),(22,2072663),(23,819710112595099672),(24,14942191498765109796889),(25,144296839413404788143858258057688716427315),(26,37782843009590088593539125),(27,15369773257),(28,16980353230),(30,109959283654728),(32,328801260268740615),(33,1135039612349825225),(34,2535578531065593414138838555050037),(35,126451958202454),(36,33853833920188962826453008),(38,4868335443787030466444542472159367),(40,1085493414815014964),(41,8523427204029648142519),(42,126458199507046),(43,66526225293337),(45,1761333),(46,132506655170695),(48,85770027843612),(50,96768164659336),(52,5192923328738741700997085576527925),(53,131949516423254),(55,117659959001142),(56,9731907719),(57,132506655138007),(58,10268778631),(60,13490004103),(61,132506252337342),(62,125352446558294),(63,8322375734),(64,9150553418602596343928),(65,9335056925524334592086),(66,13490077833),(67,10268844169),(69,123708548612241),(70,13490135177),(72,139104328802505),(73,9445588706299178721302),(74,4612140924325849178129),(75,39881403955512723346511516217098961016),(76,127007486189734),(77,117655797940248),(80,123155570753623),(81,1491011),(82,4612194978517702336585),(83,68725986836509),(84,9298059833137760370713),(85,123157516910617),(86,1085494519158947892),(87,4612163453320042184729),(88,272378848977474111988048445484),(89,83571004588056),(90,2535581008457013749384107172413498),(92,923341288442667153),(93,262473514794756239832709087236),(95,2292174750566298684432300328034310),(96,828762947488784437),(97,138548666662967),(98,31133049917344587016511510),(99,828762947891413128),(100,132504910110873),(102,56631359103055),(103,9798992004),(104,131956496474232),(105,1035945575529382021),(106,16711622708),(107,68725651185709),(108,1031448024693031127),(109,14899929286),(110,1085451079791476760),(113,37783101304552711782940725),(114,507949),(123,117658214170652),(124,7379517353342593146933),(130,1787965339640979460),(131,7933045821426577326212),(133,855785096552530095),(134,463918595878494268),(136,32040260853936719080628262),(137,123707407409297),(139,1085468676273086597),(141,123708548194373),(142,100063679004726),(143,8707682948089889194038),(144,55010736987446891447230484),(148,9298239987019668004958),(156,138548733771828),(157,8121049174),(163,138546787590230),(165,1153058958460182727),(166,123153423269974),(167,1085485721589457049),(168,8301863596116585685045),(169,9335043396577402855492),(171,8117472717124656111752),(173,1139541013222342862),(176,9298239977126211223606),(177,127008023134415),(178,215423631761240198142985674756),(180,110513267933337),(181,53332153016345),(182,563008231967219737),(183,20771337624603172408525829687942283286),(184,1393940871747577351132312455727274069624004628),(185,12483674284),(186,7416415360485822627972),(187,37782510945688110338949180),(189,93545788386149610786618602596907435236664828544352262),(190,495452590235639891),(191,32040297603305829394718739),(197,14832746653),(199,548888),(200,1117018615159128116),(202,132506252443855),(203,4612122909927340032060),(206,1040457422433869977),(211,1315079681447600132),(213,11611185204),(216,11074052148),(217,15369281588),(220,1116972981668618360),(221,9194119190),(222,1842040974185308206),(224,14161658060),(225,1139547061341577336),(228,56629748228103),(232,828760199649271860),(233,139104395649181),(234,12282290311),(235,15503646887),(236,15503515783),(237,74960116151609902194892853),(239,1013420429359161497),(240,32040297616814429253722118),(242,101164264759348),(245,5838675988),(246,11208532105),(248,563012082607071261),(249,123709689569481),(250,12416589989),(251,1761485),(253,828759099600830600),(255,18611443511307611374461214762048102418),(257,101166882275464),(261,1153054009718202557),(262,454917444944371785),(265,633901471333108000992504938695),(271,8855468594057952395316),(272,2535578530158825217407878577963033),(273,123707407442073),(278,56631627030535),(280,1085494516071473205),(282,58280961826869),(284,139104328851662),(286,563005485335617581),(289,16175112393),(298,309519165776170314487319461941),(299,8781690634858846077128),(301,11953940559863398596612),(302,1085494518890438846),(303,57733181584621353059934344),(306,2039860),(309,16174760113),(310,9445863501752415559888),(312,1139543212849553460),(314,1117015317564457080),(317,132506655146159),(320,6912786479),(321,1085494516138762376),(324,16174686353),(327,71939609653742069299609796),(334,12282388532),(335,12550823988),(336,68725987065947),(339,1017926779175133331),(341,72543961576791229438853144),(348,2069021205924941992424633714917380),(349,4058747614811174461495),(350,103366442500148),(351,101167016476724),(352,103366039732276),(353,103366442385460),(355,828759099600601125),(360,8892371097093556068377),(361,72543851193607802223394951),(364,62129655324689),(368,1085494518219350169),(372,12416639028),(374,8322375767),(375,12416639129),(378,12416393268),(380,140754199715892),(382,1139543211977130070),(383,1139534415145648214),(388,15369576601),(390,463918595274367001),(391,125909182669001),(393,15101173893),(397,126458535796936),(398,124807187726388),(402,1080990918591979673),(404,9482765982802283536436),(414,102815344336948),(419,139100905775156),(421,851282595698409525),(430,1040449725516685447),(433,101166076813364),(435,56631627317295),(436,4169401049958079438853),(438,32039744250527063038402607),(441,132506655170733),(442,68723168157725),(448,9445804926916558774438),(452,69823399088004176815374468),(453,990860645082374242),(455,1031421082832273460),(457,117659958190103),(458,138001058594868),(467,9150553418602596302968),(468,508963389319012425),(476,12027736546106405347334),(477,47834259382294),(482,8389042221),(489,1035945575865442438),(491,309519165370341941017015861270),(500,132506653876263),(508,7181353014),(510,1085494519158989007),(517,126450682748953),(519,819739251532431414),(520,6510272567),(522,1040449724912705671),(523,1794205),(524,477438191860375577),(538,1365185175439756402694),(545,84122438541365),(547,1153058959735505101),(548,15101173961),(571,103365100068916),(572,18611342099260499994968271632409772081),(577,4132534591106214019097),(586,55010736915381052280061977),(598,7584096335),(601,68727060471825),(609,846777897297674292),(610,16980385847),(611,508963389251969103),(616,16980517069),(617,68725987041340),(627,4612163453320042135577),(630,8855477608954727702660),(632,139102650925213),(641,2150185501824318115961698687098886),(644,9298285040065083850942),(647,262472305979671133941301526556),(661,101167016157245),(694,53332153065545),(695,15100780691),(700,1117015860943970359),(702,8855468603949865549876),(709,563005483389517861),(730,127007083085961),(733,123159664861280),(737,8389402715),(740,138546787024920),(741,110620845065367270690504742),(743,68727664844845),(748,125909249589300),(749,279806488733480985624857493553),(752,110016861820450416187842604),(753,279806489139381418888288976900),(756,995413171164913717),(762,17614360275004878909845541880487854124),(764,15101255881),(765,1135039063399170220),(769,139103657705574),(770,1648379043718479918),(771,1085468676876992564),(786,110514207752345),(788,114362699792537),(791,2150098843603384418175927833501702),(795,7113990169),(814,120959769034865),(822,40135865606161),(828,563009333827764284),(835,124806919127092),(838,14315177831297999798288),(839,68723168157716),(842,1013411081765462152),(843,14430101705),(844,1013420427614298164),(845,819734304602423350),(855,623994323798608204147329310773),(859,124258908332084),(863,262472003526792244406432153644),(865,1769950938648330244),(868,1751958533056086060),(873,1031441972680376372),(874,144296340263212823227292224529967177940996),(877,53332421566486),(878,887312493034127412),(879,119989651124392437494104068),(885,118781573940592283442593836),(886,3252517),(890,3252519),(893,1769972931565568044),(894,88255274450927789720043557),(895,1783483730447679532),(896,571978472740778771667424485449),(897,1819512527466643500),(898,1842030525603495980),(902,2271884921785777626877429379833922),(903,3691192328),(906,69823878811472223750734024),(912,37783101304552711782940727),(915,307041169708493860410606764060),(916,14942340130748496445506),(917,14610298737421724516418),(919,279806488733480985624857468957),(927,1135039063399112893),(928,1134990677303443511),(936,15504023685),(940,103366442131508),(943,1013398437112283152),(945,109961431638068),(946,68727060865077),(949,101165808427141),(956,16912310325),(963,68727060832333),(968,125906430910516),(975,8389058613),(981,2535563673064042663164707273556012),(982,1085494519159070926),(999,1153060607727394868),(1004,8412363884684957745181),(1006,68727060865084),(1007,15101100189),(1008,1135039612551176399),(1010,139100570230836),(1012,125358687879268),(1014,68726255132717),(1016,125359560917124),(1040,5838921781),(1041,103366442246196),(1043,1040440925128540292),(1046,1085493419445690420),(1047,2150175605558518084890695901216785),(1049,136901614051380),(1050,116010826104884),(1052,138548934582325),(1066,100616321048628),(1076,5838921778),(1121,123710025072775),(1123,8389492795),(1127,491575),(1133,55531914272813),(1139,463924641380319239),(1140,16980386011),(1142,40133852315665),(1143,67624126308374),(1145,2056412),(1146,140754468831452),(1147,34088551882774),(1157,9335178533711067709628),(1161,2150175606465101724096830399414301),(1165,139103053725792),(1170,262470492037476332793191841836),(1175,1802455),(1176,47832446869511),(1177,454903698095841285),(1179,16980263069),(1182,101715093667892),(1187,13758963869),(1195,16980385980),(1197,14942159953224739758086),(1198,77380550699847784177729733),(1201,1040445326731427912),(1202,450608),(1205,7583752209),(1206,32989040254996),(1213,1450044),(1220,8389001245),(1221,7583793169),(1227,62128917299273),(1231,17614360195764021198591594200123359236),(1232,9298240002969432588484),(1236,32989040255012),(1237,563012082606768164),(1242,1677901829),(1243,8855464076159572877366),(1245,62128917282889),(1249,8389042224),(1253,5838675976),(1258,1067478469435760772),(1264,53332488560657),(1265,56628540219439),(1275,391858252256043033),(1280,140754468847806),(1283,1787980734951661572),(1295,11207630873),(1302,137454121574547),(1307,139104396026076),(1312,1153054011731583152),(1315,1761476),(1327,60480052568102),(1331,16980386007),(1343,508946894630821896),(1344,123315045795675641727344706),(1346,6510313559),(1358,9482639885311252045960),(1362,463926292795432998),(1363,1085491218744918152),(1368,1135007172124975158),(1372,1153043558652370966),(1376,140754468700333),(1377,68725987008541),(1380,15101255837),(1383,3557163037),(1385,563012082606874641),(1388,51682885181459),(1390,14942340133497879494722),(1391,1080963973643952181),(1395,1843419),(1401,109963377180735),(1407,8389058589),(1418,140754468716734),(1420,123314603042287727034376258),(1428,391851654649405465),(1433,47833453633555),(1435,463918595274121235),(1438,391843405828792327),(1439,563012082607079492),(1441,16912310332),(1442,68916889231292180689322141),(1454,30239858483222),(1471,7181320242),(1478,495452590638293065),(1480,1040445877025054856),(1482,108312969494662),(1484,1024059),(1490,385041),(1496,62128917159965),(1497,139104395952316),(1500,1035950524204638342),(1506,16980385988),(1509,8389091383),(1515,1139547059999326328),(1516,56628540227631),(1519,125358420066436),(1523,391847256132911129),(1533,53332622778385),(1538,51133398310982),(1540,8389115933),(1544,14430052485),(1550,15436906723),(1552,62129655521297),(1567,132506655170758),(1569,3691372566),(1572,1026906485336866871),(1577,6913040431),(1579,563005485335814217),(1580,3691397145),(1582,824242854582845526),(1588,1819516378978680887),(1592,6510272592),(1593,129757876101284),(1606,68725987041367),(1608,1139548152262303761),(1609,4161183773),(1615,1802387),(1618,14765596805),(1629,1153058959735447774),(1630,8389115957),(1631,83017289097266),(1633,75321446023236),(1642,16980476129),(1643,1139548160517439645),(1649,118211594543254),(1653,15369773261),(1655,2150190464163867563800249042944044),(1657,68723033915428),(1658,1080994217999245484),(1668,77379554481049320330674244),(1670,68725986926665),(1678,139104328909025),(1684,122060489285767),(1689,423386197889835030),(1704,47832447107091),(1706,436896997912944662),(1707,463918595744276548),(1712,563003284634443793),(1713,6510207049),(1717,423386197419933721),(1728,3763487111394867273767),(1733,6510329933),(1735,30830043577577798159613956),(1739,121509860581509),(1740,15101288658),(1741,132506655138011),(1755,55528894382125),(1762,51682885648409),(1764,130857387704455),(1770,217710416355372),(1771,125909182521501),(1780,1450039),(1785,1153058959735447742),(1788,279806488733480985624857452573),(1793,10773353456489376153604),(1804,680100174420918345),(1817,10847149439983603335191),(1820,77380550699843935887032524),(1829,8389115963),(1832,68727060275217),(1833,262470492037476332793527386156),(1837,8781650082668976988326),(1841,141302344679536),(1849,7583752239),(1856,10884056434532395089986),(1871,139103724904655),(1873,10847149437785721061430),(1883,76171182140351089174904989),(1888,14647043593583743614985),(1891,213862125658156),(1894,8892371100950370828488),(1896,140754468593854),(1898,1085494517682479270),(1902,1013431426019295304),(1938,12819292332),(1951,10847149437785721086006),(1953,9150485859658302169097),(1956,1139534964633067703),(1959,62128917241873),(1961,9298019304594774343836),(1963,123708548292741),(1964,15369691269),(1966,3800421132488084480025),(1972,56630687899703),(1977,1548343)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2711343 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4e2dd82fd112d 0xa9a00dc26d1975 0x5cc1ae80cf19d6 0xff43a88373094e) (w 0xa6003858304f6 0x1d44276854901b1 0xa6003802900cf 0x1b64b1847b07e5)) (q (w 0x1b46cd80c90021 0x223400383d5011a 0x95c18987f080db 0x366c30487e10022) (w 0x1b433b888d00ef 0x16ec44980131126 0x3a044c05b000e 0x347444b408f808e))) (q (q (w 0x16ec445861d0eca 0x16e02d8089000e 0x6e24085510035 0x224c0368ecd0d66) (w 0x23a036c05b111a 0xa602d806d0052 0x1b52029c2ef00a5 0x31cc2fd822502fe)) (q (w 0x33ac4d481a1004e 0x63c33b832f12da 0xa4c00385870256 0x3a7c474815a80db) (w 0x20f4036889719aa 0x223c446830900a6 0xa430e805b000e 0x1874033805a80db)))) (q (q (q (w 0x23c003806d0052 0x42014c00f029a 0x841df84ab1b32 0x1c0468aa70192) (w 0x16e11880068043 0x44246826d088d 0x366c35986090fc2 0xac422182c680cf)) (q (w 0xd4416f8291054a 0x75c1b8836b04de 0x232c424832f05de 0x1da033c00700ce) (w 0x28401684bf0042 0xb1456f8029000e 0xa4050802d00ce 0x1d944204021800e))) (q (q (w 0x1dd2033c4bf00de 0x1b619787651316 0x9f4567822301ed 0xbbc089806d0f02) (w 0x1b6003802d097e 0x84036882100cd 0x8600380290142 0x6e359801b0f59)) (q (w 0x1b600381870d35 0x17c03bca7f0ed1 0x3c32c813f03b6 0x21c03b4089800e) (w 0x143435f407780be 0xd6c6ea83d7140e 0x302407583c51732 0xcbc003812b031e))))) (q (q (q (q (w 0x540fa804c811f 0x149c2b784170d5e 0x12cc3b4808f0f5e 0x2240788077028a) (w 0x33ac4d0838500da 0x103c424832f0242 0x160c2c3806f108a 0x28400d8053005a)) (q (w 0xa425f80210612 0x560148821000e 0xfcc00c88c307a5 0x124c06486b30086) (w 0x230c5dc4019811a 0x124c06483f30086 0x28425f80150c06 0x86003808d0052))) (q (q (w 0xcbc01087dd116d 0x229c01484bf00aa 0x1afc5034021802a 0x63c4998095009b) (w 0x1ef2036c0070256 0xf146ea806d02a2 0x1ddc65e8ba51732 0x22cc42182ef0226)) (q (w 0x12fc02a80070142 0x229c014802110fa 0x12c020406d802a 0x6942c5817f1b1e) (w 0x25b4088836d1b6e 0x21f403682931352 0x4ac0c788a70042 0x15419780071166)))) (q (q (q (w 0x8601484bf002a 0x178432086fd19e5 0x375476386ed0e86 0x1ddc2598cbd078a) (w 0xcbc45982ef0226 0x12fc010858700aa 0xa400a80070142 0x8441088428043)) (q (w 0x2a00ac029002a 0x3c03e811d0eca 0xe641c4400b800e 0x2341e184150c4a) (w 0x317411c8ca48043 0x75c02d80c70132 0x8441e889705de 0x2e003808d0016))) (q (q (w 0x1c095818f01c5 0x1c9a010c00f00d6 0x158c29e87011bf2 0x63c0108d630ac2) (w 0x75c003807d0256 0x3c02d806b08e2 0x3c005811d007a 0x674029400b87f2)) (q (w 0xc24003800f023a 0x168c00a80070016 0x12fc07c806e8017 0xb42d180150ef2) (w 0x2c6444140218016 0xdac12787ab0e0a 0x2e644e183c509a6 0x1c095818f065e)))))) (q (q (q (q (q (w 0x15046388d8b0252 0x543bc802100b6 0x86005802d0b46 0x93c014cec70d19) (w 0x134c1e2836b105e 0x31c45cc8d8b1386 0x1bc033832f0a82 0x1de425f812b031e)) (q (w 0x2c01685a3002a 0x10600380210612 0x2641b88d971071 0x80c0ba826f194a) (w 0x10417781d7018e 0x1c046800b005a 0x104400a400b8042 0x8d2010c00b0b46))) (q (q (w 0x2c2d180210276 0x10d4159400b801e 0x86003812b0562 0x18b41b2810511ed) (w 0x1ac2e8847106d2 0x17a437f8bb30d26 0x4ac0c7831f0642 0xa4c5ec888f000e)) (q (w 0x225c467866b001e 0xf400580470f3e 0x233a020c821001e 0xb32020c0410656) (w 0xdd41ac81c90042 0x225a025c32f0526 0x1040258889098a 0x2c4108047007a)))) (q (q (q (w 0x25ec0324041801e 0x684013899f038a 0x63c197868f1352 0x239c447808d0256) (w 0x1f41498db70b02 0x11c00380410612 0x9e007800b1042 0x1c095818f0a05)) (q (w 0x54a025c2931b6e 0xd64324836b063e 0x24dc25e849f070a 0x225c02580f70a66) (w 0x1604473888f004e 0x1c020830900fa 0x2c41080470526 0x3040034027801e))) (q (q (w 0x162c66181fa8083 0x21f2025c2b10342 0x63c4598015006a 0xcbc00580070256) (w 0xa840668cee80a7 0x8f42a08b991b16 0x1c095818f0b02 0x96c00e80ec80b7)) (q (w 0x60658001007e 0x5ec010803301ad 0x5bc0cb81710002 0x1c095818f0756) (w 0x3342ed84788003 0x2e646c582a11386 0x16c000854118e2 0x4ac0c780a7065e))))) (q (q (q (q (w 0x14c0168779000e 0x149c1c28d088003 0x7600387df0306 0x324c6ea83550099) (w 0x1acc00e87af1266 0x1c095818f1092 0xb943238e18803b 0xdac13783510096)) (q (w 0x96400e82ef1386 0x2e345528c57038a 0xcbc2c0823d0fba 0x5f200ec3ab000e) (w 0x95408685470c0a 0xcbc003812b031e 0x1bac379874b1e7e 0xeac00e83c50502))) (q (q (w 0x1a8200ec02d0ef2 0x16042f0402191e6 0xce2ff80b10c7a 0x1ec3a18edd0042) (w 0x9dc4418ec70d66 0xdac1b8835104fa 0x44c3b78ba51732 0x1de400e883b05de)) (q (w 0x16ec003832f005a 0x9c00380530002 0x30142b68e808003 0x15045428f3f1b16) (w 0x1fc003812b031e 0x38cc049401d8756 0x190c6ea8e630dea 0x43413b827d06a2)))) (q (q (q (w 0x1f1c41c8acf1926 0x44c02087810306 0xbbc1d5801d0b76 0x15403f806f110e) (w 0x9c00580070002 0x63c0224001805a 0x19c42283d50256 0xfca00ec0070612)) (q (w 0x10c24988c31772 0x2124064801d0b76 0x9c005884300ce 0x40468309005a) (w 0x13fc0ab401d800e 0x1c095818f02ee 0x1194014403f865e 0xfc29f856108c6))) (q (q (w 0xdac1e28779049e 0x2340168c8d1386 0xa600382ef065e 0x1d7c13e80190f85) (w 0x15ac72d403f83be 0xec42d681c50702 0x1c142ff87530c0a 0x2e6413b85810162)) (q (w 0x1f62021c77d115a 0xfc00c80430eca 0xdc41a8824f0ef2 0xc24016802706d6) (w 0x44c00a8041065e 0x401485bb05de 0x56003801d0016 0x23406981750285))))))) (q (q (q (q (q (q (w 0x54037801985de 0x9c00580070002 0x4ac0c780348003 0x401e888f000e) (w 0x8200ac32f001e 0x1d0c01986a50aca 0x9dc0358ec70d66 0xdac1b8835104fa)) (q (w 0x1043b88ba51732 0xcbc00a88890226 0x9c41e82ef111e 0x2c0008047000e) (w 0x30747a44015801e 0x70451b8ac10696 0x280476880831216 0xcb41b58351162a))) (q (q (w 0x134435581d30f6e 0x3462e401d8cd6 0x362998181027a 0x9cc2718d631ca5) (w 0x2ec44cb856304f2 0x1edc1968acf06d6 0x32443b88087001a 0x156400e806b08e2)) (q (w 0xbbc447812b031e 0xf40038027107a 0x225c335800f0016 0x1a2006c001002a) (w 0x1ab44ab82231582 0x3444480131236 0xbbc0058015112e 0x40038027107a)))) (q (q (q (w 0x441e800b0032 0x3c0028007004e 0x1e3598e388003 0x129c1848763020d) (w 0xca2005c0011eb2 0x3600082f91066 0xe47ac83a719c5 0x1400684a7125e)) (q (w 0x335a006c0010272 0x1b4a007c001068e 0x40068139005a 0x2cdc36d81fe801b) (w 0xeac59483570576 0x209a009c1031aaa 0x30fc3a880ad0956 0x30a00ac00100ba))) (q (q (w 0xba43c84019801a 0x12fc00c806f003b 0x2ca00cc001028e 0x860068019005a) (w 0x8400c802d00ad 0x9e000801c8043 0x84013802d0239 0x413240198032)) (q (w 0x6400687a30043 0xb041488c58801b 0x840d980271096 0x3dcc00c800d0002) (w 0x8400c80271096 0x33c2778d28801b 0x24bc7ac83630022 0x1e52005c2f50016))))) (q (q (q (q (w 0x2a00cc0010da6 0x2e0fb80010366 0x4028882d069d 0x7ec02c81428053) (w 0xe8411b80cf00ea 0xd8c25c829f069e 0xb0c41a82bf0446 0x6cc006867705ea)) (q (w 0x7cc10f40338002 0xd60008397061e 0x19dc639873f0b39 0xe600081b3001a) (w 0xcc2dd84110da5 0x1e5a01fc0010016 0x1e8c00287950822 0x37401a4041807e))) (q (q (w 0x1e6a021c5870f26 0x1e54021801b1ed2 0x3da43ca4045800a 0x1c4032404b800a) (w 0x8ec2be875d03b2 0x10bc2fd847705b2 0x31cc01c85d90ba2 0x1e84025879b0b06)) (q (w 0x10c0d98677008a 0x1e8c0208001001a 0xb14055403f807e 0x28c0b64041807e) (w 0x4ec006803f058a 0x1ed419e826a8087 0x40d98243071e 0x11435e8ab8808b)))) (q (q (q (w 0x14e46c085a50c92 0x2b6459983bb038a 0x2414d84a31aa2 0x26d45f3805f167a) (w 0x19dc0538131026a 0x40c00682c50146 0x116000803f0086 0x1b7c2518b7f0e55)) (q (w 0x26d403181650012 0x4c4686856d026a 0xb140518013014e 0x3400081030db6) (w 0x4e01f8043008a 0x21e400a830d1135 0xfc00988a10486 0x6f463440138086))) (q (q (w 0x2dfc1dd8a810e52 0x2cf4004829b0946 0x39cc3c38135136a 0xb1405180a70262) (w 0x3400081030db6 0x104009803f0086 0x90c43f80a88027 0x5600682c50cee)) (q (w 0x5600a80351105 0x54186801b0815 0x1061ac8be6802b 0x22f431b404595fe) (w 0x4c01f8043002a 0xc60188c68802b 0x21fc33b82c50151 0x31cc01c8eb68087)))))) (q (q (q (q (q (w 0x6cc00686770b06 0x10402b404b8002 0xcd45a18030809b 0x28c33b8043009a) (w 0x3430e8035058a 0x4e01f8013002a 0xfa00ac0fb007d 0xa241c74031943e)) (q (w 0xd6000805f1e86 0xc401a80150269 0xfc00981911192 0xa6c62c40318002) (w 0x4c44da80630012 0x221416280a3026a 0x4c01f80150322 0xc4006801f0002))) (q (q (w 0x400988a30322 0x1f1457f800c802b 0x4c44a80151592 0xc60008362803f) (w 0x64400f8f5d1109 0x4c01ac359007e 0x6c45c40438002 0x5600a80130086)) (q (w 0x400980351171 0x7640dd80648027 0x17ec23b823b0afa 0x31cc01c85d9085e) (w 0x3433b80130b06 0x7c01f81030366 0x1e32009c001002a 0xba005c0270016)))) (q (q (q (w 0x560008587003a 0x76000801d0f19 0x355c0cb80250175 0x131c05283ab07c6) (w 0xe4424884308e2 0xa7c18f8029108a 0xafc16186870b76 0x161c49e803310aa)) (q (w 0x40d9800d0cee 0x6400a818f003a 0x472005c0130016 0x5ac41d40158026) (w 0x5ac24a800c8033 0x4c005883f002a 0x6c2418842803b 0x375c41d80a31092))) (q (q (w 0x28c1c980c4803f 0xb643b44025897e 0x47c02585d1030a 0x7c30e80251086) (w 0x161c2938dd71076 0x210a00fc0010366 0xdc41d801b004a 0x143456e8dc48037)) (q (w 0x19fc34187030c7e 0x9408f85d1118e 0x2624558827904e6 0x1ebc42280a30cee) (w 0x161c00f801b1092 0xdc41d800d0366 0x2c00980150002 0x18ba005c027003a))))) (q (q (q (q (w 0x212a006c1eb1732 0x840058013004e 0x4e00082be8017 0xb0200ac0010579) (w 0x40d3401b8002 0x7e000829c803b 0xd1a012c001053d 0x426140278002)) (q (w 0xbe00083948053 0x742004c0010011 0x436e40338002 0xde00087ce806b) (w 0x380a01cc0011045 0x40f2403f8002 0x12e00085c88087 0xa026c0010fc9))) (q (q (w 0x435b40038002 0x14e00080d480a3 0xc7202ac00105e9 0x40d840598002) (w 0x17600082e880b7 0x1d6202fc0010355 0x434c40658002 0x1a6000860680cf)) (q (w 0x9c2036c0010ec5 0x419440718002 0x1d612581728003 0x228a03bc02502e5) (w 0x2040a0407b829a 0x1fe02a81830d2a 0x2063cb80a100f5 0x512041c0850405)))) (q (q (q (w 0x2f7c021806502ce 0x24bc0c584a7029e 0x16c00940438016 0x33c0b3876a80b7) (w 0x338c08c8115006a 0x291c49784a70316 0x194067408980aa 0xf04067408f8072)) (q (w 0x18a425b8c9f0382 0x42049c0c9194a 0x1dc01940958426 0x2f7a034c28300d2) (w 0x2c3f440778caa 0x17e457387148133 0xbfa04ec00b094e 0x154111409f94ce))) (q (q (w 0x2961d381428143 0xc4ea84930125 0x1ae42928bc511ea 0x52001c00b00aa) (w 0x25431440a9863e 0x23454e8092812b 0x2b9c22480950926 0xe9a04ac00b0926)) (q (w 0x72055c1410ed6 0x7601586c90dd2 0xae02980550f45 0x104444c82231891) (w 0x14e005805500fa 0x1e6203ec05502d1 0x22bc002809900a6 0x22a40b640538016)))))))) (q (q (q (q (q (q (q (w 0x1404c80530016 0x2c05188af1082 0x154059802a80a7 0x2b62e58a5e8133) (w 0xf44f08d631225 0x9fc05681c50106 0x9bc37d87090e96 0xcc401c896518a6)) (q (w 0x184467831f0646 0xe6051811d0276 0x20e04d81c31191 0x20c01c809f0299) (w 0xb40298099009a 0x32fc0a140398096 0x143ca80150522 0x264047811d00f2))) (q (q (w 0x158c271872e80f3 0x11c44cb820d0752 0x28c0408079007a 0x474029813b0b02) (w 0xd64467831f12ae 0x264026811d00c2 0x195c00080368107 0x129c0fb866b04ea)) (q (w 0x264041809b0f46 0xb400585a3183a 0x1da000c04b0072 0x2c02a801500ca) (w 0xe602b811c806f 0xb4176874100dd 0x40958039097e 0xa4462c884a80af)))) (q (q (q (w 0x3074253865700cb 0x233433580010b46 0x60058057112a 0x15e203bc0d11145) (w 0x212c4668001098a 0xc7c03c400180ae 0x15e08e835906d6 0x392c07289e30be9)) (q (w 0x315c1ac89650b86 0x16040518057007a 0x14c08e813b0002 0x88c57f806080af) (w 0x47402b814d00f3 0x15e04c80010166 0x2640468c110149 0x20e02b88950f46))) (q (q (w 0x224497831b0a6d 0x168c2ac808303ee 0x22543d180010cee 0x15c40a5408380ae) (w 0x24bc06d802f0022 0x17e418d854f03ee 0x20c03d807f0156 0x26402b87a3112a)) (q (w 0x4ec0b640578b46 0x15c00080a3023a 0x20e0c5892e80ff 0x20c04dcaff0f89) (w 0x212c00088950d2e 0x1d437f409f80fe 0xa6c00d8ec100be 0x316418f83330522))))) (q (q (q (q (w 0xd643878bcb06d6 0x168c60e84a700a2 0x212c46080010146 0x27c03f8885112a) (w 0xd2028c00b00ae 0x18a41fa81670782 0x105c008847d0126 0x1544a3807d011a)) (q (w 0x65459f87a0806b 0x105c25e8011070a 0x204293844900ce 0x14c00085810822) (w 0x1044040405780a2 0x1e4c02a822300eb 0x1447b4805100ae 0x14ac3ee87c280af))) (q (q (w 0xa443c18055012a 0x19dc1ac88691812 0x3da457f87b480ff 0x15c208808100fe) (w 0x15e02980510002 0x21244db8c210ed1 0x2c03e80350302 0x170c4cb870c80fb)) (q (w 0x20ec62b85411ac6 0x28c111808100fa 0x14c02880010b02 0x1f602b878d00aa) (w 0x315c3798add1d45 0x236c37d87030756 0x314c1b88b9915e6 0x1f744248c09012a)))) (q (q (q (w 0x1ebc55880a70102 0x21143c6805500fa 0x19dc2c080a300ae 0x15e02880530002) (w 0x1f602288450831 0x112420b81950021 0x28c42482211076 0x1604293838b0a4e)) (q (w 0x1f6022807d107e 0xd9c11688db0019 0x1f43d78ab11312 0x28c02b8045108a) (w 0x14c00086770b02 0xbc516400180a2 0xd84085400d819e 0xa2022c05d003e))) (q (q (w 0x13c792805f04be 0x340ea82e305be 0x17400f805b0066 0x3074000800d808a) (w 0x782000c00b0b46 0x23c14882cb0076 0x39418f8323002a 0x1841ac88cf12ca)) (q (w 0x409d883d009a 0x1dc200ac0050132 0xd40c0806b12d6 0xa460480608053) (w 0x225c0468359028a 0x23c02c8dc88053 0x233c035831f0c12 0x20404c813b0e42)))))) (q (q (q (q (q (w 0x225c014803d00f2 0x11c3ca8099002a 0x140518001107a 0x21416980ce802b) (w 0x15bc20b89471eae 0xa63cd80230f06 0xce76a818b096d 0xa620880290101)) (q (w 0xca01ac06700e9 0x16d4255803103da 0xd4014403180d2 0x202014c02d0002) (w 0xa43dd841100fe 0xa6005802d0096 0x39441c2808b0eb9 0x20401187a10556))) (q (q (w 0xcd4000879b014e 0x2c016804b0052 0x12c03f88a68067 0x7cc5c8800b005a) (w 0x2342248ae70022 0xd40538080806b 0x401481590066 0x1da2014c02d0096)) (q (w 0x60442480811e9e 0x2340a2803100ce 0x2e42018c78d00aa 0x2b9c008c01103e6) (w 0x1ebc56180810892 0x210c3c6808d0062 0x12c05180010052 0x52014c015005a)))) (q (q (q (w 0x177428740318822 0x151c2a286810cfe 0x43c1ac8d3311de 0xdc3dd87bf063e) (w 0x28c01880810142 0xa400a802d0096 0x310c49240318016 0x151c2a285cf18ae)) (q (w 0x34cc47786450532 0x12c087835910d2 0x2c3ce8799005a 0x5405180310f26) (w 0x21c03440318052 0x2fec4cb87691092 0x28404080550a82 0x210c3c6883b0f5e))) (q (q (w 0xa400a80010062 0xb40258aff0063 0xa2431a4033802a 0x212422d85d10c12) (w 0x7c42b186830ed2 0x210419a850b1ac2 0x82c6f940358016 0x1f7442486b3002e)) (q (w 0xd40408ae7006e 0x1e3441d8055005e 0xcd401988411086 0x12c014803102b2) (w 0x2c0008015005a 0x214169865c802b 0xc601c80148053 0x2ccc6a883bb1b01))))) (q (q (q (q (w 0x2f9c49880090946 0x40c0988135136a 0x105c22480288067 0xca014c56f0a4e) (w 0x27da019c3d50146 0x363c16786470572 0x310c4da80df1262 0x40c0198131026a)) (q (w 0x20fa019c3d50146 0xb40958023015e 0x20fa011c84507aa 0x8c424802909ce) (w 0x19e2011c8450146 0x9744db81610236 0x29c1b5883f06a2 0x1bc01187af1562))) (q (q (w 0x401988411086 0xc401680050146 0x1332011c00b002a 0xb4429c8d6b07d2) (w 0x10401840298206 0xa44564033802a 0xfc45488a7017e 0x27dc1dd83b907b2)) (q (w 0x1c7c16786450c8e 0x256c3618d8f0dde 0x310c4da80df1262 0x40c0198131026a) (w 0x5401880a30002 0x257414740298016 0x366c00b87e10a4e 0x182400c883f0d66)))) (q (q (q (w 0x66005802d000a 0x151c1ed80b50c4d 0x18c00485e31666 0x3f40f589cb136a) (w 0x6442489b7118e 0x5401880a30f5e 0x44218841108a 0xa441d800500de)) (q (w 0x1a004c00b0046 0x1acc6cd80171482 0x19e2003c00b0c12 0x26dc4d588c7003a) (w 0x1fb412780071092 0xcd4604883f04de 0x20ec00480351312 0x2114420884300de))) (q (q (w 0xc401680230052 0x160058001000a 0x22543d1802b0085 0x2e5408b818c800f) (w 0x1b45ef835d0156 0x1cc01584a7148e 0x2c3d1889505c2 0x1e00088b9000e)) (q (w 0x2f5c28480251ea5 0x58c13a802f00b6 0x7dc497803717be 0xac44a8089094e) (w 0xc942ac800b0f46 0x1e8c44a80011172 0x1ea003c005000e 0x445c8007013a))))))) (q (q (q (q (w 0x20a003c005112a 0x2d7402440098d2e 0xdac5e589650666 0x212c336835901f6) (w 0x233430e80051182 0x24442860900e2 0x400288b9112a 0x2334425809b000e)) (q (w 0x22e444a860900e2 0x6a00ac001000a 0x9c67a805f00ca 0x1c33584f1001e) (w 0x2c0028015112a 0x1c39088cc800f 0x2b24004807b110a 0x225442588c10146))) (q (q (w 0x1e00280151192 0x1400a80911129 0x26ec25689128013 0x2594198832304e6) (w 0x28c533807b119e 0x1f14464884b1182 0x244428015000e 0x26c0028895119a)) (q (w 0x1e002884b000e 0x26002884b0822 0x254350820b006d 0xc30486b3002e) (w 0x1124008400395ce 0x2332007cae7011a 0x44c262877f15a6 0xc464800f110a)))) (q (q (q (w 0xac3d180a1005e 0x445c884b115e 0x2c00280091146 0x5c6f486388007) (w 0x212c30486b31b36 0x2445180011172 0x2403b4001800a 0x25a007c0050002)) (q (w 0x6c05481b903ea 0x195425584a90382 0x1dfc0c280b9168a 0x40c1b588ed063e) (w 0x3c44280030002 0x228c293884b000e 0xd6400580050012 0x233404d80051096))) (q (q (w 0x212c00488a3098a 0x30740064001800a 0x17c00940038016 0xc0eb82df1e4a) (w 0x84000805d003e 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h15 h16 h20 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h116 h122 h123 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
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
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2711343 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4017 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1039 u116 116),(R u37 (R Z1888 u5 5) 37),Z2812⟩,⟨⟨Z181,Z4109,Z181,Z181⟩,Z1214,Z2045,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z521,(R Z1443 u96 96),Z2332,Z3522⟩,⟨Z814,(R u101 (R u65 Z1703 65) 101),(R u57 Z2490 57),Z3916⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4037,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R u37 Z1913 37),Z2863⟩,⟨⟨(R Z298 u69 69),Z4137,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R u127 (R Z3259 u123 123) 127)⟩,⟨(R Z559 u79 79),(R u32 Z1501 32),Z2365,Z3645⟩,⟨Z883,(R u106 Z1758 106),(R (R Z2593 u116 116) u122 122),Z3936⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4057,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨⟨Z402,Z4156,Z402,Z402⟩,(R (R Z1339 u74 74) u122 122),Z2181,Z3318⟩,⟨(R (R Z614 u74 74) u108 108),Z1536,(R u15 Z2389 15),Z3756⟩,⟨Z932,Z1798,(R u37 (R u21 Z2710 21) 37),Z3956⟩⟩,⟨⟨⟨Z146,Z4090,Z146,Z146⟩,(R u85 Z1158 85),Z2018,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨Z462,(R Z1390 u123 123),Z2276,Z3415⟩,⟨Z701,(R u127 Z1597 127),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3898⟩,⟨Z983,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2776,Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4022 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1894 101),(R u127 Z2837 127)⟩,⟨⟨Z185,Z4124,Z185,Z185⟩,Z1227,Z2049,Z3200⟩,⟨Z528,(R u21 Z1449 21),Z2344,Z3546⟩,⟨(R (R Z824 u79 79) u96 96),Z1725,Z2548,(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z323 u5 5),Z4142,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1282,(R u121 (R u106 Z2096 106) 121),(R u127 Z3291 127)⟩,⟨(R Z564 u79 79),Z1510,Z2369,Z3663⟩,⟨(R Z906 u20 20),Z1771,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3942⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4061,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1128,(R u101 Z1987 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z406,Z4162,Z406,Z406⟩,Z1358,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u15 Z621 15),Z1546,Z2409,Z3817⟩,⟨Z956,Z1808,(R u101 (R u85 Z2736 85) 101),(R Z3981 u20 20)⟩⟩,⟨⟨⟨Z159,Z4094,Z159,Z159⟩,(R u85 Z1170 85),Z2023,(R Z3129 u63 63)⟩,⟨Z473,Z1422,(R u37 Z2285 37),Z3488⟩,⟨(R Z718 u74 74),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2470,Z3902⟩,⟨Z1016,Z1848,Z2791,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4027 u20 20),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1057 21),(R u101 Z1901 101),(R u127 Z2841 127)⟩,⟨⟨Z191,Z4128,Z191,Z191⟩,Z1235,Z2053,(R Z3207 u122 122)⟩,⟨Z532,(R u85 Z1475 85),(R Z2352 u42 42),Z3613⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z1749 106),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3927⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4046,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u101 Z1938 101),(R Z2906 u116 116)⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2109 121),(R u127 Z3296 127)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u32 Z1514 32),(R u106 Z2373 106),Z3670⟩,⟨Z923,Z1782,Z2636,Z3947⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1132 21),(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨(R Z429 u137 137),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2209,Z3351⟩,⟨(R (R Z666 u69 69) u79 79),Z1553,(R u127 Z2416 127),Z3824⟩,⟨Z968,Z1814,Z2753,Z3985⟩⟩,⟨⟨⟨Z173,Z4098,Z173,Z173⟩,(R u32 Z1190 32),Z2028,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z512,Z1429,(R u101 Z2307 101),Z3496⟩,⟨(R Z723 u74 74),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2477,Z3908⟩,⟨Z1021,(R (R Z1868 u108 108) u116 116),Z2795,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4031 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R u127 Z2852 127)⟩,⟨⟨Z285,Z4133,Z285,Z285⟩,(R u57 Z1248 57),Z2057,(R u127 Z3245 127)⟩,⟨Z547,(R u85 Z1487 85),Z2358,Z3637⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z1753 106),(R (R Z2588 u116 116) u122 122),Z3932⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4052,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1105 85),(R u37 Z1959 37),(R Z2910 u116 116)⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z4151,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,Z1316,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3304⟩,⟨Z596,Z1519,Z2382,Z3743⟩,⟨Z927,Z1788,(R (R Z2644 u116 116) u123 123),Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4086,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1142 21),Z2009,Z3052⟩,⟨(R u65 Z449 65),Z1375,(R (R Z2219 u108 108) u123 123),Z3384⟩,⟨Z671,(R u32 (R u15 Z1559 15) 32),Z2435,Z3868⟩,⟨Z972,Z1822,Z2767,Z3991⟩⟩,⟨⟨⟨Z177,Z4105,Z177,Z177⟩,(R u32 Z1197 32),Z2034,Z3166⟩,⟨(R u15 Z517 15),Z1436,(R u101 Z2320 101),Z3506⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u37 (R u1 Z1677 1) 37),Z2485,Z3912⟩,⟨Z1032,(R u37 Z1876 37),Z2802,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4018 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1040 u116 116),(R u101 Z1889 101),Z2813⟩,⟨⟨Z182,Z4110,Z182,Z182⟩,Z1215,Z2046,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z522,(R Z1445 u96 96),Z2333,Z3524⟩,⟨Z816,(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3918⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4038,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1931 u166 166),Z2869⟩,⟨⟨Z300,Z4138,Z300,Z300⟩,(R u121 Z1274 121),(R u57 Z2080 57),(R u127 (R Z3260 u123 123) 127)⟩,⟨(R Z560 u79 79),(R u32 Z1503 32),(R u106 Z2366 106),Z3649⟩,⟨Z901,Z1761,Z2594,Z3937⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4058,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),(R u37 Z1972 37),(R u57 Z2926 57)⟩,⟨⟨Z403,Z4157,Z403,Z403⟩,(R (R Z1340 u74 74) u122 122),Z2183,Z3319⟩,⟨(R (R Z615 u74 74) u108 108),Z1543,(R u15 Z2391 15),Z3810⟩,⟨Z934,Z1799,(R u37 (R u21 Z2716 21) 37),Z3957⟩⟩,⟨⟨⟨Z150,Z4091,Z150,Z150⟩,(R u85 Z1159 85),Z2019,Z3105⟩,⟨Z465,(R Z1391 u123 123),(R u37 Z2278 37),Z3417⟩,⟨Z706,(R (R Z1600 u79 79) u96 96),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3899⟩,⟨Z984,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2777,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4024 u20 20),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1048 21),(R u101 Z1895 101),Z2838⟩,⟨⟨Z186,Z4125,Z186,Z186⟩,(R Z1229 u96 96),Z2050,Z3204⟩,⟨(R u15 Z529 15),(R u21 Z1452 21),Z2345,Z3547⟩,⟨(R (R Z826 u79 79) u96 96),Z1728,Z2560,Z3923⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1079 21),(R u101 Z1935 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z333,Z4143,Z333,Z333⟩,Z1288,(R u121 (R u106 Z2100 106) 121),(R u127 Z3292 127)⟩,⟨Z565,(R u32 Z1511 32),Z2370,Z3665⟩,⟨Z920,Z1773,(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3943 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4062,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R u101 Z1988 101),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z408 1),Z4163,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u15 Z622 15),(R Z1547 u96 96),(R u127 Z2411 127),Z3820⟩,⟨(R Z957 u20 20),Z1809,(R u101 (R u85 Z2742 85) 101),(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4095,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1171 85),Z2024,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z476,Z1423,(R u37 Z2291 37),Z3489⟩,⟨(R Z719 u74 74),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2471,Z3904⟩,⟨Z1017,(R (R Z1865 u108 108) u116 116),Z2792,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4028 u20 20),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),Z2842⟩,⟨⟨Z258,Z4129,Z258,Z258⟩,(R u57 Z1239 57),Z2054,(R Z3209 u122 122)⟩,⟨Z541,(R u85 Z1478 85),(R Z2354 u42 42),Z3632⟩,⟨(R u21 (R u1 Z842 1) 21),Z1750,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3928⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4047,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1085 21),(R u101 Z1939 101),(R Z2907 u116 116)⟩,⟨⟨Z359,Z4148,Z359,Z359⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2148 106),(R u127 Z3298 127)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1515 32),(R u106 Z2374 106),Z3689⟩,⟨Z924,Z1783,Z2639,Z3948⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨(R u65 Z443 65),Z1369,Z2211,Z3352⟩,⟨(R (R Z668 u69 69) u79 79),(R u32 Z1554 32),(R u127 Z2420 127),Z3825⟩,⟨Z969,Z1817,Z2764,Z3986⟩⟩,⟨⟨⟨Z174,Z4099,Z174,Z174⟩,(R u32 Z1191 32),Z2029,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u15 Z513 15),Z1430,(R u101 Z2310 101),Z3500⟩,⟨(R u15 Z741 15),Z1659,(R Z2482 u108 108),Z3909⟩,⟨Z1023,(R (R Z1869 u108 108) u116 116),Z2796,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4032 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1064 85),(R u37 Z1908 37),Z2855⟩,⟨⟨Z287,Z4134,Z287,Z287⟩,(R u57 Z1251 57),Z2058,(R u127 Z3246 127)⟩,⟨Z548,(R u85 Z1490 85),Z2359,Z3639⟩,⟨(R u85 (R u65 Z868 65) 85),Z1754,(R (R Z2589 u116 116) u122 122),Z3933⟩⟩,⟨⟨⟨Z88,Z4053,Z88,Z88⟩,(R u85 Z1106 85),(R u37 Z1960 37),(R Z2911 u116 116)⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4152,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,(R Z1336 u122 122),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3307⟩,⟨Z597,Z1525,Z2383,Z3745⟩,⟨Z928,Z1791,(R (R Z2645 u116 116) u123 123),Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4087,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),Z2011,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨(R u65 Z450 65),Z1381,(R (R Z2220 u108 108) u123 123),Z3388⟩,⟨Z690,(R u32 (R u15 Z1561 15) 32),Z2437,Z3870⟩,⟨Z980,Z1825,Z2768,Z3992⟩⟩,⟨⟨⟨Z178,Z4106,Z178,Z178⟩,Z1198,Z2042,Z3178⟩,⟨(R u15 Z518 15),Z1440,(R u101 Z2322 101),Z3517⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R u37 (R u1 Z1678 1) 37),(R Z2486 u108 108),Z3913⟩,⟨Z1036,(R u37 Z1878 37),Z2803,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4020 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1041 u116 116),(R u101 Z1890 101),(R Z2830 u63 63)⟩,⟨⟨Z183,Z4111,Z183,Z183⟩,Z1220,Z2047,Z3187⟩,⟨(R u15 Z524 15),(R Z1446 u96 96),Z2339,Z3525⟩,⟨Z818,Z1712,Z2537,Z3920⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4040,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u101 Z1932 101),Z2875⟩,⟨⟨(R u15 Z305 15),Z4139,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u121 Z1277 121),(R Z2086 u42 42),(R u127 (R Z3262 u123 123) 127)⟩,⟨(R Z561 u79 79),(R u32 Z1504 32),(R u106 Z2367 106),Z3651⟩,⟨Z903,Z1765,Z2610,Z3938⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4059,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R u57 Z2927 57)⟩,⟨⟨Z404,Z4158,Z404,Z404⟩,Z1341,Z2188,Z3321⟩,⟨(R (R Z617 u74 74) u108 108),Z1544,(R u15 Z2395 15),Z3814⟩,⟨Z936,Z1800,(R u37 (R u21 Z2719 21) 37),Z3958⟩⟩,⟨⟨⟨Z154,Z4092,Z154,Z154⟩,(R u85 Z1166 85),Z2020,(R u57 Z3111 57)⟩,⟨Z470,(R Z1392 u123 123),(R u37 Z2281 37),Z3420⟩,⟨Z707,(R u32 Z1608 32),Z2465,(R Z3900 u20 20)⟩,⟨Z985,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2778,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4025 u20 20),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1049 21),(R u101 Z1896 101),Z2839⟩,⟨⟨Z187,Z4126,Z187,Z187⟩,(R Z1230 u96 96),Z2051,(R Z3205 u122 122)⟩,⟨(R u15 Z530 15),(R u21 Z1455 21),Z2349,Z3551⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1734 u42 42),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3924⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),(R u101 Z1936 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z336,Z4144,Z336,Z336⟩,Z1293,(R u121 Z2102 121),(R u127 Z3293 127)⟩,⟨Z567,(R u32 Z1512 32),Z2371,Z3666⟩,⟨Z921,Z1774,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4063,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z411 1),Z4165,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R Z643 u5 5),(R Z1548 u96 96),Z2413,Z3821⟩,⟨(R Z959 u20 20),Z1811,(R u101 (R u85 Z2745 85) 101),Z3983⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4096,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1180,Z2025,(R u121 Z3137 121)⟩,⟨(R Z481 u42 42),Z1424,(R Z2299 u173 173),Z3491⟩,⟨(R Z720 u74 74),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2475,Z3905⟩,⟨Z1018,(R Z1866 u108 108),Z2793,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4029 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1060 85),Z1905,(R u127 Z2849 127)⟩,⟨⟨Z262,Z4130,Z262,Z262⟩,(R u57 Z1242 57),Z2055,(R Z3210 u122 122)⟩,⟨Z542,(R u85 Z1481 85),(R Z2355 u42 42),Z3633⟩,⟨(R u21 (R u1 Z847 1) 21),Z1751,Z2573,Z3930⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u101 Z1941 101),(R Z2908 u116 116)⟩,⟨⟨Z363,Z4149,Z363,Z363⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3301⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u32 Z1516 32),Z2375,Z3703⟩,⟨Z925,Z1785,(R (R Z2641 u116 116) u123 123),Z3949⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4084,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u121 Z2944 121)⟩,⟨(R u65 Z446 65),Z1372,Z2214,Z3353⟩,⟨(R Z669 u69 69),(R u32 (R u15 Z1556 15) 32),(R u127 Z2425 127),Z3854⟩,⟨Z970,Z1818,Z2765,Z3989⟩⟩,⟨⟨⟨Z175,Z4100,Z175,Z175⟩,Z1192,Z2030,(R u121 Z3150 121)⟩,⟨Z515,Z1434,(R u101 Z2311 101),Z3501⟩,⟨(R u15 Z743 15),(R u37 (R u1 Z1666 1) 37),(R Z2483 u108 108),Z3910⟩,⟨Z1026,(R (R Z1870 u108 108) u116 116),Z2797,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4034,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),(R u37 Z1910 37),Z2859⟩,⟨⟨Z288,Z4135,Z288,Z288⟩,(R u121 Z1265 121),Z2060,(R u127 Z3257 127)⟩,⟨Z554,(R u85 Z1493 85),(R u106 Z2361 106),Z3641⟩,⟨(R u85 (R u65 Z873 65) 85),(R u106 Z1755 106),(R (R Z2591 u116 116) u122 122),Z3934⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4055,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1107 85),(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨Z400,Z4154,Z400,Z400⟩,(R (R Z1337 u74 74) u122 122),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R Z3316 u96 96)⟩,⟨(R Z612 u74 74),Z1532,(R u15 Z2386 15),Z3746⟩,⟨Z929,Z1796,(R Z2646 u123 123),Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4088,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),Z2016,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨(R Z455 u74 74),Z1384,(R (R Z2221 u108 108) u123 123),Z3390⟩,⟨Z699,(R u15 Z1570 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3895⟩,⟨Z981,Z1831,Z2770,Z3993⟩⟩,⟨⟨⟨Z179,Z4107,Z179,Z179⟩,(R u32 Z1202 32),Z2043,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z519 15),(R Z1441 u96 96),Z2325,Z3519⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),(R u101 (R u65 Z1692 65) 101),(R Z2487 u108 108),Z3914⟩,⟨(R Z1037 u116 116),(R u37 Z1880 37),Z2804,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4021 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1044 21),(R u101 Z1891 101),(R Z2832 u63 63)⟩,⟨⟨Z184,Z4112,Z184,Z184⟩,Z1221,Z2048,Z3198⟩,⟨(R u15 Z525 15),Z1447,Z2343,Z3545⟩,⟨Z821,Z1724,Z2541,Z3921⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4041,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u15 Z309 15),Z4141,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u121 Z1280 121),(R u121 (R u106 Z2093 106) 121),(R u127 (R Z3263 u123 123) 127)⟩,⟨(R Z563 u79 79),Z1507,(R u106 Z2368 106),Z3661⟩,⟨(R Z904 u20 20),Z1770,Z2613,Z3941⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4060,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1112 85),(R u101 Z1986 101),(R u57 Z2928 57)⟩,⟨⟨Z405,Z4159,Z405,Z405⟩,Z1352,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨Z618,Z1545,(R u15 Z2400 15),Z3816⟩,⟨Z954,Z1801,(R u37 (R u21 Z2720 21) 37),Z3959⟩⟩,⟨⟨⟨Z156,Z4093,Z156,Z156⟩,(R u85 Z1168 85),Z2022,(R u57 Z3112 57)⟩,⟨Z471,(R Z1393 u123 123),(R u37 Z2284 37),Z3447⟩,⟨Z713,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2469,Z3901⟩,⟨Z988,Z1845,Z2790,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4026 u20 20),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1052 21),(R u101 Z1898 101),(R u127 Z2840 127)⟩,⟨⟨Z189,Z4127,Z189,Z189⟩,(R Z1232 u96 96),Z2052,(R Z3206 u122 122)⟩,⟨(R u15 Z531 15),(R u21 Z1462 21),(R Z2351 u42 42),Z3602⟩,⟨Z830,(R Z1737 u42 42),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3926⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),(R u101 Z1937 101),Z2887⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4145,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1305,(R u121 Z2106 121),(R u127 Z3295 127)⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),(R u32 Z1513 32),(R u106 Z2372 106),Z3668⟩,⟨Z922,Z1775,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3945⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4079,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨(R u1 Z415 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2196 u59 59) u171 171),Z3328⟩,⟨Z651,(R Z1550 u96 96),(R u127 Z2414 127),Z3823⟩,⟨Z967,Z1813,(R u101 (R u85 Z2746 85) 101),Z3984⟩⟩,⟨⟨⟨Z172,Z4097,Z172,Z172⟩,Z1182,Z2026,(R u121 Z3138 121)⟩,⟨(R Z484 u42 42),Z1428,(R u101 Z2304 101),Z3495⟩,⟨(R Z722 u74 74),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2476,Z3906⟩,⟨Z1020,(R Z1867 u116 116),Z2794,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4030 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1061 85),(R u37 Z1906 37),(R u127 Z2850 127)⟩,⟨⟨Z284,Z4131,Z284,Z284⟩,(R u57 Z1245 57),Z2056,(R u127 Z3239 127)⟩,⟨Z546,(R u85 Z1482 85),(R u106 Z2356 106),Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),(R u106 Z1752 106),Z2586,Z3931⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4051,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),Z1958,Z2909⟩,⟨⟨Z372,Z4150,Z372,Z372⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3302⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1518,Z2379,Z3742⟩,⟨Z926,Z1787,(R (R Z2642 u116 116) u123 123),Z3951⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4085,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z447 65),Z1373,(R (R Z2217 u108 108) u123 123),Z3359⟩,⟨(R (R Z670 u69 69) u79 79),(R u32 Z1558 32),(R Z2430 u79 79),Z3866⟩,⟨Z971,Z1819,Z2766,Z3990⟩⟩,⟨⟨⟨Z176,Z4104,Z176,Z176⟩,(R u32 Z1196 32),Z2031,Z3158⟩,⟨Z516,Z1435,(R u101 Z2317 101),Z3505⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u37 (R u1 Z1672 1) 37),(R Z2484 u108 108),Z3911⟩,⟨Z1029,(R u37 Z1875 37),Z2798,Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,Z4036,Z35,Z35⟩,(R u85 Z1068 85),(R u37 Z1911 37),Z2862⟩,⟨⟨(R Z296 u69 69),Z4136,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),Z2064,(R u127 (R Z3258 u123 123) 127)⟩,⟨Z558,Z1500,(R u106 Z2362 106),Z3644⟩,⟨(R u85 (R u65 Z875 65) 85),(R u106 Z1756 106),(R Z2592 u122 122),Z3935⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4056,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨⟨Z401,Z4155,Z401,Z401⟩,(R (R Z1338 u74 74) u122 122),Z2170,Z3317⟩,⟨(R (R Z613 u74 74) u108 108),Z1533,Z2387,Z3747⟩,⟨Z930,Z1797,Z2700,Z3955⟩⟩,⟨⟨⟨Z141,Z4089,Z141,Z141⟩,(R u85 Z1157 85),Z2017,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z460,(R Z1389 u123 123),(R Z2222 u123 123),Z3412⟩,⟨Z700,(R u127 Z1592 127),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3896⟩,⟨Z982,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2771,Z3994⟩⟩,⟨⟨⟨Z180,Z4108,Z180,Z180⟩,(R Z1205 u20 20),Z2044,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z520,(R Z1442 u96 96),Z2329,Z3521⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u101 (R u65 Z1698 65) 101),Z2488,Z3915⟩,⟨(R Z1038 u116 116),(R u37 Z1885 37),Z2806,Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
