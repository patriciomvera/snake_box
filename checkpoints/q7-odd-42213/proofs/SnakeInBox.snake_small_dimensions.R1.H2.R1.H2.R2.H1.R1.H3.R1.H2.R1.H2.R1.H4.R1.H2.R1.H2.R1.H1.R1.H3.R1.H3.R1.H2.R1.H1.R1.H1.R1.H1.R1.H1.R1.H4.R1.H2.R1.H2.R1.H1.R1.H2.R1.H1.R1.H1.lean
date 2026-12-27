import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2609013 : Store4 := (node (node (node (node (node (lf 57349) (lf 4228243495) (lf 136903762026649) (lf 3547567)) (node (lf 86321394720901) (lf 104465954029718) (lf 61029808136231) (lf 3187075)) (node (lf 6641530511650192507012) (lf 21475328048) (lf 2039929) (lf 138553901154406)) (node (lf 11611218085) (lf 100949364644900102929432590) (lf 17249059068) (lf 11611218085))) (node (node (lf 10000343173) (lf 3288719377) (lf 9224371956933029675162) (lf 3359055)) (node (lf 1543675923) (lf 12819341499) (lf 136904835915945) (lf 92368640737296)) (node (lf 14429642887) (lf 56630687948871) (lf 8523833435) (lf 14429642887)) (node (lf 11342766215) (lf 6107603027) (lf 3293455) (lf 11342766215))) (node (node (lf 10134560903) (lf 12550840499) (lf 139103053717661) (lf 3318163)) (node (lf 29139004465171) (lf 4094009373) (lf 7449927727) (lf 117658213859356)) (node (lf 7969714099905612644488) (lf 180325276221448) (lf 1711436585126035516) (lf 7969714099905612644488)) (node (lf 8560081976655523119240) (lf 12544200348022960848916) (lf 3195173) (lf 8560081976655523119240))) (node (node (lf 22541666230281) (lf 103915996881045) (lf 1859683) (lf 3375473)) (node (lf 86321931657363) (lf 1135011022429847708) (lf 202317522141232) (lf 117661971955796)) (node (lf 10478164998020038557708) (lf 14027432133) (lf 1720444884026638398) (lf 10478164998020038557708)) (node (lf 7315234853) (lf 122610110882003) (lf 3309867) (lf 7315234853)))) (node (node (node (lf 1106053) (lf 12819243183) (lf 136354006204568) (lf 3342661)) (node (lf 918828892453707908) (lf 16711622837) (lf 1612349146650951718) (lf 3416479)) (node (lf 47830433718291) (lf 1459212463857246212) (lf 3080313) (lf 47830433718291)) (node (lf 12148121765) (lf 14966972615) (lf 3187075) (lf 12148121765))) (node (node (lf 13221601413) (lf 401453) (lf 68725718605853) (lf 3473749)) (node (lf 82814444134824463330082835) (lf 16845889723) (lf 8389501005) (lf 92369177608216)) (node (lf 153933305790484) (lf 127007486173319) (lf 17114833147) (lf 153933305790484)) (node (lf 15503515783) (lf 14430150867) (lf 3277077) (lf 15503515783))) (node (node (lf 13355835527) (lf 1482805) (lf 1826911) (lf 3309923)) (node (lf 29139004497941) (lf 68723570810925) (lf 140203773452495) (lf 139648446742556)) (node (lf 7969822190145161560200) (lf 181425459019852) (lf 141304224653533) (lf 7969822190145161560200)) (node (lf 385069) (lf 121510599237829) (lf 3326245) (lf 385069))) (node (node (lf 84122371432583) (lf 846776247694688404) (lf 15906709701) (lf 3482023)) (node (lf 117108525670547) (lf 516143) (lf 1007667) (lf 138552693194836)) (node (lf 6375563287) (lf 15906480325) (lf 141304358887647) (lf 6375563287)) (node (lf 15906250925) (lf 122610110881943) (lf 3391797) (lf 15906250925)))) (node (node (node (lf 1089541) (lf 11745419407) (lf 6241869851) (lf 3457353)) (node (lf 97317584773257) (lf 101716973658265) (lf 127008828350631) (lf 3359103)) (node (lf 5838659603) (lf 116561924366468) (lf 140754200363224) (lf 5838659603)) (node (lf 1368103) (lf 16040714383) (lf 3293443) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 401425) (lf 68725718491165) (lf 3408215)) (node (lf 14161207443) (lf 1548349) (lf 16980484301) (lf 1245208)) (node (lf 88520954929301) (lf 5436399685) (lf 17114816699) (lf 88520954929301)) (node (lf 1333091880732508196) (lf 14430134419) (lf 3424537) (lf 1333091880732508196))) (node (node (lf 7305658333200028598407) (lf 33538661720085) (lf 69825364418639) (lf 3424615)) (node (lf 46732801155093) (lf 139100906021045) (lf 131407076245678) (lf 1376296)) (node (lf 102814874558611) (lf 14631420108) (lf 1153060609606779068) (lf 102814874558611)) (node (lf 1532077) (lf 990909030104334484) (lf 3326247) (lf 1532077))) (node (node (lf 92918464454789) (lf 12819308695) (lf 129757943185604) (lf 3252619)) (node (lf 117108525703317) (lf 17114325179) (lf 1666398938913718322) (lf 136353804124246)) (node (lf 10805805208) (lf 1695823) (lf 140204578824383) (lf 10805805208)) (node (lf 12684992653) (lf 999917878962176198) (lf 3522869) (lf 12684992653)))) (node (node (node (lf 4630618117) (lf 8781505959783715618958) (lf 14967070931) (lf 3244363)) (node (lf 7674638256168252850316) (lf 1531963) (lf 1044962122311188646) (lf 3473791)) (node (lf 10268893319) (lf 5302181895) (lf 2056315) (lf 10268893319)) (node (lf 1324083581899038726) (lf 663569) (lf 3449251) (lf 1324083581899038726))) (node (node (lf 4764803079) (lf 3959857203) (lf 121510733455517) (lf 3539287)) (node (lf 1220629) (lf 68723570860085) (lf 138554371571884) (lf 139648178307096)) (node (lf 101715094446217) (lf 180325276237892) (lf 68726792364093) (lf 101715094446217)) (node (lf 128104984289447) (lf 51132995510293) (lf 3440925) (lf 128104984289447))) (node (node (lf 2751537159) (lf 1387141674136010772) (lf 140202699612375) (lf 3342701)) (node (lf 46732801122309) (lf 139100905971869) (lf 7315529777) (lf 116560312827956)) (node (lf 119859250946194) (lf 7315529805) (lf 69826438225983) (lf 119859250946194)) (node (lf 3288703013) (lf 1540282755446358038) (lf 3506473) (lf 3288703013))) (node (node (lf 756688309476966532) (lf 12819161239) (lf 129757942939812) (lf 3449251)) (node (lf 99516339626117) (lf 175926021685296) (lf 1859795) (lf 2031736)) (node (lf 29139809902597) (lf 7449731143) (lf 1153061709118423230) (lf 29139809902597)) (node (lf 1433647) (lf 999917328870719638) (lf 3440961) (lf 1433647))))) (node (node (node (node (lf 155653) (lf 7449468967) (lf 136354006221012) (lf 3178821)) (node (lf 95117487743109) (lf 104465551376534) (lf 1612349146651181126) (lf 3219847)) (node (lf 7822122132367603810436) (lf 1613893) (lf 3080313) (lf 138555109113976)) (node (lf 99517145063557) (lf 14027448519) (lf 17249059064) (lf 99517145063557))) (node (node (lf 11074084997) (lf 401455) (lf 1810525) (lf 3375445)) (node (lf 3422724115) (lf 12685107379) (lf 16712016041) (lf 1179664)) (node (lf 963853893275631750) (lf 56630151012359) (lf 8523833403) (lf 963853893275631750)) (node (lf 15503532199) (lf 5704933395) (lf 3490067) (lf 15503532199))) (node (node (lf 11208302727) (lf 12148170899) (lf 139103053652125) (lf 3514795)) (node (lf 46731190509587) (lf 8389107757) (lf 8523735119) (lf 1277980)) (node (lf 7969822190145161576596) (lf 647245) (lf 141304224768189) (lf 7969822190145161576596)) (node (lf 8560118005452542083208) (lf 1531274456545656852) (lf 3227941) (lf 8560118005452542083208))) (node (node (lf 1677860873) (lf 846777897163571364) (lf 23757373539) (lf 3408241)) (node (lf 99516071190675) (lf 1564735) (lf 202317387923504) (lf 1736788)) (node (lf 6936696433977169445004) (lf 14832771277) (lf 141304358985967) (lf 6936696433977169445004)) (node (lf 7315365933) (lf 119311441748167) (lf 3326251) (lf 7315365933)))) (node (node (node (lf 1204357) (lf 11879702671) (lf 1794139) (lf 3375433)) (node (lf 9961593105863934074886) (lf 12416524441) (lf 131407277777095) (lf 3441021)) (node (lf 1677910023) (lf 14295867589) (lf 3080313) (lf 1677910023)) (node (lf 11611185285) (lf 16040714439) (lf 3195139) (lf 11611185285))) (node (node (lf 11074183301) (lf 3288670225) (lf 68725718556749) (lf 3490133)) (node (lf 10134659219) (lf 12550824091) (lf 8389500973) (lf 98966247473176)) (node (lf 1261021641035644936) (lf 127008023044231) (lf 16980599003) (lf 1261021641035644936)) (node (lf 1035923583082487942) (lf 14698586323) (lf 3326229) (lf 1035923583082487942))) (node (node (lf 11208417415) (lf 33538661834789) (lf 69825364451415) (lf 3342691)) (node (lf 46731190542357) (lf 68723570810909) (lf 140203773452463) (lf 98967321215016)) (node (lf 1946378259) (lf 1695949) (lf 141304224653501) (lf 1946378259)) (node (lf 483373) (lf 990910679573217476) (lf 3211559) (lf 483373))) (node (node (lf 92918464454791) (lf 12416606375) (lf 15906709669) (lf 3539313)) (node (lf 117110136283283) (lf 8523341871) (lf 811091) (lf 139652204838996)) (node (lf 6375858199) (lf 13758931085) (lf 141304358887615) (lf 6375858199)) (node (lf 12684992677) (lf 119311441649815) (lf 3424565) (lf 12684992677)))) (node (node (node (lf 1409359877) (lf 16040452263) (lf 6376087635) (lf 3490121)) (node (lf 6493974569610265067656) (lf 136901614280873) (lf 131407143297191) (lf 3383707)) (node (lf 5838659591) (lf 1630279) (lf 140754200363192) (lf 5838659591)) (node (lf 25841275035655) (lf 1712209) (lf 3326211) (lf 25841275035655))) (node (node (lf 1105927) (lf 97318390276241) (lf 12839352759550854397980) (lf 3424599)) (node (lf 12013756563) (lf 4094124085) (lf 16980484269) (lf 126454038577176)) (node (lf 119307280507029) (lf 4765294601) (lf 1144052860663316666) (lf 119307280507029)) (node (lf 1333088032240467976) (lf 14698569875) (lf 3473689) (lf 1333088032240467976))) (node (node (lf 1122313) (lf 1387141674136125476) (lf 6376054863) (lf 3457383)) (node (lf 29139004465157) (lf 139100906021021) (lf 139654017433774) (lf 136350717116456)) (node (lf 120407060603027) (lf 1679437) (lf 1139548160517701820) (lf 120407060603027)) (node (lf 1532079) (lf 990910679573102740) (lf 3375401) (lf 1532079))) (node (node (lf 92919001325701) (lf 12416508055) (lf 129757943185572) (lf 3375481)) (node (lf 99516071190661) (lf 17114325167) (lf 2056419) (lf 138552827412566)) (node (lf 10805805200) (lf 5436465223) (lf 140203773386943) (lf 10805805200)) (node (lf 15906349229) (lf 999917878962176150) (lf 3350935) (lf 15906349229)))) (node (node (node (lf 2483200005) (lf 1450033) (lf 16846151899) (lf 3260747)) (node (lf 7674638256168252850312) (lf 4228358203) (lf 1071983720075411622) (lf 3506559)) (node (lf 118207768879239) (lf 6912925767) (lf 8523849851) (lf 118207768879239)) (node (lf 1324114368627269638) (lf 14027440332) (lf 3514795) (lf 1324114368627269638))) (node (node (lf 2617434119) (lf 3557187603) (lf 139103053766813) (lf 3178845)) (node (lf 15944596496403) (lf 4094074925) (lf 1957999) (lf 92369446043676)) (node (lf 119307280490633) (lf 1477224662940811272) (lf 1711436586065690716) (lf 119307280490633)) (node (lf 128104447402121) (lf 1531274456545771588) (lf 3522845) (lf 128104447402121))) (node (node (lf 22541666164741) (lf 103916265447589) (lf 140202699579599) (lf 3162479)) (node (lf 83417800140907063963435012) (lf 139100905906333) (lf 202317522370640) (lf 1474612)) (node (lf 1286173) (lf 6241755205) (lf 1720444884832075870) (lf 1286173)) (node (lf 4094042157) (lf 1540278906820018198) (lf 3522857) (lf 4094042157))) (node (node (lf 756688309946753158) (lf 104465954128038) (lf 1892455) (lf 3473785)) (node (lf 117108525670533) (lf 21475344444) (lf 1859763) (lf 2064508)) (node (lf 1315075283132653572) (lf 5302181903) (lf 1153061708313116862) (lf 1315075283132653572)) (node (lf 3288719399) (lf 136903762043093) (lf 3473729) (lf 3288719399))))) (node (node (node (node (lf 155655) (lf 7449600047) (lf 119311374647448) (lf 3227973)) (node (lf 95118293082253) (lf 12416622761) (lf 1612349146651181094) (lf 3342715)) (node (lf 1237015) (lf 5704884293) (lf 3080313) (lf 139654620758136)) (node (lf 12148088997) (lf 14966989007) (lf 17249042680) (lf 12148088997))) (node (node (lf 13221568645) (lf 3288703017) (lf 68725718605909) (lf 3391829)) (node (lf 3422740499) (lf 12685107355) (lf 136355080093864) (lf 136349106503696)) (node (lf 1253401) (lf 56630687883271) (lf 8255135803) (lf 1253401)) (node (lf 127004935774343) (lf 6107619411) (lf 3178773) (lf 127004935774343))) (node (node (lf 13355786375) (lf 1532083) (lf 1135028616763703500) (lf 3162467)) (node (lf 46732801122323) (lf 8389107741) (lf 8523735087) (lf 136349911810076)) (node (lf 7969822186296669536392) (lf 745549) (lf 139105067180253) (lf 7969822186296669536392)) (node (lf 8560118009301034123400) (lf 119311307530437) (lf 3260709) (lf 8560118009301034123400))) (node (node (lf 2751602697) (lf 846777897163571348) (lf 1892579) (lf 3441009)) (node (lf 117108257235091) (lf 516155) (lf 1007715) (lf 126458065109076)) (node (lf 8117288054694580748428) (lf 15906513101) (lf 141304358985951) (lf 8117288054694580748428)) (node (lf 11879686309) (lf 119311441748119) (lf 3309875) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 16040468655) (lf 6376104027) (lf 3408201)) (node (lf 113261375774854) (lf 16711622825) (lf 131407277777063) (lf 3506557)) (node (lf 5838675991) (lf 13758931077) (lf 3080313) (lf 5838675991)) (node (lf 12148056197) (lf 13893165199) (lf 3227907) (lf 12148056197))) (node (node (lf 13221666949) (lf 401449) (lf 51132995575837) (lf 3539285)) (node (lf 14161191059) (lf 16845856923) (lf 7315497005) (lf 116558433779736)) (node (lf 153933305790472) (lf 117661570228358) (lf 16980598971) (lf 153933305790472)) (node (lf 1384489) (lf 14295916691) (lf 3375385) (lf 1384489))) (node (node (lf 13355901063) (lf 33538661834773) (lf 6376087639) (lf 3359079)) (node (lf 29138736029701) (lf 68723570745373) (lf 131407143362735) (lf 116559507521576)) (node (lf 3959660571) (lf 1794253) (lf 1153060609606910172) (lf 3959660571)) (node (lf 163831125229612) (lf 990910679573217428) (lf 3227943) (lf 163831125229612))) (node (node (lf 92919001325703) (lf 12416606359) (lf 15637979301) (lf 3359091)) (node (lf 86321931657349) (lf 1040447) (lf 811059) (lf 1753174)) (node (lf 1288081174635429902) (lf 15906611405) (lf 141304358756543) (lf 1288081174635429902)) (node (lf 11611185293) (lf 122609976631495) (lf 3473717) (lf 11611185293)))) (node (node (node (lf 2483101701) (lf 16040583343) (lf 16846135515) (lf 3539273)) (node (lf 7674566190327676371080) (lf 136901614182553) (lf 1071984270166999238) (lf 3408255)) (node (lf 10268893331) (lf 5839118407) (lf 140754200232120) (lf 10268893331)) (node (lf 56628003282983) (lf 663631) (lf 3350935) (lf 56628003282983))) (node (node (lf 1543577607) (lf 97318457409704) (lf 12839492372788972978204) (lf 3473751)) (node (lf 14161240211) (lf 4094124061) (lf 15906480301) (lf 136349643374616)) (node (lf 119307817394327) (lf 5436399625) (lf 2072701) (lf 119307817394327)) (node (lf 1333091880732508168) (lf 981902380739747986) (lf 3490073) (lf 1333091880732508168))) (node (node (lf 22541666164743) (lf 1387141674136125460) (lf 8523604055) (lf 3506535)) (node (lf 46731190509573) (lf 103915996946589) (lf 7449976913) (lf 138549740404776)) (node (lf 119857237680274) (lf 5436448837) (lf 1153060608667254972) (lf 119857237680274)) (node (lf 12483674284) (lf 1761367) (lf 3424553) (lf 12483674284))) (node (node (lf 92919001391241) (lf 12819259559) (lf 127558517031076) (lf 3408249)) (node (lf 117108257235077) (lf 139650796044462) (lf 2056403) (lf 139652339056726)) (node (lf 1351717) (lf 6376005711) (lf 1153061709118554334) (lf 1351717)) (node (lf 15906218125) (lf 972895731106496662) (lf 3375425) (lf 15906218125)))) (node (node (node (lf 4630683653) (lf 3288719401) (lf 14698569883) (lf 3293515)) (node (lf 7674638256168252833928) (lf 4094124083) (lf 16712016103) (lf 3539327)) (node (lf 14429659287) (lf 5839052807) (lf 8389615707) (lf 14429659287)) (node (lf 11745435815) (lf 1728595) (lf 3547567) (lf 11745435815))) (node (node (lf 4764917767) (lf 1378133375302656018) (lf 139103053717709) (lf 3277149)) (node (lf 29138736029715) (lf 4094074909) (lf 8523735143) (lf 98966515908636)) (node (lf 119307817394313) (lf 180324605132808) (lf 1711436586065690684) (lf 119307817394313)) (node (lf 6789194545579406164104) (lf 1531274456545771540) (lf 3522847) (lf 6789194545579406164104))) (node (node (lf 1677795333) (lf 103916265447573) (lf 122610177982670) (lf 3285391)) (node (lf 83418980732527781374738436) (lf 851282596235411612) (lf 202317522370608) (lf 126455917625396)) (node (lf 10478020865789331144716) (lf 7315497029) (lf 1720444884832075838) (lf 10478020865789331144716)) (node (lf 7315267629) (lf 1540282755446259734) (lf 3195179) (lf 7315267629))) (node (node (lf 756688309946753156) (lf 104465954128022) (lf 61029808365607) (lf 3506553)) (node (lf 117110136348821) (lf 175926021685296) (lf 1728691) (lf 2080894)) (node (lf 1315079681447600132) (lf 7449862223) (lf 1148555359906676926) (lf 1315079681447600132)) (node (lf 4228259887) (lf 119311441764505) (lf 3506497) (lf 4228259887))))) (node (node (node (node (lf 141838207991812) (lf 11879702695) (lf 136354006220952) (lf 3293509)) (node (lf 112710479126669) (lf 12416622745) (lf 1612345298024710182) (lf 3391869)) (node (lf 1677910035) (lf 5704818693) (lf 3080313) (lf 1677910035)) (node (lf 11342749829) (lf 16040730831) (lf 3162371) (lf 11342749829))) (node (node (lf 11074117765) (lf 3288703017) (lf 51133398294557) (lf 3424597)) (node (lf 5570224147) (lf 16845873339) (lf 1941613) (lf 85772107743256)) (node (lf 13745439023113) (lf 127008023109831) (lf 13946306041455445753914) (lf 13745439023113)) (node (lf 15503581351) (lf 5839151123) (lf 3227925) (lf 15503581351))) (node (node (lf 11208351879) (lf 1466515) (lf 995415378645057692) (lf 3228003)) (node (lf 15944596496389) (lf 33538661785629) (lf 13503584176538181550126) (lf 138548935098396)) (node (lf 7969822190145161576584) (lf 745551) (lf 139105067180221) (lf 7969822190145161576584)) (node (lf 8560118009301034107016) (lf 117112149942421) (lf 3309861) (lf 8560118009301034107016))) (node (node (lf 2751668233) (lf 828761849185206420) (lf 15638225093) (lf 3457393)) (node (lf 99516339626131) (lf 8523341883) (lf 1007699) (lf 136353669906516)) (node (lf 8117414157133615890572) (lf 14832738501) (lf 141304358985919) (lf 8117414157133615890572)) (node (lf 12685025453) (lf 122610110881991) (lf 3375413) (lf 12685025453)))) (node (node (node (lf 9798992004) (lf 12819226791) (lf 8255152219) (lf 3424585)) (node (lf 88520417992841) (lf 16711622809) (lf 128108608413863) (lf 3539325)) (node (lf 47830433718279) (lf 14295801989) (lf 141303956054201) (lf 47830433718279)) (node (lf 810742502202318980) (lf 16040845519) (lf 3252619) (lf 810742502202318980))) (node (node (lf 13221798021) (lf 3288670225) (lf 68725718556701) (lf 3359063)) (node (lf 12013723795) (lf 9224227824150620029082) (lf 1639378441399271468) (lf 117657945423896)) (node (lf 153933305774088) (lf 126457663250566) (lf 17114816731) (lf 153933305774088)) (node (lf 26940786647049) (lf 14698602707) (lf 3408153) (lf 26940786647049))) (node (node (lf 13356032135) (lf 29140480991253) (lf 8523604059) (lf 3408231)) (node (lf 46730922074117) (lf 103916399665309) (lf 140203773255855) (lf 117659019165736)) (node (lf 6107144219) (lf 1794255) (lf 1153060609606910140) (lf 6107144219)) (node (lf 1433773) (lf 972894631594852500) (lf 3309863) (lf 1433773))) (node (node (lf 84122371432581) (lf 12819308711) (lf 15906414757) (lf 3391859)) (node (lf 99516339658901) (lf 8523341871) (lf 679987) (lf 126458199326806)) (node (lf 88521223381137) (lf 15906480269) (lf 140204578824415) (lf 88521223381137)) (node (lf 15906218149) (lf 118211661586583) (lf 3506485) (lf 15906218149)))) (node (node (node (lf 4630585349) (lf 16040452239) (lf 14832853147) (lf 3162443)) (node (lf 7674638247921714299016) (lf 1116994424494424216) (lf 1071984270166999206) (lf 3441023)) (node (lf 118207768879251) (lf 6912860231) (lf 136904768684216) (lf 118207768879251)) (node (lf 56627600613383) (lf 663629) (lf 3416479) (lf 56627600613383))) (node (node (lf 2617319431) (lf 1466419) (lf 139103053766869) (lf 3490135)) (node (lf 7748434236364146507923) (lf 8389107771) (lf 139104127393965) (lf 138548666662936)) (node (lf 119307280507017) (lf 5436383241) (lf 68727731888189) (lf 119307280507017)) (node (lf 1333091880732491784) (lf 1744981) (lf 3522841) (lf 1333091880732491784))) (node (node (lf 1677795335) (lf 1387137825643986964) (lf 8523604047) (lf 3309933)) (node (lf 46732801187861) (lf 139100905971885) (lf 7449976881) (lf 139649252048936)) (node (lf 119859250954395) (lf 6241787981) (lf 2089087) (lf 119859250954395)) (node (lf 1417261) (lf 1540282755446358086) (lf 3457321) (lf 1417261))) (node (node (lf 684626317392527492) (lf 12013854871) (lf 129757540286628) (lf 3424633)) (node (lf 117110136316053) (lf 4228358193) (lf 2056371) (lf 1884262)) (node (lf 29140078370853) (lf 6375989319) (lf 1153061709118554302) (lf 29140078370853)) (node (lf 8707709976289488437388) (lf 999917878962077846) (lf 3408193) (lf 8707709976289488437388)))) (node (node (node (lf 4630814725) (lf 3288719401) (lf 16846119067) (lf 3342667)) (node (lf 1204243) (lf 3959840795) (lf 15638257833) (lf 83572547584016)) (node (lf 14429642899) (lf 6912794631) (lf 8389615675) (lf 14429642899)) (node (lf 127005338443943) (lf 5839167571) (lf 3383707) (lf 127005338443943))) (node (node (lf 4765048839) (lf 1482931) (lf 121510330736797) (lf 3342685)) (node (lf 46730922074131) (lf 8389107765) (lf 7449927759) (lf 116558702215196)) (node (lf 6789122479188201341064) (lf 180325276237832) (lf 1711436586065559612) (lf 6789122479188201341064)) (node (lf 8560118009301034123428) (lf 1531270608053633044) (lf 3178789) (lf 8560118009301034123428))) (node (node (lf 2751537157) (lf 101716973625493) (lf 139652943790286) (lf 3309935)) (node (lf 83418980840616371454885892) (lf 1135011022429913260) (lf 1657385143260282928) (lf 136351522422836)) (node (lf 10478164998020038606868) (lf 7315628109) (lf 1720444884831944766) (lf 10478164998020038606868)) (node (lf 4094009381) (lf 12617996332616565440534) (lf 3244331) (lf 4094009381))) (node (node (lf 1155085) (lf 101167016493206) (lf 56631493189671) (lf 3539321)) (node (lf 117110136283269) (lf 21475344432) (lf 137454121795762) (lf 136354877866086)) (node (lf 99517413531813) (lf 7449731087) (lf 141304359002361) (lf 99517413531813)) (node (lf 7449485359) (lf 136903762043033) (lf 3522881) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f2383c31b07ad 0x146c2af4709847e 0x1c361cf83d88e17 0x1c3e29d84e70775) (w 0xf72388c4e70abd 0x4b42d6859f0c5e 0x1c5606882548e27 0x18ba38bc45b07e1)) (q (w 0x1c6e30587198d26 0x125a38ec6890d0d 0x12f42ae471f89f6 0x1c8e0c282688e43) (w 0x562392c4fd078e 0x5660b28167054a 0xf64393c7190b59 0xb4074800e8e53))) (q (q (w 0x1532074c3cb079a 0xe7c1de472b8a52 0x1cbe34986908e5b 0xaf4398c0c904a9) (w 0x15fc395473389de 0x1a4434986728e6b 0x1a4c31147378a0e 0x1a242fb462f8c5e)) (q (w 0x1cee29485508e73 0x167e2cf866d09e1 0x17aa336c57f0a21 0x19a431a473d8cf2) (w 0x1a24312473f8ca6 0x1d0e39c85e88e83 0x156a3a2c6790c4d 0x1d261eb874789ce)))) (q (q (q (w 0x153a3a5c5fd05fd 0x1a4c2fa474d8a52 0x1d4629682ae8e9f 0x1d4e35e80f70d7d) (w 0x19f23aac6930cc1 0x18723abc5070b36 0x7341a485e10c82 0x3ac12182648eb3)) (q (w 0xdec1bf87488eb7 0xdfe171827c86f7 0x178e0e685950bc5 0x141c2f486890ce9) (w 0x1d761d483cc8e93 0x9f23afc1a10501 0xb8c17f4761848e 0x3bc07886d88ec7))) (q (q (w 0x11041e646d98ea6 0x10e421f83508ea7 0xa1c14586ca8873 0x1d9e0f281d48ecb) (w 0x17ba3b4c6890bd1 0x1db6315876b8c86 0x7523b7c2d904c9 0x1d3c348477185e2)) (q (w 0x18aa3b9c2ff0e9f 0x15fc28947758c86 0x1de625385548eef 0x1dee2fc86790ced) (w 0x1dfe17f877d8a0a 0x19323c0c7410ce9 0x13f413f47838d26 0x1e1e27783be8f0b))))) (q (q (q (q (w 0x1a422f0c5e10399 0x1a462b084e10eaa 0x1dba3aac7810a05 0x454007476f847e) (w 0x3a23c5c1190f13 0x19e434540e98872 0xd841b284708873 0x1ce434343618736)) (q (w 0x17e23c6c2fb0737 0x145a3c7c5d50cf2 0x13bc12a47918512 0x1e5613584fe8f27) (w 0x17d43cbc22d0601 0xcb41d480e88f33 0x19e431940e9809e 0xf5c3cdc6970c67))) (q (q (w 0x1e7e17682fe8f3b 0x15ea3d0c6790c1d 0x14a42ba47a384de 0x1e9e032869e8f4b) (w 0x177c3d4c6710b19 0x7bc25c47ab800e 0x71a3d6c47108ea 0x1ebe25c81e903de)) (q (w 0x17523d8c2d703a9 0x1ece33285d58cf2 0x1ec23dac42307a1 0x1ea430c47b185a2) (w 0x9f23d4c349000e 0x1ede12384ff0ace 0x14f23dcc30f0f59 0x8fc13347bb8d0e)))) (q (q (q (w 0x1894344860c8f7b 0xb4c16d81d48f7f 0x846108808c85a7 0x2da2c9c5950b25) (w 0x39c00745958486 0x1f0e12284fe8f83 0x75231bc6430c6d 0x14ac27f47c5848a)) (q (w 0x1f2618184748f8f 0x1e8a3e5c51b0a7d 0x1f36288851307ce 0x1d0e12a874305f5) (w 0x144c19683890f45 0x124c24787cd009e 0x1f3629881d48f47 0x14f23e7c39b0a79))) (q (q (w 0x165c3dd47d18956 0x1f4e32186128f77 0x16742db45d98bb2 0x4b23eac12f0b6f) (w 0x32c35e47d7820a 0x1d163a2868a8d7b 0x1f6629f84e70779 0x16642cd868b0c56)) (q (w 0x1a2cdc5eb0bde 0xef22c6c58f0b1a 0x1a2c27785990c4e 0xafc2cd853f04aa) (w 0x17ae14485128b1f 0x4a22c7c0d10b1d 0x1f1413e462b820a 0x2e41e147db834e)))))) (q (q (q (q (q (w 0x1f7e11f82628fbb 0x1f6c12282a909fd 0x176a3f0c1a703aa 0x67c0ea45db8b3a) (w 0x1f8e033833c833f 0x7322f8c59d0be1 0x6243ef47ab8f56 0x1f9e14487bc8fcb)) (q (w 0x9523e4c1750f91 0x344274859b8b36 0x7322c7c58f057e 0x18641a445df8bbe) (w 0xb5416781d48c33 0x1fae1cd85408fd3 0x1a1c1dd84e70a7d 0x199a3f6c5970c4a))) (q (q (w 0x1e1c12b46678cd2 0x1fbe2cb85e90c4a 0x17fc271859d0cd5 0x1fc60f582648b3b) (w 0x18423f9c0d104ad 0x1fd62d986118cd2 0xefa35ec0d10d79 0x2040b347f78f7e)) (q (w 0x1fee14487de8ff3 0x1ff603380630d41 0x11ca3ffc2890e11 0xc0c1df48018966) (w 0x157a402c4751007 0x1d042d7480789d2 0x16242c380069013 0x99401587c08b0f)))) (q (q (q (w 0x8fc14487e90ff6 0x202e33485d68b13 0x1c9c1ed480d8b66 0x204608283dc901f) (w 0x3c05680ab0f6d 0xa243fd82650056 0x69c2c447b7847e 0x204e33c85b08b13)) (q (w 0x205e09488158bf2 0x16c42cc85f90f3d 0x14a42bb4599825e 0x1ce639c86249033) (w 0xfca40dc10d0251 0xbb417d481d8752 0x20861878474903f 0xb82411c8150259))) (q (q (w 0xcb2412c1f3054e 0x13a429f4827809e 0x165c2f4868704aa 0x209c1fd80e88b2f) (w 0x16d43b5825481d3 0x1a1e3fa812c8bd3 0x9f40e885670a65 0x1dae27b84f50fc2)) (q (w 0x1f8612a80b907a1 0x1fd61d6824709fd 0x1004413c28f0a2d 0x20ae20085169053) (w 0x166a416c6930ba5 0x13fa2cdc2cb01ae 0x14f2156c2ad0556 0x209a417c4ab0592))))) (q (q (q (q (w 0x18cc1eb483187fe 0xa9615282de9067 0xb7e29882f10af9 0xc02178c23105f9) (w 0x7ac17048358456 0x1f9c3db82df106f 0x124c248804f0b12 0x1ede0c682668b13)) (q (w 0x175c33485b3025d 0x19c1168839836a 0x1e8e3d186fc9077 0xcf241ec5f90601) (w 0x1ecc0da45d98bb2 0x1a8c1cc806509c6 0x11cc25381e9012e 0x9401481d5005e))) (q (q (w 0xe343d682df0622 0xcb41a583890706 0x69c415851707fe 0x123c0278191051e) (w 0x8b42bf84930922 0x4b216fc7a30dfa 0x175e2eb86690b66 0x1ac41168067036a)) (q (w 0x1bb4086819105be 0x1ece16f86b1064e 0x1dac28783f30659 0x13c2be84f50a5e) (w 0x1bf42bf84930922 0x1bb23b5c7b30f46 0x20fe16f86b1021a 0xf9c1f687950a2d)))) (q (q (q (w 0x123c3b58565107e 0x1e8c37e81050922 0x4341f186ec87cf 0x9bc13a851709fe) (w 0x124424783e70ace 0x1e8c37e82df0d62 0x1b0c07486e284eb 0x1b6c074c0c901a2)) (q (w 0x16c409480b90b12 0x15b417f85f90cf2 0x1ac4116857f05c6 0x1ecc3d186fd05be) (w 0x205c18043e384ea 0x1bec15f80e907cf 0xb7c358822d0afe 0x9d43d987a30dfa))) (q (q (w 0x145c1f5832c81d3 0x3a436d82890ffe 0x1ecc247804f07c6 0x9d61d483ce81d3) (w 0x166a16fc2c50601 0x68c36843e3885e 0x157a074c0e907db 0x14fa248c45505da)) (q (w 0x35c217872d0e8a 0xfec28b45658596 0x166e03388388b13 0x120a2d8c0670369) (w 0x1e561ed876b89d6 0x32c3d1c42f0e59 0x205e25e855a8f67 0x1d6241cc42f0779))))))) (q (q (q (q (q (q (w 0xbd20a6c14d029e 0x12620a7c1cf03a2 0x210624e883f88ca 0x210e00580090245) (w 0xd02422c4cb03a9 0xa8417048478f7e 0x47c1d883f49093 0x213608f800e9097)) (q (w 0x144a32ac6430ca9 0x1cfc1ed484f893a 0x195430948518912 0x1a243274655890e) (w 0x134027827e90a7 0x2ac015800e90ab 0x215e11f82650fbe 0x121a42cc38b09a5))) (q (q (w 0x119424b485b89d6 0x217e33c866490bb 0x51a430c66109c1 0x18bc1ed48638086) (w 0x18be1cf831b0e5a 0x3cc0a4802304cd 0x219e272848290cb 0x1892329c6690ca5)) (q (w 0x1932334c48710a6 0x11b41e7464d905a 0x214e189849a905b 0x21a60a380210285) (w 0x20da435c49d0a2d 0x20de13382650542 0xd04271885f0c1d 0x19da307c0650732)))) (q (q (q (w 0x10e6281853f0872 0xf64436c7190ce5 0x21c61cf886f8a06 0x1e0628187810779) (w 0x1d9a439c4a708ed 0x1d5c30947678412 0x1d5441c4613867e 0x21d643685028eaf)) (q (w 0x126a43bc0f7079d 0x13ec131487988ca 0x21de1d4887690f7 0xd022c9c593000d) (w 0x6a413f487d80ca 0x220618d848890ff 0x57a17ac2a105e9 0x18c42dc83d702d2))) (q (q (w 0x189431386890cf2 0x5a6179877082bf 0x15dc2dcc21304f5 0x9fa312c52905e6) (w 0x189e11f8709041e 0xbf43b8c74f0ac1 0x19cc2814883897a 0x1c2431382f4910b)) (q (w 0x1fc63f8826685eb 0x220a33bc85f0ced 0x1fdc19e485f845a 0x220e17182808fef) (w 0x12f426e48878322 0x1ce639c82fc9113 0xbf22ffc6010bfd 0x5a4384488b85da))))) (q (q (q (q (w 0x12443cd83d8911b 0x8d23cdc51b08aa 0xbd4132488f83ca 0x18943d842f5847e) (w 0x240814891847e 0x19e43284893801a 0x19e61cc869e8ca3 0x20ca44ac0d71071)) (q (w 0x16f2419c69708aa 0x146c2ae45bd8c02 0x226628d8490912f 0x1dca44dc2ed0efd) (w 0x1c2a44ec89905da 0x11c108470b88aa 0x20962a388248423 0xdea43bc3fd10ed))) (q (q (w 0x8bc307437b88a2 0x16462c880068c1f 0x2a2003c58b000d 0x17740e640a98b46) (w 0x8f62f2823c839b 0xd222c5c6170691 0x18741a445a38c36 0xd2630f83488bbb)) (q (w 0x118a1c0c6210701 0x192c23145e58c8e 0x186e32484628c2f 0x13c2231c64508c5) (w 0x1a1429344f18cde 0xe0634983808a4f 0x16d2278c68909e1 0x190c05445b58c86)))) (q (q (q (w 0x16ee30085ba8153 0x162a300c6810cb5 0x1a04231458b8d02 0x170634185c088c7) (w 0x732003c683000d 0x19c42d341cd8d06 0x170e33885c28b4f 0x18122e6c6710b99)) (q (w 0x19c42f246058ce2 0x171632e85c48bcb 0x16822d1c65d0b45 0x190430345a18c82) (w 0x164632085908c0f 0x17222eec6410bb9 0x17cc2e845c98be6 0x16ae2f985aa8ba3))) (q (q (w 0x15022f9c7db0501 0x108c27c861d90e6 0xc0230fc3d3079e 0xafc36346218efa) (w 0x8e43d54641857a 0x9540bc86438476 0x68c24c464584b2 0x22540af862e8c8f)) (q (w 0xc6c1cf80d70596 0x7cc2a8415f885e 0x19260b4827c8c5f 0x192e283877b05f5) (w 0xaf4310465b85da 0x19be15e865a8cbb 0x19c6229844d0bb9 0x3a340c2310efd)))))) (q (q (q (q (q (w 0x19dc27146838342 0x98a33bc3990a06 0xe843d446858056 0x20241e146898746) (w 0x176c0db4693825e 0x1d043c382548d8f 0x65c3d547db8ed2 0x14a42bc47ab832a)) (q (w 0x21ce25d84dc9013 0x4ba44ac4f507e9 0x11242ba489f818e 0x195c25748a18976) (w 0x202c33d46578bba 0x41c094450d8a1a 0x5d413448a3817e 0x229e1b68550914b))) (q (q (w 0x15441b6843706a1 0x1642454c5290e9a 0x42c09648ab8176 0x19c09648ad80aa) (w 0x1ed605c87b4915f 0x2132458c51f0a7d 0x7fc2b0484d8242 0x8fc13448b383fa)) (q (w 0x22c615b88b0916b 0x4ba45bc03d090d 0x22da45cc05b019e 0x16dc33f48b78076) (w 0x22f6284812d1177 0x22fe13484f70aa1 0x230617385230abd 0xf42461c8bb0a15)))) (q (q (q (w 0xad40ae48c58752 0x2326033833e918f 0x3a465c2e705f5 0xb9417d48cd805e) (w 0x2e413448cf856e 0x234e00d81b291a3 0x29e05f80a70779 0x6da46ac0ff001d)) (q (w 0x19f2406c12f101a 0x11241fb48d78fa6 0xba417f48d98626 0x148e291855c91b7) (w 0x237628486530cf5 0xfe246fc1910505 0x232a470c57d04f2 0x8942f048cb856e))) (q (q (w 0x1e3c0da48e3843a 0xea41fc478f85fe 0x239e1d083ba91cb 0x23a640985f905f5) (w 0xbfa475c815025d 0x202c0db47718ee2 0x23be18983f691db 0x16323c6c78d0f95)) (q (w 0x1f2e45688a31172 0x6d2456c3030679 0x1f3c17d41938326 0xea41fd83cc8f9f) (w 0x23c62bf874c9173 0x64440987d704fd 0x23ce17f878f0bf2 0xfe23c7c1910f1d))))) (q (q (q (q (w 0xc0247ac1050626 0x1fae16184ab0fd6 0x99246ac0eb11a9 0x85426846858d0a) (w 0x229e45388f091ef 0x3a47cc4150a65 0x146c2ad48fb8762 0x23fe043816691fb)) (q (w 0x1dc2480c0cb0d81 0xe1c269490385da 0x88611088da920b 0xfc2468c2b111a1) (w 0x139c21c48db88b2 0x12540748496920f 0x14f2485c5571213 0x2c41da490d857e))) (q (q (w 0x24460828280921f 0x1e02489c0ef04c9 0x1a6c2b04781873e 0x245e022832e922b) (w 0x51248cc4a708f1 0xf6248dc27f0086 0x4741f9491d89ce 0x248638c8706923f)) (q (w 0x248e08e878507e9 0xfcc492c389065d 0x12fc18b8482924f 0x24ae25e85609253) (w 0x24b60a180410291 0x2452497c46f07a1 0x245638384bd0c6e 0x24c624e846508e1)))) (q (q (q (w 0x1eda2dcc2150b71 0xea41fa493381fe 0x24de0d48840926b 0x6aa49cc38f09a1) (w 0x86c26e493b8096 0xc541bd8380927b 0xdee39787190986 0x1f321c0c73f0905)) (q (w 0x5a42bd85790b72 0x24fe07c87b68e7f 0x1e5638c87830f29 0x1f924a0c60b067d) (w 0x48449a47e585aa 0x1f0607c87c09287 0x251628d87370ab9 0x104e20684130779))) (q (q (w 0x225e25d82e3112d 0xf324a3c46509fd 0x4a24a4c3cb005a 0x235c19e494b8192) (w 0x253606b825491af 0x154a4a7c1ef031d 0x170c0bd49518882 0x255646e848292a7)) (q (w 0xe261f9838907e9 0x20224abc3fb07e5 0xd9c1e749598afe 0x116c4ab4367879a) (w 0x257611582fe92b7 0x14424afc4bb0905 0x1341f94961893a 0xea41fd896387e2)))))))) (q (q (q (q (q (q (q (w 0x15d447b857892cb 0x259e15e825491ef 0xea41fe80f10ea5 0x25ae253895092d3) (w 0x11d24b6c1f50971 0x235c281496f88ca 0x1f4616187d091af 0x25c6118839909c1)) (q (w 0x258a4b9c1f30971 0x1e842fc4963875e 0x25de11684e092eb 0x1d7607b83fd0eb9) (w 0xfca4bcc1910369 0x91c13f497b875e 0x25fe15e82fa92fb 0xbf248dc1191235))) (q (q (w 0x1d8c1414981845a 0x261622a83d69307 0x9fa4c3c57f0a29 0x3dc13349898346) (w 0x10c02289229317 0x26361a6845e9247 0x12424c7c30f0f15 0x8b431049918e5e)) (q (w 0x26424cac2bf1327 0x108c2a949918a36 0x6140718266932f 0x237646e84869333) (w 0x63a4cdc5cd0335 0x54c05b41ed83da 0x6143de41538766 0xafc17d43b3850a)))) (q (q (q (w 0xfcc19588fa933b 0x90413148fb87ee 0x10341a4499f830a 0xbc0c749a186be) (w 0x121c10181989347 0x119432349a58906 0xa2407e8266934f 0x3642c949a9847e)) (q (w 0x3ac2ca49ab818a 0x5a440c49ad875a 0x7cc15081d4935f 0x9524d8c5510a9a) (w 0xebc46d46438c86 0x26ce25a847691b7 0x13424d3c49f134d 0x1c424dac2170722))) (q (q (w 0xbb443a83d90e6e 0x230c094473788aa 0x230e474812890eb 0x23a601084a3038d) (w 0x4ba4dbc2c50c95 0x1cda45dc5071176 0x11241ec4737821a 0x15f4224886e9373)) (q (w 0x21760d3885c90df 0xf624ddc10510e9 0x18409747478e8e 0x26fe2518512937b) (w 0x145a4e0c1891001 0xda418849c38946 0x271e2248816938b 0x272624b838b0659))))) (q (q (q (q (w 0xc4c4d349cb8c8e 0x273e1468516939b 0x26fa4e8c2ed0ac1 0x43409649bf851a) (w 0x1d263a4825293a7 0x25b24eac28d0a25 0xea44ab436f86de 0x256e1d4895a92af)) (q (w 0x229a4b6c2911331 0x8a43f548a78a52 0xdee228837a8fd7 0x1ee03d800900f9) (w 0x229a03ec24312d9 0xe541bd48a78afe 0x22ae06388aa86f7 0x155445f84f5125d))) (q (q (w 0x3f416c84410aa2 0x1e9e03387a6917f 0xf6a497c76d04b1 0x25b618d83a70212) (w 0x1c3609487270e19 0x13fa393c31b0905 0xa4448949998a52 0x1b40d081c29227)) (q (w 0x276618d83da93af 0x131a4edc3af07f1 0x169406d49dd8406 0x7640be49df8b0e) (w 0x278e1b7803093c3 0x126a4f2c56309fd 0x15fc3d24845908a 0xf0c183868893cf)))) (q (q (q (w 0x1a2629c84a9077a 0xfda391c23f0e45 0x156a4f4c04b009e 0xf624f5c5210896) (w 0x1c524f6c10d089a 0x128c4e747158472 0x27c618f848693df 0x9fa045c08b02d9)) (q (w 0x127c24b416d8e3e 0x171a4f9c4650346 0x6624fac17b0b22 0xf8a0ccc5df0b9a) (w 0x59a1f1c56509d2 0x189a0fac1f503e6 0x47440e4565850e 0x162c31d8432903b))) (q (q (w 0x95400d89f48867 0x62c23c49f584a6 0xc744d5861693ef 0x43438649f98636) (w 0x73c0e982dc8e1b 0x27f6085858c93f7 0x277a4ffc2850fbd 0x6743e24a018142)) (q (w 0x1eda3e2c2810c92 0x15f2501c0f3050e 0xaf44a64a0582d2 0x281e18287a8929b) (w 0x282622a810d07b1 0x1862505c0450659 0x47413f45e58bca 0x51c0558148941b)))))) (q (q (q (q (q (w 0x284628d8720941f 0x4aa286c50d036d 0x23bc2444a1381a2 0x2856255875891df) (w 0x1936244864d0b61 0x9f250bc4ed0e4d 0xce249dc27b1276 0x164c4d04a198636)) (q (w 0xa0c18988109343 0x268c23848118936 0xe9c27849a388e6 0x12e025886289e3) (w 0xfca431c5ff0f3d 0x6b411a4a1b8f0a 0x1474212853a943b 0x288615f8620943f))) (q (q (w 0x274a511c2b10601 0x4343894a2580ce 0x28a63c283f8944f 0x502515c067036d) (w 0x244248bc3f5122e 0x13c197491185c6 0x28b62608758809f 0x14f2517c2510601)) (q (w 0x16442e74a318a36 0x3443ed4a33934a 0x28de4758300946b 0x1c9a3cec79d102d) (w 0x1e7434b84eb0ca2 0x194618d84bd102e 0x94a024c049065d 0x1eac243479d8472)))) (q (q (q (w 0x148e17385229473 0x28aa51dc22d1135 0x19c0954a3d83be 0x4bc02d8590947f) (w 0x290e16186209483 0x2916084810f0b25 0xcb2523c4c50bbd 0x146c40b4a49809a)) (q (w 0x293611482f89497 0x293e27081dd09b5 0x138a528c2230eb1 0xb8c17d4a5386ae) (w 0xbac17385e094ab 0x2966433872094af 0x264628289910ce5 0x296e14081910911))) (q (q (w 0xbe252ec22d0369 0x13942424a5f8efa 0x298e25e881714c3 0x94c0d8823711bd) (w 0x29962ff879691bf 0x1632533c0f50289 0x43c0954a6981b2 0xdd42704a6b80aa)) (q (w 0xb0452b4a6d86fa 0xf45004a6f8c42 0x1c641cf887107ae 0x21d2538c5090ce6) (w 0x10344734a73821a 0x168c31e843491cf 0x29de28e843894eb 0x7ec0cd4a79884a))))) (q (q (q (q (w 0x6ca53dc1b3036e 0x72c11e4a7d807e 0x147c29e41cb82fa 0x2a060e4819a94ff) (w 0x29ec4f0817d036a 0x16442e585c71507 0x16dc5124a85800e 0x6d2543c5090cfe)) (q (w 0x4aa4f0c1b313c2 0xe7c1df83db0666 0x138a545c10d1513 0x2a1c3684a8d8462) (w 0x238c537877e951f 0x12042b04a6f9182 0x2a4e0d488109523 0x2a0a54ac2871119))) (q (q (w 0x162c30c85bf0b9a 0x7c11681b6952f 0x17445414a99802e 0x3bc143876e8ba3) (w 0x185c2df85d09537 0x103c54b446388c6 0x2a1405284630b3e 0x1746143827e88c7)) (q (w 0x1ea230bc2b714fd 0x19ca53fc307062a 0x24861cf85091242 0xe7c183831508c5) (w 0x142433f85db0ce6 0x2484199803d06b6 0x1424339871907ae 0xef41df8871073e)))) (q (q (q (w 0xe7c28486750e82 0x2486143826488c7 0xc8619081950eb1 0x24aa54bc99b0bbd) (w 0x1262443ca63110e 0x10b43d44a638352 0x234a06ac0d5084e 0x6c0db48d38026)) (q (w 0xbb45484a9d8026 0x8942ef85cd14f6 0x6c54e81b3043a 0x1742548c03d0026) (w 0x8b454e45d1847e 0x19fc2ed8a71153f 0xc5406a4a718a12 0xf5c01e80a114e2))) (q (q (w 0xe7c28486730e32 0xc6c53d4a7190e2 0x5dc15d82589543 0x6c410185de9547) (w 0xbe42b082510576 0x16342c888e305da 0x29ba552c0d9018a 0xf45488a010b22)) (q (w 0x2a3c23188c10142 0xf5c397867f0bb6 0xe7c28486730e32 0x76c12c4a6f90e2) (w 0x22cc2ef4a9182ee 0x14841a448b39522 0x2a462b0855f06f2 0x177c0bb8333036d))))))) (q (q (q (q (q (q (w 0x23044598a9105de 0x22ce0ee81b685df 0x19fc2f885db05dd 0xef41df835b0e5e) (w 0x164c2c686750e82 0x19cc38c83d7007a 0x444438839f0a12 0x205c53d42ef90e2)) (q (w 0x76c0fd85df0b9a 0x6dc0d984e90472 0x5e400b825704b2 0x17c42ed83bf05de) (w 0xf433a87410cfe 0x21c41cf871907ae 0x76e28486730e5e 0x2a92177c4c50ac1))) (q (q (w 0x19fc2ed85ff1182 0x1c641eb803d0e5e 0x21c41cf85090ce6 0x2a120edca6f03b6) (w 0xccc5504817803a 0xc842e68a7a94df 0xbe2190c1b30bbe 0x177c4718a8585d2)) (q (w 0x103c2cf82390496 0x164418d8a7f0c36 0xd6c1cf81790b1a 0x172c537424b807a) (w 0x22a548c03d000e 0xc842d083470822 0x7ec471822b05ee 0x2a4400b81b3036e)))) (q (q (q (w 0x92c12b82590472 0x17fc01e835b1546 0x19fc2f885bd0bb6 0x19d43a083bd077e) (w 0x1424339871907ae 0x162a045c871073e 0xd6c21a863b062a 0xc5418d85e48497)) (q (w 0xd6c12585370b3e 0x21c4088808a8497 0x27e42cf408b88c6 0xc56127839f081e) (w 0x167c159840f0a4d 0x87c2ef432184a6 0x109430c421f844e 0xae43ce42278856))) (q (q (w 0xb9417485de881f 0xc6c19988168823 0xd5c0d7834088c7 0xc54208843505f2) (w 0x18fc06b817704a2 0x66a0d7c3b91356 0x238c0d882f905d2 0x6bc1908239049a)) (q (w 0x27e418d89ab073e 0x17c42ed85ff0ce6 0x140c33e87d30cfe 0x1c2e585910b1a) (w 0x6be050803d01b2 0xd241b9837912ed 0x6bc15f8a790856 0x26ac281867b0cce))))) (q (q (q (q (w 0x238c17c41af807a 0x167c53f84110a4a 0x29bc0bb824f04a2 0x16341cf89f9060a) (w 0x36400385cb0b22 0x6bc1dd803d0142 0x176c2ff8673073e 0x140c33a87410cfe)) (q (w 0x140c339871907ae 0x22c0ed8871073e 0x118c53883ba800f 0x22c0508a8f073e) (w 0x19d43a0867f0bb6 0x19cc38c83d7007a 0x1c438839f0a06 0xd541ae84e2800f))) (q (q (w 0xc1418e8a7e807b 0xf6c08989aa8117 0xe7c182808b0692 0x114c226808b818a) (w 0xf6c01c8a7c835f 0xd244d581db8226 0x9361cf8453089a 0x104c1ad865d14e9)) (q (w 0x8b453683bd077e 0x29d41af8a52849f 0x11340d783bb062b 0xc8606b8a6d073e) (w 0xc52013c02703d9 0x93a0f6ca6d081a 0x1c1cf822d0642 0x19cc38c86750e82)))) (q (q (q (w 0x93e284867b0cce 0xcfa18ac11307b5 0xb1c12c432180b2 0x29b41a442c782ee) (w 0x2a8c3228593043a 0x95411d825902f2 0x164471819286e7 0x25da0c9c5dd0eb2)) (q (w 0xdcc0c9837506fa 0xafc55182550472 0xdce22983488327 0xdd41ed8035067d) (w 0x10ac0c9437986ee 0x17c42ed83bd0826 0x1d0433d86670cfe 0x64e1cf85090cea))) (q (q (w 0x6ba126c42b0499 0x6be28486730e32 0xdf6003824f0326 0xcf21b9c9ab06e5) (w 0x264a231c31d00b2 0xdf41dd824d04a2 0x19fc2ed80070326 0x1d0412786730e32)) (q (w 0x64e1cf85090cea 0xf6c4ec83331505 0x2962c980a5049b 0x168c31e815d0869) (w 0x6411e829f053a 0x171c2e780a50006 0x176c38c85dd0692 0xd6c209867f0b76)))))) (q (q (q (q (q (w 0x19d43a083bd077e 0xe229839f0a12 0xc820aec5c70395 0x5742ee837706ea) (w 0xc002800103b6 0xef41df841306b6 0x19f42ed87410fa6 0xe7c284867f0cea)) (q (w 0x46400740038e32 0x64c001800682bb 0x4440544003910a 0x53446340a98296) (w 0x6dc0ca822511c6 0x5c00c8a7b0366 0x173c0548593003e 0xd6c2ee834914ea))) (q (q (w 0x16ec2ed867d08a6 0x1c20980030cfe 0x19d43a083bd077e 0xc52001c39f0a12) (w 0x181c2e34019863a 0x278401d83da8153 0x171c18e814b80b2 0x53600083790bba)) (q (w 0x104c1de835b0006 0x1f4c33a8741077e 0x176c33987190cfa 0x1c0c985090cfe) (w 0x118c06a4003873e 0x3561dc8a750186 0x8b406a842d03d9 0x103433e87d308a6)))) (q (q (q (w 0x356284867b0cce 0x1134229814d0f51 0x171c2e7824c8397 0x72c338814d0142) (w 0xf40edc44d003a 0x19fc2ed803d845a 0x19f43e986730e32 0x3541dd867b0cce)) (q (w 0xe7c28486750e82 0xe0018193000e 0x138a06ac4b3031d 0x7840be423d845a) (w 0x17141bb814a849b 0x36c2d285a90b16 0x1638c80050002 0x16ac4ec80a101b5))) (q (q (w 0x76a06dc01d0692 0xb141dd854106ba 0x64c003839f085e 0x1c743a0867f0bb6) (w 0x1f4c33987190cea 0x52e0d685090cfa 0x1a0edc23f1241 0x19fc2ed8193007a)) (q (w 0x19f43e986730e32 0x1d041dd867b0cce 0xe7c0d685090cea 0x6c423f861a807b) (w 0x14dc471817d0b3e 0x170c4c982b70586 0xf6c1bb82270bba 0xe7c4ef8a010146))))) (q (q (q (q (w 0x19fc2ed8a870326 0x103428486730e32 0x2a7c21581ad000e 0xf4206842b000a) (w 0x2a1c0c98007073e 0x1424339867f0bb6 0xf6a002c14b035a 0x173c08880a50496)) (q (w 0x19c40e583490b8e 0x264c38c814d08a6 0x19fc2ed86730326 0x104c1df867d0fa6) (w 0xef421587a3000e 0x19d43a0839f000a 0xefa003c1ad0a12 0x19d43a080051532))) (q (q (w 0xe7c284867f0bb6 0xe0d68003000e 0x99a002c5b91409 0x1b0c11f828701de) (w 0x1aa2003c6b10db6 0x187201ec003151e 0x2e43c040a38606 0x52e45b89a4814b)) (q (w 0xf6a0a6c2bf0a81 0x291409685930072 0x94a01cc39f017e 0xa1401e419389d2) (w 0x127c4b7403d850e 0xacc15d85e08397 0x1ac406886da8497 0x9460c9853e849f)))) (q (q (q (w 0x36c1ed89cd0db9 0x642c680c30142 0xc1400e839f0c32 0xeca061c453089a) (w 0x14a400240a5814a 0x29400186d0800b 0x1a9c06b86aa814b 0x93c3c040db8d7a)) (q (w 0xc06186ca853b 0x1e04052829d024a 0x1d041dd86730e32 0x6bc1cf85030cea) (w 0x1e0433a87410776 0x1ec2052c39f0a06 0x1c8c3f88005800a 0x6144ff40c3847e))) (q (q (w 0xa7615b864a835f 0xe20e5c1850395 0x19fc33985b70e32 0xd245398509019e) (w 0x294206842b08a6 0x2e453940398d62 0x1ac401c86fb0186 0xc368803d0892)) (q (w 0x60c3c5888c8073 0xb5c00240c382fe 0x1c21786fb13fe 0x1b4401c81250186) (w 0x8fc05284490006 0xbcc4d84005807a 0x1b6a01cc579000f 0x4643af4005800a))))))))) (q (q (q (q (q (q (q (q (w 0x384076800e807b 0xa7e4d386f68187 0x44c1ed8313064a 0xc368839f1356) (w 0x7c00c858c8587 0xefc12a82590476 0xe7c11383490586 0x17c415f842b081a)) (q (w 0x1c6433a87410cfe 0x1405285030ce6 0x114c53a42c388a6 0xe7c1df835b081a) (w 0xc5628486750e82 0x16dc18a810d1295 0x1ac412785090cfe 0xb0c0028249014a))) (q (q (w 0x1a8c11881ec862b 0x19ec33386c302de 0x29418a82c30a06 0x21416d8166862b) (w 0x8c425d86a3140a 0x2e418a81ed09b6 0x19ec3a08667077e 0x108c1cf85030cea)) (q (w 0xd6c1ab835f0a52 0x1034224845314ea 0xb0c37d86c3014a 0x764174875883db) (w 0x964310864b0472 0x140c33f85f1129a 0x7b421682bd01ae 0x14052840d08a6)))) (q (q (q (w 0xe3c22e40058dfa 0x1f12052c8091032 0xecc36d41ed82d2 0xc563d885508587) (w 0xa7a190c7c10d4d 0xc4c00186d10636 0x1424339871907ae 0x160028003873e)) (q (w 0x1214fc0410379 0xabc0ea400588aa 0xd763d887de8667 0x27ca1bac307140d) (w 0xbe21bbc9a710b2 0x296a1bcc55d09ae 0x131426e437d85c6 0x3642c682268827))) (q (q (w 0xefc1dd8435818a 0xe002800288bb 0x156a002c3570671 0x12621abc72f08aa) (w 0x125a231c4a11392 0x1ad223fc49910b2 0x270a292c6c50196 0x278c23c4527880a)) (q (w 0x156e10a88588a6f 0x29d22d0c10d0f35 0xc37c45a386b6 0x16ae42181028b53) (w 0x1fa40c1878b0c4d 0x8fc07789130fce 0x82414f81228b7b 0x8fc3f4819d04f6))))) (q (q (q (q (w 0x6bc07383d504c2 0x1716341827e853f 0xecc07380f9053e 0xa7e2d4823f0b7a) (w 0x2ac08c80f3001d 0xedc1d980ab0b56 0x20da1d9c29f07aa 0x149a2d5c2650f62)) (q (w 0x16f61ea83b701c6 0x79c2de88e90b89 0x16ac13082a103aa 0x6bc11f87ff0c4e) (w 0x1b6c2d4829f0766 0xa7e2bf873a84c3 0x128438f855b0c8d 0xece13f84fb0502))) (q (q (w 0x20022adc8331131 0xa1436f45ab8302 0x9860018261051a 0x7522dec4b303a9) (w 0x1ec44cf887b1002 0x81e0e181c7040e 0x11d423983690971 0x81e0c282068b8b)) (q (w 0x11d4239802d1389 0x186e2548a148bcb 0xcfa30ec2d504d1 0x1dd4545463b8c22) (w 0x179c2f787190b6a 0x16dc094463d84aa 0x13a431e463f8d1e 0x34415f863f121a)))) (q (q (q (w 0x88c209463d84c2 0x18fe18983d68827 0x2462341c1a30765 0xdc42846ab8606) (w 0xcf41ca84d508ba 0x243429f83b90672 0x1c743a0831b057e 0x276431a86110c62)) (q (w 0x1684382445d873e 0x1cf433245a18e06 0x16d43ba8a888d7b 0x17be2f385ef0e32) (w 0x1194231c1a308c5 0x1b764d3804d0d97 0x129c1df87451219 0x1c8e23a84730606))) (q (q (w 0x543ed85af0255 0x7c3ed473b803e 0x19a60c886688e7b 0x2624140856b0e3d) (w 0x1c740a6471f8346 0x1d7e42a800e8e8b 0x1c8a38fc4a10e3d 0x121c272846108ba)) (q (w 0x70c31a81910ca6 0x1bdc0c3831b13b2 0x46408a86cb001e 0x9841cf83d5026e) (w 0x41425189cf051a 0x171c338870c8e47 0x12ac12c873b02f6 0x163c31e85ef0856)))))) (q (q (q (q (q (w 0x414391824f0d62 0x98415f8249035a 0xe7c2ad45ef8b0a 0x1bf434186f70636) (w 0xdc243463d851a 0x184432984e5067a 0x64089863508ba 0xce201bc31b073e)) (q (w 0x114c1ca83d70e36 0xee401b85930692 0xc6c1cf842b084a 0xdca22ec0d9018a) (w 0xdc3068339072e 0x117418d82bf0fda 0x129c3a24037889a 0xc0c04584790c62))) (q (q (w 0x1174229844d006e 0x1fb4355814c806f 0xdc1eb86310e3a 0x98415f839f08ba) (w 0xde18d81ed0302 0x12d40fa813d0f5d 0x9fc33483be8117 0x11e427d84610606)) (q (w 0x4f40b1437388e6 0x22c22287af082e 0xdcc1b784b503e6 0xdc0af86c30186) (w 0xe7c1db89d70636 0x149c0f6818104c2 0x17bc31e871f0dee 0x273c14683d5076e)))) (q (q (q (w 0xde37d85850946 0x12f418d87951281 0x10ac21287588117 0x1c1c2728380827b) (w 0x10420f6c6510636 0x1634208437392a6 0x18c1188a368703 0x149e08a827e88bb)) (q (w 0xde2d48037137d 0xa022f7c42f0d4d 0xdde4f98377042a 0x18f63c1872f110d) (w 0x19a62a984b106a1 0x95412b82bb02f5 0xefc2d183bc84af 0x1aae176892a8b47))) (q (q (w 0x12cc21d81690149 0x1c32052c74d0aa2 0x115437e470d88aa 0x1c6e2d480370afe) (w 0x1bdc34181190d95 0xe7c1ea82ed122a 0x1ac2341c28d0dfa 0x924341824f0e1a)) (q (w 0xdc2bf86fd04c2 0x29d201bc71b0b52 0xce41dd8261872e 0x7b21ddc6230c16) (w 0x26fc2d441ed897a 0x13b412b4037806e 0x16a6169855084af 0x1bda311c1751009))))) (q (q (q (q (w 0x13b42414683909e 0x15dc1c788088d97 0x644420470d8a52 0x202c1eb81b30626) (w 0x6ce2f385ed0e32 0x19122f6c2130501 0x17c412c471b858e 0x1cee2db8a3e8e47)) (q (w 0x35623880d508e9 0x2172238c4cb092d 0x67c2384745841a 0x1d3c403419f83aa) (w 0x268c0f5847288e3 0x268c0f2847283d7 0x1444147840483cb 0x8e451c45118a26))) (q (q (w 0x12423c0c4ed0476 0xa3c28a479b8a32 0x1ebe26589ae8f3b 0x8d23e2c4d11031) (w 0x25604e80950416 0x16f2030c0611019 0x14a4052420b8a5a 0x12c4221854c814b)) (q (w 0x20061ac86568b7b 0x4b2402c97709ba 0x1274288480780aa 0x2032288c3d5076e) (w 0x82c2aa47c98f92 0x6d2105c2d30aa2 0x1914404c059032e 0x82c2a881f90562)))) (q (q (q (w 0x1d04551872d0846 0x18e431885db0be2 0x23c4259816883f3 0x854396c2d30417) (w 0xf5c22489e712b2 0x14a437b831b03f2 0x1e020fcc22d073e 0x194c551894d060e)) (q (w 0x18c431a85f10fb6 0x26c23c0c2bd0c72 0x8541a5834f088e 0x11244f3895911ee) (w 0x1bdc18d878107ae 0x14a41cf83b70d86 0x1f1638687c48f03 0x1e0216ec2a105b9))) (q (q (w 0xb4c05241f983f2 0xdd41dd40a585e6 0x65c25384df072a 0x102c21d84890a9a) (w 0x1c3440c83510976 0x194c33385bd014a 0xe7c1ea86350e32 0xc6c11685290a6a)) (q (w 0x23dc267872c814b 0x1c1c22489e712b2 0x14a41cf86f7014a 0x1b0c0fc80c501ae) (w 0x144437e81f901ae 0x2a8c40240a58da2 0x18b431485f10cce 0x11540f641f9845a))))))) (q (q (q (q (q (q (w 0x29428884df8dee 0x12dc2aa40a5873e 0x28da288c2d303aa 0x6442d8454d80ce) (w 0xc4c2ed88410c53 0x19c1df87f70c5a 0x1e062bf86fc8e5b 0x8b403387c90e59)) (q (w 0x168a396c465093a 0x1d04397837b13d6 0x168e1cf86630cc2 0xefc02986c70c59) (w 0x2141818175013a 0x11cc4d181e502de 0xe4c25386a31262 0x168c4bb84dd12e2))) (q (q (w 0x8b429a839f02b6 0x1d620f2c465093a 0xdec551830513d6 0xbac2f887db0e5e) (w 0x19ac331866105ce 0x168e11684e10d22 0x11d40ba81b304b1 0x119424e8303066e)) (q (w 0x7e434a89ea8367 0xe540d983bf0fb6 0x6ce1cf85350b46 0x5d426e86bd04b1) (w 0xc0c4988475094e 0x114422581f9077e 0x79436182bd0366 0x119424e822d0a6a)))) (q (q (q (w 0x188c0d841b3873e 0x18e431885db0e82 0x125c1898191130a 0x1ac40d984bb092a) (w 0x8b424e84650e5a 0xe7c26f839f0f02 0x130c43041b38f02 0x268a0f2c39506f6)) (q (w 0xe5c253865703ae 0x7e6116897709ba 0x7e4330872f13a1 0x7e611681e50a6a) (w 0xeec0da805906e9 0xf5c31c87190bb6 0x125424b83130322 0x14d41cf81f90976))) (q (q (w 0x8b40f280c501ae 0x25e442041f988ca 0xf5c4bb8313066a 0x1a642ed86330cce) (w 0x8b44f5869d0d2e 0x18dc34d849086f7 0x12ec24a831307ae 0x11940fc852106f6)) (q (w 0xe7c0f686f7093a 0x2943c081b308aa 0x35618180d4814b 0x1b420d9c2230495) (w 0x2172052c6db014a 0x266c20841f98996 0x12fc516437b85d2 0x11460bb82528777))))) (q (q (q (q (w 0x1d0a261c0ed0ff1 0x10741da447188e2 0x1f0c15780b5816a 0x1640da441d848a) (w 0x188e22c89da8b47 0x280a31bc3fd1039 0xa2c01e4691847e 0x1a561d289ec807b)) (q (w 0x1bf234cc28d0e3d 0x294144849d0eee 0x24ec448820a8d37 0x8fc144857f0c4a) (w 0x29634d80a50dfa 0x12ec38c863f0929 0xbb417f87710bea 0x1274232822d08aa))) (q (q (w 0x82e1cf84df073e 0x137e1cb805f0f51 0x1b42312c80109c1 0xde01b80a50416) (w 0xa0a052c063025d 0x6444c1420b89ee 0xce426f833c8c7f 0xde01b86f889bf)) (q (w 0x502238c47105f5 0x1324485469b80de 0x1aea35ec465093a 0x137a363c6a90196) (w 0x13143b844df86ea 0x1c7e5308720898b 0x1cb611482230bc5 0x9f201bc003006d)))) (q (q (q (w 0x9140cf478189f6 0x5a413d84fb0f53 0x43439447c98346 0x1ca409447f79036) (w 0x295c26285e08e53 0xe9c0848728898b 0xacc15d84c48e53 0xc4c45644c58366)) (q (w 0x184442084750ff3 0x20342d9819102ea 0x1274232812f0b36 0x1b4437c822d00ce) (w 0x19c45d48018d62 0x14a4317872a900b 0x1cae53988008c5f 0xbfa400c1a703a9))) (q (q (w 0x295c0d9c2fb0366 0x12c41858476901b 0x206651d86b8902f 0x24723c7c2e30f1d) (w 0x1ac240ec49108aa 0x12844ea472b8e56 0xa3434c83b29067 0x13432348378346)) (q (w 0xd42231c4a108c6 0x1fda21bc437087a 0x752323c25509de 0x1b741d942098412) (w 0x1be4250828d0eee 0xece39581a307aa 0x4a42d787690c8d 0x1cae0d189ca8c8f)))))) (q (q (q (q (q (w 0x23aa238c2ed08e1 0x18ec2d947f780a6 0x29605280630732 0x70231dc22914ad) (w 0x61c410486183d2 0x29cc1d9487188ca 0xad416085e08767 0xbec31d8300915b)) (q (w 0x18ec0e4824a8c77 0x22de2c8880d901a 0x231e38c872f1039 0x1ac2471c23904a9) (w 0x13ec13d43b38766 0xc4c25d82e30936 0xf641ee87470e22 0xf5a3a3c7190e5e))) (q (q (w 0x158438884bb10a6 0x9640ec830087af 0x2406a47118576 0xc4c1c5832d067a) (w 0x119424e8841092e 0x16a622085a881ab 0xd42429c22b036d 0x15445b48e98616)) (q (w 0x22da02ac0bd019a 0x22de05e80cd021e 0x1c4a475c04d0501 0x17d218ec057063a) (w 0xc742c8880d118e 0x2f40668455021a 0x43c40349138766 0xc76087831c900f)))) (q (q (q (w 0x244e48987370dbd 0x20de250883713a9 0x1b7648983d50dba 0x202c2fe8a2f036d) (w 0x245609685b30b6a 0x1b442d8819101a9 0x17e43d085d501ab 0xecc1ea8127116e)) (q (w 0x49e368822d1226 0x174c305805501a9 0x8b409388c70bea 0x244c1d983d50da2) (w 0x8b448a40558dba 0x15602a86da81ab 0x1d4c1e983ab11d1 0x101c31781690e1a))) (q (q (w 0x49e22083d50dfa 0x25aa2e9c2290821 0x12ec26584db05a6 0x19c36881a30936) (w 0xf6c0968313066a 0x13e42db87190cce 0x19fc339867b073a 0x101c29485030ea6)) (q (w 0x1b0c09385830df2 0x32402a80b907aa 0xdc371810d0766 0x18bc3d785a8824f) (w 0x23a22d4c5290882 0x19c06a46dd8992 0x1c3602a86fc81ab 0x15fc06485a90d85))))) (q (q (q (q (w 0x16a609383b30e1a 0x15fc41980d50d99 0x15437583b3021a 0x1b6c2d48037024e) (w 0x161c2d280dc80ab 0x13842568a4681ab 0x186410f839709c6 0x15602a86b081bb)) (q (w 0x2072093c22d0cb9 0x8c4350421f820a 0xa2c1bb43b3845a 0x28ec36843778346) (w 0x1c64397821f06ee 0x1be437e85070ce6 0xe44028421f80aa 0x3a028c3290936))) (q (q (w 0x20a2072c0e501ea 0x3d602a821f093a 0x17ca10fc5e90251 0x5541574135826a) (w 0xdde03186a4855f 0xcfa256c3ab09fd 0x2ac08045a58d0e 0x17a625d87948b53)) (q (w 0xf7a343c4010f39 0x26e42bc43df89ce 0x1d4e22a8a268e1b 0xbfa3d7c4bb135d) (w 0x1944294833843a 0x22ac3948a4090a7 0x20ce17588328e53 0x8d245bc21b0135)))) (q (q (q (w 0x139c0f6423583ce 0x6a413d41ed8ca2 0x19cc397879a8ca3 0xac4310479b8a16) (w 0x199c3d784dc918f 0x8b446347af8cf6 0x65c2c949138da2 0xb1c0d880c101a6)) (q (w 0xd641a4865702ee 0x12f444489eb09c2 0x1cbc33f85f10bb6 0x141433d86670ce6) (w 0x222e3be888a922b 0x1eba48cc0f50ded 0x1b44259850b045a 0x244c37e874d094e))) (q (q (w 0x1d342ab80f48e9b 0x129c44489188f5f 0x1b44116874d0aae 0x141433d86670492) (w 0x1ebc48a86f69233 0x24642aa843706e2 0x1d3448985350492 0x76a3d7c6d1045a)) (q (w 0x201c39441db81ee 0xc0426e88ad0ab2 0x16dc33382ff1066 0x142c33f867b0bfe) (w 0x8b425381db0d62 0x15643cd854e8ab3 0x1d3448987af0db6 0x246436d45598da2)))))))) (q (q (q (q (q (q (q (w 0x1b0c22088bf0aaa 0x227a2acc9130ab2 0x894180405b80b6 0x119425242c18582) (w 0x129c0ba847708f2 0x21f427181b70606 0xf72394c22f00ca 0x1c1c18d84eb0296)) (q (w 0xce400b83088e9b 0x6c0bd479b867e 0x90439284fe8f5f 0x906294819f05a2) (w 0x1c1a392c31b0fc5 0x1c64248845509ce 0x2e440244918e5e 0x142c24886728fc7))) (q (q (w 0x201e22a81ec8923 0xeec1d2844d0e0d 0x129c11e84dd072e 0xac415982bb0aa6) (w 0x19fc2ff822d0602 0x19ec33386730e32 0x21f637b85290a16 0x110436182bd0601)) (q (w 0x142c33f85ff10fa 0x160c36886db045a 0x76a43ec5010ab2 0x17fc11686b11446) (w 0x11e244fc50b0cfe 0xc0c0ba83d30a92 0x1f8c3928407036e 0x21f444f812500ce)))) (q (q (q (w 0x19fc33e85db0fa6 0x1564368822d0a16 0x140425283d50dee 0x1c96143898a8a93) (w 0x1f8e18d896d1465 0x11240b585e90af9 0x8a420885cd0e9a 0x1c6433f85ff0602)) (q (w 0xc6c28286730f06 0xe5c33845e985c6 0x1734253874d09c6 0x92c361841112a2) (w 0xac417b82bd0576 0x1c640d682e90bd2 0x19ec33386730f06 0x1e22271c5290a0a))) (q (q (w 0x1d40b7813f0986 0x192c34082b10d46 0x3944bf86c30882 0x141433f85ff007a) (w 0xb6c4a8403d8516 0x5a4259897f0d86 0x1bf429484e3007a 0x141433f85ff0d62)) (q (w 0xb0a01ec4910a92 0xf435886db01ee 0x1cdc37e403d8a92 0xb0e27587e281cb) (w 0x72411186250825 0x15c02e82c28393 0x6b408689d313b2 0x1e0c38c867f0b6e))))) (q (q (q (q (w 0xf42a4850b0ce6 0x152c0f5403d8dee 0x1b4409386da83d7 0xb0e0d4800e824f) (w 0x1a8c24b816f0986 0x129c26e86770976 0x199c23281eb0aa6 0x3a0f5c5070cf6)) (q (w 0x5bc26184491526 0x12ec35184fd0afa 0x137433b816907a2 0x154c25384b308d2) (w 0x14a401e84650fea 0x49c36181eb118e 0x19ec33386730e32 0x156411687f50a0e))) (q (q (w 0x14a423286d100aa 0x1b0a0f5c03d01ea 0x1b0a209c4410cba 0x104c0f580f1024e) (w 0xf402a86db045a 0x57431341278da2 0xa1c2a187b10fea 0x49c23281db0d22)) (q (w 0x1ac2093c03d0ab2 0x19fc2db8127144a 0x1f22093c6d10a16 0x16ac02a80f50516) (w 0x3d601e8465093e 0x1f4103806d001d 0x904072407d8522 0x3d40e5807d0d62)))) (q (q (q (w 0x49c24f88710b56 0x11da01ec03d08ca 0x215a03ec18d061e 0x9ec32881a70f62) (w 0x8fc47982e30e12 0x17f431f85b081cb 0x8b42d985b51016 0x49e1c584d081eb)) (q (w 0x82c1fc82130926 0x72e2bc857b09ea 0x58c1b184170889 0x27520b1c09d02ce) (w 0x21d20edc4a10d32 0x13c14041eb8172 0x82e1f28784840f 0x90633a871d1219))) (q (q (w 0x22443fd846b11e1 0x11242b042918bd6 0xd8e1408a1b05c6 0xf2a209c32f07f1) (w 0x1e4c1de441791d2 0x11a6253890c888b 0x1864113842901a9 0x9cc24b40d58b1a)) (q (w 0x4b447a833e844f 0x19fc33e85b70fa6 0x1194400849a8853 0x12863fe88ba8927) (w 0x1aa434f86790e51 0x142439d867e8987 0xfd420c845e89c7 0x218425c441987ee)))))) (q (q (q (q (q (w 0xcb45058437034a 0x22a42b4842088bf 0x12e40cf82a30556 0x11bc22f81c103d2) (w 0x13fc022832b0616 0x125c47483ab0a5e 0x67e232849f034a 0x67c23981810f51)) (q (w 0x119429784ff093e 0x10820cfc8e90756 0x2cc22c88fb0792 0x67c007832d015e) (w 0x23a41d5852f09fe 0x2be24f887108ca 0x4e09680130251 0x15542a985290b05))) (q (q (w 0x67e16484508167 0xec4123811f016d 0x178c32c84ae816f 0xb1436c8264834b) (w 0x11d2151c2490562 0x8540b642ab893a 0xf260e781a70be6 0xf72210c2bf05f1)) (q (w 0x114638c87951142 0x11e222fc0ab0245 0x9540ba84e908d2 0x2762234c2bf04b2) (w 0x16b43b487190e66 0x11be06481290b5e 0x150e01b803d0dc5 0x1e6a2a4c2bf0e91)))) (q (q (q (w 0xc2c25c454b89b2 0x18dc49283f48aab 0x15661fe83a9023a 0x26022b0c4b108ed) (w 0x314534457b857e 0x17a61d183bc8b57 0xef22f9c383065d 0x12a438745fd920e)) (q (w 0x16142bb4305860a 0x28e05187ec8c4b 0x18fe21789070ead 0x14fa328c2310601) (w 0x1df44ce4425884a 0x19e60bd82528cef 0xc1234cc3ff0f39 0x33c2c843058856))) (q (q (w 0x84c26940bf817e 0xf3a109c499092a 0x19c50946d987f6 0x1ca62dc84928e1f) (w 0xd42399c4e707b5 0x119419384ff083e 0x1f44b988b48e77 0x11da3a4c465031a)) (q (w 0x1d5e12d874d904a 0xf4427a83ab0cd1 0x1b9c12f825b086e 0xab2334c03700aa) (w 0x19a23c2c9ad075a 0x75424984cd11d2 0x160a3c4c52d0a56 0x11ac334854f0992))))) (q (q (q (q (w 0x6a424d849908da 0x11943c487f5001e 0x153e12d8189031a 0x19c2d9822d11d9) (w 0x14bc2564669944a 0x1b9c0578474895b 0x227438283e701a2 0x11419481c10436)) (q (w 0x1c0c39581a3057e 0x49423286df00aa 0x2be14286f1021a 0x19c2d986110679) (w 0x11d40e0ca250606 0x1bc423280af0da6 0x93426e40af8626 0x171c32f801f13ba))) (q (q (w 0x199c33885b1067a 0x1d4c1ca880b0c22 0x16cc11683970e26 0x19a412480670b4a) (w 0x127c3698297144a 0x434092847b015e 0x1ad2057c3130de2 0xc042fc8813115e)) (q (w 0x2a040be424d845a 0x161c2c885bf0b9e 0x4b401d801b0212 0x19c2d881b7025e) (w 0x35c3c34109845a 0xa5e3a08769129a 0xb142a0839b0f2d 0x1da438e82508737)))) (q (q (q (w 0x17e42ea8a2a84a3 0x16fe2eb81b68b0f 0xea4017802b0db1 0xe2c1c783f68057) (w 0x15c01d812c8b9f 0x78c0ee86208077 0xb34255854083bb 0x19fc2ed8a2a83c7)) (q (w 0x59a2ebc507059b 0xc220b2c165054a 0xe54130416786aa 0xa9623282aa84c3) (w 0xaae14784010285 0xc261d680eb0799 0x1bea1e6c4651211 0x104417f465f930e))) (q (q (w 0x23610b808c8ce3 0x5b236cc2ed0f19 0x5b61f583c910b2 0xe6a080c0090201) (w 0x5ac47e439b885e 0x258c197416b928a 0xe44046432f91b6 0x17402b858c811b)) (q (w 0xc7c18b83748793 0x1e0c3978a588b1b 0x9dc1fc46df897a 0xc4c241427789fa) (w 0xfc61ce84eb07e2 0xfd2395c34b1319 0x47c13f47878656 0x1144a14789848e))))))) (q (q (q (q (q (q (w 0x1b7c46c86aa808b 0x3a3c6c8850e5e 0x1e4e4b289570156 0xcf2080c00d0201) (w 0x23da3d4c33f02ce 0xc3c46247c98a5e 0x20061e488bc8fc7 0x22e201cc5290071)) (q (w 0xea41fd89490f26 0x26c0b780889027 0x8542694089812e 0x38c0c487bc904b) (w 0xc4242bc287152a 0x822014c02906d6 0x67a104c2a103ce 0x19fc2f887d109d2))) (q (q (w 0xe020cfc6750e3a 0x8941b5c1070216 0x17fc2db8301025a 0xe06284864b0cfe) (w 0x125a430c10713f9 0x9941378169104a 0x1652438c23f083a 0x21f611f826504e6)) (q (w 0x217444fc2150505 0xa8443848a1834e 0x119424c82830716 0xeb427a81d1047e) (w 0x21c605880ad0762 0x8fc150826f04c9 0xb4412d85c484df 0x744232841d0e12)))) (q (q (q (w 0x2c41d883ad09ea 0x9bc43884968163 0x2c623280ad0162 0x2c427f87cd08fd) (w 0x7440e98465047e 0x1c2412f85c484df 0xaa4137887d0156 0x13fc156852d054e)) (q (w 0x8fc23281d10162 0x1b141cd86d28163 0x3ac2f2426f8dce 0x62423981f304d2) (w 0x8fc23281a703aa 0x15c441242ad8162 0x2ac056828309fe 0x125c24c838b047e))) (q (q (w 0x9a2056c465055a 0xe6e0c4847303e6 0x754450811f0659 0x125c1c580ad0736) (w 0x3405882ad0932 0x1eda056c23f08ca 0x1262058c18d0bca 0x1194058875f0586)) (q (w 0x134a058c0ad047e 0x125c02683291142 0x119411f81a90932 0x9a2156c0ad001e) (w 0x210c2f288a10f62 0x8fc23282ad031a 0x752058c0b1050e 0xe6c13484b905a2))))) (q (q (q (q (w 0x11d423985e5061a 0x21740d4800f031a 0x2b411f8465092e 0x2d43d88332855b) (w 0x266429484cb02d2 0x8fc23289c10162 0x63418840b1855a 0xd3425c87ad08e6)) (q (w 0x11943e684ff076a 0x2d605880ad047e 0x11940c485e50735 0x216424c42c3847e) (w 0x3c15684650352 0x2d616180b5015a 0x11d4239830d0971 0x2c423280b5031a))) (q (q (w 0x292424c40b18586 0x2c40d384cd1142 0x2c6156823f08ca 0x3c0c68821001d) (w 0x119424b81a9016b 0x3a156c0b1015a 0xf1c23a4329831a 0x5a427f81890736)) (q (w 0x228414188590ae2 0x2d40d48499009a 0x2c4056823f08ca 0x2b405a40b1855a) (w 0x19c46b40b588ca 0xcce1958a62855b 0x9a423982d10971 0x3c01688cd061a)))) (q (q (q (w 0xca423a439b88ca 0x69c16181d50736 0x2d4056823f0932 0xe6e23280b10666) (w 0xebc27f85470971 0x1794186826906a2 0x3c0c6847508e6 0x2d4056823f0586)) (q (w 0xe6c19384650666 0x5a429940ad8162 0xd3415484b50962 0x2d612f80b68163) (w 0x1582161c3af0f8d 0xe6e0c68351061a 0x18621dac2ad1031 0x1b5c1e4855f11ce))) (q (q (w 0xce41ca83b50d52 0x1cbc33a8741067a 0x142c33e87d30ce6 0xcf44318614876b) (w 0x1ad4369822d00ce 0x27c18183b50e0a 0x8b42c3879e878f 0x107638286b50da6)) (q (w 0x2ca23ac22d1455 0x97c2ca81570886 0xaa41e3847704b6 0xd4c25882e30a32) (w 0xa1c14184ff1332 0x1e2408f83b106a2 0x1194161839b001e 0xc4c24f849d047e)))))) (q (q (q (q (q (w 0xc9c19580ad091e 0x26f44688650878f 0xe643d3861288ff 0x1aa43fe86128a8f) (w 0x11fa2a3c3990a8e 0x16dc2ed81b702ea 0xe6419f86150bfe 0x1ad43698377045e)) (q (w 0xc2117c23f0a8e 0x2c427f403181f2 0x3c08f83b10506 0x5d423b836f0062) (w 0x19fc18185db036e 0x1e9c116850b055a 0x8bc35286a10d3e 0x127411f846500f6))) (q (q (w 0x123c1958313093e 0x62430e407b815a 0x13fc0a8853302d2 0xec407385950506) (w 0x54611f8465023e 0x8be171864b0df1 0x56404780910431 0xac43f4836d045e)) (q (w 0x3e4018826908ee 0x544007818d061a 0x8fc232807b010e 0x2b4247848b093a) (w 0x1c0a018c34d0656 0x1eec35b407b84de 0x129c28588750cea 0x1adc1628320811f)))) (q (q (q (w 0x16dc05c808f0252 0x9a403d850b0cfe 0x146423b8757094e 0x3c27f818d061a) (w 0xa0c082811f07de 0x127411f846504f6 0xcac056848f093e 0x130a047c3c70062)) (q (w 0x2e401080950942 0x19f43e9867f0bb6 0x246285867b0cce 0x5c4048884904d1) (w 0x1ec27f83b1001e 0xdbc25a83650162 0x8fc23284a708d6 0xcac056849f093a))) (q (q (w 0x24604783c70062 0x2560c6830d08ed 0x1b4c36282c50a99 0x86c3bf87030d6a) (w 0x2dc05c825d03ee 0x1e240b482e302ae 0x5a40c484770052 0xec427f82a90a66)) (q (w 0x11940488095001e 0x123c24f849d047e 0xc41a6832b015a 0x11da018c08f078e) (w 0x1a14016808f92e6 0x1e243af818d0f6e 0x2b4247823f08ca 0x1494116854c8123))))) (q (q (q (q (w 0xfca04ac6b50da6 0x1b42058c2710812 0x1f4c19e86b100ce 0x1e5a05bc50b0cfa) (w 0x56603381519046 0x2de05b86b50da6 0x2da117c7fd0259 0xac40588283020a)) (q (w 0xb427f82690836 0xd4423b83af0606 0x127411f8465031a 0x2b42478313093e) (w 0xf1c0188091064e 0x1cec05a84768163 0x2c400783110762 0x244195823f08ca))) (q (q (w 0xf0a048c3c70062 0x19d43a083b5000a 0x16285867d0fa6 0x14ea058c337025d) (w 0x1b5435d80b5885e 0x1405888c8816f 0x19f43e9867f0b6e 0x2d419040058a16)) (q (w 0x2dc00280b18d6e 0x14bc28586750e3a 0x13fc03d82e30a32 0xec41a880e70506) (w 0x2e411f809f023e 0x2dc40280b0800b 0x142c28c86750e3a 0x3e41d7807b09fe)))) (q (q (q (w 0x2e4002800f06a2 0x129c235897304d2 0x8fc23280310122 0x123c189849f093a) (w 0xf1c193832b015a 0xc63c4800e800b 0x59a048c691050e 0x7c0ef817d0152)) (q (w 0x1f4c17c8a2b1192 0x19fc33e85ff0bb6 0xb8c11682ad0a16 0x8fc124811f0506) (w 0x77c51886e8813f 0x2774205817d0736 0x1824300858b0b92 0x59c1cb83950c06))) (q (q (w 0x16c451588c909ba 0x1c743e98667094e 0x19f433d84770bb6 0x142c181867f0cea) (w 0x119423d822d055a 0x3c0c680110492 0x1b3435686e7013e 0xcac1938091000a)) (w 0x123c189849f093a 0x5815a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,1040449725651280053),(3,9445881522749269835967),(9,153933305790469),(12,188022327492615),(19,98967322140813),(20,14228693133),(21,1121514519010779269),(24,968375086095581316),(27,16979255381),(28,1153061709319749852),(29,153934245339143),(30,139102516093015),(34,972895731307323527),(36,126457663250575),(37,7969822193993922060423),(39,126457663250599),(40,69823804943402543954854023),(42,1139537711398584407),(45,1261030437598470149),(48,1771072098453726330897),(61,76171477175637688393334892),(62,1062973771169046661),(68,4219246330294658315468693994274948),(69,4685936913317969969160),(70,16040190086),(71,9298176938828740665508),(74,74959599624760888048394300),(81,1032556849055537519418724229180),(82,38484584857617),(83,12544200348019135275027),(86,15571148981),(87,614088082847734142774172123161),(89,1139547061006074044),(95,1824004580007124998),(97,86321931657350),(106,2535531480880623379406947543465988),(109,810733705034899477),(110,119697233517493174460170281),(114,626467482133702160982495928328),(116,1121523314164293758),(122,1265609361892646937),(128,810733705035423879),(132,89470841287578830514757657),(147,131407076188334),(154,69823472825457920598876313),(158,37782363340203724858834988),(165,108209708004949294739423255),(166,1711436585126035509),(167,17047216301),(168,270238519308501000),(169,8080475631340185878675),(172,32988100501526),(174,84122774159492),(175,4612149937023467560989),(177,41874982203579477561631076364007342216),(178,623988277361513036796581281932),(179,1459212464192790532),(180,17114325164),(181,14093884498194371297303),(182,628943666177883989524696465574),(201,1387176309222187044),(204,2140029502325107515398),(207,1697925782552551465),(210,4575283464424686731308),(215,12617949353),(217,222122824155189),(224,887256960045752345),(228,111225861436047439272984623),(229,9445881505704490549398),(230,216057927548972),(237,1148554809680666774),(238,8121065517),(241,1711436584051908637),(242,69824827482160),(245,81921736646678),(246,69825901346903),(250,8744747577974843482260),(252,140203303690415),(259,8486430124843791220886),(260,12819341489),(261,977399330800861350),(264,13825794191),(265,9371990951566763475142),(271,2213848007114865426452),(272,21475221521),(275,8781695141208057651351),(279,1261100264304353302),(282,103915728519336),(286,202317387923497),(288,1697925787183579189),(293,222105442885678),(294,9150269673678022451222),(295,98966247743509),(296,15385147558008749203492),(299,93098061454750995682852868),(304,558497487125094428),(314,972895731307806868),(315,999917328065257639),(328,9445881522749202432181),(331,1878047778421514269),(334,68727597416507),(335,1148557009912299708),(337,55617266225352479594938429),(338,136904701411492),(341,9187437903399185727636),(342,544974042382540825),(343,619035913110468662295442718866),(352,175924880678941),(353,1139534965237276850),(355,11363433064927097757716),(358,1697883450549501977),(361,139100905914525),(366,860291444757594268),(367,175930249445405),(375,1720444882952634415),(376,175926021685265),(378,1144015472569794708),(386,1711554783766814797),(388,990910679572979859),(394,9445872513898734067886),(398,51682885181447),(400,6678405983748827086872),(404,99516876472454),(407,77077507502626044578029774),(409,1044962122311327879),(420,224306412503116),(427,1860056473280561239),(430,1139511872942620836),(432,127558517137614),(433,945851479941218425294440882286),(435,972894631594926228),(437,283750967458062340),(439,16913375373),(441,283750968464809988),(442,3320796782121629925382),(444,115464222261428490498195516),(445,459401799561175046),(446,108205649932928860409086015),(447,101167016362047),(448,4464382304357019877380),(452,972895731106570390),(461,9335070434673412186245),(473,11275468849),(477,4095641104608263618604),(484,218254735982601),(486,1121527164670107774),(491,7748727289405614060789395989651518),(495,12618126940854385426454),(497,562997787881807901),(499,270242367599198228),(502,15503515688),(504,108207052182773762571952211),(519,1387177408666705956),(520,26575626284),(521,69521425950599287017750662),(523,8117549295912521187534),(524,9371918885175290282134),(526,9372062974521218367524),(528,1441220604396478512),(530,14020088513048997437500),(532,113949449821436900731461640),(537,3431499767861163425820),(538,37782363340203724523085830),(539,139103053717710),(540,563017031751532604),(546,102770058275970783923052564),(552,1022615853111144877463259627542),(558,32987026718737),(559,963853893275656326),(561,9187519004480455909527),(564,114859317102682050759401492),(567,3800421121490753363990),(568,572008833749524500),(570,162730472669209),(584,69827109380183),(585,1071983718196265132),(598,1148542164492001458),(610,1819524074754777141),(623,812115869738448601277473636358),(625,544958096578101268),(632,15385134050510213890067),(646,544961945942654984),(648,77380587498742194661343389),(657,210015244632123),(659,828760199112368275),(667,76170886807767536089759877),(673,16979533911),(676,563016477431971876),(677,99143871189497900087951409),(679,344406966077623098165920742142409341599831),(682,1135037412521058476),(684,1035946126090641542),(685,572025877991931974),(690,99517547618454),(701,1441220604396478505),(708,1121523864994226360),(709,213861052039244),(710,3800434649884640452626),(711,563000536660877337),(712,222652312633348),(713,224851335888900),(715,15385147558008749203476),(716,571983542633005064),(717,216195324652494868),(718,176478864670768),(719,1860053722890649650),(720,76776087821500786332549145),(721,1333091880732508167),(722,360326454774513672),(723,3252501),(724,6641530511650326749316),(725,1787975784867209222),(728,1333091880732508185),(730,3514649),(731,3547417),(732,131403989008559),(733,3547421),(734,1153060609606656157),(735,1771072098453726347272),(736,3219749),(737,3252517),(740,3350821),(742,3252519),(743,1076479072627450006),(744,99516943638678),(745,26575626289),(746,3449129),(747,544961945942655001),(748,163282174902280),(749,3547433),(750,222657145061452),(751,217707194990636),(752,222105241501740),(753,224854020571180),(754,1044959372592316565),(756,1531274456545263635),(757,140754200363189),(758,1076464776895651990),(759,5756068766866458976280),(760,3547445),(761,126457864577158),(766,102763306898248045389381652),(767,3547457),(768,3187055),(770,3252549),(771,3318085),(775,59378191638545),(776,3481929),(779,208915598770235),(780,217709342736460),(781,4612176960270029504558),(783,940899719710343969995888762940),(784,8120664112),(785,1148538315932745878),(786,9408974522153567109310),(787,101167217893526),(788,1333157302144147481),(789,153941761531924),(791,1153061709319733421),(793,3449175),(795,122060220833945),(797,222122824687676),(798,15237839349687421558878),(799,4612231000715570683924),(800,138548934582325),(801,762589200042650530362150666244),(802,762589200042650530363560067078),(803,28412966764657727445843988),(804,1148519071996018838),(805,8120680508),(806,33249260383959851418828825),(809,3481959),(810,1481740908830965798),(811,4575283472122610548780),(813,8523817020),(814,66524010643485),(815,1148554808674156668),(819,3481969),(820,47831507566617),(822,1148557009912398040),(823,69827108970525),(824,217724777529388),(827,68727597416501),(828,762659317998474124383754715140),(832,8120680465),(833,140754199969894),(834,846777897163571333),(835,140754200207513),(836,841837009667694601015170072582),(840,12147957893),(841,3394583752915957219336),(842,188022595969049),(844,140754200223897),(845,65287897906426778783719557),(853,210015244574814),(862,140204444541135),(867,6198808653876867432469),(869,1612349146650951731),(876,69827377725500),(878,9408915964911037358277),(879,1860056472005165118),(899,1540287703718486098),(900,104465954152598),(901,1720444885033214014),(902,846828367532620926256339894294),(903,10330559516385485201430),(904,1441321209106374676),(905,3468379737509561810952),(906,11363577188362718978073),(907,9408812373322977894598),(908,3383639),(909,762589200042650528713487319046),(910,3416445),(911,115465624213971494951698470),(912,1720444884832018494),(913,1950091627557322772),(914,959366238378950809),(915,1612349146651181143),(916,69822771831168721529200812),(917,17047478477),(918,27448000561),(919,3383679),(920,11363464594523139842073),(921,1540298698364862486),(922,1148557009912430812),(923,69827109249049),(924,187470893776944),(925,69823399128564615236436123),(926,126033652911562739270451205),(927,9445881505702410076332),(928,3416405),(929,279256165802983444),(930,127558852419759),(931,1022608294704956338390071697430),(932,76170849990862574783201413),(933,28723101744),(934,9261283446282805084316),(935,3137857),(936,9334908288592877338778),(937,572004986129686536),(938,2793593),(939,75868433991948740660207772),(940,3320765255823988736044),(941,959370087072440467),(942,990910129817165977),(943,896317492863058052),(944,104465953898643),(945,21476401200),(946,101715093651496),(947,105015844151461),(948,3416373),(949,1612349146651058246),(950,2793781),(951,1139511872942481556),(952,572017632124321840),(953,25703202864),(954,3514709),(955,1148557009912398008),(956,1153060607593250925),(957,3088705),(958,2629753),(959,8120680496),(960,124807321944214),(961,3383655),(962,8338887690853832376467),(963,8523368657784918950023),(964,118209849376915),(965,10268893316),(966,65289927034751441756282942),(967,860279341270245384),(968,136904768684213),(969,9187478466036428349572),(970,15237506057473788264470),(971,21475328041),(972,27649343529),(973,12102523324817591599174),(974,140754200232089),(975,21475876912),(976,3449161),(977,12544348967910376710164),(978,1153061709319880926),(980,12102523324816919953412),(981,31131979875570177766735876),(982,1135034664614461636),(983,1315075283132653589),(984,139100905971886),(985,12544348967910376710169),(986,959382182504931349),(987,828761849185075333),(988,9298203972522273767557),(990,101167217803412),(991,2793801),(992,99516339626118),(993,137454121795771),(994,9445881522747927412910),(996,9445881510103007060174),(997,1788082989398564889),(998,140204578291884),(999,563017030878871612),(1000,208915598884909),(1001,3514697),(1002,238045945298952),(1003,153941761531912),(1004,114860497212360430753120276),(1005,15384967400829514850324),(1006,1531305793096949828),(1007,103366442524836),(1008,762637562979131893020652642354),(1009,990910129816895621),(1010,101167217877149),(1011,136901345706132),(1012,103915996954781),(1013,8389361709),(1014,15385147558010427047996),(1015,15384967400829044949012),(1016,828761849185280148),(1017,11363577184513824161817),(1018,137454121820307),(1019,176480810377236),(1020,180333263233032),(1021,136901815607460),(1023,136901949825174),(1024,1787995574197469202),(1025,1531332180906229780),(1026,66523205148692),(1027,8523669591),(1028,1333122117772058631),(1029,3481897),(1030,222122824687669),(1031,1265559329550417942),(1032,6937173413731375992848760355668055),(1033,1121518367771648213),(1034,2629913),(1035,1139534964834541732),(1037,153937466564628),(1038,1720563082667417622),(1039,21475876924),(1040,1044959372659425413),(1041,176473294159880),(1042,139654017433791),(1043,136904768684185),(1044,136904768659609),(1045,1121523864859771033),(1046,8597155632980245651604),(1047,1711436586065240109),(1048,136904768675993),(1049,175930383654953),(1050,175925887311889),(1051,136904701190294),(1052,12544348966810663755796),(1053,22542538711060),(1054,28186214448),(1055,127558852591782),(1056,136904701427878),(1058,77077544414117043620905126),(1059,187472101801992),(1061,118761685827731),(1062,14429642884),(1063,140754200355000),(1064,33249260460539738727956502),(1065,162730472669201),(1066,109413756452999),(1067,1148517421050675347),(1068,139654017376430),(1069,1612345297018077222),(1070,130857454854319),(1071,4685936917165053018153),(1072,218254736023556),(1074,65288783476258500376731781),(1075,1612356293946564678),(1076,7969822190145161576581),(1077,136904701575352),(1078,3088727),(1079,631424986680775784063212077078),(1081,202326179414064),(1082,66522131382292),(1083,968391031027835033),(1084,130857387475110),(1085,1022420481855627428),(1087,1040432680938946695),(1088,1612349146651090982),(1089,101166211055679),(1090,3375225),(1091,115465624470698665555320926),(1092,1657394489109307440),(1093,69827109027888),(1094,1148519072197345430),(1095,97318457376933),(1096,9445881522745175900341),(1097,954848893111279751),(1098,1130522268155822230),(1099,1720506462113882237),(1100,210015244755031),(1101,8523817008),(1102,69827377684528),(1103,1076458179221831830),(1105,153937332346899),(1106,846776247694557221),(1107,1148557009912176828),(1109,1823973793681547270),(1111,153934379556886),(1112,208915598639163),(1113,10920963408737201324040),(1114,103366241058964),(1115,7674566190327676338225),(1116,1121517267924459668),(1117,66522131365896),(1118,66522131382280),(1119,1153060607123431581),(1120,210015244501051),(1121,279256163923705876),(1122,990910129817288852),(1124,1477224662940590105),(1125,175930384293947),(1126,108312969494662),(1127,21475860539),(1129,1333088032240345093),(1130,117110136283270),(1134,544992186337902630),(1135,6247715075857482160860610263588900),(1136,631424986680919950936589779111),(1137,1387141674538803220),(1138,999917329072046230),(1140,119861063303365),(1141,896320791800758407),(1143,886432171481282684980134993958),(1148,1144052860663341242),(1149,8523395679932774531204),(1151,66498484090639526938181777),(1152,7895909072374262341653),(1153,69826371108912),(1154,139654017458350),(1157,9408961004756541432034),(1158,1711436586065690677),(1159,981902380739747991),(1160,101166210342935),(1163,4665489063924366846413394807013524),(1165,7969822200040766210183),(1167,999917878962176153),(1169,7969961814927749488775),(1171,69521204589670402033369222),(1172,196819494387791),(1174,7969822190145161560199),(1175,1535760461839237140),(1176,136905037242564),(1177,959367887847833733),(1178,972895731307823254),(1179,136904701427847),(1180,131407076384942),(1182,202322018680940),(1183,828761849185149061),(1185,972895731307823239),(1186,572025880273862718),(1187,137454457340082),(1188,990910679573217413),(1190,1387155418031472669),(1191,1067452079008948356),(1192,9335178530960543547549),(1194,544996034964373574),(1195,1121518367436087446),(1197,9408960992110882447510),(1198,175926021529617),(1199,1612420065151172678),(1200,140754200355032),(1203,1387137825643929620),(1204,1139528917520195737),(1208,24696963089),(1209,138554371571901),(1210,2695489),(1211,202317522141225),(1213,999919528296767638),(1214,101166211055763),(1215,175926021627933),(1216,175926021685289),(1217,1441249748434731056),(1219,1148557009912266936),(1223,117111210057879),(1224,69827377963095),(1226,68727597342761),(1227,1139548160517439581),(1230,175930249560117),(1232,32946733884750297332498436),(1233,8707908162161353261224),(1235,15503769769),(1236,1121513417351659677),(1237,1842018980395655174),(1238,959366236768223379),(1239,1153061709319880876),(1241,1017926228882333860),(1242,16040902799),(1243,68727597416477),(1245,83021248274452),(1251,1720497661725851751),(1257,153937466564616),(1260,1540287703248683030),(1266,9482775003198496850098),(1268,999917878961823879),(1271,16711876777),(1272,1612345298024448007),(1274,762589200042668544762002423814),(1275,1062977068563013765),(1277,103915929854108),(1282,1148555359906676908),(1284,1540300897388216345),(1286,968375086901149849),(1287,7969822190145161552008),(1288,1720444885033345086),(1291,1612349146651090995),(1292,1477237308465479748),(1294,97318457409577),(1295,1711436585126027349),(1296,68727597342768),(1298,153937466695705),(1300,8191322751510926114966),(1301,1333091880732491801),(1306,15384967400829514850329),(1307,270242367599181832),(1309,8523817001),(1310,10920747237604623458329),(1313,68727597301805),(1314,1842020078028251140),(1317,1720444885033345118),(1318,175926021685293),(1319,202317522141229),(1320,3320765255823988760620),(1322,21476401212),(1326,162730472685576),(1327,66524614721584),(1328,1612356293946564646),(1330,29058629673),(1331,65289853400911829846261893),(1333,10330568516986596392967),(1334,202316515500080),(1338,4575211414528572620828),(1339,563016480049553468),(1341,89471357796387604540751878),(1346,175925887369263),(1347,66526292287513),(1350,202317387923473),(1355,3763397025106856566790),(1357,139100368904345),(1358,1333091880732368901),(1361,1387137825308483604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2609013,get4 s2609013 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2609013 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c52283a507b5 0xe5c1ca86030c12 0x28ac464801f02ce 0x19f42ed87190fa6) (w 0xab4285867f0ce6 0x1b8418986ad045a 0xa1c3c5827e8123 0x1b3437380910d22)) (q (w 0x123c24f849d047e 0x1d7a048c005015a 0x8fc34882870a4e 0x1abc06588c2813f) (w 0x14cc3b780370d82 0x1fc413281690562 0x2a615482e3047e 0x3e4342802d0e99))) (q (q (w 0x2a4055800f031a 0x4141a7890f09fe 0x9ec42a827f065a 0x123c04f823f08ca) (w 0x1aba054c005015a 0x2c600186cf100a 0x2c4378803700f5 0xb423b84a700f7)) (q (w 0x2d60c680b901f2 0xc05889010d5d 0x1340914095812a 0x96c16c808e816f) (w 0x1b3c16686ae811f 0x1b4a07cc0030a16 0x127437886b50cd2 0x8b407c4123893e)))) (q (q (q (w 0x127c09180030d9e 0x9a4047875684df 0x2ac188826f02ea 0x243c27f80b70016) (w 0x134196834b069e 0x123c04f823f08ca 0x2440548005015a 0x39c04782688157)) (q (w 0x9a405c807a811f 0x129c04780950562 0xcb41a5831108ee 0x40a03dc00b001a) (w 0x2541588269016a 0x25605786b4811f 0x2b4247809f093a 0x24405480b90162))) (q (q (w 0x127c247809f000a 0xab437840af815a 0x1bd2058c6cf0d5e 0x25400186cf1476) (w 0x2bc13482d502d2 0x1274232807b011e 0x2a4002809f093e 0x123c05582830122)) (q (w 0x9ba03dc23f015a 0x27c048807b02ea 0x1600280ad091e 0x1b4c38280670ea5) (w 0x1c2c36b407b8d6a 0x1cbc17c822d0daa 0x142c33f86730bfe 0xb8c0b4807b007a))))) (q (q (q (q (w 0x188404a407b839e 0x123c13d809f093a 0x86c047c23f015a 0x134196838d0432) (w 0x1ec13d828304b6 0xc4c24f849d047e 0x123c04f80050916 0x25a03dc2b1015a)) (q (w 0x23c0ea83b303e2 0x3c03c87f5054e 0xd2c1c683830e92 0x97412d804d065a) (w 0x8fc232827b0506 0x27c00282350562 0x1ec3d8849f091e 0x25d419e408f815a))) (q (q (w 0x1ad4369806705f2 0x26dc35d409194be 0x24411686d30daa 0x6240f984770606) (w 0x23c17182a103aa 0xac403d87e90f62 0xc4c24f849d08ca 0x1ee056848f013e)) (q (w 0x274c1ed83a70791 0xc4c14e85df021a 0xf436a809f0d52 0x19cc38c867f0b6e) (w 0xdc44d0408f8a16 0x10e429e8057074e 0x22f41ed8013065a 0x2044082804d0e66)))) (q (q (q (w 0x23c17182f70506 0x19cc2db871d0e32 0x1b54285867f0cea 0x88c36986a9007a) (w 0x8fc232822d0452 0x122c189849f093a 0x14056848f013e 0x9a4203882c8027)) (q (w 0xf6c46a839d011f 0x127411f8105009a 0x142c33987190626 0x123c002807b013e) (w 0x19fc2ff8983015a 0x2b4247823f0a16 0x5d409140138026 0x2b4247809f009b))) (q (q (w 0x2a607a812e8123 0x4c04880950fbd 0x123c04f849d00f6 0x77c31d4013815a) (w 0x13740be8203098e 0x181c25386010b92 0x59c23b86030c12 0x23240ba801f072a)) (q (w 0x1f4c33385b11456 0x19f433d85ff0bb6 0x8b4181850b0cfe 0x1b3c35786f10162) (w 0x924232847b0026 0xedc189849f093a 0x2b4247809f000a 0x10541b683508027)))))) (q (q (q (q (q (w 0x55a00fc7e300fa 0x1ee18583d1087e 0x26b43c2873b083e 0x13fc00f800f023e) (w 0xcac19383a911aa 0x8fc23280050026 0x107c1d4807a800b 0x12cc22080b28027)) (q (w 0x124c299815705b6 0x4c1a8838f08b6 0x26b43c283f9083e 0x14056849d023e) (w 0x119411f83a909fe 0x15141b689728027 0x1f8c0c6807d04d2 0xe3c2b78824803f))) (q (q (w 0x6a41fc849b0506 0x3fc00f407b8242 0x3c0758012803f 0xea427f807b003e) (w 0x4e002823f08ca 0x7e0c482d704d1 0x75424981a7113d 0x55a03dc005047e)) (q (w 0x1ec0c4826905aa 0x8fc4d68785083e 0x24623287f501d6 0x289204ac5b7045d) (w 0x1b4c04fc797102a 0x25433f850b0de2 0x14243bd8834812b 0x25435a86a90d3e)))) (q (q (q (w 0xa9c39481d4812b 0x8fc3ad87f10157 0x11943fa80eb000a 0x1ae4116888a815f) (w 0xd42058c6b50d52 0x2d629580b3902e 0x1b3c36a88990dad 0x23e42038308816f)) (q (w 0x75442284cd016a 0x45400282730936 0x2b424e80130122 0x96c23287f5054e) (w 0x5c404940b5815e 0x2d416a81e703e2 0x126c046800b00f2 0x1423280af04e6))) (q (q (w 0x41408a8095001a 0x127424f80130122 0x127411f808f015a 0x24408a83ad0026) (w 0x23a005c0eb015a 0x127411f800b0562 0x24408a83ad0026 0x2112005c0eb015a)) (q (w 0xd3c26940798a62 0x14bc36e408d8a66 0x3c0d4849b011a 0xb540f9875700fa) (w 0x73c0e8818904d2 0x2c002823f08ca 0x4b403380b68123 0x19cc05885b70e5e))))) (q (q (q (q (w 0x9a428582b10cfe 0x23e408283d108da 0x13fc009849f00f6 0x2b424e8465047e) (w 0x24c153808e8127 0x14056849d00f2 0x119411f84ff0026 0xa9c194826880f3)) (q (w 0x1e424681a90926 0x2c00280ad0122 0xa1c232823f09fe 0xd4421e83d080f3) (w 0x124c0ea84cd11d2 0x1e4295852d003e 0x119411f84ff000a 0x205c266835080f3))) (q (q (w 0x7c2a7849303aa 0x8fc232852b0a5a 0x4c3788287000a 0x1c12047c0ad093a) (w 0x124c0ea84cb113a 0x8b400986f1000a 0x1274381849f0da6 0x1341344093815a)) (q (w 0x23c0488093054e 0x4c056828700f2 0x136232823f09fe 0x1343f880ab04c9) (w 0x1411f846509fe 0x10fc20383d2809b 0x11dc05982e112e6 0x1e61d588e904b6)))) (q (q (q (w 0x1ada047c43d0aa5 0xbb44a286f30e6e 0xd44091808f0123 0x9a40ba846b0dfa) (w 0x16e4266828700f2 0x124c0ea84bb0996 0x2b424e823f08ca 0xeac27a8013000a)) (q (w 0x22ac40d4079809a 0x1b3c35d80190bc2 0xba40ec8301045a 0x16dc2ff864b0602) (w 0x142c33987190cfe 0x23c3cb86a8811f 0xb3c285867f0bfe 0xa640ba82690562))) (q (q (w 0x41419a83da811f 0x5a425d828312ee 0x22640c886b90936 0x1cbc333850d0362) (w 0x19cc33d85db0e32 0x142411686b70cfe 0x24e35786a9007a 0x136c27082230c35)) (q (w 0x114c19a886f0976 0x1b5c1ec83db02d2 0x274c34a810d0daa 0x11d4367803d0e6e) (w 0x16dc2ed87190cce 0x142c33f86730cf6 0x8fc232808f0126 0x4c00280ad093e))))))) (q (q (q (q (q (q (w 0xa64026839d09ea 0xac4126404d80f2 0x48c086817504d2 0x13437886b50da6) (w 0x2b424f849d047e 0x42436a404d8026 0x24e52e86ce811f 0x13204ac1891365)) (q (w 0x134c0b482830232 0x1411f81a90936 0x25403c81d30696 0x132055c4650616) (w 0x2c055800f0d22 0x136232830b012a 0x5a413d825d055d 0x8fc0e984d30a62))) (q (q (w 0x24435c40ab8352 0x168435a409190ea 0x13fc1ce80910de2 0x16e412f88170a66) (w 0x211403d81d5020a 0x6a424d84bb0156 0x3fc07b80fd001e 0x127411f804d0172)) (q (w 0x2c0098005015a 0xc2c04a834d0696 0x5a4412404d88ca 0xd4425688248123) (w 0x1bd408486d68157 0x142c33f85db0b6e 0x16dc04786f2815f 0x2bc4a2867f0bb6)))) (q (q (q (w 0x66c049408f8a16 0x37403381c90b9a 0x1484047803d0d9e 0x2bc4a285230aba) (w 0x19ec2ed872f0cce 0x23e285867f0ce6 0x9c413480b90151 0x8fc072854f0f62)) (q (w 0x19c00986f1000a 0x127424f86d3045a 0x1dcc2ae4093815a 0x8b404987030a36) (w 0x132404786d30e0a 0xb8c10a80ab06e2 0x127c11f824908f6 0x126c25d8033009a))) (q (q (w 0x4c00284650352 0x1dc2049c0ad093a 0x1c1411682ed08aa 0x23a055c6f10da6) (w 0x134c1b880af05da 0x23e25d80ab0492 0x73c0e981eb00f1 0x127c23d80ab011e)) (q (w 0x119424d84bb0066 0x2b424e8013000a 0x6a40498283020a 0x12b41a8408f847e) (w 0x146c1ab40938992 0xf428486b70ce6 0x23c35a86af0d72 0x12ec00980ad093a))))) (q (q (q (q (w 0x140d4849b0126 0x4e232823f009a 0xa1c047c11910fd 0x1e2009c23f0026) (w 0x1d2413484b305a2 0x3c07f818d00fa 0x8fc232804d0026 0x1024425400b8016)) (q (w 0xa0c10a87e88027 0x64436082690936 0x3e42d882df02ea 0x8fc00986f30d5e) (w 0x176c2ff822d0006 0x1aba026c5030cfe 0x41408f8079915e 0x19fc2db8003009a))) (q (q (w 0x215c17a404d8a06 0x11940268287022a 0x14056849f093a 0x23c007404d8016) (w 0x1f611f8691050e 0x1e6082812100f1 0x63413482b10f2d 0xc11f8079001e)) (q (w 0x140c33f85b70bfe 0x28a03cc04d00fa 0x1fa435b86a7085e 0xa0c0c881a70b62) (w 0x9a415882f905c6 0x1c74116823f08ca 0x126c0488282811f 0x3c029819100a2)))) (q (q (q (w 0x6340c481b70362 0x1411f846502ea 0xb3c16a807a80a7 0x1e4029808e8123) (w 0x17fc2ed804d00fa 0x8b4281867f0cea 0x14e0488268809b 0x4c42b828705e9)) (q (w 0x14056849d023e 0x192417a40798016 0x1892047c23f0fe2 0x5a42988283091a) (w 0x2b424e823f00f6 0x1b1c21785fc8127 0x127c15880910d76 0x225c1414091815a))) (q (q (w 0x24c0d486d70936 0x9a40c68189001e 0x1411f84650122 0x1b3c03c807d0daa) (w 0x2460568003093e 0xf2418085d305f5 0x9a409688a30562 0x414090800f031a)) (q (w 0x1e403e86a90122 0x17fc2db87410e5e 0x140c33f86750ce6 0x8fc001804d0d9e) (w 0x22f2026c0ad093e 0x1f403cc6ad00ce 0x2b424f800b0d9a 0x45403c4091820a)))))) (q (q (q (q (q (w 0x127c36681050122 0x14a03cc00b015a 0xb7c51586bf02ea 0x140c33f85ff0bb6) (w 0x1e404782870d5a 0x13436686e9045a 0x2b424f800b047e 0x14e40286ac809b)) (q (w 0x1e621782c50bf9 0x137417c83950d11 0xa0c25d82e312ee 0xc8401981a90936) (w 0x8fc40286b700f2 0x19fc2ff822d0172 0x19ec33386750e82 0xce05c80530a16))) (q (q (w 0x200a029c0e300f9 0xd4427f8095073a 0x188c04984c90ae2 0x12ec17189450dae) (w 0x1f040d4849b0506 0x19d43a080790d76 0x1b5400185030d9e 0x8fc23280330d9a)) (q (w 0x2b424f800b000a 0xce02680530172 0x24608288750d51 0x1adc09080790641) (w 0x19d43a089bb0d5e 0x1e605c80030a16 0x24403c84e30d59 0x2e40298033020a)))) (q (q (q (w 0x2c056849f009a 0x215c02982f48067 0x1a44143878b00fa 0xa0c0b4841c809b) (w 0x6340c4800f0352 0x127c026823f02ea 0x1e7a029c0ad093a 0xcc37c40799046)) (q (w 0x2a2019c0ad093a 0x8fc05c809180ce 0x13435a849f0da6 0x14a049c0ad093a) (w 0x14b413484ff0762 0x24c00f807b05a2 0xdc378823f08ca 0x1274019800b0dce))) (q (q (w 0x18a424d401f815a 0x1c142d984c91016 0x3c1cd8079025a 0x7c082811f0242) (w 0x1ad437880670586 0x1b4c0268037045a 0x127411f84650dce 0x2c00280ad093e)) (q (w 0x9cc1ae401f8066 0x1d440ea4053834e 0x9c40aa84770966 0x9a413187c1005a) (w 0x14c24d84cd0f62 0x484007818d0736 0x1411f84650586 0xdc35740538066))))) (q (q (q (q (w 0xb64452407b8d5a 0x32c360822d1456 0x1b82049c0b9006e 0x26ec0498095944a) (w 0x19fc2ed85b7047e 0x1b3a051c07b0a16 0x28c054c6cd006e 0x127c03e80530147)) (q (w 0x7c019800b015a 0x47c08a80a280a7 0x2c056849f00a6 0x242029c01f0066) (w 0x8fc03d80950126 0x142c33f85db0b6e 0x134009807b8152 0x14005801f00a6))) (q (q (w 0xcc056849d093e 0x126c41282828027 0xb0c1cd800f0352 0x7c029804d00f6) (w 0x2b424f80050016 0x4c232823f0066 0x6343e0826880fb 0x1ec418a800f088e)) (q (w 0x173c24d81a70352 0xd2c2c18409112a 0x13403d82c300fa 0x14005801f00a6) (w 0xcc056849d093e 0x1f60098465047e 0x6a424d85730505 0xb0c22d839b001e)))) (q (q (q (w 0x7c029804d00f6 0x2b424f80050016 0x4c232823f0066 0x10241fb401380fa) (w 0x14c026807b0026 0x140058033003e 0x16056849d093e 0x24c2005c9770da1)) (q (w 0x4e47482a5129e 0xde200fc0550dd9 0x19cc397867f0bfe 0x1c7415f851b121a) (w 0x9143b340338cea 0x14e24e83cc809b 0x1464272895f0af9 0x1f649783be80f7))) (q (q (w 0xa42048c4430a21 0x8ac03040938afe 0x2561c4891680c3 0x592051c0670701) (w 0x54a054c36f03ea 0x1d3c40f40ab848e 0x47c20940ad9132 0xb2c39840af801a)) (q (w 0x1ac4127883a8163 0x1b8c368816302de 0xdc01e86e48167 0x1e60828078816b) (w 0x122205bc2d312a1 0x166a06ec201040a 0xcb410940e58322 0x3e6034800e81eb)))))))) (q (q (q (q (q (q (q (w 0x8fc07980e30ebd 0xe841d183748207 0x9fa084c3c3077a 0x1f2c3384123847e) (w 0x13040ca848482a7 0x21043fc82a482ab 0x6d4515819102ea 0x55e03387a10baa)) (q (w 0x58e0ed83eb134d 0x1f0a0b2c3ef0505 0x1a6a0b3c1d50f9a 0x7fc24440ed81da) (w 0x1e0c06e877f03f6 0xf7206ec50b0ce6 0x21b44ec417d821a 0x1741a0418d8a06))) (q (q (w 0x6c61a787c88337 0x25a024c38d0091 0x1436d40818102 0x7263c3800e836f) (w 0x1c920e9c11b0f0d 0x11640d841db847e 0x29e05387aa8363 0x3a0f5c45912f5)) (q (w 0x8ec27841f1848e 0x1bd400186ea83eb 0x1b0400186be83f7 0x10c020828083ff) (w 0x1bbc00186e48083 0x1bb400186e28407 0x2d605a86ee840b 0x11ca10ac5430dd9)))) (q (q (q (w 0x127423282a50aaa 0x1efc1e14219831e 0x8be15987148457 0x8d60d488eb126d) (w 0x93612a80bd13e9 0x4a12dc463106d 0x1fd4046852f0d7a 0x8640e881cf08ca)) (q (w 0x12e44d14013800a 0x9f428785788433 0x5a427e83e507c2 0x11940fc81670f9a) (w 0x58c0b6425d893a 0x68c4f789a704b6 0x58e24e8465051a 0x233412383b1128d))) (q (q (w 0x5b624e84650666 0x63c1a5800901e9 0x24c415287ad03de 0x1a2a07ac49d08ca) (w 0x146c116890d02ae 0x1bf436886b10df6 0x24c425386db1062 0x1a8a0d1c49d000a)) (q (w 0xd840688097014a 0x217410b86b10dc6 0xebc3e181d50e8a 0x119425883510a56) (w 0xac01386db1062 0x24c40f7818f0046 0xc4c24e82a5000a 0x13f40b240a5864e))))) (q (q (q (q (w 0x59c0b480e902cb 0x2940d1855703f2 0xa940f7849d08ca 0x9cc1fb40a59262) (w 0x9744b0886b0ad2 0x119424e84950932 0x1a8c068806081d3 0x25c36886b10dc6)) (q (w 0x3a410989050722 0x126424a81a7111e 0x63c0158023014a 0xa940ba802703de) (w 0x1436d84651262 0x862011c49d1062 0x27941618859039e 0x210419383ef06a2))) (q (q (w 0x2584435826d04e6 0x9e002849d08ca 0x126411680d101c9 0xfac36886b10dc6) (w 0x21ac013822680c3 0x2134187830d00c2 0x20c400286db08ca 0x16c2013c023093a)) (q (w 0x1ac411680670bb2 0x12540c883130da2 0x12744188465092e 0x2a030c0230606) (w 0xf0c15f83a104c2 0x1d0414b87db077e 0x1262005c0d10c1a 0x2c19e831301ca)))) (q (q (q (w 0x34403381570cca 0x1b4435886e3045a 0x2e24e846507f6 0x73c44a856310b1) (w 0x119423989a302da 0x2964b08005093a 0x25ec37e84491205 0x1b44116835103d6)) (q (w 0x2c2e780a506d2 0xc0c01380610976 0x1b6c24e88310046 0x1542c0400b800a) (w 0x127441389610dda 0x13a44864023800a 0x11cc12a84a7004f 0x1dd40ba85f10d1a))) (q (q (w 0xe7c1df807d0c5a 0x20f202ac2bf01a2 0x18611682bf02ae 0x19b437d86d10d62) (w 0x1b6c24e88270046 0xafc0564023800a 0x14e02980050db6 0x268c10c836901e9)) (q (w 0x12742328859039e 0x1b8c1e284fe80fb 0xc0c0e88055011a 0x9ac1a587ad0432) (w 0x1f424c8213034e 0x14c35885810d06 0x8c24e846508f6 0x14e00286db0df6)))))) (q (q (q (q (q (w 0xc2c3dc8013001d 0x119418180550dc6 0x1bec00286db093a 0x55c33284dc8027) (w 0x24dc0098931094e 0x4e368822d0976 0x7bc0c780090659 0x1af40028931054a)) (q (w 0x1ac400983130382 0x1194029890b0da2 0x1aba009c00b093a 0x1b6c00986cf00c2) (w 0x4e37d800b000a 0x12d41b681350151 0x15ac00289310f5a 0x160424e84651216))) (q (q (w 0x3a029c28f109e 0x1863c580558ec2 0x129c059860f0d45 0x86423981e903e6) (w 0x184186802f004a 0x64402983030052 0x8d4061832d0932 0x1af448586c30ad6)) (q (w 0x1b44376858107c6 0xa3c41486e3109e 0x127423286fb0026 0x2c01180050db6) (w 0x1b8c01b86ec8027 0x4c00f88290047 0x58c002849d0016 0x2e0138254800b)))) (q (q (q (w 0x3a009c84d0391 0x524496811500de 0x3c4200816f0556 0x50407680f8803f) (w 0xea41fd83ca804b 0xbe1628158804f 0xd4201cc57f0071 0x1d0a029c43b0886)) (q (w 0xa4c36d40618566 0x1f6181846880df 0xbb440f874f1421 0xdc3d186fa811b) (w 0x2a60f489f6814b 0x2b621b88e9004d 0x116c38b838b0f49 0x39634286da8167))) (q (q (w 0x3a602e80cd0255 0x1b6a07ac0fd0db5 0x1ffc36d40ef81de 0xd3c22c832e81fb) (w 0x4d612186da8257 0x1c420a4c28f1235 0x7640c941578192 0xaec0ee8301121a)) (q (w 0x18b434787d882b3 0x58c2dd816082c7 0xb5436d4161885e 0x5fe0bf86da82db) (w 0x1b6a0c7c2670db5 0xa2436d41938e12 0x3de07b86da8347 0x1b6a0d3c2690db5))))) (q (q (q (q (w 0x38c36d40e781ce 0x3ae07586da81c7 0x1b6a079c0f30db5 0x60c36d40ff81fe) (w 0x70614286da8307 0x1b6a0e4c2870db5 0x61436d41dd847e 0x6260c486da830b)) (q (w 0x1b6a0f5c2d90db5 0x1f7c36d421385ae 0x8663fd86da842f 0x1b6a113c7e90db5) (w 0x17ac36d42358fce 0x90e43b86da847f 0x1b6a12dc7f10db5 0xbd436d425d8f62))) (q (q (w 0x98e44886da84bf 0x1b6a132c88d0db5 0x219436d42678c4e 0x9ae3db86da84d3) (w 0x1b6a136c87b0db5 0x235436d426f916a 0x9ce3f286da84e3 0x1b6a142c93f0db5)) (q (w 0x1d7436d42878f7a 0xa464d486da8513 0x1b6a149c8bf0db5 0x1a4436d42998aca) (w 0xa8612489fa853b 0x1b6a152ca9b0db5 0x92412742a78ba2 0x36e12480da849f)))) (q (q (q (w 0xb720d7c1af0db5 0xa8c36d42a98492 0x24e04986da8547 0x1b6a157c2490b51) (w 0x1f0436d408f811e 0x40612481008587 0x1b6a124c9330db5 0x40c36d41238246)) (q (w 0x76e0ed86da8207 0x1fca165c7910db5 0x5c00a83bf09de 0x36439e8258802f) (w 0xb3633f85f10cea 0x962167c435077d 0x6ec0d542d182ee 0x12e0a3827f0096))) (q (q (w 0x64a16ac2c50a7d 0x1c7400542d78392 0xdc37d400b8ed2 0x7fe0ff86c485b3) (w 0xb763b487410889 0x187a16fc1771165 0x55432142e182ea 0x9540bb817909da)) (q (w 0x1354433415584b2 0x1a17ac5410a7e 0x24a003c5290ada 0x2cc05640938346) (w 0x94c0f084dc815b 0x662059c2bb0452 0x10bc16a4199807e 0x37619a80dc83c3))))))) (q (q (q (q (q (q (w 0x4f63ac813d14ed 0xafc068807d1469 0xbac177407d8e3a 0xec408f83f885ab) (w 0xbde2d5810885df 0xfc2184c7dd034d 0xc3625e84e7138e 0x1542188c0b9034d)) (q (w 0xa8629487c50542 0xc561c283870ae9 0x1c7a190c1b70d65 0xca625e87830e5e) (w 0xc82196c30f1099 0x251428284bd0066 0xafc52a403385c6 0x662190c77d036e))) (q (q (w 0xe543ac41998446 0xeec26e84db0446 0x6be0d786d0865f 0x15040a6823d0562) (w 0x287c197842b06aa 0x13b433c423d8c2e 0xac40b68929060e 0x60404285c303ee)) (q (w 0x2944368869f0bbe 0x25dc10d82310446 0x75c1dd84a709c2 0x11e40e084a4866f) (w 0x1404210818904e6 0xc84282867f0bfe 0xb8c01986b902d2 0x22c41dc88e28683)))) (q (q (q (w 0x1c7433f85f1056e 0xd1c09e434b8cea 0x5b41a582b1066e 0x1a7c0c0808503ee) (w 0x8c411184d90da2 0x12a41a0821b045a 0x17c4181823d094e 0x1e0c33a871d0cfe)) (q (w 0x141433d86670ce6 0x5a40eb83210d66 0x1092042c0330d72 0xfc241413d8a3a) (w 0x177c2728a610b56 0x1c74458853f0b2e 0x1b2c129403f857e 0x3642d5817b0646))) (q (q (w 0xc5c06a40d98b86 0x1f6c0628339063e 0x88c26b803f059a 0x17fc33a82bf0842) (w 0x1f4c33987830cfe 0x12a435685050cfa 0xeec1d083c0807f 0x26044bb82b70a72)) (q (w 0x69c0e080b90da2 0x7740c48273044e 0x19fc2ff81d7007e 0x19ec33386750e82) (w 0xfe25486ad0a0a 0x62411385390611 0x136421082f903ba 0x1d0433f85ff007e))))) (q (q (q (q (w 0xc8435985050cea 0xcc35c82f302d2 0xfe356808505c6 0x7740c483110781) (w 0x15040a684e70562 0x287c197842b0a76 0x1ab4042803f0c2e 0x199c33a871d0e82)) (q (w 0xc8435985050cf6 0xcc35c816903ae 0x3d4113826e807f 0xb8c01f86770312) (w 0xcc35c816905e6 0xcc4db86a68067 0x1eac4f8403385c6 0x8e411d817902aa))) (q (q (w 0xfe12a825909da 0x243429f84a901a9 0x21638e82bf03ea 0x19fc33a85f100f9) (w 0x3160c286d080fb 0x1e0c3b48aa3007d 0x5363cb85f50bee 0x1b420aac3991519)) (q (w 0x13e4028416d838e 0x38c09a818e80a3 0x61608e829882f3 0x45e08b811b001d) (w 0x1bda036c06d0da1 0x1b4208dc005100e 0x70c36841898946 0x71e1ac81a48387)))) (q (q (q (w 0xbec0ab81fd0c85 0x19fc01a85ff0be2 0x141c45d88750c42 0x18fa01ac0c9057a) (w 0x72412f40cb8196 0x7d60db86f682af 0x28e40280c70145 0x31e22c845b06a1)) (q (w 0x7f605c843707a1 0x3b2113c7b305b1 0xec405740ed82de 0x40e0e48102815f) (w 0xb6200fc28f003d 0xafc151415f82be 0x2e15f800a847b 0x152a012c16f0049))) (q (q (w 0x33c00b42538952 0x33e14a86d0802f 0x1b42119c2330da1 0x127c368417f82fe) (w 0x9be14686d084bf 0x1b420dcc1b90da1 0x1cc368407580ea 0x1c603886d080e7)) (q (w 0x1b42035c06b0da1 0xa2c36841838306 0x7060e086d08517 0x1b420ddc1bb0da1) (w 0x604368419d833a 0x61e0c386d08303 0x1b420d0c1a10da1 0x6fc368406f80de)))))) (q (q (q (q (q (w 0x6f60de86d0837f 0x6aa0e2c1c50da1 0x33c28b41ab835a 0x902146c3ff035b) (w 0x9062a4850709d2 0x96612887b504b1 0x14f421184e90fc1 0x5d423b84a70a82)) (q (w 0x162212cc71d04b2 0x1cc018429584de 0xa2c50640318516 0x8cc038809c8547) (w 0x5439140838106 0x141c01a88bb0cfe 0x3a00ac0c9057a 0x17a42c840358342))) (q (q (w 0x25f4007409d817e 0xa2c039806d0376 0x6ee086846e817f 0x186430483950f35) (w 0x17402b83c90b26 0xc260d0827a856f 0x576507815d028d 0x63618d885b0319)) (q (w 0x1cdc35b803d0d59 0xf5a188c0031322 0xa0413f82e309f6 0x1c641f68747020a) (w 0x3a18bc8850e5e 0xc5a0aec15d00da 0x6d218bc28b08aa 0xaec54b859100be)))) (q (q (q (w 0x260408881130496 0xbb440e82d5045a 0x17fc22a88c108aa 0x1cbc38c867f0bb6) (w 0xc4418b85030ce6 0x2d44c887008227 0x44e403811307aa 0x8e420787af04a9)) (q (w 0x7362e081cd0572 0xa02070c0e1001d 0x81a15cc1a10242 0x81e1d489350712) (w 0x38216ac2bb1499 0x4740a381431246 0x14520a1c86901c3 0xfd402782810ada))) (q (q (w 0x1408e891f051e 0x27a40d5404f8712 0x9f40c482f30ada 0xa3c3ce883104fe) (w 0xa320a3c005023a 0x10fc20b428d8312 0x4ac4ad831186a2 0xc4218bc3a9000a)) (q (w 0x1e4a188c3a908b6 0xcb413a40fb81f6 0x14095831101f6 0x1a8a07dc6f9062e) (w 0xafc2fb801f106a 0x214c18182e084eb 0x1943d085d50676 0x1942fc883480cb))))) (q (q (q (q (w 0x3c400f86a30732 0xc6c13a871d057e 0x7e37c80050dee 0x19606980c101a9) (w 0x10c401f8395032e 0x14fc41784e10912 0x1e0c2be807b0976 0x17dc38e87690bea)) (q (w 0x1ee18d85fb0cce 0xbd40cb806504a9 0x12242768397072a 0x17d43c1872709c2) (w 0x199c2fb871d0ed2 0x212032c31b0bf6 0x1c6c08280d307be 0x6440cb847d0502))) (q (q (w 0x1da42fa8719057a 0x21625f84c10bee 0x14fc060843101a9 0x139402c805f04aa) (w 0x21424381b509da 0x1ec2248065097e 0x1e0c11682bd0636 0x17dc38e87690bea)) (q (w 0x81a02fc5f90baa 0x263c13e4065823a 0x13cc27a84f704b2 0x1e5c2fb805f0ed2) (w 0x1bdc09280650dda 0xa3c32f82bd000a 0xc3c0c5861e80bf 0xeb40a4800e80f7)))) (q (q (q (w 0x3e40b9408589fa 0x119c15581450fea 0x1ec04283cf0f16 0x1da438e803f0172) (w 0x75c2fa85f70f06 0xb8c2b381690842 0x1a1c32f822d00be 0xaf400286f7051e)) (q (w 0x2b202fc6f90d86 0x6240d6407b8752 0x3060398a66815b 0x24d2069c30f0485) (w 0x61c41040d5924e 0x145a07cc25f08ca 0xc342cf414984de 0x23ba0c5c7830e5e))) (q (q (w 0x221c1b184490322 0x6b625e87830e5e 0x6d6176895d0d45 0x2e406189670d85) (w 0xcac0288418840f 0x214416405183a6 0x21616580f703b6 0x74e3af8943001d)) (q (w 0xae07f802b0469 0xc206ac3a901a9 0x83c0d5403187da 0x91c08f878904fa) (w 0x21614e8084823f 0xce427284d51219 0x644181848710a2 0x61c14e81c30a6e))))))))) (q (q (q (q (q (q (q (q (w 0x1844318871d0636 0x4144ec86350ca6 0x4dc09981890f16 0x8c06780050dee) (w 0x1b8c1cf82d907aa 0xbc2011c0ad0802 0x1a8c123827d05c6 0xafc0368075001e)) (q (w 0xb6401180cf011e 0x4ce05684010dc6 0xbf400782e30ec1 0x5b40e1821b0342) (w 0x23c15f81890266 0x1b8c16c8023019e 0x1fb2099c0ad0802 0x4442298375059e))) (q (q (w 0x644ec8707027a 0x17dc38c87410e3a 0x23c15f81330bea 0xb641cf80050dee) (w 0x8c05684010dc6 0x57c3614133819e 0x68410480c3035e 0x17940b681c30f02)) (q (w 0x1437b81330276 0x2b420086e3019e 0x712099c1890046 0x136140827f009a) (w 0x914140819d03a9 0x4ca09bc64902d2 0x156c37e81370302 0x100437182d9073e)))) (q (q (q (w 0x1437b831b015a 0x144a099c0cf0046 0x61c099413b8312 0x118432a8a1882bf) (w 0x1a8c23983030732 0x64411981e90152 0xc6c0c481c302da 0x1bf409b80050dee)) (q (w 0x1437b831b0ab6 0x1b8c067839f05b2 0x1cc01180ad0802 0x17a011c15f0266) (w 0x1404415865f003e 0x1ce200fc4010046 0x2e436180a5058a 0x64c047827305c6))) (q (q (w 0x8b414e878b04ca 0x17e14782d90046 0x29b400c811109bd 0x1a3c1ed8707027a) (w 0xc6c30a86390cd6 0x299400cc39f05b2 0x1b8c16c805f057e 0x8c11680050dee)) (q (w 0x100400f80848047 0x1bf200fc28f0046 0x1b7a00fc01f0236 0x8e25e878306fa) (w 0x17e00f84910df1 0x7d2042c0c5050d 0x7c37c811300be 0x1b0c3aa80a480bf))))) (q (q (q (q (w 0x2e407b80ef0dc6 0x724042801f0df2 0x29410e877e814b 0x2a600f86f905d2) (w 0x17fc15f82231509 0x2a4056c5070cfe 0x1be41ea82150df6 0x63437b40a9803e)) (q (w 0x19cc3c1819107da 0x33e00f86f90a06 0x1be410a89950df5 0x20fa077c3d5003e) (w 0xc4c37b83ed04be 0x1bec00182530e4e 0xf5400f86f9042a 0x178c3048a2109ae))) (q (q (w 0x90420784ed0956 0x19fc2f880a90a92 0x19f43e986730f06 0xf5410a86fb0a0e) (w 0x14f2088c01f0df2 0x22040a584d709ca 0x64437b80cf0636 0xa2c0b681bd04be)) (q (w 0x7c37c82150df6 0x1a8c03a821b07aa 0x7640e685cb0462 0x19fc2f882bf0152) (w 0x19cc3c186750e3a 0xf5410a86fb0a0e 0x4440ba801f0df2 0x414386407581de)))) (q (q (q (w 0x1f4409b851909ce 0x441b940a983ae 0x33e08c8115001e 0xfb42bc89390aed) (w 0x9f414081cf09ee 0xa2c05480cf026e 0x44403a842105c6 0x17fc38e871901de)) (q (w 0x141c33f86750ce6 0x161437d805f0dfa 0x7c1ea86f9042a 0x1e5a03ac0a500bf) (w 0x17fc0e481dd047a 0x1d400185090cfe 0xf5410a86fb00be 0x1bf200fc01f0df2))) (q (q (w 0x6243bb405f900e 0x17e00286f700be 0x6fa026c04d0385 0x17a03ac27b0412) (w 0x203c535405f84de 0x2382052c10f064a 0x26d402483b108b6 0x20c04d800f0422)) (q (w 0x1b0a041c1a10466 0xb8c32e82b90186 0xa2c35186810462 0x8dc1bf897e8137) (w 0x68406182070d86 0x17c404d8233037a 0x604281867f0bfe 0x47409b80bf027e)))))) (q (q (q (q (q (w 0xa6412e409b8516 0x161404d811d035e 0xc4c46e409b8a02 0xa8c2b6819107f2) (w 0x13ec27c84610f02 0x11ca054c11d0516 0x3a05fc4b30302 0x5b2039c06d00e6)) (q (w 0x4da067c1e903de 0x26c145811d017e 0x1bdc28085850152 0x1a040dc88828137) (w 0x5bc16d86a303ee 0xa437182970d86 0x12cc0c084770606 0x47409b85010b0a))) (q (q (w 0x140c33a80a90516 0x14042c280a9017e 0x1bdc145811d026e 0x14042c282150136) (w 0x26e0bf82168053 0x47414c826504ba 0x38c04740a98eca 0x9a40ae40e3822a)) (q (w 0xd2077c1dd0eca 0x38c04782a701e6 0x60c0c740358eca 0x464098800f01e7) (w 0x100c07180ef006a 0xa43b281dd0152 0x6ca014c5010b0a 0x5c054c36b0b22)))) (q (q (q (w 0x21d445d87110216 0x1b8c358824f1146 0x19fc2f885b70bfe 0x5e28586750e82) (w 0x48409140298052 0x26a071c1c10342 0x6ba04dc1c10426 0x5a413d819d04ba)) (q (w 0xa40e081dd0136 0x20a014c5010b0a 0x1a8c039820b02de 0xe2c4b882ef07f2) (w 0xc543d284bb0b9e 0x1b0c048835108b6 0x7443e282e312fe 0x4dc2ff8667039e))) (q (q (w 0xa2c08e867f0cf6 0x14a401481b10a06 0x170c12b4073842a 0x1d642ef892901b2) (w 0xc1409e88cf0776 0x1d0438e878303ae 0x4dc16685ff0be2 0x2b433f86750ce6)) (q (w 0x140c145811d057e 0x1cc37186f70df6 0x7e00f86ec80e7 0x98c0d7407380e6) (w 0xd608e80348107 0x5c039c01f00e6 0x20e0e08082802f 0x1b0a048c72d0691))))) (q (q (q (q (w 0x21415882c30196 0x1b8c35886fb035e 0x5c04181c101c6 0x5e102802900e6) (w 0x109c49480910c41 0xb74276823906b6 0xaf406b894d052e 0x1e0c33f85f10cea)) (q (w 0xdaa014c5030ce6 0x21d4039c22900ba 0x20e32586211176 0x3341b588010bbd) (w 0xb941748159017a 0x19fc2f885ff0106 0x2b628286750e3a 0x972065c4bb149d))) (q (q (w 0x213413d80e5033a 0x70404d864902d2 0x8240de409b83ba 0x1bb2072c27901b3) (w 0x7c35840ef8006 0xa2c018804c821f 0x119419983ed023a 0x5c358803184be)) (q (w 0x5a40b28166809b 0x20fc0fc8465017e 0x140a05fc3ed04be 0x97c05f86fb00fa) (w 0x136077804d002e 0x1b8c02681b7002d 0xafc056864a802f 0xbcc2f68a04809b)))) (q (q (q (w 0x49c13b407d839e 0x2b6140827d0afa 0x12ec4bb81c709b9 0xacc17182e90afa) (w 0x14d43cb82ff0576 0x2552088c22d0a52 0xb7c059833509da 0x25dc26e8397034a)) (q (w 0xb94174857d0976 0x8b4294853505c6 0xef42d189aa8167 0xe840ca86590846) (w 0x195c0d284af0aa6 0x13741cb8395094e 0x1d042ed853512ee 0x19d4116867b0cce))) (q (q (w 0x260415982b105aa 0x44e285867f0bfe 0x177c259899705ed 0x12ec26084bf140a) (w 0xb5408982b10566 0x17fc29480b31302 0x19ec33387410be2 0x176c11688090cea)) (q (w 0x2ce00b850b0cfe 0xfe20885ab007d 0xbe401f817711bd 0x14a400385530562) (w 0x110c3614007845a 0xd4425880070052 0x2024059845b08b2 0x17fc37b811d045a))))))) (q (q (q (q (q (q (w 0x1e0c33f85f10bb6 0x1e00b850b0ce6 0x1c35880d11009 0x1f40564007802e) (w 0x1f655181528053 0x1e01b80070dd9 0x1e0c2bd8809007d 0x19cc2ff85db0be2)) (q (w 0x8b40cf82bf0cfe 0x1c37b86fb0a12 0x13dc0144007802e 0x19fc2ff81108053) (w 0x5c285867b0cce 0x13741698778806f 0xfe25d84cb0ad2 0x30c19581a910f1))) (q (q (w 0x2ce0b788fe815b 0x1a8c0aa82210349 0xfc1a980ad0166 0xacc15e86c300a6) (w 0x1c3cb82b10576 0x19ec333867f0bfe 0x116c22c83510a16 0x1bec00b822d006e)) (q (w 0x161417181ca800f 0x17fc28085350af6 0xde08e850b0cfe 0xcfa01fc5ab0c85) (w 0xfc1ca80590632 0xba417284110eb2 0x67c2bd82cd027a 0x19fc2f885ff057e)))) (q (q (q (w 0x19d433e87d30e3a 0x11641a883530a16 0x5c003803708b6 0x17fc116807c800f) (w 0x142c33f85f10b6e 0x1c12786b1002e 0x9f2001c0030dda 0x7740e4811d0ec6)) (q (w 0x142c33f85ff045a 0x54a001c003002e 0x16dc11686b1147a 0x19fc2ff87970bb6) (w 0x3bc00180170a16 0x47416b40038dc6 0x5e1128a42800f 0x15f201bc8e903f9))) (q (q (w 0x1f5c472403f8196 0x3a029c313066a 0x19202cc06b00e2 0x205a032c3fd0516) (w 0x192c27d86410302 0x514171875f01e2 0x244a18045026e 0x4740328035001a)) (q (w 0xc2ac83fd0516 0x1ac40018637018e 0x129c49e80808013 0xfe405b8059109a) (w 0xea41c584cf05de 0x25a01ac4bb0a52 0x134402c8087041a 0x26d401a80af06a2))))) (q (q (q (q (w 0x16441258642806b 0x22ec085810700ba 0x17c42ff871110ea 0x4bc06e850b0cfe) (w 0x116285867f0b6e 0x1c4443a81070151 0x142c33f85f10bfe 0xb8c01f841080b3)) (q (w 0x2f41e485910366 0x10a402b805d00b2 0x19fc2ff80030752 0xfe285867b0cce) (w 0x102c17180350af9 0xf242c886190366 0x2314181833d00ae 0x1a8c05c80bd019a))) (q (q (w 0xe5c1ca8053008a 0x17fc01f83930732 0x19f43e9867f0b6e 0x14a4285867b0cce) (w 0x26c00a86c30882 0x20a00ac0030dee 0x96c10b80b90562 0x7740e0873f02fe)) (q (w 0x542c286fb009a 0x16200ac0090a02 0x21d4097810b00ba 0xd6285867f0b6e) (w 0xc1d4809b006e 0x23a01bc45908b6 0xfe43a810504e2 0x2e404783e906cd)))) (q (q (q (w 0x1340e080e3007e 0x5406380370df6 0x2600183a90012 0x21340ee81c101e5) (w 0xa6014827c802b 0xfe4141832b03e1 0x2201bc3ed109a 0xda01fc6fb017e)) (q (w 0xea44ce82e301f2 0x142c33f85ff0012 0x5201bc03f0006 0x1e24091800f01fe) (w 0x561f681c101c6 0xde0018009006e 0x77c3d5803b06f5 0xbfc54e80a10536))) (q (q (w 0x1e5c09685b11456 0x16dc2ff822d100a 0x19c285867f0bb6 0x11616280a28077) (w 0xc31b803b0d61 0x1e240094037806e 0xa2c08e83ed0182 0xea4358800907fa)) (q (w 0x213402a40138006 0xfc026801280a7 0xff407b83668027 0x54004403f8752) (w 0x1b0a004c0030026 0xafc15e86fb12d2 0x19fc2ff87970027 0x11641a8803f0a16)))))) (q (q (q (q (q (w 0xdc004800308b6 0x1eac54b40158d62 0x2a7414d81df0402 0x1e5c2d88a2b05fe) (w 0x5201bc805045a 0x261a004c0090076 0x8e4030401587d2 0x14a42de80c68077)) (q (w 0x1c4201fc0390afe 0xa5202ac5ff0be2 0x24451b40598312 0x186411d82390792) (w 0xf9c172809080c3 0x12dc15440659186 0xa7c2bf80c70542 0x1ae00287350072))) (q (q (w 0x1f6157810101a9 0x2063a1836b043d 0x50a041c26f0275 0x21e08e83ff051e) (w 0x4740a384fd009d 0x252403e404f87fe 0x141d483fb1172 0x8b425e890280fb)) (q (w 0xfc37e80918892 0x1b8c00286f71026 0x25c02c86e2812f 0xafc23840598846) (w 0x3ec37e40978892 0x22e405c8813012e 0x16437186fb07f6 0x19c2cc40598846)))) (q (q (q (w 0x25e127822d0d62 0x25c01fc03f0df9 0x6240a440978846 0x228c1e4812e8137) (w 0x1a7411185df0b6e 0x1aac3b8803b0576 0x1ac412782ed08e2 0x6643cf40a3897a)) (q (w 0x17fc02a86df0652 0xd7c26d866b0cc2 0x115c01d826114ea 0x56c05182ed081a) (w 0x25c29a84bd049e 0x4da01dc0050dee 0xa7c0f9826f002a 0xec37e87350072))) (q (q (w 0x6d200ac423012e 0x21c0d6816f0bea 0xe61ff811d051e 0xa3400286f7007e) (w 0x562118059002a 0x36002800d023d 0x1437b82bf0299 0x20201dc6fb049e)) (q (w 0x14c0eb82370022 0x15b409b82b904fa 0x1fdc17d401187d2 0x8cc0c082e302da) (w 0x5b2014c1370052 0xf9c03881870436 0x440148105109a 0x144c28b845d0d46))))) (q (q (q (q (w 0x23437e826f0312 0xafc358824f0076 0x1bdc02c80150df6 0xe437b4011800a) (w 0x13c37e4015800a 0x46008828d002a 0x1d0a00ac07d0dc5 0xbb4238845700c2)) (q (w 0xaf437d806b0dfa 0x1ac4213842d085e 0x5406d84230d86 0x217a00ac0110846) (w 0xc2c06386fd05da 0x112400980050dee 0x1b8c4098027051a 0xb9c17581a48027))) (q (q (w 0x19844c082c71112 0xa3c0d685f50bce 0x35c1ff822d023a 0x1437b86fd057a) (w 0x10bc37d806b051a 0x4c21186c3085a 0x462118011002a 0x4ba009c4e70e41)) (q (w 0xbec180812900e6 0x1be200ac5f70b5e 0xb2416840118022 0xa6183819a804f) (w 0x163201dc5ef0d59 0xa201fc3a30742 0x272014c3070456 0x8a411186430eda)))) (q (q (q (w 0xb742fb880d0602 0x1cbc00983bc80a7 0x4e2d785ad0e82 0x113c22b83750fdd) (w 0x2034262817b0bee 0x15c02e85910b8e 0xaec068812f1146 0x16608b838880ab)) (q (w 0x12f427081ad0cc1 0x2541d8802480d7 0x15402b8052804b 0x1bdc1768013025e) (w 0xfec37180d1000a 0x17434940138d62 0x1ac40688013060e 0x1be400883fb0dc6))) (q (q (w 0x163c37d40138dfa 0x15642383c280a7 0x16c4551822f014d 0x176c2f887410e1e) (w 0x25dc33586630b6e 0x1b8c0688029045a 0x1437b84bd07f6 0x1e0c3b583bc8053)) (q (w 0xcc42d785ad0e82 0xa402bc693025e 0x1b8c358806701a2 0x1437b84bd07f6) (w 0xef401f88c88053 0x16bc2d987410c22 0x193201fc06700aa 0xf0c0848331032e)))))))) (q (q (q (q (q (q (w 0xa437e4055872a 0x4e37c80110026 0x1b8c029857f0105 0x1be41fd80110d62) (w 0x15c01f40298026 0x229c06387a50976 0x4bc2d782dd0562 0xfe06880670afe)) (q (w 0x1ac437186f700a6 0x441fd80130052 0x1be2009c6f9000a 0x14e00980298136) (w 0x5202bc57f00f5 0xafc36180c90b2e 0x17637d801101f6 0x8b403c809112ad))) (q (q (w 0x19c00286f70dfa 0x1c635880530df2 0x1ce03387d50c59 0x13ac4bb818b0cc1) (w 0xef402a84ef09ce 0x1bf425e822d00e6 0x1437b86e3049e 0x44009805300e2)) (q (w 0x1b8a02ac6b10df2 0x1bdc0958057007e 0x1ac201fc6b1000a 0x14c02a803f00ba) (w 0x15e37c80110026 0x1bec02b858f0dc5 0x1be400886b1007e 0x4602a80530026)))) (q (q (q (w 0x4e008828d0df1 0x47414781ad0f31 0x1bf401c86c3057a 0x4c00283ff0dee) (w 0x4402786f90022 0x18cc50440118df2 0xe7c22a8a4b0d2e 0x32403080b08027)) (q (w 0x1134229835f057e 0x191c3b4800b0b2e 0xe615f80c9002a 0x5403284a90015) (w 0x5ec128400b857e 0xf244e981510b5e 0x10cc30c85c70fd6 0x33401c82bf0bba))) (q (q (w 0x1134229800b017a 0xe62ce8300802b 0x10442ef851f0f9d 0xf2401c82290446) (w 0x4142df40398b4a 0x140dd86f6807f 0x4408786ed0d86 0x17c37640538df2)) (q (w 0x15637d80110df2 0x186407486050f51 0x112c1cb85ad0c16 0x7b40f2808b0f2a) (w 0x15e033831b097a 0x129c4d7866110e5 0x15fc39a862f08a2 0xc6c02b86fd0a52))))) (q (q (q (q (w 0x8b416c80050dee 0x1bec22080110dda 0x1bb4029810d0df2 0x4408780550022) (w 0x156202809a80a7 0x1bb416c80530dc5 0x43400a40538022 0x14c1db80110dda)) (q (w 0xe405e800a802b 0xd141cb84a9021a 0x14c15f80150686 0x1bdc00886ed0636) (w 0xada005c6f9000a 0x1c4c31a80bd0c22 0xedc086817d0c8e 0x1bdc18d8053057e))) (q (q (w 0x4437686f9000a 0x285c12640158016 0xc04486882f09ae 0x17fc2f8871d0ca6) (w 0x1c1c31c86310c6a 0xc7415f851d074a 0x191c05e803880af 0x541cb84a9021a)) (q (w 0x2c18d82bf00ae 0x14c37c80050dee 0x27a005c0110dda 0x2c00886ed057e) (w 0x44087400b80a6 0x1014014400b8016 0x560058011024a 0x16c401381950c89)))) (q (q (q (w 0x6405285db0be2 0x8b4371839f01a2 0x4437686f7002a 0xafc00586f9000a) (w 0x16008810f00a6 0x177c1e488611179 0xacc11180cd017a 0x196c44d803505aa)) (q (w 0x140c33f85ff05da 0x2e35886fd000a 0x1bea008c0b50e01 0x140048215009a) (w 0x1ea2005c6b10016 0xe4c45b4015863e 0x1bf200cc4db09ba 0x1bf2013c0050006))) (q (q (w 0x52014c6ed0012 0x177c30385910792 0x140c33e87d30bc2 0x1b2400486c0802b) (w 0x7c01886f6806b 0x7c00540318016 0x11240c88a288073 0x8c31e83290626)) (q (w 0x14281867305da 0xc4005811d0516 0x19bc36140238072 0xa40024031800a) (w 0x8c01c804d87aa 0x2ac19383508047 0x23ec007872b1096 0x240a0802500d2)))))) (q (q (w 0x5bc08e80ed000a 0x1e3400240258016 0x1bdc0d480508073 0x9406181390072) (w 0x1a8c076816f01c2 0x24176803112ba 0x19fc2ff800b023a 0x13400280230a0a)) (w 0x4b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17114497145),(2,983093),(3,118210251923508),(4,17114521721),(5,1245237),(6,1121514517064474665),(8,1035945570361876582),(9,4686036001306335420441),(10,2454426603079527151043783394738180),(11,68727597277225),(12,111227079015749491551486060),(15,1753241),(17,434216),(18,14497275957),(19,14228111413),(20,8456708182),(21,1121514519010517044),(23,562972495356043286),(25,860271100101074968),(26,702630819223224348),(27,96724986586620066609119238),(29,7822122132365992763416),(30,139102516093015),(31,5571132905584802865160),(32,104465953792135),(34,563016476626493465),(36,15436669071),(37,4726370955357693946451665618149526),(39,140204444410009),(42,1121513969187749928),(44,7969961829225024659588),(45,1261030437598470149),(53,534855083523165993969683922992),(54,84121834545192),(55,136901613223976),(58,70124671235668553455927336),(66,101165002293288),(68,4219246330294658315468693994274948),(70,69827377815612),(71,101165137297460),(73,140204713123892),(77,16711876648),(98,11073388584),(103,8744801627218558124072),(105,968391028141760564),(108,57733181584612007210975272),(113,118206560108584),(114,57733181584610906826932264),(115,86321663205428),(117,117107988783156),(122,117108525670452),(123,117108257234996),(126,136901949571124),(129,109411675840564),(135,1753112),(141,16711147607),(145,101166211055668),(154,12013690932),(158,1711436583985127484),(167,17047216301),(168,270238519308501000),(171,1143998428059172916),(176,4612068857383009550348),(177,15938549880221713530900),(180,17114325164),(181,14093884498194371297303),(182,8560118009300698333224),(188,828752501658509364),(194,118209245290548),(196,16712015912),(199,828760198978109492),(201,104465953898548),(206,11745419304),(208,11208286248),(209,16711622708),(211,846774597487591476),(215,12616892456),(219,1892404),(223,8560118009300832780328),(224,12415565864),(225,8560118003803140194344),(228,12416393268),(233,65289927318509558187573380),(238,1466420),(240,1711436586065502237),(241,1711436584051908637),(245,139100905775156),(253,1144031967324389497),(255,1117010369560412188),(257,1035945576267456614),(260,12819341489),(268,136901815468084),(275,1531271707766267929),(287,140754200363060),(292,959367887646138420),(302,139100905914420),(306,1148519071593185332),(307,101166815035444),(309,828760197904244788),(310,1022420481855488052),(312,117107988676660),(313,101166680875060),(322,828760198508224564),(324,990910129816936500),(328,1121513416210751540),(329,1153060607123234868),(334,10268745780),(338,139098758258740),(342,544974042382540825),(352,175924880678941),(353,86321663098932),(364,8322211925),(388,855785096216633384),(477,4095641104608263618604),(539,139103053717710),(559,963853893275656326),(717,216195324652494868),(723,3252501),(730,3514649),(731,3547417),(735,1771072098453726347272),(742,3252519),(747,544961945942655001),(749,3547433),(751,217707194990636),(754,1044959372592316565),(761,126457864577158),(767,3547457),(789,153941761531924),(805,8120680508),(813,8523817020),(844,140754200223897),(876,69827377725500),(910,3416445),(917,17047478477),(919,3383679),(928,3416405),(933,28723101744),(954,3514709),(965,10268893316),(967,860279341270245384),(971,21475328041),(1026,66523205148692),(1028,1333122117772058631),(1048,136904768675993),(1049,175930383654953),(1052,12544348966810663755796),(1062,14429642884),(1082,66522131382292),(1097,954848893111279751),(1112,208915598639163),(1118,66522131382280),(1125,175930384293947),(1129,1333088032240345093),(1160,101166210342935),(1242,16040902799),(1294,97318457409577),(1309,8523817001),(1322,21476401212),(1328,1612356293946564646),(1341,89471357796387604540751878),(1347,66526292287513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2609013 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x140118a3b004d 0x7c005802507fa 0x4740ab40058016 0x34c02c84368017) (w 0x1bec1fe83a90512 0x21200fc01f000a 0x8e0e080e304e2 0x1bec01e801f0d5e)) (q (w 0xa4c3614025800a 0x8a013c0050b06 0x244443a4023800a 0x97405c819d0c96) (w 0x7040d780850562 0x9600286fb004a 0x1e5a018c01f0d61 0x1bdc0508015056a))) (q (q (w 0x2014096883300b6 0x19c1db82c1036e 0x142c33f85b70bfe 0x242808027000a) (w 0xa437d80250062 0x175a00ac6fb007a 0x3d40f581a702ea 0x202401b4027800a)) (q (w 0x19fc05d85ff0bb6 0x1b04116850b100a 0x6dc0ee8011004e 0x9400a86af045a) (w 0x1437d803d003e 0x5600681d28023 0x7e0ee81a30056 0x7a008c0110df1)))) (q (q (q (w 0x14011801107f6 0x1d40d08270803f 0x3140ee81af010a 0x8e002818900de) (w 0x4400f811b0dd9 0x7c04986fc803f 0x4600280110df6 0x63a00fc26d08e5)) (q (w 0x96002813501d6 0x9e00281c90d61 0x2e00280f70015 0x2c019884d0325) (w 0x440ee80270492 0x2600286ed0012 0x2600483d5021d 0x6fc0e182090081))) (q (q (w 0x2e00281a10382 0x19fc2db862b04fd 0x9400781a10a0e 0x2e40ee8249018a) (w 0x9600281c1010a 0xab453d848102d5 0x400e801b11a6 0x2842d385cd01be)) (q (w 0x20cc46588bd0bbe 0x176c2ff8805002e 0x142c339872f0cfe 0xedc000c00500ce) (w 0xa4012815b0022 0x401a40178012 0x441db8017008a 0x945438009004a))))) (q (q (q (q (w 0x8c000c6f90012 0x23c0ba803e8013 0x140d1829101ea 0x7741fd8014802f) (w 0x1bb400ac0050346 0x68c0ee82490012 0x1b0a00dc0050002 0x19c0868017005e)) (q (w 0x54008822d021e 0x68c0ee82490012 0x6002801b0002 0x5b40f380cf003d) (w 0x1bb2004c005018a 0x140ee401185b2 0x5e0028218802b 0x8fa00dc00501f9))) (q (q (w 0x1412e401d800a 0x8e0028266803f 0x9ca012c00504d5 0x141424027800a) (w 0xae002829c8053 0x24a017c0050549 0x140474031800a 0xd600281b68067)) (q (w 0x40a01bc0050245 0x140734039800a 0xfe00281a2807b 0x312020c0050585) (w 0x141324045800a 0x14600281c0809b 0x5e2029c0050309 0x140d74057800a)))) (q (q (q (w 0x16e002808480b3 0x1a02ec00501c5 0x402a4005800a 0x1ad400186b8800f) (w 0x17e00181fa80ab 0x18637e80030df1 0x4142ff8a5504f9 0x5428388750cfe)) (q (w 0x16c05c80590562 0x15c007406580a2 0x15e02880450056 0xac400086d900a9) (w 0x15602e805700b2 0x54014803d001d 0x1b8a014c05100b6 0x196c35c403d8002))) (q (q (w 0xac4000800300ca 0xe02e805700b2 0x9ec426802101c9 0x1c0c00f819d0046) (w 0x16402280150006 0x152001c05100b6 0xa402b80010076 0x19437c402380ba)) (q (w 0x1bea001c0030046 0x11403a819d003e 0x62402c801500a2 0x139c0f040238006) (w 0xee3a0871d1072 0x1dc02485f30131 0x15b400483f90042 0xd400d804d0412)))))) (q (q (q (q (q (w 0x7402e805700b2 0x14402d85e509f2 0x2602281890002 0x26d435184a70031) (w 0x15f403184790976 0xfa4096802d0042 0x24082884d04f2 0x1fc2db803b0cc6)) (q (w 0x1b0c217816102c6 0x16040b880230d62 0x17940ce84f3003e 0x26c0c4801d00ea) (w 0x54000803d0006 0x1641588045006a 0x15c028805b0172 0x44001c05d0052))) (q (q (w 0x23402f4009807a 0xac401a80010406 0x46004800300b2 0x1b40d080d90611) (w 0x144022801500ae 0x4c01e401980b2 0x1bc401a86ff0012 0x4400c86b50006)) (q (w 0x1040b483088027 0x14402d8015004e 0x4e00880130e0a 0x117c13f819114c1) (w 0x15040f184a90776 0x1a3409e88b10a7e 0x10bc01d87750c9e 0x4c0ff8893044e)))) (q (q (q (w 0x1bfc37880190d6a 0xd400a80010022 0x16c05c80590562 0xf4004800300a2) (w 0x15c00180068013 0x16402281890016 0x213401940038012 0xa003c015004a)) (q (w 0x182004c6f91476 0x1bf2000c0090002 0x222004c0010062 0x5cc1c98a1d0e56) (w 0x53c1fb80470086 0x3c01b804b00d6 0xffc00280530072 0xac418878b005e))) (q (q (w 0xc400486f70d62 0x1c116800d002a 0x401f80350006 0x160434c86b0800b) (w 0x1ac2002c0050002 0x160008005009e 0x9ec2da82e30e95 0x166c0338191025e)) (q (w 0xc1168015000a 0x401f80070172 0x5d400b4005821e 0x9fa003c5bf0562) (w 0x8b400a801b0f1e 0xc000803f00ce 0x1c0a84009800a 0x140338009020a))))) (w 0x8003045a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h16 h28 h32 h36 h44 h48 h52 h56 h58 h59 h64 h91 h96 h112 h114 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2609013 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1140 21),Z2265,Z3620⟩,⟨Z284,(R (R u91 Z1392 91) u123 123),Z2613,Z3866⟩,⟨Z506,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z3052,Z4152⟩,⟨(R u114 Z922 114),Z1983,(R (R (R Z3314 u96 96) u112 112) u120 120),(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1190 32),Z2325,Z3680⟩,⟨(R u1 Z408 1),(R u85 Z1475 85),Z2682,Z3900⟩,⟨(R u91 Z558 91),Z1782,(R u57 Z3117 57),(R u91 Z558 91)⟩,⟨(R u91 Z970 91),(R u57 Z2070 57),Z3388,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1268 121),Z2374,Z3756⟩,⟨Z465,(R u32 Z1514 32),(R u56 Z2813 56),Z3951⟩,⟨Z613,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z3184 u58 58) u64 64),Z613⟩,⟨Z1038,(R Z2142 u58 58),Z3489,Z1038⟩⟩,⟨⟨Z158,Z1331,Z2488,Z3826⟩,⟨Z486,(R Z1550 u96 96),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4114⟩,⟨(R Z697 u16 16),(R u101 Z1932 101),(R (R Z3236 u59 59) u64 64),(R Z697 u16 16)⟩,⟨(R u21 Z1083 21),Z2197,Z3524,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),(R (R Z2275 u100 100) u112 112),Z3641⟩,⟨(R Z298 u69 69),(R u91 Z1424 91),(R (R Z2619 u52 52) u59 59),Z3875⟩,⟨Z516,(R (R Z1737 u33 33) u50 50),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z516⟩,⟨(R u114 Z927 114),(R u101 Z1995 101),Z3318,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z68 65),(R u56 (R u32 Z1197 32) 56),Z2339,Z3712⟩,⟨Z429,(R u85 Z1488 85),(R u56 Z2767 56),Z3922⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1810,(R u121 Z3132 121),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u91 Z982 91),(R u121 Z2093 121),Z3417,(R u91 Z982 91)⟩⟩,⟨⟨(R u65 Z127 65),Z1288,Z2382,Z3773⟩,⟨Z471,Z1518,Z2849,Z3960⟩,⟨Z617,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3198,Z617⟩,⟨(R u21 Z1044 21),Z2154,Z3496,(R u21 Z1044 21)⟩⟩,⟨⟨Z172,(R Z1339 u122 122),(R u114 Z2579 114),Z3830⟩,⟨Z492,(R u32 (R u15 Z1561 15) 32),(R u57 Z2925 57),Z4122⟩,⟨(R u15 Z737 15),(R u101 Z1937 101),Z3245,(R u15 Z737 15)⟩,⟨(R u85 Z1106 85),Z2203,Z3564,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1167 85),(R u37 Z2285 37),Z3656⟩,⟨Z396,Z1434,Z2636,Z3880⟩,⟨(R u15 Z525 15),(R (R Z1760 u97 97) u100 100),(R (R Z3099 u122 122) u123 123),(R u15 Z525 15)⟩,⟨Z936,(R u101 Z2000 101),Z3325,Z936⟩⟩,⟨⟨Z87,(R u56 (R u32 Z1202 32) 56),Z2349,Z3718⟩,⟨(R u65 Z447 65),Z1500,(R u114 Z2796 114),(R (R Z3931 u48 48) u112 112)⟩,⟨Z592,(R u36 Z1819 36),(R u121 Z3144 121),Z592⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2106 121),Z3434,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z139,Z1305,Z2399,Z3787⟩,⟨Z475,Z1533,(R (R Z2855 u117 117) u120 120),(R (R Z4025 u48 48) u112 112)⟩,⟨Z650,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3207 u122 122),Z650⟩,⟨(R u85 Z1062 85),(R Z2168 u122 122),Z3506,(R u85 Z1062 85)⟩⟩,⟨⟨Z179,(R u91 Z1373 91),(R (R u114 Z2588 114) u122 122),Z3854⟩,⟨Z498,(R u91 Z1592 91),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4130⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1958,Z3252,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u85 Z1110 85),(R Z2217 u123 123),Z3570,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1180,(R u101 Z2313 101),Z3665⟩,⟨Z403,Z1447,(R Z2644 u123 123),Z3884⟩,⟨(R u91 Z546 91),(R u36 Z1772 36),Z3105,(R u91 Z546 91)⟩,⟨(R (R Z957 u17 17) u27 27),(R u56 (R u36 Z2030 36) 56),Z3333,(R (R Z957 u17 17) u27 27)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1242 57),Z2362,Z3724⟩,⟨Z459,Z1507,(R (R Z2803 u117 117) u120 120),Z3939⟩,⟨Z605,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3178,Z605⟩,⟨Z1022,Z2135,Z3454,Z1022⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1314 u28 28) u58 58),Z2420,Z3817⟩,⟨Z479,Z1545,(R u56 Z2875 56),Z4039⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1908 37),Z3231,(R (R Z670 u69 69) u79 79)⟩,⟨(R u21 Z1077 21),(R (R Z2193 u44 44) u59 59),Z3514,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z191 u100 100),(R u91 Z1384 91),(R (R u114 Z2593 114) u122 122),Z3861⟩,⟨Z502,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z2942 121),(R (R Z4138 u48 48) u112 112)⟩,⟨Z897,(R u37 Z1970 37),(R Z3260 u123 123),Z897⟩,⟨Z1129,(R Z2222 u123 123),Z3616,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1142 21),(R (R Z2270 u100 100) u112 112),Z3632⟩,⟨Z285,(R (R u91 Z1393 91) u123 123),(R (R Z2615 u52 52) u59 59),Z3868⟩,⟨Z507,Z1712,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4165⟩,⟨Z923,(R u101 Z1985 101),(R (R (R Z3315 u96 96) u112 112) u120 120),Z923⟩⟩,⟨⟨(R u65 Z64 65),(R u56 (R u32 Z1191 32) 56),Z2329,Z3707⟩,⟨(R u1 Z414 1),(R u85 Z1478 85),(R u114 Z2688 114),(R (R Z3909 u48 48) u112 112)⟩,⟨(R Z560 u79 79),Z1784,(R u57 Z3118 57),(R Z560 u79 79)⟩,⟨(R u91 Z971 91),(R u57 Z2074 57),Z3408,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1271 121),Z2375,Z3763⟩,⟨Z466,(R u32 Z1515 32),(R u56 Z2814 56),(R (R Z3952 u48 48) u112 112)⟩,⟨Z614,(R u37 Z1873 37),Z3188,Z614⟩,⟨Z1039,(R (R Z2143 u44 44) u58 58),Z3491,Z1039⟩⟩,⟨⟨(R u36 Z159 36),(R Z1336 u122 122),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3827⟩,⟨Z488,Z1553,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z4115 u48 48) u112 112)⟩,⟨Z718,(R u101 Z1933 101),Z3239,Z718⟩,⟨(R u21 Z1085 21),Z2198,Z3525,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1158 85),Z2276,Z3652⟩,⟨(R Z323 u5 5),(R u91 Z1428 91),Z2626,Z3876⟩,⟨(R u15 Z517 15),(R u114 Z1755 114),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R u15 Z517 15)⟩,⟨(R u114 Z928 114),(R u101 Z1996 101),Z3319,(R u114 Z928 114)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1199 32),Z2346,Z3713⟩,⟨(R u65 Z434 65),(R u85 Z1490 85),(R u56 Z2768 56),Z3923⟩,⟨(R (R Z589 u28 28) u44 44),Z1811,(R u121 Z3137 121),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z985 u81 81),(R u121 Z2096 121),Z3420,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z128 65),Z1293,Z2394,Z3774⟩,⟨Z472,Z1519,Z2850,Z4017⟩,⟨(R u15 Z619 15),(R u101 Z1889 101),Z3199,(R u15 Z619 15)⟩,⟨(R u21 Z1046 21),(R Z2164 u122 122),Z3500,(R u21 Z1046 21)⟩⟩,⟨⟨Z173,(R u91 Z1369 91),(R u114 Z2580 114),Z3832⟩,⟨Z495,(R u32 Z1562 32),(R u57 Z2926 57),Z4123⟩,⟨(R u15 Z743 15),(R u101 Z1938 101),Z3246,(R u15 Z743 15)⟩,⟨(R u85 Z1107 85),Z2205,Z3566,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1168 85),(R u37 Z2287 37),Z3658⟩,⟨Z400,Z1435,Z2639,Z3881⟩,⟨(R u15 Z530 15),Z1765,(R (R Z3100 u122 122) u123 123),(R u15 Z530 15)⟩,⟨Z942,Z2011,Z3327,Z942⟩⟩,⟨⟨Z88,Z1220,(R Z2351 u48 48),Z3719⟩,⟨(R u65 Z449 65),(R u32 Z1501 32),(R u114 Z2797 114),Z3933⟩,⟨Z595,(R u36 Z1822 36),(R Z3155 u117 117),Z595⟩,⟨(R (R Z1013 u28 28) u52 52),(R u121 Z2109 121),Z3436,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z141,(R (R Z1310 u28 28) u58 58),(R u15 Z2400 15),Z3789⟩,⟨Z476,Z1536,(R (R Z2856 u117 117) u120 120),Z4031⟩,⟨Z651,Z1905,(R Z3209 u122 122),Z651⟩,⟨(R u85 Z1066 85),(R Z2169 u122 122),Z3508,(R u85 Z1066 85)⟩⟩,⟨⟨Z181,(R u91 Z1375 91),(R (R u114 Z2589 114) u122 122),Z3858⟩,⟨Z499,(R u91 Z1597 91),(R u121 Z2939 121),Z4131⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u37 Z1959 37),Z3257,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u85 Z1111 85),(R Z2219 u123 123),Z3613,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1182,(R u101 Z2316 101),Z3666⟩,⟨Z404,(R u21 Z1449 21),(R Z2646 u123 123),Z3885⟩,⟨Z547,(R u36 Z1773 36),(R u57 Z3106 57),Z547⟩,⟨(R (R Z962 u17 17) u27 27),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3337,(R (R Z962 u17 17) u27 27)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1245 57),Z2365,Z3742⟩,⟨Z460,(R u32 Z1511 32),Z2806,Z3943⟩,⟨Z606,(R (R u36 Z1841 36) u52 52),(R (R Z3179 u58 58) u64 64),Z606⟩,⟨Z1025,(R (R Z2138 u44 44) u58 58),Z3458,Z1025⟩⟩,⟨⟨Z155,Z1325,Z2425,Z3818⟩,⟨Z480,Z1546,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z4041 u48 48) u112 112)⟩,⟨Z671,(R u37 Z1910 37),(R (R Z3232 u59 59) u64 64),Z671⟩,⟨(R u21 Z1078 21),(R (R Z2194 u44 44) u59 59),Z3515,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z192 u100 100),(R (R u91 Z1389 91) u123 123),Z2594,Z3862⟩,⟨Z503,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u121 Z2943 121),(R (R Z4139 u48 48) u112 112)⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1971 37),(R Z3262 u123 123),(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1130 21),Z2252,Z3617,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1144 21),(R (R Z2271 u100 100) u112 112),Z3635⟩,⟨Z287,(R u91 Z1422 91),(R (R Z2616 u52 52) u59 59),Z3872⟩,⟨Z512,(R u36 Z1723 36),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4166⟩,⟨(R u114 Z924 114),(R u101 Z1986 101),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1193 32),Z2335,Z3708⟩,⟨(R u1 Z420 1),(R u85 Z1481 85),(R (R Z2698 u100 100) u120 120),Z3915⟩,⟨Z565,Z1785,(R u57 Z3124 57),Z565⟩,⟨Z972,(R u57 Z2076 57),Z3412,Z972⟩⟩,⟨⟨(R u65 Z118 65),(R u121 (R u91 Z1274 91) 121),(R Z2376 u112 112),Z3765⟩,⟨Z469,(R u32 Z1516 32),(R u56 Z2815 56),Z3958⟩,⟨Z615,(R u37 Z1875 37),Z3192,Z615⟩,⟨Z1040,Z2145,Z3493,Z1040⟩⟩,⟨⟨(R u36 Z160 36),(R Z1337 u122 122),(R u121 (R u114 Z2516 114) 121),Z3828⟩,⟨Z489,(R u32 (R u15 Z1556 15) 32),(R u57 Z2923 57),Z4117⟩,⟨Z719,(R u101 Z1934 101),Z3240,Z719⟩,⟨(R u85 Z1103 85),Z2200,Z3560,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1159 85),(R u37 Z2278 37),Z3653⟩,⟨(R (R Z352 u69 69) u79 79),(R u91 Z1429 91),Z2627,Z3878⟩,⟨(R u15 Z519 15),(R u114 Z1757 114),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u15 Z519 15)⟩,⟨(R u114 Z929 114),(R u101 Z1997 101),Z3321,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z70 65),(R u56 (R u32 Z1200 32) 56),Z2347,Z3715⟩,⟨(R u65 Z441 65),(R u85 Z1493 85),(R u56 Z2769 56),Z3929⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z1813 u97 97) u100 100),(R u121 Z3138 121),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨Z989,(R u121 Z2100 121),Z3432,Z989⟩⟩,⟨⟨(R u65 Z129 65),Z1294,(R u15 Z2395 15),Z3784⟩,⟨Z473,Z1520,Z2851,Z4023⟩,⟨(R u15 Z621 15),(R u101 Z1891 101),(R Z3205 u122 122),(R u15 Z621 15)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2166 u122 122),Z3501,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z175,(R u91 Z1370 91),(R u114 Z2583 114),Z3833⟩,⟨Z496,(R u32 (R u15 Z1563 15) 32),(R u57 Z2927 57),(R (R Z4124 u48 48) u112 112)⟩,⟨(R (R u15 Z748 15) u16 16),(R u101 Z1939 101),Z3247,(R (R u15 Z748 15) u16 16)⟩,⟨(R u85 Z1108 85),Z2207,Z3568,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1170 85),(R u101 Z2310 101),Z3660⟩,⟨Z401,Z1440,(R Z2641 u123 123),Z3882⟩,⟨(R u91 Z541 91),(R u36 Z1770 36),(R (R Z3101 u122 122) u123 123),(R u91 Z541 91)⟩,⟨Z943,(R u56 (R u36 Z2017 36) 56),Z3328,Z943⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1230 u96 96) u120 120),(R Z2353 u48 48),Z3721⟩,⟨(R u65 Z450 65),(R u32 Z1503 32),(R u114 Z2798 114),Z3937⟩,⟨Z598,(R u36 Z1825 36),Z3158,Z598⟩,⟨(R (R Z1014 u28 28) u52 52),(R Z2112 u97 97),Z3437,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z149,(R (R Z1311 u28 28) u58 58),(R u15 Z2401 15),Z3791⟩,⟨Z477,Z1543,(R u56 Z2862 56),Z4032⟩,⟨(R (R Z666 u69 69) u79 79),(R u37 Z1906 37),(R Z3210 u122 122),(R (R Z666 u69 69) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2170,Z3510,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z184,(R u91 Z1378 91),(R (R u114 Z2591 114) u122 122),Z3859⟩,⟨Z500,(R (R Z1603 u79 79) u96 96),(R u121 Z2940 121),Z4132⟩,⟨Z883,(R u37 Z1960 37),(R Z3258 u123 123),Z883⟩,⟨(R u85 Z1112 85),(R Z2220 u123 123),Z3614,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1187 32),(R u101 Z2320 101),Z3668⟩,⟨Z405,(R u21 Z1452 21),(R u114 Z2675 114),Z3886⟩,⟨(R u91 Z548 91),(R u36 Z1774 36),(R u57 Z3111 57),(R u91 Z548 91)⟩,⟨(R u91 Z967 91),Z2064,Z3339,(R u91 Z967 91)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1256 u17 17) u27 27),Z2372,Z3746⟩,⟨Z462,(R u32 Z1512 32),(R u56 Z2811 56),Z3944⟩,⟨Z609,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z3180 u58 58) u64 64),Z609⟩,⟨Z1036,(R (R Z2140 u44 44) u58 58),Z3467,Z1036⟩⟩,⟨⟨(R u36 Z156 36),Z1326,(R (R Z2430 u79 79) u112 112),Z3823⟩,⟨Z481,(R Z1547 u96 96),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4043⟩,⟨(R Z692 u16 16),(R u37 Z1911 37),(R (R Z3233 u59 59) u64 64),(R Z692 u16 16)⟩,⟨(R u21 Z1080 21),(R (R Z2195 u44 44) u59 59),Z3519,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z193 u100 100),(R (R u91 Z1390 91) u123 123),Z2607,Z3863⟩,⟨Z504,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u121 Z2944 121),(R (R Z4140 u48 48) u112 112)⟩,⟨(R (R Z908 u17 17) u50 50),(R u37 Z1972 37),(R Z3263 u123 123),(R (R Z908 u17 17) u50 50)⟩,⟨(R u21 Z1131 21),Z2253,Z3618,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1156 85),(R (R Z2274 u100 100) u112 112),Z3639⟩,⟨Z288,(R u91 Z1423 91),(R (R Z2618 u52 52) u59 59),Z3874⟩,⟨(R u15 Z513 15),(R u36 Z1727 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u15 Z513 15)⟩,⟨(R u114 Z925 114),(R u101 Z1987 101),Z3317,(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z67 65),(R u56 Z1195 56),Z2336,Z3710⟩,⟨(R u1 Z421 1),(R u85 Z1482 85),Z2753,Z3918⟩,⟨Z567,Z1808,(R Z3129 u53 53),Z567⟩,⟨(R u91 Z980 91),(R u57 Z2080 57),Z3415,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z126 65),(R u121 (R u91 Z1277 91) 121),(R Z2377 u112 112),Z3769⟩,⟨Z470,Z1517,(R Z2832 u53 53),Z3959⟩,⟨Z616,(R u37 Z1879 37),Z3193,Z616⟩,⟨Z1041,Z2152,Z3495,Z1041⟩⟩,⟨⟨(R u36 Z161 36),(R Z1338 u122 122),(R u114 Z2570 114),Z3829⟩,⟨Z491,(R u32 Z1557 32),(R u57 Z2924 57),Z4121⟩,⟨Z723,(R u101 Z1936 101),Z3241,Z723⟩,⟨(R u85 Z1104 85),Z2201,Z3563,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1166 85),(R u37 Z2284 37),Z3654⟩,⟨Z384,(R u91 Z1430 91),Z2630,Z3879⟩,⟨Z521,(R u114 Z1758 114),Z3097,Z521⟩,⟨(R Z930 u81 81),(R u101 Z1998 101),Z3322,(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z71 65),(R u56 Z1201 56),Z2348,Z3716⟩,⟨(R u65 Z446 65),Z1496,(R (R Z2778 u50 50) u53 53),Z3930⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z1814 u97 97) u100 100),(R u121 Z3143 121),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨Z1001,(R u121 Z2102 121),Z3433,Z1001⟩⟩,⟨⟨(R u65 Z130 65),Z1296,(R u15 Z2398 15),Z3786⟩,⟨Z474,Z1532,Z2852,Z4024⟩,⟨(R u15 Z622 15),(R u101 Z1895 101),(R Z3206 u122 122),(R u15 Z622 15)⟩,⟨(R u85 Z1060 85),(R Z2167 u122 122),Z3505,(R u85 Z1060 85)⟩⟩,⟨⟨Z178,(R u91 Z1372 91),(R u114 Z2586 114),Z3835⟩,⟨Z497,(R u15 Z1573 15),(R u57 Z2928 57),Z4126⟩,⟨Z814,(R u101 Z1941 101),Z3251,Z814⟩,⟨(R u85 Z1109 85),Z2211,Z3569,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1171 85),(R u101 Z2311 101),Z3661⟩,⟨Z402,(R Z1446 u96 96),(R Z2642 u123 123),Z3883⟩,⟨Z542,(R u36 Z1771 36),(R (R Z3102 u122 122) u123 123),Z542⟩,⟨Z946,(R u56 (R u36 Z2023 36) 56),Z3331,Z946⟩⟩,⟨⟨(R u1 Z91 1),Z1235,Z2361,Z3722⟩,⟨Z455,(R u32 Z1504 32),Z2799,Z3938⟩,⟨Z600,(R u36 Z1831 36),Z3168,Z600⟩,⟨(R (R Z1015 u28 28) u52 52),Z2117,Z3439,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u36 Z150 36),(R (R Z1312 u28 28) u58 58),(R u15 Z2402 15),Z3816⟩,⟨Z478,Z1544,(R u56 Z2863 56),Z4033⟩,⟨(R (R Z668 u69 69) u79 79),(R u37 Z1907 37),Z3211,(R (R Z668 u69 69) u79 79)⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),Z3512,Z1076⟩⟩,⟨⟨(R Z189 u100 100),(R u91 Z1381 91),(R (R u114 Z2592 114) u122 122),Z3860⟩,⟨Z501,(R u32 Z1608 32),(R u121 Z2941 121),(R (R Z4134 u48 48) u112 112)⟩,⟨Z894,(R u37 Z1969 37),(R Z3259 u123 123),Z894⟩,⟨Z1128,(R Z2221 u123 123),Z3615,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z1189 56),(R u101 Z2322 101),Z3670⟩,⟨Z406,(R u21 Z1464 21),(R u114 Z2677 114),Z3895⟩,⟨(R u91 Z554 91),(R u36 Z1775 36),(R u57 Z3112 57),(R u91 Z554 91)⟩,⟨Z969,(R u57 Z2067 57),Z3341,Z969⟩⟩,⟨⟨(R u1 Z104 1),(R u121 (R u91 Z1265 91) 121),Z2373,Z3749⟩,⟨Z463,(R u32 Z1513 32),(R u56 Z2812 56),Z3950⟩,⟨Z612,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R Z3181 u58 58) u64 64),Z612⟩,⟨Z1037,(R (R Z2141 u44 44) u58 58),Z3488,Z1037⟩⟩,⟨⟨(R u36 Z157 36),Z1328,(R (R Z2432 u79 79) u112 112),Z3824⟩,⟨Z484,(R Z1548 u96 96),(R u56 (R Z2882 u52 52) 56),Z4047⟩,⟨(R Z694 u16 16),(R u37 Z1913 37),(R (R Z3234 u59 59) u64 64),(R Z694 u16 16)⟩,⟨(R u21 Z1081 21),(R Z2196 u59 59),Z3521,(R u21 Z1081 21)⟩⟩,⟨⟨Z247,(R (R u91 Z1391 91) u123 123),Z2610,Z3864⟩,⟨Z505,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4151⟩,⟨Z920,(R u37 Z1974 37),Z3291,Z920⟩,⟨(R u21 Z1133 21),Z2259,Z3619,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
