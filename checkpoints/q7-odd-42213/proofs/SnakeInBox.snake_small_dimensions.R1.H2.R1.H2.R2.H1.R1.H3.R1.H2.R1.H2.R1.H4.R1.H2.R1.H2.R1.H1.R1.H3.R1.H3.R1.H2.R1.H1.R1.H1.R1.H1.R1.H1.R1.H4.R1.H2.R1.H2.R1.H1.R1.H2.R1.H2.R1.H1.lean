import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2609013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274616867) (lf 57349) (lf 57349)) (lf 4094042157) (lf 663629) (lf 17114833147)) (node (node (lf 2751668233) (lf 138552693194836) (lf 2751668233) (lf 2751668233)) (lf 33538661720085) (lf 104576584825608357357961242) (lf 3211529)) (node (lf 117108525670547) (lf 139100906021045) (lf 17248788641) (lf 3293509)) (node (lf 1351843) (lf 5436399625) (lf 139104127393965) (lf 3424633))) (node (node (node (lf 1409359877) (lf 16643981347) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 14698569875) (lf 1711436585126035516)) (node (node (lf 918828892453707908) (lf 16913358972) (lf 918828892453707908) (lf 918828892453707908)) (lf 12416606359) (lf 68725718491165) (lf 3490073)) (node (lf 5838659591) (lf 8523341871) (lf 15906709669) (lf 3375445)) (node (lf 12148056197) (lf 1794253) (lf 1144045712696787118) (lf 3383707))) (node (node (node (lf 11074183301) (lf 139649252048936) (lf 11074183301) (lf 11074183301)) (lf 8781505959783715618958) (lf 990910679573102740) (lf 14093884496544365527102)) (node (lf 3422740499) (lf 4228358203) (lf 139103053717709) (lf 3375401)) (node (lf 102814874558611) (lf 1614019) (lf 131407277777095) (lf 3293533)) (node (lf 1384489) (lf 14027432133) (lf 679987) (lf 136349106503696))) (node (node (node (lf 10134610055) (lf 15436636262) (lf 10134610055) (lf 10134610055)) (lf 97318457409704) (lf 999917878962176198) (lf 17249050873)) (node (lf 29139004465171) (lf 4094124085) (lf 14967038159) (lf 3391797)) (node (lf 8117414157133615939724) (lf 6912925767) (lf 893035) (lf 3309933)) (node (lf 483375) (lf 7449731143) (lf 141303956185305) (lf 16912449560)))) (node (node (node (node (lf 1106053) (lf 1597475) (lf 1106053) (lf 1106053)) (lf 7315365933) (lf 114912791199888) (lf 17114816699)) (node (node (lf 92368171745412) (lf 15772336214) (lf 92368171745412) (lf 92368171745412)) (lf 1387141674136010772) (lf 16846151899) (lf 3244303)) (node (lf 117110136348821) (lf 139100905971869) (lf 1153043565163249872) (lf 3408201)) (node (lf 1351717) (lf 180324605132808) (lf 7449927759) (lf 3539321))) (node (node (node (lf 2483134469) (lf 17046683683) (lf 2483134469) (lf 2483134469)) (lf 7449485359) (lf 1531274456545771588) (lf 139104127525053)) (node (node (lf 113261375774854) (lf 139654620758136) (lf 113261375774854) (lf 113261375774854)) (lf 12819161239) (lf 12839492372788570325020) (lf 3522845)) (node (lf 13745439023113) (lf 4228358193) (lf 129757943185572) (lf 3490133)) (node (lf 56628003282983) (lf 1925327) (lf 7315529777) (lf 3506559))) (node (node (node (lf 1105927) (lf 117659824472116) (lf 1105927) (lf 1105927)) (lf 3288719377) (lf 1540282755446358086) (lf 141304358887615)) (node (lf 10403094675) (lf 4228341787) (lf 9298154428528259072156) (lf 3506473)) (node (lf 119859250954395) (lf 1613893) (lf 131407143297191) (lf 3342687)) (node (lf 1333091880732508168) (lf 14832738501) (lf 2056371) (lf 286744))) (node (node (node (lf 13356032135) (lf 1925315) (lf 13356032135) (lf 13356032135)) (lf 3959857203) (lf 999917328870719638) (lf 3195139)) (node (lf 29139004497941) (lf 4094074925) (lf 140202699579599) (lf 3522869)) (node (lf 6375858199) (lf 56630151012359) (lf 1941739) (lf 3309935)) (node (lf 1433773) (lf 100949364644900102929432590) (lf 140754200363224) (lf 92369446043676)))) (node (node (node (node (lf 1204359) (lf 14228414548) (lf 1204359) (lf 1204359)) (lf 15906250925) (lf 5704933395) (lf 68727732019293)) (node (node (lf 42333143932933) (lf 15435915366) (lf 42333143932933) (lf 42333143932933)) (lf 103915996881045) (lf 9224371956933029675162) (lf 3490067)) (node (lf 954862087049461892) (lf 1135011022429847708) (lf 1153043564894748832) (lf 3539273)) (node (lf 10773132750418740527108) (lf 745549) (lf 7449731119) (lf 3375485))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 1531274456545656852) (lf 1139548160517701820)) (node (lf 7674638247921714299016) (lf 104465954029718) (lf 139103053766869) (lf 3227941)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 1892455) (lf 3424599)) (node (lf 11745435815) (lf 1679437) (lf 1657385143260282928) (lf 10939924496))) (node (node (node (lf 4764803079) (lf 136351522422836) (lf 4764803079) (lf 4764803079)) (lf 3288702993) (lf 122610110882003) (lf 1153061709118554334)) (node (lf 14161207443) (lf 12685107355) (lf 8523604059) (lf 3244331)) (node (lf 10478020865789331144716) (lf 14295867589) (lf 1071984270166769830) (lf 3309923)) (node (lf 6789194545579406164104) (lf 14832738445) (lf 137454121795762) (lf 548888))) (node (node (node (lf 1677795335) (lf 16913031292) (lf 1677795335) (lf 1677795335)) (lf 12550840499) (lf 16711885013) (lf 3293443)) (node (lf 46732801155093) (lf 8389107757) (lf 17248805081) (lf 3408193)) (node (lf 1288081174635429902) (lf 118211393151111) (lf 1941613) (lf 3457393)) (node (lf 1433763) (lf 14027448463) (lf 2056315) (lf 116558702215196)))) (node (node (node (node (lf 1597587) (lf 15436374118) (lf 1597587) (lf 1597587)) (lf 12684992653) (lf 14698586323) (lf 1711436586065690716)) (node (node (lf 95117487743109) (lf 139653412798566) (lf 95117487743109) (lf 95117487743109)) (lf 846776247694688404) (lf 68725718605853) (lf 3375385)) (node (lf 1677910023) (lf 516143) (lf 1892579) (lf 3260747)) (node (lf 99517145063557) (lf 876635) (lf 140203773452463) (lf 3473789))) (node (node (node (lf 13221568645) (lf 11275165736) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 990910679573217476) (lf 1720444884832075870)) (node (lf 1204243) (lf 16711622825) (lf 14832803997) (lf 3211559)) (node (lf 1946378259) (lf 565315) (lf 1612349146651181094) (lf 3359067)) (node (lf 127004935774343) (lf 6241755205) (lf 1007699) (lf 13087408144))) (node (node (node (lf 9597689991) (lf 14228676692) (lf 9597689991) (lf 9597689991)) (lf 3288670225) (lf 119311441649815) (lf 1148555359906676926)) (node (lf 1220629) (lf 12550824091) (lf 8523604047) (lf 3227955)) (node (lf 103914654638235) (lf 1630279) (lf 136904835915945) (lf 3424615)) (node (lf 8560118009301034123400) (lf 5436465223) (lf 3080313) (lf 15435874328))) (node (node (node (lf 2751537157) (lf 126458065109076) (lf 2751537157) (lf 2751537157)) (lf 1482805) (lf 8255152219) (lf 3449251)) (node (lf 83417800140907063963435012) (lf 68723570810909) (lf 17248788697) (lf 3522881)) (node (lf 303139) (lf 1035941177349128326) (lf 13429788191944845393964) (lf 3391859)) (node (lf 1925307) (lf 16040845519) (lf 8523833435) (lf 15771861020))))) (node (node (node (node (node (lf 155653) (lf 11275624488) (lf 155653) (lf 155653)) (lf 7315267629) (lf 663569) (lf 16980599003)) (node (node (lf 79790579942186610048679940) (lf 139652204838996) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1387141674136125476) (lf 14967087323) (lf 3178765)) (node (lf 117110136283283) (lf 139100906021021) (lf 17248755921) (lf 3342661)) (node (lf 1368227) (lf 5436383241) (lf 1135037413930401964) (lf 3449251))) (node (node (node (lf 2483101701) (lf 16644333688) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 8043744303020015894674) (lf 141304224768189)) (node (node (lf 9961593105863934074886) (lf 17046683755) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12819308711) (lf 12839352759550854397980) (lf 3522841)) (node (lf 14429642899) (lf 17114325179) (lf 15637979301) (lf 3391829)) (node (lf 6641602578041397330052) (lf 1925325) (lf 7449976913) (lf 3408255))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 1761367) (lf 141304358985967)) (node (lf 5570224147) (lf 4094124083) (lf 121510330736797) (lf 3408169)) (node (lf 120407060603027) (lf 1630403) (lf 131407277777063) (lf 3342685)) (node (lf 26940786647049) (lf 14832771277) (lf 1666398938913718322) (lf 138548129792016))) (node (node (node (lf 13355835527) (lf 876611) (lf 13355835527) (lf 13355835527)) (lf 97318457376912) (lf 999917878962176150) (lf 141304291885304)) (node (lf 46731190509587) (lf 4094124061) (lf 17114587351) (lf 3424565)) (node (lf 8117414155484147122316) (lf 5839052807) (lf 909419) (lf 3342701)) (node (lf 876591) (lf 5302181903) (lf 141303956185273) (lf 17046683672)))) (node (node (node (node (lf 1204357) (lf 1335363) (lf 1204357) (lf 1204357)) (lf 7315234829) (lf 1728595) (lf 16846119099)) (node (node (lf 92368641532038) (lf 136353804124246) (lf 92368641532038) (lf 92368641532038)) (lf 103916265447589) (lf 14967070875) (lf 3293455)) (node (lf 117110136283269) (lf 139100905906333) (lf 999920078052524192) (lf 3424585)) (node (lf 29140078370853) (lf 180325276237832) (lf 7449927727) (lf 3187075))) (node (node (node (lf 4630618117) (lf 17046986878) (lf 4630618117) (lf 4630618117)) (lf 4228243495) (lf 1531274456545771540) (lf 1153060609606910172)) (node (node (lf 10035389090457605734408) (lf 139654889193596) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 104465954128038) (lf 14832853205) (lf 3522847)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 127558517031076) (lf 3539285)) (node (lf 56627600613383) (lf 1794243) (lf 202317522370640) (lf 3539327))) (node (node (node (lf 1006706695) (lf 126455917625396) (lf 1006706695) (lf 1006706695)) (lf 401455) (lf 1540282755446358038) (lf 140204578824415)) (node (lf 14161191059) (lf 3959840795) (lf 1826911) (lf 3522857)) (node (lf 119859250946194) (lf 5704884293) (lf 1071984270166999238) (lf 3514795)) (node (lf 1333091880732491784) (lf 15906480325) (lf 1859795) (lf 1335320))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3557187603) (lf 14564384981) (lf 3227907)) (node (lf 46731190542357) (lf 4094074909) (lf 14967087321) (lf 3277117)) (node (lf 1288063580033433614) (lf 56630687883271) (lf 1958123) (lf 3375473)) (node (lf 1417379) (lf 14027448519) (lf 140754200363192) (lf 98966515908636)))) (node (node (node (node (lf 1335431) (lf 14362001443) (lf 1335431) (lf 1335431)) (lf 12684992677) (lf 6107619411) (lf 68727732019261)) (node (node (lf 9887797121270329483268) (lf 15772467302) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 846777897163571364) (lf 1810525) (lf 3178773)) (node (lf 1237015) (lf 1564735) (lf 1153042465383121056) (lf 3162443)) (node (lf 99517413531813) (lf 876621) (lf 69826438291503) (lf 3391869))) (node (node (node (lf 9463472261) (lf 116559507521576) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 117112149942421) (lf 1153060608667254972)) (node (lf 7674638256168252850316) (lf 104465551376534) (lf 121510733455517) (lf 3260709)) (node (lf 153933305790472) (lf 21475344432) (lf 56631493189671) (lf 3473751)) (node (lf 127005338443943) (lf 5436448837) (lf 202317522141232) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 401453) (lf 119311441748167) (lf 1153061709118554302)) (node (lf 12013756563) (lf 16845873339) (lf 69825364418639) (lf 3260715)) (node (lf 10478164998020038606868) (lf 13758931077) (lf 1071983720075411622) (lf 3342691)) (node (lf 8560118009301034123428) (lf 15906480269) (lf 2039929) (lf 1597464))) (node (node (node (lf 2751537159) (lf 17046683715) (lf 2751537159) (lf 2751537159)) (lf 12148170899) (lf 136354006221012) (lf 3326211)) (node (lf 46731190509573) (lf 8389107741) (lf 14967054497) (lf 3440961)) (node (lf 1288081174635397134) (lf 127007486173319) (lf 8389501005) (lf 3482023)) (node (lf 1532079) (lf 14966972615) (lf 8523849851) (lf 117658213859356)))) (node (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906349229) (lf 14295916691) (lf 1711436586065690684)) (node (node (lf 95118293082253) (lf 16643981419) (lf 95118293082253) (lf 95118293082253)) (lf 846777897163456660) (lf 68725718556749) (lf 3408153)) (node (lf 5838675991) (lf 8523341871) (lf 15906660517) (lf 3293515)) (node (lf 12148088997) (lf 12175328519692063703106) (lf 131407143362735) (lf 3506557))) (node (node (node (lf 10000375941) (lf 15771959336) (lf 10000375941) (lf 10000375941)) (lf 12819226767) (lf 990910679573217428) (lf 1720444884832075838)) (node (lf 1543675923) (lf 136901614280873) (lf 16980353229) (lf 3227943)) (node (lf 3959660571) (lf 581699) (lf 1612345298024710182) (lf 3391835)) (node (lf 15503581351) (lf 7315497029) (lf 1007667) (lf 116557896908816))) (node (node (node (lf 10134560903) (lf 14362001475) (lf 10134560903) (lf 10134560903)) (lf 401425) (lf 122609976631495) (lf 141304359002361)) (node (lf 15944596496403) (lf 16845856923) (lf 12913288357382577635406) (lf 3277107)) (node (lf 121506572230797) (lf 5839118407) (lf 16712016041) (lf 3457383)) (node (lf 8560118009301034107016) (lf 6376005711) (lf 3080313) (lf 876568))) (node (node (node (lf 22541666230281) (lf 14227955796) (lf 22541666230281) (lf 22541666230281)) (lf 33538661834789) (lf 6241869851) (lf 3514795)) (node (lf 83418980732527781374738436) (lf 68723570745373) (lf 14832836769) (lf 3547567)) (node (lf 319523) (lf 1035945575395639430) (lf 16980484301) (lf 3252619)) (node (lf 1053944579064430754) (lf 16040714383) (lf 8523833403) (lf 136349911810076))))) (node (node (node (node (node (lf 155655) (lf 12080021539) (lf 155655) (lf 155655)) (lf 4094009381) (lf 14027448465) (lf 16980598971)) (node (node (lf 92918464454791) (lf 126458199326806) (lf 92918464454791) (lf 92918464454791)) (lf 1387141674136125460) (lf 16846135515) (lf 3244301)) (node (lf 99516339626117) (lf 103915996946589) (lf 14564335777) (lf 3293511)) (node (lf 1466531) (lf 180325276237892) (lf 1957999) (lf 3473785))) (node (node (node (lf 4630585349) (lf 16912449571) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 1744981) (lf 139105067180253)) (node (node (lf 113809185431687) (lf 17047576702) (lf 113809185431687) (lf 113809185431687)) (lf 12819308695) (lf 12839492372788973043740) (lf 3244315)) (node (lf 14429642887) (lf 17114325167) (lf 15906414757) (lf 3424597)) (node (lf 1368103) (lf 1695939) (lf 7449976881) (lf 3441023))) (node (node (node (lf 13221798021) (lf 13087703092) (lf 13221798021) (lf 13221798021)) (lf 3288719401) (lf 52232641470535) (lf 141304358985919)) (node (lf 82814444134824463330082835) (lf 4094124059) (lf 139103053717661) (lf 3424553)) (node (lf 102265051635858) (lf 1728707) (lf 128108608413863) (lf 3211615)) (node (lf 1333091880732508196) (lf 15906513101) (lf 2056419) (lf 139647641436176))) (node (node (node (lf 11208417415) (lf 1925187) (lf 11208417415) (lf 11208417415)) (lf 97318323159184) (lf 972895731106496662) (lf 3162371)) (node (lf 46732801122323) (lf 8389107771) (lf 17114587343) (lf 3473717)) (node (lf 8117414157133615890572) (lf 6912794631) (lf 876643) (lf 3162479)) (node (lf 876603) (lf 7449862223) (lf 141303956054201) (lf 10469269532)))) (node (node (node (node (lf 1335429) (lf 1597603) (lf 1335429) (lf 1335429)) (lf 11879686309) (lf 5839167571) (lf 9372081034554964132026)) (node (node (lf 92368641532036) (lf 138552827412566) (lf 92368641532036) (lf 92368641532036)) (lf 103916265447573) (lf 14698569883) (lf 3522833)) (node (lf 810733704834072708) (lf 851282596235411612) (lf 1153043565163249824) (lf 3457353)) (node (lf 29139809902597) (lf 180325276221448) (lf 8523735119) (lf 3219847))) (node (node (node (lf 2483200005) (lf 98967321215016) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 1531270608053633044) (lf 1153060609606910140)) (node (lf 6493974569610265067656) (lf 104465954128022) (lf 16980353243) (lf 3178789)) (node (lf 1261021641035644936) (lf 175926021685296) (lf 129757540286628) (lf 3359063)) (node (lf 10846892702916925472774) (lf 1925339) (lf 202317522370608) (lf 9663873040))) (node (node (node (lf 1543577607) (lf 12080472116) (lf 1543577607) (lf 1543577607)) (lf 3288703017) (lf 1540278906820018198) (lf 140204578824383)) (node (lf 10403111059) (lf 12819341499) (lf 69825364451415) (lf 3162411)) (node (lf 1286173) (lf 5704818693) (lf 1071984270166999206) (lf 3162467)) (node (lf 101716705222821) (lf 13758931085) (lf 1859763) (lf 11274616856))) (node (node (node (lf 1122313) (lf 16644595832) (lf 1122313) (lf 1122313)) (lf 11289668610479358230546) (lf 136903762043093) (lf 3252619)) (node (lf 29138736029701) (lf 8389107765) (lf 17248805085) (lf 3350935)) (node (lf 1288081172219478030) (lf 98531217821735768159698950) (lf 1925347) (lf 3408241)) (node (lf 1532077) (lf 14966989007) (lf 140754200232120) (lf 10469531676)))) (node (node (node (node (lf 1597575) (lf 14362632278) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 5839151123) (lf 68727731888189)) (node (node (lf 9887797121271134789636) (lf 136354877866086) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 846777897163571348) (lf 68725718605909) (lf 3227925)) (node (lf 1677910035) (lf 516155) (lf 1859683) (lf 3195211)) (node (lf 95119098552453) (lf 745551) (lf 110621361574202983892762670) (lf 3416479))) (node (node (node (lf 10000343173) (lf 117659019165736) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 121510599237829) (lf 2089087)) (node (lf 7674638256168252850312) (lf 12416622761) (lf 14832804045) (lf 3309861)) (node (lf 153933305774088) (lf 21475328048) (lf 61029808136231) (lf 3490135)) (node (lf 11342766215) (lf 6241787981) (lf 202317387923504) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 139650057355316) (lf 4764917767) (lf 4764917767)) (lf 3288670225) (lf 119311441748119) (lf 1153061709118423230)) (node (lf 14161240211) (lf 12819325083) (lf 6376054863) (lf 3309867)) (node (lf 10478164998020038557708) (lf 14295801989) (lf 16712016103) (lf 3359079)) (node (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 3080313) (lf 14227767320))) (node (node (node (lf 22541666164741) (lf 17047249022) (lf 22541666164741) (lf 22541666164741)) (lf 1532083) (lf 1794139) (lf 3350935)) (node (lf 46732801187861) (lf 33538661785629) (lf 14966988961) (lf 3473729)) (node (lf 10805813393) (lf 127008023044231) (lf 8389500973) (lf 3539313)) (node (lf 1925295) (lf 16040714439) (lf 8389615707) (lf 126454307012636)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 14698602707) (lf 1711436586065559612)) (node (node (lf 112710479126669) (lf 16644923512) (lf 112710479126669) (lf 112710479126669)) (lf 12819308723) (lf 51132995575837) (lf 3424537)) (node (lf 47830433718279) (lf 1040447) (lf 15235326117) (lf 3342667)) (node (lf 11342749829) (lf 1695949) (lf 140203773255855) (lf 3539325))) (node (node (node (lf 11074117765) (lf 136350717116456) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 972894631594852500) (lf 1720444884831944766)) (node (lf 1812111379) (lf 136351858458792) (lf 14832738461) (lf 3309863)) (node (lf 6107144219) (lf 680003) (lf 1612349146650951718) (lf 3178845)) (node (lf 15503515783) (lf 7315628109) (lf 811091) (lf 117657408552976))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 118211661586583) (lf 17249067261)) (node (lf 29138736029715) (lf 9224227824150620029082) (lf 14967070935) (lf 3309875)) (node (lf 103914654638229) (lf 6912860231) (lf 136355080093864) (lf 3506535)) (node (lf 385069) (lf 7449747535) (lf 3080313) (lf 1925144))) (node (node (node (lf 1677860873) (lf 15772319828) (lf 1677860873) (lf 1677860873)) (lf 33538661834773) (lf 6376087635) (lf 3547567)) (node (lf 83418980840616371454885892) (lf 95509714816837451367415836) (lf 17248788689) (lf 3178821)) (node (lf 417827) (lf 5436399685) (lf 16980484269) (lf 3375481)) (node (lf 1417261) (lf 1712209) (lf 8255135803) (lf 138548935098396))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080930868) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315234853) (lf 14027432081) (lf 17114816731)) (node (node (lf 92918464454789) (lf 14362173526) (lf 92918464454789) (lf 92918464454789)) (lf 1387137825643986964) (lf 14967070931) (lf 3293453)) (node (lf 117108525670533) (lf 139100905971885) (lf 17248755873) (lf 3375433)) (node (lf 1859747) (lf 1477224662940811272) (lf 8523735143) (lf 3506553))) (node (node (node (lf 1409392645) (lf 16912769148) (lf 1409392645) (lf 1409392645)) (lf 3288719375) (lf 51132995510293) (lf 139105067180221)) (node (node (lf 113261375783055) (lf 138555109113976) (lf 113261375783055) (lf 113261375783055)) (lf 12416508055) (lf 12839492372788972978204) (lf 3490077)) (node (lf 117657878806662) (lf 139650796044462) (lf 129757943185604) (lf 3473749)) (node (lf 25841275035655) (lf 1794255) (lf 7449747505) (lf 3473791))) (node (node (node (lf 7231862348606289805445) (lf 116560312827956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719401) (lf 52232641372183) (lf 141304358887647)) (node (lf 10134659219) (lf 4228341811) (lf 139103053652125) (lf 3457321)) (node (lf 119857237680274) (lf 1859779) (lf 127008828350631) (lf 3318163)) (node (lf 1333088032240467976) (lf 14027432077) (lf 2056403) (lf 10469212184))) (node (node (node (lf 13355901063) (lf 1597547) (lf 13355901063) (lf 13355901063)) (lf 1466419) (lf 999917878962077846) (lf 3187075)) (node (lf 15944596496389) (lf 68723570860085) (lf 140202699612375) (lf 3506485)) (node (lf 4228079639) (lf 56630687948871) (lf 1007723) (lf 3285391)) (node (lf 10994736881380318609442) (lf 7449731087) (lf 136904835801273) (lf 10940022812)))) (node (node (node (node (lf 1597573) (lf 14227767331) (lf 1597573) (lf 1597573)) (lf 12685025453) (lf 6107603027) (lf 2072701)) (node (node (lf 1155085) (lf 139652339056726) (lf 1155085) (lf 1155085)) (lf 101716973625493) (lf 16846119067) (lf 3358995)) (node (lf 954848892909928580) (lf 1135011022429913260) (lf 1153043565163184288) (lf 3490121)) (node (lf 10773096719422698307588) (lf 647245) (lf 8523735087) (lf 3342715))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 12544200348022960848916) (lf 1153060609606779068)) (node (lf 7674566190327676371080) (lf 101167016493206) (lf 14832853149) (lf 3195173)) (node (lf 153933305790484) (lf 21475344444) (lf 129757942939812) (lf 3408215)) (node (lf 10847144907794593103878) (lf 1053962173398220994) (lf 1657385143260282928) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 15772057652) (lf 2617319431) (lf 2617319431)) (lf 3288703017) (lf 1540282755446259734) (lf 140203773386943)) (node (lf 12013723795) (lf 12685107379) (lf 6376087639) (lf 3195179)) (node (lf 33537050976269) (lf 11953868503918561476612) (lf 1044962122311188646) (lf 3228003)) (node (lf 101716705222793) (lf 15906611405) (lf 1728691) (lf 12080021528))) (node (node (node (lf 22541666164743) (lf 16912449603) (lf 22541666164743) (lf 22541666164743)) (lf 1482931) (lf 16711885015) (lf 3260675)) (node (lf 46730922074117) (lf 4094009373) (lf 14967054545) (lf 3375425)) (node (lf 1288081174635429910) (lf 127008023109831) (lf 2056427) (lf 3441009)) (node (lf 1925293) (lf 16040730831) (lf 136904768684216) (lf 13087506460)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 14430150867) (lf 68726792364093)) (node (node (lf 86321394720901) (lf 138553901154406) (lf 86321394720901) (lf 86321394720901)) (lf 828761849185206420) (lf 51133398294557) (lf 3277077)) (node (lf 47830433718291) (lf 8523341883) (lf 13060772241828601151522) (lf 3244363)) (node (lf 11611218085) (lf 745539) (lf 140203773452495) (lf 3441021))) (node (node (node (lf 11074084997) (lf 126455112319016) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 121510599237781) (lf 69826438225983)) (node (lf 7674638256168252833928) (lf 16711622837) (lf 16980353237) (lf 3326245)) (node (lf 1269787) (lf 1597507) (lf 1612349146651181126) (lf 3539287)) (node (lf 15503532199) (lf 7315529805) (lf 1007715) (lf 9664225296))) (node (node (node (lf 4765048839) (lf 14227767363) (lf 4765048839) (lf 4765048839)) (lf 401449) (lf 122610110881991) (lf 1153061708313116862)) (node (lf 7748434236364146507923) (lf 16845889723) (lf 8523604055) (lf 3326251)) (node (lf 88521223397525) (lf 954875284410613892) (lf 15638257833) (lf 3408231)) (node (lf 8560118005452542083208) (lf 1695823) (lf 3080313) (lf 14362001432))) (node (node (node (lf 1677795333) (lf 117661971955796) (lf 1677795333) (lf 1677795333)) (lf 1466515) (lf 6376104027) (lf 3416479)) (node (lf 46732801122309) (lf 68723570810925) (lf 14832836817) (lf 3506497)) (node (lf 1335331) (lf 963883583311200390) (lf 7315497005) (lf 3359091)) (node (lf 1532067) (lf 13893165199) (lf 8389615675) (lf 10469859356)))) (node (node (node (node (lf 872488965) (lf 1925283) (lf 872488965) (lf 872488965)) (lf 8707709976289488437388) (lf 14430134419) (lf 14020088513050138345532)) (node (node (lf 112711552966797) (lf 16912449643) (lf 112711552966797) (lf 112711552966797)) (lf 12416606375) (lf 68725718556701) (lf 3473689)) (node (lf 5838659603) (lf 8523341883) (lf 15906709701) (lf 3359055)) (node (lf 12148121765) (lf 1679555) (lf 1076488969238724782) (lf 3359103))) (node (node (node (lf 13221601413) (lf 138549740404776) (lf 13221601413) (lf 13221601413)) (lf 16040452239) (lf 990909030104334484) (lf 1720444884026638398)) (node (lf 3422724115) (lf 1531963) (lf 16980353181) (lf 3326247)) (node (lf 10404369013426366930962) (lf 811075) (lf 13208364209366475784230) (lf 3277149)) (node (lf 8486285992611741450374) (lf 7315496973) (lf 811059) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 15435874371) (lf 13355786375) (lf 13355786375)) (lf 97318390276241) (lf 122609976533143) (lf 17249067257)) (node (lf 46730922074131) (lf 1548349) (lf 17114587355) (lf 3375413)) (node (lf 8117288054694580748428) (lf 5302181895) (lf 1925227) (lf 3539303)) (node (lf 483373) (lf 6375989319) (lf 3080313) (lf 16643981336))) (node (node (node (lf 2751602697) (lf 136353669906516) (lf 2751602697) (lf 2751602697)) (lf 29140480991253) (lf 8255168603) (lf 3383707)) (node (lf 99516339626131) (lf 103916399665309) (lf 14832771233) (lf 3227973)) (node (lf 811043) (lf 4765294601) (lf 15906480301) (lf 3408249)) (node (lf 3288703013) (lf 663631) (lf 114248139091603012690067514) (lf 139648446742556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11222ffc5670bfd 0x9bc15648ad86c2 0x22c62f9863c915f 0x10a2459c40d0895) (w 0x18f245ac6190b72 0x1cb422748b78b72 0x4cc45cc6990cfe 0x22f607882849177)) (q (w 0x1cb245fc4e908c1 0x1e543c948c18f42 0xf341e481629187 0x231e2e6854c918b) (w 0xa62464c5870c75 0x171c32848cb8336 0x55c0648144919b 0x594168814a82af))) (q (q (w 0x230434c48cf82be 0x112a469c44b11a3 0x171c21d48d58b82 0x180431548d78c56) (w 0x236e206842a91b3 0x1e4446ec7a10f3d 0x17cc26b861d0c7a 0x2386074828491bf)) (q (w 0x2362471c5c105d6 0x214c42a88e58cb6 0x1e843be48e790a2 0x1c82474c5d90f3e) (w 0x1bc2475c72d0f42 0x180431748ed8f2a 0x19fc3bb85c291df 0x1804183862e8cff)))) (q (q (q (w 0x1e0c37147778cba 0x1d6c3b9873291e3 0x23d63ca872291e7 0x1c9247bc8ed0dc1) (w 0x16e431c48f98f06 0x187247ec44911f7 0x180431648ff8f36 0x240e3d086ee9203)) (q (w 0xb72482c65d11dd 0x23c414449078c0a 0x1daa484c32b0de6 0x24363aa890b8f42) (w 0x1db2353c67b0d4d 0x19ec3c3490f8f2a 0x1d1c38d49118bb2 0x244e0f3839b0daa))) (q (q (w 0xa5248ac1b5055d 0x2466081891784e6 0xf8e1f183e711f9 0xab214dc1930535) (w 0x19d436b48fd8626 0x1e543bf46d783ce 0x24762ec891b8dc2 0x18ba48fc4170875)) (q (w 0xc4c19949218612 0x2496262843a9247 0x1b82493c20d03f5 0x21b400d49298f2a) (w 0x1d2c373486d9046 0xa1c496c7291257 0xc2414a492f885a 0x24ce19181fa9263))))) (q (q (q (q (w 0xccc49ac9030f3d 0x24e63a58728926f 0x17aa49dc65b0bd5 0x173c23242bb8576) (w 0x24fe3c18780927b 0x250e2eb89418de6 0x23d43bf49458666 0x25262ec842d128f)) (q (w 0xaba4a5c7a10ea9 0x180c248494d8b9e 0x25462e0842c929f 0x241236ac6d503cd) (w 0x242c3cf4953896e 0x242e25f89208f3f 0x50e21081430921 0x2322210c9470ba9))) (q (q (w 0x6141574955926a 0x9bc49849578306 0x23c647887969263 0x18724acc7830f2d) (w 0x18724adc28911e2 0xf14293495d8926 0xadc3e7495f8782 0x23b6476879292c3)) (q (w 0x1e543614963865e 0x1e0c37949658dc2 0x25a619a89678d8a 0x17ba4b5c60b0ba1) (w 0x1704142496d856e 0x25c612b833492df 0x1e94398c7830e61 0xcca4bac44912e7)))) (q (q (q (w 0x1e0c3854977863a 0x25ee151865692f3 0x1eb24bec6010ca1 0x1dec335497f80fe) (w 0x260e00386d11303 0x1c4c33386fd069d 0x85c2c149858736 0x7ea4c3c5270a56)) (q (w 0x1e0c3624989860e 0x262e249843e8d8b 0xa544c4c3011311 0x1c4c08716931b) (w 0xd544c349818736 0x26463c9861a931f 0x1c224c9c26f052d 0x14a24cac7230f2a))) (q (q (w 0xc2c0fd49978af6 0x19d433943038606 0x19d613980d68ce7 0xa5408280ff0035) (w 0x1f3c4b087c704de 0x258616f82ed05e6 0x182c4ccc2750ba1 0x23043c8460b883a)) (q (w 0x1cd63a587349337 0x7ea48bc0ff122d 0x17cc30c499d84ea 0x268630185d0933f) (w 0x18724d1c3490a55 0x115c4bd49a58be6 0xcba4d3c5e90bd6 0x25ea4d4c28511ee)))))) (q (q (q (q (q (w 0xd0c2f5837707e6 0x17a24bdc9a700d2 0x95c19949a788da 0x15242a2897a9357) (w 0x26b630481fa92f7 0xcd44d7c8ed0c35 0x25a40e449b185da 0x25a6040825705da)) (q (w 0x186a4d9c67d0e21 0x19dc4c849b58aea 0x26de3a5870e9323 0x1a8a4dcc5a50c35) (w 0x44c09946a38cfa 0x26f607587ea9377 0x10aa47cc8f90f2d 0x1ca44dfc61d0b72))) (q (q (w 0x1b9c33c867b0f2e 0x19ac003467b8dc6 0x1c94215466b8cda 0xa143cb85c10cf2) (w 0x10aa336c67b0c3a 0x19b2371c2870b82 0xadc2f5472585da 0x25ae20e896a8e53)) (q (w 0x4ba392c0f10e49 0xeec30c49c18226 0x6ec4ce82ac9387 0x36421849c58306) (w 0x27261378292938f 0x9d44e5c2d70ba1 0x6ec0c181fb138a 0x273e33e86ca939b)))) (q (q (q (w 0xe220d9c1b303f5 0x19f437449d18102 0x260e4c181e68dd3 0x27224e9c5710c31) (w 0xadc4c949d5833e 0x27660c489a293af 0x16ec33dc67b0509 0x1c9417680f113b7)) (q (w 0x79a4eec82d0e4b 0x1c5c1cd46d18da2 0xc1417f81fa8e2f 0x2786476862093bf) (w 0x10a44f1c5b90c39 0x279633b87230f26 0x14a23b8c7730ee1 0x1e5434d49e78afe))) (q (q (w 0x254414349e98dc2 0x1c8e33b86e10e46 0x1be42da867d0ee9 0x27ae02082948cfb) (w 0xa5201bc0370111 0x3c414349ed8426 0x1c363b9870c93df 0x3c44de49f18d3e)) (q (w 0x27ce4ca842c937b 0xcca4fac2b71391 0x1f43d949f78de6 0xadc45749f98102) (w 0x27f62be852893f7 0x14ac4ffc3490859 0x280e2dd863c9403 0x1a502c8f50d35))))) (q (q (q (q (w 0x1b1a332c6670cca 0x281e34f86678ee6 0x113a504c0810269 0x15bc4d64a0b8226) (w 0x10ac502812e935b 0x283e502842a941b 0x28460bc817d13dd 0x1bcc509c7830d39)) (q (w 0xccc50bc12f142b 0x286e37989769433 0x4d433cc69d0cf2 0x287630086528d3b) (w 0xdda50fc11b025d 0x1dc09a4a218686 0x240e481872c9447 0xcba512c41708c5))) (q (q (w 0x9bc4c64a27863a 0xd54295498d8306 0x28ae50a81329453 0x28b610d82d30621) (w 0x2ca517c2571361 0x16ec30e4a318136 0x1b843c98a33850a 0x24ac14246778cee)) (q (w 0x27c409946e18d42 0x27c613382ac9257 0xcba51ac3550881 0x36421f4a3782d2) (w 0x9dc2e84a39850a 0x1b9c5194a3b8836 0x1e843604a338f36 0xbe407a867a947b)))) (q (q (q (w 0xb6c16c85d08cf7 0x15d417b861a947f 0x290e39884489483 0x1962522c2d1061d) (w 0xcd2191c6090646 0x84c1884a4784aa 0x292e0d082969493 0x4d2526c0d10845)) (q (w 0x72436387730d3e 0x3c40408257149f 0x21542f484711106 0x1f8c0db88410e52) (w 0x25ee2a281a512f6 0xddc1a4839d130d 0xd0c1ac846f0712 0x2946379833486ef))) (q (q (w 0x69445589691081 0x25a60db897b0cc2 0x294e29583cb0a51 0x21524b4c9690fc5) (w 0x25a62a2896912da 0x72436589b306ed 0xdde45282570102 0x25a41bb81b71081)) (q (w 0x151403481a50fc6 0xdde4bd86610a8e 0x1b1c3b9869f0265 0xcd2363c1c90a8f) (w 0x105c21e46cb942e 0x25b6179833492d3 0xdda33dc49f0cf5 0x18f21bbc97b0cbe))))))) (q (q (q (q (q (q (w 0x18724bdc4d7063a 0x285e46d89b391f2 0x295617c80f5093e 0x722527c081149d) (w 0x16dc3204a578102 0x29342e846418a6e 0x15bc1d6856d10d2 0x5c0098126949b)) (q (w 0xd8426b844e94b3 0x29762de853694b7 0x127c46d4a5f889a 0x17b2531c0eb14c3) (w 0x100c1c54a6588de 0x127c4d9842a94cf 0x18e2534c5f31367 0x127c2154a6b8b0e))) (q (q (w 0x4ec09e891294db 0x29c63c187a494df 0xc9a539c4710bd9 0x153a53ac1e903da) (w 0x29e62aa8a778a32 0x29ee0058009024d 0xe3253ec59903f5 0x13842304995932a)) (q (w 0x9bc4f589f494ff 0x107426e846093d7 0x48c20f84649503 0x2a16091886c9507) (w 0x1cb2543c4d71151 0x23ac215472d947a 0x1d2c3ae4a899166 0x2a362aa85ea9517)))) (q (q (q (w 0x1132507ca0f0259 0x1c3a547c53d11e6 0x3ac5344a8b9516 0x19c03482ae9523) (w 0x31c020886c9527 0x2a5613782951392 0x59254bc3f50b41 0x16f429d4a99842a)) (q (w 0x16b448685369537 0x2a7e2498508953b 0x1dba550c5190a99 0x1dac2d94aa38f06) (w 0x236c475844c954b 0x14da553c40d06c2 0x4f40a94aa98b6e 0x29c65388758827b))) (q (q (w 0x14323adc7730eb5 0x1d523b9c4dd095e 0x148c21e4755947a 0x223426b88aa947b) (w 0x2ab62aa85ee9557 0xa5c14a82cd1491 0x1c2e551870a9493 0x1fc201838d0b6a)) (q (w 0x25664ac8780955f 0x17cc558c5d50c3a 0x2ad6460877c9567 0x2ade1b085d5089e) (w 0x2ae62ea8ab50895 0x11ac5124abb881a 0x17544a3842a944b 0x2af62b8852c928f))))) (q (q (q (q (w 0x21e255fc62d1141 0x8c44934ac18b0e 0x2b0e02f854e924f 0xe2c387c9110e1d) (w 0x2b162108a6c9223 0x154a563cab50ba9 0xe42954ac98a32 0x2b36201838c9597)) (q (w 0x1a567c3c50a25 0x138c23346738ce6 0x2b4e03f838c95a3 0xc9a56ac7570a71) (w 0xc7446f4ad7859a 0x24ce192893291bf 0x194c56cc2390555 0xaba56dc601064a))) (q (q (w 0x2b7613788af046e 0xcc456fc9350c7d 0x2b740fd4ae18b0e 0x1c2c1c54ae38c0a) (w 0x100c2c385b315cb 0x2ba63be85d495cf 0x2b5e4578add15ad 0x1e024f6c9ed052d)) (q (w 0x138c23147819546 0x27ce4f983889547 0x2b8626b831d15c1 0x2bae0d283130561) (w 0x16b2576c5870b59 0x19623c9c793121e 0x1bec37c490f8b0a 0x2bbe3d583310df3)))) (q (q (q (w 0x22ba578c31d0661 0xf40b24af39266 0x25ec4b9844a95eb 0x2bde2f9897389ae) (w 0x2b5e1378ad70529 0x2be62c38361151d 0x2bee1378adb1311 0x29a6075840d14d1)) (q (w 0x4457ec009021d 0x2c0603282aa95ff 0x1d62581ca710c7d 0x100c3d647598f06) (w 0x2c1625b843a8f07 0x290a544c40d1511 0x1aaa521c7a509ae 0x147c31546ab8df6))) (q (q (w 0x2c262f9863a960f 0x2512585c5f312f5 0xc7449b4b0d863a 0x17142964b0f9616) (w 0x135c4584b118c56 0x18362b7860c9627 0xde22cfc56b0b3d 0xd1421143798686)) (q (w 0xd5e1a083568847 0xdea0dfc183037d 0x15ac2d0437b8686 0x160e2b485828b43) (w 0x28b20d1c1810345 0x6044934a2d8c4e 0x2a5e2b58a96924f 0x6b22bcc5610af1)))))) (q (q (q (q (q (w 0x5ec0d741ad82f6 0x9b60be826c835f 0xdb21a7c339069d 0x158c2ca436d8676) (w 0x145e2b285168b2b 0x6420c7c179031d 0xadc4f5419182f2 0x296e08d8a5a93d7)) (q (w 0x2aba1f1c4d307c5 0x1f4c4b04aaf84b2 0x19c6338800692c3 0x1a334c669000d) (w 0x1a3c06240078cde 0x31634880c48cdf 0x79a347c6cd03cd 0x1b4c0f346918d9e))) (q (q (w 0x1b3636c826c83cf 0x9b2367c6db04d9 0x1c4c1cd426d8dba 0x1b6638a839a8da7) (w 0xe6a36dc7190735 0x1c741cd46dd8e36 0xfa638f83e88737 0x1202389c7390901)) (q (w 0x1d3c28b44818e76 0x1c663a985168e2b 0x145a38dc7510a2d 0x1de42e145178e9a) (w 0x17fe3c785fe8b87 0xfa2337c7a10cdd 0x1e8438943e98f42 0x12063ca84808e27)))) (q (q (q (w 0x1a822e1c7950b85 0x1d2c06246a18e96 0x1aa637d86a8818b 0x1d92346c6fb0d19) (w 0x1e2c34746fb8f16 0x1b4e3c586d28d1f 0x1aba28bc78b0a2d 0x1e3433446af8f1a)) (q (w 0x1a463c686908cd3 0x1a5236cc78d0db1 0x1dec35846958ef6 0x1aee3bd86ba8d63) (w 0x1b3237fc77b0dfd 0x1dec38a46cd8ef6 0x1ace3b386b28e2b 0x79a003c767000d))) (q (q (w 0x1d9c36d41e78ece 0x1a1e3a386868db7 0x1c02345c7470d15 0x1d1c38247018e8e) (w 0x1c763a387408e0b 0x1b72338c7470ce1 0x1bb435b46dd8e8e 0x1afe37686be8d6f)) (q (w 0x6a376c8690035 0xd1400d43a5874a 0xd061a0801a868b 0x6a38fc8090035) (w 0xcdc00d473990ce 0xd0e1a1801a866f 0x6a1a3c3470035 0xeac00d439f873e))))) (q (q (q (q (w 0x1cee418801a8757 0x6a3a0c8590035 0x21d400d474790e2 0x1d3642e801a8e97) (w 0x6a3a7c8610035 0x211400d47518fa6 0x1d963dc801a8ea7 0xeba00dc7ef0035)) (q (w 0x20341d740198032 0x3e00783ae8ecf 0x1d9a00ac015075d 0x207c37643af903e) (w 0x1c7e0bb871e8ddb 0xcda39cc81d0e71 0x61c1a343379016 0x1c660bf8718868f))) (q (q (w 0x145a38dc17f0e35 0x5fc38a451782fe 0x1cee401873a8e2b 0x1d1a3a0c8110e81) (w 0x20ac3a54747904e 0x1d3640a874c8e97 0x1d423a7c8190e9d 0x201c3a947518f96)) (q (w 0x1d963d887648ea7 0xac200dc7e70035 0x1f2c4b04767938a 0x1dee2df82868ef3) (w 0x172c3c5cabd0c41 0x1e36220843d0926 0x1ff23c7c9430669 0x260a3cac2eb05da)))) (q (q (q (w 0x6343d0c26b04d2 0x21b23d8c289050a 0x227400780150032 0x1f4e33b86f08f73) (w 0x523f7c1b70a9d 0x18ba404c4df09ca 0x246c142480d8436 0x9cc14b481f8bae)) (q (w 0x24cc15648318336 0x17644a0832e908b 0x1e3a42ec31d10b3 0xbac42e486185d6) (w 0x21a61b0884a90cf 0x113c20a83630cd5 0x133c36e48718896 0x161c425487589aa))) (q (q (w 0x271612d894492c3 0x2c561378199052d 0x2c5e17682f30fd5 0x2c664a681b50689) (w 0x19be13581390cdd 0x100c2ea87810b69 0x2c6e0db854c8f03 0xa4a58ec9670389)) (q (w 0x103c4c04b1f8082 0x28142184b218822 0x25441424b23826a 0x19b24a8c92911ea) (w 0x6ac4c1466d93b6 0x180432a49db8352 0x2c9e2c285ac964b 0x1d02594c06d016d)))))))) (q (q (q (q (q (q (q (w 0x171c2324b2b81fe 0x2cbe0738134965b 0x2cc62b085630b59 0x2cce0bd81790389) (w 0x15e259ac6a30ee9 0x10aa3b0c6dd0ec2 0x199c3c24b37881e 0x4540974b398bbe)) (q (w 0x62414c4b3b81be 0xbf40f386ea967b 0x1bae003869685fb 0x18bc1e784b10f71) (w 0x19c259fc6011202 0x543a54b4181b6 0x16aa5a1c8a5001e 0x161c29b4b458ae2))) (q (q (w 0x2ca65948134968f 0x2d2603781190265 0x27225a5c0810265 0x3644c54b4d8312) (w 0x159c30d889e9317 0x159c30c4b4f8ac2 0x2d4e2fb861c96a3 0x18ea542c1251509)) (q (w 0x10a25aac2250452 0x18fa5abc33d0672 0xa625acc2250452 0x48c3a34b5b84de) (w 0x15845a84b5d824a 0x5ec0bc81c696a3 0x2d86100862096bf 0x3f25a9c2e516a5)))) (q (q (q (w 0x15429d46eb8dd6 0x1d4077813496c7 0x2d9e1f2853696cb 0x1e225b1c05316c5) (w 0x176c0998b698d46 0x4fe09f817096d7 0x18ba5b6c081038d 0x18e25b7c2990b92)) (q (w 0x18f25b8c5670ac6 0x17725b9c3170bf6 0x105c21f4b7596d2 0x2de6171815096ef) (w 0x18aa5bdc2df065d 0x2041c54b7d8ae2 0x2e0618b832e96ff 0xd025c1c0bb0dd5))) (q (q (w 0xc541974b85808a 0x89c09f4b8785ca 0x894113816a827f 0x2e2606c8298844f) (w 0x10aa5c5c02d038d 0x2d82061c0df0186 0x42c3a34b618406 0x4d450381ca971b)) (q (w 0x2e464db8786971f 0x6045c24b93871a 0x2e5618c8332970b 0x1e125cbc5fb0c75) (w 0x22d25ccc5db0eb6 0x11a25cdc3b3076e 0x260a5cec6590552 0xb945c0498385e2))))) (q (q (q (q (w 0x91412686d4973f 0x4241848b5a9743 0x3c00a874c9747 0x7225d2c8890032) (w 0x19625d3c33312ce 0xbcc3fd4ba98b8a 0x2eb654284629757 0xcba5d7c40f0851)) (q (w 0x4d25d8ca130de6 0x2b7c1994bb3942a 0x1a7c386838c95bf 0x2ede46e863c976b) (w 0x14ea5dcc6670395 0x258c4d24bbb8eae 0x2cec5b2866a92c7 0xd241c44b499692))) (q (q (w 0x69e0d381c8977b 0x2d0a4d7c9af065d 0x10ea5a1c8a50032 0x24025dfc41708da) (w 0x26ec1574bc18cb6 0x2e9c37981a51426 0x6945d34bc38666 0x2f1e509812a978b)) (q (w 0x2f260c281810525 0x2f2e089835908d1 0x2f36084810b0035 0xcd25e7c1030685) (w 0x2786178857513c2 0x27da5e6c1031799 0x2c7c14a4bd19426 0x2f4e11e859e963f)))) (q (q (q (w 0xcca5eacb2512fa 0x18324aac5f312aa 0x4942334bd7890a 0x2f6e20f834497b3) (w 0x5925eec5f30c71 0x1a8c4dd4bdf813a 0x2f8607587f29377 0x16825f1c31d15bd)) (q (w 0x9245ca4be587de 0x2f9e0758a6c8493 0xdb25c4c2df1711 0xdb61c6838500e2) (w 0x2fa61ee83d90a6d 0xe125f5c3590709 0xcd25f6c33b0672 0x6c41554bef84a2))) (q (q (w 0x2fce273846097e3 0x2ac25fac77f0bb1 0xddc2a64bf78b72 0x2fee31a8bf98a96) (w 0xde25fec2ed0c35 0x30062a08bff87ea 0x19c1f9845f1441 0x300e066814a88bf)) (q (w 0x191632282d70c19 0x282602c0d10845 0xce05980b50066 0x17b2603c1130561) (w 0x197c2f64c098cc2 0x303620689469817 0x1102607c4230ba1 0xd845734c11896e)))))) (q (q (q (q (q (w 0x304e2b8852e95cf 0x112a561c05d1585 0x15f43164c158b72 0x306646088ac982f) (w 0xde260dc3491579 0x119460ec46307e6 0xd7429b4c1f883e 0x161c31f4c218b12)) (q (w 0x309626586549847 0x149a613c525087d 0x2b62614c5550a32 0x42c5254ad9847a) (w 0x30b620b84649857 0x1cea617c0ff0e75 0x29e2618c10b0206 0x2c044fd4c33837a))) (q (q (w 0xd842274b0184de 0x30de03281be986b 0xfa261cc58d0c71 0x23042c6835b07c6) (w 0x23cc29b43e391ba 0x26b2479c44f07d3 0x24cc32b865515b2 0x30f60828a4a9877)) (q (w 0x247a573c07d15cd 0x252c52f491f88d6 0x12dc3194a5f9182 0x310603e8a66987f) (w 0x27b2621c5550e51 0xc144ea4c4581b2 0x311e0928c2c93ab 0xcd2617c105185d)))) (q (q (q (w 0x18ea5b0c2f116c2 0x10aa624c5f311d2 0x2c2223ec47708fa 0x2522625c5850626) (w 0x252619c833d01e2 0x10ea626c5190ba1 0x4ba627c4390086 0x2b1c2264c5181d2)) (q (w 0x2e465c8838898a7 0xe2262ac0f50509 0x68a62bc3390676 0x1c3c62b4c59842e) (w 0x14da62bc0810e1f 0x1be419a4c5b9732 0x317e330890a98bb 0x1192630c4050a21))) (q (q (w 0x118a631c46307e6 0x15ec3194c6588da 0x31a632d8b2498cf 0x10f2635c4711609) (w 0x14da636c43b0792 0xb5432a4c6f8b0a 0x15542f442d585b6 0x31c625a844085b7)) (q (w 0x31ce230806708c5 0x14aa63ac41708da 0x1942324c7786ae 0xcf4078842c80cb) (w 0x132c2844c798672 0x147c2f44c7b87fa 0x4ca46bc8d71822 0x2f4c32a4c1180fa))))) (q (q (q (q (w 0xbac1424c7d8ca2 0x1814247814a98ff 0x320e2e38c729903 0x3122567cacf0c65) (w 0x8742c14c858b0e 0x322628c852a990f 0x17524a7c4dd129d 0x181c2484b919722)) (q (w 0xfbc32b4c8b89be 0x31cc1a14c8d87da 0x10e42e3862a991f 0x324e1e083c51923) (w 0x16ca4dac2f11369 0x160a64ac25b0806 0x10746394c978436 0x326e4bc86f29933))) (q (q (w 0xa0a64ec2570b65 0x28140984c9f85da 0x32861bc8460940b 0x10e2651c41d08c5) (w 0x31642934ca5896a 0xcba653c5cb0a56 0x95c1984ca985d6 0xaca656c3131957)) (q (w 0xc4c1964caf9246 0xcf419d8c529963 0x32d625b84389967 0x12dc65bc65d11b1) (w 0x32ee0db82ae9973 0x1e3a65ec8dd12f5 0x33061768cbf84ae 0x32f2661c2670509)))) (q (q (q (w 0x138c3284cbd8be6 0xcfc19d8b46998b 0x331e35d81ae968f 0x314a664c2150345) (w 0xcf419d885b0236 0x264a629c46b0fa2 0x20ba665c2b50336 0x25244218ccb18ae)) (q (w 0x1dfc47a842d01b2 0x215c19c87d10bb2 0xa62629c33d18a6 0x315c3e84ccd8612) (w 0x333e176832e98af 0x5400780190e81 0xdd45ed4cd190fa 0x57a5edc46708c6))) (q (q (w 0x1682669c4bd013a 0x11dc1cd4cd5846a 0x11c42f44cd7877a 0x336e02281a299b3) (w 0x14dc29d822d0359 0x337e28c87ee99bb 0x100430c83b90709 0x42414b4ce18ae6)) (q (w 0x27d2671c26f056e 0x180457d862d0a42 0x3dc3394ce58e52 0x643a84ce781ca) (w 0x33a63ee800f002a 0x33ae20d81030ce9 0x253e256841d129d 0x7ea676c9331439))))))) (q (q (q (q (q (q (w 0x18bc315821b059a 0x10401a81d099df 0x1e863d0828499e3 0x2ae25f9c41d17e5) (w 0x752679c40d0236 0x656043819504be 0x337a67ac57f0a59 0xfec2cf4cdf8aae)) (q (w 0x7cc1874cf7847e 0x5f464f430f83d2 0xefc04a4c9f82f2 0xccc4b38b32812b) (w 0x33ee4008cf984ae 0x2b1c22588e9116d 0x2002563c4d7063a 0x2dd40974cfd9996))) (q (q (w 0x48c525871e96eb 0xadc1378813024a 0xa54063871e99ff 0xaac0d8898913d6) (w 0x206c0bb89fb1602 0x2c52680c2b704de 0x156c0ec4cf199e2 0x31c4184d0380b6)) (q (w 0xadc6788d030e3e 0x2b7411b823119f6 0x33ea418c313056e 0x20c44c482930336) (w 0x9bc40d81770626 0x95c3654831856e 0x31c38f89eb05be 0x20040898b0101b2)))) (q (q (q (w 0x20c44fd87c91a02 0x2b8467f4cf1856e 0xb7c0dd8257102e 0x206c6788295131a) (w 0x3404400826f0556 0x20c615b883113f6 0x20c4414865b19c9 0x20c615b881b02ee)) (q (w 0x2bdc41489d51265 0x2c040928813081a 0x424082880f0e3e 0x209415b881b02ee) (w 0x263606381131062 0x44c5d8cbb1025d 0x26343f282f301b2 0x2c041898831104a))) (q (q (w 0x278c5364ce5856e 0x4bc34d88f51186 0x42c407849f05e6 0x26343f28ce50e3e) (w 0x20c441280d9018e 0x155440b498d8226 0x2042a38b5e93c7 0x26364c68cfd0226)) (q (w 0x204a503ca0716bd 0x197c237882914d2 0x203c2ad85ef0bd6 0x1f9416f88250206) (w 0x206c4fd89df1492 0x2634418817715ba 0x76a5afc2b704de 0x2d7c38f80350ab6))))) (q (q (q (q (w 0x277c52482af036a 0x84c107883104de 0x5dc4fd82cd03f6 0x206c15b898d15ba) (w 0x204503813483b7 0x292406c81db1002 0x20c440d817713be 0x27ec15b826f15ba)) (q (w 0xc4c67c41db931a 0x76c149819b1002 0x26344fd82b704de 0x20c6622842a83b7) (w 0x5fc0bd83610a75 0x278e4a589e3131b 0x2db20edc1db0f91 0x24520bdc17902f6))) (q (q (w 0xbcc42c4915824a 0x292612b8b32940f 0x20042eb8789139e 0x76c41082b51667) (w 0xcbc08988fc96bf 0xa4c06c82df025e 0x1be4351819b1996 0x9bc3e485df0f12)) (q (w 0x2ccc0ed882116be 0x20820edc1db1042 0x2da409a45df8bba 0x46c56348fd8bb2) (w 0x2d7e46e88b69667 0x2ae632c84cb1571 0x2dd2550c1bb1541 0x23ec2254b6d8226)))) (q (q (q (w 0x311603d813491f7 0x202400c800f0e3d 0x33962e782968e3f 0x27f2678c55b0bd5) (w 0x5ec4004cf9833e 0x33f61dd838499f7 0x17ba581cb030a71 0xf2c1ab4cff8ab6)) (q (w 0x340e2378c0a9a03 0x1b02682c65f0bd5 0xfd451049e393c6 0x24a464f4d078a9a) (w 0x2012684c1db100a 0x1fba64fc1db193e 0x1b0c5244d0b9a0e 0x208415c88011a12))) (q (q (w 0x3436684877f0bb2 0x17ba5facd0917e9 0x20844078d0d08e2 0x156467d4d0d97ea) (w 0x1f24686898d102e 0x208468487570d86 0xae42f7481797ea 0x156c15c8d04931b)) (q (w 0x2844372866719f6 0x2fd63e481db100a 0x76c40286df1421 0x17cc5fa882899f7) (w 0x5fc0be8cfb0cfe 0x5fe40b87c9081a 0x20845fac91d1421 0x205c3e4817f19f7)))))) (q (q (q (q (q (w 0x20120bfc1db100a 0xa1a40bc1db17ea 0x1f2248dc5d91236 0x5f448d4817902e) (w 0x246e0ed880502f2 0x33c240bc8171041 0x199c0bd4bf58572 0x1f245088cf18dca)) (q (w 0x201440b8bf51002 0x209440b866103b6 0x12fc317481782fe 0x34363308cd89a13) (w 0x5fc4128817101e 0x344608d81329a1f 0x5ea689c55b1a1d 0x343c689880113c6))) (q (q (w 0x2474141417b8f92 0x278e1f68512923b 0x15ec26f881b0e3d 0x24cc6768b2507f2) (w 0x5dc48288d90436 0x1f220bbc4b71036 0x5ee0bd88211666 0x205c407865d02ed)) (q (w 0x5ec414817f104a 0x5ee496842a82ef 0x20120bfc2b90bd5 0x10f238fc1db1422) (w 0x12e43f2481781b2 0x201406c80e90876 0x204c236841703b6 0x5e40be828702ee)))) (q (q (q (w 0x5e667881db100a 0x5dc409846d1319 0x20042ad81791002 0x29220bcc7c902f2) (w 0x20020bec6e50cce 0x204c237817d131a 0x5f4400855b02ee 0x5e438f880e82fb)) (q (w 0x177c0bcc7c902fa 0x177e022835682fb 0x2c1238fc4bb159d 0x203a400c41708d6) (w 0x1e243748a1108d6 0x20140bb881302fa 0x313a0bec7c903b6 0x5e467d481b8926))) (q (q (w 0x10ea414c1db100a 0x20a43e44a118972 0x5dc4098417101e 0x249464f882482ef) (w 0x36407486e90fca 0x5f42ec891b0f12 0x20140bc882102ee 0x1f24414880f03b6)) (q (w 0x5e619f871a82ef 0x1c620bec33f0e29 0xcfc28b41db867e 0x1c561e98c868a2f) (w 0x319238cc2b71601 0x31e43e8471b882e 0x1f9615a8b148f93 0x324a402c9490fa1))))) (q (q (q (q (w 0x5d4669480f8786 0x20862b08cd69027 0x307a070c0e10cdd 0x15843b0466f8022) (w 0x209612989e08ec3 0x2321f1c4d307c5 0x992045c08b0012 0x2e6a046c26303d2)) (q (w 0xffc1f142638936 0xf241e6816084cb 0x5dc0738b4087c7 0x2dbc2e38c269053) (w 0xc24262862f0c66 0x2044bf491b8212 0x25fe32e897c9293 0x18ca4f0c92d0511))) (q (q (w 0xadc2f64a498796 0x105408b844c959f 0x22ca58ac3611603 0x29b25a0c12f11a2) (w 0x16ec2e0861d11f2 0x2e6e1b0853696df 0x6b260fc6010ba1 0x45c2254c65809e)) (q (w 0x45c1b3898098f3 0x26060bb88b30892 0x2f3a643c3610899 0x10742344bcf8216) (w 0x126c4e184289927 0x260a64fc8c311ea 0x10ac214861d005e 0x260e0bb88c311ea)))) (q (q (q (w 0x3e2669c22d0b29 0x335e0bb86650d26 0x1742678c1ff0321 0x2e4c2ea4cfb8c86) (w 0x154c2b58a7c9727 0x278e4f1850c94fb 0x2c824bec65b12f9 0x15cc2158431069a)) (q (w 0x18c2687c1770c2e 0x138c2344d13897e 0x88c11685b29a2b 0x30e62dc8c389a2f) (w 0x232a68cc46b1969 0xbc430e48cb84de 0x17e426686389a37 0x46c267844a9a3b))) (q (q (w 0x133426989129a3f 0x9a445e4d2182ee 0x101c202800e917b 0x34962be862a9a47) (w 0x29ba693c5cb087d 0x5dc3d84a6f82ee 0x276e0bb89da8f63 0x1a332c1770cc9)) (q (w 0x5dc334400782ee 0x2c860bb8b208cd3 0x19aa339c1770ce5 0x5dc338466b82ee) (w 0x1b560bb86d48ce3 0x1b4236bc1770dad 0x5dc34746d182ee 0x1a460bb86908d1f))))))))) (q (q (q (q (q (q (q (q (w 0x21c20f3c17703cd 0x5dc489487182ee 0x2e860bb8ba09227 0x2d2217ec17705f9) (w 0x5dc3754b4982ee 0x2e0e0bb8b828dd7 0x339a3d0c1770f41 0x40439d417782ee)) (q (w 0x26362ad898c99cf 0x14ea694c6710da9 0x28c0b84d2b86ca 0x34b646382ae82e3) (w 0x1532697c0f11351 0x34c628c81b70aae 0x10401e814b02c5 0x19c435a4d338016))) (q (q (w 0x1a9409f4d35831e 0x4fe338866b0daa 0x1a9636886bb0359 0xe6a69bc46f1811) (w 0x48c2314d398ce6 0xf245244d3b883e 0x34f62e4862a9493 0x3c469fc0e90fe1)) (q (w 0x29542dd867a9a83 0x87410d81649a87 0x6ce0c181b2843b 0x3516369873d0945) (w 0xa0c142802d1a69 0x351e1f584089a6b 0x163431c83db0b55 0x1e143b8877d11ba)))) (q (q (q (w 0x134c1ad84489a93 0xd8c0bb81da9a97 0x46c5a04d4d86c2 0x7a40f9830c9683) (w 0x354608c866a9a9f 0x153a6a9c2b51391 0x335a6aac1b906ea 0x6c44ce4d578176)) (q (w 0xae415882ad133b 0xac44ce88449ab3 0x356e4998658933b 0x34e262ac2eb18a9) (w 0x46c2254d5d8696 0x6dc2a94d5f89ae 0x1ba447a86e29ac3 0x18b2371c7890efe))) (q (q (w 0x14a26b1c5690ade 0x15a41d185270bbe 0x6942a943a38ada 0x359602f8a208bbf) (w 0x155c2b6856b1635 0x174406586ec9637 0x15b42b78b1f052a 0x359e0be87168ddb)) (q (w 0x72a6b4c5f31191 0x3c40984b399672 0x35b635181309ad7 0x35be2b5856f0ca5) (w 0x244a6b8c4b711b1 0x1d5452b4d738aea 0xaaa3aac5870a7a 0x30dc1564d75837e))))) (q (q (q (q (w 0x9bc6ba4c378556 0xd841c24d758e32 0x35e64b282829aef 0x282a6bdc6731041) (w 0x282e2a982b306b2 0x18aa6bec04306ad 0x149a6bfc5690ade 0x7bc66dc52919b6)) (q (w 0x22926c0c56d0ad2 0x1be44bb4d838cb2 0x361e25c850e9b0b 0x1fe26c4c9451139) (w 0x11bc5104d8b9a26 0x346620b8d189b1b 0x363e25b8417189d 0x35826c8c94d08c5))) (q (q (w 0x19626c9c56d0ad6 0x36562b5856f09c6 0x33162b5856f1989 0xaba6cbc0f11681) (w 0xe8a526c26f149a 0xba436b43a388e2 0x9ac4ed4d9985c2 0x44c1594d9b84d2)) (q (w 0x1ac43684d9d8626 0x17d424a86189b3f 0x368e179878e9b43 0x194a6d2c2ed0f1d) (w 0xb7c19a4da78626 0x36ae0408d109b53 0x369e2b5856f1b4d 0x22ea6d6c11b1165)))) (q (q (q (w 0x90c4a24daf8236 0x36ce04081ca9b63 0x15bc16f82ed157d 0xc4c6034abf8ad2) (w 0x1960348064980f 0xa0a034ca9f0851 0x162c4894a9f8312 0x36de14083349b6b)) (q (w 0x186a6c0c2b91b01 0xadc6c04db98be6 0x36ee4608c869b03 0x19c435e4dbd8dde) (w 0x17ba6e0ccdd1b7f 0x15541d1cd810746 0x370e0c482889b03 0x17440df80110845))) (q (q (w 0x7d42b7826f149a 0x15542ad856d075a 0x16f45cd43ad8746 0x1e943988759115a) (w 0x37162ad83a2949b 0x2e6a6e3c0f112a1 0x156c41d490d921a 0x28546884dc98746)) (q (w 0x372412b8da70666 0xcd449a8a6a9b97 0x213c45082ed0be6 0x2b7c1898d751812) (w 0x7d460588a50b0e 0x224c6e481c104ae 0x1d545758ade9aeb 0x22ec45281130b0e)))))) (q (q (q (q (q (w 0x11bc44483611b96 0x224c12b8d750bc2 0x37241d180810aaa 0x15bc32f8c7c9aeb) (w 0x297c34c43a98752 0xc4c15881130266 0x69460488a112aa 0x20412b83610eaa)) (q (w 0xea445285871b92 0x35d426585551126 0xc744aa47558746 0x222469b88a11813) (w 0x224c6e482570eaa 0xe8c2aa83a9114a 0xcd21d4cd750996 0x2afc07887559766))) (q (q (w 0x11bc43e83ad109e 0x2041d485e108e2 0xea66e482570746 0x15a42b784bf0c55) (w 0x25d64ba8a6a875b 0x2e6a1d4c3a90fb9 0x25d43d285bd0eb2 0x2ece1b0858714d6)) (q (w 0x36ec4494d7589ae 0x102c19785550dde 0xa7442785d1157e 0x3314444811b056e) (w 0x229432983130ada 0x15bc1d183a90bc6 0x72a2b6c7dd0ad6 0xc324b3c33512ce)))) (q (q (q (w 0x7bc6b183ad056e 0xe8c1d485e303f2 0xeb65778d6883df 0xeb2577c06306f1) (w 0x213c55f8dc9863a 0x95c6c08893056e 0x7bc4508dc51076 0x15b41d183a90bc6)) (q (w 0xe8e0c4852c83df 0x2a7a1d4c0410345 0x1c0c1a7456d84ce 0x133422445e38ce6) (w 0xc5c5cb4a9f8826 0xf6461c8448957f 0x15bc1848d129b03 0x2c3444e4d138ad2))) (q (q (w 0x371641d825703de 0x4c26e5c2571619 0x2041c64dcd8102 0x1fe4689884e9b9f) (w 0x1be46568d6e8ff3 0x176c6b1878905be 0x7bc44e883b0cba 0x19aa656cdc5114a)) (q (w 0x1bc3688ab9082a 0x34445c3811b00ea 0x157c2b5856f0632 0x1be40f7889d10ca) (w 0x344e3c483130d46 0xc4c6898d951111 0x358e178878e9a27 0x17746e288a51a26))))) (q (q (q (q (w 0x32b4450883b0fba 0x1be419981ef113a 0x7bc44e85dd0f12 0x186241dc83b04ae) (w 0x3622656c5f508ee 0x4743394d1383de 0xb9c30d4d6f822e 0x37164898d898bee)) (q (w 0x16cc2c38b1b1125 0xd646c94b1b9076 0x29ac6c9c4491126 0x230441d85f90826) (w 0x34c44494dd191ba 0xba417787f89ba7 0x1fe420089128ff3 0x374419a8b1b1b02))) (q (q (w 0x1be446088dd0ee2 0x17743c4877d0f0a 0x7bc44e88650abe 0x369a3fcc3170636) (w 0x1fe44528b1b8cba 0x22dc2c38d928ff3 0x1df446088dd0c7e 0x7bc44e883b0bb2)) (q (w 0x35c4679887c9b03 0x1fe46c088a50cba 0x7bc44e87dd0ad2 0x35c625b8d7e8ff3) (w 0x21f66b88dad10f9 0x374a3fcc7f91141 0xc744524d718b0e 0x36061898d951aff)))) (q (q (q (w 0x344a6d3c58f0da1 0x1fe63fc88891b02 0x16dc08e86a50a71 0x344e2c38a6b11f6) (w 0x157c2b583171ba6 0x23744a588c10382 0x1f7441d85d90efa 0x2c6c45281ef113a)) (q (w 0x22dc6898d929ba3 0x23040e0855f16e6 0x17643be88dd1296 0x7bc44e87dd1076) (w 0x229432e887c9a27 0x1df44608dd11a26 0x1f74129824b0bb2 0x21f645081ef113a))) (q (q (w 0x18fa58dcb1b1afd 0x237441d856b1ae2 0x7bc44e85dd0efa 0x331632e8cc49a27) (w 0x33144528b1b1a25 0x331610089129637 0x1fe443e8b1b1111 0x8437547f99142)) (q (w 0xbb41798051082a 0xcd4227844b16ea 0x1be44328d110236 0x23046d687890d46) (w 0x22743fc85d90efa 0x19aa43ec7dd03de 0x2dd402884150042 0x46c368844f0896))))))) (q (q (q (q (q (q (w 0x21942af8d11170e 0x23043c486a30df2 0x22743ee85d90efa 0x92c12987f903de) (w 0x19c510487d90fa 0x344e2f98a6a9637 0x1df446e8a6b1ba5 0x227441d856b0baa)) (q (w 0x365445285f303de 0x1fe443e88890626 0x9bc48a86ec9ae3 0xbb44278d7f856a) (w 0x1e2437c832f05be 0x22743fc883b0bba 0x35c443e888903de 0x21f6129832c8ff3))) (q (q (w 0x1fe2376c2df0dd9 0x19743284d7189ae 0x22926c9c56b0ade 0x132c4508d931ae2) (w 0xef42d54d718ff2 0x94c69083b51b27 0x18dc18d8317066a 0x1e2437c88650abe)) (q (w 0x22742ee87850ee2 0x19aa6d6c7f903de 0xbac6c54dd186c6 0xcbc16f8d7f109e) (w 0x20ec2b4856f1b02 0x22842ea87890df2 0x35c444481ef113a 0x228612589128ad3)))) (q (q (q (w 0x20ec6b8c0d91995 0x1e243518a1f109e 0x22743ee88890bba 0xed42da47dd83de) (w 0x3606189832e9aff 0x15cc30c83b50b55 0x1e143b8877f1186 0x15a46d68ab29b17)) (q (w 0xc4c6c181ef113a 0x15ac2b782ed065e 0x1e2437c87f90996 0x22742b488890bba) (w 0xe122b7c7dd03de 0x6dc44947dd87be 0xc9c18e82ab1ad2 0x7e40fa82b504de))) (q (q (w 0x7d631a85691076 0x7d20fcc3db0fb9 0x22742eb877d11ba 0x1bb419741f583de) (w 0x24542ee87890df2 0x227441d82b504de 0x15bc6ca831303de 0x374a0fac1f5114a)) (q (w 0x362c48946ed9ad2 0x157c31b8321063e 0x13642b485f310ca 0x15ac37687f909a2) (w 0x1df446e85691076 0x175c3bf88c31482 0x7bc44e85690be6 0x22722afc1f5109e))))) (q (q (q (q (w 0xbb419781ef1286 0x157c4528d950626 0x15a42b781f5109e 0xc6c18b86d483df) (w 0x157e55488c883eb 0x32f43be45698b0e 0x103464f456b8bae 0x1bb60838a348adf)) (q (w 0x25c23eec2570391 0x250c19647f985da 0x213e2db85389077 0x14e2432c58714d6) (w 0x19aa444c22b045e 0xf6c2d9489381ee 0xbbc0fa489d87ca 0x1546ab48a58f1e))) (q (q (w 0x23042068abb0892 0x28d63e885db0efa 0x2c9264fc11b16e9 0x11dc5d74cbd8cba) (w 0x794367867e975f 0xd9c5b346cf8ace 0x19ac36787171302 0x252c460840d000e)) (q (w 0x1b6c39f84a69303 0x360e1ca84a696cf 0x2ac2367c5650d9d 0x36b624a8d958bea) (w 0x71c0e58223035d 0x375603d81ca9ba7 0x9b26ebc057038d 0x186a0efc19103be)))) (q (q (q (w 0x7740d74dd98bee 0x33c40c881c91bb7 0x46c6e64ddd9ba6 0x3786161867e9bbf) (w 0x19c435c86b51bb9 0x1a8c6d54de38cd2 0x7226f2c5db0f12 0x4c26f3c1c719e2)) (q (w 0x1034216844d06fe 0x1a8c6f5c11b1bd3 0x1dfc47a8ded8f12 0x37be2ed877d1182) (w 0x34426f8c25b0b69 0x11343c486a306fe 0x176c3be88c10236 0x1446884df3881a))) (q (q (w 0x20e4417839b0ce6 0x11dc460844d07be 0x241459988409beb 0x37d424d883f0612) (w 0x1a8c6f984290926 0x3bc3bf88f50f12 0x37bc07587e901be 0x1df4460811b1166)) (q (w 0x37ce6f2840d0bb6 0x37d62b0856717f9 0x2dcc5d088a51289 0x37de29a863e914b) (w 0x9b21ccc399094d 0x23046f64df98ce2 0x379441680f10efa 0x37cc2ed877f11ea)))))) (q (q (q (q (q (w 0x1ab435d8ddc9bdb 0x72a6f9c6d30e2e 0x37ee012803104ae 0x33a26fec6bf1bb9) (w 0x1ab46fe4dff89be 0x37ca0edc51703b6 0x3040ed867f08f2 0xb946ec41db9bc6)) (q (w 0xd341ad8d389bb3 0x176c60c877c9be7 0xd6c0ed4c19881a 0x273c3be840d069a) (w 0x1541dc85db0f12 0x23042248c1906fe 0x2aec20685db0efa 0x10ac2168ded0fa2))) (q (q (w 0x10342ed877f11ea 0x306612b8b3083b7 0x37f62ed87850ee2 0x6a448941db83b6) (w 0x331c3684e0186ce 0x21945758c22998f 0x2b8e0f78ae295d7 0x34e2701c1bd0a9d)) (q (w 0x38160798497093a 0x72a5c5c0211715 0x37da703c021005a 0x1b4435d8dd3063a) (w 0x381c0e38245049a 0x37de02a8021005a 0x28d4704c2571c0d 0x28d62ed8789139e)))) (q (q (q (w 0x1c367835b1c09 0x2ec3e88a3501e6 0x1df4460844900aa 0x3ce55d840d0bb6) (w 0x28d62b385650cfd 0x9e40ed8ded01e5 0x9e436788a49c17 0x154003867111ba)) (q (w 0x355c3e888c10892 0xbc3e8844900aa 0x382c3bf88f50852 0x9e40ed8abb0176) (w 0x1df4460840d1bda 0x1ad46f340078bb6 0xd846e946cf8ce2 0x62c17482889c17))) (q (q (w 0x71411686d09c1b 0xcb431f828105d2 0x19ac3388ba1063a 0x383e3e880f701ca) (w 0x37dc6ab86711149 0x2dcc05d80550fa2 0x1c6f681db109a 0x112446e8789139e)) (q (w 0x10342ed877d1182 0x80414440079576 0x2d6436848a58316 0x17e41cd48a5914a) (w 0x2d6631f863d07c2 0x1b440c5837f0395 0x2dcc4528b590642 0x23743c486e9139e))))) (q (q (q (q (w 0x23d4215842d0772 0x154339866b0efe 0x176c3be88c10892 0x2dc43e88abb081a) (w 0x22962ed877d11ba 0x18fc2fc83e116cd 0x47c4524df78c7a 0x29ac6e948a59576)) (q (w 0x80411186d10d76 0x72c0e385bb04d2 0x63401282870512 0x1ba44e7842d114a) (w 0x1543bf88f50f12 0x2aec20688c10892 0x176c3be88dd16e2 0x38462c7863e914b))) (q (q (w 0x273c37c8b731c1d 0x15446e8b710f12 0x176c3be88c10892 0x22964528abb081a) (w 0x37cc6a685f90cfd 0x383e072840d0696 0x1e6f688a5000d 0x382a452c02f1bc5)) (q (w 0x1aec6e94de386fe 0x38060e386d11c02 0x382e2fd82c10c79 0x1b445d083190659) (w 0x11e433f826904f6 0x19c41b08df302f2 0x1f44206818d0cd6 0x378a13dc0550772)))) (q (q (q (w 0x1543e886690d72 0xe5423d81709c27 0x9541948e010d16 0x71c0e582231742) (w 0xa241348e13004a 0x1f44706827b050e 0x273c37c80550772 0x10b43c486e90d56)) (q (w 0x11243bf88f50856 0x10342ed877d1182 0xd6c36941719576 0x9ee1dc84a70e7a) (w 0x19fc1ad83611acd 0x9ee1dc827b0c2a 0x306455d811f02e1 0x76c2ed87850ee2))) (q (q (w 0x353433f41719bda 0x9fc3e8840d08f2 0xb8423c85fe83b7 0xe6223cc2830cfe) (w 0x91c36843938726 0x1c5a2ffc24f0733 0x1b4239ec49b092a 0x2292700c3150632)) (q (w 0xe32452c36106fe 0x129c19683b50386 0x62c14081db1c02 0x1f440bb874301ea) (w 0xc640d741c3884e 0x9f45d081c5065a 0x10340e1847904d2 0x35341b087d102ee)))))))) (q (q (q (q (q (q (q (w 0x1f440bb87430726 0xe3c6c141c381ea 0x1be40e1877c83b7 0x26dc3c486e9139e) (w 0x19c433585d50f0e 0x15407b86690d72 0x32720e1c7d10176 0xe6c1ec839387c2)) (q (w 0xbb46d6849b169e 0x1dfc46181c30c1e 0x5dc2ea87850ee2 0xcb20e1c7d100aa) (w 0x37cc70085fd1742 0x9fc1408a350cfe 0x35341a58de30316 0x1ae4338866b081a))) (q (q (w 0x1f4405d80f70cd2 0x10340e1842900aa 0x1e244e786f90efa 0x11242ea877f11ea) (w 0x10342ea877d1182 0x5c40038ded1576 0x22940798428800f 0x2ec6f687d1081a)) (q (w 0x23d43c489cf02e2 0x230422480550efe 0x2aec20685d50efa 0xeec2da4007800e) (w 0x18a429640f38766 0x70e25f87f682e3 0xf861a583631be5 0xe6c226812102ed)))) (q (q (q (w 0x394206834b07c2 0x375a23cc4d5099e 0x18a6090844d00a2 0x1354267839b02ee) (w 0x21845b348a5881a 0x10ac216847d0772 0x218612b889d1832 0x35365b383bd1afd)) (q (w 0x103426784790852 0x33226bfc0f5113a 0x3326296803d807a 0x353644e84771a99) (w 0x95c60c8d7f10c1 0x1c6f687d1081a 0x1df4460877f11ea 0x21862ed87850ee2))) (q (q (w 0x14e26bfc1210899 0x16fc135826913b6 0x375e3e884789b07 0xa226f1c0730715) (w 0xe6a17ac18b05ea 0x1ec43398245113a 0x9ac144818d1c1a 0x2e840d34df3850a)) (q (w 0x69e36e891300e6 0x69c1ed83e51939 0xa145a782691be6 0x69e30782ed1c1a) (w 0xe2a6f9c4d50735 0xf7c1ed844d009a 0x11f424d81a69c27 0x1ba44e787d10856))))) (q (q (q (q (w 0x1e143b888c30f12 0x10342ed877f11ea 0x15841dd88a4834f 0x9f42dd84270c3e) (w 0x229230fc7d104fe 0x2d3c452c49b0fa2 0x9fc13e861f0852 0x23044618789139e)) (q (w 0x1dfc47a860f0efa 0x9f60d3840d0bb6 0x103451a88c11bad 0x69c2ed877d04fa) (w 0x9fe6f6800710c2 0x1f4430fc1771be5 0xd8c03983889baf 0x22941408cbe9be7))) (q (q (w 0x9f451a827f0852 0x273c0038ded034e 0x21843be88c10f12 0x10342ed877f11ea) (w 0x321c1bf8ddc834f 0x19cc060827d889a 0x1cfc0a884a68183 0xb2c16187d10db6)) (q (w 0x304001802b04da 0x1b741cd86b50d7a 0x1aa44e788c10fa2 0x10b41dc847d0f12) (w 0x176c3bf88f50856 0x77a001c4d5081a 0xf6c6f141df8d6a 0x18a40ef86dd07be)))) (q (q (q (w 0xee400180050002 0x26dc215842d08fa 0x1dfc3c389cf11ea 0x1f4420685db0f12) (w 0x69c0038ded1182 0x312001cdfd15d2 0x2de2062c139023e 0x6a41268ba114de)) (q (w 0xac6e981c70396 0x3143398031004a 0x1b741cd8b670d7a 0x37b43e884d50772) (w 0x1e2435489cf0f0e 0x11f4001877d146a 0x23d4215842d000e 0xae20685db0efe))) (q (q (w 0x1ad2062c3631afd 0x14c22641df8e02 0xd8c136c0731bce 0x470986dd0d6a) (w 0x10ac1dc802b04ff 0x1dfc47a842d08fa 0xc51a8787136e 0x1e244e7877d1182)) (q (w 0x1f4400381a70bb6 0x3812001c40d1bda 0x109c5b380e31be6 0xac24e8d4c8057) (w 0x26dc26a8c1904ae 0x1e143b884770f0e 0x34e2015c7d10bb6 0xa0626784d504fe)))))) (q (q (q (q (q (w 0x2ec35a86bd04f9 0xbc140887504fe 0x95c079827d899e 0x273c3e88c1901e7) (w 0x26dc3be88c10f12 0x10a43c287710f0e 0x176c3bf88f50056 0x69c0038ded081a)) (q (w 0x16644bf40038006 0xb0e2be81a28057 0xe8a165c2570b69 0x7bc0fd43a38ae2) (w 0x21860f7898e83f7 0x27323b3c1ef0ecd 0x7bc18148a583de 0x263e0f789de8607))) (q (q (w 0x249a4c3c1ef130d 0x7bc499492783de 0x26260f789889267 0x2bca4e6c1ef15f5) (w 0x7bc42249df83de 0x3e0f7800e908b 0x6200ac1ef0029 0x7bc404401983de)) (q (w 0x29be0f78c3a9013 0x33b2574c1ef19dd 0x7bc6914af383de 0x2de60f78d5895f7) (w 0x6ca60cc1ef1ab5 0x7bc4ce41b383de 0x2676103819083df 0x1b4c35983df04d9)))) (q (q (q (w 0x3e43ed86930d2e 0x23043e880050002 0x3e60078752800b 0x10a431083bb04f9) (w 0x103424f82f30fb6 0x37943e881a7000e 0x230c47a8789139e 0x26dc3be88c10efe)) (q (w 0x9b60e085db0f0e 0x1f440d380f3000d 0x23043c489cf1bca 0x1dc43c389b70efa) (w 0x1dfc47a84290f0a 0x3ce20681c10bb6 0x19fc0e2853302f1 0xbc430a8ba10322))) (q (q (w 0x1b743588cbf05ca 0x2fc22683df0e7a 0x69c2068cd71aae 0x1e244e78de50fa2) (w 0x11dc2ed877d1182 0x382424d81c1000e 0x3cc23b849b000a 0x37940d38007081a)) (q (w 0x176c3be8789139e 0x37943ed826d0382 0x30413d844c800b 0xe6c35a86bd023e) (w 0x9fc26a88750502 0x69c65f87d11182 0x1e244e7877d1bca 0x11f42168787136e))))) (q (q (q (q (w 0x10ac24d8a61000e 0x1dfc47a840d000a 0x10b2003c1c10bb6 0x1dfc47a80051bf6) (w 0x10342ed8789139e 0xc6f287db000e 0x24cc32a40038382 0x1f8432e86010eee)) (q (w 0x163e587cf0fc6 0x1d3a003c0190e8d 0x3060078019002a 0x3ce0018ded0f99) (w 0x10a20d3c0f1128d 0x5407c426d88f2 0x60414b40f98032 0xd243c5427b830a))) (q (q (w 0x9fe3b885ac84fb 0xa0600780190e75 0x30321ddc3bb0b55 0xf14315453381b2) (w 0x1a5e2be89008cff 0x1882359cb6319b9 0x144226478b85da 0x37c6b781330ce6)) (q (w 0x16ec1414947881a 0x30ee176861c9743 0x1f3a66bc2b501e5 0x322261dc7e11876) (w 0x540034c898aae 0xba436a4007801e 0x251c1cd4ced85c2 0x36466580f299df)))) (q (q (q (w 0xbcc3f44d23981a 0x303423c87ce9aaf 0x10a45ab877d1182 0x10342ea877f11ea) (w 0x4a41c544799a46 0x33bc1ef83db089a 0x23043c486a308f2 0x2d5c3c389b70efa)) (q (w 0x1dfc47a8429005e 0xd2c606840d0baa 0x17543bf88f50852 0x321c4254479881a) (w 0x10341ac844719be 0x2514115853c99df 0x170c12585a302f2 0x19c46fc89830716))) (q (q (w 0x33bc2268129023a 0x32b461d80df01e2 0x2304079847908fe 0x1e1c4db877d1296) (w 0xbc4618b5316ae 0x17543bf88f50852 0x5e66918c0d081a 0x332a23ccba10c39)) (q (w 0x9b421545338a66 0x1dfc3be88f51182 0x348c2ea885304db 0x5e6206817910de) (w 0x165c57484bb19d1 0x260e4bf8b250b32 0x260a5abc2211311 0x260e32e86010f96))))))) (q (q (q (q (q (q (w 0x20c261dc57b19d1 0x19743bf8a6f11ea 0x103440188410bb6 0x14cc66b826f0006) (w 0x1f3a299c1790996 0x20c64de87c701ea 0x201c677c30311dd 0x1eb26acc65d097e)) (q (w 0x33ba6adc175138a 0xc946ac80f10f96 0x20c425f865d164a 0x14cc0bc84cb181a) (w 0x215413685da82f3 0x1034299817910e6 0x9b6077894682f3 0x2162299c19b1aa5))) (q (q (w 0x66c6444c0d85ca 0x1a8c46089469ab3 0x176c07787890efa 0x2fc24a3c39b193e) (w 0x232c182898f1266 0xaba6bfc26f17e3 0x7426eec18314b2 0xc4c49981931b62)) (q (w 0x49c0da805b0556 0x6d4157826f1bba 0x3fc0828c9f0ea2 0x37740798d7f01b2) (w 0x36c6221826f19ae 0x251e3f689470f8d 0xc94499898f0535 0x13546d889468537)))) (q (q (q (w 0x5e424f849b08ee 0x327c06c8d7e928f 0x35fe13784431bba 0x1f9c32e89cd1209) (w 0x3ac64f4db18ffa 0x335c0028d7f1b62 0x124c265894701e6 0x1974677400582f2)) (q (w 0xe6c1368c9e928f 0x1354136c17908ee 0x1e243be86a31182 0x126c42187cf0baa) (w 0x21a2677c00502f2 0x251a6bfc35919be 0x19743008655064a 0x19541928ae89b63))) (q (q (w 0x379e300865d1bc7 0x144038cef10a6 0x160bc84930996 0x9ac01880c50cd5) (w 0x33be21682850512 0xee423b84d516cd 0x7fc18c89129bdb 0xa243c7885904d2)) (q (w 0x17543c486e918aa 0x63a6fdc2eb01ea 0x3c46f74e058d5a 0x1f62704c0051bdf) (w 0x11341ac836b19be 0x11dc2068dd70242 0x176c3be88c101e6 0x1cf41768cef0936))))) (q (q (q (q (w 0x1f4426a8179081a 0x1dfc47a87890dd2 0x38242ed877d1182 0x36c43f04cef800a) (w 0x38243e587c719de 0x33be0bc84930996 0x135464f87d11bf5 0x11dc67780f5093a)) (q (w 0x62002c00502f2 0x9b43f14cef9916 0x1df435188c109aa 0x126c43985d50f12) (w 0x22626ebc00502f2 0xee42164dfb99be 0x24c426a80d916ce 0x5e423b840d029a))) (q (q (w 0x146eb88ab10e6 0x2d5c2994e0999ae 0x226435c853d035a 0x45c0128cbb0cd2) (w 0xf7c1f28113023a 0x9b42168b75026a 0x38243ff849d01d6 0x2104206826f19ae)) (q (w 0x375c455882b0006 0x1dfc47a87890d46 0x176c3be894b1182 0x5e400288730fc6) (w 0x5e46f7885482f3 0x7ba002c0050fc6 0x5400d41799266 0x18ca0f7c00f0032)))) (q (q (q (w 0x46c3e7426d8426 0x375e08d87e096af 0x1f1c07f81050ea1 0x46c3e3829b1c13) (w 0x9bc45782af036a 0x44c4ab80f3093e 0x1ddc6eb429b9576 0x44c4ab829b02f2)) (q (w 0x348c24980f31576 0x33cc3e74179800a 0x12020bcc00502f2 0x335c5ab429b8bea) (w 0x5e600281791576 0xa14216826b07c1 0x742240cdad081a 0xd6c39e4d2380b6))) (q (q (w 0x10341f084289c27 0x384c1768dad0f92 0x120405d80f70cd6 0x1f243c486e905da) (w 0x1542ed877f11ea 0x139426f8c3a8903 0x8747008d5a9877 0x12fc32e88d903fa)) (q (w 0x24cc61d8b249ab7 0x12fc32e88d91ab6 0x20c43e587e10cd6 0x36407880bb01ee) (w 0x1dfc47a87c904f2 0x2304224848100aa 0x2aec20685db0efa 0x1f626adc179000a)))))) (q (q (q (q (q (w 0x16140d281b70a72 0x1f2c4998af30566 0x23642be85bf04ce 0xa1416f89049b5b) (w 0x36b43f0842b0926 0x44c07987e10cba 0x12044a587890dd2 0x2aec3be88c10892)) (q (w 0x356c2158493000a 0x176c3bf88f5081a 0x5e60028cf302f2 0x3802240c02b128d) (w 0x33b43c7832f04a2 0x12fc24042498492 0xa0600a828084a3 0x12061ac83611bf5))) (q (q (w 0x32ea679c58b0b65 0x12042244d5b84de 0x21042ed877d1182 0xc206800502f2) (w 0x5e61a68388800b 0x1d4a240c4d70009 0xb740fd4dad818e 0x384e4c489c89bf7)) (q (w 0x19ca6aec34d1ab9 0x18ea70ac0df01de 0x8c40e84e178b1e 0x15ac0024e199312) (w 0x38761da838c9c37 0x308c3ec8cd71ab5 0x3cc46e8b33063a 0x2aec2ea877d0226)))) (q (q (q (w 0x2582079c0050902 0x34c270fc5851a62 0x20b2710ccdf152e 0x230422480f31afe) (w 0x12042ea840d0efa 0x35fc22440f38006 0x18ec2d2832c9c47 0x186c52081f51c4b)) (q (w 0xcb2713c5f305da 0x163c2d64e2996aa 0x3dc335873c9c57 0x38b6216842901ca) (w 0x9245ac80831c39 0x19ac3398681063a 0x3dc02a86690ce2 0x10b422480f101ca))) (q (q (w 0x23d446088dd136e 0x1dfc3be87870df2 0x17544028abb0f12 0x3cc0028003081a) (w 0xc746fb40838902 0x141dc833910ce 0x1df4460844911ba 0x3cc240840d0baa)) (q (w 0x1c4a041c0831c36 0x35745ac85bb02ce 0x10a41a58d4b1c1e 0x1540bb88dd01ca) (w 0x103421588c10892 0x142ea8abb0efa 0x10840d387d10902 0x160798083081a))))) (q (q (q (q (w 0x224202ac3b50709 0x135c31c408399be 0x14e444840f391ba 0x15942b181a5036e) (w 0x158c5cd808282ef 0xc00288390aca 0xabc089844d06b2 0x1df4460894b02ee)) (q (w 0xc41c840d0baa 0x144268cd704de 0x146f787da8007 0x12fc6d840038006) (w 0x201c4eb8822800b 0x258454740838302 0x153a0bbc84b1afe 0x9262ac81a79a0e))) (q (q (w 0x12062a78a970a99 0x3ac3ef46398ab2 0x19845fa46818ff6 0x22a2547c8530e27) (w 0x341255dc26f17e2 0xc4288b598ab6 0x335e5ac885497e3 0x341e3ff80eb0fc5)) (q (w 0x35c45f8cbf110a9 0x2bda6d8c4d71a97 0x19c26f7c40d0226 0x1b540bb8df7823a) (w 0xac40fe81a5036e 0xc4c18d831716f2 0x1cc47114b799086 0x3bc5bc88b10f4a)))) (q (q (q (w 0x10346f787cf01be 0x21446d880d90106 0x214454780031ae2 0x2a5a5bcc0031ae2) (w 0x36fc6324db1847a 0x2de65bc8d4a9b7f 0x2d9a6a5c11b15ed 0xf9c23d8e0f8772)) (q (w 0x5cc0b7842d0c7e 0xc7435588f50f52 0x1cdc397873515ee 0x10340898a891166) (w 0x1ea45754e1b90d6 0x22cc39987350eb6 0x386c6ad88950236 0x1f7c0a6800309ae))) (q (q (w 0x3862575c00316f2 0xbcc4d94e198522 0x12c69c49b38be6 0x18fc012813907ce) (w 0x4b40b78173085a 0x1a8c35588f50f52 0x125c39b872f0e6a 0x46c54488b3093a)) (q (w 0x1fec3ef84d7063a 0x21ac5bc840d15d6 0x2754499404b8006 0x41443681b50556) (w 0x208c1378abb01fe 0x12e001804b1152 0xefc00f836b1301 0x55422686210272)))))))))) (q (q (q (q (q (w 0x1aa4460879b02a6 0x1cac3908939099e 0x127c5368a0f1512 0x29ec087401f881a) (w 0x110c2128981818e 0x24e42db88fe941f 0x229c24f8a6d003e 0x21ac20682df1312)) (q (w 0x14cc08d80031046 0x283c6ad8add112a 0x12c3fd87df1996 0x49a00fcb790006) (w 0x6c415582311a46 0x186a025c26f131e 0x23d4461842d1836 0x20642068c870e5e))) (q (q (w 0x60c31a85f30c72 0x12c41381f1030e 0x110c16f83090522 0x383a31cc0ff0226) (w 0x18fc23d83e70672 0x1ea40b78173085a 0x1cbc39a86ab11ea 0x135c54488b30e6e)) (q (w 0x18e42994173881a 0xf9e00f8b791996 0xc9c58c83471395 0x6d456b80ff020a) (w 0x27ec56e82af0306 0x7c137863507ce 0x3fc148804a87cf 0x110c52c84430a66)))) (q (q (q (w 0x27d40c989de8097 0x60c0da898f0e96 0x4140258add055e 0x9bc1f38ccb01fe) (w 0x2604665404b803e 0x12e0258443084a 0x161c6b48a710a79 0x45c6ae842c8327)) (q (w 0x134c29e875711ea 0x49a148c11d099a 0x31c57e43e7818e 0x7ec5ac8a7488f7) (w 0x2b741578183059a 0x12c299826f13f6 0xc740b9401f803e 0x387c31f404b8226))) (q (q (w 0x135c45987350f52 0x12a0b9c01f0626 0x12e0a68b791bde 0x335a31cc65b11dd) (w 0xc00f88510096 0x5de20681768097 0xac239ac6611a11 0x1fba025c04b02e6)) (q (w 0xac42ac88c71b62 0x2c2a0b9c2af0b9a 0x2d5c02547a99486 0x12e00f8bf1003e) (w 0x5de0db81a502ed 0x25843e782911765 0x210c5bc840d10d2 0x17cc0db884b034a))))) (q (q (q (w 0x21420bbc01f02ee 0x5dc42980030e26 0x7c5f8801f0096 0x10344d98a8e8097) (w 0x1fac001885119ae 0x7e5bc801f0096 0x2142025c19713f9 0xc00f82b9056a)) (q (w 0x5de502842c803f 0xa4620284070f71 0x23be3ef86811419 0x287247fc57d03f5) (w 0xf2c2c149818cba 0x1dd24e5c52b0a52 0x16142a64a058df2 0x265c1ab4a0f8c76))) (w 0x132f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8120885333),(2,1148557008099885213),(3,1135026966690889852),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,761166616981053492),(21,1148557008704356527),(25,515044718053547161499015979150),(27,92370050818182),(30,98967322140813),(37,1139538264241578153),(42,1477231810236170308),(50,972895731106242695),(52,841876606157841183800052826180),(65,89620130758708),(69,11275468937),(70,11879645328),(74,9887945740058838016004),(96,1035947774888738918),(97,12544200348019135275027),(98,188022327492615),(112,15237379929192538488851),(121,1860056473280561239),(124,981897982156111924),(158,10478165015064549236756),(159,26125523834746536901935366280785028203013233229828),(161,9224371956933029240979),(171,102265387180181),(184,9335070436322008604836),(185,76775977064510340285644950),(187,25692699239097478362071048),(188,1477227411719389189),(189,1391662868097286164),(190,26643054691),(191,140754200363177),(199,1315075283132653572),(200,1315079681447600132),(201,4686036001305194381350),(202,8560068465856640852101),(209,810742502202318980),(211,8560329705974331129990),(214,1324083581899038726),(215,1324114368627269638),(217,1040433780048076967),(223,1035923583082487942),(225,139103052849180),(237,1567320846287626268),(239,2662693),(243,1806001728584532012),(247,981897982155915292),(250,1819524075560099884),(252,180326282944580),(253,102266259734690),(270,8744747577974843482260),(275,1288056434617171990),(292,75264155684703894810968198),(296,9408979015306088562845),(305,14021056788617746849869),(306,227057674674255),(310,9445872506202152607909),(317,101167217795220),(318,114856291530370152854495292),(319,233653603762224),(320,981897982156013608),(328,1117012568382251128),(333,126035128804232467466305562),(349,1153058409375244457),(353,9335119953376042066052),(357,202317387923497),(362,1153061707239088283),(365,140754200355032),(378,11363433064927097757716),(382,307041168527758110209454997532),(385,1139514621251829917),(391,138551150149807),(401,140203706269883),(411,80273342496835),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,124804368744580),(423,1459212463857246212),(427,116561924366468),(438,812187196989031197201966596121),(443,1121523314164293758),(444,126457663250566),(445,126458200121478),(457,1657368648639635497),(460,14610298719827592052777),(461,15053020595190753755202),(463,923326993851793540),(465,124257968168997),(466,932334193106534532),(468,810742502202318997),(469,986377388634980484),(470,4686036001304657494064),(471,119860593524899),(477,1657385141381210181),(496,262470492369558261266127536146),(497,7564052382712339865754),(499,117657878831238),(500,1544795152240623686),(528,2793593),(529,981902380739747986),(559,14966907031),(572,114859316620739711664037924),(573,954848893044170887),(574,1531276106215890964),(576,9371990951566763212966),(651,26106183779),(665,12617949353),(675,163279154626568),(687,115465624213971494951764030),(692,14094924830806597222462),(693,69827377963095),(694,1387207102594252853),(695,15385147574503235821645),(700,1639378441399271468),(705,138554371571884),(714,13503584176538181550126),(719,131407076245678),(720,139654017433774),(737,1878068121400131634),(751,1071983720075411495),(753,25390246427791075900964868),(767,1783483730447704105),(773,124259512541371),(774,1144052860663316666),(783,17614197995917986568899588593723547654),(788,103374078441400680801665031),(796,1148557009912299708),(800,945894393560854486646461612094),(802,1157563659545428159),(818,1751936540138848260),(819,3481897),(820,1769950938648330244),(821,1787965337157812228),(822,4612100396326377136148),(823,1035946675980648595),(824,1823994134176776196),(825,1842008532686258180),(826,7748447747163028619411),(827,15385147558008749203476),(828,18858631216),(829,562996686222671901),(830,176478864670768),(831,9445872513898734297293),(832,1116978477548609557),(835,3318029),(837,3318031),(838,3547409),(839,1751958533056086060),(840,1769972931565568044),(842,3252501),(843,1153061709319471277),(846,571983542633005064),(848,3514649),(849,3547417),(850,32038674249289998237229062),(851,3514653),(852,3547421),(853,3547423),(855,3219749),(856,3252517),(857,108209708004949294739423255),(859,3350821),(861,3252519),(863,3350823),(866,3449129),(867,1771072099553237975048),(869,270242367599198228),(870,1787960941393371154),(871,6003756666483628574835578501120004),(872,1783483730447679532),(873,14352044320389790793794),(874,1819512527466643500),(875,1842030525603495980),(876,14499618272979467206722),(877,14794766178158820032578),(878,14942340130748496445506),(880,1265544484197122068),(881,13909259409475521249300),(884,3547445),(885,207993875794555023565875363844),(886,990910679572783237),(892,3547457),(893,3187055),(895,3252549),(896,3318085),(898,3318087),(901,3023177),(902,3481929),(903,8120721416),(905,16980582569),(906,16913375373),(907,14610298737421724516418),(908,136901949825159),(909,1121518367436087446),(910,3318109),(911,9445872495206029820064),(913,15384967400829044949012),(914,563000536660877337),(916,140754200363189),(918,2810153),(920,3449175),(922,1139548161389854877),(924,80273342496875),(925,756685010740740136),(926,119688268305299409180672066),(928,954843394345042004),(931,1134987379439861884),(933,1143994578694602878),(934,963850593599782998),(935,1035908187637710950),(936,80273342496792),(937,810728206269186100),(938,270242367599181832),(940,3449191),(941,3481959),(944,37480722203628425615786028),(946,657604719426961424),(947,1040435979876663446),(952,3481969),(953,9445719372819370082461),(955,1148557007965823149),(956,1121469982883422232),(957,1387163114612752404),(960,66527701630993),(961,9664339992),(965,1711436585126035509),(966,940899719710343969995888762940),(967,8120664112),(969,209464347951152),(970,138548934582325),(975,3137905),(976,51177427936563469212387987540404125700),(980,572025877991931974),(984,51177427936563469212387987541813526534),(988,1117012568181407864),(996,186922681524277),(1001,11843372695856515293204),(1006,162730472685576),(1010,99517144924293),(1015,1044962122311188649),(1020,175930249486377),(1024,139102651064468),(1026,66526158282805),(1028,140202699489415),(1030,9445872513899875238061),(1031,9445872495206566863053),(1033,923324245609709713),(1035,972894631594852373),(1037,972894631594336349),(1039,544968543817842708),(1040,15053034108739421585474),(1042,8389361709),(1044,14942159953224739758086),(1048,98966516178965),(1053,66524614721584),(1058,9408668237791386419350),(1063,1612356293946564646),(1068,8120680508),(1070,8523817020),(1072,9298203972522273767557),(1074,14094924830806597419046),(1075,69827108970525),(1076,1035926876180766772),(1078,1116972980930379896),(1080,119998505593084561080893444),(1082,14942340133497879494722),(1086,175926021685293),(1092,1612345298024652847),(1097,119989023840511190087385094),(1102,202316515500080),(1104,262470492037476332793191866412),(1106,69823804956923239918264470),(1110,1540287703718486098),(1111,104465954152598),(1112,1720444885033271358),(1113,1540282755446382614),(1114,114860497212369227316109380),(1115,1720444882952806462),(1116,1265563178176659478),(1117,3468379737509561810952),(1118,11363577188362718978073),(1119,9408812373322977894598),(1120,3383639),(1121,3416445),(1122,7564052382712138514580),(1123,1071984270166614182),(1124,1720444884832018494),(1125,103366241099924),(1126,1153061708313116883),(1127,66498963579883003948712076),(1128,2810137),(1129,1265563178176757782),(1130,1540282755446104086),(1131,77380587629354832205881492),(1132,1153061709319864540),(1133,1531274456680013844),(1134,3383679),(1135,572025878327517244),(1136,11363464594523139842073),(1137,1387154318519672857),(1138,1148557009912430812),(1139,71334740735372763992096820),(1140,3137657),(1141,2810197),(1142,3121473),(1143,74959156740740544736149526),(1144,3121461),(1145,33249260510085932839911446),(1146,3416405),(1147,2629941),(1148,3121493),(1149,115465033918161135642271766),(1150,66522131365896),(1151,1139541010336301218),(1152,1153061709319864508),(1153,2810177),(1154,140204712886460),(1155,9334908288592877338778),(1156,2287666510257906286612),(1157,1153060609606459549),(1158,1661888742552256599),(1159,1148555358832672879),(1160,66525822763016),(1161,262470492037476332793191841836),(1162,968375086901174407),(1163,846777897163399315),(1164,959370087072440467),(1165,1153060607123431581),(1166,544968543817842724),(1167,120960709206164),(1168,9445872513898734067869),(1169,21476401200),(1170,9335025395928627650708),(1171,105015844151461),(1172,3416373),(1173,180871340670984),(1174,2793781),(1175,25692699239112873404039188),(1176,1139511872942481556),(1177,140200551743650),(1178,3137857),(1179,25703202864),(1180,3514709),(1181,1148557009912398008),(1182,972895730301034646),(1183,3449209),(1184,3088705),(1185,2629753),(1186,8120680496),(1187,9408979009255553384605),(1188,9664012297),(1189,3383655),(1190,116010826121366),(1191,139102919516314),(1192,15384967400829514850324),(1193,140204712829116),(1194,572025879065509936),(1195,12349366422),(1196,3121529),(1197,37783433282875301464145940),(1198,1711489362825265212),(1199,127558517137613),(1200,1035926878865449012),(1201,572025878327312444),(1202,2531625),(1203,270242368673054728),(1204,972895731307806868),(1205,1017933926738911410),(1206,175930249445405),(1207,1387154318989631508),(1208,21475328041),(1209,572024228724490262),(1210,38387896242240905932324934),(1211,21475876912),(1212,3449161),(1213,210015244730455),(1214,1148557009912447198),(1215,140204713033950),(1216,140204713033918),(1217,9408979015306089021464),(1218,262470492258846274375257702404),(1219,1135034664614461636),(1220,1139514621721690274),(1221,959382182504931349),(1222,16711876777),(1223,851279847053607069),(1224,1878069772278399036),(1225,101167217803412),(1226,187472101801992),(1227,76473118397805573772181636),(1228,137454121795771),(1229,3121495),(1230,1315111018065862660),(1231,1711437685778645084),(1232,1139534965237235890),(1233,127558516768837),(1234,1711437685778513980),(1235,1153058409375523029),(1236,279256165802983444),(1237,21475344425),(1238,1148555905367113890),(1239,563017030878871612),(1240,563017030878797872),(1241,4686035991410394767380),(1242,208915598884909),(1243,3514697),(1244,14020088513050339409969),(1245,238054401056776),(1246,810733700538114069),(1247,114860497212360430753120276),(1248,153941761531924),(1249,14020088513049064480837),(1250,8120680465),(1251,1531305793096949828),(1252,103366442524836),(1253,1135034664614199460),(1254,77380661434328480975593634),(1255,3547433),(1256,1477219165248233497),(1257,1711498158918287452),(1258,101167217877149),(1259,136901345706132),(1260,127558515990565),(1261,2150190453584585897409895756611588),(1262,54407860551667615931891737),(1263,9408668239440653861014),(1264,1535760461839237140),(1265,1153042465383112864),(1266,15385147558010427047996),(1267,1044959372122628260),(1268,2531609),(1269,136901815607429),(1270,828761849185280148),(1271,11363577184513824161817),(1272,104465953898547),(1273,3136315826187538694152),(1274,136901815607460),(1275,28186230832),(1276,92368640614409),(1277,136901949825174),(1278,1139538264241578148),(1279,1531332180906229780),(1280,102767254974397362526109716),(1281,1720444882952634419),(1282,3023169),(1283,68727597416477),(1284,153934379556884),(1285,6937173413731375992848760355668055),(1286,3394583760612538630164),(1287,945856316234981845352651374654),(1288,972894631594533012),(1289,3449113),(1290,2629913),(1291,37783433282890147018801172),(1292,279249566853939220),(1293,28186763312),(1294,1153061709319880894),(1295,153937466564628),(1296,117661570228358),(1297,153933305774085),(1298,122060220833942),(1299,21475876924),(1300,1044959372659425413),(1301,176473294159880),(1302,138004615635100),(1303,563017030878797865),(1304,62870636653085369849487502),(1305,15790975927630359339028),(1306,227056332455986),(1307,175928236277783),(1308,762637562979131893020652642354),(1309,137454121820307),(1310,8597155632980245651604),(1311,124258908332187),(1312,1711436586065240109),(1314,1135011022027194523),(1315,175925887311889),(1316,1153060606586691772),(1317,828761849185075333),(1318,1724939137335410775),(1319,216195324652494868),(1320,28186214448),(1321,127558517104804),(1322,4612235505416387600413),(1323,1333091880732508185),(1324,14362632343),(1325,1540300898461999129),(1326,1612349146651058246),(1327,15237506057473788264470),(1328,12544348967910376710164),(1329,12544348967910376710169),(1330,140754200223928),(1331,180324604715016),(1332,38388006850642804537008153),(1333,1720444884832018526),(1334,12544348966810663755796),(1335,77380661294714143345311906),(1337,140754200207544),(1338,17047216301),(1339,127558852591782),(1340,136904701427878),(1341,14362534021),(1342,631419243840446821342454792354),(1343,972895731106570438),(1344,120411020517574),(1345,118761685827731),(1346,1117010915222388856),(1347,1144050652847792215),(1349,2941257),(1350,140754200355000),(1352,38388006841633956014825497),(1353,109413756452999),(1354,74960337620640570996211832),(1355,139654017376430),(1356,66497856833789775383339156),(1357,1612345297018077222),(1358,4058770141607283441712),(1359,1540300897656692806),(1360,130857454854319),(1361,1148536666665402518),(1362,226506777952304),(1363,3800443658184345960468),(1364,1612356293946564678),(1365,1144052858179518559),(1366,136904701575352),(1367,59378191638545),(1368,563017031751532604),(1369,572025880273715260),(1370,3088727),(1371,544992186069606422),(1372,631424986680775784063212077078),(1374,124257968619629),(1375,210015244632123),(1376,1035944471051493460),(1377,1044962122310688903),(1378,4612231000717047078932),(1379,69827109249046),(1380,130857387475110),(1381,1044959369370869893),(1382,180324470497288),(1383,140754200232117),(1384,1148536666665304214),(1385,1477224662806372369),(1386,1873557925038669862),(1387,1144015472569794708),(1388,131403989008559),(1389,9445881522744840306863),(1390,101167217893526),(1391,572017632124321840),(1392,572013783363846192),(1393,76473819184912146277613718),(1394,202865264607240),(1395,4685936913315822510097),(1396,77380587633858430155210914),(1398,1657394489109307440),(1399,126457663250575),(1400,175930383761456),(1401,9445881522748464136354),(1402,66497856797758229383905413),(1403,572025877991931926),(1404,4685936913318104317974),(1405,119860794368133),(1407,116558702747783),(1408,1540278906014343187),(1409,38387453520385336395939878),(1410,1139529467276443796),(1411,9445872513899606802629),(1412,1720444885033402430),(1413,210015244755031),(1414,8523817008),(1415,69827377684528),(1416,9445872506202152796324),(1417,1720444885033214014),(1418,1540287703248216083),(1419,98966516506685),(1421,117661570228375),(1422,1445681871416770596),(1423,846777897163571333),(1424,262468981064678267941168398340),(1425,3394583752915957219336),(1426,1153061709319749822),(1427,202326179414064),(1428,693309292636407484270724194324),(1429,64079746868077093224218708),(1430,1130522268155822230),(1431,1261023840260128773),(1432,24696938544),(1433,69827109249049),(1434,3023129),(1435,1531274456948449300),(1436,544961945942654984),(1437,153937332346899),(1438,846776247694557221),(1439,633902378470284644474674446456),(1440,423386199433093140),(1441,1144034165945630846),(1442,202326045212752),(1443,196821105041475),(1444,14647975849154721423385),(1445,153934379556886),(1446,103366442524709),(1447,208924121587772),(1448,208915598762076),(1449,208915598639163),(1450,1720444884831576111),(1452,140204444156073),(1453,103366241058964),(1454,1135025313731870844),(1455,1860056471401291838),(1456,1711543788650594349),(1457,1612345298024325127),(1458,1261054627659587589),(1459,307041169708493860410606764060),(1460,3088665),(1461,66522131382280),(1462,83021248274452),(1463,37782326446705681365180436),(1464,210015244607582),(1465,210015244501051),(1466,66522131382292),(1467,990910129817288852),(1469,21476384830),(1470,1153060609606778989),(1471,1477224662940590105),(1472,175930383761467),(1473,207993875794555024665588318212),(1474,108312969494662),(1475,21475860539),(1476,815249400095285269),(1477,1333088032240345093),(1478,76170185763930494244798588),(1479,1771072098453726330888),(1480,66525151657992),(1481,66525822746632),(1482,21475229743),(1483,1720444884026376251),(1484,2941049),(1485,1612349146651181143),(1486,631424986680919950936589779111),(1487,175930384293947),(1488,1387176309222187044),(1489,1139527815861141661),(1490,981902380337037398),(1491,279249567927812104),(1492,1148548762098712766),(1493,1116978477884440637),(1494,74961592143371466978656376),(1495,1531276106215891012),(1496,279256163923705876),(1497,572024229798330455),(1498,154486752968712),(1499,1860056473280430142),(1500,1914056232663285768),(1501,1873554076412198950),(1502,180333127974920),(1503,1121517267924459668),(1504,1148557009912430780),(1505,55617155022412750564565000),(1506,752135225852895240),(1507,1896029188494884872),(1508,103366442524835),(1509,999917328869679127),(1510,959366236432547868),(1511,7859209291242790887558),(1512,18858098736),(1513,131407076245695),(1514,9445881522747927675086),(1515,1144052860663341242),(1516,999917878962077831),(1517,69823657410009289765077124),(1518,1720444885033402462),(1519,66498484090639526938181777),(1520,7895909072374262341653),(1521,69826371108912),(1522,139654017458350),(1523,12544348966810663755801),(1524,1612345298024800335),(1525,180333262274628),(1526,22012362819),(1527,175925887344657),(1529,1148538315999994054),(1530,17181909161),(1531,563016480049487932),(1532,9187550532977523703934),(1533,9408961004756541432034),(1534,1711436586065690677),(1535,131407076188294),(1536,131407277514886),(1537,119859250946199),(1538,981902380739747991),(1539,101166210342935),(1540,69827377815600),(1541,140204444418232),(1542,68727597416507),(1543,75566202636138020875944082),(1544,153933305790481),(1545,127556503502957),(1546,1540298698834763798),(1547,1153060609606516909),(1548,9408965508355497230498),(1550,69521204589670402033369222),(1551,1148557008368713906),(1552,196819494387791),(1553,1720444883556876350),(1554,1153061709118160991),(1555,8744747599968431546516),(1556,136905037242564),(1557,959367887847833733),(1558,972895731307823254),(1559,6678478045741919027240),(1560,7859128219301800099880),(1561,136904701427847),(1562,1540287703718486038),(1563,8486358059002610696360),(1564,1720444882952806479),(1565,1148557009107017752),(1566,828761849185149061),(1567,1153060608667197628),(1568,180324604780561),(1569,140754200354997),(1570,1261030437329993745),(1571,972895731307823239),(1572,572025880273862718),(1573,1720506462113882237),(1574,137454457340082),(1575,990910679573217413),(1576,1261037034668236822),(1577,14563614787),(1578,1387155418031472669),(1579,8120721449),(1580,1067452079008948356),(1581,544996034964373574),(1582,29058629680),(1583,1139548161389797533),(1584,9445732883617715323025),(1585,972895731106570390),(1586,1324083581899038729),(1587,1153060607593390268),(1588,1148557009912316094),(1589,1139547609218302100),(1590,972894631594926228),(1591,1612420065151172678),(1592,972894631259308180),(1593,999917878962176135),(1594,1121518367436087431),(1595,8560307180278941778052),(1596,12617996332616565071891),(1597,1153042465382195281),(1598,9445881521098660233422),(1599,1387137825643929620),(1600,139105066508434),(1601,1130525566757953671),(1602,572025880273805374),(1603,1540287703248683030),(1604,127006747730084),(1605,1148538865957093530),(1606,1153061706366836926),(1607,549710667370013849059780083844),(1608,77380587570808037050065092),(1609,999919528229519510),(1610,24696963089),(1611,138554371571901),(1612,999919528296767623),(1613,2695489),(1614,202317522141225),(1615,66526292156436),(1616,69521425955105635693084806),(1617,999919528296767638),(1618,972894631594926276),(1619,8560239617486827618436),(1620,175926021627933),(1621,175926021685289),(1622,1711436585126060123),(1623,1441249748434731056),(1624,175934678728752),(1625,66526292500502),(1626,1139529467276443844),(1627,140204713017564),(1628,140204713017557),(1629,1040432680939102358),(1630,140204712902846),(1631,8120664105),(1632,68727597342761),(1633,1387207095547764756),(1634,2150158270771006118243477641109550),(1635,32040297616812779986280454),(1636,8707881124070914588813),(1637,12148088980),(1638,9334867750697129189524),(1639,175930249560117),(1640,981901280825409620),(1641,13503584176538181550119),(1642,139654017433777),(1644,140754200363221),(1645,8707908162161353261224),(1646,108209708004949294739423238),(1647,15503769769),(1648,14021002745424701399110),(1649,1121513417351659677),(1650,950360688592978068),(1651,64381498707634834069553192),(1652,119860593524760),(1653,959366236768223379),(1654,1819512527668027438),(1655,77077138513694227227164819),(1656,1315079681783144452),(1657,1657381293090275375),(1658,1017926228882333860),(1659,16040902799),(1660,1139538264241643693),(1661,9482775003198496850098),(1662,1477240606530576454),(1663,136903694680233),(1664,130306356584580),(1665,140204444410040),(1666,140204444549304),(1667,1144000075715485717),(1669,70126220951341720818466950),(1670,139104932921557),(1671,56494725391962349291945290659000385542),(1672,153937466564616),(1673,1720444885033345118),(1674,1148536116573946006),(1675,202315508604967),(1676,139102651064516),(1677,1711436586065559597),(1678,1720444884026613847),(1679,1540281106178916377),(1680,2576128491667288936085707345477676),(1682,1153060609606779053),(1683,1022438075987951764),(1684,262463237744553761983627837444),(1685,1612345298024448007),(1686,8781695141205238923414),(1687,3136225748696426758169),(1688,15973802153),(1689,66498963705999737574629509),(1690,6247145584145743035067464222392326),(1691,139104932782264),(1692,262470492037476332790507159556),(1693,122060287959187),(1694,1153060608667254963),(1695,7822122094977765023765),(1696,954848886466486293),(1697,562997787881807901),(1698,262471399174598936929398964252),(1699,114912656941200),(1700,1697926886695206991),(1701,572025877991931929),(1702,911161349525585572552916729884),(1703,103915929854108),(1704,14647012045846229434372),(1705,103366241099940),(1706,8560329705974398263431),(1707,756690507694317608),(1708,127006747828393),(1709,1040432681140428950),(1710,262470492295739758674184388614),(1711,1540300897388216345),(1712,1071983720075411625),(1713,68727597301805),(1714,117661570228361),(1715,32040297801484556246286402),(1716,1720444885033345086),(1717,10330559516384411435016),(1718,1950072384023330824),(1719,15089828501747556081668),(1720,12148088853),(1721,2535571103424878000936832075251758),(1722,69827176489047),(1723,1477237308465479748),(1724,1337602078235050020),(1725,269899643983874462136911577092),(1726,116561924366485),(1727,810740847498289204),(1728,21476401212),(1729,59485184138905807599756631675460984836),(1730,29059178544),(1731,9445732881968514990237),(1732,1711436585125765173),(1733,1697925787183595597),(1734,1121515618052923526),(1735,1139529467410686085),(1736,8191327264456402321558),(1737,1657385142253649997),(1738,563016480049553468),(1739,423386199433322521),(1740,1842030525804879918),(1741,2150190453584401461496005454520324),(1742,97867675459607),(1743,1319612968828518444),(1744,1711436585126027349),(1745,68727597301789),(1746,68727597342768),(1747,14610393324560650289196),(1748,21476384816),(1749,153937466695705),(1750,6641507992001781465140),(1751,423386198426460168),(1753,1333091880732491801),(1754,2251609940426824538008949281472556),(1755,1441181021038223381),(1756,1711437685778645052),(1757,1860043276791988246),(1758,1445712111073902614),(1759,163421989308510940700633776132),(1760,7261357683376656222098046144528388),(1761,1387199398966370324),(1762,517249969098023311461261407400700556984364),(1763,15384967400829514850329),(1764,572025879065493552),(1765,8523817001),(1766,1261030437330010132),(1767,1477224662806372377),(1768,14647106646730057334788),(1769,89471357796387604540751878),(1770,10920688686960572833809),(1771,138546787311639),(1772,208915598770235),(1773,1324114368560160774),(1774,117660093661347),(1775,1261055727171215380),(1776,15237560097920202022971),(1777,77380661434362018630697122),(1778,66526292287513),(1779,1148557008100360354),(1780,846853755896435892686703214612),(1781,103375702624076647056482324),(1782,307041169782294352451659644956),(1783,680113371110629461),(1784,202317387923473),(1785,1477228511097069575),(1786,208915598762037),(1787,122406949266701350246432772),(1788,19949416080169151068422148),(1789,619027450555899340452879679642),(1790,8121049129),(1791,1148540514352070680),(1792,217710416355372),(1793,1044962122311188615),(1794,1747420847360221188),(1795,1333091880732368901),(1796,815233455163146264),(1797,1720444882952626235),(1798,1387137825308483604),(1799,307041169708493860410137002012),(1800,1720444882952634415),(1801,9334881263145949888674),(1802,15089819494548301324294),(1803,1720444884831682607),(1804,42040709774929214065692443350488227976),(1807,810740850182971444),(1808,139653480300713),(1810,115464222261428490498195516),(1811,1000371018179327176932072439861),(1812,115464222261428487344062511),(1813,1657394489108856879),(1814,56494725384528362084999568864028565510)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2609013,get4 s2609013 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2609013 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3402521cd6d0e6d 0x29c629585290086 0x62544c5731ae5 0x16b2547c4af097a) (w 0x34421eec5b507ba 0x2bae39b8abb8d46 0x1f412d8bd10265 0x2c66182829895fb)) (q (w 0x17a25abcbb50265 0xd5c4c34b798cbe 0x2f46386838a976b 0xaea5f8cdbb0d31) (w 0x165c4bf42bb8ab6 0x137c27287b89837 0x2d665ac889899af 0x340625684bb01f1))) (q (q (w 0x37aa684c31b1c51 0x1b9c46086a11272 0x4ba691c2850dbe 0x35ce3ce8d6d8d46) (w 0x35cc5fe85bb1a45 0x348e00f80f105da 0x15326b9c24b1c55 0xd642244b27964e)) (q (w 0x37ae1298d289b63 0x386e2218aab1681 0x304a70ec1b702e5 0x230c6e38bfd0692) (w 0x1cbc3748dc305da 0x304e07882ed0e6e 0x22a26e1c5971441 0xa12711c8a71a96)))) (q (q (q (w 0x24a4460887511aa 0x1a6c34c82530daa 0x4bc36583150632 0x1c9424d811b1762) (w 0x21ac3ef8e2981e2 0x7c00188a705da 0x1a8449c8de89c57 0x37a636f86e71182)) (q (w 0x1464124c1b70491 0x14a428c8b589c5f 0xa246098189190e 0x348c6f485710c22) (w 0x3c4176855b081a 0x38ba308c01f0e4a 0x1f8a5acccdf00ce 0x37bc08982b90c22))) (q (q (w 0x38746ba87d89827 0x10346a585f30572 0x1f8c08d86109a47 0x184632f82b91a46) (w 0x1842691c03112a1 0x1846715865f1826 0x7c3f080f11c35 0x1846715865f0c22)) (q (w 0x231a609c6f91961 0x6dc65d82b10c92 0x32ee54983429963 0x1ea2658c5591961) (w 0x1e2a3d4c361081a 0x35d624f8c5511e2 0x16ca6f4c5851a61 0x244a6f7c3fd0486))))) (q (q (q (q (w 0xfa270dc49b092a 0x2ecc1b088ad0b6e 0xd6c1f08e2c87d3 0x125447a87310892) (w 0x47c09087a30f4a 0x2bdc58584d711be 0xf8600187de86b7 0x1d5246fc66b1c01)) (q (w 0x1ee257bc07d04b6 0x1d5c5cd4e1d89be 0x38ac3088bf49c5b 0x38ae24f87c68c23) (w 0xdae1b583671a71 0x38be318857b0f71 0x63a718c4010735 0x38ce142828705d2))) (q (q (w 0x97612f825d03f5 0x383e2168e0f0855 0xc308865d150d 0x2a1c6cb801e950f) (w 0x12fc4a34a8787c2 0xc742c38640928f 0x38d618e8c228c83 0x5926f4cde90c7d)) (q (w 0x5ec62a4e3785be 0x124c25f87fb01ea 0x38e626b8b4082f7 0x235262ecc5d0ee9) (w 0xb7c142842d1bda 0x241449488f51182 0x2834454869b0d32 0x12fc08d8e39025e)))) (q (q (q (w 0x21ac307840d029a 0x184400f83e101e2 0x8c1444ded8006 0x2ba461288d49c77) (w 0x24a44608d4f18aa 0x1a6c34c8601120a 0x23bc09788a90926 0x37b43fd811b1c72)) (q (w 0x2a1c4118279081a 0xc00f83e101e2 0x198430843e18c22 0x10045b3461187c2) (w 0xfa62c383e891df 0x2a1e3088bf507c1 0x1cda308c61117e9 0x30962068c871ada))) (q (q (w 0x17b26b6c5bf1c65 0x46c61245ed8572 0x2ba26f6c0f1184b 0x2c944c1802b095a) (w 0x24ea4c1c7cb0c02 0x2a343fa493b8ab6 0x38fe2cd8ce89c7b 0x14da566c07f1599)) (q (w 0xfe45924e418b7e 0x194e30086531c87 0x29e2722ca431165 0x71c723c359034a) (w 0x1b9446086670892 0x1aec2ff46e58dbe 0x16ba724cdd30396 0x152c2b885ff0b0a)))))) (q (q (q (q (q (w 0xd641be86330cd6 0x10b42248493069a 0x23d4460877511b6 0x392436186c1139e) (w 0x27bc144826905be 0x1464298840d0dca 0x2047228117023a 0x290c64346e581e2)) (q (w 0x357619c8d5c9487 0x290a17ac2f50f61 0x18aa521c0810236 0x1ba41444e458af6) (w 0x37363518dcc9c97 0x39362e482b70529 0x14aa727c2130345 0x1532161c5270586))) (q (q (w 0x23744324e518b32 0x8d455048659296 0x27a64f482889ca7 0x39460fd81b31ca1) (w 0x14a2501c9351405 0x241272accdb041a 0x38343d84e57897e 0x6140c38c0e9cb3)) (q (w 0x16645794c0f802e 0x39762cf8a1c9cb7 0x2dc057823304c1 0x398603d8b8e9cbf) (w 0x18aa47fc60511fd 0x336a731c57b098e 0x1d82732c62b0b8a 0x32742d68e67876e)))) (q (q (q (w 0x39ae47a8e0e9cd3 0x2a82736c06f0265 0x15f45a181fb0b36 0x18cc30186050af6) (w 0x12fc181882b0c5e 0x2b942d74e6f9056 0x29e42c2857106b2 0x7a40dd8aa119b6)) (q (w 0x371a2d7c5190aaa 0x2e3c34d81891346 0x20412b82eb026a 0x2b960ba80b49347) (w 0xff42018d650f8a 0x16bc53c859b047e 0x39bc0dd8aa11ca6 0x1f8c04089a30ffe))) (q (q (w 0x95c22185550a32 0x39bc07887e29cdf 0x31341ab8ca69cdf 0x251c2aa8185001a) (w 0x2fec2cc86011cc6 0x2e3a738c5550a32 0x20408d817713b2 0x5de12b840d0f8e)) (q (w 0x137c2758e4519d1 0x39c40bb89a31306 0x155428c8bfb0b2e 0x5de300842505b6) (w 0x10940bb8e711061 0x23fc31941779cde 0x2262181c3030c5e 0x23fe3f181771bda))))) (q (q (q (q (w 0x391603981ab0391 0x18bc11082df0f62 0x383446d84930606 0x1cbc4e786e911ea) (w 0x15f44994e6f8e6e 0x2d043e54bc19782 0xd8473784489ce3 0x2d043e887db0fb2)) (q (w 0x180412b840d1ce2 0xe9c60789469ce7 0x25f46348c7d047a 0x110c2128e730996) (w 0x2d043ec4c0f8c02 0x39763298e5c9ce7 0x124c22488eb11b5 0x39c47398ae906c2))) (q (q (w 0x2ba2475c601081a 0x23ac72e4e718926 0x23044568e7291d7 0x241424988db0e42) (w 0x23ae20688eb1a9e 0x20409a8a150655 0x39ce3fa87d905d6 0xb840c6811713b5)) (q (w 0x315414282870f8e 0x14f42df8565067e 0x1ba44a58e0d1736 0x236c553872b0e42) (w 0xb341864aa786c2 0x18044828d2518ab 0x124c5538e729ceb 0x31a42c283131cea)))) (q (q (q (w 0x95c47584cb12fa 0x194c6ff48eb981e 0x398c4998c6912fb 0x1f2c30087350616) (w 0x23ac41888eb01e2 0x396a0bbc17711fe 0x39c2185c94703d2 0x132c5068c690056)) (q (w 0x200c2068d970236 0x1f32475c7cd0c02 0x210447588371bda 0x3c43e648eb82ee) (w 0x5de0bb88eb11ff 0x39a2475ce671939 0x1c9c37487711c1a 0xfa2553c2570e56))) (q (q (w 0x265c1614c0f89ae 0xb0a4cbc00d0302 0x288400482c386ae 0x399453c859b0af6) (w 0xc0c0f481bb1542 0x155428c89971b2f 0x37b625f8443084a 0x37ca6ffc0810ea9)) (q (w 0x62472c852b0692 0xbac19682890636 0x2cc471c87d10f8e 0x1be4374870d0ee2) (w 0x124c46d872b0e4e 0x37ce12b85190aaa 0x29e4734c1a514ad 0x27cc3958359139e))))))) (q (q (q (q (q (q (w 0x1b0a4f9c081085a 0x72c26984cd1cd6 0xd2429581890dca 0x268c3f687f713e6) (w 0x1554307840d0102 0x2882372c2570a32 0x268e2a6854b037a 0x2c16149f38b42)) (q (w 0x26644f983a70846 0x15f42bd8d4f061a 0x27ce28c862b0c5e 0x9b62be826d13f9) (w 0x7ec2bd8e3f1541 0x180c302826d1cca 0x265c6f986e513e6 0x10946f685550a32))) (q (q (w 0x9b60bb86350886 0x134c2668aa71c1d 0x2cc448688908dcb 0xfa2486c5630aca) (w 0x1f443ec85870dca 0x183c12b890d1c72 0x37fa372c14d081a 0x1fd43ec899785d6)) (q (w 0x27f6109852c93e7 0x103412b8c0f13e5 0x9b60bb826d0dca 0x12fc2aa85191b2d) (w 0x110c21288310f96 0x1f62372c26d01e2 0x3c420689f3981e 0x9b60bb826d0dca)))) (q (q (q (w 0x9b4372ce390f99 0x5de13688ff02ee 0x2a92136c189171d 0x23fe1ff82650b1a) (w 0x5da552c24b19d9 0x290c42541778cc2 0x20245104aa78f9e 0x6942bd8c6914f2)) (q (w 0x340452788e715d2 0x2fec3e785970b32 0x110c55385550a32 0x95c403860f081a) (w 0x215432d8601105a 0xc2c418480982ee 0x3442553c65b100e 0x20408d8bf197e2))) (q (q (w 0x2a9c425840d0f9e 0x5dc41688551012 0xc0e25f83029013 0x2a9e0bb8e390f9d) (w 0x8fc3da8d6515c9 0xff42018a790b36 0x16bc0dd8aa11ca6 0x1f3c41880810606)) (q (w 0x201c2218aa70aaa 0x5dc416866104ae 0x16bc607884a8b5f 0x5de20681771012) (w 0x36d22d7c5991541 0x14d464e48098b12 0x1cac6098652954f 0x12b425d842b0f72))))) (q (q (q (q (w 0xa0a607c65d0926 0x280c4d44c138316 0x1974411830a9407 0x19543298e1c8617) (w 0x18ac6a7857b15d2 0x19743008823120a 0x13942cb88cc9b2f 0x12ec13387b90ba2)) (q (w 0xc2c6cb817b095a 0x103442885190cba 0x5ee0bb88a90c02 0xb7c1758e570ff5) (w 0x39626dac8a90617 0x5a4090832b11ee 0x39bc1108c87115a 0x208c435889b128e))) (q (q (w 0xcae32e8601081a 0x36d41958c0f1b2d 0x95c454817b112a 0x5dc2068851107a) (w 0xcae245814a82f7 0x35606a848d0845 0x5dc0bd8e390fbd 0x122e501832c82f7)) (q (w 0x35416e448d863a 0x324a47bc2751332 0x11ac6c74c0f89ce 0x356e15a8d5a9927) (w 0x347a590c33d1641 0x6146ee4d1f8826 0x32c615c8cb09b1f 0x2a225b7c49f16dd)))) (q (q (q (w 0xcec1b54a898ac2 0xdae2b188088677 0x3532404c28d1c31 0x19845394d4d9662) (w 0x260e32e89829b2f 0x1ca2687c5611a1d 0x36d60bb85550cc2 0x30dc6c789cd1781)) (q (w 0x9bc15b865b15b6 0x210452187e29783 0x10342218bc11132 0x9fa521cdb502ee) (w 0x36c42a5427f8ae2 0x2b7c37785851182 0x95c26b831d0666 0x27cc20685550a32))) (q (q (w 0x34e24f9ce39081a 0x16ca69cc40100f2 0x27cc3724db19cce 0x27ce20282808dcb) (w 0x2a1a372c6e51485 0x1b9415c893b1146 0x290e03e81349277 0x38e4543c7db150d)) (q (w 0xaea372c6e51276 0x38e445442bb8cc2 0xaca49dc6e50fbe 0xf840bd4db58b92) (w 0x20f20bdc6e51136 0x8242d64ddd9412 0x37ce0d28cae9bdb 0x81464e84011a41)))))) (q (q (q (q (q (w 0xcd418b831b0c6e 0x2e3c3b886f70666 0x95c040869f0d42 0x21ac44d883d1bba) (w 0xe1469c83889c33 0x1ddc72d89889a73 0x2d043ef4777920a 0x262434b4b418dca)) (q (w 0x132c32a83251266 0x5ec411865d1682 0x5ee372893b0c02 0x1f9a34bca03065d) (w 0x2f02372c7cb01d6 0x2fea49dc65b1886 0x280e28c85550b2e 0x2d063e680eb0fd1))) (q (q (w 0x2f0662f83091c99 0x95c52f86c10395 0x20471e83610b0e 0x357469c4c4381d6) (w 0x23fc0d58707099a 0x95c57c8a5f07d2 0x1f6407183610b0e 0x310c3e887db0f8e)) (q (w 0x2b5c0c485550226 0x2d0415b89d70e52 0x3642068bc11a0e 0x24ec0bb817b0cc2) (w 0x2b7a071c44302ee 0x46c4b941778b1e 0x248472b85f11152 0x3c425f88510612)))) (q (q (q (w 0x5ec20687df0d02 0x240c459470781c6 0x46c26b831d0666 0x95c32e88a90fbe) (w 0x38e0718707107a 0x38a383c84f1191 0x213400f48b3950e 0x38c0bd88b301e2)) (q (w 0x1b5a0bdc0e30576 0x38a15dc2530496 0xc0bd889b07c2 0x5ee2e2862e81c7) (w 0x197456d8d8f15d1 0x9d472843e18c02 0x3882481c5cd1167 0x46c4694921847a))) (q (q (w 0x5dc36a48d3943e 0x5de17082e903ea 0x5da45cc8b9025d 0x34344194177954a) (w 0x13c0d7493b907a 0x25ce1ac8bbc809f 0x6243868a790a56 0x293c5c7869f034a)) (q (w 0x2042aa8519026a 0x44c4384a8784ae 0x22a415886d11c32 0xb8418583130456) (w 0x230437b83350666 0x1a840d2818b031a 0x37745278b8f0d32 0x95c040886b1136))))) (q (q (q (q (w 0x24ea185ca87057a 0x38c185883d0aaa 0x21c62aa8d0c8617 0xc2c428893b908e) (w 0x21c43ea430b81c6 0x38c18587df150f 0x40420d89248617 0x28a4020844095b7)) (q (w 0x20447e4bbd86aa 0x180440688d89783 0x236664f830a901b 0x7ea4f8c31313e1) (w 0x15f44524c438376 0x22962e385c9055e 0x2a961978aa50665 0x22943174c5f83ea))) (q (q (w 0x5ee25b8c3f02f6 0x14b2452c31b1c2d 0x5ea683c57b06a2 0xc9a0bdc5d3057a) (w 0xabc1f082cd0376 0xb7c1428267055a 0x12dc3e7844302f6 0xaf407188d90faa)) (q (w 0x5ee089830b0ba6 0x19741f0cdcb0fc5 0xc2c46c87cd02f6 0x2f161898bc482f7) (w 0x17643c486e902f5 0x32fc185417b8616 0x30526c7c8d90f9a 0x1f8c60ac97b09ae)))) (q (q (q (w 0x5ec6c782df120a 0x230407187d5096e 0x23642ec877d11ba 0x15640bf417b8616) (w 0xae465881728617 0x19c3f74173836e 0x1ee2124c5590492 0x234a3f7c4b10982)) (q (w 0x7ea46cc2850b82 0x198418542318462 0x1a6c49488d89b1f 0x6dc68548d9825e) (w 0x17c44bd88a89a17 0x21fc25b862f120a 0x132c46c4ddd81c6 0x22a418986010caa))) (q (q (w 0x377416f8a271762 0x1a6435088dd0dee 0x363c428811b143e 0x386618e86969bbb) (w 0x1f42018bd10d3d 0x2d7c34c4bd19486 0xc7426b8a1f11a6 0x363c6ee865d1152)) (q (w 0x367419748d382f6 0x94c0fa4b5f825e 0xbac6618b5e9b3b 0x377610881d49987) (w 0x387628c819d1451 0x1fc2469cc9f11a5 0x34c271cc4b7097e 0xfd458d49219242)))))))) (q (q (q (q (q (q (q (w 0x396a71eccdf1a62 0x12dc32e8947101a 0xcbc6ce8334928f 0x36740ee8cec9b3b) (w 0x38fe3388c5f98be 0x393646088dd1829 0x260e4c18c3b1971 0x234c3ea8ac70fc6)) (q (w 0x135c6f44ac781c6 0x17543be88dd063a 0xaca6f4c17b1877 0xc3472cc93304ea) (w 0x19744828947101a 0x2b1c0898de90fc6 0x5ec0db87cb096e 0x2b1e46980e30faa))) (q (q (w 0xaaa6f4c2690509 0x161418985530b9a 0x113c47d88b706b2 0x23ee46088dd0896) (w 0x234c5638d8f0fbd 0x7fc19a417b82f6 0x283a469c2e90512 0x2882507c5c50be2)) (q (w 0x153c2a683f5002a 0x180c21f81b306a2 0x155c28c85c70c0a 0x10646134ac7896e) (w 0x8d4561801503aa 0x34c47108d0b07ea 0x309e2ab851919be 0xd026c7c2550395)))) (q (q (q (w 0xd441d780150032 0x1bc71f4e5b86aa 0x4ca71fc0dd01da 0x1a6471f8c5f1bee) (w 0x37de06e80ed0dde 0x32ca71fc0710ce1 0x1442274cb38252 0x1c41b188ba9ccb)) (q (w 0x317c72686ee9ccf 0x135c08d8e670ce2 0x3b461d889b10d6 0x23ea61dc17b01ba) (w 0xc745d38df7034a 0x226c040811b09ae 0x2ccc41e825710d6 0x23ee0bd8c3b057a))) (q (q (w 0x39b261dcb3310fd 0x4747334df7823a 0x23ec59988509c9b 0x15640b9817e91f7) (w 0x23ec2218b5902e7 0x36de6db81ca96b3 0x1a7c35086670dee 0x21c447d4e678266)) (q (w 0x39b612b8e669cd7 0x95c040811b1ccd 0x5ec73580e31066 0x38c49d4b5996b2) (w 0x34a247dcb5911f6 0xafc129824b00e2 0xb7c18683350266 0x18bc10d86f90d46))))) (q (q (q (q (w 0x32e425b865d0f12 0x1fdc3f685d90c02 0x309a49dc7fb0ffe 0x342c3158013128e) (w 0x14640258ac71cc6 0x110c2ab81b7098a 0x208c4a388a8958f 0x200c4a3884096b3)) (q (w 0x1a8c0998081158e 0x2b1e5ac85d50f12 0x15b2613c2531c01 0x88415981d519da) (w 0x248471e83f519aa 0x155c66f8d311c42 0x1c44208671036e 0x1ba4099806d0102))) (q (q (w 0x21cc2ea87890d46 0x110c32e8b591146 0x23ec06c893b158e 0x5ec06e80ed01d2) (w 0x101c668456d8236 0x9444f1851309be 0x344403e87bb02ea 0x197471c87890d46)) (q (w 0x220c3f884730baa 0x110c2b6887f1022 0x5ec07488fb01c6 0x15b62cb8e5a84a3) (w 0x36da490c0811cd9 0x94249dc6f9139e 0x24844194ac790e2 0x5ec08d865b0616)))) (q (q (q (w 0x38c12888fb1106 0x39944144251958e 0x195436a87eb0996 0xc5418c8253128e) (w 0xcbc19a8d110626 0x1df437c86a31182 0x210c42685d50f12 0xb7c32e811b0c02)) (q (w 0x38c42384b7120a 0x23ec42a817b100e 0x211c438825110a2 0x3ea185c25101c6) (w 0x3ee3e886650d26 0x847248cdf0f99 0x11241ac80fb005a 0x30542dc80bb0242))) (q (q (w 0x1f6c298897b10ce 0x23745b988c1139e 0x17543c484d70efa 0x15dc6d341218f9e) (w 0x17fc20085b50b66 0x4840bd45778e2e 0xc2c3f1830b01c6 0x2a1a090c30b0fbe)) (q (w 0x486185812101c6 0x38c18589830fa9 0x96c3d941218242 0xfec035417b84ae) (w 0x26aa185c3730aa6 0x259414445ff8626 0x106421c46938396 0xa40c748718962)))))) (q (q (q (q (q (w 0x1b86370812e8053 0xb7247dc5bd0891 0x1f43e042dd828e 0x251e20c85d09243) (w 0x541a2810d087d 0x396c1d78019001e 0x27a409a49658af6 0xe2a4c1c2eb01d2)) (q (w 0xea421f492b9256 0xad44e643a98a5a 0x27a6063810c9357 0x3942543c58514bd) (w 0x1a240514ac78aae 0x2d662e38cb48d13 0x33b612b89490395 0x235e23884b711ad))) (q (q (w 0x21c63018b0710e1 0x30fc317851f16b1 0x25946484b07896e 0xd124b2c4b71cb6) (w 0x398c00a8b59875e 0x32d456d86ed0b8e 0x259625b8e5b12ca 0x32462388b071a19)) (q (w 0x36ba60dc4e51835 0x13942884d2989ae 0x36de12283329b4f 0x36da6c7c07f1b1d) (w 0x13c0e24db78636 0x392610782609c7b 0xfa25bec5f116f9 0xaaa1f4cbb30b72)))) (q (q (q (w 0x2f244034bb3837a 0x29ac5be8aec9793 0x1e143b8877d11ba 0x2df64a18af094d7) (w 0x228a597c075165d 0x14642ae4e6596e2 0x15c40c4852d0a5e 0x2b4c2da81cb0692)) (q (w 0x1bf2569c25900fe 0x541a24e6b8cca 0x39be2c38d1c9cdb 0xe2c1c28025069d) (w 0x39ce04781649ce3 0x149a73ac2eb10b1 0x10543754b45968a 0x39e609087d89cef))) (q (q (w 0x432661c0e91985 0x218c34740c98192 0x4740c786ad0cca 0xa24112826904d6) (w 0xcbc142812f11a6 0x1be417580e90f1e 0x17643c486e90d46 0x39ec71d81349cf7)) (q (w 0x1ba435182eb01d2 0x274271dc5d90f12 0x16e445649d186c2 0x2374460897b09ae) (w 0x39ee2ee877d12f7 0xfa21d4c9fd0751 0x36a448249fd89ae 0x2bca73ec2571b53))))) (q (q (q (q (w 0x12dc406811b150e 0x2102543c8030efa 0x36a43f14e7f92f6 0x95c3c486f9096e) (w 0x1d8410483349b53 0x2bb464e8d1d076e 0x95c6d4858704ca 0x1be430787d10f9a)) (q (w 0x1dc43be88dd0f12 0x39fa740c5dd0f0a 0x2a1e3be8361150e 0xd3c73fcd6f0e05) (w 0x2a1a741cb2f0266 0x1e243518e811b56 0xedc36c4a878bba 0x94c35c8aed0b66))) (q (q (w 0xc5c18d86a5035a 0x34742db80531192 0x161c5cd8a5f0a7a 0x20bc41c884104ca) (w 0x3a0646e894b06c2 0x10040d580310bc5 0x178e5bf8a570396 0xd8458a808113a2)) (q (w 0x273c07182570fc6 0x26dc3be88c10f12 0x25ec62b85dd0f0e 0x1df43c287711d02) (w 0x25ee543865d0bba 0x2262543c4b71cf9 0x1e2437c8a871b96 0x25ee4bd88370bba)))) (q (q (q (w 0x1dc45358c7b0b65 0x29ae2ee85870f0a 0x1d42543c0e916e9 0x94c5764c7b8216) (w 0x3a0601783889cfb 0x370263cc41518f1 0x19526e0c361162a 0x32e432e857b12fa)) (q (w 0x15f43e589330c02 0x25f673d87e31972 0x35ca73dc5bd1b81 0x36c60ee824b1b62) (w 0x1c403b833d1cf5 0xcf608d8d11190e 0x1af433488291445 0x70419e4e7b8d72))) (q (q (w 0x252c46087890d46 0x25f44bd85dd0efa 0x37aa742c7d912fb 0x1c403b80dd062a) (w 0x344450f88590f1e 0x8842ee87890d46 0x70471d87f50606 0x25ec40c889110be)) (q (w 0x241416f865d1d0a 0x212a6f5c97d096e 0x19744828deb1356 0x25ec25b88191132) (w 0x25ee7428b3312fa 0xda4bec2591ba9 0x26ae05b80b300b2 0x200c420865d0eed))))))) (q (q (q (q (q (q (w 0x20a451186708eef 0x36a66d487cc9447 0x17743c486a3143e 0x4c0c38d0a9bab) (w 0x3a1651186d49bd7 0x25ea743c3550a59 0x2ccc3bb4e898242 0x1be44b887778f9a)) (q (w 0x25ec25b85dd0f12 0x3a1a745ce8905be 0x1ddc4bd4e878342 0x47c60a4777896e) (w 0x1ae433488dd1182 0x13e2988221009e 0x18c42b88521164d 0x69402781fb0c0a))) (q (q (w 0x72c0e2807900e6 0x25ec28c8da904ae 0x273c3be8189096e 0x17743c287710f12) (w 0x3a240cf877718ae 0x1e2435187771b56 0x3a247458b5b0bba 0x37546e587cc809f)) (q (w 0x1a8c50f804f01b2 0x13c06c85dd0f12 0x1ad46788334809f 0x39ec51182df1ba6) (w 0x36406d811d0532 0x273c5e08b2f0266 0x1f9c3c486f90d46 0x1f2c5d185dd0102)))) (q (q (q (w 0x6140c0880b1006 0x3a2413c8531009e 0x8d40ea404f92f6 0x6cc0fd8ac3118e) (w 0x1e613982710682 0x6ce0278ccb1d11 0x1e429486270ba1 0x155c025819b1ab2)) (q (w 0x6cc21985330a32 0x3a242ab8d591c3a 0x110c6f5897b009e 0x13e4bd804f0aae) (w 0x1e6460894b1b81 0x2ecc0dd89891529 0x2f0c18988af0556 0x295a0d9c26f1046))) (q (q (w 0x1a8433386f71be6 0x167a11ac2570d3e 0x11a411c854907ea 0x195432b85c71b6a) (w 0x66c15a81d284e3 0x12c4998b248a93 0x21345fe889f0cba 0x158428c85570a92)) (q (w 0x6dc2718567103a 0x4cc06e8e3e8a93 0x1564658817e8eef 0x1566517889e82ff) (w 0x1554463c46f16f1 0x2dd24bdc8871146 0x90c2a44a2381b2 0x1e1446187711662))))) (q (q (q (q (w 0x37f42ed88390efe 0x228c448897b1136 0xa946054549910e 0x25ee32f85c70caa) (w 0x175a517c65f05b5 0x31a42ac495992b2 0x159c2b08aa3054a 0x213415c883909c6)) (q (w 0x252c29b4559856e 0x15942b1877d152b 0x11841ac85d9164f 0x2e6429f4ba389c6) (w 0xd6422e8d91034a 0x2e6627185650ac6 0x4cc07880511bf1 0x1a8c2e18b3b025e))) (q (q (w 0x17643c4877f164e 0x44c0928739003a 0x105c43d8b9915a2 0x159c69d8ba30816) (w 0x138c431856503ca 0x2e6622a894c964f 0x4cc07780811b7d 0x2e64234811316ea)) (q (w 0xd641b281a51676 0x1a8c4a585370a72 0x78c2ed87890efa 0x21ec43185650ac6) (w 0x78e2718b2708d6 0x1522593c8c317f9 0x78e44388a303c6 0x221c0f18d031135)))) (q (q (q (w 0x6439c41e39146 0x1ce25ccc015001e 0x2ba425d8015001e 0x180440e8d3b1946) (w 0x20e25d1c4e3164a 0x21346fc82b516ca 0x2ba20f2c86303ca 0x227c0e188638cba)) (q (w 0x2cec0f28bfd1986 0x102c15985c3064a 0x69468a85c70b9e 0x14dc29c835906ca) (w 0x1a8c37488c31296 0x1e243bf877d0df2 0x1584237889b0bb6 0x15942b18567103a))) (q (q (w 0x2ba62718a2510f6 0x2c941fa83251745 0x2b44271897f0cba 0xadc62d889a9747) (w 0x1e425d9c5650ac6 0x2ecc4268bfd152a 0x2b441ac8ba3113e 0x158c2b3856115d2)) (q (w 0x2c9c4264a958aca 0x226c2ec8bb30efe 0xd6422c845d0ab2 0x11822acc5670ac2) (w 0x792574c41708d6 0x37c099853700a2 0x1a8c2e1894b01e2 0x1e243bf877d16ea)))))) (q (q (q (q (q (w 0x102c4bd889b0bb2 0x15942b1856708c2 0x1564574887b0226 0x20441c405189c6) (w 0x1a8c4268133056a 0x17645ba878901e2 0x21ec028846f1136 0x44c271855915d2)) (q (w 0x14465e889e80a3 0x78c2718a95054a 0x152445188870fb6 0x237418e863a80a3) (w 0x158c2b385d90efa 0x7964618df483c7 0x24920f1c1e31135 0x21ec3fb841708d6))) (q (q (w 0x152606c80f101d2 0xdbc23481130261 0xdf41c185371122 0x10c421585ab0816) (w 0x1a8c47a894b0ee2 0x1e243bf877d0f0a 0x15942b185610bb6 0x95c4cb455981d6)) (q (w 0x17b45678839109a 0x3ac2ac889b08de 0x124c0e184b710f6 0x119c4dd87748387) (w 0x20412b83eb0b5a 0x17b40e188390a12 0x158c2b0846f0cc2 0x221c02887db03c6)))) (q (q (q (w 0x18ec1948b308387 0x230c46e87710c36 0x175c3bf877d0f0a 0x227c2b185670ac2) (w 0xb7c4fa884c83c7 0x72c30d8bfd0312 0x1dd43b689cf1186 0x20e404082570b5a)) (q (w 0x15662b185670ac2 0x1e74492c6f9144d 0x15624bdcbfd05da 0x226c237889f131a) (w 0x15542a541e383c6 0x1f6c0e181e28ab3 0x21320e1c88700a2 0x26ee16f89eb05da))) (q (q (w 0x3c454ac169025d 0x1440f187da964f 0xde423441e3910e 0x2454091841f1ab6) (w 0xaaa598c2b504de 0x262401a81b11012 0x2cc439c8b1f0fca 0x9bc40e82b5122a)) (q (w 0x12b425d8b988fcb 0x1f946fe88389013 0x18ec54a8e648fcb 0x1e243be86a311ba) (w 0x1f9442685490bb2 0x1f6c31a85630ace 0x70c0f1888700a2 0x19fe33f8b988a93))))) (q (q (q (q (w 0x1f962318ca30b8e 0x19fe2e3841d0cfd 0x11841ac80811255 0xff43f281130cfe) (w 0x198415c85091072 0x152444d8d3708de 0x1f6c0e181e31012 0x95c56f41c3910e)) (q (w 0x34dc15c8839063a 0x396c68c41e38ac6 0x19fe4748b708a93 0x78e33f81e31135) (w 0x1ce233fce5b0871 0x1fdc1378917122a 0xb7c17989bb109a 0x230c15c8a2717fa))) (q (q (w 0x1eac3d188390df2 0xc7456f863f04ae 0x227c2b185670ac2 0x23a45ee47e583c6) (w 0x78c44f87e51136 0x1440e184cb0ac6 0x158c29b4051910e 0x25bc21541c38aca)) (q (w 0x1f9612b8a9c83c7 0x2ff2404c99b0c35 0x126407d49178ae2 0x1f4433587170e7a) (w 0x24e1df809281f7 0xefe5f483db11f5 0x51247dc65d17a9 0x18bc06682d102b2)))) (q (q (q (w 0xe841d3840882b3 0x266e153854c92df 0x26ee73a88d31c01 0x277c16f8a27111d) (w 0x212415a862f1a4a 0x1c4089866b1376 0x4d40978b3b00ee 0x20d437c86a30dd2)) (q (w 0x17540758bc10f12 0x1f5c42d88870fe6 0x328a4ddc0e3102a 0x26ec4a7815982b2) (w 0xe841d3840902ea 0x12b428685090c06 0x143430181588813 0x1dd20acc94f095a))) (q (q (w 0x223c2c385ab124a 0x15c416d8c7d110a 0x222c317862b05be 0xff430183a702b2) (w 0x102407184ad0a12 0x124418081568813 0x13c20c8b051092 0x2c92492c4ad0c06)) (q (w 0x2ccc42c88830626 0xb7c49287d510ee 0x12b428686030c5e 0x2a1a492c40902b2) (w 0x1f5443b87f10236 0x313c06484909377 0x9e44dd8419160a 0x180c4b78175124a))))))))) (q (q (q (q (q (q (q (q (w 0x1024256850d0a12 0xb440ab40c982b2 0x180c20c8b050922 0x95c5704157895a) (w 0x31f443c88331106 0xb7c2f482db0ab6 0x55c43b887f0c5e 0xe9c0ac80c90c5e)) (q (w 0x1024256850d0c06 0x4cc5e5838a8193 0x1e243c386a3136e 0x6140c385d082af) (w 0x211c071884882b3 0x13c071874085a3 0x324c0868b048813 0x323a492c41708d6))) (q (q (w 0x25942708ae91a76 0x25be20b846b1926 0x856294821519b5 0x14642a981831885) (w 0x2b864fc88fc953b 0x1f343d6878315a5 0x176c6e687888f07 0x205407188109663)) (q (w 0x2e940718cd096e3 0xfac00a83789733 0xebc1a08d189747 0x2bec66880150032) (w 0x13846304afb880e 0x2f0e26e80c89767 0x1fbc0dc8ddd0b05 0x12425e5ca211aca)))) (q (q (q (w 0xb3c16c8b3f0c8e 0x75410885831ca2 0xd4441185251796 0x181c2e8805f06ea) (w 0x6e42a68e5b0832 0x22ca0dcc5190aae 0x6e4167c529032e 0x181c2e885571046)) (q (w 0x6e672d84190a32 0x139c5ed84350921 0x21b451080cf01a6 0x106430385d10372) (w 0x387428c88231cb6 0x11641bd40cf8aae 0x165c1b7854a81a7 0x49409183408373))) (q (q (w 0xdee2ba8d3485b3 0x10d60998021025d 0x124617882e51a41 0x14965b08b530da1) (w 0x1562459c4e31979 0x396c65245598a32 0x2f2e17b8c12967f 0x2c825eac5cf18d9)) (q (w 0x10c4215804d004a 0x10ea5edc12f026a 0x42448f4be988d6 0x9dc09180d6923f) (w 0xd1423040d7883e 0x1a8c5af4c138686 0x2d7e2ee87890df2 0x30560c1818501d6))))) (q (q (q (q (w 0x15e2569c40315a5 0x1bba2bcc6d70ec6 0x15542954763976e 0x1d9c11e8d2c976f) (w 0x2a223b3c1e90376 0xcb2621c5f70bea 0x95c1d64c5b85da 0x16ec48b852e98c3)) (q (w 0xbb414482850312 0x23044718c86922f 0x4bc34d86991252 0xbb448e48e381d2) (w 0x60c0c3854e923b 0x212402782d098db 0x32c625783ae991f 0x2dc66cb8d3716e1))) (q (q (w 0x32c20acc41702b1 0x4c0d34cb1897a 0x1520d3c1870306 0x16a47384cbd8772) (w 0x33c61de8d4499a3 0x25fa692c60102b1 0x3d417a4d3589c6 0xbd640e880b05d6)) (q (w 0x32aa6adc57b0a59 0x3944494da985da 0x36fe1b2866a9127 0xde26e0c4110855) (w 0x301c52f4dcd87d6 0x375646e85871ad2 0xa626eecbf70855 0x294a6f5c807179a)))) (q (q (q (w 0x160c529c1870302 0x2f3414b4df38a52 0x37e60c08013030a 0x37ca0d3c555034d) (w 0x37ce0c3818103d6 0x22d61a585731169 0x3c43728ccd100d 0x1b960c0818501b2)) (q (w 0x207a13ec27d13c9 0x201a30ac5bb0c2a 0x60416f82ed13ea 0x33362718a2493cb) (w 0x29e42a68b79152d 0x5742894dfd8aaa 0x11bc6fe4e1d9492 0x69c0f881870306))) (q (q (w 0xc440878298834f 0x340c2801703d6 0x37fa71fc1f70302 0x209c3a982ed01e2) (w 0x4c006881104ae 0x2da732c7cb002e 0x3a261ab83cd0782 0x160c38a83c5016d)) (q (w 0x3a2e0ba8e890a5a 0x174c57b80d90105 0x38fc745876504f2 0x1f2c044873b1cca) (w 0x7c46f9855b04c2 0x5c0f58181030e 0x209c4f28013001a 0xbb41798dea8107)))))) (q (q (q (q (q (w 0x604009818505be 0x8d4733813093cb 0x2efc52c88150236 0x20412b81850972) (w 0x5c15b87530e76 0x156c3e58013001a 0x197c0418a731be6 0x2bde0748dfe94b3)) (q (w 0xadc3a98a590036 0x37cc2ad873b04ae 0x5c41389e50f96 0x20c5398013001a) (w 0x2b3c0864a598cbe 0x366a539c00d002e 0xa141448a57031a 0x1bcc49486c51c1a))) (q (q (w 0x4243a983350de2 0x197c52c80d914e6 0x1d3c3e5881d1016 0x156c39d8257034e) (w 0x20c4f284711be6 0x4c0068017104e 0x29646e4882a94b3 0x1cec12b808313ca)) (q (w 0x1d3c4138df30ab6 0x4c0068017034e 0xc340ae89e28107 0x2c1c43888d712ca) (w 0x11c433082b71a1a 0x2dc40fb81eb096e 0x24a417a430d8106 0x4d40d481ab0d36)))) (q (q (q (w 0x1b940d3874f149e 0x1cec04082570ea6 0x1d3423785e90ab6 0x1984186881101c6) (w 0x5c009800d0106 0x1e7c46442f58f96 0x15c42c3831d0b5a 0x395c31985f11056)) (q (w 0x95c0d3874f0e6a 0x11bc2f4855b0e76 0xc3440880e30e9a 0x4c00680170cc2) (w 0x20c17a87e7097e 0x14b41e283ae8f3f 0x5d474489e30a26 0xebe0c38181001a))) (q (q (w 0x62c0d489290f61 0x293c02b87b18d36 0x1d945e88a431cc2 0x12fc3cf82df075e) (w 0x22412b82f50fce 0x1d4c2ad873b04c2 0x207440581f103d6 0x1f2c37281a70e9e)) (q (w 0x1d3423785e91786 0x34186881101c6 0x20c3308013002e 0x38c3a6846f159e) (w 0x20c330830d1022 0x20e009800d002e 0x12dc6928a6b1055 0xb7c14c810f08d6))))) (q (q (q (q (w 0x1d340c081850f1e 0x34041886d0812 0x354a0d3c013002e 0x217441542f58302) (w 0x10243a6830d9a4a 0x4c00b800d10da 0xad414b43af85be 0xbd41d786e5821e)) (q (w 0x6140d382571006 0x3400b80830302 0x21b460a8810834f 0x4c00d87cb0106) (w 0x1d34186800d002e 0x34041886d0812 0x153a17ac013002e 0x2f0c5838e5b06de))) (q (q (w 0xa64087846b1a32 0x69c40c82f505be 0x61c0c18181030a 0x20c43684090e9a) (w 0x69e0098017001a 0x21b45e082b51005 0x4c00b800d0106 0x6145e4829901b2)) (q (w 0x1f2c17ac2790302 0x10240ac874c861b 0x1b940098017001a 0x188c3c782571006) (w 0x6140d3830d05be 0x4c041886d0302 0x37720acc00d002e 0x56418841a78842)))) (q (q (q (w 0x56618681eb03ee 0xc3624f8bf71589 0x2d7a1d7c31d1191 0x21b4311c183030a) (w 0x4c00b800d0106 0x9840448e8a8dcb 0x96c19a479f9996 0x27943cf876493cb)) (q (w 0x1e2437c86e501b2 0x61c0c081eb0bba 0x21b4307815903e2 0x4c00b800d0106) (w 0x61c16f82f4830f 0x354c6e5873a830f 0x209c1848e571056 0x21b40ac8181030e))) (q (q (w 0x4c00b800d0106 0x7ae25c891e830f 0x61e0ac87cb030e 0x37e415a8cbf0e75) (w 0x42414c82df029a 0x6040c280030e82 0x20c4368187102a 0x564009800d002e)) (q (w 0x360409382b282b3 0x1e2437c82ed030a 0x1d4c20488270bb2 0x34041886d02b2) (w 0x4c22180170306 0x209c72b87e6830f 0x188c16f82ed05d6 0x21b440887cb01e2))))))) (q (q (q (q (q (q (w 0x340ac87530106 0x1f9a17ac013002e 0x188c06c80e91422 0x21b43e5841708d6) (w 0x349441382ed0106 0x1d4c0c3874d05ea 0x5c006801302b2 0x2dd421a8776830f)) (q (w 0xc9c62f82b30226 0x7dc0f88183030a 0x1a8c37c881d1016 0x61c41585d70f12) (w 0x21b43e581590ea6 0x4c00b800d0106 0x20e23784608027 0x38d20acc5530e9d))) (q (q (w 0x125430e418791d2 0x3c46b8875283e3 0x1a8c09980810e76 0x44c5ba85d50f12) (w 0xd14041886d1a2a 0x138c57487410ea2 0x333a0fbc0130686 0x63c14142f59286)) (q (w 0x1d3c2c28558864f 0x16142c381588c47 0xa9c39d825715be 0xd1c69b86610bda) (w 0x11940fb874b063a 0xd1404184cb08de 0x2b7a0acc0130686 0xd0c12b89550c46)))) (q (q (q (w 0x263439d46238026 0x132c0ac87470c46 0xd0c18e846f0106 0x7dc3a58013068a) (w 0x1d3c2c28d6082b3 0xd0c1a38c230c7e 0x95c39d88e90026 0x126c45a4623928a)) (q (w 0x24c41cd87470dcb 0x7bc339873b056a 0x3bc12b80710ea6 0x36407880eb01be) (w 0x2c345b588f51186 0x1d042ea877f16ea 0x44c26884d908d6 0x1ce426584691826))) (q (q (w 0xe941a183ab066e 0x1d2c0098345073e 0xcde0ac886d03ee 0x1d2c19b831d0c45) (w 0x33a40ac886d03ee 0x4c1d583a5073e 0x37c077867082b3 0x188e235843c866f)) (q (w 0x153c2a582390b41 0x1dde236843c8473 0x8e23cfc0811ad5 0x160c29647e78aaa) (w 0x204623584389017 0x10e240ec4e30105 0x11c460548e98972 0x2846238898c923f))))) (q (q (q (q (w 0x2e9439c801f0e82 0xeac1cf83a502b2 0x30da52cc2790026 0x1744322860d03e6) (w 0xadc1378acf1816 0x2ab2322c3470a62 0x32d4322874f056e 0xd041a28a5908e2)) (q (w 0x2a72322c0130756 0xb5c61b4a6b95b2 0x49c4ef4a7383e6 0x275408789ec93bf) (w 0x2964539860d13be 0xeac0ac86451732 0x174415b83a5073e 0xd1c009834504de))) (q (q (w 0x49c11a8a1e8c8b 0x1d444ef89ed01b2 0x5645d28a590e76 0x4c1d5839f074a) (w 0x19143f3826f056e 0x4c1d28343068e 0x2e9439c86108c8b 0xeac1cf83a502b2)) (q (w 0x68c40547398026 0x14b41098a988fcf 0x124c3b28175043a 0x444078872517a2) (w 0x10941a083470ea2 0x1d4c6a181ef06c2 0x5645d280e30e8e 0x4c1d283ab073e)))) (q (q (q (w 0xd041a387390fce 0x5645d280e30c8a 0x4c1d5839f074a 0x1d3c2aa898683df) (w 0x38c1a0834703de 0xe7c1d28159174a 0x10f20f7c0130756 0x11c44748645021a)) (q (w 0xd041a281ef0e82 0x16ec55841ef8026 0xbe40748645903e 0x6e24984b90036) (w 0x16ec0c48abd17f9 0x1ce6176881f0512 0x1ce23b2c5871735 0xd1c00d843f01b2))) (q (q (w 0xc3a083450682 0x1dfc46187890dd2 0x2e9420487470baa 0xeac1cf83a502b2) (w 0x1d440f7886d0026 0xd046ac874e8037 0x1d4c19e873b0026 0x23043c486a30036)) (q (w 0x2e942ea877d1296 0xeac1cf83a502b2 0x1d440f7886d0026 0x1e2435187511b56) (w 0xe940ac8ba50baa 0x21b400983ab073e 0x1384639401b83de 0xd1e26e8c7283df)))))) (q (q (q (q (q (w 0x621d5c5b90899 0x14641b785d1091e 0x3a1c64b8b5a8813 0x14b239cc5190342) (w 0x1d3e1458747945a 0x10fc2e384191c5d 0x21fc147828b0fde 0x28fa3f3c0e30242)) (q (w 0x1f9a3f7cceb0836 0x7ec54e859b1cb6 0x1f9e41186050c06 0x153c29084b70c61) (w 0x1f9c51d886d037a 0xa2c0cf81a10a32 0x1a7c12b8bb88fcf 0x251a405cdab0102))) (q (q (w 0x33c29549478c0e 0x22a436580f110fe 0xdcc0ea8243161e 0x342c0db82ed00be) (w 0x14644288121114e 0x33e15a888b0236 0x20434f870d0711 0x20f42958dab0692)) (q (w 0xd644458519019e 0x334c4ce85ac819f 0xe2435a87690062 0x1c343b8887514ae) (w 0x22ec69483ff0cce 0x24ac34f82570802 0x36ac40582790102 0x33c2ab883d057a)))) (q (q (q (w 0x46c298886b1136 0x322067c3591116 0x2d2c3ef47698cba 0x95c19a86f31426) (w 0x1af46ed819093bf 0x45c33286710d5a 0x4d40998053005a 0x95c0408a570396)) (q (w 0x2144078887e822f 0x384436a4a2d8fbe 0xbec30d4a5983ea 0x25c2539c6d71512) (w 0xbcc54cc62111da 0x24a44618478957b 0x1dc038807888f3 0x2b160cd885480f3))) (q (q (w 0x2d7e37986c51b65 0x1f8c0c4897104ae 0x72a5b8c2df1082 0x2d7c19945478a8e) (w 0x27ac3a587190626 0x210448c82571082 0x2b145b88189056e 0x220c45488550fc6)) (q (w 0xbb412b8692958b 0x2ee661f8b719156 0x84c5dc866116e1 0x36402081a3042e) (w 0x2dc642082790312 0x22ac12b82ed12cd 0x1ffa4b3c0810cc2 0x148c22084b91306))))) (q (q (q (q (w 0x2045b8896719b2 0x1f8c23888410312 0xfc405649679152 0x1043bb43f1816e) (w 0x259a3bbc417008a 0x220c4548ac51422 0x396c6528b4292cf 0x2b1620b84e109ba)) (q (w 0x259a5b8c5d912cd 0x3640cd88411782 0x2a0c1f98d3a9773 0x12c42628b43021a) (w 0x311a262c4370982 0x12cc3a58b4306e2 0xbe43ff81010986 0x215421b84c51156))) (q (q (w 0x17442448b42886f 0x311c28e835106e2 0x11ac20b843918e6 0x99c02084370e96) (w 0x36442a8289050e 0xbac3ff44378312 0x1ba414484370202 0x2ee442a8b710f12)) (q (w 0x3640c488830fc6 0x11441582d8886f 0x220c21b8417087a 0xfd41fc8466886f) (w 0x10dc5628a24898b 0x14c09944379106 0x11ac21b405380e2 0xdbc53f44379106)))) (q (q (q (w 0x337435f88208a3b 0x824101878e8d7f 0xbec2ba86208e97 0x20ae05f8a1e85f7) (w 0xb1c11586d50ce2 0x72c0e280750666 0x62443988a30c52 0x1be412b86298b82)) (q (w 0x23043c489cf0d46 0x10dc44785d90efa 0x1dfc46189b512ce 0x220c02788ab0bb2) (w 0x16ec4b38437111e 0x47443a88d494ff 0xcbc11286d50ce2 0x3b41de874b066a))) (q (q (w 0x9ac134828908f2 0x21040cd885505da 0x62443988a314fe 0x1e2437486f90efe) (w 0x22ac2ec877d1182 0x10dc4478883009e 0x20ac36648d592ce 0x210431482450da2)) (q (w 0x21543ff81091196 0xb7c17882e505e6 0x16ec46a861b17fa 0x273c35186f91146) (w 0x23043bf88c30f12 0x13c45585d90efa 0x259c21b888f1106 0x1e244e78db2848b)))))))) (q (q (q (q (q (q (w 0x2104415c5d90c53 0xbcc3ff81091196 0x62448e885505be 0x223c122804f1156) (w 0x1e3c4418967086e 0x95c42048d592ce 0x247442a819b11aa 0x13c4558189048a)) (q (w 0x259c21b888f1106 0x29140b242458fc6 0xecc1a7443782be 0x23be1ff88ee91ab) (w 0x2eda48ec4dd1945 0x12cc21d49678a32 0x3ac3508a088967 0x8040ff8288948b))) (q (q (w 0x2b1628c8bf894ff 0x24725a1c1a51299 0x11ac21d8c4f13d2 0x340a5b8c41d0956) (w 0x15045684bb78572 0x138c32a8651054a 0x3004152865695a3 0x171c6418aa3103a)) (q (w 0x11bc32f8ad11773 0x2ee2568cd0309c6 0x340c271846f0cbe 0x2f264188b229773) (w 0xc9415284c50b3d 0x2b445dc86550ca2 0x138c237865f1a06 0x38041994bb9918e)))) (q (q (q (w 0xfb41e180f897f3 0xd4463843ed8906 0x31c66cf8190982b 0x32d6203840501f1) (w 0x32fe18e825712a9 0x258a11fc23f0151 0x7c4234ccf863a 0x194c26f80f89a4b)) (q (w 0x20342bd893318d2 0x201c2e984b711ce 0x239e429865b0c6a 0x214c4738bb905a1) (w 0x23241ac8aa891cf 0x132c4a588dd08ce 0x31a61998adf0dde 0x6941ac893d0565))) (q (q (w 0x215249ec5390a6e 0x2a5c6964d53863a 0x4323b3c4590ece 0x2dec316410d8012) (w 0x124c25f8bc89a5b 0x49409187529793 0x1ed412d8ae69ab3 0x132c0648509196a)) (q (w 0xb4423884b707d2 0x198447388551092 0x25ba168c7cf10a6 0xff4034496f9786) (w 0x132c64e85bd06fa 0x21943ba85390a7a 0x1b044e788f51296 0x1a612b8a570d86))))) (q (q (q (q (w 0xb8c177834d18e1 0x20c45c78dff1792 0x20442684bf0fd6 0x9fc58846c18f9e) (w 0x2e3c09a81890d3e 0x81462e85ac84ff 0x31a2432c191133a 0x21942a38113063a)) (q (w 0x95c13f83370d6a 0xebe46e83ae90cb 0x17c416f83350dde 0x219428f862b0c66) (w 0x34f411a486584ae 0x3bc13f851f05b2 0x1b04432801d16ca 0x95c03481ab0352))) (q (q (w 0x14c442a89611086 0x211c3e7882d0102 0x11bc2f4855b12de 0x214c473866105a2) (w 0x11bc16d4069900e 0x1a442581211092 0x2af2034c8530cc2 0x302442a427f893e)) (q (w 0x156c41682571772 0x1a416d85e91096 0x147e16d884a85a3 0x1a2360c40316ad) (w 0x2196416884b197e 0x171c6418c011039 0x239e271846f103b 0x25be29e81a51ba9)))) (q (q (q (w 0x29cc54484a30c31 0x1b6c39f8321063e 0x136426885f30736 0x11c469288488db7) (w 0x311a539c84d08de 0x93c2da4abd86ea 0x1744247860c849f 0x5a45ee4b11947e)) (q (w 0x2cfc07c4bb99892 0x10ec6278dac967f 0x2cfc255891d068e 0x2f2623584170a3a) (w 0x30065f98c9906f1 0x8fa029c0530359 0x1c4335423f87f6 0x44c5b54c5d80ee))) (q (q (w 0x31c63e7846718d3 0x31c4424811b16d5 0xfac20287b500fa 0x31c627b87cf07da) (w 0xc4248b6d1945 0x12ac25788471062 0x1f3c27b8c7101f2 0x10c2638c3c307da)) (q (w 0xd746ae4cbf8696 0x233445f4d2586ca 0x358620b8460917f 0x1ed412d8ae70a3d) (w 0x1f3c27b84fd196a 0x285a28fcc7110a2 0x12bc4238b171062 0x17cc249851f0956)))))) (q (q (q (q (q (w 0x147e638885100d2 0x214428f82d11091 0x147e27b84fd18e2 0x1cac3518a1f0f9d) (w 0x211c418840d0856 0x285e24984ab095e 0x1ed4189811b15f9 0x285c07c8cb5191a)) (q (w 0x21543e784fd0786 0xfac45f4a178a3e 0x28bc6e648bf87de 0x22fc07c8c9917e6) (w 0x147c42a8a171092 0xf0c1f684fd09ee 0x31f21f6cc7110a2 0x11b46b044fd85b6))) (q (q (w 0x252c46e855e8a3f 0x20c46ee455f8b0e 0x127c179814d0842 0x1f3c4188bda8843) (w 0x23d43c486a3109a 0xd6429b4a178efe 0x2b9e20585bd08c2 0x355247dc4e311f5)) (q (w 0x143257ec5190aae 0x10a21f6c51107da 0x11925f9c0ef1642 0x48c1574c7186ea) (w 0x12e43764c8d84ee 0x2f244c688648ddb 0x1c6c06383429933 0x4fa63ac51f18ea)))) (q (q (q (w 0x12d407c413f80ee 0x105c21d848309c2 0xd5416c8a24996b 0x105c65a88070c46) (w 0xe7420b8b3e85b3 0x4408646238742 0x137427080f8821b 0x32d60898a24967f)) (q (w 0x36442887cf16ea 0x188c59f82d91932 0x26dc5f5846685b3 0x17745ba87870226) (w 0xb6623582d88c47 0xe2259fc2010665 0x31f25f5c38b11aa 0xd545bb4c998c0e))) (q (q (w 0x355662e8b6a96ef 0x358616c84e310a9 0x7da6b5c6011bc5 0x31cc627843b018e) (w 0x7de20b846b1546 0x11b46278c75177d 0x7dc42a4aa3882e 0x7de2498d6105b2)) (q (w 0x2a26b0c1750a15 0x115c32c4d718476 0x14340ba8d4688af 0x351e32786490a12) (w 0x12a6cdc23d0b41 0xd5a6cfc5190aae 0x1b7201fc03f079a 0x134c6d6c1f5077a))))) (q (q (q (q (w 0x2f7431d861b0c3a 0x1ba446e879d1a3a 0x1d026e6c5f30dbe 0x3756063803500b6) (w 0x376e32c85c90555 0x8c21dfc3d9077d 0x2f2a118c2cd041e 0x1e2437489b50b76)) (q (w 0x2b221ecc77f1186 0x169c1ac81c9034a 0x169e0408dcf0712 0x32740e485850bbd) (w 0x33241ea45df84ae 0x2f2e4fc81309593 0x33263eb80e90fe5 0x26dc3c287710f05))) (q (q (w 0x176c3c489cf0f0e 0x237a6e7c4710fbe 0x9346f1c1150232 0x1be435183350266) (w 0x37ae2ed88590f12 0x1a3a6a8c1151aa1 0x12926f9c319062a 0x215a1c8c4a90722)) (q (w 0x1532252c86f009e 0xa5415189331b36 0x19d2254c26f11ee 0x37e61378295054e) (w 0x2a84717c23d0565 0xb342544e3f8376 0x14642a782b307ea 0x171c0f6801704de)))) (q (q (w 0x344065841f0836 0xb3415182948953 0xa2c4e54e6584de 0x146447b88af0602) (w 0x107c20d85c703da 0x12a42a640d181a2 0x146406580d11cca 0x17444d6848081a3)) (w 0x5c28c826f01a2 0x254c1ed03e6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,8120885333),(2,1148557008099885213),(3,1135026966690889852),(7,119860593524869),(9,163),(10,119860593524871),(12,119860593524883),(13,9798992004),(15,761166616981053492),(20,1315075283132653581),(21,1148557008704356527),(25,515044718053547161499015979150),(27,92370050818182),(30,98967322140813),(31,14228693133),(37,1139538264241578153),(39,139102516093015),(40,876630),(41,10847946548528332202009),(42,1477231810236170308),(50,972895731106242695),(52,136901278269492),(60,1022569605905532871669146918921),(65,1121518367436062918),(69,11275468937),(70,11879645328),(73,9887945740058032709636),(74,9887945740058838016004),(96,1035947774888738918),(97,12544200348019135275027),(98,188022327492615),(100,1153060607727722712),(103,614088082847734142774172123161),(104,8560329697726182105235),(105,1035947224662728838),(106,117661972979867),(107,118207835963539),(112,15237379929192538488851),(113,16979255381),(121,1860056473280561239),(124,981897982156111924),(125,20771337599837721755763337266649415684),(134,98966516703367),(139,732945131827845787274214449177),(144,139103724535895),(158,10478165015064549236756),(159,214020291254243630300654520572190951039088255714795526),(161,9224371956933029240979),(171,113949449821436900731461640),(172,118207298977924),(184,9335070436322008604836),(185,136904701190294),(187,14905541226990418763829),(188,1477227411719389189),(189,11275468849),(190,26643054691),(191,1148554809680666774),(195,69827109380190),(199,1315075283132653572),(200,1315079681447600132),(201,4686036001305194381350),(202,8560068465856640852101),(209,810742502202318980),(211,4612231004565539356692),(214,1324083581899038726),(215,1324114368627269638),(217,42041865976263585510657810174289584136),(220,9408884439714182652111),(223,1035923583082487942),(225,196819762864198),(237,1567320846287626268),(239,2662693),(241,102770058275970783923052564),(242,229256563875893),(243,1806001728584532012),(245,118211795656861),(247,972895731106570375),(248,14020088513048997437500),(250,1819524075560099884),(251,968391029953372212),(252,180326282944580),(253,102266259734690),(266,8707908162161353228429),(270,8744747577974843482260),(275,1288056434617171990),(280,105016045478050),(282,1265609361892646937),(284,9371990951566763475142),(287,16040190086),(290,139649050722388),(292,9187519004480455909527),(295,1657384041869320233),(296,9335092931772841107481),(302,837766848812695697),(305,14021056788617746849869),(306,227057674674255),(310,6087641739647932071944),(312,9445881505704490549398),(317,101167217795220),(318,1032556849055537519418724229180),(319,563009332753801245),(320,981897982156013608),(328,1117012568382251128),(333,126035128804232467466305562),(349,224857241894961),(353,626467785914823264191076696196),(357,202317387923497),(359,631420755219230909291843362978),(360,9445854480808191361076),(362,1153061707239088283),(364,968391029953650740),(365,140754200355032),(366,619035913110468662295442718866),(378,68727597416501),(381,1711436584051908637),(382,307041168527758110209454997532),(385,1153060604506030237),(389,69823804943402543954854023),(390,4612231000715570683924),(391,138551150149807),(401,140203706269883),(403,762659317998474124383754715140),(405,122608030015634),(411,14942245541958624911366),(413,262474421489161483201370275844),(414,108211479689520254820876313),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(419,986407080080064647),(423,1459212463857246212),(427,116561924366468),(429,2576175536713327825017577018982453),(437,33551491928950896100589612),(438,812187196989031197201966596121),(443,1121523314164293758),(444,126457663250566),(445,51177813408810595619684113652467777542),(456,1567320846287667228),(457,1657368648639635497),(460,14610298719827592052777),(461,15053020595190753755202),(463,923326993851793540),(465,124257968168997),(466,932334193106534532),(468,4787208281858330549579497157853352),(469,1540298698364862486),(470,4686036001304657494064),(471,227057674960999),(477,1657385141381210181),(479,13209409044479287631951),(492,1697925782552551465),(494,202317387915312),(496,139646097235992),(497,7564052382712339865754),(499,117657878831238),(500,69825901346903),(502,9445732883615903383604),(504,7637744768020833730696),(516,571993285661201328016884719763),(528,810716660524294173),(529,981902380739747986),(538,153933305790469),(539,623988277361513036796581281932),(555,77078245444445487419154622),(559,14966907031),(572,15385147558008749203492),(573,954848893044170887),(574,1531276106215890964),(576,9371990951566763212966),(581,38386863039906499495591956),(582,4685896366076104933396),(584,2576175536713622981926657091674158),(594,558512880086581315),(596,8560329684531639795859),(601,8080646798916378140820),(610,1076479072627450006),(638,77380661420850669992739022),(651,26106183779),(654,1040450275608510671),(655,1121518367436087494),(658,119697677108564914904727598),(665,12617949353),(675,1771072098453726347272),(676,1139530566922313934),(684,136905171460294),(687,1860056472005165118),(692,14094924830806597222462),(693,69827377963095),(694,9408915964911037358277),(695,15385147574503235821645),(699,8032745365302281415640391833042985),(700,37480722275684918933962796),(705,138554371571884),(714,13503584176538181550126),(719,131407076245678),(720,139654017433774),(723,812178135063551514519881981977),(727,140203303690415),(737,1878068121400131634),(751,911213337948105049311302459400),(753,3657725123996970927822558941729661863342522376),(758,140754200232105),(767,21476401193),(773,124259512541371),(774,1144052860663316666),(776,1121489223062052949),(778,4612240027708249514004),(783,17614197995917986568899588593723547654),(785,549710667369612963265693032468),(788,1697883450549501977),(796,1148557009912299708),(800,14094924830806597419078),(802,4612231004563861577748),(809,1153061709319626942),(818,1751936540138848260),(819,3481897),(820,1769950938648330244),(821,1787965337157812228),(822,4612100396326377136148),(823,1035946675980648595),(824,1823994134176776196),(825,1842008532686258180),(826,7748447747163028619411),(827,15385147558008749203476),(828,18858631216),(829,562996686222671901),(830,176478864670768),(831,8117549295912521187534),(832,1116978477548609557),(835,3318029),(836,14610172612438741082118),(837,3318031),(838,3547409),(839,1751958533056086060),(840,1769972931565568044),(841,18135842865286575351300104),(842,3252501),(843,4685896367176086364180),(846,571983542633005064),(848,3514649),(849,3547417),(850,32038674249289998237229062),(851,3514653),(852,3547421),(853,3547423),(855,3219749),(856,3252517),(857,108209708004949294739423255),(859,3350821),(861,3252519),(863,487302462251557303297562401978346656563206),(864,306258520033075208),(866,3449129),(867,1771072099553237975048),(869,270242367599198228),(870,1787960941393371154),(871,6003756666483628574835578501120004),(872,1783483730447679532),(873,14352044320389790793794),(874,1819512527466643500),(875,1842030525603495980),(876,14499618272979467206722),(877,7707630123940456248278717190127679),(878,14942340130748496445506),(880,2213848007114865426452),(881,13909259409475521249300),(882,1711554783766814797),(884,3547445),(885,207993875794555023565875363844),(886,118761551274117),(892,3547457),(893,3187055),(895,3252549),(896,3318085),(898,3318087),(899,115465624213971494951698470),(901,3023177),(902,3481929),(903,8120721416),(905,16980582569),(906,16913375373),(907,14610298737421724516418),(908,136901949825159),(909,1121518367436087446),(910,3318109),(911,9445872495206029820064),(913,15384967400829044949012),(914,563000536660877337),(916,140754200363189),(918,2810153),(920,3449175),(922,1139548161389854877),(924,76170849990862574783201413),(925,756685010740740136),(926,119688268305299409180672066),(928,954843394345042004),(931,9261283446282805084316),(933,8121065517),(934,963850593599782998),(935,75868433991948740660207772),(936,80273342496792),(937,810728206269186100),(938,270242367599181832),(940,3449191),(941,3481959),(944,37480722203628425615786028),(945,1445725307562344510),(946,1612358492500017239),(947,628943666177883989524696465574),(948,1148557008100352216),(952,3481969),(953,9445719372819370082461),(955,1121514519010779269),(956,1121469982883422232),(957,1387163114612752404),(960,66527701630993),(961,111233277801860077957808152),(965,1711436585126035509),(966,940899719710343969995888762940),(967,8120664112),(969,209464347951152),(970,138548934582325),(975,10330559516385485201430),(976,51177427936563469212387987540404125700),(980,572025879065714773),(984,382494994779330598465299591819988266287110),(988,1117012568181407864),(996,186922681524277),(1001,11843372695856515293204),(1006,162730472685576),(1010,4058770141607283441705),(1011,42041865976272350850332121843555565655),(1015,8338887690853832376467),(1020,175930249486377),(1024,139102651064468),(1026,66526158282805),(1028,1544803399852982332),(1029,47831507566617),(1030,1153061709319733421),(1031,9445872495206566863053),(1032,990910129817403588),(1033,923324245609709713),(1035,972894631594852373),(1037,972894631594336349),(1038,631425289318279795305568993495),(1039,544968543817842708),(1040,15053034108739421585474),(1042,8389361709),(1044,14942159953224739758086),(1045,544961945942655001),(1048,98966516178965),(1053,66524614721584),(1058,9408668237791386419350),(1063,1612356293946564646),(1068,8120680508),(1070,8523817020),(1072,9298203972522273767557),(1073,77078356178954772861534370),(1074,9187514475588973748276),(1075,69827108970525),(1076,1035926876180766772),(1078,1116972980930379896),(1080,77380587557297238369304789),(1082,14942340133497879494722),(1086,175926021685293),(1092,1612345298024652847),(1097,14647097636781151133702),(1102,202316515500080),(1104,262470492037476332793191866412),(1106,210015244730415),(1110,1540287703718486098),(1111,104465954152598),(1112,1720444885033271358),(1113,140204712845502),(1114,14021056788618216644685),(1115,1720444882952806462),(1116,3468379737509561810964),(1117,3468379737509561810952),(1118,11363577188362718978073),(1119,77380661294731738014687439),(1120,3383639),(1121,3416445),(1122,7564052382712138514580),(1123,140204444549335),(1124,1720444884832018494),(1125,103366241099924),(1126,1153061708313116883),(1127,66498963579883003948712076),(1128,2810137),(1129,1441321209106374676),(1130,1459212464192790532),(1131,1153060609539612820),(1132,28412966764657727445843988),(1133,1531274456680013844),(1134,3383679),(1135,32038969473756369778688004),(1136,11363464594523139842073),(1137,3800421121490753363990),(1138,1148557009912430812),(1139,9408970018003579904215),(1140,972894631594852509),(1141,7464233776523039325297986289106985),(1142,3121473),(1143,37480611536681379645898780),(1144,3121461),(1145,33249260510085932839911446),(1146,3416405),(1148,3121493),(1149,1148557008637190350),(1150,66522131365896),(1151,69824827482160),(1152,1153061709319864508),(1153,77077581330112742876848290),(1154,140204712886460),(1155,9334908288592877338778),(1156,2287666510257906286612),(1157,1153060609606459549),(1158,126451018555440),(1159,1148555358832672879),(1160,66525822763016),(1161,262470492037476332793191841836),(1162,968375086901174407),(1163,114859317102682050759401492),(1164,959370087072440467),(1165,1153060607123431581),(1166,120411020517526),(1167,140204444393656),(1168,1116971880478351369),(1169,21476401200),(1170,9335020892326987006098),(1171,105015844151461),(1172,3416373),(1173,360326454774513672),(1174,2793781),(1175,25692699239112873404039188),(1176,1139511872942481556),(1177,140200551743650),(1178,3137857),(1179,25703202864),(1180,3514709),(1181,15975119085003753037832),(1182,886430358055547184898269569122),(1183,3449209),(1184,3088705),(1185,2629753),(1186,8120680496),(1187,1148542164492001458),(1188,9664012297),(1189,3383655),(1190,116010826121366),(1191,139102919516314),(1192,15384967400829514850324),(1193,140204712829116),(1194,572025879065509936),(1195,12349366422),(1196,3121273),(1197,37783433282875301464145940),(1198,1711489362825265212),(1199,127558517137613),(1200,1035926878865449012),(1201,572025878327312444),(1202,77380587489741044532756660),(1203,136904701411492),(1204,972895731307806868),(1205,1017933926738911410),(1206,175930249445405),(1207,8377521586991541955645140290428998),(1208,21475328041),(1209,180333263233032),(1210,38387896242240905932324934),(1211,21475876912),(1212,3449161),(1213,572025880340955189),(1214,1333088032106160145),(1215,140204713033950),(1216,140204713033918),(1217,238710573406298120),(1218,262470492258846274375257702404),(1219,1135034664614461636),(1220,1139514621721690274),(1221,959382182504931349),(1222,16711876777),(1223,851279847053607069),(1224,1878069772278399036),(1225,101167217803412),(1226,187472101801992),(1227,1955571067137260986388),(1228,137454121795771),(1229,8781695141208057651351),(1230,1315111018065862660),(1231,1711437685778645084),(1232,1139534965237235890),(1233,8781695141208057888974),(1234,1711437685778513980),(1235,1153058409375523029),(1236,279256165802983444),(1237,62870636630570120693031052),(1238,1148555905367113890),(1239,563017030878871612),(1240,563017030878797872),(1241,4686035991410394767380),(1242,208915598884909),(1243,3514697),(1244,14020088513050339409969),(1245,7896161312438718464053),(1246,810733700538114069),(1247,114860497212360430753120276),(1248,153941761531924),(1249,14020088513049064480837),(1250,8120680465),(1251,1531305793096949828),(1252,103366442524836),(1253,1135034664614199460),(1254,77380661434328480975593634),(1255,3547433),(1256,12101528030948404568089),(1257,1711498158918287452),(1258,101167217877149),(1259,136901345706132),(1260,127558515990565),(1261,2150190453584585897409895756611588),(1262,54407860551667615931891737),(1263,1116958682312417302),(1264,1535760461839237140),(1265,1153042465383112864),(1266,21475328017),(1267,1044959372122628260),(1268,810733704968315012),(1269,136901815607429),(1270,828761849185280148),(1271,11363577184513824161817),(1272,101165136601139),(1273,8043721780620946448424),(1274,136901815607460),(1275,28186230832),(1276,92368640614409),(1277,136901949825174),(1278,8523669591),(1279,1531332180906229780),(1280,102767254974397362526109716),(1281,140204444541135),(1282,3023169),(1283,68727597416477),(1284,153934379556884),(1285,6937173413731375992848760355668055),(1286,3394583760612538630164),(1287,115461677083684206663426110),(1288,16711852201),(1289,3449113),(1290,2629913),(1291,933461197038857914484378927156),(1292,279249566853939220),(1293,28186763312),(1294,1153061709319880894),(1295,153937466564628),(1296,117661570228358),(1297,81921736646678),(1298,122060220833942),(1299,21475876924),(1300,1044959372659425413),(1301,176473294159880),(1302,1117009267901005845),(1303,140204444541144),(1304,62870636653085369849487502),(1305,15790975927630359339028),(1306,227056332455986),(1307,175928236277783),(1308,762637562979131893020652642354),(1309,137454121820307),(1310,8597155632980245651604),(1311,124258908332187),(1312,1711436586065240109),(1313,153933305774097),(1314,1932090972137824281),(1315,175925887311889),(1316,1153060606586691772),(1317,828761849185075333),(1318,1724939137335410775),(1319,216195324652494868),(1320,28186214448),(1321,15570935971),(1322,4612235505416387600413),(1323,1333091880732508185),(1324,122115601665565293843791916),(1325,1540300898461999129),(1326,1612349146651058246),(1327,15237506057473788264470),(1328,12544348967910376710164),(1329,12544348967910376710169),(1330,140754200223928),(1331,180324604715016),(1332,38388006850642804537008153),(1333,69822771831168721529200812),(1334,12544348966810663755796),(1335,77380661294714143345311906),(1336,1044959372592316565),(1337,1121515616307847220),(1338,17047216301),(1339,127558852591782),(1340,136904701427878),(1341,14362534021),(1342,631419243840446821342454792354),(1343,1387137825576951828),(1344,120411020517574),(1345,118761685827731),(1346,1117010915222388856),(1347,544964693916327958),(1348,37782953658532082238308398),(1349,2941257),(1350,140754200355000),(1351,121509860581523),(1352,38388006841633956014825497),(1353,109413756452999),(1354,1261060126694121492),(1355,139654017376430),(1356,563009333223718953),(1357,1612345297018077222),(1358,1071983718196265132),(1359,1540300897656692806),(1360,130857454854319),(1361,9187478468785342161058),(1362,1819630178432172085),(1363,13577267552997079326759),(1364,1612356293946564678),(1365,1144052858179518559),(1366,136904701575352),(1367,59378191638545),(1368,563017031751532604),(1369,572025880273715260),(1370,3088727),(1371,544992186069606422),(1372,631424986680775784063212077078),(1373,238050106089480),(1374,1040450275608535175),(1375,210015244632123),(1376,1035944471051493460),(1377,1044962122310688903),(1378,1121527164670107774),(1379,77077544414110445611589794),(1380,584376010969011970168549965992),(1381,1044959369370869893),(1382,180324470693905),(1383,140754200232117),(1384,1148554809815392471),(1385,111233277801860077956964369),(1386,1873557925038669862),(1387,1144015472569794708),(1388,131403989008559),(1389,1139529467276009619),(1390,101167217893526),(1391,572017632124321840),(1392,756683910355820564),(1393,76473819184912146277613718),(1394,7674638254518985408648),(1395,108207052182773762571952211),(1396,122060220833990),(1397,188572082839560),(1398,1657394489109307440),(1399,126457663250575),(1400,175930383761456),(1401,9445881522748464136354),(1402,66497856797758229383905413),(1403,2213848006016427597849),(1404,4685936913318104317974),(1405,76472601839430265340043348),(1406,127008022798471),(1407,116558702747783),(1408,1540278906014343187),(1409,38387453520385336395939878),(1410,1139529467276443796),(1411,9445872504552617058492),(1412,1720444885033402430),(1413,210015244755031),(1414,8523817008),(1415,69827377684528),(1416,9372081020809457844379),(1417,1720444885033214014),(1418,1540287703248216083),(1419,98966516506685),(1420,6678523090535292575892),(1421,117661570228375),(1422,1445681871416770596),(1423,846777897163571333),(1424,32039670540121858879045636),(1425,3394583752915957219336),(1426,1153061709319749822),(1427,10330604569975421575193),(1428,693309292636407484270724194324),(1429,64079746868077093224218708),(1430,1130522268155822230),(1431,1261030437598470149),(1432,544958096578101268),(1433,69827109249049),(1434,3023129),(1435,1531274456948449300),(1436,544961945942654984),(1437,153937332346899),(1438,846776247694557221),(1439,175926021693485),(1440,756690505009790997),(1441,116010825990183),(1442,13577848597621748121680),(1443,196821105041475),(1444,14647975849154721423385),(1445,153934379556886),(1446,103366442524709),(1447,208924121587772),(1448,208915598762076),(1449,208915598639163),(1450,1720444884831576111),(1451,360325355262885896),(1452,65894242622850078675615876),(1453,103366241058964),(1454,1135025313731870844),(1455,1445681871416754201),(1456,1711543788650594349),(1457,1612345298024325127),(1458,1261054627659587589),(1459,307041169708493860410606764060),(1460,3088665),(1461,66522131382280),(1462,83021248274452),(1463,4612068857384486019092),(1464,986406530189787292),(1465,210015244501051),(1466,66522131382292),(1467,990910129816895621),(1468,140204444549336),(1469,21476384830),(1470,69827109027888),(1471,1477224662940590105),(1472,175930383761467),(1473,207993875794555024665588318212),(1474,108312969494662),(1475,21475860539),(1476,815249400095285269),(1477,1333088032240345093),(1478,76170185763930494244798588),(1479,1771072098453726330888),(1480,66525151657992),(1481,66525822746632),(1482,21475229743),(1483,1720444884026376251),(1484,9335034403677772824780),(1485,1612349146651181143),(1486,631424986680919950936589779111),(1487,175930384293947),(1488,1387176309222187044),(1489,1035947775090065607),(1490,981902380337037398),(1491,279249567927812104),(1492,1148548762098712766),(1493,1116978477884440637),(1494,74961592143371466978656376),(1495,1531276106215891012),(1496,279256163923705876),(1497,9445705861470195286161),(1498,9298203972522206658692),(1499,140204444410025),(1500,14093884498194371297303),(1501,1873554076412198950),(1502,8560307184677793996933),(1503,1121517267924459668),(1504,66523205148692),(1505,1153060607526371543),(1506,860279341270245384),(1507,1896029188494884872),(1508,1040449725718233140),(1509,10330933365181262250004),(1510,959366236432547868),(1511,7859209291242790887558),(1512,38484584857617),(1513,131407076245695),(1514,972894631259168916),(1515,1144052860663341242),(1516,999917878962077831),(1517,6896712543703496560642099014475796),(1518,1720444885033402462),(1519,66498484090639526938181777),(1520,7895909072374262341653),(1521,69826371108912),(1522,139654017458350),(1523,12544348966810663755801),(1524,990910129817403540),(1525,12102523324816919953412),(1526,22012362819),(1527,175925887344657),(1528,3800421137433403506696),(1529,56494339984083571455687906377395773446),(1530,17181909161),(1531,563016480049487932),(1532,1783601381413093420),(1533,9408961004756541432034),(1534,1711436586065690677),(1535,131407076188294),(1536,77077507502626044578029774),(1537,119859250946199),(1538,981902380739747991),(1539,101166210342935),(1540,69827377815600),(1541,140204444418232),(1542,68727597416507),(1543,1148538315932745878),(1544,153933305790481),(1545,67103352950414751847989380),(1546,118761551667348),(1547,1153060609606516909),(1548,9408965508355497230498),(1549,140204712976591),(1550,69521204589670402033369222),(1551,1148557008368713906),(1552,196819494387791),(1553,1720444883556876350),(1554,463918596079427604),(1555,217710416355377),(1556,136905037242564),(1557,959367887847833733),(1558,972895731307823254),(1559,6678478045741919027240),(1560,7859128219301800099880),(1561,136904701427847),(1562,1540287703718486038),(1563,8486358059002610696360),(1564,1720444882952806479),(1565,9150539893505767669785),(1566,828761849185149061),(1567,1153060608667197628),(1568,180324604780561),(1569,4612240021110173220910),(1570,1261030437329993745),(1571,972895731307823239),(1572,572025880273862718),(1573,1720506462113882237),(1574,137454457340082),(1575,990910679573217413),(1576,1261037034668236822),(1577,14563614787),(1578,860291444757594268),(1579,8120721449),(1580,1067452079008948356),(1581,1441220604396478512),(1582,1787965337627672585),(1583,1819630179841818677),(1584,4686036001304657494057),(1585,972895731106570390),(1586,1324083581899038729),(1587,1153060607593390268),(1588,83021248274440),(1589,1139547609218302100),(1590,127558852591779),(1591,1612420065151172678),(1592,8523368657784918950023),(1593,999917878962176135),(1594,75263823593770421912248452),(1595,8560307180278941778052),(1596,1540282755445891091),(1597,7859128208856238309400),(1598,9445881521098660233422),(1599,1387137825643929620),(1600,139105066508434),(1601,1130525566757953671),(1602,572025880273805374),(1603,1540287703248683030),(1604,127006747730084),(1605,1148538865957093530),(1606,118209849376915),(1607,1139528365549494324),(1608,1153060609539612860),(1609,139102651064453),(1610,24696963089),(1611,138554371571901),(1612,9445881510103007060174),(1613,2695489),(1614,202317522141225),(1615,66526292156436),(1616,69521425955105635693084806),(1617,999919528296767638),(1618,972894631594926276),(1619,8560239617486827618436),(1620,175926021627933),(1621,175926021685289),(1622,1711436585126060123),(1623,1441249748434731056),(1624,121509860630685),(1625,4464503915840610148361),(1626,122060220833815),(1627,140204713017564),(1628,140204713017557),(1629,7342632901535245418628),(1630,180326148710470),(1631,1531274456545730580),(1632,68727597342761),(1633,96725430024618897746141209),(1634,2150158270771006118243477641109550),(1635,32040297616812779986280454),(1636,963856087936049173),(1637,12148088980),(1638,140202162692246),(1639,69827377725500),(1640,99143871189497900087951409),(1641,13503584176538181550119),(1642,139654017433777),(1643,1148554259388268664),(1644,140754200363221),(1645,8707908162161353261224),(1646,108209708004949294739423238),(1647,15503769769),(1648,14021002745424701399110),(1649,1121513417351659677),(1650,950360688592978068),(1651,64381498707634834069553192),(1652,119860593524760),(1653,959366236768223379),(1654,162737384923172),(1655,77077138513694227227164819),(1656,269902968529932455462302138396),(1657,1657381293090275375),(1658,1017926228882333860),(1659,16040902799),(1660,1139538264241643693),(1661,9482775003198496850098),(1662,1477240606530576454),(1663,136903694680233),(1664,1139532215585505332),(1665,140204444410040),(1666,140204444549304),(1667,1139534964834541732),(1668,14094753694022032130095),(1669,8560329705974331154566),(1670,139104932921557),(1671,6896328783197754171519024765239302),(1672,153937466564616),(1673,1720444885033345118),(1674,1148536116573946006),(1675,202315508604967),(1676,139102651064516),(1677,1711436586065559597),(1678,1720444884026613847),(1679,188022595969049),(1680,2576128491667288936085707345477676),(1681,126033652911562739270451205),(1682,32040334654437557770166290),(1683,1022438075987951764),(1684,572004986129686536),(1685,1612345298024448007),(1686,11807069267783719944254),(1687,3136225748696426758169),(1688,15973802153),(1689,66498963705999737574629509),(1690,140204713033943),(1691,139104932782264),(1692,54500497985452321573822414011513323526),(1693,122060287959187),(1694,1153060608667254963),(1695,7822122094977765023765),(1696,954848886466486293),(1697,562997787881807901),(1698,262471399174598936929398964252),(1699,631421661470806196406999048349),(1700,1697926886695206991),(1701,572025877991931929),(1702,111225750624969260362235932),(1703,103915929854108),(1704,1787965337627713540),(1705,139650056839220),(1706,14647259766365857431570),(1707,756690507694317608),(1708,968372886065676340),(1709,1139534964297597092),(1710,32039855016569794759639046),(1711,1540300897388216345),(1712,8191345279406278156433),(1713,68727597301805),(1714,117661570228361),(1715,32040297801484556246286402),(1716,1720444885033345086),(1717,9445881522747390787746),(1718,93098061454750995682852868),(1719,15089828501747556081668),(1720,113262516625542),(1721,202318663221295),(1722,4612172453919945277469),(1723,1477237308465479748),(1724,1337602078235050020),(1725,269899643983874462136911577092),(1726,116561924366485),(1727,810740847498289204),(1728,21476401212),(1729,59485184138905807599756631675460984836),(1730,29059178544),(1731,9445732881968514990237),(1732,1711436585125765173),(1733,1697925787183595597),(1734,1121515618052923526),(1735,162730472669201),(1736,8191327264456402321558),(1737,1657385142253649997),(1738,563016480049553468),(1739,139104932765880),(1740,1842030525804879918),(1741,139654017433791),(1742,1819630179841818684),(1743,139103724478633),(1744,1711436585126027349),(1745,68727597301789),(1746,68727597342768),(1747,9445881502405486043296),(1748,1441220604396478505),(1749,153937466695705),(1750,2576135922632292076293463875248172),(1751,423386198426460168),(1752,911162256884100622524290187311),(1753,1333091880732491801),(1754,138001461330070),(1755,175930383654953),(1756,1711437685778645052),(1757,1860043276791988246),(1758,1445712111073902614),(1759,14647178704324095262724),(1760,1531274456545263635),(1761,9408915964910768808070),(1762,517249969098023311461261407400700556984364),(1763,15384967400829514850329),(1764,572025879065493552),(1765,8523817001),(1766,6267579042081335271672296522612780),(1767,977398228403224600),(1768,14647106646730057334788),(1769,89471357796387604540751878),(1770,954846144130785364),(1771,138546787311639),(1772,208915598770235),(1773,9408911456361728376998),(1774,102763306898248045389381652),(1775,1261055727171215380),(1776,15237560097920202022971),(1777,32038969473756370248589316),(1778,66526292287513),(1779,1148557008100360354),(1780,1387141674538803220),(1781,299613528476522270447686975492),(1782,1657385140105904173),(1783,202324166713454),(1784,202317387923473),(1785,213862125658156),(1786,208915598762037),(1787,1261055727171215367),(1788,63475542320783098574438547),(1789,619027450555899340452879679642),(1790,9187519004480590168230),(1791,270242368672964628),(1792,217710416355372),(1793,1044962122311188615),(1794,1747420847360221188),(1795,1333091880732368901),(1796,815233455163146264),(1797,1720444882952626235),(1798,1387137825308483604),(1799,56494705102120269701302147541570387988),(1800,1720444882952634415),(1801,9334881263145949888674),(1802,15089819494548301324294),(1803,1720444884831682607),(1804,572008833749524500),(1805,2535563671855448907461402672087084),(1806,5192923322693596040055478077857941),(1807,810740850182971444),(1808,139653480300713),(1809,76776087821500786332549145),(1810,115464222261428490498195516),(1811,1000371018179327176932072439861),(1812,309517049565681167479609925657),(1813,702630267588354072),(1814,1873557925038669911),(1815,1076458179221831830),(1816,15053020595190955098178),(1817,93098061247583763556368388),(1818,210015244574814),(1819,8117288054694178029629),(1820,139103052660764),(1821,4464503908145035452441),(1822,732949363068038787095003955209),(1823,1044962119089774742),(1824,1612349146650951731),(1825,9445881522748531531966),(1826,1333122117772058631),(1827,136904700387367),(1828,103915728519336),(1829,1950091627557322772),(1830,51682885181447),(1831,851279296895164548),(1832,631419546256495266526410383522),(1833,127558852419759),(1834,8707908162161353302184),(1835,140204712624285),(1836,9408681745291330994326),(1837,119861063303365),(1838,9445881522747927412910),(1839,62870489056614781230874760),(1840,1771072098453726330897),(1841,1153060609606656157),(1844,1333157302144147481),(1845,1463706163987136516),(1846,65894242622850079749456004),(1847,1720444883556851799),(1848,12102523324817591599174),(1849,8117414157133615890445),(1850,66524614664221),(1851,1764777634531941232193454146109444),(1852,1139509668617052184),(1853,89168609670513698986409990),(1854,1657394489109307437),(1855,11990775497364351410180),(1856,1477219162093846533),(1857,46524744630104471983424636947305537544),(1858,46525129951315658936051423037645537286),(1859,1062973771169046661)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2609013 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c457828f1395 0xb4c16b84a91bf2 0x3442e88a3f0c0a 0x346137851903da) (w 0x21fc3fd827f1079 0xa640818a7084ff 0x7ec0cf85290436 0x5c13785190376)) (q (w 0x19346cd44a981a2 0x31c06582b30ba2 0x15342a783f504de 0xa6247bc5190952) (w 0x272e0cf85290436 0x7ec71f81231441 0x15341fa88f71396 0x5c06884a90a9e))) (q (q (w 0x5e13785190022 0x19c1b98e3f0b41 0x9bc0de854f0a9a 0x38c3a640d18a32) (w 0x34600b80d10e82 0x29c471f89890531 0x146406881a114f6 0x7ea068c01304de)) (q (w 0x272c14c85830602 0x14ac2948a7106a6 0x60c0de83430342 0x14642a6854b1542) (w 0x37ea0c1c01704de 0x166449980d51312 0x33e40688c1f0c02 0x3460c1826f0a32)))) (q (q (q (w 0x261c29481a106ad 0x174421183a10b06 0x5c1378519135a 0x29c44e5437381a2) (w 0x12a61378519033e 0x14640de8a970a9d 0xe9411c47418306 0x5c28c87410686)) (q (w 0x160a1b9c4a906e6 0x684295852906a6 0x12a4068851906e6 0x38fc58d854e81a3) (w 0x146406881bb0b36 0x346009818304de 0x60e2958a290681 0x152c0de83430342))) (q (q (w 0x4c00b85190a9a 0x68400d437381a2 0x14aa0c1c1830e83 0x17440cf89cb0866) (w 0xacc54b864d1266 0x6f42a780671c7e 0x5c13785190306 0x3461b980d10026)) (q (w 0x60e28c80170305 0x60a1b9c0811721 0xdd470141838026 0x14a418085828867) (w 0x10c5c283530532 0x5623a6c5190682 0x7ec3a6852b0342 0x153c63681bb0952))))) (q (q (q (q (w 0x10cc0c1801704de 0x160a3a6c51901a2 0x3c20e85d10c4e 0x14a453883530532) (w 0x12a41a181a10a56 0x10cc0c1801704de 0x3443a6836f0a32 0x6045298c76802f)) (q (w 0x10cc0c18017001a 0x1832006c51901a2 0xb5c2bf857b1266 0xa3c06b40178742) (w 0x60e20e89a081a3 0x68400783531ab5 0xf861b983e08953 0x317431e8baf0e2d))) (q (q (w 0xf8441787cd1082 0x23d41c4838507fe 0x26dc3be88dd0efe 0x1c421f0c5dd0f0e) (w 0x95c04083891b0a 0xf8445487df107a 0x25da313c0b90692 0x1f7c41e825716be)) (q (w 0x95c6d9474d9152 0x26862038ae491ef 0xe2c20188f70f65 0x1dc44d0878313f2) (w 0x1e1c3c289cf136e 0x5243a685dd0f12 0x249c0fd86750476 0x14b40c4819f051e)))) (q (q (q (w 0xc4c2f882d70c4e 0x307c1d8857b0112 0x107c00c82b30ba2 0x12a40ac8c8d0246) (w 0x155413785190306 0x15141ac80130aae 0x1441b78375001a 0x2e244f2423b8886)) (q (w 0x25244884627988a 0x27e448849a18806 0x244620189a10f9a 0x273c0e581890c4d) (w 0xe2c38886f90d46 0x20f449082590806 0x96613789110fbe 0x1742023c105008d))) (q (q (w 0x48c20f82b3002e 0x14b438a804702b2 0xd244e781cb0312 0x95c2ee83730f12) (w 0x1f043d987ad1292 0x9bc28c808b04b2 0xdd41ac85570aaa 0x11e00680130a8a)) (q (w 0x1834499819f1631 0x19d415985d10282 0x1464091841f01fe 0x204a0a0c01304de) (w 0xa6417f83a10296 0x5041a181a1020a 0x1514009826f008e 0x11e1d08375001a)))))) (q (q (q (q (q (w 0x1f820a0c27f114d 0x17745ba877f1322 0xbcc704427f8ae2 0x36413f812f0fc2) (w 0x5042ee87890d46 0x14b43a785710532 0x17440d083530be2 0x44c091845d0686)) (q (w 0x9bc28c82ab0566 0x151400985570aaa 0x8ec0238375001a 0x114c22d850884ff) (w 0x5c49985d10cc6 0x14642bf83cf078a 0x34009855504de 0x14b200bc27f0476))) (q (q (w 0x37fa22dc1a106a6 0x1f7c41e87fb05e6 0x87c1218945114e 0x52406b80d9051a) (w 0x323400989330626 0x24cc0cf852d007e 0x107c2e882d70c1a 0x146400b845b02b2)) (q (w 0x4c2ab855504de 0xe841ba800d0a8a 0x5e13f823b008e 0x10c023cc970a59) (w 0x32ec0d08a4b163e 0x4c1378519191a 0x37fa13fc00d0a8a 0x20f4340845b84ae)))) (q (q (q (w 0x27e46f546278fbe 0x1f043d987ad0f6e 0xc440af817504b2 0xb7c221805114ea) (w 0xe141fe850884b3 0x1c462ee8787136e 0x2043dbca2b12e1 0x1c443ef883d1223)) (q (w 0x26464fc81328e23 0x116438847838f06 0x198c12c82b30226 0x123c242848905be) (w 0x10c2e882990c0e 0x25ac20e8349007e 0x740d0800f0a5a 0x155c2aa826f0a32))) (q (q (w 0xdbc006854506b2 0x14b212cc23b002e 0xd5c20f840901a2 0x9bc28c825902b2) (w 0x8ec00b827f06ea 0xf8402a843081a3 0x1e1c4db877f11ea 0xe0c09a40558bba)) (q (w 0x9fe24f861884b3 0x2dfa1f0c83f0fd2 0x1e24351805504b2 0x1562ee8787136e) (w 0x9663f0827f1c11 0x1dfc46183e100aa 0xc4c2f886070bba 0x3fc15985d10282))))) (q (q (q (q (w 0x2e4091841f0032 0x364221805104de 0xf845e0825880ab 0x17742f8877f1186) (w 0x41420e81410ba2 0x36402a8343001e 0x15c42908c970532 0x9bc28c801701a2)) (q (w 0xd6400985570aaa 0xdbc1ba800d0a8a 0x77c46a40178476 0x2dfc01882050322) (w 0x273c4db832d1b66 0x17743c487870df2 0xacc189825706e6 0x15613782790246))) (q (q (w 0x12a41028db91101 0x1adc66984750322 0x1bf438186fb0da6 0x16b446a840107fe) (w 0x15c452b8db316fe 0x273c46189b70ee2 0x1dfc3c387850a5a 0xdcc2ee83490f12)) (q (w 0x9e428c853104ae 0xd0c0d0801d10ae 0x20cc3ea887f00aa 0xdd41b78051002e) (w 0x4c2ab85550886 0x5e006854506b2 0x1b4c6b784130899 0x10041ff86fd0e06)))) (q (q (q (w 0x36cc5bf803111aa 0x1e1c4e788c1136e 0xdcc2ee87890efa 0x21ec1ac87d504ae) (w 0x20cc43f887710ae 0x5c00685570aaa 0x1f5c0758bb080ab 0x183449880e30fe6)) (q (w 0x27b414a893305be 0xb5c189801304de 0x2c7c021874681a3 0x31c1a181a1020a) (w 0xe9c60285d101a2 0x2a4c1578a210226 0x151413785190556 0x34600b800d0026))) (q (q (w 0xc41a8bc10fad 0x222c071814083bf 0x14b42b8814183be 0x68406c81050086) (w 0x77c5f087d68477 0x49a12cc6270006 0xc24023412780ce 0x18a43eb40478516)) (q (w 0x9fe00185dd106a 0x222c3ef880b1079 0x9fa1f0c5570aaa 0xf84001883504ae) (w 0x11c3a746298aae 0xd5c31481890532 0x1744093800b018e 0x28841ce83a7180a))))))) (q (q (q (q (q (q (w 0x34137851900ce 0x49e02a80d1002e 0x11e07f80470531 0xb7c14c80d90281) (w 0x14b42b8804704b2 0x44510839d06ae 0x8ec08740478016 0x50612c82df0532)) (q (w 0x1554067c0cf0fbd 0x34406c81df001a 0x342ab801700aa 0x1f5c1b9888a83bf) (w 0x372c447423b906a 0x24cc0678003106a 0x5040ef8299060a 0x155c2aa8519008e))) (q (q (w 0x15406880170026 0x342a281270566 0x624314404784de 0x5c0068055008e) (w 0x22a40408d28802f 0x2102023c7df107a 0xcb412b883f1626 0x1e243be86f911ba)) (q (w 0x24cc023804f0bba 0x33a023c1e90626 0x151415585550f1e 0x90c02ac26f001a) (w 0x19c51083f70482 0x11c15582b30516 0xd642ab855504de 0x4c2a280170a82)))) (q (q (q (w 0x2c2023c2df001a 0x1540fd817b0432 0xd0c0448a3b05a6 0xe741fb83eb0e72) (w 0xa3414580671442 0x9bc28c82ab0566 0x151400b8e4905be 0x4c02389890aae)) (q (w 0x326c1c44055801a 0x1f7c41e8081065a 0x281c3f440d19076 0x34412b883d107e) (w 0x67c10d852d0692 0x15418982cd03f6 0xb7c023898f1312 0xd642ab85550a32))) (q (q (w 0x3172023c00d0026 0x46c688844d082a 0x20bc1ac8c0d0da2 0x13c41f87cd1072) (w 0x1df446087890d46 0xf5c6bd40558bba 0x2ac430d8071082a 0x2dac22684351442)) (q (w 0x282c08980670756 0x15418983290566 0x1df435188c31182 0x20fc2ee87890efe) (w 0x20bc41e87cd009e 0x146412b82530496 0xd642ab855504de 0x5c00685450a82))))) (q (q (q (q (w 0x10d40388e7680ab 0x44c5b5812f089a 0xccc4b683130566 0x9e441787cd107e) (w 0x13c212835904de 0x49e0508e5e81a3 0x33b421f84b909f6 0x624291819f006e)) (q (w 0xfac14c8a3d0e72 0x28845e7840b073a 0x9bc0898067089a 0x3444e7804f06b2) (w 0x1be4351877d1182 0x11c02a85dd0f12 0x155c0098545002e 0x1e2437c8caf001a))) (q (q (w 0x342a2826f0bba 0x6241f0405580aa 0x4d20a0c00d01a3 0x33c4e441df846a) (w 0x155402380550282 0x8146ce4047801a 0x16b40c8822d0b2a 0x1c042b886fb0d6e)) (q (w 0x235429686fd0e06 0x2dfc0c4803107fe 0x26dc3b88a571b66 0x1e1c3c286f9139e) (w 0x95c1a485dd0f12 0x1f5c443888b0476 0x14642988047106a 0xd642ab855504f2)))) (q (q (q (w 0x11e0068017084a 0xd3c00080311ba5 0x1b6436986b90dfa 0x32345258cba80ab) (w 0xf3c007414184de 0x8ee5bb8e87090a 0xd4421f84c30291 0x33ac3f78409091e)) (q (w 0x174411d83430246 0xdd41b78417179e 0x9bc28c8017008e 0x11ac54140178026) (w 0xf3c64b4047802e 0x68474382990c4a 0x192c6cd423b96ee 0x11a42a982b307f2))) (q (q (w 0x8ea120c125037a 0x11c0ac423b8216 0x105c2e882410476 0x11e00b826f0a32) (w 0x8ee0cf83070531 0x7ec54e81bb1c5d 0x90600b801304de 0x67c14c83050291)) (q (w 0x33ac3f7848f0482 0x146451d810304de 0xb3635189908293 0xca64b88a151b55) (w 0x1e242ee888b107a 0x250452343f9859a 0x1f7c3e687ad0bb6 0x29ac0fd43f987f2)))))) (q (q (q (q (q (w 0x24644f6840985a6 0x40c00b801304de 0x2df2242c5191476 0x1f7c3e687e304ae) (w 0x361c1fe8c9c8c4b 0x1834331848902ea 0x1e143b882d30622 0x180c68380188d6f)) (q (w 0x20fc58588408dfb 0x237435b8711906a 0x2045ab46b78efa 0xff435b85dd107a) (w 0x10fc1a481751b0e 0x18345eb86630912 0x166c31286fd0622 0x106c00981fb14fa))) (q (q (w 0x5c15385530b0a 0x524089810307f2 0x342aa8557008e 0xa2c28c8a3b05a6) (w 0x13fc6774489890a 0x2b41a88be507de 0x83c10c874f0162 0x106c24481e9060a)) (q (w 0x2c04480cd1476 0x12141538553047e 0xfe400880170a32 0x155c02381490226) (w 0x49a10cc00d0aaa 0x13ec25a84b909ee 0x148c0cf8a3d087e 0x9bc1fc82190532)))) (q (q (q (w 0x44c20d80470aaa 0x442ab81490112 0x49e081800b001a 0x26dc3b88e5f0f05) (w 0x1e1405086a3139e 0x12e427b87890f0e 0x10fc2ee84fb096a 0x148c0cf8a3d07c2)) (q (w 0x49c16f82990312 0x106c023855504de 0x155c0a480890226 0x40c005800d0022) (w 0x49e3048a7c8143 0x52630683a70b41 0x154c0a486070ad9 0x1d3c7438341037a))) (q (q (w 0x67c14c83050436 0x9bc28c81e903da 0x86605080170026 0x237409980810e21) (w 0x1e243be86250d46 0x148c14c85dd05be 0x9045eb8113087e 0x9bc2e880470aae)) (q (w 0x86e00685550a32 0xcc3c482cd1b9d 0x10fc27d84b90bba 0xfec2918a3d0226) (w 0x2f9414c82b3073a 0xb4c16b82610b42 0x154c093821b03e6 0x5c00680130aae))))) (q (q (q (q (w 0xce28c826f0ba2 0x2a7416987410531 0x8640198543037a 0x17440508017001a) (w 0x10fa019c51904de 0x166c72d8ba50982 0x8ec0278a9d03f6 0x4c01986030c0a)) (q (w 0x9bc2e88047002e 0x166c3dc40338a32 0x1f9c54e81fb1a0e 0x146430186050476) (w 0x222c00b801304de 0x49e0068555008e 0x7ec2cc8b0f1151 0x222c00b8013153a))) (q (q (w 0x155c41e8257008e 0x86e0068555114e 0xb4c068c0d10531 0xcc09382190436) (w 0x9bc2e88047001a 0x102414a40338a32 0x14642e8803313da 0xce00b801304de)) (q (w 0x325c601881307f1 0x49e16f81130622 0x49c2548d071cd9 0x396c009828b0a5a) (w 0x130431841278832 0x223459987e08433 0x86410dc31d1892 0x9141a2801507c2)))) (q (q (q (w 0xa640c481a10a42 0x166456c859b024e 0x2a7412081fb0b0a 0x155c2aa826f0a32) (w 0x109400b800d0026 0x10642e380a1008e 0x20a450f41278066 0x20d43f480c50daa)) (q (w 0x7fc19a82571072 0x1be442c83350632 0x1df446087890d46 0x25c43e6423f8bba) (w 0x17743c486f9047e 0xbfc1e7844118a6 0x62414c852d05be 0x113211fc351057e))) (q (q (w 0xacc64e81130702 0x1f8c2a989330b0a 0x2ce40e28b0b034a 0x273c46088dd0ee2) (w 0x1f843c4877d0f0a 0x1f3402785db04ae 0x2a22145c0130fae 0x16142d585b30496)) (q (w 0x24cc26a83811572 0x20fc420844b089a 0x2ccc6888d1f0236 0x23dc4178835009e) (w 0x1a8c4e788c10ee2 0x17743c4877d0f0a 0x9bc28c823f0516 0x5c00680130aae)))))))) (q (q (q (q (q (q (q (w 0xcc20585c7008e 0x277a019c127057e 0x46c0c4829905be 0x222c3ef883d07c2) (w 0x155c2aa826f0066 0x20fa019c047001a 0x1f7441a423f822e 0xb4e0cf8cf48517)) (q (w 0xce28c83510066 0xb7216bc2570b59 0x182449982ab051a 0x4c13781f30b42) (w 0x86c3f14341837a 0x388c3ef421b96ea 0x1744205821b1116 0x2b641478d070c1a))) (q (q (w 0x29f412081fb0226 0x6f42a985850682 0x3640858109073e 0x4c2aa826f0066) (w 0x2840238017001a 0xd4416983a1073a 0x24cc6cd40338a32 0x544a38d9a8437)) (q (w 0x21044398116851f 0x1e244e786a3111e 0x8fc44643418bba 0x1e244e786a310de) (w 0x8fe2ee83411892 0x36c435d81af0515 0x20d442d85770102 0x159c2fc823f009e)))) (q (q (q (w 0xd046248abf0c76 0x1e144e788dd0ee2 0x6be2ee87890efa 0xa9414c80d903bd) (w 0x9bc0d987e71312 0x11c4458013002e 0x155c41e82570102 0x18ea0d9c00d0aaa)) (q (w 0x229c2f9823f926e 0x20f445482570366 0xa3c1eb8597035e 0x9e42988313047a) (w 0x124019855704de 0x14640de85530b0a 0x342aa8047002e 0xc7426b8ade8367))) (q (q (w 0x20f44548257051f 0xc740d743459116 0x9e42d083d70682 0x49a0d7c585068a) (w 0x6bc0f481f31446 0x1242ab8531068a 0x5c28c85530b0a 0x44c0068555008e)) (q (w 0x9bc0de81b30566 0x165c4a38014835f 0x1df42f980f28367 0x1f8c02785db0fc2) (w 0x15540d787df0fae 0x6cc2c28047001a 0xcc00b81bd0aa6 0x49a023c51904de))))) (q (q (q (q (w 0x1ce414c857d0602 0x6c08581a11d0e 0x9bc28c8033008e 0x345430640338142) (w 0x35c2e88a3f091e 0x8f44c74047883e 0x1fcc14c85530566 0x295c4b68189034a)) (q (w 0x11c44687d704fe 0x1be412b800304de 0x2862ea8789139e 0x48c06bcb4b0fad) (w 0x1a8c00180a10226 0x155c28c85d50f12 0x28600b800d0026 0x35e089812501ad))) (q (q (w 0xa64079c2df12e1 0x9bc06b801b0342 0x1e2435186f90006 0x9f206bc0a10baa) (w 0x263c3f087c7093e 0xacc0d281bb14ae 0xa6416f832d0626 0x95c009826f0a32)) (q (w 0x86c15941279186 0x1b40d2830b0aa6 0x67c0e581c50036 0x9bc28c81890342) (w 0x9020d7c0170026 0x49a0e5c2ff060a 0x273c05080d7035e 0x17543c4877f0df2)))) (q (q (q (w 0x72c14c40a184ae 0x1464091804681af 0x2b5a023c01704de 0x49e13789ed108a) (w 0xacc2a184e30645 0x4c13782411266 0x127c6ee41af801a 0xb7c0e587e91682)) (q (w 0xaca10dc00d0aae 0x6f442085531896 0x6840cf801b035e 0x9bc28c821b0532) (w 0x20d4023883f002e 0x86e00680030aae 0x317419a8c27065d 0xa640998b3b05be))) (q (q (w 0x44c092801b0342 0x237402387cd0436 0x1df437c86a311ea 0x20d42ea87890efe) (w 0xc02880a1105e 0x286006855704de 0x20cc3ea808116d5 0x44c00685570066)) (q (w 0x1fc40c480d68437 0x1be44e7896d1b66 0x86c3ea85d50f12 0x284419888104ae) (w 0x342ab803304de 0x35e5e087d48143 0x86e24f82f31bb9 0x16b419683ff1a1d)))))) (q (q (q (q (q (w 0xacc2c28313193a 0x382402481bd0aa6 0x315c5e087e10436 0x1be412b80d904de) (w 0x1dc43bf88f50f12 0x36406b85dd0f0a 0xb4c20589fe81af 0x165c32682810ba2)) (q (w 0x31244208c0f035e 0x154c15985850626 0x86c3f48c2f037a 0x175441a877f11ea) (w 0x35c419883f0006 0xcc00b826f0a32 0x28406c800d0aae 0x44c5ba87cc81af))) (q (q (w 0x49410d8e08835f 0x23d45b687d70fc2 0x36400185dd0efe 0x86c59887d48437) (w 0x36406b8113035e 0xcc00685570142 0x3fc082801a8143 0x21fc5d5825881af)) (q (w 0x6bc0e580d0835f 0x229c019826f008e 0x342aa80a10aae 0xacc499874c808f) (w 0x6840cf801b037a 0x155c009826f0312 0x189a068c00d0aaa 0x34414c82df0396)))) (q (q (q (w 0xcc43f826f008e 0x342aa80a10aae 0x6be5158976808f 0x189c4c785991152) (w 0xa6415382df0aa6 0x4c13785191326 0xcc43f8257002e 0x155c41e87df0102)) (q (w 0x44c00685550142 0x6242a341cb808e 0x95c02381130396 0x155c41e87df0102) (w 0x11e00685550142 0x2bc2b8803f0a59 0x5d402d80610b5a 0x1fec2a980d70b0a))) (q (q (w 0x1f040d283fd0312 0x295c2ef8db312da 0x1c343b886f715a6 0x4c434f86a10cce) (w 0x20412b85190226 0x8d2030c0d9107a 0x364030813504de 0x229c3ef8081008e)) (q (w 0x155c2aa80a1107a 0x11e0198017001a 0x364030c08103bd 0x155c41e826f0143) (w 0x72e00685550fbe 0xa642e8841f01a1 0x8ec12083010c0a 0x222c13785190396))))) (q (q (q (q (w 0x11c019887f01c6 0x154a068c00d0aaa 0x1a7c2cb86671cd2 0x12a40d781331152) (w 0x44c09181250036 0x222c040818301a2 0x20f407182570fbe 0x1554137851910fe)) (q (w 0xcc00b800d0aae 0xa9c70940d1808e 0x241c0fd41cb8376 0xa940a3852d0afa) (w 0xa6414980d70086 0x72c2a9859b1312 0x49400d81a10952 0x4c13785190306))) (q (q (w 0x1f5a021c047002e 0x2cf20a3c7d501c6 0x1fcc12b8db30612 0x72e06c80e301d6) (w 0x72c0efcdab10ed 0x273c351826f16da 0x86e0a385dd0f12 0x8d641980e31069)) (q (w 0x155c021821b8436 0x3440238033001a 0x10c091821a8087 0x11c019800d0aae) (w 0x72c030404381a2 0x1a8c137814703be 0x8d42ee8789139e 0xc1c52482d28397)))) (q (q (q (w 0x13c427082410032 0x2a0c2e884690c0a 0x10c0e58183083e 0x155c00b803301a2) (w 0x14641378047001a 0x154c6cd82b283bf 0x60c254801b037a 0xcc06880430396)) (q (w 0x11c0068557002e 0x86e0ef851904de 0x8f631684f90c61 0x10b42d5838311f9) (w 0x36416b88330f9a 0x8f42b885210532 0x9bc2c2859b1312 0x11a420585c70026))) (q (q (w 0x1e143b8877f11ea 0x86c27084670bba 0xcc02380430396 0x3440068557002e) (w 0x90406b82dc84b3 0x2c7c2be82990546 0x262400d823d0342 0x9642a981bb037a)) (q (w 0x138423484670b8e 0x10c0e581830026 0x155c00b803301a2 0x14641378047001a) (w 0x8ea00bc21b03be 0x242c49984a9021e 0x18044598c1b0cba 0x72c0c181df002e))))))) (q (q (q (q (q (q (w 0xcc02380d10086 0x9bc00685570026 0x393c0b8400d8a32 0x19246b5862d0792) (w 0x5e2bd86010c9e 0x108c6838e4f0431 0x367c00b855306ea 0x146460f82b31266)) (q (w 0x15ec30081bd001a 0x14b41e488628067 0x24cc6cf823d1c9e 0x18040068519064a) (w 0x15044c040438af6 0x11e2bd85190a52 0x2b1a068c6010479 0x11c0688e4f0426))) (q (q (w 0x15ec00685190086 0x5c15e82b08087 0x10c66f8a790aa6 0x3428c803304ea) (w 0x11ca00bc015037a 0x19c0928a791972 0x540de857b002e 0x17741668788802f)) (q (w 0xf542038dcf07c2 0x12d42968189007a 0x44c09284731cb6 0x29e466f8015001a) (w 0xce0de85190a9e 0x101c04580a700d5 0x154c2cc84b507aa 0x1464296803d037a)))) (q (q (q (w 0xaca021ccdf001a 0x10a023c5d10c9a 0x6c01980151cb6 0x19ec07a8b6e8087) (w 0x22e461895c80d7 0x11cc15e894d1a29 0x6c0de8cdf14f2 0x6c0198043001a)) (q (w 0x9d415e82aa8067 0xcc2bf81fb1266 0x337c53c85530b32 0x540de800d0a32) (w 0x149a019c0130036 0x39640fd40439cb6 0x155c64485af032e 0x58428283d4814f))) (q (q (w 0x15fc08683a9013e 0x9d4499843f0296 0xaf454982b1129a 0x11cc72d84b5014e) (w 0xdd4033800d0a32 0x1fca068c1bd002a 0x21dc424888d0cf6 0x252408d86c082e3)) (q (w 0x72e41987d50f76 0x24bc3e78bd10f69 0x72e0e58831081a 0x20cc41f867b0fd1) (w 0x6240e5817083bf 0x395405688cf0692 0x13ac2938529042a 0x7ec32a857f09e6))))) (q (q (q (q (w 0x99c2e48275053a 0x44454685af008e 0x2fd42aa8bfb0846 0x146406884710cbe) (w 0x5c00a81bd001a 0x17c1ba83590026 0x6c019806300ce 0x259c62c8c28802f)) (q (w 0x229c33d87fa8067 0x2202056c87f10a2 0x34600188331982 0x34441a8da91119) (w 0x3462ee87890df2 0x211c42880031091 0x21fc071888a82e3 0xe2c03f87c08397))) (q (q (w 0x12f41ea83fd080e 0x1fec379809f12f2 0x222c12b8d4318b6 0x34443f883d114e) (w 0x18a443b409f82e2 0x149c29681210312 0xc4c499857f013e 0x3428c82b1155a)) (q (w 0xdd41ac81bd0026 0xcc15e409f80ce 0xaf2019c00d013e 0x142204fc00d145e) (w 0x14642a6864f0c92 0x26a2109c3c90782 0x197410cc0d1145a 0x34f410c421b82e2)))) (q (q (q (w 0x23410f82df0436 0x2b2046c17104ce 0x392431888c501a2 0x84c291808d0162) (w 0xc94499814b02e2 0x99c2e482750626 0x27c54982b1155a 0xf041e583c9079a)) (q (w 0x540de80130066 0x19c02f8375002e 0x34088801b00c6 0xf341e38ac88067) (w 0x432046c3d107a6 0x173c5ea84390986 0xaf42bf8c28813f 0x27c1598cbb1266))) (q (q (w 0x4c00680331cb6 0x19c00b8015037a 0x396c05340178036 0x11c1e582ce8067) (w 0x34c42ab8519014e 0x19c00b80330846 0x540de801306ea 0xf3461440178036)) (q (w 0x197c567403387a6 0x103c24a829a808f 0x1e2437c8e24813f 0x17cc5fe877d11ba) (w 0x29e3bf88c305da 0x2b625584b50501 0x31ea068c275124d 0x9544b642138206)))))) (q (q (q (q (q (w 0x2cbc6fb866a8433 0x8ee2aa8ac48437 0x16142d385351095 0x2d2470089448483) (w 0xcb212cc843109a 0x103c18b85fd1bc2 0x145c369868f0b2a 0x21340c886ad0df6)) (q (w 0x8146f5427d9086 0xe8c2d6822d04fa 0x210c426884b0a32 0x1e143b886f90efa) (w 0x1e244e78db314ae 0xd341a5834904ae 0x26dc1c583ff0712 0x9f604085dd0f0e))) (q (q (w 0x376c13fc3131289 0x16b442a858509c6 0x1574297857115da 0xe241a4827d0a62) (w 0x7042e9842502e2 0x1dc43c389b70102 0x62452b81a50f0a 0x17743c489cf1b66)) (q (w 0xdf4120427d84ae 0x962120c5ad0b6a 0x36cc13e8241040e 0x273c4db877114ae) (w 0x1e243c387850d46 0x70412b82bd0bba 0x10c2120c7cf0ba6 0x7840d6425997e6)))) (q (q (q (w 0x1b44115894484fb 0x168c6d9853d04fa 0x1e244e7884d0b52 0x36842ba877d1296) (w 0x9f62ea877f1186 0xa4e292824b19e5 0x21346d0899d04fa 0x1dfc46187890df2)) (q (w 0x19ac2ea87850ee2 0x210c19b86bd0d6a 0xa4a13ec0ef01be 0x213413e839b07fe) (w 0x1e143b887890df2 0x1dfc46188f5116a 0x37c3358e150baa 0x196213ec84301de))) (q (q (w 0xa6e2f885b718de 0xe3c1ff85790b55 0x10046c98428853b 0x387c14e89130696) (w 0x95c129824b105a 0x17ec2f985f9161a 0x23d4421884d0b72 0x176c3c287710efe)) (q (w 0x1b7214ec2d9108e 0x33f2166c56304ca 0x230c65e899f076e 0x17543c389b70efe) (w 0x112420982cc859f 0x230436a8d2117ba 0x278421642cd91ba 0x24e105809285a7))))) (q (q (q (q (w 0x1da2069c06701a5 0x198446b420b89be 0xb763308c9085af 0x23a217fc41d068d) (w 0x13a445f430188e2 0xc2e2588870860f 0x15e2191c40515f5 0xbe403543418ac2)) (q (w 0xd1628c8dfc80d7 0x3982093c27b024d 0x20403c427b84aa 0xd1e5a8852480f3) (w 0x3a0a1c1c0811bd5 0x8cc054439f8672 0x1b52119c0b7015e 0x214a1d1c6dd1c2e))) (q (q (w 0x10da1d4c7e101e2 0x2fba10ec715043a 0x4c49943cd85e2 0x44004801687a3) (w 0xe7428c8cdf1a16 0x3c00d43d38742 0x28d46b385c287c3 0x17d423b861c87f3)) (q (w 0x2c2c49a8a268813 0x317426c8688890b 0x89c0b7816b00e2 0xc744e28b6b1676) (w 0x1e2435586a3161a 0xc240b2416b8baa 0x440444227897e 0xbe447044898016)))) (q (q (q (w 0x138c32e850c85f3 0x130e2718c728953 0x144c27fc4070181 0x5d423787731766) (w 0x336418589648a2f 0x38c43c847113c6 0x12fc3308517110a 0x13c43c451782ea)) (q (w 0x1dcc191452381c6 0xc8e0ba84bf0a26 0x148c442854910f1 0x142c1fe86228a4b) (w 0x3643ec852509ba 0x105c68c843b0692 0x5d4291888510f2 0x44c48e4525897e))) (q (q (w 0x22543ec885f02d6 0x253c3b981370cc2 0x221425f84a91132 0x13fa0b5c17501c6) (w 0x15ec1ea44ff880a 0x16345b384290692 0x18f431f88b70bf2 0xec4307889110be)) (q (w 0x1df447a88dd063a 0x22542a0c5d50efe 0x1384060809d0cc2 0x13fc28585130996) (w 0x534254889902d6 0x38c4428175097e 0x2740a6854082d7 0x2afc1a085aa8a83))))))))) (q (q (q (q (q (q (q (q (w 0x22742c6824b04a6 0x89c425454387fe 0x2f6a113c0d901e2 0x15042a1847d16ce) (w 0x1a8c47a88dd0ee2 0x1e243bf877d0f0a 0x217c47d85dd1132 0x12fc307814d1122)) (q (w 0x27411383b1073a 0x1f64237889502ea 0x89e071888502d6 0xb8447e8c5d0da1) (w 0x245406b454181e2 0x212c15a826f1196 0x94c16f88370a82 0x289c59d82570496))) (q (q (w 0x2214448885f161a 0x1e2435186f901c6 0x19742a0c8990bb6 0x89c06084e10a1e) (w 0x22540ba84bf09fe 0x22140b587d908de 0x23ec2a0422781c6 0x22543ec8227074e)) (q (w 0x38c442816b08de 0x1014270850a82d7 0x198444a8525044f 0x5d425f846b0646) (w 0x145a27fc16b10f2 0x13c44a86611236 0x5ac43c84ff110a 0xb7c06c8e1882d7)))) (q (q (q (w 0x121c317889918d6 0x30426586030416 0x11c425f89e30a1a 0x2254330891b1096) (w 0x221407188790a46 0x13fe0ae82dc890f 0x1984407848705ae 0x21e4291889508e2)) (q (w 0x144a243c88501c6 0x12fc330848709fe 0x21e4291889508e2 0x225416b888501c6) (w 0x2214071852310f2 0x3044078e1c890f 0x34645518bbf09c2 0x19845e184bf1032))) (q (q (w 0x20a27fc48708de 0x30427085091746 0x18cc2e3857b0a2f 0x2f0c25f815d0e6a) (w 0x1496330848708de 0xc24425825b0919 0x132c44c871f05be 0x278c28684a90182)) (q (w 0x1efc25f80d90a4a 0x11bc3308bc302d6 0x334337448d890e 0x11bc27a88cf02be) (w 0x320c1bc80828953 0x18ac2e384a90107 0x2f0c25f83c5078e 0xf161ce846f0cc2))))) (q (q (q (q (w 0x138c0788e191131 0x12fc28487d90996 0xb7c243866108de 0x13fc43c83091096) (w 0x96c08981ae878f 0x22643ec846700fa 0xc1c27083eb0953 0x1efc1e383c50182)) (q (w 0x11bc3308bc302d6 0x145a1e2c48d090e 0x18cc2e3857b08de 0x11bc5e183c50e6a) (w 0xf1624384bf0cc2 0x32821e3c4bf18cd 0x12362e3839d1906 0xc7427ac763144d))) (q (q (w 0x123426583c705be 0x121c2f886011132 0xc1c25443c79cc6 0x30427085091746) (w 0x1efc25f8bc3078e 0x2252060c48702d6 0x197444c83c5161a 0x5ac3df80c104b6)) (q (w 0x23f407882fc8183 0x1d2c18b831b0f1e 0x96c44c8781128a 0x1f430788910cba) (w 0x1804485884a85fb 0x2c3447e889901e2 0x1f6417e807d04b6 0x304243846b10f2)))) (q (q (q (w 0x5ac3df83c5112a 0x7cc13040c1829a 0x13c419416b83da 0x8bc29e41f3907e) (w 0xc1c288422f8456 0x20e2e3808284c3 0x197c23782db09fa 0x351c0a242fd89c6)) (q (w 0x194432a82d5019a 0x2a0420e86071916 0x142418380071946 0x33632f846f09c6) (w 0x2c820a2c39d05f9 0x199c21581c90356 0x1a7c0c6834b11ea 0x290c13d8b230d36))) (q (q (w 0xf5c44f8ad1112e 0x9543f0807b0752 0x2b3c4298bb7107e 0x1f0c2f4865f08de) (w 0x1c183851102ea 0x11bc25c84af1102 0x1ee24984e30cbe 0x11bc38d891d0991)) (q (w 0x1954473865684ab 0x197c4638d03054a 0x138c03d825509c6 0xf0c288407b819a) (w 0x51403d40cd8a1a 0x51655583e880f7 0x220441f889f0c21 0x95641f8a11111a)))))) (q (q (q (q (q (w 0x20fc12a846f19fd 0x30a212ac83f0572 0x1cb40e442d5879e 0x396c652800685fb) (w 0x225c6eb8bf08787 0x9540408069001a 0x11bc446840d0fc2 0x1e7a1e2c4711102)) (q (w 0x46c2068c8711a2 0x11bc4468255112e 0xf1e23888810fc2 0x1a6c0c488f51401) (w 0x34ca20ec135171e 0x35451f8c4d091e 0x1ff416f804102c6 0x260c14481a304ce))) (q (q (w 0x62401e8217050e 0xd2424989671852 0x24a447a842d11b6 0xf1c28c81350d36) (w 0x103412a80810382 0x3c413c846f111a 0x11c444083c50fc2 0x147c63a8140807b)) (q (w 0x2b7c5d384cb034a 0x1f840408827063a 0xadc615825504ae 0x3444b858704de) (w 0x10601e80471156 0x225c02081451119 0xf4023800d1156 0x1ff43ca8af68083)))) (q (q (q (w 0x6ac7358bea8283 0xb6c44b8361162a 0x295c0d788ab0cbe 0x63446086670e1a) (w 0x34442a386990d3e 0x1f84040886f0236 0x109412a803d04ae 0x1a0a2c04110a6)) (q (w 0x2a8c1a884e109ba 0x105c41384b90602 0x44c63183c2800f 0x1ff45b880e90256) (w 0x25dc3798a13000e 0x223403d84171156 0x2040208853028a 0x95401e82570fc2))) (q (q (w 0xb7c15b8b4c800f 0x3ac6ff8069171e 0x10604087fd0282 0x30f45ae80a115ad) (w 0x1a72050c2b704de 0x22ac02080a10752 0x95412b808100f6 0x1ee3f080071102)) (q (w 0x3641d482b7024d 0x155445688968143 0x173446d841d1a9a 0x103412b886f00c2) (w 0x1a64460869b11ea 0x20409a869f0ee2 0x506510823880c3 0x225a020c2570081))))) (q (q (q (q (w 0x1820a2c2db190e 0x9540508041029a 0x220403d888d0fc2 0x197c0a24041800e) (w 0x6bc34c88ab1182 0xf412b80811a22 0x223420687e104aa 0x44c003888100f6)) (q (w 0xc45340078082 0x1bc363403d800e 0x18608d88b88083 0x10ac20784111ab9) (w 0x9bc157406f8862 0x28612d896c80f7 0x2fe20a2c11b0f6d 0x2d2470041af9692))) (q (q (w 0x162c0d4853884ab 0x1b1450981168353 0x95c19989550de6 0x1a4421898d105a) (w 0xe7c5c1428788e2 0x4cc09a80310802 0x2046d98df716fe 0x25e43628a1313a2)) (q (w 0xb6c379884b10d2 0x17b441682570666 0x11c414388550cbe 0x321a143c843084a) (w 0x25cc4b343018236 0x36cc0d2818914f2 0x2044bc86c50392 0xe7e12b89f68393)))) (q (q (q (w 0x2041cf8a131a21 0x7c416439f8f9e 0x21341438847073e 0x29cc4c6401f8f9e) (w 0x8540ba89aa850f 0x1ed41fe85291caa 0x16b464a85b30ae2 0x112210ac82d04ae)) (q (w 0x18dc1ac81a505fa 0x161411d85590a9a 0x1dbc4b687eb042a 0x14642aa81c90de6) (w 0x1a40408257003e 0x1034143882d0f9e 0x22b217ec471108e 0x197c32b84cb15d6))) (q (q (w 0x1f3c040801f0626 0x211c2068287105a 0xe7e17e884b08e2 0x230c2b789b51a41) (w 0x25841f482150eda 0x21342f9831b062e 0x211c143801f1086 0xbf4425806908e2)) (q (w 0x36cc4ec89d08787 0x1dd43b789cf12f2 0x21542c2839e878b 0x212c1e283c3042a) (w 0xa1c416825705fa 0x20c420e42158f9e 0x1f3c0408257042a 0x211c2068287105a))))))) (q (q (q (q (q (q (w 0x2c5c6ff421588e2 0xf0e3e780691062 0xfa43f285751a41 0x213418d831712c2) (w 0xf1642580691086 0x1614265811b11e5 0xc4c32f839f0caa 0x21a442587cf003e)) (q (w 0xf1e28a85c505fa 0x25841e285730fc9 0x7c28a83c710aa 0x21a4143882d00d2) (w 0x186a1e2c2fd1096 0x1db4461856f0922 0xfa42668a890b5a 0x17cc18d831711fe))) (q (q (w 0x16b455d8774878f 0x2b6461b441d84ae 0x2341f183d4890f 0x13ac2cf80f9061e) (w 0x137c27284f309de 0x9dc13a86550656 0x10742b884870b92 0x21341e38855073e)) (q (w 0x7c189860f1086 0xf0c17e884b0102 0x95c3e78471108e 0x17840348287105a) (w 0x2361e282150bce 0x16144b0839f10a9 0x7a046c2fd011a 0x100c49540f9863a)))) (q (q (q (w 0x5d43da811b042b 0xcae2658dae85fb 0x25e421e834913a1 0x37fc42386f301b2) (w 0x1fac58b83c312da 0x19541f685c705fa 0x197c43480810656 0xc4c42580f910aa)) (q (w 0x1f3c0348257003e 0x1a60468287105a 0x1a42aa8b791aa5 0x215200fc01f011a) (w 0x11bc168406990ca 0x1a2046c01f1092 0x286a034c08d0cbe 0x20b412b80690392))) (q (q (w 0x1f3c046865f10aa 0x7c424846f131a 0x1a606c8e36803f 0x2360bf845919bd) (w 0x244a07cc12302b1 0x8841678d1d157e 0x34c47108d7f0b0a 0x17cc421884d136a)) (q (w 0x99446e877f1186 0x48442985d50efa 0x5fe00f885110aa 0x4c416380bf0d99) (w 0x1114223871707f2 0x2f7468e863b1b16 0x21341ac85530b0a 0x214c2f985311086))))) (q (q (q (q (w 0x1e24351877f0242 0x2fe28c877d11ba 0xdcc1678a9f00a9 0xc436740558102) (w 0x31e45ee85850b4e 0x1df446e88c11086 0x2040e38787136e 0x214c2ea8789139e)) (q (w 0x135c00f88510242 0x1541b180bf034a 0x9940bf882d0102 0x1e243be89cf1182) (w 0x14c4421884d0baa 0x2144001812110a6 0x18ea02ac855003e 0x1df446e831d053a))) (q (q (w 0x161400f88510bb6 0x215402a88491a62 0xb641208846817f 0x214442a80551092) (w 0x15600f80bf105a 0x2fe00f856b10a1 0x304202ac0550f9d 0x7520bfc5d516d2)) (q (w 0x248c4594265832e 0x1d4c13b82b2850f 0x317470042d19ab2 0x15d40998b3b0666) (w 0x90c15985ad0226 0x65404381d51206 0x213440382d1033a 0x211c57e85571086)))) (q (q (q (w 0x1e2435186f91792 0x1e143b88c950f6a 0x7c42887cf0baa 0x6dc02a8d310b0a) (w 0x2a3c03488fc85a3 0x754036885902ea 0x65412f809b0ea6 0xb4418983d1032e)) (q (w 0x2bf42ab84210fd6 0x1ed45e488470b2e 0x17543c28771192a 0x161400f88510f9e) (w 0x1a60db80551a62 0x26640cac45d0565 0x180449989031ca2 0x155c03488530096))) (q (q (w 0x154403851919be 0x974132404b836e 0x325413a89030f6a 0x342c2c28ac30366) (w 0x1464698855707a6 0x1e143b88171100e 0x1540db804b0bae 0x2662025c01f10a2)) (q (w 0x45a02ac1fb135a 0x273c35185311086 0x21242ec8789105a 0x7c42887cf0096) (w 0x7c120885080d3 0x20b40348bc9108e 0x32fc50b404b8096 0x340425f83d71062)))))) (q (q (q (q (q (w 0x1a63bf88f50926 0xa4a08bc73d04b1 0x1cf408b827d06fa 0x21443728843109a) (w 0xd741c54117803e 0x4646a8811707fe 0x210c09a813301de 0x14f468b81ac8367)) (q (w 0x6b62c483ff06ba 0x2c8439e81170855 0x317433886bd035a 0x2cec0d9807700e2) (w 0x1dc437287cf0482 0x23d4461894b136e 0x1e1c3c286f90d46 0x175c3c4877f0efa))) (q (q (w 0x12c4258843109a 0x35aa08bc01f10a2 0x1754271865d00d2 0x5c4403811710a6) (w 0x1a600f842510a2 0x1df446e829d1191 0x21440b8884b0bb6 0x215418e801f084a)) (q (w 0x2122034c04b00d2 0xb646478853017e 0x1a400f8851108e 0x1c47358e70817f) (w 0x26dc421838b00ee 0x86c19e41178f0e 0x2c5423b8d450e2e 0x5c41df811682e3)))) (q (q (q (w 0x1a8c421884d162a 0x1df44a588c10f12 0x7dc4248361197a 0x1e1c4db8069108e) (w 0x212c00f88510bba 0x379a08bc7cf0096 0x30846214171896e 0x1874310824b0b6e)) (q (w 0xcf426d41ad866a 0x92c12b86d70e92 0x16b4200836a8367 0x184c61081b30b6a) (w 0x2fa20d9c5b70bea 0x21d454a884901b2 0xc64421884d0daa 0x214c5b08b530d46))) (q (q (w 0x2fc42a84cb02e2 0x1be44038069108e 0x17743bf88c30f12 0x86e08b801f10a2) (w 0xd644348ae91091 0x334437f83468483 0x15cc10d89450496 0x6b43e781b30c32)) (q (w 0x23043518843109a 0x1e1c4db877d1296 0x2d845a987850ee2 0x1be4403817110a6) (w 0x17743bf88c30f12 0x45c00f88511096 0x2fc42a84cb0482 0x6b60258069108e))))) (q (q (q (q (w 0x251411182290a79 0x17743be894b045e 0x1874189829a8367 0x12e43f58b17140e) (w 0x252c08b8241035a 0x17743bf877d1186 0x5c4429804b1096 0x211c05f88550996)) (q (w 0x7c428880700d2 0x28c05e816c822f 0x30440388c5d07ae 0xd1c36a868b06f2) (w 0x4cc5c381b316c2 0x1a8c35588c316ea 0x1e243bf88530df2 0x1774089817106b2))) (q (q (w 0x11ac27184c308c2 0x213440381f7199a 0x211c025884b1086 0x45c05f885500d2) (w 0x28e00f88510f9e 0x12c425811b156d 0x113a05ec01f10a2 0x45c05e40bf8236)) (q (w 0x28e05188490f9e 0x2f62ea8ab5190d 0x1df4460840b0601 0x212c42487cf0bb2) (w 0x211c05184170096 0x7e00f885100d2 0x93a025c1b30d1d 0x376470d40698aea)))) (q (q (q (w 0x45e03b838c8147 0x32620b6c4b91ac1 0xfdc5774171874e 0x12b425d8ba4835b) (w 0x86e1dc89c283ef 0x90626f84e51749 0x1baa127c1031719 0x181c32a42599716)) (q (w 0x2ac16f8e7284bb 0x1be434680d913ca 0x175403e878911fa 0xf941d1426584b6) (w 0x25213ac8b10c76 0x9e104814f004e 0x7a04acc5310d5 0x31c400d414f801a))) (q (q (w 0x223401e888084fb 0xa7627381708527 0x40608381010035 0x36e207cc12501f1) (w 0x26f469f42d192b2 0x3c437142d9803e 0x223c001888285fb 0x1fcc00187f08603)) (q (w 0x17402d82b08657 0x2214001887880bb 0x36e41038288867b 0xc84489434785ee) (w 0x148c4424363863e 0xee62f9897a873f 0xefe4b88a450ded 0xb521e1c2e11179)))))))) (q (q (q (w 0x14645de886106aa 0x28ec00d82d58aaa 0x9240b943c58a32 0x9262c18cda82e7) (w 0x114415685e50ca9 0x26b449985cf08aa 0x155428c85af00aa 0xf4e2d78054878f)) (q (w 0x337c0b9808d0ecd 0x146415c81b7131a 0xa9c262408d8aaa 0x9dc20f8c4c82e7) (w 0x155428c8433170a 0x20cc55787ba87c7 0x108c0058bb487db 0xe74004814087f3))) (q (w 0x259c4c382170346 0x5062aa85191852 0x95c5fe81c90f2d 0x36cc2dd8d78883b) (w 0x7c1768257083a 0x83b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8120885333),(2,1148557008099885213),(3,16913473660),(6,1892533),(7,119860593524869),(9,163),(10,119860593524871),(11,77077544378092645520654468),(12,119860593524883),(13,9798992004),(15,1474612),(19,1207024627612819469),(20,1315075283132653581),(21,1148557008704356527),(25,136904701485197),(27,92370050818182),(30,138546787311701),(31,14228693133),(32,1771072099553237975047),(33,8707908162163903733966),(35,140204444418229),(37,117572500547026714999865388),(39,139102516093015),(40,876630),(41,10847946548528332202009),(42,9408857406568056324258),(46,104465953792135),(48,423386198426460180),(50,972895731106242695),(52,1657393387718156329),(53,68725181423645),(55,102762605791365006471888902),(60,124825391345890243123552265),(61,101167217819798),(65,75869282695316662652690638),(69,1878122549037973564),(70,16711999657),(73,1207024624592855044),(74,16644776003),(79,15385147559110341468186),(80,175930249289745),(81,63140865368411048873073002384753803308),(83,1697926886896156725),(86,995412629463040040),(94,544992185599803414),(95,1540282755446259737),(96,139103657238630),(97,12544200348019135275027),(98,188022327492615),(100,1153060607727722712),(102,1153043564894724256),(103,74961924175748796725362808),(104,105015374389413),(105,126458401448087),(106,117661972979867),(107,99516339626118),(112,15237379929192538488851),(113,16979255381),(121,21476384809),(124,14429642884),(125,20771337599837721755763337266649415684),(128,117108525670534),(134,98966516703367),(139,1477224662806241285),(144,139103724535895),(147,101167217688724),(158,10478165015064549236756),(159,214020291254243630300654520572190951039088255714795526),(160,628949711471127899168939868328),(161,9224371956933029240979),(162,391846155681734664),(163,139102583947288),(164,9372081034555299414190),(167,1892404),(171,113949449821436900731461640),(172,118207298977924),(181,12550807720),(182,8191327263358501232785),(184,1153061707776245979),(185,8818516562964070736039),(187,14905541226990418763829),(188,1477227411719389189),(189,11275468849),(190,26643054691),(191,66522131382289),(193,1139534965237276850),(195,69827109380190),(199,1315075283132653572),(200,1315079681447600132),(201,4686036001305194381350),(202,7933050320630641475750),(209,810742502202318980),(211,4612231004565539356692),(212,1612345298024521769),(214,15436669071),(215,6491064351630204812161234313224217),(217,66527366266927),(220,9408884439714182652111),(223,1035923583082487942),(225,196819762864198),(228,15533280033367472283673),(229,1139547059529613432),(237,1567320846287626268),(239,76170148811899393718763560),(241,102770058275970783923052564),(242,229256563875893),(243,1806001728584532012),(245,118211795656861),(247,972895731106570375),(248,14020088513048997437500),(249,6198664521646495924264),(250,1819524075560099884),(251,1139532216122589270),(252,180326282944580),(253,102266259734690),(261,140204712878296),(265,959366236432547864),(266,315265719287816200),(268,1441220602986995729),(269,1711436586065436741),(270,76171071383303461140668564),(275,8117540288163107569809),(279,1612345296145604655),(280,105016045478050),(281,62871743399174749788635270),(282,1139528367697362984),(284,9371990951566763475142),(285,136905171460222),(286,1139548160517677244),(287,572024230267830320),(288,1148540514888941654),(290,139649050722388),(292,76170886942897517291208872),(295,9298118379386046562428),(296,9335092931772841107481),(298,693278461670276506360238907417),(300,49183139729872396771885825490031886342),(302,1153061707239350462),(304,77380661294731738014671008),(305,14021056788617746849869),(306,66496823744039858984919057),(310,6087641739647932071944),(312,9445881505704490549398),(314,519972560685230347577418159904106148741164),(317,184667377609375761),(318,69823436044574056038678660),(319,12818784304),(320,981897982156013608),(323,1441292085471404080),(325,10921436354321060249608),(327,69826371051568),(328,1117012568382251128),(329,138552828133500),(333,108208269694890482143649862),(334,1153061707776221399),(349,224857241894961),(353,626467785914823264191076696196),(357,202317387923497),(358,562167574183387097222705300031698154930220),(359,572025880273592390),(360,572025880273846332),(361,25692699239116721896062996),(362,9298280536464919535749),(363,139104932765844),(364,954862087518232597),(365,140754200355032),(366,139104932765884),(378,68727597416501),(380,11363757328498918924313),(381,1711436584051908637),(382,13909259409475521249305),(383,120411020517511),(384,1144031967324389497),(385,1153060604506030237),(387,9445881502405955821775),(389,9445872504552818409685),(390,4612231000715570683924),(391,138551150149807),(401,77380587480733291763605588),(403,762659317998474124383754715140),(404,47832782675993),(405,963886878959804444),(411,14942245541958624911366),(413,262474421489161483201370275844),(414,1035945576267456614),(416,4575283464424686731308),(417,896305396087570564),(418,1121523315305201830),(419,114859316629765052390809620),(423,1459212463857246212),(427,116561924366468),(429,2576175536713327825017577018982453),(433,314468809833471633322033012780),(437,33551491928950896100589612),(438,812187196989031197201966596121),(441,544974042382540825),(443,1121523314164293758),(444,126457663250566),(445,51177813408810595619684113652467777542),(449,36573917050356722466758660),(456,1567320846287667228),(457,1657368648639635497),(460,14610298719827592052777),(461,15053020595190753755202),(463,1139537163924217958),(465,519972560624343499849060016147181894844460),(466,932334193106534532),(468,1135006070466060309),(469,1540298698364862486),(470,4686036001304657494064),(471,227057674960999),(476,69827377856565),(477,1657385141381210181),(479,382838956427026457),(481,1387155418434150425),(482,76171551129281808087818374),(483,77078208519432142608236706),(486,175930249420817),(488,17114325164),(489,77077581330138583950262434),(492,1697925782552551465),(494,202317387915312),(496,981897982155833478),(497,9224493560170014089381),(499,117657878831238),(500,69825901346903),(502,7822176171162333773892),(504,7637744768020833730696),(508,623991905836279530738748645580),(516,1711436584253612092),(526,616563961671592997599842697241),(529,981902380739747986),(537,1044962122311327879),(538,153933305790469),(539,623988277361513036796581281932),(555,77078245444445487419154622),(557,32988100501524),(559,14966907031),(572,15385147558008749203492),(573,954848893044170887),(574,1531276106215890964),(576,9371990951566763212966),(578,69827377684540),(580,11275493513),(581,38386863039906499495591956),(582,9261301474976778084557),(594,558512880086581315),(601,8080646798916378140820),(609,1148536666665402503),(610,1076479072627450006),(634,572024229194088508),(654,1040450275608510671),(665,12617949353),(675,1771072098453726347272),(687,1860056472005165118),(692,14094924830806597222462),(693,69827377963095),(695,15385147574503235821645),(720,139654017433774),(727,140203303690415),(737,1878068121400131634),(753,3657725123996970927822558941729661863342522376),(767,21476401193),(773,124259512541371),(774,1144052860663316666),(778,4612240027708249514004),(783,17614197995917986568899588593723547654),(796,1148557009912299708),(800,14094924830806597419078),(802,4612231004563861577748),(809,1153061709319626942),(818,1751936540138848260),(819,3481897),(820,1769950938648330244),(821,1787965337157812228),(822,4612100396326377136148),(823,1035946675980648595),(824,1823994134176776196),(825,1842008532686258180),(826,7748447747163028619411),(827,15385147558008749203476),(828,18858631216),(830,176478864670768),(831,8117549295912521187534),(832,1116978477548609557),(835,3318029),(838,3547409),(839,1751958533056086060),(840,1769972931565568044),(841,18135842865286575351300104),(842,3252501),(843,4685896367176086364180),(846,571983542633005064),(848,3514649),(849,3547417),(850,32038674249289998237229062),(851,3514653),(852,3547421),(853,3547423),(855,3219749),(856,3252517),(857,108209708004949294739423255),(861,3252519),(863,487302462251557303297562401978346656563206),(866,3449129),(869,270242367599198228),(872,1783483730447679532),(873,14352044320389790793794),(874,1819512527466643500),(875,1842030525603495980),(876,14499618272979467206722),(877,7707630123940456248278717190127679),(878,14942340130748496445506),(880,2213848007114865426452),(882,1711554783766814797),(884,3547445),(885,207993875794555023565875363844),(886,118761551274117),(892,3547457),(895,3252549),(896,3318085),(898,3318087),(899,115465624213971494951698470),(901,3023177),(902,3481929),(903,8120721416),(905,16980582569),(906,16913375373),(907,14610298737421724516418),(908,136901949825159),(909,1121518367436087446),(910,3318109),(913,15384967400829044949012),(914,563000536660877337),(916,140754200363189),(920,3449175),(922,1139548161389854877),(925,756685010740740136),(926,119688268305299409180672066),(933,8121065517),(936,80273342496792),(938,270242367599181832),(940,3449191),(941,3481959),(944,37480722203628425615786028),(946,1612358492500017239),(952,3481969),(953,9445719372819370082461),(955,1121514519010779269),(956,1121469982883422232),(957,1387163114612752404),(960,66527701630993),(965,1711436585126035509),(966,940899719710343969995888762940),(967,8120664112),(969,209464347951152),(975,10330559516385485201430),(976,51177427936563469212387987540404125700),(980,572025879065714773),(984,382494994779330598465299591819988266287110),(987,270238519308501000),(988,1117012568181407864),(996,186922681524277),(1001,11843372695856515293204),(1020,175930249486377),(1024,139102651064468),(1026,66526158282805),(1028,1544803399852982332),(1030,1153061709319733421),(1031,9445872495206566863053),(1032,990910129817403588),(1035,972894631594852373),(1037,972894631594336349),(1038,631425289318279795305568993495),(1039,544968543817842708),(1040,15053034108739421585474),(1042,8389361709),(1045,544961945942655001),(1048,98966516178965),(1058,9408668237791386419350),(1063,1612356293946564646),(1068,8120680508),(1070,8523817020),(1075,69827108970525),(1078,1116972980930379896),(1082,14942340133497879494722),(1086,175926021685293),(1092,1612345298024652847),(1097,14647097636781151133702),(1104,262470492037476332793191866412),(1106,210015244730415),(1110,1540287703718486098),(1111,104465954152598),(1113,140204712845502),(1116,3468379737509561810964),(1117,3468379737509561810952),(1118,11363577188362718978073),(1120,3383639),(1121,3416445),(1124,1720444884832018494),(1126,1153061708313116883),(1127,66498963579883003948712076),(1129,1441321209106374676),(1132,28412966764657727445843988),(1134,3383679),(1135,32038969473756369778688004),(1137,3800421121490753363990),(1138,1148557009912430812),(1141,7464233776523039325297986289106985),(1142,3121473),(1143,37480611536681379645898780),(1144,3121461),(1146,3416405),(1148,3121493),(1149,1148557008637190350),(1150,66522131365896),(1152,1153061709319864508),(1154,140204712886460),(1156,2287666510257906286612),(1157,1153060609606459549),(1158,126451018555440),(1159,1148555358832672879),(1160,32988100501526),(1161,262470492037476332793191841836),(1163,114859317102682050759401492),(1166,120411020517526),(1167,140204444393656),(1168,1116971880478351369),(1170,9335020892326987006098),(1171,105015844151461),(1172,3416373),(1173,360326454774513672),(1174,2793781),(1177,140200551743650),(1178,3137857),(1180,3514709),(1181,15975119085003753037832),(1182,886430358055547184898269569122),(1183,3449209),(1185,2629753),(1186,8120680496),(1189,3383655),(1190,116010826121366),(1192,15384967400829514850324),(1193,140204712829116),(1194,572025879065509936),(1195,12349366422),(1197,37783433282875301464145940),(1199,127558517137613),(1201,572025878327312444),(1202,77380587489741044532756660),(1203,136904701411492),(1204,972895731307806868),(1206,175930249445405),(1207,8377521586991541955645140290428998),(1208,21475328041),(1210,38387896242240905932324934),(1211,21475876912),(1212,3449161),(1214,1333088032106160145),(1215,140204713033950),(1217,238710573406298120),(1218,262470492258846274375257702404),(1219,1135034664614461636),(1220,1139514621721690274),(1221,959382182504931349),(1223,851279847053607069),(1225,101167217803412),(1226,187472101801992),(1227,1955571067137260986388),(1229,8781695141208057651351),(1233,8781695141208057888974),(1234,1711437685778513980),(1235,1153058409375523029),(1236,279256165802983444),(1238,1148555905367113890),(1239,563017030878871612),(1240,563017030878797872),(1241,4686035991410394767380),(1242,208915598884909),(1243,3514697),(1244,14020088513050339409969),(1245,7896161312438718464053),(1247,114860497212360430753120276),(1248,153941761531924),(1250,8120680465),(1251,1531305793096949828),(1252,103366442524836),(1254,77380661434328480975593634),(1255,3547433),(1256,12101528030948404568089),(1257,1711498158918287452),(1258,101167217877149),(1259,136901345706132),(1261,2150190453584585897409895756611588),(1262,54407860551667615931891737),(1265,1153042465383112864),(1266,21475328017),(1267,1044959372122628260),(1268,810733704968315012),(1269,136901815607429),(1270,828761849185280148),(1271,11363577184513824161817),(1272,101165136601139),(1273,8043721780620946448424),(1274,136901815607460),(1276,92368640614409),(1277,136901949825174),(1278,8523669591),(1281,140204444541135),(1282,3023169),(1283,68727597416477),(1284,153934379556884),(1286,3394583760612538630164),(1287,115461677083684206663426110),(1289,3449113),(1292,279249566853939220),(1294,1153061709319880894),(1295,153937466564628),(1296,117661570228358),(1298,122060220833942),(1299,21475876924),(1300,1044959372659425413),(1304,62870636653085369849487502),(1305,15790975927630359339028),(1307,175928236277783),(1308,762637562979131893020652642354),(1312,1711436586065240109),(1313,153933305774097),(1315,175925887311889),(1316,1153060606586691772),(1317,828761849185075333),(1318,1724939137335410775),(1319,216195324652494868),(1320,28186214448),(1322,4612235505416387600413),(1323,1333091880732508185),(1324,122115601665565293843791916),(1325,1540300898461999129),(1326,1612349146651058246),(1327,15237506057473788264470),(1328,12544348967910376710164),(1329,12544348967910376710169),(1330,140754200223928),(1331,180324604715016),(1332,38388006850642804537008153),(1334,12544348966810663755796),(1335,77380661294714143345311906),(1336,1044959372592316565),(1339,127558852591782),(1340,136904701427878),(1343,1387137825576951828),(1344,120411020517574),(1345,118761685827731),(1346,1117010915222388856),(1347,544964693916327958),(1348,37782953658532082238308398),(1349,2941257),(1350,140754200355000),(1351,121509860581523),(1352,38388006841633956014825497),(1355,139654017376430),(1356,563009333223718953),(1357,1612345297018077222),(1360,130857454854319),(1361,9187478468785342161058),(1362,1819630178432172085),(1363,13577267552997079326759),(1364,1612356293946564678),(1366,136904701575352),(1367,59378191638545),(1368,563017031751532604),(1369,572025880273715260),(1371,544992186069606422),(1373,238050106089480),(1374,1040450275608535175),(1375,210015244632123),(1376,1035944471051493460),(1381,1044959369370869893),(1382,180324470693905),(1383,140754200232117),(1386,1873557925038669862),(1389,1139529467276009619),(1390,101167217893526),(1391,572017632124321840),(1392,756683910355820564),(1393,76473819184912146277613718),(1395,108207052182773762571952211),(1396,122060220833990),(1398,1657394489109307440),(1400,175930383761456),(1401,9445881522748464136354),(1402,66497856797758229383905413),(1404,4685936913318104317974),(1407,116558702747783),(1408,1540278906014343187),(1409,38387453520385336395939878),(1410,1139529467276443796),(1411,9445872504552617058492),(1412,1720444885033402430),(1413,210015244755031),(1414,8523817008),(1415,69827377684528),(1416,9372081020809457844379),(1418,1540287703248216083),(1422,1445681871416770596),(1425,3394583752915957219336),(1426,1153061709319749822),(1427,10330604569975421575193),(1428,693309292636407484270724194324),(1429,64079746868077093224218708),(1430,1130522268155822230),(1431,1261030437598470149),(1433,69827109249049),(1434,3023129),(1435,1531274456948449300),(1436,544961945942654984),(1437,153937332346899),(1439,175926021693485),(1440,756690505009790997),(1441,116010825990183),(1442,13577848597621748121680),(1443,196821105041475),(1444,14647975849154721423385),(1447,208924121587772),(1449,208915598639163),(1450,1720444884831576111),(1452,65894242622850078675615876),(1453,103366241058964),(1454,1135025313731870844),(1456,1711543788650594349),(1457,1612345298024325127),(1458,1261054627659587589),(1459,307041169708493860410606764060),(1461,66522131382280),(1462,83021248274452),(1465,210015244501051),(1466,66522131382292),(1467,990910129816895621),(1468,140204444549336),(1469,21476384830),(1471,1477224662940590105),(1472,175930383761467),(1475,21475860539),(1477,1333088032240345093),(1479,1771072098453726330888),(1481,66525822746632),(1482,21475229743),(1483,1720444884026376251),(1484,9335034403677772824780),(1485,1612349146651181143),(1486,631424986680919950936589779111),(1487,175930384293947),(1488,1387176309222187044),(1489,1035947775090065607),(1490,981902380337037398),(1492,1148548762098712766),(1494,74961592143371466978656376),(1496,279256163923705876),(1497,9445705861470195286161),(1498,9298203972522206658692),(1500,14093884498194371297303),(1501,1873554076412198950),(1503,1121517267924459668),(1504,66523205148692),(1505,1153060607526371543),(1506,860279341270245384),(1507,1896029188494884872),(1509,10330933365181262250004),(1510,959366236432547868),(1511,7859209291242790887558),(1512,38484584857617),(1513,131407076245695),(1516,999917878962077831),(1518,1720444885033402462),(1519,66498484090639526938181777),(1521,69826371108912),(1523,12544348966810663755801),(1525,12102523324816919953412),(1526,22012362819),(1531,563016480049487932),(1533,9408961004756541432034),(1534,1711436586065690677),(1535,131407076188294),(1536,77077507502626044578029774),(1539,101166210342935),(1540,69827377815600),(1541,140204444418232),(1544,153933305790481),(1545,67103352950414751847989380),(1546,118761551667348),(1547,1153060609606516909),(1548,9408965508355497230498),(1549,140204712976591),(1550,69521204589670402033369222),(1552,196819494387791),(1553,1720444883556876350),(1554,463918596079427604),(1556,136905037242564),(1557,959367887847833733),(1558,972895731307823254),(1559,6678478045741919027240),(1560,7859128219301800099880),(1561,136904701427847),(1562,1540287703718486038),(1564,1720444882952806479),(1565,9150539893505767669785),(1566,828761849185149061),(1567,1153060608667197628),(1568,180324604780561),(1569,4612240021110173220910),(1571,972895731307823239),(1572,572025880273862718),(1574,137454457340082),(1575,990910679573217413),(1576,1261037034668236822),(1578,860291444757594268),(1579,8120721449),(1581,1441220604396478512),(1582,1787965337627672585),(1583,1819630179841818677),(1584,4686036001304657494057),(1585,972895731106570390),(1586,1324083581899038729),(1587,1153060607593390268),(1588,83021248274440),(1589,1139547609218302100),(1593,999917878962176135),(1594,75263823593770421912248452),(1596,1540282755445891091),(1598,9445881521098660233422),(1599,1387137825643929620),(1600,139105066508434),(1601,1130525566757953671),(1602,572025880273805374),(1603,1540287703248683030),(1606,118209849376915),(1609,139102651064453),(1610,24696963089),(1611,138554371571901),(1613,2695489),(1614,202317522141225),(1615,66526292156436),(1616,69521425955105635693084806),(1619,8560239617486827618436),(1620,175926021627933),(1621,175926021685289),(1622,1711436585126060123),(1624,121509860630685),(1625,4464503915840610148361),(1626,122060220833815),(1627,140204713017564),(1629,7342632901535245418628),(1633,96725430024618897746141209),(1634,2150158270771006118243477641109550),(1635,32040297616812779986280454),(1636,963856087936049173),(1637,12148088980),(1638,140202162692246),(1639,69827377725500),(1642,139654017433777),(1643,1148554259388268664),(1644,140754200363221),(1645,8707908162161353261224),(1646,108209708004949294739423238),(1648,14021002745424701399110),(1649,1121513417351659677),(1650,950360688592978068),(1651,64381498707634834069553192),(1652,119860593524760),(1656,269902968529932455462302138396),(1657,1657381293090275375),(1659,16040902799),(1661,9482775003198496850098),(1663,136903694680233),(1665,140204444410040),(1666,140204444549304),(1668,14094753694022032130095),(1670,139104932921557),(1672,153937466564616),(1673,1720444885033345118),(1674,1148536116573946006),(1675,202315508604967),(1676,139102651064516),(1677,1711436586065559597),(1678,1720444884026613847),(1679,188022595969049),(1680,2576128491667288936085707345477676),(1681,126033652911562739270451205),(1682,32040334654437557770166290),(1683,1022438075987951764),(1684,572004986129686536),(1685,1612345298024448007),(1686,11807069267783719944254),(1687,3136225748696426758169),(1688,15973802153),(1690,140204713033943),(1691,139104932782264),(1692,54500497985452321573822414011513323526),(1693,122060287959187),(1694,1153060608667254963),(1696,954848886466486293),(1697,562997787881807901),(1698,262471399174598936929398964252),(1700,1697926886695206991),(1701,572025877991931929),(1702,111225750624969260362235932),(1703,103915929854108),(1704,1787965337627713540),(1706,14647259766365857431570),(1707,756690507694317608),(1710,32039855016569794759639046),(1711,1540300897388216345),(1712,8191345279406278156433),(1713,68727597301805),(1714,117661570228361),(1716,1720444885033345086),(1717,9445881522747390787746),(1718,93098061454750995682852868),(1720,113262516625542),(1721,202318663221295),(1722,4612172453919945277469),(1723,1477237308465479748),(1726,116561924366485),(1728,21476401212),(1729,59485184138905807599756631675460984836),(1732,1711436585125765173),(1733,1697925787183595597),(1734,1121515618052923526),(1735,162730472669201),(1736,8191327264456402321558),(1738,563016480049553468),(1739,139104932765880),(1740,1842030525804879918),(1744,1711436585126027349),(1745,68727597301789),(1746,68727597342768),(1747,9445881502405486043296),(1748,1441220604396478505),(1750,2576135922632292076293463875248172),(1753,1333091880732491801),(1754,138001461330070),(1755,175930383654953),(1756,1711437685778645052),(1757,1860043276791988246),(1758,1445712111073902614),(1759,14647178704324095262724),(1760,1531274456545263635),(1761,9408915964910768808070),(1762,517249969098023311461261407400700556984364),(1763,15384967400829514850329),(1764,572025879065493552),(1765,8523817001),(1766,6267579042081335271672296522612780),(1768,14647106646730057334788),(1769,89471357796387604540751878),(1770,954846144130785364),(1772,208915598770235),(1775,1261055727171215380),(1777,32038969473756370248589316),(1778,66526292287513),(1779,1148557008100360354),(1780,1387141674538803220),(1782,1657385140105904173),(1783,202324166713454),(1784,202317387923473),(1785,213862125658156),(1786,208915598762037),(1787,1261055727171215367),(1792,217710416355372),(1794,1747420847360221188),(1795,1333091880732368901),(1796,815233455163146264),(1797,1720444882952626235),(1798,1387137825308483604),(1799,56494705102120269701302147541570387988),(1800,1720444882952634415),(1804,572008833749524500),(1805,2535563671855448907461402672087084),(1811,1000371018179327176932072439861),(1812,309517049565681167479609925657),(1813,702630267588354072),(1814,1873557925038669911),(1816,15053020595190955098178),(1817,93098061247583763556368388),(1818,210015244574814),(1820,139103052660764),(1821,4464503908145035452441),(1822,732949363068038787095003955209),(1823,1044962119089774742),(1824,1612349146650951731),(1825,9445881522748531531966),(1826,1333122117772058631),(1827,136904700387367),(1829,1950091627557322772),(1830,51682885181447),(1833,127558852419759),(1835,140204712624285),(1837,119861063303365),(1838,9445881522747927412910),(1839,62870489056614781230874760),(1841,1153060609606656157),(1844,1333157302144147481),(1847,1720444883556851799),(1848,12102523324817591599174),(1850,66524614664221),(1852,1139509668617052184),(1853,89168609670513698986409990),(1854,1657394489109307437),(1855,11990775497364351410180),(1856,1477219162093846533),(1858,46525129951315658936051423037645537286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2609013 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17cc14488f10c35 0x1a210c2ed01e2 0x17cc4d8441d883a 0x10743f18257087b) (w 0x15c44b38189000e 0x1076006801f1852 0x1f3441984211081 0x15c400f8007083a)) (q (w 0x85c0d187770312 0x10764b3800d1852 0x1086330846f1785 0x85c0d1857b001e) (w 0xdbc4b3800d1852 0x6562e78194888b 0x16bc02a893306ee 0x1464222841d0c6a))) (q (q (w 0x259c10b80130aaa 0xa9c23343779852 0xf1c16d8aad0c8e 0x14642aa854b0a9e) (w 0x11bc0b98aac878f 0x153c2a583c70472 0x30a44b3821706ee 0x5ce2aa80130a32)) (q (w 0x60c54b81e90491 0xdbc22e800f19f6 0x2ab415082a714f2 0x342aa851905b6) (w 0x11bc556899b01f2 0x155428c80f906a6 0xd4c007418382e6 0x7b4330860c8543)))) (q (q (q (w 0x107c1e585d119b6 0x396c150801b06ae 0xb6c556829f123a 0x60c0b9800d0866) (w 0x152c1b78bfb0a9a 0xa8623785190aaa 0x7a45968643152d 0x14642948cdb07c6)) (q (w 0xa9e16d800d0aaa 0x2a5a1a9c4cb17c5 0x2de4124823903d2 0x131415383cb0cc2) (w 0x60c150846f05b6 0x342aa851902e6 0xf141fc85d082e7 0x30cc14f83a70307))) (q (q (w 0x2a5c1a285a10292 0x198412481e903da 0x342aa8aad0a32 0xa22150c3cb05b6) (w 0x4d434d892905da 0x2ed2153c01f05b2 0x524619839d078a 0x7a40f68a970b42)) (q (w 0xa842948cdb008a 0x155416d85190cc2 0x16ec5fe42a1801a 0x14a41428571068b) (w 0x24e40c486e90f36 0x103421682d30e56 0x2942169c2ed01e2 0x72612b82ed0392))))) (q (q (q (q (w 0xa8616d865f0541 0xe8421183d30281 0x155428c898705aa 0x85c0d1800b0026) (w 0x68e4b3800d1852 0x60a10bc2ed0909 0xe9c12481ed0c1a 0x6f414f8a21073a)) (q (w 0xa842a6854b17f6 0xb6c55686610346 0x60e00685550a32 0x8ec0068217003d) (w 0x6f61fa8d8c8347 0x1ac3d78aaf03bd 0x141c27c83ed119e 0x99c14f80b1151a))) (q (q (w 0x14a462685710422 0x11401c81490846 0x2ed46be81ed0016 0xe9c1f783fb0492) (w 0x153c11c81bb073a 0xd2400f85550a32 0x11c40068141007e 0x336c1e58248808b)) (q (w 0x5040228a9703d2 0x68c00685550a32 0x5a022c0070306 0x440048bb50742) (w 0x14645fd8a03037a 0x9720a0c4710aaa 0x3c5da414989be 0xb640ba87ba8347)))) (q (q (q (w 0x26dc09a8acd01e2 0x2040e386c90d42 0xb4c41941bb803e 0x25c20ddc01f0376) (w 0x1f343bc8257163a 0xf040c4850f0376 0x149c29483490792 0x4c32a89ad0afe)) (q (w 0x1f1a0ddc65f08e2 0xa9a0dec7d51a86 0x14a40c481bd13f2 0x329c057815f0796) (w 0x108c00584890196 0x13cc2e880a901aa 0x6ec27784eb0c96 0xa8c0a481a30066))) (q (q (w 0x153c61981a5053e 0x11c4682865f0282 0x1145018bfb0b5e 0x5cc0c185550a32) (w 0xce006801f000e 0x1c241458e470711 0x20d40408dc70d86 0x20d40e487d6808b)) (q (w 0x5cc006801f0066 0x32040b14033800e 0xd5c25f87350016 0xbac52487f31afa) (w 0xd2401f804505be 0x9b44b3400b90ee 0x21dc07880810016 0x20d43eb825708e2)))))) (q (q (q (q (q (w 0x60c01981210cc2 0x2e006801f02e6 0x2a006c8f117f9 0x101c289400b811a) (w 0x11625f86328067 0x17042dc800d0509 0xd14142400d85da 0x1fc407187f2811b)) (q (w 0x35607c827c8197 0x50625e84af001d 0x5263f881051655 0x396a0afc2631225) (w 0x11b421c416389ba 0xbcc4884173882e 0x2d4c2b988a08307 0x37120d1c2530c42))) (q (q (w 0x1b472f41bb9482 0x640ac8b98837b 0x12ec25b800f002a 0x71e20c84b282b3) (w 0x35aa0e4c4c7119d 0x2a3c1a141df8cb6 0xbcc53441418282 0x3e0078b5883d3)) (q (w 0x1fca11dcd57107d 0x541f0424985e6 0x12f454784af04db 0x6600c826c84fb) (w 0x62019c1750065 0x5d401987731766 0xa2e2038d6084db 0x3172007c015001d)))) (q (q (q (w 0x1634544401581b6 0x35ac2bd8240853f 0xa86330881511ca 0x62151c2e11351) (w 0x349a153c4b10982 0x137c00c42d381b2 0xce019850d13c6 0x197c32a881d0cad)) (q (w 0xdaa16ac4e308de 0xb662d685b5076a 0x32216dc349122d 0x24d46b440c98cc2) (w 0xbb41a1c31d144e 0xd5e33085e8868b 0xf21bbcb791081 0x20da1dac0e314c2))) (q (q (w 0xa021e0c00b184a 0x1ecc01b8233013a 0x139426f84ef09e6 0x24cc5378c110e32) (w 0x2b3c4eb826f13da 0x364078801f056e 0x113439b86a30782 0x1034401865f0236)) (q (w 0x1f34005883706c2 0x1eac3af85688783 0xf1e056867e878b 0x5c600584df02e1) (w 0xa9e1538e5b02e5 0xf262de8c2100dd 0x2dda1aac35512d1 0xc41a43cb820e))))) (q (q (q (q (w 0xf866a88c5087a7 0x7ca1f1c10719cd 0x71c4f941f38006 0x7ae0f5801e838f) (w 0xbb4084c109003d 0x20da1f6c60f0476 0x210433185870016 0x1076176866c87f3)) (q (w 0x3002211c9fb003d 0x7a21cc3a709ce 0x27ac00f427384e6 0x163c5aa85b2888b) (w 0x227c027887a888f 0x11461038aec889f 0x2e8222ac0e911a5 0x1d2c19a8bfd03fe))) (q (q (w 0x10041c641ff85d2 0x1e744df421b8436 0x59c097445d8e56 0x54c35186f9065e) (w 0x552243c2f30d52 0x122624f845d0d52 0x7a182c305003d 0x22bc00f4297852e)) (q (w 0xa5614a801e891f 0x7a15bc2b7003d 0x9e408842998532 0x416082801e8223) (w 0x7a07fc0ff003d 0xa3400f41038206 0x42e085801e851b 0x7a0ccc199003d)))) (q (q (q (w 0x9bc00f42b5856a 0x66e0cd801e84df 0x7a0cfc19f003d 0x9e415e41a18342) (w 0xc26184801e857b 0x7a248c9c9003d 0x9e44ee44a993ea 0x12ce4c7801e8963)) (q (w 0x7a260c9d7003d 0x262400f44c78e52 0x13ce4e6801e89df 0x7a27ecadd003d) (w 0x2d6c00f44ff9496 0x145e618801e8a27 0x7a28fcbcd003d 0x1c6400f45239216))) (q (q (w 0x14f6617801e8a4b 0x7a2a0c9d5003d 0x9e41874543987a 0x152633a801e861f) (w 0x7a2a9cccb003d 0x338c00f45559326 0x15a65e7801e8ab3 0x7a2b6c2791a9d)) (q (w 0x9e4418457795c6 0x160e704801e8af3 0x942299c533003d 0x9e462a425184f2) (w 0x166e13c8e788b2b 0x7a2cfc27912c9 0x9e409045a1959e 0x169e13c89e88243))))))) (q (q (q (q (q (q (w 0x10da2efc2791249 0x11c00f443784f2 0xea613c83a8808f 0x7a093c127003d) (w 0x35c00f42138426 0x43613c810c81af 0x8722f0cc2b003d 0x1ec00f421d84f2)) (q (w 0x179e672801e80f7 0x7a127c24f003d 0x9e4161401f8292 0x10b42e089ee8293) (w 0x96012802304f3 0xb0e43f800b10f1 0xd8e26c84d106c5 0x1dfc07b8d230511))) (q (q (w 0x6ea2f6c7890dd2 0x1dfc4618da11a92 0x62c14441bb8be6 0xb045aa8cc48bfb) (w 0xb446a485ad195a 0x1e143b8877f1186 0x1df446e8bdd1892 0x18162f985d71b16)) (q (w 0x17142e58b9d0aa1 0xdbc27481b90b2e 0xb0c07188848373 0x181e3e989708aa3) (w 0x183623584170cfd 0x2c140638c731825 0x333427184171926 0xbcc30e461188d6)))) (q (q (q (w 0x24a4461808c8c47 0x4ac0708c5c811b 0x287c4458ccd0226 0x1a6c00682531c02) (w 0x234378832f12da 0x21ac36f856701d2 0xbac17c85f31152 0x17642dd8d7510fe)) (q (w 0xbac074808d0efe 0x38670c88a8801b 0x396a01ec0e30079 0x11ac68c8c63123a) (w 0x138c1304567882e 0x1b643a284da84c3 0x189619587fa89b7 0x11a2313c9fd1151))) (q (q (w 0x78a232c46509e2 0x181a0f1c92911ea 0x3024447462981b2 0x1fcc022888c8c6f) (w 0x11616f82eb05da 0xa5231ec1890f19 0x6a43d0464384de 0xa140c5818d0b7e)) (q (w 0x91c67946478512 0x59e0b3812a848f 0x3e20d8419001d 0x106e28d8c970a25) (w 0x146e0c4811b0a8d 0x3ca324c1030035 0x168c554464b8dee 0x20da326c6210c3a))))) (q (q (q (q (w 0x13646a2464f829e 0x31443f4466389a2 0x145c39d8113020e 0x41e6238a83185a) (w 0x15a41f188670fd1 0xd64320883706ea 0x1a8c2358803020e 0x1df446e894b0f12)) (q (w 0x4ba083c7cd0bba 0x1a8c08384cb196a 0x3643e685dd0f12 0x21044e08ccc820f) (w 0x1e2435180d9020e 0x10ec083c7cd0bba 0x19b62358417015a 0x25b430e85f50345))) (q (q (w 0x20fc41788390476 0x10ec24984b90fd2 0x230c3c486f9160a 0x19b41eb85dd0efe) (w 0x41e083841708d6 0x327c68880151c01 0x1a8c417883904a6 0x1be43e6832f12da)) (q (w 0x20d40f985d90f12 0x13c3f4823b020e 0x193a00ac107106a 0x1b543388b1501ba) (w 0x10d4038822504a6 0x46c5c3878f065e 0x20bc41c8c9f1a22 0x1e2435186f90f9a)))) (q (q (q (w 0x7cc2ec877d1182 0x20da0d1c107106a 0x1c4375814f162a 0x327c688811b086a) (w 0x23043c486a3105e 0x68c17685d90efa 0x1f342128015029a 0x56083883503e6)) (q (w 0x19ba083c19f0531 0xf8c28b873b0b4e 0x105c0058c6b1926 0x68e00a883d08da) (w 0x105c21081ef078d 0x68c00a883d08da 0x333415282d48347 0x11b442083771816))) (q (q (w 0x20da0f7c015107a 0x7bc41f800b0686 0x200c55184b90476 0x68e0d18015107a) (w 0x68c27084dd078d 0x5441e846d082e 0x37343ce8a408347 0xe2a0f7c5f30dd2)) (q (w 0xd8462041f39936 0x20dc05086f312f2 0x20d400a883d0016 0x24aa1bbc7b30346) (w 0xa04202836113f2 0x32428483fd101e 0x11c400588370cc2 0x20d408d8015107a)))))) (q (q (q (q (q (w 0x27e410a40c98346 0x11c42042158f66 0x1fa411d88e30686 0x20dc1b0821502ea) (w 0x5441e84710016 0x20fc0d188350236 0x3263e680c9008f 0xfb411d8407038d)) (q (w 0x11c4147832f02f6 0x2c2c3d586f9063a 0x20f441f81a3106a 0x197c1fc8841002a) (w 0x324285850d0cc2 0x32600a883d08e2 0x2b4288840506ed 0x21043e6865f08e2))) (q (q (w 0x68c41a823b090a 0x5441e84b90fd2 0x71e06484b7107e 0x12dc0e380470f99) (w 0x36416b40478192 0x11c265811b1172 0x20f4005883706c2 0x1f340d18835002a)) (q (w 0x344c2c38a4c8193 0x68c41a800b106e 0x32441f80470996 0x3264208015107a) (w 0xd8406c80610f99 0x137c0568e5b0882 0x2c41b80c909ca 0x11c26581a3106a)))) (q (q (q (w 0x5600a883d08e2 0xb7c17682b70c85 0x24fc2ea883d0686 0x4fa023cd130f4a) (w 0x25dc59d8135013e 0x2740b08137063a 0x1ecc11382ff0502 0x1241f48c95106a)) (q (w 0x20e402380d901ae 0x1a8c37c8587105e 0x1e9c3b887ab0d56 0x17cc3d188c3136a) (w 0xbb43e682f305ca 0x183c1a182df0476 0x11e00a88331a26 0x1860ba817b12ed))) (q (q (w 0x11c23783e91069 0x20f41a1823b00c2 0x1eac37c860f0baa 0x11e68987a5127e) (w 0x192030c8dd1c69 0x36d415681bf0bca 0x18c431985c70b92 0x92c2b8832d05be)) (q (w 0x196110831b1ae6 0x27bc71980310859 0x16fc36886b101e2 0x24f43e680ad8b7a) (w 0x20cc01e88351072 0x20f2064c423002a 0x4fe41a818708de 0x4fc06482e11701))))) (q (q (q (q (w 0x161c298842300ca 0x1be441a8187107a 0x1e8c47a87ab0dd2 0x1e9c3b887a50eb2) (w 0x20cc01e883f1c6a 0x4aa032c047002a 0x3c435d8b0318ca 0xb1422286d1015a)) (q (w 0x289c125816f05be 0x3e43e6831d12ee 0x20f42c388390226 0x20cc01e8835030e) (w 0x1aac35186f9002a 0x1e8c47a87ab0dd2 0x15c35240c99c6a 0x5be58185370257))) (q (q (w 0x20fc05686610b41 0x1eac3748187107a 0x5bc09f87a311ea 0x161c71a87a50eb2) (w 0x54419803d1072 0x67c25440ad8f9a 0xadc27e84ef03f6 0x200c15f87cd0786)) (q (w 0x61c41e80151066 0x2b41258332827f 0x3240328313027e 0x38d43d586e90df2) (w 0x2bc2023c047107e 0x11c12985ad0412 0x1dc43d586f90b0e 0x35aa023ce350f4e)))) (q (q (q (w 0x200c11a865d09c6 0x12341404065802a 0xa74284830718fa 0x188a056c4e308de) (w 0x100c0ab40c9893e 0x1fa40ba87b313f2 0x15744af850f0192 0x17c43bf88c30f9a)) (q (w 0x31f42eb85c50b8e 0x544198065107e 0xe74056883d09c6 0x8ec5a0830c827f) (w 0x14c409f416f8fd2 0x540b78832827f 0x9943d9416f907e 0xff418384050a0a))) (q (q (w 0xf346f18c10830f 0x2b843d980ef138a 0x20e40c3850f02ea 0x1a8c37c84e3105e) (w 0x5441985d70f12 0xa74140816f0f9a 0x14c4056883d027e 0x2aa09fc065107e)) (q (w 0x27e42018781004e 0x175c3c4868d15c2 0x37cc34180278f66 0x5ec4e283cd13ca) (w 0x1be441c828b0f66 0x20f43e685d70f12 0x61e20182648157 0x23f448983810365)))))))) (q (q (q (q (q (q (q (w 0x59409b80d9013e 0xb7c17882e502c2 0x188204fc5d70efe 0x92c12985a90146) (w 0x1e2437c809f066a 0xffc2eb877f1186 0x244c70d8d94813f 0x20bc41c809e8147)) (q (w 0x61c3d9809d0762 0x54419883f02de 0x2104032865f107a 0x7b40de409f808e) (w 0x36407f814b11fa 0xb7c176816102ca 0x19642e38156826f 0x2cc05b8cf700da))) (q (q (w 0xcd442c82430626 0x27c09b87890df2 0x140c0c387b3013a 0xe843e680ab0a0e) (w 0x20fc2eb816f09c6 0x19409f865f107a 0x27e29880471082 0xcb429483131751)) (q (w 0x33dc121820d0422 0x2ae05780b71cbe 0x14ac297821d0835 0x22401b8039006a) (w 0x2ed42e584648073 0xe4004805b00be 0x5ac49384568073 0x6b429b80b50b0a)))) (q (q (q (w 0x119202dc53106b2 0x172c28a805b01f2 0x1c544c3852f0b8a 0x2ac01fc03f012e) (w 0x138c285855d0072 0x1ecc0ba877d1296 0x1e2437c816f13ca 0x197c41e80150bae)) (q (w 0x16e2988065027e 0x140c20284390501 0x27943d9805b0113 0x14c42eb87890df2) (w 0x16e09f865f107a 0x175c3be894b007d 0x2240ba883d002a 0xfe32f85310aba))) (q (q (w 0x8341088d7d0a5d 0xfc05b8e5f02ca 0x224285855d0072 0x540b784e302ea) (w 0x14c409f865f107a 0xe6032805b05be 0x3254341858b0d1d 0x1e143b88839004e)) (q (w 0x9e3d9817b0bae 0x16c17882e50072 0x4fc32f883d107e 0x27c3e6803980ca) (w 0x290a01fc0471082 0xb6c6e3405b81e2 0x22646182ed01e2 0x1f345f383c10fd1))))) (q (q (q (q (w 0xd84224872f11ea 0x20d42068003107a 0x2104032883f007e 0xfe00a8833008e) (w 0x63c3568df310b1 0x3c430a8289136a 0x53c17685ed0962 0x1f3441c8065107e)) (q (w 0x1dfc46187890dd2 0x20f400a88330baa 0x22f405140478016 0x185c59b829e813f) (w 0x16340dd809f1c16 0x2f7437283470b1e 0x230c47a87890dd2 0x17543be88dd0efe))) (q (q (w 0x317447e409f81e2 0x103c2fc85c304d6 0x10aa055c0f10efe 0x2ac48984a71872) (w 0x1dfc47a86d102fa 0x296438e82eb01e2 0x1df446e8b7305d2 0x4de18d8e108157)) (q (w 0xe3c1a5840106d9 0xba452c87050156 0x2dcc3c389b70006 0x38643be88dd026e) (w 0x20e40a780f1013e 0x20cc2ea87cd105e 0x20dc005883d002a 0xfc41b80471082)))) (q (q (q (w 0x27e258814e807f 0xb3c302858f0375 0x182c14040ab8baa 0x200c2be857b03f6) (w 0xffc2d541378a32 0x2ac26d83e5027f 0x4dc41f8da10dca 0x230c3b8814f1542)) (q (w 0x17543bf878511ea 0x110c01f882f1072 0x54419800b107a 0x14642a5836f06b2) (w 0x23d413c40ab8ae2 0x3c43c4877f0dd2 0x6240a787cd0baa 0x2ac29385290692))) (q (q (w 0x54419800b107a 0x2c9c3e640ab8a32 0x11e02388408297 0x31243c486a30295) (w 0x20f401f80470bb2 0x161400a88330016 0x381417e414b8156 0x23bc53f801d0da6)) (q (w 0x16b40a483db0802 0x20e42b8857b0b56 0x1e24374883f105e 0x3c423e87850ee2) (w 0x20cc2ec877f11ea 0x62413c4157802a 0x3c429385290692 0x741f0871682c3)))))) (q (q (q (q (q (w 0x16ac0a483db0802 0x5842b8857b02ae 0x20bc41c80f108fa 0x1e2437486a3107e) (w 0x1e143b8877f11ea 0x1f3400a88330bb2 0x20f428c803f0296 0x53c05585850016)) (q (w 0x119c2a28d908157 0x1a3c11081368293 0xba417086ad047a 0xa14719883f05be) (w 0x99c2e4801d014e 0xac4157873b0626 0xdd41b78545191a 0x53c3c486e91072))) (q (q (w 0x39d426c8b66826f 0x10ac189834b014e 0x173c20582ad085a 0x20e40a4813708d2) (w 0x1f34078847d105e 0xfc0a784cb008e 0x2ac2ee877f11ea 0x54419800b107a)) (q (w 0x1f3415e80f116da 0x2c41e80151066 0x8245134047829e 0x2ae2ea87890df2) (w 0xe1401084111b7d 0x10042188429071a 0x1b5c1a088210696 0x20e454480ab0da2)))) (q (q (q (w 0x26dc3bf88f5105e 0x5441985d50f0e 0x100473e89128043 0x20bc41c80210b56) (w 0x17543c287710b0e 0x20dc41e803f09a2 0x8601f84d9008e 0x2ae54082ff06f1)) (q (w 0x27cc284413788de 0x20fc1d886610842 0x80c2688a891226 0x32542d985ab0f66) (w 0x11bc265882f1072 0x19845bd862e8293 0x35a431d883f0be2 0x23743ba86f90b0e))) (q (q (w 0x20fa0a5c31d0ed6 0x5d4330823b0686 0x1ecc1fe850b0a12 0x13640a58c950292) (w 0xfc265802108de 0x8602388370b0e 0x5d4330823b065d 0xa020a4c50b0a12)) (q (w 0x5242038405026e 0x20f42378c950f66 0x1be449f87710baa 0x2e5c3d587a50f4e) (w 0x132c18f88370b0e 0x111c68b884e8293 0x1df446e894b0b0e 0x1d820abc7850ee2))))) (q (q (q (q (w 0x52c1258d7312aa 0x7740238837105e 0x1d843b88d7282c3 0x20f42ea8c490f0a) (w 0x161c417840102c2 0x136426881dd106e 0x11c0a480210642 0x92c2d94161807e)) (q (w 0x55c2ea883d0296 0x161c0a4802102c2 0x860238837007e 0x2e8a0a4cb3f10b1) (w 0x171c2308509091a 0x2d54111884e8297 0xf6c2ae8b4482c3 0x14543c287710ba6))) (q (q (w 0xf943be894b0a6e 0x26dc0fc834907be 0x20dc01f85d50f0e 0x197c056416b808e) (w 0x2b60108841008e 0x9c01c817517bd 0x11fc68d8b5302de 0x11f420482df01b2)) (q (w 0x23d437284db08ee 0x20e4221816b1186 0x19441f803f105e 0x17543bf80211082) (w 0x11c41b80ad107a 0x863e680151066 0x9e00a883307a6 0x283422e86f9146d)))) (q (q (q (w 0x1fa45a0823b093e 0x54419803d081a 0x20d401f83c10f9a 0x8d4013883d1066) (w 0x2102013c0150042 0x8441a802709ae 0x350c01e4021807e 0x3341308280804f)) (q (w 0x11bc005865f053a 0xfe59a8c948073 0x2ecc08987b31796 0x161c5d1828108ce) (w 0x2c41b80391082 0x11e23780cd0a22 0x19600583a7026d 0x2a443c8894b15cd))) (q (q (w 0x20fc11d85f30192 0x161c03280470cc2 0x1fa423780391082 0x2c00a8833106e) (w 0x8ec243845c8073 0xe441a8235007a 0x2d0400a88330fd2 0x124c00a88330f9a)) (q (w 0x350c2d040398042 0x20cc023c835007a 0x258a056c7e9002a 0x56418e883f0476) (w 0x2b427184e11082 0x124c24184eb09da 0x2c04140ad8042 0x31f466788408107))))))) (q (q (q (q (q (q (w 0xbcc264839d0106 0x1fa424980150c1e 0x32a2041c0650016 0x168417581e30de2) (w 0x1f3400a883301d6 0x1312066c7e9063a 0x210416a8d35054a 0x20c41f8159019a)) (q (w 0x124c0328a650bd2 0x20cc02384fb0a02 0x13ec28087e9002a 0xe601080ad0072) (w 0x20f43f482f3034d 0x124c00a88330072 0x544198b410042 0x4d4026806e808f))) (q (q (w 0x1e243bf86a311ea 0x1f345a085d916ea 0xf5c00a88331072 0x20fc25d84ad0502) (w 0x124c01c883d008e 0x68414c40398042 0x20fc04f87cc808f 0x544198493097e)) (q (w 0x167432840838042 0x2acc30e88410be2 0x27e40182df0966 0x67c1e880f904e1) (w 0x12403740ad8342 0x20cc41c80d90a7a 0x164c62440cd802a 0x11a209bc1f50daa)))) (q (q (q (w 0x1ba0b5c41f0246 0x5ac39d8049066e 0x21042f98d1b026e 0x27c28981a1015a) (w 0x20d4270882f1072 0x3344618b530006 0x20dc2ea877f11ea 0x1f34258883d0106)) (q (w 0x12f4257828107ae 0x5441984bf107e 0x4de01084f90926 0x1ae428a86b302fd) (w 0x2bc3488b110f66 0x56c5b081b3015a 0xdc39d82730a92 0xfdc04f85130342))) (q (q (w 0xd64069845306e2 0x13ec27c84f7026e 0xc41a84e11072 0x1df44a587890df2) (w 0x23d406688c316a6 0x20c41b85d50efe 0xf5c3e684b1107a 0x20fc25e84af0502)) (q (w 0xe400a8833097e 0x306201bc0210926 0x187442085f10b3a 0xb7c25983051566) (w 0x34ec39d81a10a26 0x124c3e684b11006 0x20f400a88330042 0x27e1b88bd88107))))) (q (q (q (q (w 0x230c06680370106 0x13842ea877f11ea 0xf5c41e8003106a 0x12c425e84af0502) (w 0x124c01c84bf107e 0x5441987cd0042 0x1384237809e806f 0xf046a588408107)) (q (w 0x20c41a840d013f 0x20fc25e84af0502 0x20cc3e68021097e 0x27c41f4083802a) (w 0x10343e68021097e 0xdc41a80151066 0x150c39d409f8072 0x11bc13782b71a76))) (q (q (w 0xdc041809f09c2 0x5441987cd0962 0xa0425f883f0926 0x8401c84bd095e) (w 0x864e38298802b 0x56201bc0d90531 0x30d44454039895a 0x27e26e87b88107)) (q (w 0x43c0c281810531 0x15b431740ad874a 0x390a057c6011cba 0x1f82066caf31266) (w 0x53c3ec40d38ff2 0x252c46e8706821f 0x34c400a41378b0e 0x161c053810e82b3)))) (q (q (q (w 0x43e1898c490bae 0x250c0a782ed1b01 0x92c1ff891282b7 0x1f441b585ad0b56) (w 0x14cc00a416f8fb6 0xb2c0bec2df02f7 0x126c1d986210f16 0x6066ec8da102de)) (q (w 0x30841a685bf064d 0x1ac410f82df060a 0x1eb436881970136 0x96c12588a1002a) (w 0x1f6c2d98c9d0486 0x1f440fe836b0ae2 0x14bc15a855c830b 0x174c62d819f0a82))) (q (q (w 0x56c2eb87890df2 0x43c3f187cb1266 0x109c6f441878626 0x1e2437482e516a6) (w 0x28a0d0c77f1186 0x68416f8185072a 0x65c04d821f060a 0x92c2d480150f5a)) (q (w 0x61c121825704b6 0xd240c085710ae6 0x1e2437487db0fa2 0x1df44a5877f1186) (w 0x1f642eb87850ee2 0x1f2c49981fd02b6 0x7c2051c10f0fc6 0x15c29b41818bea)))))) (q (q (q (q (q (w 0x1b442db884f1126 0x230c5a9861d0cee 0x3904141418585da 0x3dc449818f06d2) (w 0xd7407d41878d62 0x2544072838506ca 0x92c2d281850bda 0x1f6c3e882ed18b6)) (q (w 0x252c3c486f90efe 0x175c3c389b70efa 0x10ba0c2c5730faa 0xb9430b836b081e) (w 0x36400a8cab193a 0x15042598299056a 0x1f440c2826f033e 0x1e2437c81fd0f96))) (q (q (w 0x1e143b8877f11ea 0x68e2b987d50bae 0x67c25986170041 0x16a462d832d04de) (w 0x23d43c486f90346 0x56c3ec85d70efe 0x1f8c19287cb1266 0x1f540518313021e)) (q (w 0x67c01b842e8347 0x1e2c2dc82df04de 0x5bc24d86190c42 0x28c0d18dd91b42) (w 0x1dfc46188f50faa 0x1f642eb87850ee2 0x1f2c49981fd02b6 0x144a01bc10f0fc6)))) (q (q (q (w 0x1f2c0cf81090966 0xc94189803705ea 0x1f2c08787e31266 0xdc50387c6806f) (w 0x276c69540378626 0x9a4135818d0c8e 0x28e14282890b7e 0x138c15288cd08c5)) (q (w 0x43e32f846f1a06 0x43c15284c517a5 0x43e005846f1a06 0x38e44180e3111d) (w 0x56e2a68dc30a9d 0x1e243bf86e90111 0x1034176835a8113 0x31c23d80ac8347))) (q (q (w 0x18cc2bb84bf03ee 0x205426385210c5a 0x67c1378295088a 0x2b633082b70922) (w 0x13f407581130d95 0xb7c18484ef0196 0x21dc15b8257015a 0x66c00a40ad902a)) (q (w 0x25c40f186f0818f 0x240447282df0926 0x15f4066419b8cb6 0x2054150819b03ee) (w 0x1f5c0788661002a 0x1dd43518a088337 0x2c44287d715da 0x69e70680a2833f))))) (q (q (q (q (w 0x1bbc378894b1252 0x216c44381ad92e2 0x1f5c078800b110a 0x1142b8819e8377) (w 0x3c40cd888f0376 0x198400a87d704ae 0x2bb450289708337 0xa8416e888f05be)) (q (w 0x5412b800b110a 0x67e0cd8877096e 0xc4c0d285a70565 0x278c31d8a5702ba) (w 0x313c2cf88dd0d8a 0x180c37786f30b0e 0x25c444785c70be2 0x30fc472862b1a7a))) (q (q (w 0x12dc0cf8571008a 0x66c43b82d708e2 0x1f5c12b800b110a 0x2b20cdc661002a) (w 0x543eb82b71b2e 0x37c2056c7130336 0x33fc00a419b8806 0x6ee26a844a833f)) (q (w 0x28a0dec94b12dd 0x156c00a41c781b2 0x75e0eb801483bb 0xcd418b824d0dad) (w 0x7b66db8d99065e 0x2ce20f8c3b70681 0x8943d041f59c7a 0x1be4374832f08aa)))) (q (q (q (w 0x2dd43c78789009a 0x3a417585d911fa 0x120c1e78ba4809b 0x2c94329862d0c5e) (w 0xb7c124888d0c02 0x3ae075830c83ef 0x160a0fcc00b1109 0x80e06c87e1061a)) (q (w 0x1eea104c2b7123d 0x8363de87c10006 0xcaa108c40d1365 0x32a10ac7f3009e) (w 0x39c1c1421f9b2e 0x13a400c42239782 0xe840e4422589ce 0x8d62a980148393))) (q (q (w 0x113a11dc03d0949 0x147c00f423d807a 0x9062718240803f 0xf20b8c65f02e1) (w 0xe7c2a8424994c6 0x506658814084c3 0xf210fcd37043d 0x2c63e426594aa)) (q (w 0x9c62b7803c84cf 0xca0f4c1e90079 0x8a40b0403382ea 0x8a62c7829e82c3) (w 0x3422046c2ed0119 0x3bc01242798be6 0x33e00580ce804b 0xa0613789571089))))))))) (q (q (q (q (q (q (q (q (w 0x5212fc25f0029 0xae400a42838aae 0x73e0e780148517 0x52043c0870029) (w 0x66400a4085810a 0xa7615a80148333 0x520d8c1b10029 0x65c00a41b7836e)) (q (w 0x6760ce8014832f 0x520e6c1cd0029 0x74c00a41b5836a 0x7460e8801483a7) (w 0x520ecc1d90029 0x7040df401583aa 0x7560e0855c837f 0x9d20e0c1c10579))) (q (q (w 0x31c29542758ac2 0xa860db854e853f 0xa9623c898b0511 0x186c24985bb1471) (w 0x62429685710c42 0x1912152c8c3054a 0x1e3c45342b585da 0xaf60cb80148573)) (q (w 0x1ab2162ce7b0d65 0x207c71982050096 0x38ca025c5bf0ef6 0xb2e357866904d6) (w 0xb2c35c804b19b9 0x23f403b80710786 0x1ba41d4889f10de 0x176c3be894b0f12)))) (q (q (q (w 0x1ba401281788097 0x26dc3bf88f50f12 0x136470740258f0e 0x97c04380b682f3) (w 0x8c72540998132 0x176402688fd0f12 0x227c011c0e905d6 0x3704338404d90de)) (q (w 0x1a0409e42cb866e 0xbb4070413d8ff6 0x138404f42cf914e 0xb5620b8810813f) (w 0xb6e3e0892114cd 0x14ba17ac9fd1129 0xb4c5c742fd83aa 0xe740ea82570086))) (q (q (w 0x62404083510742 0xbf423884b50fbe 0x178a169c47106a2 0xd8439886c5162a) (w 0xbf64bc89d10102 0xbc417fc8750da9 0x46c0a28b871176 0x1bcc3b785ad0b16)) (q (w 0x15ec453825705fa 0x10941d882d30ae2 0x2041b0886b1136 0xb5444588950fbe) (w 0x51623884b506a2 0xb4e084851b0531 0x94c12582c91d09 0x54419a832f023a))))) (q (q (q (q (w 0x1bc43fd8b15025e 0x27446086a10d4e 0x1f0436f86e71252 0x21ac44d8bd10512) (w 0x23e04783610fbe 0x1f0416d8c9b13c9 0x3a43fd809d023b 0x62406382ed011e)) (q (w 0x4ba047c3610fbe 0x252c5098b15058a 0xd8437786f31182 0x44c14e82ac82a3) (w 0xeac4dc42c58b9a 0x1a6446188c114be 0xc4c162812f0d36 0x1240a88335065e))) (q (q (w 0xd8443581030036 0x54617980d90a2a 0x1fec0a8811b11c5 0xec5e887c1013a) (w 0x23c2968d2701b2 0x222c44a83610fbe 0x12d41a882d5028a 0x24aa01dc471114e)) (q (w 0xff414889210236 0xec65b8626811f 0x22541b0808f07aa 0xd4416a888b0fbe) (w 0xee1d08471096a 0xb1c18882f902f5 0xbfc05f408f857e 0xcbc129824b011e)))) (q (q (q (w 0x1be437488c112da 0x21ac44d879d0f22 0x229c3fd82f306c2 0x3624188817a811f) (w 0x39c20a8c8a7057e 0xffc38085ab0e16 0x54448986d506d6 0x226c4b682530496)) (q (w 0x54645387fb10d6 0x2faa09fc589027d 0x1bfc62e813501ce 0x1dc458a813f0e2e) (w 0x1bd446089791426 0x226c0a886ef0de6 0x12643fd836110d6 0x1fec179808f0c42))) (q (q (w 0xa742f3408f914e 0x2ff40638109087e 0x230468f40e78bea 0x222c3ef80e70f22) (w 0x2faa073c47105aa 0x1bfc62e81351d02 0x1dc458a813f0e2e 0x1e6435188c112f2)) (q (w 0xd843ce87910f2e 0x1c0c1ff8e7082a3 0x1c462e86730e2e 0x4240b242bf80ee) (w 0xb16310878b05be 0xafc1c583ff1a8a 0x226c21282db02ea 0xb1215fc14d10d6)))))) (q (q (q (q (q (w 0x4fc3e08d4502ea 0x21ac44d84250336 0x2c5415f419b829a 0x1dac3b788c112f2) (w 0x23c07381510336 0x1f7c435889b084a 0x229c16a888b06c2 0x15ec38a857f08e2)) (q (w 0x22541d8803b0ae2 0x12d41a88471028a 0x23e0da82aa8077 0x1f04454825b0879) (w 0x18c00880b1002e 0xe741508a2100be 0x18e14185190742 0x73466a894d00a9))) (q (q (w 0x268c51080671ca6 0x229c0db82a100c6 0x15ec38a857f033a 0x257c14f852b0ae2) (w 0x208c1ce82830086 0xe8425a82d50a32 0x10e1a884710076 0x1b141528b4314ad)) (q (w 0x1bc437981131252 0x229c17689710f6e 0x20428c81c104a2 0x10c0a782570fbe) (w 0x12d41a882d51116 0x2ca01dc4710076 0x2f2021c0b700b2 0x13c3ea40599536)))) (q (q (q (w 0x13c13040638fc2 0x18a058c4430242 0x39e001856b1666 0x51625584b519d1) (w 0x1b6a0a8c31d014d 0x32146898d8b00a2 0x23743bf88c30b0e 0x66e2f985d70efa)) (q (w 0x21f20a2c145189d 0xd2431e41c185d2 0x25e436283871b1e 0x307461641cd80fe) (w 0x14640ce8a2884a3 0x313c2d342618506 0xa8614585ee853f 0xa9665d8c470035))) (q (q (w 0xafe08587770981 0x6fa128c41704a1 0x48c64682ad046e 0x3440ec41bf84ee) (w 0x17aa068c2b1055e 0x36b41d641d983ba 0x7ba11bc9a517fa 0x31c2aa42c58b0e)) (q (w 0xb561738de8858f 0x2f4456816910b1 0x5a62ec877d1182 0xb6e0db828314ed) (w 0x74a068c0d103ad 0x38a2173c2ab0462 0x634349430d85da 0xe46b5407580ea))))) (q (q (q (q (w 0x138c2618ca08623 0x7ec0cb89e6863f 0x195c30480190b32 0x1464009865504ba) (w 0x976272801883f7 0xc862be81970a51 0x742193c199052d 0x2a92195c1b5010a)) (q (w 0x1ea196cde30ce2 0x1ee14e81b5024a 0x30840c386b11ad9 0x61e1b589130da2) (w 0xa7400984f302f5 0xaee15d839a866f 0x118202cc1a500b1 0x195c2e38c8317fe))) (q (q (w 0x37d444f43418caa 0x147318240868f 0x3452002c6010cba 0xdfc089842d0816) (w 0xea41ac88fd16ea 0x23d400287e10096 0x12e2ee877f0006 0x34d425f83ef0a1d)) (q (w 0xd46271865d11f6 0x34b2025c0130095 0x22cc06683130afa 0x4c32e860111f6) (w 0x1f8402687fc86b7 0x1be4025835b009b 0x225a025c5dd0f12 0x1e2437c804b06b6)))) (q (q (q (w 0x12fc019404b8bba 0x8c10a435d8cba 0xa4c02d820d06ba 0x12c23987d7110e) (w 0x1e2435180030ba6 0x17743bf88f50f92 0x16fc44481868047 0xb5404682850aea)) (q (w 0x12e46182ed0302 0x188409f836501f5 0x3ee52085750536 0x4fe1768315030d) (w 0x5bc2df836506f5 0x4fc0f08889045e 0x1f2402580e501f6 0x23d437282ed0302))) (q (q (w 0x16a40c240fb9186 0x92c0c38dd90342 0xdc07d8c5b0382 0x1e2437486f90dca) (w 0x1e143b8877d1296 0x6042f688f50f92 0x17743bf88c305da 0x1ab461086d281f7)) (q (w 0x126c10385bf031e 0x1c9404682850512 0x1e2437480fb01e2 0x23d43e4877d1296) (w 0x230c17681810bda 0x16ca07dc5dd0efe 0x1a3c1ff824b0b22 0x81c0c786ad0da6))))))) (q (q (q (q (q (q (w 0x3c41e1808d0512 0x23d43e487d90dca 0x4fe46182ed0302 0x61a07dc4e301f5) (w 0x12c62d81c10496 0x1f5c37280f10786 0x17b40c0813f01f6 0xc0118df505da)) (q (w 0x230c3c486e90df2 0x1e143b8877d1296 0x17743bf88f50f92 0x12e32e83368047) (w 0x317463440fb8fc2 0x94c59d8e01091e 0xa7442c878f0626 0x1e24351804b10de))) (q (q (w 0x1440be80fb0bba 0x80a07dc0230006 0xa740bd82c705be 0x29400c413f80f6) (w 0x29602180b5013a 0x61620384050031 0x36840b740a5814a 0x4fe307813e82df)) (q (w 0x61e12980771bc5 0x21643c788fd16ea 0x78603d80d68343 0x80e6f18d550da1) (w 0x2e1c077831904a6 0x2cec0d088590f1e 0x2d3c3c486a30df2 0x183c2ee877f1186)))) (q (q (q (w 0x7860f08234841b 0x3ac0f087ed0419 0x3ec011817d027e 0x1f5c42d820c81d7) (w 0x3ec075817d0006 0x360445940238046 0x374076820281d7 0x68418a831903fe)) (q (w 0x230c3c486e90df2 0x21ec07dc5d70efe 0x1be4075888110ae 0x1be419785d70f12) (w 0x3ae3ea85d70f12 0xc4c0ba89c50f75 0x22043f888b306a2 0x3ae07582ed05d6))) (q (q (w 0xa740d080d9058d 0x3ac3ea885710f6 0x8c075817d0046 0x2ff46108a8881d7) (w 0xc542dc85bd0826 0x8bc3bf88c302d2 0x17543be894b06c2 0x2ff42d28b9a827f)) (q (w 0x4fc2dc85bd18b6 0x230c3c486f902d2 0x17543be894b0efe 0x26ea0b4c881027f) (w 0x5a42e9847306ba 0x21dc42b89e50f76 0x17543c486f910f2 0x220472b87f082d3))))) (q (q (q (q (w 0x5a416f82ed05d6 0xaac089805882d3 0x9bc42c8313091e 0x1df44a58361053a) (w 0x21dc0b488790bae 0x5a40be802301d6 0xb62011c02301d6 0x16d202cc4950c2e)) (q (w 0x3ae6d083dd02be 0x14a41a485cd0041 0x15cc31040218a5e 0x57e39e81810e2e) (w 0x7420b4c6010a45 0x1520bec2a90462 0x146419083d1032a 0x6dc1418a770b5e))) (q (q (w 0x6c2818098832b 0x173c13b805508c6 0x16bc27181b70566 0x26628c82830866) (w 0x21c2858def0029 0x26407c8459033a 0x1dc464a87ad02ea 0x1f1c0fd87850282)) (q (w 0x1f8403580370baa 0x6e453b819509c6 0xa0c2a685850866 0xcb204cc519036e) (w 0x23f45ba88d300e2 0x1a8c37c80f11676 0x21bc2ea87890dd2 0xd642ea8089004a)))) (q (q (q (w 0x2640db828314ee 0x1440118013032a 0x22414940258006 0x5c23987d70416) (w 0x56c2cb80110012 0x14641418a770a9a 0x175401181b70ba6 0x8a012c0250006)) (q (w 0x960128089829e 0x266271865d0621 0x56c02f806701a1 0x6dc28c828314ee) (w 0x19e06288de80bf 0x4c058819510ed 0x8e01280230a62 0x34617680fb10b1))) (q (q (w 0x8c440885710f6 0x8e04480250faa 0x9670088930145 0x92044ce0d035d) (w 0x1ba44a58da91c8a 0x1e243be86f9139e 0x9612b83d905da 0x2220a0c27f1165)) (q (w 0x95c0a087e10752 0x1ba435186f9100a 0x14401185db0f12 0xffc64e40898006) (w 0x3ac2b98a8906d6 0x2220a0c3150632 0x201401185db004a 0xd6a012c00300a2)))))) (q (q (q (q (q (w 0x6562ee87890df2 0x1be40ca87f9112d 0x9401185dd0f12 0x32ac2b88044804b) (w 0x2c942c283130b5a 0x65632e825712fe 0x16142d68571196d 0xe432e8257143a)) (q (w 0x6be011819509ca 0x24cc65585810089 0x65412081af0626 0x11601180130cba) (w 0x95c443885b0281 0x8c19e81810006 0xa4c17683d91b52 0x1e2437c8003008a))) (q (q (w 0x1dc43bf88c311ea 0x8c01285d90f0a 0x11644987a0804b 0xffc039835f0715) (w 0x380407580451512 0x1160c08319062a 0x26dc3b88c5b0f92 0x1be437488f51186)) (q (w 0x1e1c3c283d90bda 0x95c2ee87890efe 0x7943bf414185da 0x22401185dd0282) (w 0x5062bd8cb68113 0x1be43b881950482 0xc2ee87890f0a 0x65660d80230072)))) (q (q (q (w 0x26dc3b8804518b5 0x1be437488f51186 0x1dfc3c3878507b2 0x216c2ee85ed0f12) (w 0xa4c1768257110e 0x8c0018025032a 0x2bd414c40258112 0x8144ed4045820a)) (q (w 0x2d9459d83330582 0x225c15c8a571b66 0x1a8c37c85d30fc2 0x95c2ee8789139e) (w 0x7140c480208113 0x1640b781a50ae2 0x2e1c15982df05e2 0x9bc01b86e50f1e))) (q (q (w 0x1e244e786f90fb2 0x1dc43bf88c311ea 0x5be12b85dd0f0a 0xccc0cac2f11c01) (w 0x6be12b8b4912e2 0x1e3c08282df008d 0x6bc0b7826f01f2 0x110c02882570112)) (q (w 0x1a8c37c85d303aa 0x41a082c5dd0f12 0x315c0824107860a 0x95c1438088820b) (w 0x17743c486f918ae 0x95c6d140898046 0x2240d7816f8f8e 0x1be462b844300a2))))) (q (q (q (q (w 0x8c2ee87890d46 0x5a632e81688113 0x8c0128089020a 0x2512044c025029e) (w 0x7da082c78f032a 0x6bc149865d02d2 0x25c419983130fae 0x17743c486f90d46)) (q (w 0xc12b888710b6 0x9604480250046 0x2041ff83930715 0x3e400f80468113) (w 0x26200fc26f024a 0x22ca023cd35098a 0x1fe444041698bfe 0x656012802302d2))) (q (q (w 0xc4c00f8e690565 0x9bc4b8833305be 0x273c12b896d032a 0x1be43ea81691102) (w 0x9401185dd0f12 0x24143298038803f 0x25c419982df0626 0x19742ee87890df2)) (q (w 0x8c012888104ae 0x8c12b8da502d3 0x6be54485ac832b 0x6ba0dcc0250fa9) (w 0x7140fa84d50a6a 0x19ac0c88c791602 0xc6421a86b10d76 0x273c08d8d1f020a)))) (q (q (q (w 0x1e143b8877d1182 0x95c19986a31bee 0x1be44b882e505e2 0x215c43d85db0f12) (w 0x8c00f887702d2 0x7e0ca80250372 0x358a011c0731ab9 0x21c00d4025849a)) (q (w 0x4541964073810a 0x1ba437c88d316ea 0x682042c5dd0f12 0x1dc042408785be) (w 0x1a8c5ba81350232 0x2ac2042c5dd0f12 0xdc176829b1036 0x252c07c87d90fc2))) (q (q (w 0x333420b85dd0efa 0xfd44bf835908d6 0x105c18f801f15d2 0xc9a082c01f08d6) (w 0x45607c826f053a 0x11ac26181050426 0x41600f8417199a 0x1340bf816d0f85)) (q (w 0x2a1c3f680fa809b 0x13437682ed10b2 0x230c1a3811308d6 0x41407c85dd0efe) (w 0xfd44bf83eb199a 0x11ac20b831f15d2 0x15a408a404d803e 0x11ac2618ae9009a)))))))) (q (q (q (q (q (q (w 0x4c00f8417199a 0x1dfc0458c4e809b 0xbb432c85d70be2 0x7c20b87e1006e) (w 0x333413080f88117 0x2d72026c01f009a 0x93c09382970332 0x3ee03d829d04de)) (q (w 0x95c040893b1781 0xbcc11141058f12 0x5a60098610822b 0x6c3ec851d0289) (w 0x105c2618ccd0246 0xfd4045414588d6 0x2ba40a28531063e 0x3334091801b02d2))) (q (q (w 0x7c23584170986 0x22c2b483548117 0x3334091801b15d2 0x7c23584170986) (w 0x205c098408b8026 0xd242ed87890d46 0x105c04583730102 0x3334089846b009a)) (q (w 0x13600f8ae906b2 0x81411589db198d 0x36cc1998e070582 0x2f0412b897114ae) (w 0x136271804c8117 0x8e1c280230715 0x8920a2c2690545 0x77c32d86011cc6)))) (q (q (q (w 0x5b62e4863082d3 0x1d520b4c01302d1 0x9ac1348c5d0576 0xc5415d417f8e2e) (w 0x16520c8cbb10d96 0x196c11280af0b02 0x2c47281df0c72 0x43412840af8026)) (q (w 0xa0c294410d8b4e 0x66628c8197032b 0x1f8a0d0c28b03b1 0x5a443941af82d2) (w 0x2efc627810c82d3 0x436005841708da 0xc2c15383f3188d 0x2f8a0dcc46d134e))) (q (q (w 0x19840dc41d18b0e 0x4c5518bbf0202 0x327450281ec8373 0x1eec44184031582) (w 0x11bc3308323000a 0x2c22181b910f6 0x7741ab41b98026 0xe443a181b908de)) (q (w 0x6e60a684930c1e 0x5cc55184e102c5 0x52c13341638026 0x5c42718509060e) (w 0xd1444181738cbe 0x2c0b182c308de 0x58e24981b9000e 0x16a0dcc0810d39))))) (q (q (q (q (w 0x774150403f807e 0x18bc37c80f283c3 0xff464e814b0eea 0x132c0e840f38a12) (w 0x7962c380f303a3 0x11bc12b84210016 0x24a43d041ed8cc2 0xb7c0c5818d0356)) (q (w 0x88413d8a4f0d36 0x15ec181805b0c66 0x138427180190f8a 0x4c33080f10842) (w 0x252c16f80a2831b 0x1a64317818b1252 0x16c0a5827b0d36 0x3c40c681df0f8a))) (q (q (w 0x10840058169035e 0x1984237826d04ae 0x52e009844300a2 0x11bc1ab81dd03da) (w 0x58c00584930182 0x2c00881be82d3 0xbb418e8c60831b 0x15d446e8274835f)) (q (w 0x25dc1dc81450dde 0x1f640788257063a 0x17cc00581af10be 0xa141b58d82837f) (w 0x252c49483c31c1a 0xcd403a86ef0de2 0x3c443988a304ae 0x11bc005817280eb)))) (q (q (q (w 0x5cc03a87e282e7 0x5cc44c407585da 0x2c24981bf00ea 0x5a4003849b092a) (w 0x11bc0f0407582c6 0x18203ac07502c7 0x25c407986ef0996 0x2bc441800b1582)) (q (w 0x1fc417584210cc2 0x34dc145846f021a 0x186003810d0586 0xbb40b983431105) (w 0x18608680610586 0x386426c817f1351 0xd4c079410d863a 0x2c24981e482d3))) (q (q (w 0x95c23784210cc2 0x16ec46e83a2837f 0x26a437784d90316 0xbac2458909028a) (w 0xc744bb8497093a 0x2c0df885f0fea 0x110c028857904ae 0x4d40d587b08317)) (q (w 0xbac0408a4f1306 0x226443981bf84ae 0x1440c587ff0fc6 0x124c2218007015e) (w 0x1fd2057c5790016 0x1ffc24f800b068a 0x124c0b980af093e 0x124c030846f03c2)))))) (w 0x6180ea 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8120885333),(2,1148557004073312342),(3,16913473660),(5,2040039),(6,74958013056127567571165209),(7,117112150016204),(9,163),(10,8560081975006121230376),(11,77077544378092645520654468),(12,14631420108),(13,9798992004),(15,17114497145),(16,841870561897551867150017929268),(17,6652892820490043647825519931891730),(18,68727597277225),(19,47834460495901),(20,1315075283132653581),(21,1148557008704356527),(25,9445881504605045760145),(27,105011750051864),(28,16980353230),(29,119311307481208),(30,8322211925),(31,495442691811909649),(32,1771072099553237975047),(33,7674638256168252833927),(34,66497856856305024539598900),(35,9408979007059281592470),(37,140204711510056),(38,17114521721),(39,139102516093015),(40,876630),(41,10847946548528332202009),(42,9408857406568056324258),(44,61147023362350345366716258581865693228),(45,1261054628464893969),(46,104465953792135),(47,1148544912935288872),(48,1121514512769065013),(49,558512880086581272),(50,16711901399),(51,6936846554034361925526724446142468),(52,1657393387718156329),(53,68725181423645),(55,102762605791365006471888902),(57,80274080735272),(60,124825391345890243123552265),(61,118206560108584),(65,103372308125947652242915350),(66,4464589483685653454868),(67,6973414253695668002836),(68,1657504988081233945),(69,6491103970245708531132136725561350),(70,1878069771338424340),(71,855785096216633384),(73,1207024624592855044),(74,16644776003),(76,1148557007630483618),(79,1117015317564457080),(80,175930249289745),(81,59489200056007330630532099528118837268),(82,65892951143573497557614727),(83,1697926886896156725),(85,1035948325315731662),(86,139104932773974),(88,1139477233024032821),(94,544992185599803414),(95,1540282755446259737),(96,139103657238630),(97,12544200348019135275027),(98,188022327492615),(99,11073388584),(100,1711436586065502237),(101,1139528367697264668),(102,9445881522746383761570),(103,8523359641787893579896),(104,4612231012260845625369),(105,1441290422780764184),(106,8523368657784918917252),(107,86321663098932),(112,76775939671073148889374740),(113,1144053407936053374),(115,8523817047),(117,4237642539859651407796473772545810763698520108),(121,42540427884266553377351918868994310185),(124,14429642884),(125,9298127404175808954408),(127,86321663205428),(128,117108525670534),(129,117107988783156),(130,1697923583529263129),(131,801735851965055028),(132,117108525670452),(133,117107988668468),(134,2576128490155725788158504122654740),(135,140204444410047),(136,954845044417790005),(138,37783396452440846557749273),(139,1477224662806241285),(142,9150233644881674731545),(144,139103723774005),(147,101165137297460),(149,32039153918680209994088487),(155,1860056472005099558),(158,703224901470836736687841386556),(159,37783396438941594225705013),(160,140204712886477),(161,9224371956933029240979),(162,34088820318228),(163,139102583947288),(164,175929981124653),(165,42041886231447876587735217749092638761),(167,1892404),(168,207266465685557),(171,1697926885419909167),(172,15973802024),(173,77077581330138584218648710),(175,980563363679048014214071861308),(176,14094924830806597050415),(177,16711868456),(179,10330460422898958106632),(180,348491185227906652902573076518114228043817),(181,122060220711059),(182,1139540462862303411),(183,702630269467041816),(184,17114800347),(187,14905541226990418763829),(188,462805123022190658706116459863787843059732),(189,12616892456),(190,472950223541132554774550478888),(191,17614096554156082120646062487697039380),(192,1711436583985127484),(193,562972495356043286),(194,14631444625),(195,32038969473759119027658761),(198,1121514517064474665),(199,1315075283132653572),(200,2150158270771006118242925670481940),(201,4686036001305194381350),(202,1062976520820391976),(203,11611185192),(204,129757875642408),(205,38388007003775089217536066),(206,11074052136),(207,136903694680104),(208,17181909032),(209,38388006936212298646700085),(211,7261865241211832352359875430653972),(212,1612345298024521769),(214,32040334546337421609738260),(215,572025879065436201),(216,11745419304),(217,66527366266927),(218,11208286248),(219,15503515688),(220,571983543706787860),(221,1540278906820091926),(222,1022594087723462385164412969030),(223,262474420603564626031709200404),(224,175926021627949),(225,196819762864198),(227,59489200162471082068525601042490294313),(228,76472121976357778191696012),(229,1139547059529613432),(230,573098648606188037556649525406338264670225),(231,101716704960552),(232,122604070166576),(233,8560118009300832780328),(234,136355080093737),(235,8560118003803140194344),(236,140754199969832),(237,1567320846287626268),(238,16712015912),(239,9408979025201693687970),(240,16711876648),(241,15384998935372755279892),(243,1806001728584532012),(244,572004987136352281),(245,118211795460148),(247,6267579042081335271672296522612789),(248,4575283467173465800748),(249,176476985540616),(252,136903559790678),(260,140204444393524),(264,4686035992510107721748),(265,959348643239198744),(267,69827377684533),(268,1441220602986995729),(269,14021002745424701399048),(270,76171071383292465822990389),(271,1139547607271702556),(275,8117540288163107569809),(276,38388006958742391747002426),(280,105016045478050),(281,62871743399174749788635270),(283,34712080154090507339502414832749905611594697932844),(284,9371990951566763475142),(285,68177841807427),(286,68177841971287),(287,572024230267830320),(290,139649050722388),(291,1657381293090267177),(292,1531271707766267929),(295,9298118361792853803060),(298,693278461670276506360238907417),(300,49183139729872396771885825490031886342),(302,140202699604172),(303,97318390079528),(304,127007888285736),(305,14021056788617746849869),(306,549486988999696413),(311,1466420),(312,1878068120661958733),(313,12013690932),(316,14094753694022233456687),(318,14832746653),(320,1148519071593185332),(321,15638257704),(325,16711622696),(326,103916265185332),(327,69826371051568),(328,1117012568382251128),(329,138552828133500),(330,846777896961998900),(331,828760198978109492),(332,846774597487591476),(334,12415565864),(335,544758907139085328025107210293),(338,534855084593230300673674985604),(346,563016480049242132),(347,16711622708),(349,32039854985043497655418929),(350,8560081978854546145320),(351,1121514519010517044),(354,6267579042081187684208907964088373),(355,101165002293288),(357,1002834193910409017964586123268),(358,562167574183387097222705300031698154930220),(359,76776087821500786802073620),(360,572025880273846332),(361,35394508921532979164086499519517368328),(362,1387177408666705940),(363,139104932765844),(365,15503769640),(366,139104932765884),(371,574461306762596789910957735976),(378,1117019159948886103),(380,11363757328498918924313),(381,1711436584051908637),(382,1042376646128257075647577661465),(383,262472003526792244406432153644),(384,1144031967324389497),(388,139100905775156),(389,9445872504552818409685),(390,37782842964560689389543449),(391,138551150108725),(404,47832782675993),(405,6789194542829217570856),(413,262474421489161483201370275844),(416,77380661330763833635692734),(417,69827377815612),(418,69827377815605),(423,1459212463857246212),(425,122604070223920),(426,972895731307413637),(427,139104932921560),(433,38387305910391853193617452),(437,33551491928950896100589612),(441,544974042382540825),(460,14610298719827592052777),(463,1139537163924217958),(469,1540298698364862486),(471,227057674960999),(474,1531271707766267924),(476,69827377856565),(477,1657385141381210181),(479,382838956427026457),(482,1945624864925204542),(484,7261944469374346733804805194678278),(485,990910129816969349),(488,17114325164),(499,117657878831238),(500,69825901346903),(504,7637744768020833730696),(526,563000536660877332),(529,136901949571124),(537,1044962122311327879),(539,623988277066311086771828523061),(552,13577375652030976466981),(557,32988100501524),(558,15938549880221713530900),(559,14966907031),(572,15385147558008749203492),(576,9371990951566763212966),(580,4612068857383009550348),(596,136901815468084),(609,1148536666665402503),(631,1139514621251829812),(634,572024229194088508),(638,101166815035444),(639,828760197904244788),(658,136901949448244),(672,101166680875060),(673,828760198508224564),(675,1771072098453726347272),(684,1121513416210751540),(687,1860056472005165118),(691,139102651064470),(700,85767611654165),(705,671110015247155224),(717,1139466786656657432),(719,77380587489741044532756533),(723,702644564997996597),(727,140203303690415),(751,9335020892325376311349),(752,959367887646138420),(766,11363464594522804396052),(771,4612100382582011928596),(774,990911779219087566),(783,17614197995917986568899588593723547654),(786,1117010369560412188),(788,5497692734500429537321),(795,9371909828491099160624),(800,14094924830806597419078),(804,959348643239854132),(805,28724142121),(806,940942633329894458006448947260),(817,314468810018006632452256710684),(818,1751936540138848260),(819,3481897),(821,1787965337157812228),(824,1823994134176776196),(825,1842008532686258180),(827,15385147558008749203476),(828,18858631216),(830,176478864670768),(832,1116978477548609557),(835,3318029),(840,1769972931565568044),(842,3252501),(843,4685896367176086364180),(848,3514649),(849,3547417),(851,3514653),(852,3547421),(856,3252517),(861,3252519),(863,487302462251557303297562401978346656563206),(866,3449129),(869,270242367599198228),(872,1783483730447679532),(874,1819512527466643500),(878,14942340130748496445506),(880,2213848007114865426452),(882,1711554783766814797),(884,3547445),(892,3547457),(896,3318085),(902,3481929),(903,8120721416),(907,14610298737421724516418),(909,1121518367436087446),(910,3318109),(913,15384967400829044949012),(914,563000536660877337),(920,3449175),(926,119688268305299409180672066),(936,80273342496792),(941,3481959),(946,1612358492500017239),(952,3481969),(956,1121469982883422232),(965,1711436585126035509),(967,8120664112),(969,209464347951152),(975,10330559516385485201430),(976,51177427936563469212387987540404125700),(980,572025879065714773),(987,270238519308501000),(988,1117012568181407864),(996,186922681524277),(1024,139102651064468),(1028,1544803399852982332),(1030,1153061709319733421),(1042,8389361709),(1045,544961945942655001),(1063,1612356293946564646),(1068,8120680508),(1070,8523817020),(1075,69827108970525),(1078,1116972980930379896),(1106,210015244730415),(1110,1540287703718486098),(1113,140204712845502),(1118,11363577188362718978073),(1120,3383639),(1121,3416445),(1124,1720444884832018494),(1132,28412966764657727445843988),(1134,3383679),(1137,3800421121490753363990),(1141,7464233776523039325297986289106985),(1142,3121473),(1143,37480611536681379645898780),(1146,3416405),(1148,3121493),(1158,126451018555440),(1159,1148555358832672879),(1161,262470492037476332793191841836),(1166,120411020517526),(1168,1116971880478351369),(1172,3416373),(1173,360326454774513672),(1174,2793781),(1180,3514709),(1183,3449209),(1189,3383655),(1193,140204712829116),(1194,572025879065509936),(1197,37783433282875301464145940),(1206,175930249445405),(1208,21475328041),(1210,38387896242240905932324934),(1211,21475876912),(1212,3449161),(1214,1333088032106160145),(1215,140204713033950),(1218,262470492258846274375257702404),(1226,187472101801992),(1227,1955571067137260986388),(1234,1711437685778513980),(1236,279256165802983444),(1238,1148555905367113890),(1239,563017030878871612),(1240,563017030878797872),(1242,208915598884909),(1243,3514697),(1248,153941761531924),(1255,3547433),(1256,12101528030948404568089),(1257,1711498158918287452),(1261,2150190453584585897409895756611588),(1265,1153042465383112864),(1266,21475328017),(1272,101165136601139),(1284,153934379556884),(1286,3394583760612538630164),(1287,115461677083684206663426110),(1289,3449113),(1292,279249566853939220),(1295,153937466564628),(1298,122060220833942),(1299,21475876924),(1304,62870636653085369849487502),(1305,15790975927630359339028),(1312,1711436586065240109),(1315,175925887311889),(1323,1333091880732508185),(1325,1540300898461999129),(1326,1612349146651058246),(1327,15237506057473788264470),(1334,12544348966810663755796),(1336,1044959372592316565),(1339,127558852591782),(1343,1387137825576951828),(1346,1117010915222388856),(1348,37782953658532082238308398),(1349,2941257),(1356,563009333223718953),(1363,13577267552997079326759),(1371,544992186069606422),(1373,238050106089480),(1374,1040450275608535175),(1375,210015244632123),(1376,1035944471051493460),(1381,1044959369370869893),(1386,1873557925038669862),(1389,1139529467276009619),(1391,572017632124321840),(1398,1657394489109307440),(1404,4685936913318104317974),(1407,116558702747783),(1410,1139529467276443796),(1411,9445872504552617058492),(1412,1720444885033402430),(1414,8523817008),(1415,69827377684528),(1425,3394583752915957219336),(1427,10330604569975421575193),(1428,693309292636407484270724194324),(1431,1261030437598470149),(1437,153937332346899),(1443,196821105041475),(1444,14647975849154721423385),(1449,208915598639163),(1457,1612345298024325127),(1458,1261054627659587589),(1459,307041169708493860410606764060),(1461,66522131382280),(1466,66522131382292),(1471,1477224662940590105),(1475,21475860539),(1477,1333088032240345093),(1479,1771072098453726330888),(1481,66525822746632),(1482,21475229743),(1485,1612349146651181143),(1487,175930384293947),(1494,74961592143371466978656376),(1496,279256163923705876),(1500,14093884498194371297303),(1501,1873554076412198950),(1504,66523205148692),(1506,860279341270245384),(1507,1896029188494884872),(1525,12102523324816919953412),(1526,22012362819),(1531,563016480049487932),(1539,101166210342935),(1540,69827377815600),(1546,118761551667348),(1547,1153060609606516909),(1552,196819494387791),(1553,1720444883556876350),(1565,9150539893505767669785),(1568,180324604780561),(1569,4612240021110173220910),(1579,8120721449),(1582,1787965337627672585),(1583,1819630179841818677),(1584,4686036001304657494057),(1587,1153060607593390268),(1594,75263823593770421912248452),(1599,1387137825643929620),(1602,572025880273805374),(1603,1540287703248683030),(1606,118209849376915),(1609,139102651064453),(1610,24696963089),(1614,202317522141225),(1615,66526292156436),(1621,175926021685289),(1625,4464503915840610148361),(1633,96725430024618897746141209),(1636,963856087936049173),(1638,140202162692246),(1639,69827377725500),(1643,1148554259388268664),(1644,140754200363221),(1648,14021002745424701399110),(1656,269902968529932455462302138396),(1665,140204444410040),(1666,140204444549304),(1670,139104932921557),(1672,153937466564616),(1673,1720444885033345118),(1678,1720444884026613847),(1679,188022595969049),(1680,2576128491667288936085707345477676),(1682,32040334654437557770166290),(1684,572004986129686536),(1687,3136225748696426758169),(1691,139104932782264),(1692,54500497985452321573822414011513323526),(1693,122060287959187),(1696,954848886466486293),(1698,262471399174598936929398964252),(1702,111225750624969260362235932),(1704,1787965337627713540),(1710,32039855016569794759639046),(1711,1540300897388216345),(1714,117661570228361),(1716,1720444885033345086),(1717,9445881522747390787746),(1720,113262516625542),(1723,1477237308465479748),(1728,21476401212),(1733,1697925787183595597),(1739,139104932765880),(1747,9445881502405486043296),(1748,1441220604396478505),(1753,1333091880732491801),(1755,175930383654953),(1756,1711437685778645052),(1757,1860043276791988246),(1758,1445712111073902614),(1763,15384967400829514850329),(1764,572025879065493552),(1765,8523817001),(1768,14647106646730057334788),(1769,89471357796387604540751878),(1770,954846144130785364),(1775,1261055727171215380),(1778,66526292287513),(1779,1148557008100360354),(1782,1657385140105904173),(1785,213862125658156),(1786,208915598762037),(1792,217710416355372),(1798,1387137825308483604),(1804,572008833749524500),(1811,1000371018179327176932072439861),(1813,702630267588354072),(1814,1873557925038669911),(1816,15053020595190955098178),(1818,210015244574814),(1820,139103052660764),(1821,4464503908145035452441),(1823,1044962119089774742),(1826,1333122117772058631),(1830,51682885181447),(1833,127558852419759),(1847,1720444883556851799),(1855,11990775497364351410180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2609013 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xee427a83bd0cc5 0xbb4435889b063a 0x40421d40758be6 0x159a057c8a90986) (w 0x21fc0b9cc9301f2 0x1d20f2c0610317 0x1840f288a7029a 0x21fc20b846b015e)) (q (w 0x6e203ac0610926 0x95c3ef80af81e2 0x2ca20dcc06100ea 0x2b7c3d582430d46) (w 0x142c04e84cb1846 0x89c05582910f72 0x161c01f87c102ea 0x38fa055c0f10a62))) (q (q (w 0x5b4240823908be 0x6dc2bd82830a32 0x138404f869705be 0x18d407884930996) (w 0x520b6c061063a 0x6c729819d1596 0xa0c28c84330902 0x5b469d8015836e)) (q (w 0x6e431a80ab112a 0x124c3ef8075063a 0xb7c63340ab80c2 0x132c04f84f11c32) (w 0x16e4464409f81e2 0x29404b801a833b 0x353204bc17507e2 0x25dc56f86f50ee2)))) (q (q (q (w 0x1cc04b40a5863a 0x4d435183c4812f 0x2e40b58c5d06b2 0x2dc04e80188173) (w 0x1cc0ba8291012e 0x1a8c0298136812f 0xef42d587750ed6 0x25c23a88ef16ce)) (q (w 0x1cfc35c81db0172 0x92c0f386910da2 0x514052824304a6 0xfc3e0809f063a) (w 0x21ac44d88950b0e 0x183c3ef80f1029a 0x2ac0dc849300ea 0x5ac00a403f80c2))) (q (q (w 0x442029c7b906de 0x1cc0e482330012 0x2ca004c09d073a 0x8cc15981cf1ae2) (w 0x440918277191a 0x14c1ce809d0012 0x260ba81b70522 0x18d430181430029)) (q (w 0x1f7c0dc803f02da 0x14e03080750926 0x1f0412d867900b5 0xfc0b680530012) (w 0x1f7c03a84250372 0x2c22004c63500c2 0x514377822911ba 0x125418e83b9144e))))) (q (q (q (q (w 0x21ac00488a705da 0x1843ef807501e2 0xfe22180048013 0xbb422d40538026) (w 0x16e0788053114e 0x184004803f1151 0x61c09a403f8026 0x1a6c1978335025e)) (q (w 0x4645d840738de2 0x63c35686651be6 0xa242ba834d04d6 0x24a40468dc7050a) (w 0x3c4435889b00e6 0xfc45382ed0fbe 0x1d400488a900b6 0x382004c0610fbe))) (q (q (w 0x3a417584cb09c6 0x2f1a01fc7fb0fbe 0x289c23186f30226 0xfc3ef80e905d6) (w 0x1fec24f887f082e 0x265a02dc0610012 0x243fd87df01d2 0x379a03ac06104ae)) (q (w 0xa7c21d40978026 0x232400a8894813f 0x177c43f8d2f0b76 0x289c37788dd1a76) (w 0x1fec3ef82eb063a 0x18d403a8009007e 0x9ac62e407580c2 0x136418e87171352)))) (q (q (q (w 0x1264250805b059e 0x21ac44d8075114e 0x1fec3ef80e905d6 0x16e03086350012) (w 0x21fc24b849d0219 0x21ac44d805b08d6 0x1fec3ef80e905d6 0x333202dc0610012)) (q (w 0x21fc20b846b013e 0x22a404b88a7093e 0x1fec249803f00b6 0x17f2004c0610012) (w 0x29fc3c9405b85ee 0xd3a030c5751482 0x138430640318062 0xf2c5d6407589ba))) (q (q (w 0x45a04fc46b082e 0x38ac3ea40a5869a 0x10442078d248157 0x2de17583be8167) (w 0x27e25c8075013d 0x13ba05cc0131359 0x4c63a40e18026 0x4460098d6a821b)) (q (w 0x15208bc0130461 0x4c0ef40558026 0x33600980cc8287 0xa92002c0130009) (w 0x4c0be41458026 0x5b600982e682d7 0x11a04cc0130131 0x169c2b340138026)))))) (q (q (q (q (q (w 0xb2a023c8011926 0x94c12587a1125a 0x78c3788c5f066a 0x13ec12f80b482fb) (w 0x4c1fd83d107de 0x25fc4598099012e 0x5f449088a909c6 0x44c036807100ee)) (q (w 0x78c34d812f026a 0x226c004804710fe 0xbac3ef80e910d6 0x1dc0b340138ff6) (w 0xa44ad800d0126 0x1b5436886870d62 0x25b4197824b0592 0x1bc40a981550142))) (q (q (w 0x19dc41286a10d4e 0x2400988a71466 0xbac3ef80e91136 0x78c039400d8ff6) (w 0x3c4435889b0012 0x67421540138fbe 0x1a6c34c88f511ba 0x13646ae87228053)) (q (w 0x5dc0c786f109a2 0x1dc33886b518be 0x3c409a8b3b00e2 0x283c2e8404785d2) (w 0x14640db840b04ee 0x225421580150506 0x1a6401488f511ba 0x4c18e80470d36)))) (q (q (q (w 0x21ac44d80090c6a 0x22a40c587df01e2 0x21fa009c00d00a6 0x229c00ac09f0e4a) (w 0x1f7c004800d0026 0x28240f1869a801b 0xfc5d6401390fe 0xa623584171926)) (q (w 0x4c0148607114d 0x243fd80e905d6 0x22a2009c7df001a 0x1f7c029818b015e) (w 0x3600682570026 0x4c3ef80090029 0x1e42006c00d114e 0x36a2009c5f3075e))) (q (q (w 0xbb418e89a511da 0xa64ca8430802b 0x23d44a58a5d0855 0x4d41be869b0d32) (w 0x2cc5bf403f9646 0x1a7c47a870d0856 0xa604080290d36 0xd945b18a8b0045)) (q (w 0x30c03785bd081e 0x11bc00640238856 0x11c0f0800c808f 0xd54176862880a7) (w 0x4c4d2406d81f2 0x1be39288828027 0x324c25b80750219 0x6203bc417160a))))) (q (q (q (q (w 0x1d62708075096a 0x19403a806d0e35 0x11c0048077000e 0x1fd2036c053001a) (w 0x2c0608879016e 0x2c71c816880ef 0x8a04bc2570cc2 0x1db43cf83d711ea)) (q (w 0x3cc64e80290072 0x25c1a98081007e 0x144330800b132e 0x95c03b85870886) (w 0x3c407480968047 0x2403b85870046 0x12fc0a54023801a 0x220c07881bf0ffe))) (q (q (w 0x2c011889910e6 0x194221800d00a2 0x34023805300da 0x1c00a806e8047) (w 0x3402980090046 0x7443ec402380da 0x8fa014c00d0016 0xbac18e89a90b76)) (q (w 0x3cc25f85790f8e 0x161c03286610052 0x1f64029804704ae 0x1a014c00d0016) (w 0x1f8c3ea8029002a 0x14c004806d0046 0x43c1a04009801a 0x2400584e30cbe)))) (q (q (q (w 0x6f2004c00d008e 0x357a006c3610b0e 0x135c68987a50e62 0xd9c2698974802b) (w 0x5620680148047 0xbb4074817f05f1 0x222c10b88a88053 0xeec6bb40398012)) (q (w 0x1d744a589b70ed6 0x48417a403f8802 0x2444588a9114e 0xec60a40398072) (w 0x11e28c81948077 0x12dc088814119ad 0xa2029c0390cba 0x19dc26784d5077a))) (q (q (w 0x1cc46c8929011a 0x232014c2ed01d2 0xbb403981910ae6 0x1a6c0c7847880cb) (w 0x209462e8d110f6e 0x1b746a287170d6a 0x374076802905da 0x1b626784d500ca)) (q (w 0x33c007819700a9 0x56453b85af0b2e 0x146401d805f0506 0x2aec3ce400f836e) (w 0x351438b862118ba 0x3e06c800e80bf 0xe426784d500ca 0xbb4194886b1136))))))) (q (q (q (q (q (q (w 0x222c3ef8053114e 0x3c46c40658012 0xe4445832900ca 0x229c17680090fbe) (w 0x222c08d889500a6 0x36ea007c0090fbe 0x287c37086990b82 0x24445811b05da)) (q (w 0x19633e83348073 0x380436885f7135d 0x317403282530496 0x17d440440659256) (w 0x1004036805f0106 0xa41b082ed00ca 0x226c004888b0236 0xa601c80dd10d6))) (q (q (w 0x19ac37c8e01065d 0x1b40418e4d0e6e 0x226c43585730aea 0x24445811b05da) (w 0x17e01c80dd01da 0x17c03283ff0051 0x46c176889b10d6 0x374004888b06c2)) (q (w 0x10943ef800f0072 0xf2007c053114e 0x21ac007887f061a 0x1f7c004888b1136) (w 0xa60898546801f 0x17cc4d28cf10c35 0x184c48785b08073 0xd6416d40538be2)))) (q (q (q (w 0x1b940c086dc80bf 0x1e6439387a71c4e 0x291a032c2ed0dea 0x1b603f840303e6) (w 0x28c37281810c3d 0x23d446180c5115a 0x1bc4460894b1252 0xf4465581fd0dde)) (q (w 0xf4176840d0626 0x28c402180a880df 0x10dc187820f0136 0x1d6c0d3404382ca) (w 0x1cdc39980d90dd2 0x67a021c09d0086 0x3c039c28b08e2 0x1fe32f81d880ef))) (q (q (w 0x1c238806b10ed 0x1ae0078009015a 0x1ac0d681e1001d 0x2442d8887110a) (w 0x3a4175800f0016 0x20e33081a080d7 0x161c73788eb15d9 0x2034066409784ae)) (q (w 0x1c22d80828133 0x26e00780e905d6 0x276005807310f1 0x1b7c19789f105f1) (w 0x220a04fc2eb0dde 0x27c006807300fe 0xa2c04e88e30226 0x3a4175845b004e))))) (q (q (q (q (w 0x1ae04d806b001e 0x3c04dc00b0fb1 0x23746908640813b 0x1bbc2ba85731296) (w 0x17cc12b89711362 0x27e630831b062e 0x100c0e68069038d 0x24a4377894b0de6)) (q (w 0x1bd43b886f11186 0x1f8a050c21900d3 0x1dc470680970132 0x1bc437a88dd1252) (w 0x167c1eb89710dde 0xb5c66c80d90616 0x1f540418471096e 0x1c01e8661013a))) (q (q (w 0x243eb87d105d6 0x8b45444097801e 0x2e6c29d8c210f16 0x17d42fb894b0f36) (w 0x99439089390b6e 0x1f5407a849f076a 0x3c04e836100e6 0x26600487d70fa2)) (q (w 0x27e1b082eb013d 0x28a050c2eb0141 0x24a4377894b00b6 0x91c621405b8de2) (w 0x124c30e8a990c9a 0x641eb84e50a12 0x1dc402d80d90076 0x1bc437a894b1186)))) (q (q (q (w 0x1eb40c289710dde 0x1f8c32f81710142 0x27c1b0847105d6 0x95c007800b121a) (w 0x26c3e880090fae 0x243eb80270faa 0x1ac04b8099001e 0x21e40f48898804f)) (q (w 0x1c145821e8077 0xbf4379897080d7 0x1fb41ab8b0705be 0x1fd412b84710cc2) (w 0x32c03587c70016 0x243f98007007a 0x8da035c027001e 0x22f403087910576))) (q (q (w 0x161c162800d09a6 0x34143ff85f307d2 0x350424d849503ba 0xbb43fb87ed0e4a) (w 0x1fc400587f50516 0x243f980770f8e 0x186013806b001e 0x1fcc17683290f8d)) (q (w 0x9c030806b0012 0x186056888c804f 0xc2c0ae89e30b3d 0x11c433084bf05ba) (w 0x1ae00382d71a1a 0x97204bc00f004e 0x38c0b881430282 0x3c04180068133)))))) (q (q (q (q (q (w 0x2041b08d288107 0x2c06084bf0132 0x18404b8007004e 0x20e0418009001e) (w 0x1c041806b028d 0x1ae013800f0012 0x134c00687910071 0xbb41944039899a)) (q (w 0x1dc45538a568107 0x1bcc37a80690d8a 0xcc3de840313ca 0x22141a2888f0cbe) (w 0x12e4004885b110e 0x3c005802708e2 0x1dc035825705da 0x1dc041806a812f))) (q (q (w 0x1a45234097812e 0x1f8c32f80330f5a 0x1f4423884b9035e 0x2c12b890d05da) (w 0x25c3eb809b06c2 0x3c035800900ee 0xd0c4474069804e 0xbb40ee828b1a0a)) (q (w 0x3c005888500d6 0xe41f440778012 0xa2c0ee8d051106 0x2c43c887b10ae) (w 0x1a4013814d001e 0xe603b806b05da 0x2c42f88910619 0x16fc3ad8764812f)))) (q (q (q (w 0xbb40f7828500ca 0x17cc011858701e2 0x1d5c3b24023881a 0xce419f8dc700cb) (w 0x159404680648133 0xbb404c80230ac2 0x1fc439402381e2 0x15940468e2c80cb)) (q (w 0x19418685610ac6 0x3c404b828b0046 0x1dc035800f0072 0xe43d4809a8047) (w 0x3c03580770046 0xa2c03f87e28073 0x8e01c800f0046 0x21dc078805b12e1))) (q (q (w 0x2442d8887110a 0xbb4034800f0016 0x1ac041802300d6 0x68c43c40398046) (w 0x3c00580691122 0xe43eb806b0fa2 0x1ac1768dc90012 0x27202dc02304ae)) (q (w 0x10c00c40658072 0x143c26584e5115a 0x36a200cc18502ea 0x7f437c88c100ce) (w 0x187405c879d0f22 0x39407b85f10b3a 0x13ac20e86550cae 0x1bc00c849304fa))))) (q (q (q (q (w 0x10343e8860f0f5a 0x197c1b082ed00da 0x369c13e401982e2 0x1eb40ba8033030a) (w 0x1f8c32f81710032 0x2c1b0890d00da 0x1943ea825705da 0x2401c87d700b6)) (q (w 0x8c0348027001e 0x8046f6400980d6 0x31746a88b6a801f 0x92c07680dd0da2) (w 0x2c3404281c105c2 0x1e2437c831d10ba 0x66a00cc0090baa 0xe7c44b4023964e))) (q (q (w 0x1ff402787f2804f 0xe600c88aa8067 0x2440080d90109 0x6444140398072) (w 0x2407880848087 0x1fb201cc0390086 0x20046618abd0202 0x1f2443781b710ae)) (q (w 0x174c01c885f012a 0x1e2437486a30df2 0x242ea877f11ea 0x223c42d80188073) (w 0x175402881050072 0x34400440398012 0x2fb42d482d08087 0xbb419a804310e6)))) (q (q (q (w 0x1e1c4db87890df2 0x14401c80090baa 0x29fc22882888073 0x252c5a380188087) (w 0xe400485d50efa 0x14dc09585388033 0x1961b28bea80b7 0x220a021c00f0085)) (q (w 0x19e06c80f11002 0x19c43980850011 0x6600c88ab111e 0x344c00480231909) (w 0x252c3c486a3168e 0x242ea877d11ba 0x2443980d08047 0x6601c80190046))) (q (q (w 0x62011c5870085 0x221c068401980a2 0x254a01cc04d10b6 0x216c443888d010e) (w 0x7c01c8009009a 0x2232021c0190012 0xe4004804d000a 0x1340218cc90012)) (q (w 0x22aa002c0090032 0x2400280b101ce 0xc0402788aa8033 0x230400c8a5b0886) (w 0x2400285d50efa 0x31742d18b928033 0xc425183971a3a 0x9e4380871d0da2)))))))) (q (q (q (q (q (q (q (w 0x23743c486f91c4e 0x37d417680030efa 0x242ea877f1186 0x2262018c5730aea) (w 0x62471d8031008e 0xa14144857104d6 0x1dfc176808d056a 0x17543c486e905aa)) (q (w 0x1e243518ddf0012 0x1e2018c0090baa 0x2f409880398b7a 0x2452d811b10e6) (w 0x1a8c00c80311182 0x142ea877d0f12 0x37441c440318012 0xc10d89850e2e))) (q (q (w 0x32cc38740438012 0x39c00440678012 0x8744b8804680d3 0xbb44f287c502ea) (w 0x91444c87ff0972 0x1e2437c80690602 0x36400184430baa 0xc400c860f01d2)) (q (w 0x10a023c009000a 0xeac26a85bd00f2 0x230c08d80bf017a 0x1e1c4db88c10efe) (w 0x1df44a583610386 0x230468f80090baa 0x10e00485d50efa 0x11a034ce7f17d5)))) (q (q (q (w 0x37400c80670086 0x66002803101da 0xc60028c9f0011 0x5d402a821d0331) (w 0x310400b87c30832 0x56c1ac85970022 0xa0c16d85af02b2 0x1e1c4db851904c2)) (q (w 0x2400f84b90baa 0xcc06c804f036e 0x110c013801f01d2 0x140188de50012) (w 0x2f200cc0090032 0x1df408d8d110072 0x2411d87890d46 0x2400285d50032))) (q (q (w 0x15412f82bc8033 0x359400880170832 0xb6c0ad85af0b2e 0x1464130828302b2) (w 0x37d40684011836e 0x242ea877f1186 0x64002803100ce 0x5e0948068800b)) (q (w 0x105c6498adb01a9 0x219c3e3401988d6 0x2402687e30032 0x16e42fc81788033) (w 0x10041a583848063 0x18fc2fc84d91226 0x2afc18e81c10c76 0x12042c283590442))))) (q (q (q (q (w 0x1464141815905b6 0x1e2437c87db0fa2 0x1e1c4db877d11ba 0x2402687e30baa) (w 0x1f6400c87d5036e 0x143eb87e1000a 0x1f5c02687e302a2 0x6600480050baa)) (q (w 0x26d42b9805f0599 0x17cc6dc8279062e 0x1f643ed87d1014e 0x1dfc46187890df2) (w 0x242ea877d11ba 0x642cd87e105da 0x32543d64033800a 0x460ac80110b0a))) (q (q (w 0x16b401cc3ff0575 0x443f140438b56 0x110c00187d50066 0x17543c287710032) (w 0x4600280090fb2 0x16ec2df88a500b5 0xc446440198b0e 0x6463f831d1c6a)) (q (w 0x1ba43ed87d10046 0x252c3bf88f50f12 0x237455f87850ee2 0x1f8c2c385d50efa) (w 0x55a00cc009009a 0x15c09586731c62 0x4dc2af84d109b2 0x3dc18e8e350382)))) (q (q (q (w 0x5cc3ea801901ca 0x1e2437c87db0fa2 0x1df446e8abf0fc2 0x1f5c02687e30b0e) (w 0x1400480110baa 0x362c52083628033 0x6468985f31ad2 0x1dfc46187db0fa2)) (q (w 0x161c2ea877d11ba 0x243eb804d0fc6 0x4fa00cc011000a 0x18c3e8802385da) (w 0x6400480110006 0x1f8c6e58011800a 0x1f5c0028009009a 0x166c0694019800a))) (q (q (w 0x1e2437c80050032 0x4600880090bb6 0x2400c800300c5 0x8c00c4031800a) (w 0x143e880110062 0x13444640058012 0x317403240099156 0x1b5436887010ce2)) (q (w 0x462ea8787136e 0x6642d804d10e5 0x38a011c23d110d 0x1343f94031803e) (w 0x7c44140338ffe 0x13648e8074808f 0x2cbc5e080db0021 0x225c07d816105c6)))))) (q (q (q (q (q (w 0xc744bb8a270292 0x1a8c4a588dd029e 0x17743c4877d0df2 0x223400481eb0ffa) (w 0x227c43787e1084a 0x6d46034011800a 0x364127832f16ea 0xa740bd82c705be)) (q (w 0x1f842ee87890df2 0xbc00b4055800a 0x27445e083610266 0x26dc3c486a30102) (w 0x9c02a85dd0f0e 0x10940088443029e 0x46002886f0fc2 0xa7403d8213058d))) (q (q (w 0x14008804f0fae 0xb1c2f08648802f 0x14137829d00f6 0x21646038b7480ab) (w 0x38406c80578362 0xa740bd82c705be 0x5e0028011002e 0x20aa02dc1730021)) (q (w 0x42418482990312 0x3914045405f800a 0x1e2406d86f9139e 0x95c42d85dd1782) (w 0x9bc013805f0fe6 0x1f5c0118257029e 0x44027801700b6 0x6340a24011800a)))) (q (q (q (w 0x9bc15b82bf002f 0x44453846d03c2 0x42c1aa4023800a 0x8e0b98022804f) (w 0x8c445814f05e9 0x22a2027c0050022 0x44453804f0096 0xbf444a404b800a)) (q (w 0x335c4b8802b0de6 0x254c0a082df01c2 0x12dc12b804f1152 0x1f7c43584250096) (w 0x4445380231116 0x8e0038011800a 0xb5c6cb828d05b9 0x460088023000a))) (q (q (w 0x8e1398103052d 0x8a013c005004d 0x1345124023800a 0x1412c402b88d6) (w 0xac40da82128097 0x4414e82c7006e 0x1afc30d404d800a 0xeac2de8bf707ca)) (q (w 0xd8405e804914be 0x1f6416f8213156e 0xa740bd82c70226 0x23044a5804d029e) (w 0x443bf877d1186 0x1402a87d70fa2 0x4943a840498bb2 0x11ac013802b0246))))) (q (q (q (q (w 0xb9417f404d8fae 0x16f467088ad12e2 0xacc0d2853b0b6e 0x9bc3e880250366) (w 0x1dfc46187890df2 0x26dc3be894b1182 0xdc3ed85d90f0e 0x53c3ec800506c2)) (q (w 0xd2469c4037800a 0x1f4408484b9087e 0x1f6c2ec8787136e 0x6ac0b7800506c2) (w 0x16f420984150a76 0x2f452f83e50816 0xd8401b8113156e 0x17643be894b0fb2))) (q (q (w 0x1340248011029e 0x95c4b64037800a 0x75c08b805c8093 0x140da829d03a6) (w 0x1a8c4e082ae809b 0x6c0da85d90f12 0x9bc2f080c70046 0x1414e82c701b2)) (q (w 0x374c29a8bb8809f 0xbc0168b8b06e6 0x1a5435d80fd0002 0x2e7c5b586d10176) (w 0x1445e080251b6e 0x23743c489cf0df2 0x1404085dd0efa 0x53400884250003)))) (q (q (q (w 0x694025402d809e 0x223c1e882b30232 0x2dac08980bb03d6 0x534212802d1782) (w 0x273c084826f020e 0x20462b85dd0f12 0xb60028037009e 0x14408a80010065)) (q (w 0x9c07c400198ae 0x2013c46b0056 0x13c0088425005a 0xdc0278de5006e) (w 0xcaa015c7df0003 0xd8408e808f022e 0x178444582df10da 0xa7402a817b0046))) (q (q (w 0x53c44a826f018e 0x8e002802b0002 0x9e00080271115 0x12416f82d30ff5) (w 0x95c17e86f312e2 0x9bc4358011084a 0x53c44a80230102 0x140158001004e)) (q (w 0xa2011c0730003 0x156408481270312 0x2212013c005056e 0x5a005c00b0c6e) (w 0x1415b826f08da 0x82412b800a802f 0x178401180170022 0x1400082b704de))))))) (q (q (q (q (q (q (w 0x5e58787e28017 0x46c58781830ffd 0x5c040802704ae 0x44000800b04ae) (w 0x1400082090046 0x230c4e980208003 0x182005c00511ea 0x1414a4011807a)) (q (w 0x86002826e802f 0x108a011c0050951 0x140704027800a 0xae00284fc8053) (w 0x1492016c00509fd 0x142a0402f800a 0x1260028542806f 0x49a025c0050b05))) (q (q (w 0x140a7404f800a 0x16e00280fe80ab 0x35a02ec005056d 0x14063405f800a) (w 0x18e002828080c3 0x5ea032c0050539 0x141634067800a 0x1ae002807a80d3)) (q (w 0x112036c005020d 0x6240054005800a 0x127c1e48a6c8017 0xa4c00881ca808b) (w 0x1be0fc888a8023 0x223a023c04710fd 0x1f8a039c88b003e 0xab203ac7df003e)))) (q (q (q (w 0x1e2408986f91b02 0xb7c01085d916ea 0x19403480d900ce 0x4667807480ef) (w 0x6a03cc06705be 0x1a4010804900b6 0x21743f1401b80ca 0xb7c000801f00ee)) (q (w 0xd40b5404980ce 0x6c401582ab150a 0x8402488a70052 0x194034806700c2) (w 0x40558078806b 0x32202dc06b0036 0x23d44618a6d0b72 0xaac6ea816a80f3))) (q (q (w 0x8400081b10056 0x194034806700c2 0xa41a188808057 0x443c80470056) (w 0x1ee03382df00aa 0x24401c407f82c6 0x31740968d51014a 0x7f4198824b0da2)) (q (w 0x8415680630626 0x188447c80448073 0x1c462e86850126 0x2a14099801d00fa) (w 0x4ec09c80390226 0x1d5c3548153027a 0x1174378869b0e12 0x4c454848900f2))))) (q (q (q (q (w 0x21ac44a87fb093e 0x1fc01a805b00ee 0x1ac028801b02c6 0x19c16f80550886) (w 0x4e032806901b2 0x76033802b0051 0xc5c01f8a890085 0x1dac26984cd0636)) (q (w 0x14542c381930a7e 0xd8400683e9034a 0x34140b68a711106 0x74440807b03ba) (w 0x21ec42b887910ee 0x18402a80210002 0x4c032806900ce 0x1f5c02b8028801b))) (q (q (w 0x401e80110526 0x1a406c806705be 0x76006801300ca 0x225400e80150019) (w 0x1f7c009888b00aa 0xf4404740158092 0x1a4010803700be 0x12400a88a900ca)) (q (w 0xabc0d2884e802b 0xbec2b9836b07ce 0x6045a9861d0c42 0x1e449c87570f36) (w 0x189457f8249093e 0x225444587df002a 0x84000804910d6 0x36403382df00aa)))) (q (q (q (w 0x74009806500d2 0x8443f14015801a 0x1a406c87d70096 0x13400e800d0026) (w 0x774682806100ce 0x2b52015c065002a 0x223c3f9858700f2 0x44c1898026806b)) (q (w 0x10341b08af90326 0x1e41b08bba806f 0xd601a80370ffe 0xd4037803b0fe9) (w 0x341453885150056 0x1340b6801b034a 0x7400a85d303ba 0x840008013001a))) (q (q (w 0x364033806100aa 0x7c2006c06500d2 0x2afc2d98aed001e 0x23743b889711b6e) (w 0x1e243be87850df2 0x17742c3800d04ae 0x443c887f008e 0x17469b400f80aa)) (q (w 0x3e0008881001e 0x3443f8dcb008d 0x3e402740138002 0x220a00ac021005a) (w 0x17412b8d031812 0x443c800f0026 0x32007c00d00aa 0x81c6d940139b96)))))) (q (q (q (q (q (w 0x2bb42d983b71226 0x252c36287710352 0x16dc2fc85fb09b2 0x2b7c37786f30dea) (w 0x95c18e8977047e 0x21ac44a87df0b0e 0x110c02880550026 0x1407c401b801a)) (q (w 0x6943e282b302ea 0xcc0e2897d097e 0x110c01082ef040a 0xc4c4e7878f05be) (w 0x175c3c486f90666 0x3412b8001003e 0x1a8c199807504aa 0x642eb87890df2))) (q (q (w 0x110c02880010012 0x6c0068257001e 0xf440148c16800b 0x180432e88b3064a) (w 0x6c00288a71152 0x2e1c1cc8332800b 0x94004c2551692 0x1e2437c86a300ea)) (q (w 0x400980190bae 0x142218051001a 0x1b43404013801e 0x1cf200cc02101b2) (w 0x1bcc4bc886b0112 0x295a00dc6f50ee2 0x6c4128b5313b6 0x1445b28b491676)))) (q (q (q (w 0x2254435800f0886 0x230c00987df00aa 0x1bcc50986c50de2 0x3412b80050666) (w 0x7540058db2803b 0x1dc407580590c26 0x1a7c47a88c30cce 0xb7c17880090d36)) (q (w 0x3c221805112e2 0x2254002825710d6 0x4c3ef800d00aa 0x2600e83150632) (w 0x9545a4801b1049 0x14400486f31426 0x21ac00780050886 0x7400987df001a))) (q (q (w 0x1f6460487e2800b 0x1a8432580228013 0x2045c781350312 0x36402a82570012) (w 0x34dc0038d03002a 0x16002805d001a 0x402380031151 0xa3c01e8ac0800f)) (q (w 0x1f5c02a8001161e 0x260068257000a 0x26004800100e9 0xb7c0898dbd12e1) (w 0x340108017009e 0x135408f8d5c8017 0x314643842d099e 0x1bc446088f50892))))) (q (q (q (q (w 0x3e1b0840d0dde 0xccc3bc8313005d 0x2c06c800f12e2 0xf420687db0fb2) (w 0x95c004805d0faa 0x3402a80010fae 0x30ec43b4009800a 0xa4c01880108017)) (q (w 0x22544aa8010801f 0x25dc379893f0bb2 0x154000831d0016 0x3412b8009000a) (w 0x230c3b880ea8017 0xc5430b82f111ea 0x1b2c34d869f0632 0x46c50f8a19141a))) (q (q (w 0x98c0294011881a 0xcec265815f04e2 0x112c22681bb1692 0x230c50987711a3e) (w 0x1bcc37a88c111ea 0x103408d86ef0de2 0x276c020866a8027 0x2e545c382f10da2)) (q (w 0x641e8801312e2 0x226c00880ef01be 0x1c001886b112a 0x11c039800f0236) (w 0x15400082570016 0x60068009000a 0x151c16f81890045 0x9c5e282ae8007)))) (q (w 0x17404082570042 0x16004800d0002 0x1408980030f6d 0x3412b80090102) (w 0x2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h36 h44 h52 h56 h58 h59 h64 h76 h91 h96 h112 h114 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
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
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2609013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3981,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1078 21),(R u56 (R u36 Z2023 36) 56),(R u121 Z3132 121)⟩,⟨⟨(R u36 Z161 36),Z4122,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1305,Z2299,Z3352⟩,⟨Z492,Z1533,(R u112 Z2477 112),Z3639⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1825 36),Z2799,Z3860⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4011,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u121 Z2109 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4159,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u91 Z1370 91),Z2349,Z3437⟩,⟨(R u15 Z530 15),(R u15 Z1573 15),(R u114 Z2580 114),Z3707⟩,⟨(R u114 Z929 114),(R u101 Z1891 101),(R Z2856 u120 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4033,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1180,(R Z2169 u122 122),(R Z3237 u59 59)⟩,⟨(R u1 Z420 1),(R u21 Z1449 21),Z2372,Z3508⟩,⟨Z650,(R u101 (R u65 Z1692 65) 101),Z2626,Z3747⟩,⟨Z989,(R u101 Z1932 101),(R u57 Z2928 57),Z3915⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4090,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1230 u96 96) u120 120),(R Z2217 u123 123),(R u112 Z3302 112)⟩,⟨Z465,(R u32 Z1501 32),(R u112 Z2413 112),Z3564⟩,⟨Z721,(R u36 Z1773 36),(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨(R u21 Z1050 21),(R u37 Z1970 37),Z3095,(R Z3938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3990,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1085 21),(R (R Z2060 u100 100) u120 120),(R u121 Z3144 121)⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4128,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2316 101),Z3385⟩,⟨Z504,Z1545,(R u112 Z2482 112),Z3653⟩,⟨Z883,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2812 56),Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4015,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1133 21),(R (R Z2138 u44 44) u58 58),Z3204⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4166,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u91 Z1384 91),(R Z2355 u48 48),Z3458⟩,⟨Z567,(R u32 Z1608 32),(R (R u114 Z2589 114) u122 122),Z3713⟩,⟨Z943,(R u101 Z1896 101),(R u56 Z2875 56),Z3885⟩⟩,⟨⟨⟨Z88,Z4040,Z88,Z88⟩,(R u32 Z1190 32),(R (R Z2191 u44 44) u59 59),Z3246⟩,⟨(R u65 Z437 65),(R u21 Z1461 21),Z2380,Z3514⟩,⟨(R (R Z668 u69 69) u79 79),Z1712,Z2639,Z3757⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1936 101),(R u121 Z2941 121),(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1242 57),(R Z2222 u123 123),Z3319⟩,⟨Z471,(R u32 Z1511 32),Z2425,Z3570⟩,⟨(R u15 Z743 15),Z1784,(R u101 (R u85 Z2736 85) 101),Z3824⟩,⟨(R u85 Z1060 85),Z1983,(R (R Z3099 u122 122) u123 123),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3996,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1106 85),(R u57 Z2074 57),Z3166⟩,⟨⟨Z265,Z4148,Z265,Z265⟩,Z1331,Z2325,Z3408⟩,⟨(R Z509 u76 76),(R Z1550 u96 96),(R u112 Z2486 112),Z3660⟩,⟨(R Z908 u50 50),(R u37 Z1875 37),(R u56 Z2816 56),Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4021,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R (R Z2143 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨Z402,(R (R u91 Z1392 91) u123 123),Z2361,Z3491⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2594,Z3719⟩,⟨(R u91 Z967 91),Z1905,(R (R u56 Z2883 56) u64 64),Z3899⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4047,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1196 32),Z2197,(R Z3258 u123 123)⟩,⟨(R u65 Z447 65),(R u85 Z1481 85),(R u15 Z2398 15),Z3521⟩,⟨(R Z692 u16 16),(R u114 Z1755 114),(R Z2645 u123 123),Z3773⟩,⟨Z1036,(R u101 Z1940 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4100,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u121 Z1268 121),(R u112 Z2261 112),Z3325⟩,⟨Z475,(R u32 Z1515 32),(R u112 Z2467 112),Z3615⟩,⟨(R (R u15 Z748 15) u16 16),Z1809,Z2753,Z3829⟩,⟨(R u85 Z1065 85),(R u101 Z1988 101),Z3105,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1110 85),(R u121 Z2096 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z285,Z4153,Z285,Z285⟩,(R Z1339 u122 122),Z2339,Z3432⟩,⟨(R u15 Z517 15),(R u32 (R u15 Z1561 15) 32),(R u121 (R u114 Z2516 114) 121),Z3666⟩,⟨Z923,(R u37 Z1885 37),Z2850,Z3877⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1168 85),(R Z2164 u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨Z406,(R u91 Z1429 91),(R u112 Z2368 112),Z3500⟩,⟨(R u15 Z619 15),(R u37 (R u1 Z1666 1) 37),(R (R Z2616 u52 52) u59 59),Z3733⟩,⟨Z972,(R u37 Z1910 37),(R u57 Z2924 57),Z3905⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4082,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 Z1201 56),Z2205,(R Z3263 u123 123)⟩,⟨Z459,(R u85 Z1490 85),(R u15 Z2402 15),Z3557⟩,⟨Z700,Z1765,Z2682,Z3787⟩,⟨Z1040,(R u37 Z1959 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4117,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1288,(R u37 Z2284 37),Z3333⟩,⟨Z480,Z1519,(R u112 Z2473 112),Z3619⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),(R Z2778 u50 50),Z3835⟩,⟨(R u85 Z1073 85),(R u101 Z1998 101),(R u57 Z3117 57),Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3982,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1080 21),(R u56 (R u36 Z2030 36) 56),(R u121 Z3137 121)⟩,⟨⟨Z162,Z4123,Z162,Z162⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2304 101),Z3372⟩,⟨Z495,Z1536,(R u112 Z2478 112),Z3641⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1831 36),(R Z2803 u120 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4012,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),Z2112,Z3188⟩,⟨⟨(R Z323 u5 5),Z4160,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u91 Z1372 91),(R Z2351 u48 48),Z3439⟩,⟨(R u91 Z554 91),(R u91 Z1592 91),(R u114 Z2583 114),Z3708⟩,⟨Z930,(R u101 Z1892 101),(R u56 Z2862 56),Z3882⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,Z2170,Z3239⟩,⟨(R u1 Z421 1),(R u21 Z1452 21),Z2373,Z3509⟩,⟨Z651,(R u101 (R u65 Z1698 65) 101),Z2627,Z3749⟩,⟨Z1001,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4091,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1233 u96 96) u120 120),(R Z2219 u123 123),(R (R Z3312 u96 96) u120 120)⟩,⟨Z466,(R u32 Z1503 32),(R u112 Z2414 112),Z3566⟩,⟨Z722,(R u36 Z1774 36),(R u37 (R u21 Z2716 21) 37),Z3817⟩,⟨(R u21 Z1052 21),(R u37 Z1971 37),Z3096,(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3991,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1086 21),Z2064,(R u121 Z3150 121)⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4130,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,Z1325,(R u101 Z2317 101),Z3388⟩,⟨Z505,Z1546,(R u112 Z2483 112),Z3654⟩,⟨Z894,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u56 Z2813 56),Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4016,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1140 21),(R (R Z2140 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨(R Z379 u16 16),Z4167,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R u91 Z1389 91) u123 123),(R u112 Z2356 112),Z3467⟩,⟨(R (R Z586 u16 16) u28 28),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R u114 Z2591 114) u122 122),Z3715⟩,⟨Z946,(R u101 Z1898 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3886⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4043,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u56 (R u32 Z1191 32) 56),(R (R Z2193 u44 44) u59 59),Z3251⟩,⟨(R u65 Z441 65),(R u21 Z1464 21),Z2382,Z3515⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1723 36),(R Z2641 u123 123),Z3763⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1937 101),(R u121 Z2942 121),(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z139,Z4097,Z139,Z139⟩,(R u57 Z1245 57),(R u112 Z2250 112),Z3321⟩,⟨Z472,(R u32 Z1512 32),(R u112 Z2462 112),Z3602⟩,⟨(R (R u15 Z745 15) u16 16),Z1785,(R u101 (R u85 Z2742 85) 101),Z3826⟩,⟨(R u85 Z1061 85),(R u101 Z1985 101),(R (R Z3100 u122 122) u123 123),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3997,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1107 85),(R u57 Z2076 57),Z3167⟩,⟨⟨(R Z270 u5 5),Z4149,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1336 u122 122),Z2329,Z3412⟩,⟨Z512,Z1553,(R u112 Z2487 112),Z3661⟩,⟨Z920,(R u37 Z1876 37),Z2824,Z3874⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4023,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),Z2152,(R Z3210 u122 122)⟩,⟨Z403,(R (R u91 Z1393 91) u123 123),Z2362,Z3493⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2610,Z3721⟩,⟨Z969,(R u37 Z1906 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2198,(R Z3259 u123 123)⟩,⟨(R u65 Z449 65),(R u85 Z1482 85),Z2399,Z3522⟩,⟨(R Z694 u16 16),(R u114 Z1757 114),(R Z2646 u123 123),Z3774⟩,⟨Z1037,(R u101 Z1941 101),Z3052,(R Z3927 u76 76)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4101,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u121 Z1271 121),(R (R Z2273 u76 76) u100 100),Z3327⟩,⟨Z477,(R u32 Z1516 32),(R u112 Z2468 112),Z3616⟩,⟨(R (R u15 Z749 15) u16 16),Z1810,(R u56 Z2767 56),Z3830⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u57 Z3106 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1111 85),(R u121 Z2100 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z287,Z4156,Z287,Z287⟩,(R Z1340 u122 122),Z2346,Z3433⟩,⟨(R u15 Z519 15),(R u32 Z1562 32),(R u114 Z2574 114),Z3668⟩,⟨(R u114 Z924 114),(R u37 (R Z1888 u5 5) 37),Z2851,Z3878⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4029,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1169 85),(R Z2166 u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u1 Z408 1),Z1435,(R u112 Z2369 112),Z3501⟩,⟨(R u15 Z621 15),(R u37 (R u1 Z1672 1) 37),(R (R Z2618 u52 52) u59 59),Z3735⟩,⟨(R u91 Z980 91),(R u37 Z1911 37),(R u57 Z2925 57),Z3907⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4083,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2207,Z3291⟩,⟨Z460,(R u85 Z1493 85),(R Z2403 u48 48),Z3559⟩,⟨Z706,(R u36 Z1770 36),(R u114 Z2688 114),Z3789⟩,⟨Z1041,(R u37 Z1960 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z158,Z4118,Z158,Z158⟩,Z1293,(R u37 Z2285 37),Z3337⟩,⟨Z481,Z1520,(R u112 Z2474 112),Z3620⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1815 u100 100),(R u114 Z2796 114),Z3854⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R u57 Z3118 57),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1081 21),(R u112 Z2046 112),(R u121 Z3138 121)⟩,⟨⟨Z173,Z4126,Z173,Z173⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2310 101),Z3375⟩,⟨Z502,Z1543,(R u112 Z2479 112),Z3649⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2806,Z3862⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4013,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),Z2117,Z3192⟩,⟨⟨Z333,Z4161,Z333,Z333⟩,(R u91 Z1373 91),(R Z2352 u48 48),Z3445⟩,⟨(R u91 Z558 91),(R u91 Z1597 91),(R u114 Z2586 114),Z3710⟩,⟨Z936,(R u101 Z1894 101),(R u56 Z2863 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4037,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1187 32),Z2181,Z3241⟩,⟨Z429,(R u21 Z1455 21),Z2374,Z3510⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 (R u65 Z1703 65) 101),Z2630,Z3752⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1934 101),(R u121 Z2939 121),Z3917⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1234 u96 96) u120 120),(R Z2220 u123 123),Z3317⟩,⟨Z469,(R u32 Z1504 32),(R u112 Z2416 112),Z3568⟩,⟨Z723,(R u36 Z1775 36),(R u37 (R u21 Z2719 21) 37),Z3818⟩,⟨(R u21 Z1057 21),(R u37 Z1972 37),Z3097,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1103 85),(R u57 Z2067 57),Z3155⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4131,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,Z1326,(R u101 Z2320 101),Z3399⟩,⟨(R Z506 u76 76),(R Z1547 u96 96),(R u112 Z2484 112),Z3656⟩,⟨Z897,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u56 Z2814 56),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4017,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),(R (R Z2141 u44 44) u58 58),(R Z3206 u122 122)⟩,⟨Z400,(R (R u91 Z1390 91) u123 123),(R u112 Z2358 112),Z3488⟩,⟨(R (R Z587 u16 16) u44 44),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u114 Z2592 114) u122 122),Z3716⟩,⟨(R Z957 u27 27),(R u101 Z1901 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4044,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1193 32),(R (R Z2194 u44 44) u59 59),Z3252⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),Z2394,Z3517⟩,⟨Z671,(R u36 Z1727 36),(R Z2642 u123 123),Z3765⟩,⟨Z1026,(R u101 Z1938 101),(R u121 Z2943 121),(R Z3922 u76 76)⟩⟩,⟨⟨⟨Z141,Z4098,Z141,Z141⟩,(R Z1256 u27 27),Z2252,Z3322⟩,⟨Z473,(R u32 Z1513 32),(R u112 Z2464 112),Z3613⟩,⟨(R (R u15 Z746 15) u16 16),Z1791,(R u101 (R u85 Z2745 85) 101),Z3827⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R (R Z3101 u122 122) u123 123),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3998,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R u57 Z2080 57),Z3168⟩,⟨⟨(R Z272 u5 5),Z4151,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1337 u122 122),Z2335,Z3415⟩,⟨(R u15 Z513 15),(R u32 (R u15 Z1556 15) 32),Z2488,Z3663⟩,⟨Z921,(R u37 Z1879 37),Z2832,Z3875⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4024,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),Z2154,Z3211⟩,⟨Z404,(R u91 Z1422 91),(R u112 Z2366 112),Z3495⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2613,Z3722⟩,⟨(R u91 Z970 91),(R u37 Z1907 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4049,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1199 32),Z2200,(R Z3260 u123 123)⟩,⟨(R u65 Z450 65),(R u85 Z1487 85),(R u15 Z2400 15),Z3524⟩,⟨(R Z697 u16 16),(R u114 Z1758 114),(R u114 Z2675 114),Z3784⟩,⟨Z1038,Z1957,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z155,Z4102,Z155,Z155⟩,(R u121 (R u91 Z1274 91) 121),Z2276,Z3328⟩,⟨Z478,Z1517,(R u112 Z2470 112),Z3617⟩,⟨(R u112 Z818 112),Z1811,(R u56 Z2768 56),Z3832⟩,⟨(R u85 Z1068 85),(R u101 Z1996 101),(R u57 Z3111 57),Z3954⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u85 Z1112 85),(R u121 Z2102 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z288,Z4157,Z288,Z288⟩,(R u91 Z1368 91),Z2347,Z3434⟩,⟨Z521,(R u32 (R u15 Z1563 15) 32),(R u114 Z2577 114),Z3670⟩,⟨(R u114 Z925 114),(R u101 Z1889 101),Z2852,Z3879⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4031,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),(R Z2167 u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u1 Z411 1),(R (R Z1446 u76 76) u96 96),(R u112 Z2370 112),Z3505⟩,⟨(R u15 Z622 15),(R u37 (R u1 Z1677 1) 37),(R (R Z2619 u52 52) u59 59),Z3742⟩,⟨(R u91 Z982 91),(R u37 Z1913 37),(R u57 Z2926 57),Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,Z2211,(R u112 Z3293 112)⟩,⟨Z462,Z1496,(R u112 Z2409 112),Z3560⟩,⟨Z709,(R u36 Z1771 36),(R (R Z2698 u100 100) u120 120),Z3791⟩,⟨(R u21 Z1044 21),(R u37 Z1961 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4119,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1294,(R u37 Z2287 37),Z3339⟩,⟨Z484,Z1525,(R u112 Z2475 112),Z3632⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1819 36),(R u114 Z2797 114),Z3858⟩,⟨Z1076,Z2011,(R u57 Z3124 57),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3984,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1083 21),(R u112 Z2052 112),(R u121 Z3143 121)⟩,⟨⟨Z179,Z4127,Z179,Z179⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2313 101),Z3378⟩,⟨Z503,Z1544,(R u112 Z2480 112),Z3652⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u36 Z1841 36) u52 52),(R u56 Z2811 56),Z3863⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4014,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1132 21),Z2135,Z3193⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4165,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u91 Z1375 91),(R Z2353 u48 48),Z3456⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1603 u79 79) u96 96),(R (R u114 Z2588 114) u122 122),Z3712⟩,⟨Z942,(R u101 Z1895 101),(R u56 Z2869 56),Z3884⟩⟩,⟨⟨⟨Z87,Z4039,Z87,Z87⟩,(R u56 Z1189 56),Z2188,Z3245⟩,⟨(R u65 Z434 65),(R u21 Z1458 21),Z2375,Z3512⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 (R u65 Z1704 65) 101),Z2636,Z3756⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1935 101),(R u121 Z2940 121),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1235,(R Z2221 u123 123),Z3318⟩,⟨Z470,Z1507,Z2420,Z3569⟩,⟨(R u15 Z736 15),Z1782,(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1974 37),Z3098,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3995,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1104 85),(R u57 Z2070 57),Z3158⟩,⟨⟨Z247,Z4132,Z247,Z247⟩,Z1328,(R u101 Z2322 101),Z3401⟩,⟨(R Z507 u76 76),(R Z1548 u96 96),(R u112 Z2485 112),Z3658⟩,⟨(R Z906 u50 50),(R u37 Z1873 37),(R u56 Z2815 56),Z3872⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),(R Z2142 u58 58),(R Z3207 u122 122)⟩,⟨Z401,(R (R u91 Z1391 91) u123 123),(R u112 Z2359 112),Z3489⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u114 Z2593 114) u122 122),Z3718⟩,⟨(R Z962 u27 27),(R u101 (R Z1904 u69 69) 101),(R u56 (R Z2882 u52 52) 56),Z3896⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4045,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 Z1195 56),(R (R Z2195 u44 44) u59 59),Z3257⟩,⟨(R u65 Z446 65),(R u85 Z1478 85),(R u15 Z2395 15),Z3519⟩,⟨Z688,(R Z1737 u50 50),(R Z2644 u123 123),Z3769⟩,⟨Z1032,(R u101 Z1939 101),(R u121 Z2944 121),(R Z3923 u76 76)⟩⟩,⟨⟨⟨Z149,Z4099,Z149,Z149⟩,(R u121 (R u91 Z1265 91) 121),(R u112 Z2255 112),Z3323⟩,⟨Z474,(R u32 Z1514 32),(R u112 Z2466 112),Z3614⟩,⟨(R (R u15 Z747 15) u16 16),Z1808,(R u101 (R u85 Z2746 85) 101),Z3828⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R (R Z3102 u122 122) u123 123),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),(R u121 Z2093 121),Z3178⟩,⟨⟨Z284,Z4152,Z284,Z284⟩,(R Z1338 u122 122),Z2336,Z3417⟩,⟨Z516,(R u32 Z1557 32),(R Z2511 u50 50),Z3665⟩,⟨(R u114 Z922 114),(R u37 Z1882 37),Z2849,Z3876⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4027,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),Z2156,Z3231⟩,⟨Z405,(R u91 Z1424 91),(R u112 Z2367 112),Z3496⟩,⟨Z618,Z1659,(R (R Z2615 u52 52) u59 59),Z3724⟩,⟨(R u91 Z971 91),(R u37 Z1908 37),(R u57 Z2923 57),Z3904⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4081,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 (R u32 Z1200 32) 56),Z2201,(R Z3262 u123 123)⟩,⟨Z455,(R u85 Z1488 85),(R u15 Z2401 15),Z3525⟩,⟨Z698,(R Z1760 u100 100),(R u114 Z2677 114),Z3786⟩,⟨Z1039,Z1958,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4114,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u121 (R u91 Z1277 91) 121),(R u37 Z2278 37),Z3331⟩,⟨Z479,Z1518,(R u112 Z2472 112),Z3618⟩,⟨Z830,(R Z1813 u100 100),(R u56 Z2769 56),Z3833⟩,⟨(R u85 Z1069 85),(R u101 Z1997 101),(R u57 Z3112 57),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4008,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1128,(R u121 Z2106 121),(R Z3183 u58 58)⟩,⟨⟨Z293,Z4158,Z293,Z293⟩,(R u91 Z1369 91),Z2348,Z3436⟩,⟨(R u15 Z525 15),(R u15 Z1569 15),(R u114 Z2579 114),Z3680⟩,⟨(R u114 Z927 114),(R u101 Z1890 101),(R Z2855 u120 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1171 85),(R Z2168 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u1 Z414 1),Z1447,(R u112 Z2371 112),Z3506⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1678 1) 37),(R Z2620 u59 59),Z3746⟩,⟨Z985,(R u37 Z1915 37),(R u57 Z2927 57),Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4089,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1220,Z2214,(R u112 Z3296 112)⟩,⟨Z463,Z1500,(R u112 Z2411 112),Z3563⟩,⟨Z719,(R u36 Z1772 36),Z2700,Z3792⟩,⟨(R u21 Z1046 21),(R u37 Z1969 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4121,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1296,(R u37 Z2290 37),Z3341⟩,⟨Z491,Z1532,(R u112 Z2476 112),Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1822 36),(R u114 Z2798 114),Z3859⟩,⟨(R u21 Z1077 21),(R u56 (R u36 Z2017 36) 56),Z3129,Z3960⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
