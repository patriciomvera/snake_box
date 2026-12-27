import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2739529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (lf 1368227) (lf 56629748359175) (lf 13208364209366475784230)) (node (node (lf 92918464454791) (lf 100066027552796) (lf 92918464454791) (lf 92918464454791)) (lf 128105521160357) (lf 14832771277) (lf 202317522370608)) (node (node (lf 10403111059) (lf 16644472884) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 14698569875) (lf 3227907)) (node (node (lf 101715094462601) (lf 15435915366) (lf 101715094462601) (lf 101715094462601)) (lf 1126004372998078618) (lf 12913153249393756520526) (lf 3227973))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (lf 125906229469349) (lf 7896134315035445444742) (lf 128108608659625)) (node (node (lf 7379454317793297612932) (lf 12080930868) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1925307) (lf 7449731087) (lf 1728691)) (node (node (lf 10537312403) (lf 13423370312) (lf 10537312403) (lf 10537312403)) (lf 1387137825643986964) (lf 1540282755446259734) (lf 3457297)) (node (lf 981886983818403986) (lf 4228341815) (lf 17114587343) (lf 3260747))) (node (node (node (lf 1543577607) (lf 109960827043856) (lf 1543577607) (lf 1543577607)) (lf 56628540203047) (lf 128106595147913) (lf 1958123)) (node (node (lf 96216999387271) (lf 1335403) (lf 96216999387271) (lf 96216999387271)) (lf 7449485359) (lf 6510223439) (lf 17114816699)) (node (node (lf 30238247673863) (lf 17046683715) (lf 30238247673863) (lf 30238247673863)) (lf 105015777091763) (lf 14832853147) (lf 3375401)) (node (lf 14966595739) (lf 516145) (lf 141302345375905) (lf 3293533))) (node (node (node (lf 7305658333200028598407) (lf 10201096216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322024707362447522) (lf 1925325) (lf 7449927759)) (node (node (lf 114909770817677) (lf 126455112319016) (lf 114909770817677) (lf 114909770817677)) (lf 3288719401) (lf 123709085556881) (lf 141304358756543)) (node (node (lf 118209782145171) (lf 16644751446) (lf 118209782145171) (lf 118209782145171)) (lf 101716973658265) (lf 15101305051) (lf 3359031)) (node (lf 10805813401) (lf 11953940561512599404548) (lf 1603336999258325028) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3391859) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 98531217785703672605851654) (lf 128108608413863)) (node (node (lf 110512261111943) (lf 117658213859356) (lf 110512261111943) (lf 110512261111943)) (lf 8560118005452542083208) (lf 15906480325) (lf 1007715)) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405331) (lf 14832672917) (lf 3326211)) (node (node (lf 720660063086346376) (lf 139653412798566) (lf 720660063086346376) (lf 720660063086346376)) (lf 8389091381) (lf 123710025162959) (lf 3227975))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (lf 125905692565637) (lf 44535120453701) (lf 136904835899593)) (node (node (lf 86321394720901) (lf 1597603) (lf 86321394720901) (lf 86321394720901)) (lf 401453) (lf 16040730831) (lf 140754200363192)) (node (node (lf 10537345173) (lf 15033983072) (lf 10537345173) (lf 10537345173)) (lf 101716973625493) (lf 122060220809366) (lf 3293461)) (node (lf 86322065875085) (lf 8523341871) (lf 1585320401457348688) (lf 3359055))) (node (node (node (lf 2617434119) (lf 126453501706256) (lf 2617434119) (lf 2617434119)) (lf 88859811120685952352403462) (lf 128107132035209) (lf 8389501029)) (node (node (lf 113811198713999) (lf 1015843) (lf 113811198713999) (lf 113811198713999)) (lf 7449600047) (lf 6510223437) (lf 8389501021)) (node (node (lf 47832446984199) (lf 125357748158536) (lf 47832446984199) (lf 47832446984199)) (lf 105015642742935) (lf 16846119067) (lf 3506473)) (node (lf 10403111055) (lf 581699) (lf 9445746397716005126304) (lf 3408225))) (node (node (node (lf 40134925950983) (lf 123155503644696) (lf 40134925950983) (lf 40134925950983)) (lf 22542605918217) (lf 1794243) (lf 69826438291535)) (node (node (lf 6493974569610265067656) (lf 11275305000) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703017) (lf 1008921229322190992) (lf 1153061709118554302)) (node (node (lf 118209782145159) (lf 126458870415456) (lf 118209782145159) (lf 118209782145159)) (lf 833265998702641304) (lf 15101304989) (lf 3506487)) (node (lf 15100813465) (lf 15369576645) (lf 128108474179749) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 92919001325701) (lf 10469859356) (lf 92919001325701) (lf 92919001325701)) (lf 876603) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 15944596496389) (lf 125356540198966) (lf 15944596496389) (lf 15944596496389)) (lf 12148170899) (lf 120960373522580) (lf 3514795)) (node (node (lf 828750302635262088) (lf 1925244) (lf 828750302635262088) (lf 828750302635262088)) (lf 1024053) (lf 15101321423) (lf 3408201))) (node (node (node (lf 10000375941) (lf 83572547584016) (lf 10000375941) (lf 10000375941)) (lf 8412526037914533249156) (lf 12101424440460528091144) (lf 1117020816129425576)) (node (node (lf 95118293049477) (lf 14362632278) (lf 95118293049477) (lf 95118293049477)) (lf 11879686309) (lf 13893165199) (lf 2056315)) (node (node (lf 99516339626117) (lf 15436636262) (lf 99516339626117) (lf 99516339626117)) (lf 99517749035156) (lf 1794139) (lf 3473689)) (node (lf 121506572181645) (lf 12819325111) (lf 193520556802128) (lf 3408215))) (node (node (node (lf 10134560903) (lf 9664692240) (lf 10134560903) (lf 10134560903)) (lf 100616656707719) (lf 1044945627757707400) (lf 8389500973)) (node (node (lf 927837190414786694) (lf 98967321215016) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 5436416017) (lf 1720444884832075870)) (node (node (lf 10268893319) (lf 16644636744) (lf 10268893319) (lf 10268893319)) (lf 855785096552431766) (lf 53332555816989) (lf 3244331)) (node (lf 12819030159) (lf 1630403) (lf 6913040483) (lf 3514795))) (node (node (node (lf 40134925950981) (lf 15771828248) (lf 40134925950981) (lf 40134925950981)) (lf 1333088032240467976) (lf 5436448837) (lf 140203773452463)) (node (node (lf 7674638256168252850312) (lf 13087703092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 401449) (lf 6107619411) (lf 141304358969569)) (node (node (lf 1261021641035644936) (lf 15033401440) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 483379) (lf 1826911) (lf 3375425)) (node (lf 123705863938193) (lf 13758931077) (lf 1062975421309026468) (lf 3211631)))) (node (node (node (node (lf 873787397950718084) (lf 3391869) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517413531813) (lf 118211393151111) (lf 1071984270166769830)) (node (node (lf 110512261177481) (lf 139648446742556) (lf 110512261177481) (lf 110512261177481)) (lf 1925293) (lf 6375989319) (lf 2056403)) (node (node (lf 86321931657363) (lf 16644489270) (lf 86321931657363) (lf 86321931657363)) (lf 6863008549520194945170) (lf 52232641372183) (lf 3227913)) (node (node (lf 14698127515) (lf 17047683198) (lf 14698127515) (lf 14698127515)) (lf 8389042221) (lf 17114587355) (lf 3539273))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 30239321546759) (lf 114912455614661) (lf 909419)) (node (node (lf 918828892453707908) (lf 15302156388) (lf 918828892453707908) (lf 918828892453707908)) (lf 15906218125) (lf 8781650092566125265038) (lf 8523833435)) (node (node (lf 6641530511650192507012) (lf 2031683) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1396149973036711974) (lf 104576584825608357357961242) (lf 3178789)) (node (lf 990879889489084556) (lf 140200551833775) (lf 141302345490593) (lf 3539287))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 13355835527) (lf 13355835527)) (lf 127005875364007) (lf 12175328519692063703106) (lf 130307833233612)) (node (node (lf 114908697059469) (lf 109962437656616) (lf 114908697059469) (lf 114908697059469)) (lf 16040583343) (lf 114912858284177) (lf 141304358985967)) (node (node (lf 118207768879239) (lf 125358687682646) (lf 118207768879239) (lf 118207768879239)) (lf 136901614297269) (lf 68725987057693) (lf 3309875)) (node (lf 999903581619568790) (lf 55530505183301) (lf 55531981545509) (lf 3424613))) (node (node (node (lf 40134926082057) (lf 10469269532) (lf 40134926082057) (lf 40134926082057)) (lf 101716705222823) (lf 7315497029) (lf 1144045712696787118)) (node (node (lf 10134659219) (lf 125356405981236) (lf 10134659219) (lf 10134659219)) (lf 97318390276241) (lf 1794259) (lf 17249009888)) (node (node (lf 153933305774088) (lf 15772450916) (lf 153933305774088) (lf 153933305774088)) (lf 12819325083) (lf 69825498701911) (lf 3506497)) (node (lf 319523) (lf 47834058006599) (lf 1612349146651181126) (lf 3375473))))) (node (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (lf 1466531) (lf 56630687948871) (lf 131407277777123)) (node (node (lf 110510650499207) (lf 10469531676) (lf 110510650499207) (lf 110510650499207)) (lf 128104447385737) (lf 15906513101) (lf 1657385143260282928)) (node (node (lf 12013723795) (lf 12080611380) (lf 12013723795) (lf 12013723795)) (lf 3691421747) (lf 14832787653) (lf 3252619)) (node (node (lf 101715631349909) (lf 15772467302) (lf 101715631349909) (lf 101715631349909)) (lf 483381) (lf 123710025195735) (lf 3293509))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 8486430125394151096454) (lf 136904835915977)) (node (node (lf 7379454317793767399558) (lf 12214255651) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1053944579064430754) (lf 100949364644900102929432590) (lf 137454121795762)) (node (node (lf 12147925139) (lf 14362001475) (lf 12147925139) (lf 12147925139)) (lf 101716973740197) (lf 12617996332616565440534) (lf 3522833)) (node (lf 1286173) (lf 8523341883) (lf 9371954918371161194702) (lf 3293515))) (node (node (node (lf 2617319431) (lf 117657408552976) (lf 2617319431) (lf 2617319431)) (lf 56628540137479) (lf 128107132035269) (lf 1925347)) (node (node (lf 113809185431687) (lf 1925283) (lf 113809185431687) (lf 113809185431687)) (lf 4228243495) (lf 53331750412305) (lf 16846119099)) (node (node (lf 47830433718279) (lf 17047249022) (lf 47830433718279) (lf 47830433718279)) (lf 101717107957927) (lf 16846151899) (lf 3408169)) (node (lf 12819112087) (lf 21475344432) (lf 1153045214564942032) (lf 3211615))) (node (node (node (lf 1122313) (lf 13087473688) (lf 1122313) (lf 1122313)) (lf 8486285992611741450374) (lf 1695939) (lf 7449927727)) (node (node (lf 114910844559501) (lf 11275165736) (lf 114910844559501) (lf 114910844559501)) (lf 3288719401) (lf 123709085524113) (lf 140204578824415)) (node (node (lf 12282159239) (lf 14362312790) (lf 12282159239) (lf 12282159239)) (lf 136901614280873) (lf 123709890977949) (lf 3408183)) (node (lf 10805813393) (lf 13758963909) (lf 1603340847750348836) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 118211393167559) (lf 131407143526599)) (node (node (lf 84122371432581) (lf 123155772080156) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123400) (lf 13758931085) (lf 1007699)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 92484965266054652776169490) (lf 14765670596) (lf 3350935)) (node (node (lf 828750302635278484) (lf 2031723) (lf 828750302635278484) (lf 828750302635278484)) (lf 8389091357) (lf 140202833862871) (lf 3293511))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 125906229436549) (lf 40136939708425) (lf 136904835899561)) (node (node (lf 95117487743109) (lf 13422362659) (lf 95117487743109) (lf 95117487743109)) (lf 7315267629) (lf 14027448463) (lf 17181909176)) (node (node (lf 99516071190661) (lf 15301640259) (lf 99516071190661) (lf 99516071190661)) (lf 101167217918116) (lf 118211594469526) (lf 3375385)) (node (lf 121506572230797) (lf 69823216705591) (lf 193520556818524) (lf 3211601))) (node (node (node (lf 4764917767) (lf 9664552976) (lf 4764917767) (lf 4764917767)) (lf 100617059377319) (lf 1044949476249747652) (lf 7315693645)) (node (node (lf 11745222791) (lf 1335420) (lf 11745222791) (lf 11745222791)) (lf 11879702695) (lf 53331750395921) (lf 1711436586065690716)) (node (node (lf 10268893331) (lf 126457259802696) (lf 10268893331) (lf 10268893331)) (lf 855785096552530086) (lf 9224371956933029675162) (lf 3522857)) (node (lf 12819062935) (lf 680003) (lf 1153045214564843680) (lf 3440993))) (node (node (node (lf 40133315338245) (lf 125354526933016) (lf 40133315338245) (lf 40133315338245)) (lf 26940786663433) (lf 1925339) (lf 69826438291503)) (node (node (lf 7674566190327676371080) (lf 139649252048936) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703017) (lf 1008921229322158224) (lf 1153061709118423230)) (node (node (lf 7896026202252887867526) (lf 15033262176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1116994424628641944) (lf 123709890863261) (lf 3522871)) (node (lf 15100813457) (lf 13490495621) (lf 1062977070778040516) (lf 3539303)))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (lf 55528894275589) (lf 118210990497927) (lf 1071984270166999238)) (node (node (lf 110511187370117) (lf 15771861020) (lf 110511187370117) (lf 110511187370117)) (lf 10994736881380318609442) (lf 1695823) (lf 679987)) (node (node (lf 29139004497941) (lf 126456051843126) (lf 29139004497941) (lf 29139004497941)) (lf 12550856883) (lf 14765555860) (lf 3547567)) (node (node (lf 1270046982634954770) (lf 17046683755) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 368669) (lf 17114603743) (lf 3424585))) (node (node (node (lf 11074117765) (lf 85771570872336) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 1477220814650114056) (lf 1049465172316979368)) (node (node (lf 112710479093893) (lf 15033172003) (lf 112710479093893) (lf 112710479093893)) (lf 15906250925) (lf 16040845519) (lf 8523849851)) (node (node (lf 10537312389) (lf 1925187) (lf 10537312389) (lf 10537312389)) (lf 101167217803412) (lf 6376104027) (lf 3490073)) (node (lf 720662262378037388) (lf 140200551866551) (lf 141302345490653) (lf 3424599))) (node (node (node (lf 11208302727) (lf 139647641436176) (lf 11208302727) (lf 11208302727)) (lf 127005875314855) (lf 1044949476249747592) (lf 68726792429645)) (node (node (lf 1187857) (lf 100066832859176) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 6510223377) (lf 1720444884832075838)) (node (node (lf 12282175639) (lf 13422788680) (lf 12282175639) (lf 12282175639)) (lf 855784546461073558) (lf 68725718605853) (lf 3260715)) (node (lf 14966841495) (lf 1728707) (lf 15504023779) (lf 3539297))) (node (node (node (lf 22541666230281) (lf 16644243480) (lf 22541666230281) (lf 22541666230281)) (lf 1333091880732508168) (lf 6241787981) (lf 131407143362735)) (node (node (lf 7674638256168252833928) (lf 109963242962996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288670225) (lf 5839151123) (lf 17249059064)) (node (node (lf 153933305790484) (lf 139653010145376) (lf 153933305790484) (lf 153933305790484)) (lf 1007675) (lf 53332690034775) (lf 3408193)) (node (lf 123705863905425) (lf 15369543813) (lf 1062977070777794724) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 95119098552453) (lf 127007486173319) (lf 1071983720075411622)) (node (node (lf 110512261243017) (lf 11274616867) (lf 110512261243017) (lf 110512261243017)) (lf 1532079) (lf 7449731143) (lf 2056371)) (node (node (lf 99516071190675) (lf 12214829110) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 1540282755446358086) (lf 3326217)) (node (node (lf 120407060603027) (lf 17046683772) (lf 120407060603027) (lf 120407060603027)) (lf 8389042205) (lf 140202699579599) (lf 3162443))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 128106595147973) (lf 876643)) (node (node (lf 1171471) (lf 15435874339) (lf 1171471) (lf 1171471)) (lf 1062946280693858444) (lf 1712209) (lf 8523833403)) (node (node (lf 1237015) (lf 2031811) (lf 1237015) (lf 1237015)) (lf 1396149973036711958) (lf 14967087323) (lf 3211559)) (node (lf 990878240020267148) (lf 17114325175) (lf 141302345474257) (lf 3359067))) (node (node (node (lf 11208417415) (lf 92369177608216) (lf 11208417415) (lf 11208417415)) (lf 127005338427527) (lf 1695949) (lf 130307833036972)) (node (node (lf 114908697059465) (lf 117659019165736) (lf 114908697059465) (lf 114908697059465)) (lf 16040452239) (lf 123709085573265) (lf 141304358985919)) (node (node (lf 118209782161559) (lf 126458199326806) (lf 118209782161559) (lf 118209782161559)) (lf 101717107875993) (lf 68725718491165) (lf 3391797)) (node (lf 999903581619568782) (lf 42336097181701) (lf 59930162274341) (lf 3457381))) (node (node (node (lf 79791760533807327459983364) (lf 10940022812) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 101716168335497) (lf 7315628109) (lf 7449976913)) (node (node (lf 10403094675) (lf 126455917625396) (lf 10403094675) (lf 10403094675)) (lf 97318457409704) (lf 1728659) (lf 3162371)) (node (node (lf 101715094462613) (lf 16644866148) (lf 101715094462613) (lf 101715094462613)) (lf 16845889723) (lf 69825498701903) (lf 3522881)) (node (lf 417827) (lf 56630151028807) (lf 1612349146651181094) (lf 3408241))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3539313) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1859747) (lf 56630687883271) (lf 128108608643271)) (node (node (lf 92919001325703) (lf 13087506460) (lf 92919001325703) (lf 92919001325703)) (lf 6789194545579406164104) (lf 14027432077) (lf 202317522141232)) (node (node (lf 14161207443) (lf 139650057355316) (lf 14161207443) (lf 14161207443)) (lf 3557187603) (lf 14832787605) (lf 3260675)) (node (node (lf 101715094446217) (lf 16644882534) (lf 101715094446217) (lf 101715094446217)) (lf 483357) (lf 140202833862875) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 99517413499013) (lf 8486466157489704943750) (lf 136904835915945)) (node (node (lf 7379454317793767399556) (lf 12215148598) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1417261) (lf 14027448519) (lf 141303956185273)) (node (node (lf 86321931657349) (lf 14362894422) (lf 86321931657349) (lf 86321931657349)) (lf 101716973740181) (lf 122609976533143) (lf 3227925)) (node (lf 6241361941) (lf 4228309039) (lf 1843297) (lf 3342667))) (node (node (node (lf 4764803079) (lf 123154966773776) (lf 4764803079) (lf 4764803079)) (lf 88858040197222780681601030) (lf 114912455598217) (lf 2056427)) (node (node (lf 11745239183) (lf 2031651) (lf 11745239183) (lf 11745239183)) (lf 7449468967) (lf 53331750395977) (lf 1144052309766652090)) (node (node (lf 47832447000599) (lf 117661166649416) (lf 47832447000599) (lf 47832447000599)) (lf 105015777091735) (lf 14967070875) (lf 3424553)) (node (lf 14966595735) (lf 1597507) (lf 1013431976714698912) (lf 3318163))) (node (node (node (lf 22541666164743) (lf 109961363914776) (lf 22541666164743) (lf 22541666164743)) (lf 1384489) (lf 1794255) (lf 8523735119)) (node (node (lf 114909770817673) (lf 15771959336) (lf 114909770817673) (lf 114909770817673)) (lf 3288719377) (lf 1008921229322191048) (lf 140204578824383)) (node (node (lf 14429642887) (lf 139652339056726) (lf 14429642887) (lf 14429642887)) (lf 136901614280857) (lf 14832853149) (lf 3424567)) (node (lf 15100813469) (lf 125907840344261) (lf 128108474425509) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 127007486189767) (lf 131407143526567)) (node (node (lf 92918464454789) (lf 125354795368476) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034107016) (lf 15906611405) (lf 1007667)) (node (node (lf 15944596496403) (lf 117659958689846) (lf 15944596496403) (lf 15944596496403)) (lf 12282405043) (lf 14765670548) (lf 3416479)) (node (node (lf 828746454143238280) (lf 2031851) (lf 828746454143238280) (lf 828746454143238280)) (lf 434221) (lf 15101321431) (lf 3342663))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 6641602578041397330052) (lf 1477224663142154308) (lf 128108474212521)) (node (node (lf 95118293082253) (lf 13423108168) (lf 95118293082253) (lf 95118293082253)) (lf 368677) (lf 14966972615) (lf 16712007864)) (node (node (lf 10268876933) (lf 15302418532) (lf 10268876933) (lf 10268876933)) (lf 101167217918100) (lf 122060220711062) (lf 3408153)) (node (lf 88521223348365) (lf 69823216672815) (lf 1585320401457348688) (lf 3244369))) (node (node (node (lf 4765048839) (lf 15771762704) (lf 4765048839) (lf 4765048839)) (lf 96218610196615) (lf 936859236700815496) (lf 7315693613)) (node (node (lf 13892706439) (lf 17046683683) (lf 13892706439) (lf 13892706439)) (lf 12819243183) (lf 6510223433) (lf 2089087)) (node (node (lf 100615582834835) (lf 13422649416) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552530070) (lf 1810525) (lf 3162411)) (node (lf 14966546583) (lf 811075) (lf 1153045214430625952) (lf 3473761))) (node (node (node (lf 22541666164741) (lf 126454038577176) (lf 22541666164741) (lf 22541666164741)) (lf 10920688686960707141640) (lf 1053962173398220994) (lf 110621361574202983892762670)) (node (node (lf 7674638247921714299016) (lf 100067638165556) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 401453) (lf 1008921229187940496) (lf 1153061708313116862)) (node (node (lf 1253401) (lf 15772418144) (lf 1253401) (lf 1253401)) (lf 1116994424494424216) (lf 14832738461) (lf 3277119)) (node (lf 88521223381137) (lf 125907571875973) (lf 1062977070778040484) (lf 3309933)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 88253503491431971867082756) (lf 127007083520135) (lf 1071984270166999206)) (node (node (lf 110512261111941) (lf 16644276252) (lf 110512261111941) (lf 110512261111941)) (lf 1433773) (lf 5436465223) (lf 1666398938913718322)) (node (node (lf 29138736029701) (lf 12214689846) (lf 29138736029701) (lf 29138736029701)) (lf 12282388627) (lf 1761367) (lf 3383707)) (node (node (lf 10537361555) (lf 17047576702) (lf 10537361555) (lf 10537361555)) (lf 1024045) (lf 140202699612375) (lf 3457353))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 13221601413) (lf 13221601413)) (lf 30239724216359) (lf 1477224663142154248) (lf 1925227)) (node (node (lf 112711552966797) (lf 15033720928) (lf 112711552966797) (lf 112711552966797)) (lf 11611185293) (lf 14966972559) (lf 8389615707)) (node (node (lf 12147990677) (lf 1597547) (lf 12147990677) (lf 12147990677)) (lf 1499191) (lf 6241869907) (lf 3522841)) (node (lf 8117288054694580748428) (lf 17114325179) (lf 123710025212065) (lf 3473751))) (node (node (node (lf 13355786375) (lf 85772107743256) (lf 13355786375) (lf 13355786375)) (lf 127004935774343) (lf 1044949476249731208) (lf 110016824868412175078228012)) (node (node (lf 44533509398537) (lf 11274838056) (lf 44533509398537) (lf 44533509398537)) (lf 11745419407) (lf 101553310987325458780586000) (lf 1720444884831944766)) (node (node (lf 14429659287) (lf 139651399532616) (lf 14429659287) (lf 14429659287)) (lf 101717107974313) (lf 68725987057741) (lf 3309867)) (node (lf 855771900466610318) (lf 1859779) (lf 8634112179769926238370) (lf 3375461))) (node (node (node (lf 40133852274697) (lf 10201563160) (lf 40133852274697) (lf 40133852274697)) (lf 1333091880732491784) (lf 7315529805) (lf 140203773255855)) (node (node (lf 1204243) (lf 117659824472116) (lf 1204243) (lf 1204243)) (lf 401425) (lf 6107586579) (lf 17249059040)) (node (node (lf 1261021641035644936) (lf 126459138850916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8254906427) (lf 69825498701915) (lf 3440961)) (node (lf 1008894837687255184) (lf 8412634141899923931268) (lf 1892455) (lf 3309935)))) (node (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (lf 125905692598437) (lf 127008023044231) (lf 136904835916005)) (node (node (lf 6198790635083801870468) (lf 11275624488) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1925295) (lf 5302181903) (lf 1859795)) (node (node (lf 10268876947) (lf 139650191573046) (lf 10268876947) (lf 10268876947)) (lf 3557187605) (lf 1540282755446358038) (lf 3293453)) (node (lf 12550627475) (lf 8388976669) (lf 14967038159) (lf 3195211))) (node (node (node (lf 7231862348606289805445) (lf 9664225296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56627600613383) (lf 110514274869385) (lf 1007723)) (node (node (lf 1216014783430647814) (lf 15436374118) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 3288719399) (lf 53331750412361) (lf 8255135803)) (node (node (lf 30238247673875) (lf 1015875) (lf 30238247673875) (lf 30238247673875)) (lf 1396146124410372118) (lf 14832853203) (lf 3227943)) (node (lf 990879889489035404) (lf 17114325167) (lf 123709890896033) (lf 3178845))) (node (node (node (lf 13355901063) (lf 98966247473176) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 1679555) (lf 1957999)) (node (node (lf 97316510998665) (lf 123156577386536) (lf 97316510998665) (lf 97316510998665)) (lf 8781505959783715618958) (lf 123709085556937) (lf 141304358887647)) (node (node (lf 12282159251) (lf 14362173526) (lf 12282159251) (lf 12282159251)) (lf 136901614297257) (lf 12839366271999406604316) (lf 3473717)) (node (lf 999903581619536014) (lf 55530236715013) (lf 1603340847750594628) (lf 3506533))) (node (node (node (lf 79791760605864921497911300) (lf 92369446043676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104447402121) (lf 100344827939109294114897932) (lf 7449747505)) (node (node (lf 12013707411) (lf 12080472116) (lf 12013707411) (lf 12013707411)) (lf 97318457376912) (lf 14698602707) (lf 3187075)) (node (node (lf 88520954929289) (lf 15301836900) (lf 88520954929289) (lf 88520954929289)) (lf 12550824091) (lf 69825364451415) (lf 3547567)) (node (lf 811043) (lf 56630687899719) (lf 1612345298024710182) (lf 3441009))))) (node (node (node (node (node (lf 1106053) (lf 3359091) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 98530627489893313900199942) (lf 131407277777095)) (node (node (lf 110511187370119) (lf 109961632350236) (lf 110511187370119) (lf 110511187370119)) (lf 8560081976655523119240) (lf 14832738501) (lf 202317387923504)) (node (node (lf 12013756563) (lf 12214362166) (lf 12013756563) (lf 12013756563)) (lf 3959873587) (lf 14161584277) (lf 3293443)) (node (node (lf 6789122479188201341064) (lf 15436054630) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1024059) (lf 15101321435) (lf 3211591))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 125906229502117) (lf 1646665) (lf 128108608430249)) (node (node (lf 9887652997286160605188) (lf 1335363) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 3288703013) (lf 14966989007) (lf 17181909224)) (node (node (lf 99516339658901) (lf 15033172035) (lf 99516339658901) (lf 99516339658901)) (lf 99517816152213) (lf 122060220809414) (lf 3277077)) (node (lf 88521223397525) (lf 8523341879) (lf 53332690051153) (lf 3457357))) (node (node (node (lf 2617368583) (lf 125353990062096) (lf 2617368583) (lf 2617368583)) (lf 88859811084653856798556166) (lf 128106595131529) (lf 1941613)) (node (node (lf 13892722831) (lf 2031779) (lf 13892722831) (lf 13892722831)) (lf 4228243471) (lf 5436448841) (lf 8389615709)) (node (node (lf 47832446984211) (lf 123158724870216) (lf 47832446984211) (lf 47832446984211)) (lf 101717107859607) (lf 14698569883) (lf 3457321)) (node (lf 12819112079) (lf 565315) (lf 1153045214564941984) (lf 3375457))) (node (node (node (lf 40133852209159) (lf 117657945423896) (lf 40133852209159) (lf 40133852209159)) (lf 26940786663461) (lf 1925327) (lf 8523735087)) (node (node (lf 114910844690577) (lf 16644374568) (lf 114910844690577) (lf 114910844690577)) (lf 401455) (lf 941365585509941392) (lf 1153061709118554334)) (node (node (lf 14429905047) (lf 125359358771296) (lf 14429905047) (lf 14429905047)) (lf 136901614182553) (lf 15101305037) (lf 3473719)) (node (lf 10805780625) (lf 112713432342661) (lf 125909316706469) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 113812943986823) (lf 127008828350631)) (node (node (lf 110510650499205) (lf 126454307012636) (lf 110510650499205) (lf 110510650499205)) (lf 385069) (lf 15906480269) (lf 811091)) (node (node (lf 29138736029715) (lf 123157516910646) (lf 29138736029715) (lf 29138736029715)) (lf 12550840499) (lf 14094467220) (lf 3449251)) (node (node (lf 828750302635278472) (lf 1015915) (lf 828750302635278472) (lf 828750302635278472)) (lf 434205) (lf 140202833862863) (lf 3375433))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 8412490009117514285188) (lf 12101424440460528091144) (lf 136904835670185)) (node (node (lf 112710479126669) (lf 14362001443) (lf 112710479126669) (lf 112710479126669)) (lf 892973) (lf 16040714439) (lf 140754200363192)) (node (node (lf 12147957909) (lf 15435874371) (lf 12147957909) (lf 12147957909)) (lf 828761849185206420) (lf 999917328870719638) (lf 3424537)) (node (lf 121506840682637) (lf 11732696719070832541742) (lf 193520556818512) (lf 3359063))) (node (node (node (lf 9597689991) (lf 16644177936) (lf 9597689991) (lf 9597689991)) (lf 127005338443943) (lf 8560226109437932765320) (lf 8389501005)) (node (node (lf 13892968591) (lf 17046986878) (lf 13892968591) (lf 13892968591)) (lf 11879702671) (lf 53331750363153) (lf 69826438225983)) (node (node (lf 118207768879251) (lf 15772221512) (lf 118207768879251) (lf 118207768879251)) (lf 828762948696850582) (lf 68725987057755) (lf 3195179)) (node (lf 14966841499) (lf 1614019) (lf 1859683) (lf 3490145))) (node (node (node (lf 40133852209157) (lf 10201423896) (lf 40133852209157) (lf 40133852209157)) (lf 1333091880732508196) (lf 1679437) (lf 140203773452495)) (node (node (lf 7674638256168252850316) (lf 12080144436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288670225) (lf 1728595) (lf 1148555359906676926)) (node (node (lf 13745439023113) (lf 16644833376) (lf 13745439023113) (lf 13745439023113)) (lf 516155) (lf 1008927827197264028) (lf 3350935)) (node (lf 123705863938201) (lf 15369609413) (lf 1044961022799544484) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (lf 88255274414894044026257412) (lf 127008023109831) (lf 1044962122311188646)) (node (node (lf 110511187435657) (lf 10469998620) (lf 110511187435657) (lf 110511187435657)) (lf 1532077) (lf 6376005711) (lf 2056419)) (node (node (lf 10182836931262867980292) (lf 15772074038) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12550824083) (lf 52232641470535) (lf 3178761)) (node (node (lf 12550643867) (lf 2031740) (lf 12550643867) (lf 12550643867)) (lf 1024029) (lf 14967070935) (lf 3490121))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (lf 56628003282983) (lf 1477224663142137864) (lf 893035)) (node (node (lf 918828891648401540) (lf 15301640227) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 16040714383) (lf 8389615675)) (node (node (lf 12147925125) (lf 1925315) (lf 12147925125) (lf 12147925125)) (lf 34638307581975) (lf 8255152219) (lf 3293467)) (node (lf 990879889489084564) (lf 12819292335) (lf 141302345490641) (lf 3490135))) (node (node (node (lf 11208351879) (lf 10200834072) (lf 11208351879) (lf 11208351879)) (lf 100617059360903) (lf 745549) (lf 130307497500845)) (node (node (lf 10035389090457605750792) (lf 13087604776) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 16040452263) (lf 123709085573321) (lf 1720444884026638398)) (node (node (lf 100615582834823) (lf 123159664394326) (lf 100615582834823) (lf 100615582834823)) (lf 101717107974297) (lf 53332555702301) (lf 3326251)) (node (lf 999887088542466190) (lf 1613893) (lf 1876069) (lf 3391845))) (node (node (node (lf 40134926016521) (lf 139648178307096) (lf 40134926016521) (lf 40134926016521)) (lf 101716168335525) (lf 6241755205) (lf 1076488969238724782)) (node (node (lf 1543675923) (lf 123157382692916) (lf 1543675923) (lf 1543675923)) (lf 97318524493969) (lf 1761491) (lf 141304291852512)) (node (node (lf 153933305790472) (lf 15301697636) (lf 153933305790472) (lf 153933305790472)) (lf 12819325107) (lf 53332690001999) (lf 3473729)) (node (lf 303139) (lf 1630279) (lf 61029808136231) (lf 3342703)))) (node (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (lf 99517145063557) (lf 8486466157489772093634) (lf 128108608659657)) (node (node (lf 7379454313395251101828) (lf 12080021539) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1532067) (lf 7449862223) (lf 1859763)) (node (node (lf 99516339626131) (lf 13422362691) (lf 99516339626131) (lf 99516339626131)) (lf 3557072917) (lf 1540278906820018198) (lf 3293455)) (node (lf 14698111123) (lf 1564735) (lf 17114587351) (lf 3244363))) (node (node (node (lf 1105927) (lf 13087408144) (lf 1105927) (lf 1105927)) (lf 30239724199943) (lf 114912455614601) (lf 1941739)) (node (node (lf 9731956871) (lf 1925155) (lf 9731956871) (lf 9731956871)) (lf 4228259887) (lf 5436465225) (lf 17114816731)) (node (node (lf 47830433718291) (lf 1597564) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 16846135515) (lf 3309863)) (node (lf 12819112091) (lf 1144019321196298414) (lf 141302345474209) (lf 3277149))) (node (node (node (lf 13356032135) (lf 100065759117336) (lf 13356032135) (lf 13356032135)) (lf 6715398561535624495238) (lf 1794253) (lf 8523735143)) (node (node (lf 114908697043081) (lf 125355600674856) (lf 114908697043081) (lf 114908697043081)) (lf 1450033) (lf 114912724066449) (lf 141304358887615)) (node (node (lf 14429642899) (lf 15772336214) (lf 14429642899) (lf 14429642899)) (lf 136901614297241) (lf 12839492372788972978204) (lf 3522869)) (node (lf 999903581216882830) (lf 11953832472922519257092) (lf 1603340847750594596) (lf 3539301))) (node (node (node (lf 84122371432583) (lf 98966515908636) (lf 84122371432583) (lf 84122371432583)) (lf 101716168319113) (lf 14027432133) (lf 202317522370640)) (node (node (lf 14161191059) (lf 15772057652) (lf 14161191059) (lf 14161191059)) (lf 97318323159184) (lf 14430134419) (lf 3195139)) (node (node (lf 101715631349911) (lf 139653278580836) (lf 101715631349911) (lf 101715631349911)) (lf 16845856923) (lf 69825364418639) (lf 3178821)) (node (lf 1351843) (lf 47833655336967) (lf 1612349146650951718) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f2a4cec3fd0a35 0x2686397899f9022 0x89419949a38b56 0xc341a642258262) (w 0x269e35986d4934b 0x1b524d4c2b50365 0x17425c49ab8d16 0xb34168859103ba)) (q (w 0x21c0498018935b 0x1f5e40d87d6935f 0x1ebc29049b18ff6 0x5dc4d9c72b0e2a) (w 0x2de24580b6936b 0x1eba4dbc59b0a4d 0x26ee3c789b9904a 0x1cac4dec8250ec1))) (q (q (w 0xc0c0b9833b137f 0x270e40d88189383 0x271e36589c58f92 0x194c2aa89c98b56) (w 0x34616d80d09397 0x1b4a4e6c69f0c29 0x30c07649cf8cbe 0x1b9a4e8c46d0172)) (q (w 0x26e439549d38d32 0xcea4ebc51d13ab 0x276e36a89d98d1a 0x1c3c38888290ed2) (w 0x11b24eec7b30f6e 0x14724efc5910b0e 0x48400c49e18d26 0x278e285850d0072)))) (q (q (q (w 0xcea4f2c6990a19 0x55429449e78606 0x27ae412882293d3 0x9fc19649ed902e) (w 0x277428e49ef8662 0x1624205852c93e3 0x27d61f5850e93e7 0x27e634c89f7826e)) (q (w 0x1b2c4fdc9c30ff5 0xd8c35649fd8cfe 0x28060f4818e93ff 0x1432501c5d10bf1) (w 0x20543ce4a05825e 0x282641287c6940f 0x28362d78a0b9046 0x201e38a88070d29))) (q (q (w 0x283e1b0836511cd 0x284627b859f0a51 0x284e3f388010f69 0x1aba50ac3bb06a1) (w 0x24644858a178c5e 0xeec1a64a1991a6 0x28761f484509437 0x1eba50fc62d0bd5)) (q (w 0x288e28d8a219412 0x1de43e7c7d10f9d 0x25845088998944b 0x28a6208852a944f) (w 0x1b42515c58d0a51 0x28be28d8a2d8d16 0x2402518c3e30a15 0x283e50788d106ce))))) (q (q (q (q (w 0x167c519c4130a59 0x28de1d386d4946b 0x1dc251cc363142d 0x26f43b84a3b904a) (w 0x28fe0f081d4947b 0x144a520c12f10fd 0x1d8419c4a4387c6 0x291e41287f8948b)) (q (w 0x4bc4764a498fc2 0x293631786ac9497 0xf0a527c12f1201 0x4bc4814a51947a) (w 0x2956097890494a7 0x1a1a52bc3e911f1 0x1f1c2d74a599362 0x1d543e287a294b7))) (q (q (w 0xd3a52ec29308b2 0xc441964a5f84a2 0x62531c12314c3 0x12845174a658246) (w 0x104c00c449d893a 0xa4c38587568943 0x28be09481888eaf 0x146a533c4f70a19)) (q (w 0xe7c1e14a699356 0x27a62cf89e894d7 0x2902536c1e10311 0x15b42364a418252) (w 0xc341964a6f8aca 0x16bc51283c294e3 0x114423f845294e7 0x29de40d875a94eb)))) (q (q (q (w 0x24ee463893b0031 0x144a53cc4130a55 0x29ee1f1856d0242 0x208a1d9c3b30545) (w 0x29f61e18a3b9476 0x14b2250c3d10941 0x20943f04a7f8b1a 0x1b52541c7d51503)) (q (w 0x1a841a74a858d72 0x1d563aa8292950f 0x2a260f485930b95 0x1a14523ca471045) (w 0x2a3652386d29517 0x11b2547c1350659 0x152a548c53b090e 0x7720cdc5010336))) (q (q (w 0x28ec4e74a938776 0x26ae4d5851c952b 0x2a5e38a87af1046 0x229254cc1270321) (w 0x2a6e1008203069e 0x2a7620b840d1289 0x2a7e443839712a5 0x2a8638a87610679)) (q (w 0x25524f1ca6f13c5 0x204440e4a6f8b3e 0x299609b8a649547 0x120422a802d0661) (w 0x11b400c83e30a26 0x2a9635084f909f6 0xc44553c53f0d45 0xfac1f1801908da)))))) (q (q (q (q (q (w 0x2994552850f0a1a 0xf8c0998512954b 0x13ec23680190ada 0x290a554c9e309f2) (w 0x13e42368aab8ada 0x144a556c12913c6 0x26bc1f184550902 0x26be27c84fb08da)) (q (w 0x14fc557c6ef0de9 0x14341f1846d0a76 0x26be1e889af0a1e 0x2ac6096811d0031) (w 0x6224d7c3d1135e 0x1fec3434ab3812e 0xfc429f856e956b 0x2ade287850d13c6))) (q (q (w 0x143255cc4f70a51 0x2ac4548c50f1522 0x4dc55b8aae9563 0xf44292815f0032) (w 0xe5c42a4ab789ee 0x13dc55885289577 0x21741ac885e9563 0xd7c1b288ec957b)) (q (w 0x15c451b4abd957a 0xce409d868d0a52 0x1c543b08823067e 0x2afe1d383c30ee2) (w 0x21aa560c3a70671 0x2b0e32386490bda 0x642562c38f10b9 0x20443ba4ac7824a)))) (q (q (q (w 0x15142d14ac98e8a 0x7740ea84ad1597 0x2ab62068aac959b 0x17c100840d135d) (w 0x17ba4d7c6110c12 0x1b0c3514acf87d2 0x2a961008aa48d87 0x10345548855158a)) (q (w 0x182402f820107a2 0x62562c8710c1e 0x1434294803901f2 0x13dc29f85430a16) (w 0x2b4626685b08a87 0x2174569c39110e9 0x1a1c1038ac295ab 0x2b5e26682f104de))) (q (q (w 0x278a56cc20704dd 0x8041e8842109ee 0xda43564adb80be 0x2b7e1eb842c95bb) (w 0x1c4441487b714d1 0xce43b287690e1e 0x142a534c3a70af2 0x10b41eb86cb0a9a)) (q (w 0x1c3c56188190f26 0x1fec3fe82070e1a 0xbc42668ad704de 0xf5c194850e8e1b) (w 0x1e5c343842d1586 0x1d2438787110ffa 0x1a64358870d0e8a 0x21d41fb84ad0dde))))) (q (q (q (q (w 0x2aea386c2f1099a 0x8cc43a870d15b6 0xb4c42d886510e2 0x1ab41b1835904be) (w 0x2afa386c05f0402 0x8cc1e8842109ee 0x20443d9470f80be 0x1ece28d88290e23)) (q (w 0x29a43468693146e 0xbc438748198af2 0x21dc40c8867082e 0xd8c55e885b0e1a) (w 0xfdc3568ad50636 0x183c30886090466 0x20443c9470d958a 0x10d4534c7cb0e1f))) (q (q (w 0x20443b24abf8b5e 0xce4561c8290ecb 0x1dc4184ac58daa 0x1d44407870095ab) (w 0xadc32d4ad7800a 0xa32570c5eb0bde 0x2b8e32d82b3056e 0x1ff4572c8110e89)) (q (w 0x16ba574c26f15cf 0x271c2d44aeb8f9e 0x2bb634d86ee938f 0xc5435186db0699) (w 0x282650487608db7 0xcba577c3f315c1 0x15e428d4af1861a 0x2bd61d383c295e7)))) (q (q (q (w 0x178257bc3030671 0x282c36a4af9841e 0x75c1bc83be95f7 0x1c2c3844afd83ba) (w 0x1c2e18881088e13 0x1eda57fc6bf0d45 0x2c063b487b78fa2 0x9ba530c11f14c1)) (q (w 0xc4c1514b03841e 0x2c1e1d38af6960b 0x2442511ca230b55 0x28842d54b098c92) (w 0x2c360f180f09617 0xf0a587c6090d4d 0x9e412f4b1185e2 0x1b041514b138596))) (q (q (w 0x2c5e580833c962b 0x1d2458cc7d10f2d 0x2c7613984351637 0x1cd258fc2f1099a) (w 0x2c860bc87358e26 0x16ba591c13b02ed 0x1c040024b2589a6 0x1c5452247018e06)) (q (w 0x268e4d181788e07 0x762522c079163d 0x19244a44b27832e 0x242c1d38b109653) (w 0x1cc0bb4b1191b2 0x2cb603c84329657 0xcaa597c13b02e5 0x267c3a24b31861a))))))) (q (q (q (q (q (q (w 0x23fa4cfc5b10e8b 0x1c4c3a54b33861a 0x1dae389876a8e97 0x93c1514b358672) (w 0x2ce62668434966f 0x1c4c3af4b3b80f2 0x1d7e56b82928e27 0x16c256bc35915e1)) (q (w 0x267c1364b3d94d2 0x2104178807309a6 0xf5c2f7499f948a 0x13342164b3f840e) (w 0x1d463a882929683 0x1bba5a1c6910671 0x1a242ee4b45873e 0x1e7e3cf8458968f))) (q (q (w 0x1f343ffc8010ffd 0x2d2e2d886871693 0x13345a6cb3d1671 0x2d46534842c969f) (w 0x1afc2cc81990a95 0x1d6c40d872c96a7 0x2d563eb87908eb7 0x1d0a581c2f11605)) (q (w 0xdc1964b578fae 0x28601680a096b3 0x2d6e1d38a511581 0x1cc43cac8010f29) (w 0x41e083831896bb 0x28da5afcb5d02f1 0x1d844118ac10d1a 0x2a40de48238e2a)))) (q (q (q (w 0x2d8e1ac8b3096c3 0x20da5b2c7750785 0x2ce25b3c07900ea 0x16c259cc07916be) (w 0xd644d24b699342 0x26fe4df817696d7 0x1bee37e86fb0009 0x1cc437ec8010e8d)) (q (w 0x147a136c26d0e8f 0x5141818b17962e 0x3fc07c86da96db 0x2d8c19680370032) (w 0x2c5236dc30d06b2 0x5040bb4b158c8a 0x2dc60cc846c96df 0x1dd4397c8110e5d))) (q (q (w 0x5ca5b9c3c302e6 0x2c4a5bac13b0216 0xe7c19f4b138402 0x42c2a6850c96ef) (w 0x1cac3e381730b62 0x2dee0f181bc96f3 0x2df62668b510b5d 0x16ba5bfcb0311fd)) (q (w 0x1334479467d8cfa 0x2e0e1c788989703 0x17c1e8840d1549 0x1ab2552c60f0c12) (w 0x2e1e12f8b8586b2 0x20da5c4c60913fd 0x1cac0bb8075161a 0x2c360a287af0e2a))))) (q (q (q (q (w 0x1ab25c5c7c70b55 0x1a4c19e4b8d8c12 0x1d845c8c51f171f 0x15bc0508715161a) (w 0x1334286833116f2 0x23ac37786990d36 0x116c23284a5095a 0x236c21081451032)) (q (w 0x23642d283f707a2 0x2e4e1cb887c961b 0xf4420b84f713c6 0x2c34472805f0402) (w 0x2c4c46982d505a6 0x2a945c6835904be 0x184411988e911ca 0x80402f8a650e1a))) (q (q (w 0x17ba4f1cb8907a2 0x1bd43534b0d87e6 0x2e56349851e971b 0x1ebe3b087af1721) (w 0x13dc5488ab70a51 0x18242d284170d4e 0x80402f8a650c22 0x2a4614e82d307a2)) (q (w 0x13ec198803b0031 0x299428685130d42 0xf44100805f156f 0x2abe34d8aae9723) (w 0x267c07881af01d9 0x2abc19882070142 0x2e442a6856f0d4e 0x1844304823307ee)))) (q (q (q (w 0x2e241008a650e1a 0xb4c16a89e30b4a 0x1294232845b0596 0xf445488421095a) (w 0x267e02f829d154a 0x2e1a4f1c07902ed 0x17c1008b89133e 0x5143d7499f8c12)) (q (w 0x2abe1dd86ee9523 0x246a5c3c11502f1 0xe3c44b4b918722 0xf445548420972f) (w 0x6da554c05f0402 0x104456d4b99832a 0x2b6e5cb8aa99552 0x2de25cdc991082e))) (q (q (w 0x2aa42068953099a 0x1ebc38a838f112e 0x258c5b6814509de 0xfdc1c889911736) (w 0x1c565c8870d0466 0x2db62908a210b5d 0x144a5bccb5d02ed 0x29144a94b9b87e6)) (q (w 0x1c3411983f7081a 0x2b6c38a825311d2 0x23aa56dc3911322 0x1a8a5cec8db0af2) (w 0x4225cfc4fb062a 0x2e8e0908ba1832a 0x2b6c4798a4511a1 0x267c38683f70466)))))) (q (q (q (q (q (w 0xed43774a45881a 0x2b458a82a3174b 0x156443f81e301d6 0x1d441c84cd0b62) (w 0x20640bb890500c6 0x1ebc412872b0f8e 0x240c47988ed028a 0x94c127871511ea)) (q (w 0xfdc1008233148a 0x119c4cf870d0c22 0x105c25884a5095a 0x2c843e9470d881a) (w 0x240a38ac5ab0216 0x291643f87af872e 0x267c56d88ff1552 0xe5c43f470d8e1a))) (q (q (w 0x1ab41b28902933f 0x1392554c70d0c12 0x7b407480f1015e 0x289651285b095b7) (w 0x22c0754b218786 0x2ea603b8b1e974f 0x18245d5c35f0d59 0x20943a04bad8e1a)) (q (w 0x6da3b0c761175f 0x2b6c4284bb18332 0xb5458f806300ee 0xd9c589825f11d2) (w 0x104420b89530d5a 0x17c1fb82010466 0x2eb4304870d0b4a 0x17c4c88aac95b7)))) (q (q (q (w 0x2142556c20107a2 0x2ea4252806301e2 0x2ab44a98421163e 0x2c4c12f88e905aa) (w 0x80411986ad06ce 0x1c3402f83d107ee 0x78456d8bad0c12 0x2aa65548b970e1a)) (q (w 0x1b2a556c1e10315 0x105c5584adb8c92 0x15343654ab187a2 0x2aa61c88aa8975b) (w 0x2ece1bf837d0d45 0x1f0e22c8a070f85 0x2e92503c0a9174d 0xd9435646c18d82))) (q (q (w 0x23fc0aa8ab0974b 0x182402f8201174a 0x143a558caa90e1a 0x60c0f680b9006a) (w 0x18c34c80f101da 0x2ea458f86ef1072 0x23cc22d84ad094a 0xfdc11989af0842)) (q (w 0x1694308805f07a2 0xb4c40c890511fe 0x23d412f829505aa 0xd941b38a0f1626) (w 0x804119835f157a 0x1c340b6805f07ee 0x1b6a05ccab11552 0x183c02f83d10402))))) (q (q (q (q (w 0x182405c86ac8c1f 0x1b4452386808173 0x1c3633382e30db7 0x2e630480b90d4d) (w 0x26be1e18a3d067d 0x7740ec84b116e1 0x266a554c3d113be 0x163455c4ab18722)) (q (w 0x17bc24485ec96e3 0x2ed61eb85129753 0xe5c44c8569156d 0x2ede2b48898956f) (w 0x15a425684a50b89 0xf441008ab69773 0x2ac4482899b00be 0x9ca55bc0b912e6))) (q (q (w 0xe4447b4bbb95ce 0x9ba5dfc971177b 0x2e945df4bc18e96 0x2adc37880b90c12) (w 0x183c5de4bc3961e 0x2094548890f12e2 0xbc403c82730e82 0x105c4ab840d128e)) (q (w 0x8cc1fb8bc310d2 0x2c3c55b86f10172 0x2a461c889708c1f 0x2c3c55b8bc58de2) (w 0x2a942104bc78172 0x2f1c5c288f6954b 0x2c3c55b86f10c12 0xc6c56e4bc78172)))) (q (q (q (w 0x9945e38bc30c12 0x17c1e88aa4978f 0x2f1c47b860f12da 0x2e45878ab70de2) (w 0x2a9627b850e8c1f 0x1e5c21983d714ca 0x1e413987490fa2 0xfdc3078411128e)) (q (w 0x2f0c43482f107a2 0x23dc02f82010466 0x2c3c55b86f1178e 0x2e245de460f8172) (w 0x1bc430788dd12e2 0x183e05c8b0f156e 0x2ade1af81530699 0x2c3e19086910bbd))) (q (q (w 0x1e4139874702f1 0x2ef603c82729713 0x17e2546ca8d0d01 0x2f1e28f8bc38d1e) (w 0x3c25e4c0cf03b5 0x197c3684bcb818a 0x2f3e27180ec979b 0x20a2545ca8b0da1)) (q (w 0x174c30b4bd19022 0x2b40de4bd38c3a 0x2f5e33882a297ab 0x149a551caa30fb1) (w 0x2d645b14bd98b12 0x160c2934b59861a 0x13fc2954bdb89fa 0x13dc2954bdd82c2)))))))) (q (q (q (q (q (q (q (w 0x1e4039884097bf 0x2f8e2c986ea97c3 0xcaa5f2c6290d59 0x2f9e14b830f045e) (w 0x2fa602e805f069d 0x10ca5f5c4af0cf1 0x19ac52e4bed96aa 0x1a3c2fe4bef8cd2)) (q (w 0x29961e88a6497e3 0x2fce3408a490bf1 0x1ab25fac5d30c29 0x20443fe4bf78c46) (w 0x2fee3f2868117f3 0xd345fec2d304c5 0x29725ffc6a1150e 0x19441d583ad0afa))) (q (q (w 0x1b4c368849708ea 0x1fe441486850d02 0x1f843f288251022 0x197c359823b0bfe) (w 0x300e3fc86849803 0x2ff25fdcbfb0bf5 0x14ac1a7834d17d2 0xb41974bfd82b6)) (q (w 0x177a602c12b0322 0x26c43404c079506 0x302e34485f89813 0x1f62606c12f065d) (w 0x2f443f247d99022 0x2a2e3598a8a97a3 0x277e47888ff13bd 0x172a3f3c8010fcd)))) (q (q (q (w 0x56c54d4c0f8b1a 0x15ac2e64bfd97fa 0x1f865d787e09823 0x186a563c093158d) (w 0x19743734baf87ee 0x14ac304834e9827 0x1f6e40087da982b 0x305e0c7802b0315)) (q (w 0x144a60cc02f0a1d 0x18743564c1b805e 0x307e097832c983b 0x1e4a610c1270665) (w 0x10dc343879397f2 0xb725fcc07709a2 0xfdc30b4c23818a 0x65c1c04c258466))) (q (q (w 0xd2402d825e8703 0x15430b434985a6 0x1f443cb8434984f 0x30a6097850e8f2f) (w 0x27ee36589fb0d0d 0x30ae30d86970dd1 0x10da616c69f0655 0x13dc6144c2f89a2)) (q (w 0x1c2638480049863 0x27ea619c5830a59 0x162c2964c358d66 0x30e612e834e986f) (w 0xeca61dc0c503b9 0x8ac19743b38772 0x30fe32e86e8987b 0x10d2620ca3b0dad))))) (q (q (q (q (w 0x134432f86850f26 0x31162e885fa9887 0x14a2623c41508a5 0xe7c1a84c498b16) (w 0x197c3404c4b8466 0x313e2df8190989b 0xd2a3bdc77d0ef5 0xb540ee4c51873e)) (q (w 0x1a1a16ac3b706a2 0xcc0de4c5389a2 0xff42e885fc98ab 0x316606384b898af) (w 0x1b5a62dc05b0695 0x20443f24c5d97a2 0x204632e861a8fcb 0x220262fc6b30da5))) (q (q (w 0x318e48d8c61872e 0x261c632c397111d 0x31a61cb888698cf 0x1ac419d839f0dd5) (w 0x1dec1e14c6b8d1a 0xc340a98a1a98db 0xa8c1da86ea98df 0xad41174c71962a)) (q (w 0x12dc0684c738066 0x2de01a80b681a3 0x31ca1a4c2010691 0x8041304c7383fe) (w 0xc66101831884c3 0x1092362c6450d89 0x190433b442587a2 0x107e1e8841e8cef)))) (q (q (q (w 0x1752211c3d10845 0xf4421045d587aa 0xfd61e783f48843 0x98a12fc20104bd) (w 0x190433c42638402 0x196631f86588cf3 0x8ba32dc63f0cb5 0x7fc116422f83fe)) (q (w 0x8c60ff8230845b 0x31ba083c37d020d 0x19045f5437d86ae 0x195631b865497d7) (w 0x922122c1f90489 0x7e4123424983f2 0xc2e0fd830a848f 0x101a1f0c3c707c1))) (q (q (w 0xf2420444078792 0x8560fb82148813 0x19b21efc3c707bd 0x7dc10b466d8c72) (w 0x28d60b28a34842f 0x281a5acc35916b1 0xd745264a0783da 0x2b8e31f8ae298df)) (q (w 0x2f9a554c1e51551 0x15fc24e429f853e 0x150e2348542893b 0x2fba5f3c2f317f1) (w 0xb3c4d64bef8c72 0x2fe619a8bfc935b 0x124e8c01313a1 0x1bfc00247078e0e)))))) (q (q (q (q (q (w 0x1638280048dff 0xa4a382c74d0525 0x1d4c149474d8e9e 0xc2e3ac830a8527) (w 0x11623a7c79b08b1 0x1e8422c47538f3a 0x1e6e3d184588eb3 0x11f222cc7a508b1)) (q (w 0x1ea4251447d8f4e 0x14e63dd85388947 0x1a523cec8090d29 0x202c34a47a1901a) (w 0x128e41284a28d2b 0x1e7229cc8250a71 0x2004390479d9036 0x11f6400847c8e43))) (q (q (w 0x1c8a399c7d10e65 0x204c38247238efa 0x1d3e409874e8e0b 0x1d3237fc8150dfd) (w 0x20543a9474d902a 0x1c6640787188ea7 0x1cf2392c80f0e49 0x203c3c0473d901e)) (q (w 0x1e0640787888efb 0xa4a002c7f30009 0x1fcc3ac42938fe6 0x1c763e2871c8eb3) (w 0x1ca238fc7c50e3d 0x1f1439b47298f8a 0x1e0e3e287828e6f 0x1f023c4c7c50f15)))) (q (q (q (w 0x1f14383478b8f8a 0x1e6e3e2879a8e0f 0x6238dc76f0e35 0x118c00c476f926e) (w 0xf4e1e9801888c7 0x621e7c3cf0031 0xf1400c47a3926a 0xf461e88018878b)) (q (w 0x621eac3d50031 0x11a400c445d88ba 0x1e9646b801888d3 0x623d3c92d0031) (w 0x24fc00c47a99242 0x1f064a180188f77 0x623e2c9250031 0x24c400c47d19212))) (q (q (w 0x200643180188fe7 0x62404c9290031 0x20fc00c480b91e2 0x664428018901b) (w 0x11b200bc01708d9 0x34236480f9152 0x4e009846c801b 0x1dba236c8c3101d)) (q (w 0x8142ea476f9186 0x41e10181068bab 0xf123d1c8c10f45 0x8141ea43c5914e) (w 0xf5644e87a4840b 0x1ea23d2c8b90f4d 0x232c3dd47a7915a 0x1eee46787c08f53))))) (q (q (q (q (w 0x1f423e0c8b10f89 0x22f43f947c5914a 0x1fce42c88008fa3 0x202a400c8b51011) (w 0x20d440648099142 0x6643d80189017 0x2c3a406c00713a1 0x83c2f1480f841e)) (q (w 0xe3c1c888969027 0x4c00b893a902b 0x177a40dc98d001a 0x1dac19d48258fae) (w 0x4a41fc82f106b 0xcb2431c5850b1e 0xc44197487b8d36 0xecc1a648858442))) (q (q (w 0x22a61eb850e914b 0x22c628f842d09de 0x22f617a864918a5 0x230647983fd11f5) (w 0x148427983ff0e01 0x197c47d48d78a3a 0x242610f832e91e3 0xf3a490c391133d)) (q (w 0x534404492589f6 0x2b9c343492982ae 0xbcc03984d304ea 0x24c609d852a925b) (w 0xc3c49ac0370655 0x31cc0de429f853e 0x1a2436549378666 0x24fe3eb89c30bbe)))) (q (q (q (w 0x10da4a1c4cd086d 0x1d2c13a49d1967a 0x27445a587d30bb6 0x133403c82f115a2) (w 0x192c2648b4a95cf 0x2cf62b8852e961f 0x2ff611b823d0ebd 0xa7e187829f0659)) (q (w 0x17ea629c13d0e01 0x31d62e8865f0476 0xeac137820b0ea9 0x2a1263bc3ad066e) (w 0x132422c4a858aea 0x192c22c4c798982 0x31e42d786870af6 0x1c243838c77150a))) (q (q (w 0x5cc0368065027a 0x192c33f4c7782f2 0x31f634c852a98f7 0x311263fc11102f1) (w 0xc3c1c04c818476 0x5dc19b82728703 0x1a1436785ae866f 0x18dc31c86809907)) (q (w 0x7e40fb826e990b 0x322639a8804990f 0x322e27f815f0211 0x323608f81950622) (w 0xcda647c0831275 0x320a19bc74b0e6a 0x1952641c7d3100a 0x1c223f6c79b0fda))))))) (q (q (q (q (q (q (w 0x16aa648c06d00ca 0x4f419d4c939416 0x8d43ab8709060e 0x9cc108820b0472) (w 0xc2419d4c9584ea 0x325264cc13d192f 0x16aa648cc991922 0x165440d4c958aea)) (q (w 0x3276349833a9937 0xf3a64fc0bf03b9 0x143934ca1817e 0x8c08b8141000b) (w 0x5e40bb82751932 0x1d2c39a876b066e 0x32562a88c949947 0x31dc086870918f2))) (q (q (w 0xfd2652c06500da 0x4d42864ca78076 0x32ae2cf85269953 0x32b609e810d02e5) (w 0xf12657c23b0bf9 0x1132658c123026e 0x1d2c6484cb3881e 0x5043804cb58ed6)) (q (w 0x31dc652811102ee 0x32443b48733195a 0x20bc26484c10f3e 0x324664a8c79196a) (w 0x10da652c40b136d 0x4dc2864cad8f26 0x16742cb881a996b 0x1c1a65cc529196f)))) (q (q (q (w 0x197c2fc4cbb821a 0x10444c28cbd8ba2 0x176c3434cbf87ee 0x1a3419c45db84ea) (w 0x3400987ba9983 0x23c0794cc3932a 0x59464f4cc58152 0x332605680e8998f)) (q (w 0x19fa665c4c90b61 0x22da666c6370c72 0x333e0fb81fd0bbe 0x14a2629c14118a5) (w 0x15342b8850d16ea 0x2dd627b85b10b5e 0x276a519c1651465 0x1f1c3b589db93d6))) (q (q (w 0x19242ee4cd18fa6 0xf34495893d19a7 0x42c2864cd5878e 0x122c01a83f499af) (w 0x336609a81bd0a22 0x29e266dc4f71951 0x1b41ef4a7982ca 0x14b266ec2750bc6)) (q (w 0xfac22a4cdf8b3a 0x156466d889499c3 0x32fc2934ce38a9a 0x28d40af893a997f) (w 0x27dc65f8999144e 0x1772513c96109ee 0x24ec2e881231152 0x27dc2088413130a))))) (q (q (q (q (w 0x15c451348a989ee 0x15942b6881a944f 0x32fe27b850d194a 0x32fa672c4cd1695) (w 0x8dc5fd4cbf826a 0x16b2673c6890cc6 0x200c54087cf144e 0x323a513c6870ff2)) (q (w 0xf8c287844d0246 0x104429385951036 0x213c3ab8ce7130a 0x231425d84d318f2) (w 0x32944fb89391316 0x22541ce8a2709ee 0x1acc1b98999197e 0x19244b086cb0d6a))) (q (q (w 0x57c0b2893a86e7 0x1f64454852b144f 0x25444fb8373103a 0x19244b084f719ca) (w 0x338c178899712f6 0x1b4a1b9c961132e 0x5e2454c2bf0582 0xc341b54c8f8216)) (q (w 0x14aa65fc3330662 0x10442934ce382ce 0xf7c384878499cb 0x33ae1e3802519d3) (w 0x2ae2611c3b71845 0x4ec55c4ced82ce 0x33c631d85de99df 0x9c2679c6910bf9)))) (q (q (q (w 0x1b2a67ac1f903ee 0x194c2388b47968e 0x16002811699ef 0x3112025c04b0bf9) (w 0x17e267cc2c1057a 0x1240254cfb893e 0x33f623883de8097 0xce267fc59f1335)) (q (w 0x17442ee4d01873e 0x11dc23d85e29a07 0x1efc086855e9a0b 0x4363cf87590e02) (w 0x341e31e86390da1 0x1442684c59f0ddd 0x173c2ef4d0b89ee 0x343e03c84349a1b))) (q (q (w 0x12678c63719e1 0xec1e74d1181ee 0x2dbe0328b6e9a27 0x1e9268ac02304e1) (w 0x345e00680170026 0x9d268cc6f90dd5 0x28a268dc21100da 0x167c6764d1d89ee)) (q (w 0x4f4134833c9a3f 0x1dfc3838cdd0612 0x346c64387050eaa 0x1246884cdd80f2) (w 0x321c139817702f2 0x348e09b87a89a43 0x349639886fd04e5 0x349e0bc874704e9)))))) (q (q (q (q (q (w 0x34a627b81350a21 0x3482689c1ff1a25 0x348639a874b1a36 0x4ec1fb85710a59) (w 0x34b635d86d29a57 0x34be28784870add 0xf42698c1650f49 0x12ec2294d33802e)) (q (w 0x34de4d081769a6b 0x1d5269cc39f0dd1 0x1f0269dc2e105d2 0x257c00b800d0026) (w 0x16bc53484369a7b 0xebe3b683ae94d3 0x1db61e18ac904e5 0x1db2564c3971129))) (q (q (w 0x350611a8d3f874a 0x14aa6a1c6970ddd 0x14ba6a2c41302d2 0x35261fb8d4789ee) (w 0xf5c39a8c8f1a15 0x323e2d78a690fa6 0x276a620cc410785 0x1cd40bb49db937a)) (q (w 0x35363e785b09a97 0x10da6a7c7e104e5 0x10ca6a8c7310f2a 0x26fc19f4d5387ba) (w 0x1b2c55185dc937f 0x17f2551c65308e2 0x8ec2e88c810936 0x339627b8ce48937)))) (q (q (q (w 0x35226aac40b0a4d 0xa7c3624d578276 0x143c24383f4853f 0x240918d598a1a) (w 0x35762b28a9e9ab7 0x8ba649cc93134d 0x357e1ac8b3116b2 0x1c526b0c3d70865)) (q (w 0x1c56285850f0a9a 0x121c6b1c00d07e9 0x1faa6b2c50d0a1e 0x15d43cd4d678ed6) (w 0xb846a04d698af6 0x15ec2ba879e9a83 0x1c0e38187409ad7 0x330a6b6cb570bc1))) (q (q (w 0x1c52661c995002e 0x1534533471589ee 0xfdc4984d6f8216 0x35c609b8d649263) (w 0x17f26b9c59f1281 0x35d62e8823b1a9e 0x1a8c3d385431ae1 0x18cc3028169082e)) (q (w 0x1ab46ad85290a4e 0xc344a788ad09ee 0x59c50d4d7186b2 0x35c66b8890a9aef) (w 0x2cea6bcc26500f2 0x4ec0bb87310f2a 0x13dc293852907ee 0x1d1e3a381769af7))))) (q (q (q (q (w 0x8cc09d8d7d84e6 0x35fe186834b134a 0x35c61328d7b1ae1 0x8cc3978b23069d) (w 0xe7c1e1876d0eea 0xbc418683591afe 0x35e46b84b239216 0x344c2874d7186e6)) (q (w 0x5a43d3813715ae 0x1ab46ad8633182a 0x242c1ac830d09ee 0x29a260ac26500f2) (w 0x133438ac71507ae 0x35c42b88c151646 0x7240754b2386e6 0x2a7c25d81e30366))) (q (q (w 0xbc44a986491696 0x143c53380350a9a 0x14a402e87a7026e 0x25245f080630a4e) (w 0x305627b8d5b00f2 0x2b943ff87cf18ed 0x1de408589eb0e5e 0x35943b887750eee)) (q (w 0x29bc2cb859d1622 0x2534455833504ca 0x2524178891f129e 0x305660a84f700f2) (w 0x105c5338d5d1ac9 0x35d43d3894b026e 0x149c29483f700ba 0x253c4a484f71ab6)))) (q (q (q (w 0x344263bcc1505e2 0x25344558b751922 0x5dc0bc8d1b123e 0x1cbc57287ff0f9e) (w 0x1dd43bb87790472 0x29bc1d38b110eda 0xc6c4a482f118ee 0x2c4660a833504ca)) (q (w 0xf0a5bac6490d0d 0x30546bd4c77866e 0x31da648cb231622 0xbc42d787d30ef6) (w 0x13342b887149abb 0x2c8c60a8b111922 0x2c4625786ee8e2b 0x3aa591c4a509c9))) (q (q (w 0x16c260ac1d10386 0x1b9c4ca4c918996 0x7fc1954d718c8a 0x19046b84d798406) (w 0x35ee34d832e9ae3 0x5e46bfc9a10b5d 0x360e350832c9b03 0x36160b2841d0a55)) (q (w 0x361e09a81370031 0x1f5c2ee4d8982ca 0x102c2098d329b17 0x339436e86189a67) (w 0x2d242d64d8d8822 0x27da6c8c6871b1f 0xf9c22a4d9389ee 0x1b2a6cbc4df1b2b))))))))) (q (q (q (q (q (q (q (q (w 0x19744e186ef0d62 0x8ec2fe8bfb0fc6 0x1b2a6ccc6490ba2 0x16742934d9b8d6a) (w 0xf8c6994d9d8816 0x143c55c852b0a8a 0xc44091815f0212 0x114a6cfcd9309ee)) (q (w 0x11b41e74da18106 0x57c6c4850f07c6 0x364c293852b0b2e 0x361a6c4c4f71b3a) (w 0x15942364d878246 0x367a00cc01907a2 0x368e00a8c8d1126 0x143c53383e30031))) (q (q (w 0x36746c98d891b0e 0x1ea200ccda309ee 0x11842b74d89872e 0x367c5338ab90a8a) (w 0xc44091815f0212 0x364c2d28d89002a 0x13dc53c80190346 0x4261d389da8033)) (q (w 0x185c30982d704bd 0x276e3978b648a8b 0x13a25b2c08f1b2d 0x17526c4c45314ea) (w 0x1dc41e145d58c86 0x367e1d381091b2f 0x26ba00cc0190e29 0x48c28747158476)))) (q (q (q (w 0x369611d876c9b47 0xf4249ac9350659 0x13dc209843b1b46 0xb6433b443b9b26) (w 0xf9c26f844c9b4f 0x2a541e143e7811e 0x359c19f4a958d66 0x36ae29f86c49b53)) (q (w 0x177c62282670d01 0x13fc1e94dad8ffe 0x16ac50586d09b5f 0x36c635986d09417) (w 0x6f26bbc30d1aed 0x34844024db3815e 0x1e432483970d0e 0xc6c4b182f1099a))) (q (q (w 0x644ac89451246 0xe5c54788889a43 0x24344b1830d06b2 0x1aaa6dac01906e6) (w 0x2fc0744db78dea 0x36ee35083309b73 0x6f42868dbd98e6 0x19bc25c4dbf826a)) (q (w 0xef417d4a9d953a 0x256c1fb80ad1b32 0x2a7422980f101d6 0x34f425d85a1018e) (w 0x15342b685651696 0x1cc42181e31b7e 0xbc4213826500c6 0x34f254ec9590c92))))) (q (q (q (q (w 0x116427c83e30926 0x15542a7850d0a26 0x34f64ae89230a9a 0x270c410877318ed) (w 0x2d2c63c86b50d96 0x2a746a087571a7a 0x36d469088af026a 0xe5c444864905e2)) (q (w 0x25744ac8395070e 0x644b180191246 0x2a761b985a5171a 0x328c3ec8b6f19b9) (w 0x20743b587350e96 0x116435a86cb1042 0xc6c09a8d3d161e 0x1d5c44486491246))) (q (q (w 0x1984331895d115e 0x8ec1c3839517f6 0xbc432483970ba2 0xdcc54e862312b6) (w 0x25644b18db51a42 0x12a433c43738032 0x13dc21d8526953b 0x2c3e1fd8cfa8877)) (q (w 0x31de1ec86530bb9 0xce2651c04d080d 0xcf266ec3a50482 0x1c1c6298cfb8486) (w 0x247a690c7550ea2 0x34f61e483c7085a 0x1e926ccc5950a4d 0x183c30a4db582be)))) (q (q (q (w 0x108a307c6cd0c26 0xf426dfc607095e 0x159c2b080f9001a 0x370602e850b0a1e) (w 0x17425685250841 0x370e1f4822e8a4b 0x24c6e2c12d0321 0x197c35989fc9b8f)) (q (w 0x372e3ce88269b93 0x1b6e32f86b30db5 0x62a6e6c6f10d55 0x1acc5464dcf823a) (w 0x4ac0c84a8d8c92 0x5441ea4dd18126 0x15c428d4dd38296 0x375e3508c289bab))) (q (q (w 0x22f26eccc05005e 0x310a656c4d1195a 0x5545154ddb87fa 0x309e0298c269bbb) (w 0x6326efc02f1851 0x23a26f0c34f00a6 0x1a2c28e4de38ab2 0x16ac510851c9bcb)) (q (w 0x379e04581909443 0x37a60ad8a870a55 0x1a1a6f5c05507a9 0x21c1e94ded89a6) (w 0xbd42698b4a9bdf 0x14a425684229be3 0x37d627f8df38a56 0x79c6fbc151031d)))))) (q (q (q (q (q (w 0xfec2fc4df980fe 0x197c36b4dfb8cc2 0x1a145a485b09bfb 0x38060ac818e9bff) (w 0x380e01d85e9045d 0x38160c580510321 0x370a292c5251855 0x13e42884c2b87d6)) (q (w 0x381e52485fe9b87 0x1852704c6491869 0x147205cc6130172 0x174c2f54e0b9372) (w 0x383e3238e0d8c3a 0x97c06282cb01d1 0x384e61585129c23 0x2daa70ac25d17a5))) (q (q (w 0xd4262dc30d18b6 0x2bec2d54e178466 0x18742e980b895f7 0x386e0a2851c9c33) (w 0x19941fc849d0945 0x17e224ec9eb1372 0x387629084a39426 0x17f2669c5d119a5)) (q (w 0x291c33f4e1f9426 0x388e27b850a9c43 0x376a712c3e90a15 0x2a045e34e2780ea) (w 0x1e3c21a4bc79372 0x38ae5e886d29c53 0x2f7a716c9b90a3d 0x17442ef4e2f82d2)))) (q (q (q (w 0x38ce2788a209c63 0x38de2a78e358ae6 0x38e60fc81fb0671 0x20f271dc1450a3d) (w 0x1a8a71ec17700ea 0xe9c4a04e3f8ba6 0x142c01c850c9c83 0x18bc31284229c87)) (q (w 0xcb41888d129c8b 0x335c0b94e478666 0x5dc03c88d499af 0x32c42864e4986c6) (w 0x171c3788e409c97 0x143407d83c49c83 0x39362a085471c86 0x393e2bc83a713b9))) (q (q (w 0x39461e383c91681 0x7a42e34e538f2a 0x1bb416d81dc9cab 0x396609583c49caf) (w 0x396e09983eb0a25 0x220a72ec3e9123d 0x10343094e5f871e 0x33c0ee4e618cde)) (q (w 0x399627b89e89cc7 0xf12733c58f0dd9 0x772734c017001a 0x133c4e84e6b8956) (w 0xf341e38af89cdb 0x39c615b822c9cdf 0x32ba739c66f0c35 0x396273ac3cd0792))))) (q (q (q (q (w 0xfa42874e5981f6 0x398e2c88e629cef 0x38ea73cc41108a1 0x4cc1e24e7b9372) (w 0x20d43dc4e7d81f6 0x39fe1b38a4c906b 0x1f7a740c623125d 0xa40c44bc19782)) (q (w 0x172a741c125037a 0x1c4c3ef4e8589b6 0x18a43534e878642 0x14a4256852a9d13) (w 0x2ace0f38ab29d17 0x2352746c3650659 0x188c3534e8f86c6 0x1434243850e9d23))) (q (q (w 0x34be697850c9d27 0x220c74ac3971279 0x247c736883c9d2f 0xf1c03180930116) (w 0x3a661c888ee9cdb 0x7840c88e9b86ca 0xf1473e893d1cda 0xd40de4e6d9272)) (q (w 0x784736854d0a26 0x1782736c3c51cfa 0x23523aec75d0fb6 0xe44477836315ce) (w 0x14342a683f31256 0x247c7368861127a 0x3a5c73e850f07d6 0x2b9e49383c51272)))) (q (q (q (w 0x344c57383331d31 0x3a5c49e8e7d0a1e 0x38ec72987b495cf 0x2352729c3c90796) (w 0x18bc74ec92f1cea 0x12ec2268455081a 0x15342b685b1001a 0x394c48f83eb0a26)) (q (w 0x1f9c3e3817700c6 0x1ee43da89b90e6a 0x13dc49181451c76 0xf2c49983c915ce) (w 0x39b443083c51cfa 0x241c72689391d2e 0x166c2944ae7924e 0x3a5c0ca8ae69cdb))) (q (q (w 0x39f617783c295cf 0x3a7e208862314e9 0xdfe1bf83790dd5 0x3772750c6b3146d) (w 0x1e542194ea389ee 0x1acc6e58ea09d4b 0x24f474d8dcc9b97 0x17e2753c93915ce)) (q (w 0x197c4e78ea997a2 0x3a32755c3cd0792 0x33543ea88070602 0x3964755892f183a) (w 0x1acc1d3839111de 0xf341e58ea71282 0x241c49c893d1d36 0x24bc60e8cd49cb3))))))) (q (q (q (q (q (q (w 0x3a6e49e86b31d56 0xf2432f8ea91799 0x3a82753c6b3079a 0x1a52754c7e71056) (w 0xe5c4414ead8f6e 0x2c6459688d49d5f 0x3a6c49787dd0c4a 0xf2435683a71d56)) (q (w 0x3ac649e86b3078e 0x1b4a759c5691105 0x1f9c4158eb5874e 0x2fdc497865f0bf2) (w 0xf341e48eb1123e 0x1a9a758c93d0d66 0x31b43ef4eb78c3a 0x1a9c30e8eb999aa))) (q (q (w 0x2c3275ec2f11d77 0x220c0ca83c50456 0x1a9475c85d3072e 0xd8c46a82f11d7a) (w 0xe4475588ef125e 0x39644308eb1074e 0x241c49c893d0d66 0x3af60a285229d63)) (q (w 0x20a4388858d1246 0x24f41e583c91d42 0x209c3eb8e9a9d7f 0xf2475e4e9b9d42) (w 0x16344914ebd8796 0xf2c18186949d83 0x144a34ac6b3079a 0x1bc43534ec38ace)))) (q (q (q (w 0x2b9c75889411d8b 0x187466a4ec79272 0x19742fc8ec9925e 0xcec358839f0dd2) (w 0x1dac3eb879d0fce 0xf243dc87b10f6a 0x39d2765c3cd0796 0x38ea766ccd51506)) (q (w 0xf2c1e481451d96 0x17e43588c129d97 0xf2c1e48a81100e 0xda46e64c13879a) (w 0x304c3ea8cd50c56 0xc0c76589230b16 0x241c43086f111de 0x220c2b48a669d9f))) (q (q (w 0x390a768c10b0226 0x4041e281a10ad2 0x24ba769c4f71892 0x3b5e30e8ed59d9e) (w 0x3a1e737820f1d0d 0x3a1c46a86251da9 0x248c7688ed71256 0x23bc1818ec71d96)) (q (w 0x1bc472c8861120e 0x24e45738eb11282 0x162c1bf8ed29d0f 0x39ec3ea4ec78de2) (w 0xf2c1e48e7b99aa 0x3b1e76389230bae 0x39d411d80791a9d 0x2354497891f05e2))))) (q (q (q (q (w 0x1a9c1b1861d0c52 0x3a1c763892b0d56 0x218475889410de2 0x393449c8ae71cb2) (w 0x7ac2e54ae7920e 0x393627b85269a9f 0x3966293805d0a51 0x1f5c5408e751d91)) (q (w 0x1e421987910f1e 0xf2427b8a79123e 0x3a1e5738907078e 0x250427b859f1cb1) (w 0x33543ea8a81197a 0x18ac312892b125e 0x2b9c1e48e8711aa 0x24bc7538d729d0f))) (q (q (w 0x39642958571083a 0x3a1c430815909ee 0x14b2743cae7127a 0x3962758c1650832) (w 0x304c4a04ec789ee 0x35cc7548e749827 0x372c6b94ea98ae2 0x15c41e683cb0606)) (q (w 0x35cc4ff88ee9ae7 0x35ce7638ea911aa 0x3aaa6e5cea71281 0x35cc49e4ea7874e) (w 0x35ce7438ae7120e 0x184c12d84b30cf1 0x13f40094ea98c2e 0x29d4295852d094e)))) (q (q (q (w 0x3b26029805b08a6 0x3612765c1650a5d 0x3aa42964ed18d3a 0x107430b805b186e) (w 0x185c02d8bde9da7 0x35cc497841d1da2 0x14aa6b9cae71d0e 0xbd475d4e8780b6)) (q (w 0x136c376883d073e 0x172c2b580130cde 0x24cc0d081e50b8e 0xdfe378837f001e) (w 0x150437581bf0b8d 0x2b9c378837f0a92 0x26c433f437f8b26 0xbc42668ab48a93))) (q (q (w 0x177446a891f0fae 0xf341e386250c46 0x3aee3538ab58c92 0x24f475d8eb71255) (w 0x3b465d28e989d77 0x218276ac7d719a9 0xf2c1e48ed11cf6 0x105450e4e7b927a)) (q (w 0x174c6138e53123e 0x3b5e32b822c943b 0xfbc2f58ed98bde 0x41c35185470026) (w 0x28744308367174a 0x174c70c866f0db2 0x241c49986ad1cf6 0x35cc4918ae7000e)))))) (q (q (q (q (q (w 0x24aa50ec37f124e 0x24f450e861d156a 0x249c75d837f124e 0x1a54477437f86fe) (w 0xbc41d38eb88d2b 0x2ad654e8452943b 0x2f4c613861304b6 0xd8c46a8a1d0ba6)) (q (w 0x2504311841517ee 0x3b6e4dd8e3a9d77 0x218476ec0790866 0xf241b1836511aa) (w 0x3ae276fc3c70796 0x3b8631288d505e2 0x247c76f86ad183a 0xe9c1c888ef1d76))) (q (q (w 0x171a771c941127a 0xdfc7714ee583ca 0x35cc4918ae7120e 0x3b8e34b860e86ff) (w 0x250449e86b31d4d 0x16442e14ea78de2 0x7a40a881dc9dcf 0x3bae03a81769dd3)) (q (w 0x10b271ec1eb1c79 0x38f42e58eed8976 0x1ee43da87350f2a 0xf1c1e583c91c76) (w 0x3ba443081450b22 0x6842c880cd06f2 0x15042b385690026 0x249c753800f1266)))) (q (q (q (w 0x38f477685cc9dd3 0x1ee43da87350f2a 0xf2c1e481451c76 0x164c6e54e3d878e) (w 0x21840f485c70ae2 0x3a9c49e8ee91c7a 0x372e491892f124e 0x369e3738da70dd5)) (q (w 0x2b0271ec6b31d55 0x1a34774c7eb0ed6 0xf2432f8eab0c02 0x18061d3823b079a) (w 0x3b3446a4eed91aa 0x1a9c766c6290c5e 0x249c6e5891f1d4e 0x24bc4838d7315ce))) (q (q (w 0xf2471d4dcb86fe 0x15e47504eef8796 0x20f445e892a9de3 0x24f43568df90c56) (w 0x10b458c880306ce 0xf247298861099a 0xd8c74c4e53878e 0x24f4779c62f0d5a)) (q (w 0x3b42729ce53123e 0x34f277ac93d1d9a 0x218477a891f099a 0x1fa458c87b71dde) (w 0x372c72988d51cea 0x35cc491837f125e 0x30a21bfcae7120e 0x2ec0ee4ae79b06))))) (q (q (q (q (w 0x35ce20c852e8177 0x151e2a385410a19 0xa0619682810661 0x28ca6e5c6991cb1) (w 0x13742e24e538b1a 0xdfe1bf89389def 0x4bc77cc3e90a25 0x3bf627d850c9df7)) (q (w 0x39a649980131cd1 0x39da15cc2b90cb5 0x174c2f74eff89f6 0x3c0e2c885c49e03) (w 0x3c162c185891cd1 0x3c1e2c286bf0a95 0x3c2625384a90dd9 0x1644785c5871cd1))) (q (q (w 0x105c27b8bd89e1b 0x17140f78e969e1f 0x3a6c49e4e978ace 0x250474b83a70ae2) (w 0x24f274bc3651b9a 0x3c464778e9b8722 0x51441a4e979d2e 0xe9c76083031d7a)) (q (w 0x241c43085931282 0x39243554f138ae2 0x42c28983e3123e 0x1ee439a856702e6) (w 0x3a5c4308ebd028a 0x188c755892e9c93 0x15c47248ec09d57 0x1bc475f89409c93)))) (q (q (q (w 0x3a5c43085711c92 0x15ac0f285c49c93 0x392449e8eaf1d2f 0x241c49c8e9b11de) (w 0x170c74a8eb29c93 0x247c76f89231e0a 0x2a0473a892f0c46 0x3abe0f783689d2b)) (q (w 0x397c75785690b99 0x241c1328e9511de 0x304a72fce491272 0xc0c7898c13997a) (w 0x18ac477892f1256 0x23541b383630c4a 0x241c1e486ab1cbe 0xcea72fca811272))) (q (q (w 0x3abe1818e95874e 0x397c3534eb3828a 0x1a9c49c4e5f9272 0x353e2c98d4e9d7b) (w 0xbc41398073107a 0xd8c43088d50476 0x2a241b44ebf86ca 0x1d046e68ebf04ca)) (q (w 0x2a2648389391cbe 0x2a2446a83671d9d 0x241c4a08dcd1d7e 0x24e472f8ebd0e82) (w 0x1f543158cd49513 0x3bb475e89391cbe 0x1a12544c9071512 0x20f275fc2f509a2)))))))) (q (q (q (q (q (q (q (w 0x172c21884d103d6 0x248c4308f0500f2 0x23bc3558edf06ca 0x247c49588d515f2) (w 0x24bc311861d0c4a 0x1e3c3ea8ebd1512 0xf341e383c91cbe 0x2a267248939120e)) (q (w 0x3b8271ece3d1279 0x3b7c72e4e5f8c3a 0x287449985d315c2 0x397c356836311aa) (w 0x23bc1d38e3d125e 0x392437889411d36 0x397649c8a89120e 0x105c73488a70a85))) (q (q (w 0x28742e98ed30a8a 0x397c356836311aa 0x23bc1d38e3d125e 0x250472e89231d36) (w 0x392449c8a890de2 0x15842a54543920e 0x39a427e8543114f 0x248c7698545082e)) (q (w 0x235450e85d31cba 0x24bc72f86ad06c6 0x23bc1d38f0d1c7a 0x2a243788e9b1282) (w 0x24e41bf89071c92 0x392c34a89408a87 0x10bc58c84f91e0e 0xdfc48383c70792)))) (q (q (q (w 0x150c25d80790ac2 0x2a2627e8e588d2b 0x248c71d89bb085d 0xf2403c86951512) (w 0x12ec48383c70796 0x2814788442f8a86 0x10bc430856109f2 0x3aac5d2442f923e)) (q (w 0x250472088ef0d66 0x1a5637885c11d36 0x1a524ddcecd1d01 0x1a564dd86a70b76) (w 0x2b8475d84390a89 0xda43008a1d125e 0x1a9c35686f11282 0x24cc21786951376))) (q (q (w 0x9942a18939120e 0x8cc30d892e885f 0x1d2c54082731cea 0x1dc21887990f1e) (w 0x129448f883d05e6 0x39a426b84db0952 0x241c1e383c9085e 0x3352217c5430976)) (q (w 0x39d4119892f17a6 0x1d2c3eb8a8104e6 0x10c43cc87910f1e 0x247c41e82f300ee) (w 0x39a426b84db094a 0x180625d83c70792 0x10bc34b869d114d 0x24e42a1860106fe))))) (q (q (q (q (w 0x3c2a1bfc93d120e 0xdfe2a1837f094e 0x235449c83631e21 0x10be49c86ab06fe) (w 0x24bc300c6250d59 0x39044778e3d06c6 0x16ec2e08e9b1282 0x161c21786958de2)) (q (w 0x23542a18939120e 0x2a04609442f86fe 0xc0c03a84310f1e 0xd8c1b388ef10c2) (w 0x18ac49583c70792 0x1a9c3558625125e 0x247c41e8695114f 0x39a426b84a709b6))) (q (q (w 0x12ec49c8907085e 0xdfe1bf88d50a86 0x1fa4217cb191a79 0x23ba50ec5f90d2b) (w 0x1aac1b183671e26 0x383466a4c139272 0x1f5c5408e75125e 0x1dc21887910f1e)) (q (w 0xf2460988d50863 0x12ec49c8907078e 0x137448f848308fe 0x150c1bf84e1107a) (w 0xf1c1e484309827 0x241c60988a711aa 0x120c23f84bb1272 0x138441e84dd123e)))) (q (q (q (w 0x3ae2218c54306fe 0xbd4753892f1c1a 0x10c42e085b71c82 0x11fc24184e1107a) (w 0x241c2a1837f0902 0x3944493437f9272 0x3a72218c79506fe 0x10c448f862f0c46)) (q (w 0xdca218c9070fce 0x241c1b288611dde 0x150e355837f124e 0x1f8c3eb8e6f11de) (w 0x2354497892b1cea 0x241c31786230c52 0x150a41ec4310f6a 0x1aaa218c4310f6a))) (q (q (w 0x1a5473a454386ca 0x10c430e892f0d2b 0x20f448f84cd120e 0x1a52218c37f124e) (w 0x249c41e891f099a 0x1f7234ac90706fe 0x18744958af9085e 0x10c44778695125e)) (q (w 0x247c26683cd078e 0x10be1bf8927107a 0x133469e8ed50f21 0xdfc493883d123e) (w 0x10be21788d50c56 0x1a9a218c2f10d09 0x1ffc341442f885e 0x1a5636686f48d07)))))) (q (q (q (q (q (w 0xdc07f8c270789 0x120c709850b08aa 0x383457082b7091a 0x24cc77983e9159e) (w 0x241c73d85d3127a 0x3bbc77a8860907b 0x235473a87e90f6e 0x229e49e89071de6)) (q (w 0x26ec453883d125d 0x187474e483d920e 0x1f5c5408cd50c56 0x229e69e87910f1e) (w 0x24f47778ed110c1 0x249c48f84cd114e 0x229e483883d06fe 0x229c3da87950859))) (q (q (w 0xf2441e891f099a 0x20f61bf8927078e 0x299c72180f90789 0x15c42a685291cb2) (w 0x2d4427b85af15a2 0x248c48f83c70792 0x229e1bf8927107a 0x396424685951cd1)) (q (w 0x142c1948cb10be6 0x13dc1f48ca51cee 0x1ab437a8e991257 0xdfc453883d1246) (w 0x64747492f885e 0x3b44430839111de 0xdfc49386ad125e 0x229c4dd883d1246)))) (q (q (q (w 0x24ac00c48a7920e 0xd8c5d288d510c2 0x248c4dd86ad0dea 0x229c266891f107a) (w 0x241c217837f124e 0x13fc514437f9d32 0x15147648616885f 0x287241ec6230822)) (q (w 0xf361e683c90cbe 0x1b5a1bfc37f1279 0x174c41e48a7941a 0x247e31789fe920f) (w 0x299a491c1551571 0x8ec40c492b8252 0xdfe1bf89389033 0x114a497c3e90895))) (q (q (w 0x21c0c449bb881a 0x2876211852693ff 0x388a609c12f14cd 0x13f42944cb187d2) (w 0x384e096818c9a7b 0x17aa71ec315069d 0x390634e85ef1ce2 0x39261bf835f1271)) (q (w 0x63a725c11d1dfd 0x55c6f04e51810e 0x37861dd835282af 0xd2a535ca6b06a5) (w 0xe40c64e5d8776 0x1546f44039805e 0x4a44904de980a6 0x29045384e5f825e))))) (q (q (q (q (w 0xdfc1c8839711de 0x2eaa724c93d1c92 0x26c0c74e698c52 0x39c615a822c9cdf) (w 0x2bc61aa822115e1 0x8cc32e8aed1bc1 0x1132576c5fd0bf2 0x278419e4e75811e)) (q (w 0x2c541da83809cf7 0x14a420e8dae8703 0x14cc22c4daf8a5a 0xec1164e8188f6) (w 0x17f416282449d1f 0x136462c4e998bf2 0xd6409a832e98b3 0x1acc5054e9b861a))) (q (q (w 0x4c00b87f29d3b 0x1c2a753c871001a 0x682755c4fb0246 0x1374009437986f2) (w 0x278419d4eb989ae 0x3aee4dc89bd028a 0x366275ec15306a1 0x4ac1964d9989fa)) (q (w 0x3b2632b85f09d83 0x19da518c5671461 0x321a16dc2db096e 0x23341788ac10ec2) (w 0x3b360fd81f90de2 0x3b3e1d385791355 0x1f5c46486490bbd 0xdcc0a2833d0ec6)))) (q (q (q (w 0x7ec0fc8ecd1166 0x215c2eb81fd03ee 0x226c1ac88a306ca 0x1f846434ecd86c6) (w 0x22ec1fe82f10bfa 0x3b460fe81f90c3a 0x227a76ac1e7030d 0xe5c43c489f8722)) (q (w 0x64526889a90f3 0xbc46434019915e 0x29c2770c74b1dbf 0x22ea776c1790216) (w 0x4d443c4eef8cbe 0xd6435548799192 0x1e43a38cf49de7 0xc3443c832c99eb))) (q (q (w 0x33d4455487986b2 0x6b40764cf58c52 0xff42fe4ef581e2 0x2ada782c1fd03f2) (w 0x2d5c6674f07873e 0x22dc1788649190e 0x333e312861d1136 0x297a484c1371211)) (q (w 0x21e44624a5f82d2 0xd54186890890f3 0x2fd612c8bf49e17 0x5e2516ca2d0a39) (w 0x1a841974f0d80e6 0x3c560a2833c9e27 0x2c7c67a8d2b1ab9 0x18a44558079099a))))))) (q (q (q (q (q (q (w 0x34ae27b8e7699eb 0x38e278bc69d159d 0x17ea51ec3c3147a 0x1c1fa4c5d98ba) (w 0x22ac37e8bbc9e33 0xbc456089070ece 0x1bc476688cd116e 0x7ec0fc8ccf0d4e)) (q (w 0x232443c88a3117e 0xd9442b83631136 0x23341fb8c369d9b 0xcf456085fd0276) (w 0x7ec0fc89bd1502 0x1d0476f4f1b83fa 0x228c76688bb1e36 0x3b361b1889b10f2))) (q (q (w 0x355a67ac1f919e9 0x2a0419e85fd0b3e 0x1bd46438741137a 0x7f40fd81f905e2) (w 0x33d435388791146 0x3b34459851506e6 0xd8c44d836510ae 0x1b4a67ac8791146)) (q (w 0x1acc56083a71586 0x21e445181fb03f2 0x20143424d579192 0xbc42668a3d066e) (w 0x241c32e88ab00f2 0xdcc67a88bb1c32 0x226c42b8ecd1166 0x228c45f836306ca)))) (q (q (q (w 0x22aa19bc51510f2 0x1a1445d84cd120e 0x1d2c54088050bf6 0x7e41788c870e82) (w 0x22fe13281fd117e 0x22fc1b98e6510ad 0x152245fc51510f2 0x192445585df099a)) (q (w 0x7f40fb88b70032 0x6619b85151192 0x642a4c62b0d59 0x226c7328857066e) (w 0xcdc3564019917e 0x38e41e08686917f 0x1f7c3eb876b0ff6 0x22dc26686490bbe))) (q (q (w 0x7dc317862b1156 0x232443c88a303fa 0x1a6429448bf917e 0xe7c09d859f0dde) (w 0x1d044de8e39067a 0x22fc44d82f1190e 0x7ec0fc80190cba 0x373445988791146)) (q (w 0x333c7774019866e 0x644668d570d5a 0x2cf200cc3371192 0x1aa219bc13b07ee) (w 0x3b843ef48b38de2 0x22dc45fc6490bbe 0x7dc31786291136 0x1d0a466c8c903fa))))) (q (q (q (q (w 0x7dc45f4825904a 0x3b4445b88c903fa 0x6445788cd1156 0x19246038f04917f) (w 0x18ac31288b71176 0x233445588bf1136 0x22bc46481fd03ee 0x15e45e641f78032)) (q (w 0x7dc35641fd8d66 0x7e478a48ab86c6 0x15e436841f983f6 0x2e9442b41fb8d66) (w 0x3b7c3a089bd03f2 0x226c0fb88791146 0x6600c88af1156 0x23120fbc5590b61))) (q (q (w 0x133c2d840198032 0x215e257842083f3 0x1d0200cc019113d 0x120c22a48799542) (w 0x227e24185ea9137 0x1732451c35d0d59 0x6446448ab894e 0x22be64183c28033)) (q (w 0xfd2217c14f085d 0x2f445e648b78916 0x218672488609177 0x316a15cc48f0571) (w 0x13dc73648bf86b2 0x232631b8e80918b 0x1fb2466c00f1be9 0x11cc55147ed8c6e)))) (q (q (q (w 0x28f61718ce6920f 0x29224ec57f0939 0xbfa051c0a3000e 0x13aa052c2fd052a) (w 0x356a17ec4ed08b6 0x11cc67b42ff89f6 0x127625f849c89d7 0x13b64738099109d)) (q (w 0x32ea550c5d115f1 0x2192551c0190222 0x1d7a56acbe115aa 0xafc1b780f70096) (w 0x2bdc19e826f0642 0xc0c3b5874b0e26 0x9ba15fc0190476 0x8ec3a582bf0552))) (q (q (w 0xb24381826e8553 0xafe640823b19f2 0x9402580f70e0d 0x26f419085e1067a) (w 0x1d0c3a08a770fae 0x174419a837f0606 0x1c0e00c823b041e 0x1c4c154801d0641)) (q (w 0xaa619a837f0606 0x84215847907bd 0xaa43ef85e10bbe 0x1d543c1870304e2) (w 0xafc2e8823b0bfa 0x320431c820f0606 0x13d43d042bf8032 0x1df41ef44f58d7a)))))) (q (q (q (q (q (w 0x1c0e23c86bd8f3e 0xafc38184f519d1 0x177c21584790556 0xdfc15487df0bc2) (w 0x320431c849b066a 0x17f4138804504de 0xaa600c85d10476 0x6431c864d0ea1)) (q (w 0x126e11d833c8557 0x13d64de89b91cf5 0x147a381c9d51c75 0x1d7e1fe84f3027e) (w 0xce23aec75d0641 0x27561b787a186e2 0xfd257ccb430bf5 0xf4a59ec03b0bd2))) (q (q (w 0x6440c58c0500a2 0xff42fc4b438d42 0x5d2602c5d117a3 0x25e468b4c07828a) (w 0x5dc07b8cea98b7 0x147207bc01902f2 0x9441444c87827e 0x24fc3e44cbb810a)) (q (w 0x147a667c64915a2 0x3b6c2164ce787fa 0x144c28683d709de 0x22c638788b099d3) (w 0x1a3c1ec864b0bb9 0x33de532850c99eb 0x7740ef81e10341 0x51c184833c99f3)))) (q (q (q (w 0x355e162866c9a2f 0x379a153c2a7042d 0x166440d4d5b8256 0x107c0304de78b42) (w 0x38e636c86a29beb 0x2002724c6710ddd 0xb72736c1510296 0x19045eb4e818cba)) (q (w 0x22ac2e34bd78c36 0xaf416286849157 0x203e3eb880e858b 0x2f22766ca0d1799) (w 0x221417f4bc9877a 0x17c29648858246 0x1542964ed180b6 0x193452e4edb80a2))) (q (q (w 0x642f085df08f2 0x3b862088bda9dbf 0x1b4273ac3eb1ce9 0x75a777c6b90afa) (w 0x1e342044f0583d6 0x15f42bf8a5c8f1b 0x136c0064f158032 0x1a742884f1b89c2)) (q (w 0x16bc23985aa9e3b 0x300600c8c009e3f 0x2ff25f7c01917dd 0x6437d4bfd8032) (w 0x1bfe00c86fe8df7 0x1c02384c0190e11 0x6438347018032 0x1d5600c87548e0f))))) (q (q (q (q (w 0x1d423abc0190ead 0x6438247518032 0x1d3600c874c8e0b 0x235a149c0190525) (w 0x6452e48d78032 0x34ee00c8d3a94bb 0x432675c01919d5 0x64002410d8032)) (q (w 0x344600c8d10800b 0x3482629c01918a5 0x12f452e40198032 0x3c8631588a29a43) (w 0x91a791c3eb08a1 0x1efa792c7070e7e 0x1c1c3aa47598eb2 0x3c9e31288a28f7f))) (q (q (w 0x347420883470c31 0x214268ec62317ee 0x1c5a794c953099e 0x91238bc07d0df6) (w 0x1a12122c7510e7a 0x4c4004f2b899a 0x3cb64b68017001a 0x10b2797c70908b1)) (q (w 0x17ea798c4bd07f2 0x5842944f338d22 0x7040de4f3589fe 0x83c19041c18376) (w 0x3ce6240844c9e6f 0x177259bc201166d 0x1ef42ae4bed97da 0xa4c1d7474f8e9e)))) (q (q (q (w 0x1ef61aa8b30875f 0x3cee12a841d0c2d 0x3cf62bb85730f3d 0xd34125c24b1609) (w 0x2292582c35d06a2 0x30f2125c3510496 0x1bba79fc12b06ae 0x4b42894f418766)) (q (w 0xd544844f4387d6 0x3d1e57288289e8b 0x197c11d86d304de 0x8cc5d74f498d66) (w 0x3d2e0a2833a975f 0x8cc30d4f4d8606 0x343c5d78bbc9e9f 0x9d27a8c6430c82))) (q (q (w 0x3d2c48b4f53841e 0x3d2e1958b310602 0x38141968e471bad 0x184a7aac12f1baf) (w 0x19047abc61500be 0x1e042044f598c86 0x10747654f5b8f3e 0x3d7609488929d97)) (q (w 0x3d7e0c780f90321 0x273a7b0c23b15ed 0x197c5464f638d66 0x253c31485ec9ecb) (w 0x18fc1378bbd040e 0x13dc50e4f678c86 0x35242ff4a1d9d8e 0x3da63288a5c9a93)))))))))) (q (q (q (q (q (w 0x197c2ff87e11ecd 0x3dae3488bd08fc3 0x62a7b6c2630695 0xafa7b7c11d029e) (w 0x26f47b083ab055e 0x1f5c2ef87411502 0x3dc62e8820f0e86 0x3dce48b816706a1)) (q (w 0x3db25e0cbc10bbd 0x9ba7b6c8bf061a 0xff42164f719ee2 0x1d2c3878f509eeb) (w 0x3d4634388050ffa 0x8cc1078b330695 0x13d2599c27304ea 0x5142904f77828a))) (q (q (w 0x1e36384878c9ef3 0x38ea7bdc6490d01 0x17aa7bec33d0d26 0xf2747c5ed1d1e) (w 0x14727bfc0a907e6 0x16467c4f81828e 0x97a67cc00f00ba 0x15a42e24f8380b6)) (q (w 0x19142b88aae9f0b 0x5146cf4f878c82 0x14827c4c5791b3f 0x30327c5c5791c9e) (w 0x307a7c6c30d06ae 0x26427c7c30d06ae 0x248c4af4f918722 0x327664e8e3a9247)))) (q (q (q (w 0x2972543ca870a51 0x34244ca4f93874a 0x8c10a4d09874e 0x19141cf8d08842b) (w 0xabc2ef4d098c82 0xe343ab42af855a 0x83c7b84f958706 0x1e43b64f718476)) (q (w 0x3e661ca8a5c9f2f 0xd946104f9b870e 0x25e432489909f3b 0x4d42894f9f8c56) (w 0x305660a86ee9f43 0xce27d1c3bb17c5 0x164c3734cf399e6 0x3cac63688049f4b))) (q (q (w 0xe7c1d38f7298db 0x3e9e03c82749ee7 0x3a1a7d4cbfd04dd 0x1d5c3fb4e8780be) (w 0x3eb602f84229f57 0x1aaa7d7c66314b9 0x18fc2f64fb186be 0x3d6412f4fb38c86)) (q (w 0x2a0c15f4f598c2a 0x3d62541c20f1c62 0x3d66321829d0c82 0x19241cc83891505) (w 0x3d9c0a283729507 0x1dd44de8ae5067e 0x3ed617883c30ee2 0x3e9632086451f49))))) (q (q (q (w 0x1f1c3448a8117a1 0x197c26685af1d9a 0x20fc36b4fb78af2 0x5141d38e4f13c2) (w 0xe4447f4fb98af2 0x264435683651f77 0x3a64383873e9f7b 0x27842fb8ac49f7f)) (q (w 0x3ee42bc8e4f1f16 0x3642562c145074e 0x29742b88c790aaa 0xe9433086ef0eae) (w 0x3ed45fd8e37073e 0x5141ca83871f83 0x23941b982f10476 0x19141ac8363122e))) (q (w 0x25b435689330c6a 0x175c7de88710de2 0x190430789830ba2 0x264435386490c86) (w 0x7e1c9911f76 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19949194611137382822494212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,3456759802610970293228846808983953707041439748),(28,887310291930628229),(37,1612345298024325127),(80,7379454324941129851014),(81,900812294652559497),(82,11879645328),(91,108313439240333),(92,9187550532977523703905),(93,999903581619535887),(104,131401304367238),(123,84627611602420354080899078),(131,100067639189659),(132,1860056471401062422),(134,168797668150216573936684183442075429158916),(171,6789226075723727536263),(205,9224371956933029240979),(224,1004423673719980172),(251,1585335794821365789),(252,1585320401322975249),(253,14093884498193632993367),(254,14093884498193163231319),(258,124804368744580),(266,10773132750418941878293),(267,10773348927599370608644),(274,828761848849604741),(278,810742502202318980),(279,1026915284316102788),(280,1026919682362613892),(290,262460819745340580137078677510),(291,10847144907794660253702),(292,10847144912193109417990),(293,5172593862300327173842513933123734),(303,819750800968704134),(304,1035927981531660455),(305,1035923583082487942),(310,10367286364749420593160),(320,1049438230926401684),(329,1806001728584532012),(335,76776050837994528946167976),(339,10773348927599706152964),(340,59488956659663841706005026728650768388),(341,14610321265866765189166),(343,195719848542253),(348,1941645),(351,886396201694690895436865437737),(354,202315508604967),(362,8191183131675536392342),(365,16040902799),(382,123159329702032),(383,125357748822163),(389,14905230450026009223186),(396,837769598330101906),(411,968389374981496855),(420,105014636109975),(441,8412530502476195242009),(444,981889732597473426),(446,140200014946457),(447,1491011),(448,77075920897963378869551261),(471,38085074311363111413989420),(473,9408893424920318804130),(482,80273342496835),(486,900789751375331395),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,756685010740740136),(495,1459208065542299652),(496,1459221259950268420),(499,923348437818286213),(506,1026932878649892996),(515,12027664488512367419398),(516,12027736546106405347334),(527,1035945575865450695),(528,963883583378350214),(529,1035941177416278150),(530,1035945575865442438),(535,1040449724912705683),(536,202317522141225),(541,8597182655676917653666),(556,15053020595190753755202),(558,923326993851793540),(561,932334193106534532),(564,986377388634980484),(566,119860593524899),(574,128452353245149422426816524),(589,11437445226701466705942),(590,1860056470931497033),(592,7933005284632488460420),(593,1544795152240623686),(629,14021128846212858519629),(630,1117003217700716560),(634,15237433991081509568534),(658,5192928279894472839715865408880791),(668,124826092304153396034289690),(673,140754199945369),(674,70126220951332925597876358),(675,14698111124),(676,136904567095465),(746,15436906723),(749,911213333151293993680575471624),(768,136904701313193),(775,9408961004756541432034),(810,13429788191944442740780),(812,15906668748),(813,15906472108),(822,13503584176538181550126),(827,131407076245678),(828,139654017433774),(830,1585328098240086065),(833,1914090322020401200),(842,17248813183),(862,262470492037476336092465086468),(864,140203706269883),(865,1017933926403367090),(866,139654822838458),(877,4686036004056188305456),(893,1751936540138848260),(894,3481897),(895,1769950938648330244),(896,1787965337157812228),(897,10367462027677024051225),(898,1751958533056086060),(899,1823994134176776196),(900,1842008532686258180),(901,7748447747163028619411),(902,4686022493256701829161),(903,3449161),(904,3449175),(905,3547445),(906,3800308532600855928854),(907,178283314408939000453610389508),(908,3252489),(909,3350793),(910,3318029),(911,3318031),(912,3481873),(913,3547409),(914,3252501),(916,3318037),(919,3449113),(921,3514649),(922,3547417),(923,3318043),(926,3252519),(930,2892073),(931,163279154626568),(933,3547433),(934,1769972931565568044),(935,262472305979671133941301526556),(936,1783483730447679532),(937,14499618272979467206722),(938,1819512527466643500),(939,1842030525603495980),(940,12876304794493026664514),(941,2531609),(942,30528992813381748808515604),(943,12618036865012607426579),(944,2548009),(946,3449143),(949,3547447),(950,279249567927812104),(951,129202415255684),(957,3547457),(958,3252549),(960,3252551),(961,3318085),(964,3318087),(965,3318109),(966,252563344724350999821138575364),(969,3023177),(970,3481929),(971,1932088225506574344),(973,14942340130748496445506),(974,1878068121400131634),(975,14610298737421724516418),(976,1396149973305188390),(977,80273342496875),(978,1026900988382969956),(979,900800198816596040),(980,80273342496892),(983,12080021533),(985,1724930340168548422),(987,3514711),(989,1143994578694602878),(990,100617462030500),(991,262463237744553761983627837444),(992,963850593599782998),(993,12950091770787864870978),(994,819735405523927094),(999,3514721),(1000,1035908187637710950),(1003,3416421),(1004,3449189),(1005,3481957),(1008,41376988302077289874502110284488163353),(1010,3449191),(1011,3481959),(1014,307042076661112988414421516332),(1017,684627416702812184),(1023,3481969),(1024,1008886589873487968),(1027,1860053722890649650),(1028,810728206269186100),(1029,657604719426961424),(1030,38884340957047103400135936313234882695),(1031,126041880375618785197236244),(1032,1040455772025438319),(1033,13134568224770857803817),(1034,1278005),(1036,38387195238940657773371433),(1037,136354073264332),(1041,1860056471401062438),(1042,1337628469735735332),(1050,1544768760739938326),(1054,616564870247980526487073112232),(1055,1724912745834758166),(1067,1076477972109123718),(1072,548888),(1073,9408893443614701092999),(1084,1337599329254555670),(1085,138001058799764),(1090,900821092691943571),(1101,8744801638765309755528),(1103,8560320698774741164228),(1105,136904768413865),(1106,631420148985217471730276384918),(1107,4685968444013859700798),(1108,1720444884831576111),(1109,1153045214430617760),(1111,15939428101391309733936),(1112,1042448881696495345230473117718),(1113,1148554809748234424),(1115,1026930679424852100),(1117,1616862093402497118),(1118,1657393389127671825),(1119,1121500773102297223),(1120,8486403092793753395252),(1122,140202162643094),(1124,15053034108739421585474),(1126,1035946125218201747),(1131,983027757818548728225922727940),(1144,1035926878865449012),(1155,4612235513113841639501),(1156,828761849185247365),(1167,136902688022697),(1168,12080873597),(1169,129207515684950),(1170,950367834143244420),(1172,6752319063033396625460),(1173,120960708747417),(1174,3984933591627522580497),(1175,1044961021591625926),(1176,118211593429015),(1178,101167217918085),(1179,564567155623429272985993978004),(1181,136349240836228),(1183,15385147566807594008612),(1185,1477234008990973960),(1230,12618036868861838114889),(1231,98966516506676),(1232,2892057),(1233,3579091739243838603272),(1234,855785096552554646),(1235,1720444885033271358),(1236,6383316631413488566420),(1237,115465033918152339079282710),(1238,68009752131199995640807559),(1239,279253416688271382),(1240,3023205),(1241,1265563178176659478),(1242,3468379737509561810952),(1243,1148536116574019782),(1244,3383639),(1245,8560329696078257004680),(1246,3383607),(1247,2287643984011888607240),(1248,2287643992258225815572),(1249,3416445),(1250,3121505),(1251,37783433354953239219109968),(1252,4612235516962065334364),(1253,4612235513113774637133),(1254,1071984270166614182),(1255,1720444884832018494),(1256,3579082725450735714312),(1257,1153061708313116883),(1258,170428262178854),(1259,1265563178176757782),(1260,1396183508611162134),(1261,18858098736),(1262,12655038443398636167190),(1263,1013432525396541492),(1264,1540282755446104086),(1265,1261048030589820950),(1266,16846127252),(1267,1396149973036736534),(1268,140202162667673),(1269,3383679),(1270,3137917),(1271,815249400431542409),(1272,38386863152508585411797014),(1273,1013428127551529110),(1274,115462211010693),(1275,115462211281029),(1276,138002199650437),(1277,4612235516961729675312),(1278,4612235518062315143248),(1279,7416311777694326096007),(1280,1013411081497002120),(1281,1612349146651205702),(1282,120960373399705),(1283,7674552683927042113669),(1284,2892087),(1285,4686022494356415168604),(1286,210562987049040),(1287,101715093651496),(1288,17114521750),(1289,2941271),(1290,1148519072331514006),(1291,1153058407294894249),(1292,9445561728131117006888),(1293,1148519072331612310),(1294,1035949974515990728),(1295,8707894651363880632489),(1296,3579091739247999860758),(1297,3579091739247999860806),(1298,176478126571600),(1299,136353871487108),(1300,1040449725517078678),(1301,123709488251030),(1302,115465033918161135642271766),(1303,720662262310944904),(1304,123709152665801),(1305,122060220735623),(1306,140202162593927),(1307,1720444884831944759),(1308,1153058407294869673),(1309,3137857),(1310,554002134707068969),(1311,7010469897823791005838),(1312,84122639171612),(1313,120960038019220),(1314,12080873524),(1315,3137905),(1316,3023207),(1317,819739254820618292),(1318,136902688047273),(1319,136349710721076),(1320,20871364656),(1321,84122639761460),(1322,1143998427991883828),(1323,905331839077220404),(1324,196270073970736),(1325,226505905651792),(1326,262470492037476332793191841836),(1327,7932928714643804070023),(1328,101167217746067),(1329,12349513875),(1330,896315842521899142),(1331,14765711508),(1332,3579091732649990455304),(1333,11806740463773598007344),(1334,707149264204234888),(1335,1004420927826411592),(1336,101167352160404),(1337,436900846270660656),(1338,1044947826982305928),(1339,3416373),(1340,118211594494087),(1341,112713432014995),(1342,25703202864),(1343,123709488152726),(1344,3383655),(1345,4612149944718035689513),(1346,1720444883154198590),(1347,8191322743814277611670),(1348,122060489285767),(1349,4686036005155095838768),(1350,4686036005155565453360),(1351,101167217918109),(1352,15033172021),(1353,9408839377325200162958),(1354,572025879065509936),(1355,15237582613719651172374),(1356,6789217058629136621704),(1357,101166009729078),(1358,139654017458350),(1359,13423050824),(1360,13134545706772720951337),(1361,14942159953224739758086),(1362,14430011540),(1363,1017935026519163058),(1364,70730462401132714161053846),(1365,112713432014996),(1366,828748653367836820),(1367,1148555359906676919),(1368,17046683701),(1369,905307647808536721),(1370,76775608134141813517041800),(1371,1121500773102272665),(1372,14899929238),(1373,85772108537880),(1374,1121498015665127448),(1375,3579091732649990471688),(1376,1396185707164614694),(1377,3137847),(1378,38387896242242555199545369),(1379,7416419867934143488133),(1380,16644276349),(1381,9371954918370892693659),(1382,628941247698974383220416757902),(1383,1044961022799585444),(1384,193520556802121),(1385,10200981528),(1386,900803498021822473),(1387,1121496924677243028),(1388,1333156202632519718),(1389,1711436586065633372),(1390,9187523483888545759384),(1391,1477288985042165830),(1392,8634121187518869766340),(1393,8744801638214412869768),(1394,3449129),(1395,882806694182330516),(1396,1661854653530554404),(1397,235851754487888),(1398,7261734054629727131314445433454662),(1399,8634121187518869766277),(1400,1031424932129874068),(1401,12618144956902162448454),(1402,175930383720496),(1403,1396149973036736550),(1404,108210298332287599078989862),(1405,4686022487209388245054),(1406,76774980719648480066453646),(1407,1148542164491976882),(1408,2810167),(1409,1333121018595975206),(1410,616564868735153834017265303702),(1411,1396185707164639270),(1412,1026920778988101686),(1413,188572754493532),(1414,1044961022799282309),(1415,13208332681420103868489),(1416,9408965499558397796542),(1417,833265998501306502),(1418,1148555905367113890),(1419,26297162157928486757777430),(1420,3514697),(1421,2695465),(1422,24181209932205710035435528),(1423,3578997151558109806600),(1424,436899746759032880),(1425,1008921229187940551),(1426,193520556818449),(1427,8191210155471317213334),(1428,1026930674592751688),(1429,1261030437330010129),(1430,12101392913613734617113),(1431,153941761531924),(1432,101167352160420),(1433,6004175131930124231945860250148872),(1434,1950092727203282982),(1435,8634116660276118233255),(1436,3578997151558109700116),(1437,12101501001654193168409),(1438,1049450876786745509),(1439,1044961022798503973),(1440,1477234008990990404),(1441,522466313844583774743157702802),(1442,1148555359906676799),(1443,114861087508179586625798212),(1444,3023201),(1445,486442092244631600),(1446,3579082725450735730696),(1447,436899746289336328),(1448,1589814653826416708),(1449,1148538865957093533),(1450,2924873),(1451,2924841),(1452,136901480063109),(1453,571987392601653286),(1454,2695449),(1455,180871340654600),(1456,8117288054694178070661),(1457,136901480063140),(1458,1044947826981871749),(1459,756683907134595081),(1460,154487894016080),(1461,1121500773102297238),(1462,3579091736498750930966),(1463,1261038134985170951),(1464,15101255830),(1465,279249566853939220),(1466,1657393389127729200),(1467,1396220891536605206),(1468,180871340670984),(1469,990878239617589388),(1470,436900845800964164),(1471,10921530936511311454246),(1472,900818888030822452),(1473,139648446742581),(1474,136904768413877),(1475,1261037034399662085),(1476,2693440830086247030804),(1477,226505905651804),(1478,139654688735456),(1479,1396161517908705302),(1480,12214255669),(1481,92369446740008),(1482,1540278906014556182),(1483,10469998645),(1484,990879889489035411),(1485,125908846542981),(1486,9371909852130196578344),(1487,137454121574547),(1488,7748434238013413949587),(1489,945853788819996819),(1490,136904768397465),(1491,62870046267194771252543621),(1492,1044961022799618212),(1493,136904768413849),(1494,1711489362825265260),(1495,1071983720074371111),(1496,990912325283455124),(1497,124258908332187),(1498,14765162565),(1499,1144038015242321948),(1500,1013423728967811229),(1501,1661854653530554376),(1502,10920801280799883444249),(1503,15033860192),(1504,32644723813277031559643172),(1505,1612349146651058246),(1506,1157565308677652533),(1507,15237506057473788264470),(1508,9408839390520346411162),(1509,7674638264415596716168),(1510,1720444884832018526),(1511,68009493737153780857798792),(1512,13208364209366475923529),(1513,1121523316177813670),(1514,8117346603139205333137),(1515,631419243840446821342454792354),(1516,1013428127752904902),(1517,123709756727494),(1518,118210789040275),(1519,14430027926),(1520,900799093062967305),(1521,1153061709118447806),(1522,136904567234744),(1523,486428896494166033),(1524,896317493198864519),(1525,139654017376430),(1526,32644723813290777401393160),(1527,314470321470415540720478142508),(1528,1612345297018077222),(1529,4058770141607283441712),(1530,8781695141208258961583),(1531,136904701452472),(1532,569517405582540486678446145689),(1533,4058770141607283261478),(1534,2150190453584585897409895756611588),(1535,569516195697485668369336287366),(1536,21104029996760417319555382555177254953),(1537,226506777952304),(1538,13208364209366677250121),(1539,10330568524683177787400),(1540,196270208417840),(1541,1612356293946564678),(1542,828761849185206425),(1543,1153045214095081632),(1544,9445746390018416705693),(1545,120960708944025),(1546,5172633490890096206514906928873608),(1547,828750302635278469),(1548,115458654150789),(1549,120956212289669),(1550,136904701681848),(1551,101167217918105),(1552,828761848245624985),(1553,8781474434586324025489),(1554,1044962122310148135),(1555,1044962122310688903),(1556,115461875736729),(1557,905331838540906661),(1558,124806919266468),(1559,1477220814515478536),(1560,118210654806169),(1561,1013430327111630998),(1562,4686036004055449993264),(1563,1148541614467629206),(1564,8523224525002509566087),(1565,8191210148874247389329),(1566,8449437547608159715461),(1567,1153061709118161007),(1568,572017632124321840),(1569,38387195130844919390937096),(1570,1612349146651205670),(1571,8560329696077853819015),(1572,1148541614467727510),(1573,828762946816958503),(1574,1657394489109307440),(1575,77681785940469776760602760),(1576,828762948696850495),(1577,14647012062339038109700),(1578,8117310574342186369157),(1579,13208332683068834390054),(1580,8781650092015966797969),(1581,1026940575633997924),(1582,38387453520385336395939878),(1583,1720444885033402430),(1584,100066028134454),(1585,12215091254),(1586,126454307201126),(1587,15436316774),(1588,109961632784456),(1589,93701196901639459355156502),(1590,495449290224156720),(1591,136902688039081),(1592,77380661348778229326250146),(1593,125355601207437),(1594,13208440770560342286377),(1595,13134644785966536564809),(1596,15053020599039849799746),(1597,1657385142790520909),(1598,138003139313814),(1599,1261023840260128773),(1600,13208364209366676987945),(1601,15938558890169411821616),(1602,24696938544),(1603,12617996332616565071891),(1604,3023129),(1605,968371786755506323),(1606,118209647976595),(1607,544758600627463339923745218568),(1608,1585320401323008017),(1609,4686035998008270356542),(1610,1585336894333083677),(1611,1396149973036482579),(1612,1396149973036507155),(1613,9408956492909435797708),(1614,846844681832268996679970267158),(1615,8191210140627239051399),(1616,7268746828455278141572),(1617,12027664488512367419431),(1618,1148536116574019785),(1619,1026932878649893029),(1620,120960373399709),(1621,140202162667718),(1622,4612140922126490279944),(1623,13208332681418425950249),(1624,125908847091913),(1625,7674777890300112208007),(1626,120960373399685),(1627,136354408882380),(1628,1117010919182401686),(1629,70124486763719268796407943),(1630,1612358492500041798),(1631,9150400304462475493524),(1632,1396183508611162150),(1633,1144034165945630846),(1634,62871559003799854209179781),(1635,8191322747111268819079),(1636,53199119357155448965939336),(1637,193520556802125),(1638,24696938576),(1639,4612140935322240884772),(1640,13023973324872827199510),(1641,1603350193733673028),(1642,23892623427),(1643,1261128856035860502),(1644,68916889231292180219560093),(1645,120960708944029),(1646,1396172513025081391),(1647,118211393142934),(1648,1044949476249239685),(1649,118211594469559),(1650,127008492937417),(1651,12618036865013211799574),(1652,544738350750986859167602892825),(1653,2804229396311583113222),(1654,14899929271),(1655,14899929111),(1656,195720251220004),(1657,108210298300744259745538086),(1658,1603336998251765833),(1659,8117513257767505510534),(1660,67103426665348848495566983),(1661,11437445226701466550279),(1662,1459210814321369092),(1663,122609975935100),(1664,1396220891536703526),(1665,1603340847884836932),(1666,1603336998922854436),(1667,210015244607582),(1668,129207045185591),(1669,120960709066900),(1670,1603406269162233892),(1671,12101424440460527869977),(1672,19949194611138482535448580),(1673,108312969494662),(1674,10920657160112907026437),(1675,1396163716931960851),(1676,9408965513853189996734),(1677,10920927381589449711621),(1678,9187550532426693943479),(1679,17114521783),(1680,17614238560735380151456110419145769004),(1681,815233455969321084),(1682,1265537886321950728),(1683,1771072098453726330888),(1684,990910128676315293),(1685,125908511432852),(1686,1720444884026376251),(1687,1008926177392558228),(1688,8412683654554367066212),(1689,579421832775745762476176982148),(1690,1044945627757215825),(1691,194065480204296),(1692,1153061709118554175),(1693,1819512527466668073),(1694,122060489285782),(1695,2029358046731439489032),(1696,30239724216328),(1697,1148548762098712766),(1698,968389382095954055),(1699,122060220711062),(1700,108207052178234428816678950),(1701,238045945315336),(1702,235851754471504),(1703,1153061707440586897),(1704,1265555480655724552),(1705,12101519016052702380037),(1706,999917328870793417),(1707,13503584176538181550119),(1708,1026936177184374916),(1709,6789217058628868120709),(1710,29319919473858824393400328),(1711,9187505470039859232936),(1712,1477288984572379144),(1713,70730573144651400432124101),(1714,70730573144653599589597332),(1715,2941239),(1716,122408425186410819356295234),(1717,119688342092277903713206338),(1718,1337624621243465764),(1719,14429167637),(1720,140753260757118),(1721,8191322758109539254407),(1722,31133566412661804285370376),(1723,1148536114828992693),(1724,12349513891),(1725,1130504673687797908),(1726,1771072099553237975048),(1727,154487894032464),(1728,3579091732646768836616),(1729,116010826244244),(1730,127008023134343),(1731,99515802632220),(1732,70125962606845551457730696),(1733,1878060425020194884),(1734,77682892794679637919211686),(1735,1661881595122647120),(1736,3984933620768339263536),(1737,118210990350469),(1738,8560226111637156855941),(1739,27649359920),(1740,140202431144134),(1741,1711436585126035547),(1742,118211594543305),(1743,4685896380919646126105),(1744,8560226109437932347527),(1745,115461875736723),(1746,3800308532600855928840),(1747,9445881521098660233422),(1748,1616826354777767958),(1749,139654822863034),(1750,8620910554218544978298013603348521),(1751,8523395679379461947524),(1752,1720444885033402462),(1753,8117490718327281189009),(1754,8412683654553561759844),(1755,139654688669880),(1756,6493974569610130817159),(1757,116010624778388),(1758,8412665656650008526989),(1759,1076488417469587590),(1760,579423948211471653439678988439),(1761,120960977502356),(1762,828750302635163781),(1763,905324690909896837),(1764,4686036004056188289104),(1765,138003609215111),(1766,140204444491960),(1767,828750302635278483),(1768,7416419879479216906373),(1769,756688860172288040),(1770,1540353673946349638),(1771,828761847977156756),(1772,6789217058628868055173),(1773,38387195193896963441565704),(1774,123709488251033),(1775,945855437818896517),(1776,1148518522240155798),(1777,756658069953642525),(1778,1540298698834763798),(1779,140204377366732),(1780,7932928714642126086279),(1781,7342560826347343609896),(1782,1657384043010195473),(1783,63778253305456582278062212),(1784,59380138213393),(1785,8486470663288422318214),(1786,4665484109443757495728421985124487),(1787,828750302635163783),(1788,101165338599559),(1789,1612345298024783945),(1790,1720444883556876350),(1791,495449291499372592),(1792,7932928701997742358663),(1793,1049447026616762533),(1794,828750302635262087),(1795,1661888742552027174),(1796,4686036000207159296048),(1797,1860038328989663254),(1798,1121526065091354820),(1799,1121523316177797229),(1800,450660955346235410771977764998),(1801,828746454143139973),(1802,9187519006128649724039),(1803,855785096552300583),(1804,1121527164602982497),(1805,12617996332616565317657),(1806,33249260510085932839911446),(1807,1544791303614152742),(1808,210563859578960),(1809,14765711556),(1810,125908847050953),(1811,38387195193896963441631249),(1812,1855527031841275912),(1813,1616862093402554430),(1814,1860034480363323414),(1815,118210789040263),(1816,1603340847884836900),(1817,3579091739248268337174),(1818,436899747497435158),(1819,563003285842878486),(1820,9482775003198496850098),(1821,12617964804669589348377),(1822,828762947891413139),(1823,1126026915805282482),(1824,70126147096801536703266948),(1825,14765670533),(1826,9187528000683587739782),(1827,887310293809660038),(1828,9408965504507206680751),(1829,125907571515539),(1830,14899929286),(1831,12655038445049581330454),(1832,7416419867933875028103),(1833,123709488177287),(1834,1153045214564941977),(1835,77380661294717441678770326),(1836,122060220809351),(1837,120959769223301),(1838,1148519072331612326),(1839,10268876925),(1840,9408884439714182586569),(1841,8301967182757513920662),(1842,17114521753),(1843,9445881514501254799550),(1844,1121522214787014809),(1845,8191295734861366821014),(1846,1008890439305035872),(1847,7416419872882147139734),(1848,810740302977540228),(1849,9408879933364501004454),(1850,936859236700397701),(1851,125908175888532),(1852,8560329699926145007752),(1853,103374594981762691779313686),(1854,175926021529617),(1855,136902687924377),(1856,7010555477762455486575),(1857,8117288054694513655941),(1858,9445746397715132317841),(1859,118211594215559),(1860,140754200338633),(1861,118211594543254),(1862,1121495824964198548),(1863,71335183677961894102401192),(1864,140754200355017),(1865,14094540948),(1866,1396185707164614678),(1867,1013431975909367965),(1868,886453927976544622506294968326),(1869,1121496924677243037),(1870,4686036005155297280092),(1871,9187518998432538239112),(1872,1720444885033271351),(1873,15101255833),(1874,1914069978505052168),(1875,981897982155882520),(1876,76775349875234927529214087),(1877,99516138307731),(1878,1544801748974714930),(1879,1396185707164639254),(1880,122060220784775),(1881,11437553330685045284889),(1882,1720444884832075831),(1883,140754200355045),(1884,8634089656273023344775),(1885,15237433991081979469849),(1886,855785096552431769),(1887,202317522083857),(1888,828761849185116293),(1889,123708817047700),(1890,140204444549345),(1891,14899929223),(1892,8449626711987856973988),(1893,1040453574143393927),(1894,4686022490508124471376),(1895,115465033918153988346667030),(1896,122060220457095),(1897,8560329705975069728903),(1898,6789090952341408063624),(1899,71637304344289428509073540),(1900,4807505549463016331527576549130372),(1901,122060220211335),(1902,215426352508498191853126230041),(1903,59152795997940253360276976861945643044),(1904,1040455223679312073),(1905,9408970018003512787175),(1906,1153045214564941981),(1907,1153045214430625999),(1908,1616862088905768998),(1909,1261048029516054545),(1910,10331005444226245926920),(1911,1720444884026613847),(1912,14093884498192760496183),(1913,140754199961781),(1914,62870636581021727692275848),(1915,8302034753246612496544),(1916,125908846977172),(1917,1031445274437263513),(1918,14765162643),(1919,125907571474579),(1920,1044962122512498852),(1921,1013430876397756576),(1922,8302034716959037333646),(1923,1121496924475826239),(1924,1153061706366836926),(1925,100617462030469),(1926,1261030437329993745),(1927,127008694264015),(1928,1474627),(1929,950360688592978068),(1930,2576128491667288936085707345477676),(1931,1044961021792952484),(1932,1026932878649892999),(1933,8634089656273022886021),(1934,124809335308436),(1935,193520556818509),(1936,136904567087273),(1937,1044945627757215877),(1938,252559716987521837668862312452),(1939,136904701305001),(1940,900799098633592913),(1941,1657385142522028080),(1942,1008926177124515936),(1943,262470492037476332790507159556),(1944,12101501009351378804804),(1945,1612349146650796070),(1946,122060220588179),(1947,11363649242107862130708),(1948,8154384229017440518280),(1949,8560329705974398263431),(1950,119687567288493311217205314),(1951,8449433044008532385925),(1952,631424986680973997978596769954),(1953,120959769190533),(1954,824258249557876869),(1955,3137833),(1956,314474552710658079586943049764),(1957,767593855538055190724932517913),(1958,11437373172956055117849),(1959,1071983720075411495),(1960,581901637915068522064276430873),(1961,10920927384338698674184),(1962,101167217770649),(1963,1071984270166999175),(1964,1058473471284527272),(1965,2150187984958800258232302042628102),(1966,129202885140508),(1967,828750302635253896),(1968,11437445230550093045801),(1969,1720444885033345086),(1970,4686036001307274756144),(1971,732935767560217198755594944537),(1972,2535571103424878000936832075251758),(1973,13208364209365737611315),(1974,616563659809338729035837325480),(1975,968375085693083795),(1976,38387195256937462955900969),(1977,8670938089729584783423),(1978,12101528030949210136644),(1979,15237433991081509568537),(1980,12617996332615760011289),(1981,1657393389731881008),(1982,846844681832268992830538719254),(1983,69217054412140212074381445),(1984,12617996332616565317651),(1985,819750800968704151),(1986,1013431975908999325),(1987,140203504623711),(1988,4685909891718528237593),(1989,4685909891719534927894),(1990,100617461989529),(1991,12282405017),(1992,1925173),(1993,2150158270771006118244577152786476),(1994,224857241853998),(1995,2693503884329522348057),(1996,309517049676330112222436474926),(1997,37782842978067640652152878),(1998,1121495824024707225),(1999,1121525515469267053),(2000,120959433875613),(2001,1153061709118447799),(2002,140754603040993),(2003,10920801280799883427865),(2004,402911936794586905668454704529741002719236),(2005,1652879341253935148),(2006,1035941177416278183),(2007,2251609940426824538008949281472556),(2008,140754199961753),(2009,129208187396260),(2010,5050901877835202349457754185580569),(2011,572013784035156041),(2012,4685968444013389733913),(2013,15772057725),(2014,136904970141849),(2015,59485042142221567771490256506192969732),(2016,3870623908407414801415768477177190984829548860249354598962506219237186956299891580950),(2017,1148554809949618277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739529,get4 s2739529 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739529 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257c4dc85711c35 0xe7c68487410dde 0x8ec2778fb51ece 0x245c47286a305e2) (w 0x19141ac83630646 0x260c3568fbd10e2 0x25b432186410c1e 0x25e47d986a70de2)) (q (w 0x386e4c88fbb1f86 0x3d927b3c54f17dd 0x23941d3898305e2 0xd641b189171eb2) (w 0x386c4ca86ad1322 0x3d227dac9911f76 0x23941d3898305e2 0xd641b189171eb2))) (q (q (w 0x386c4ca86ad1322 0x3ed44bc8fb3040e 0x143270dc9911f76 0xfd42854f498d42) (w 0x99c2fd4f599c86 0x99e3eb87e51c62 0x36b27d9c5711439 0x207440f8a810fb2)) (q (w 0x224a6d6c5d1102e 0x24ae2a685591256 0x2f423cbc7970fd1 0x1c443f2899d0d1e) (w 0x7ee2bc81fb1052 0x16a626685790b51 0x20ac34083c1139d 0x192454087e70ff2)))) (q (q (q (w 0x2f427dac6b30cbe 0x1dac7a54fbd9492 0xf043e9820711fe 0x2b446678b4b0722) (w 0x3d1448b4f4b899a 0x144c67486a107ea 0x253c23081350a1a 0x15342ac88931f76)) (q (w 0x13341fe88e51e96 0x2132230c94f12f2 0xbd47aa889303c6 0xe4447f8b4b072e) (w 0x2d542164ce9899a 0x3d742894b558bba 0xf5c674854d0ab2 0xff4230887116aa))) (q (q (w 0x25e44a784cd0ba2 0xe1c35a8a5c88c3 0x142c2a689c719d3 0xf5c330866305da) (w 0x31dc2ee867f0d0e 0x1f243e687d70ffe 0x13dc50e85710b5e 0x1744499863508ce)) (q (w 0x3d164a784cd1306 0x142c28781290add 0x11847a2895e9e97 0x1bc47cf896d1322) (w 0x18ac4bc86251306 0x386c47286ab0c5e 0x1774214867e88c3 0x209c41587d70ffe))))) (q (q (q (q (w 0x257c1198f731ec6 0x3ed465e8c05188a 0x265432f89910c92 0x25e44a785d108c2) (w 0x1894315862f1306 0x3eea230ce1b11ca 0xefc67c4f4586e6 0x14b4350842317d2)) (q (w 0xa742b881550a52 0xa8623584670542 0x3f021dfc5711b21 0x357c48b823b028a) (w 0xe4447f8395070e 0x18d432086450532 0x118417882651266 0x188c4c1895f0ba2))) (q (q (w 0x18a44bc89910c92 0x82c49f446b9c36 0x1ad451e87c914ba 0x16ac26484c10d6e) (w 0x24cc31a8d911392 0x4ec7054a3d8c92 0x13bc2ee818d0faa 0x144c28683d7088e)) (q (w 0x15342ac88930252 0x33e632485d1147a 0xcac4de83010671 0x2f0447f8771040e) (w 0xe7c11d8a830786 0x15c47c386ef122e 0x1924235887119f2 0xbc432086451322)))) (q (q (q (w 0x18a44bc85d108c2 0x386c311898312be 0x11ae2d286ab0dea 0x15c41c8843b11fd) (w 0x3d14438892b147a 0x118417888c31322 0x18a44bc86231306 0x11ae23585151c36)) (q (w 0x28f648b8f6d11fd 0x3af2541c5a51b6d 0x19247a84cf9873e 0x253c13285d70c66) (w 0x1d2c10382749b23 0x16bc1eb87d30be2 0x29a6321863f14d2 0x1ffc68785f71e55))) (q (q (w 0xf0c3ba87770e1e 0x15c4377839f1f2e 0x25e430e898314d2 0x190432289911b22) (w 0x1e426682f11c36 0x382e235894f08c2 0xe7c641874b1665 0x3e242bc891714e6)) (q (w 0x2cce03c84cd05e2 0x1bf43a58777115d 0x23fc5998372915f 0x22bc13a85d7041e) (w 0xbc44a78079099a 0x10dc3c98f2a9667 0x17c44c183d70cbe 0x81c59989790c3a)))))) (q (q (q (q (q (w 0x382c4ca88af04ea 0x386c321863f00f2 0x253c266846105e2 0x78449b463f88d6) (w 0xe5c2a688931482 0x19241c88b4b11fe 0x118417882651322 0x21c4235894f099a)) (q (w 0x2a62321c5d70c7e 0x213447f889303da 0x18c03b8391072e 0x21c423082f114d2) (w 0x264432189790c7e 0x1e4e235894f099a 0xff40948adf0a25 0x24ac2ac895f1126))) (q (q (w 0x1c3c3e785b10a9a 0xe7c1e187750ef2 0x26443c985710dde 0x118417886410c8a) (w 0x21c4235894f099a 0x25e430e89830c7e 0x2dfa321ce1b0c86 0x54c1a88b6b0466)) (q (w 0x11841cf83a7122e 0x190c4ca863f10e2 0x15c42bc89228f27 0x21c44bc879314e6) (w 0x190c4ca88af0c7e 0xbc4235894f099a 0xa84575479388c2 0x197c4af8f2b1006)))) (q (q (q (w 0x118417889831f6e 0x21c4235894f099a 0xa8632189950c7e 0x386c150861d0f25) (w 0x19343258a5c8543 0xa846e6896c88d7 0x357c6cf89168c7f 0x26544c8839111fe)) (q (w 0x99417882990c7e 0x29f451b464388c2 0x1acc6af89171a12 0x18fc1c8899511fe) (w 0xa64321895f1322 0x190e230826505e2 0x3db43c9cf9111fd 0x31041cf83a7122e))) (q (q (w 0xa746e689950cbe 0x994150896d05e2 0x224e30e898308c2 0x28f2321ce1b0c86) (w 0x3d941c88c75073e 0xa744c189911f6a 0x265423082f104ca 0x350448b48af8c7e)) (q (w 0xe1c1ca8d5f1e2a 0xe446c888ff098e 0x188c4a7899100f2 0x24cc31a8299115e) (w 0x118413282f11c36 0x25e431f89950c86 0x346c5b787069247 0x2b9439787551932))))) (q (q (q (q (w 0x1dc43ba8667137a 0x245c68483c3151a 0x23fc1c383951abe 0x248c4af89910722) (w 0x18d414c863f132a 0x118413282f11266 0x1bc46d3429992f2 0xa844b684670c8a)) (q (w 0x5dc5e3872a9247 0x2a541cf83510276 0x8cc11d89171322 0x1e417883fd0fc2) (w 0x197c2308629129e 0x18744c18923132a 0x386c32185710532 0x3dcc76882628fc3))) (q (q (w 0x1f844af8991152a 0x118413282f1053a 0x187449189951306 0x190c2b88e1b0532) (w 0x190e3788fa48533 0x3a844ee89e1107d 0xe9c41fc1450fc3 0x1ece3d98bcc9247)) (q (w 0x6445a18ddf0edd 0x230c09782ff1c0a 0x23fc70d862303d2 0xa6443889910722) (w 0x25e445782a112da 0x1a3c3f28bd0915f 0x197c5e687b31052 0x38f43b747b387fa)))) (q (q (q (w 0x376c4268df904c6 0x54c5008c1700c6 0xff4600891703d2 0x9944998635053a) (w 0x224c70d429d9306 0x18a42338fb3115e 0x119e70d88af0c3a 0xbc4314829d129d)) (q (w 0x119c4af8e1b0c3a 0x25b414c88711322 0x118431f89950542 0x190c4b64299915e) (w 0xa861b28792853b 0xd8c7dd446190e2 0x245a233c9910532 0x23fc75d863f86b2))) (q (q (w 0x35c42b88f450722 0xbc41e187711322 0x1ba41cf846711ca 0x191470d86a5132a) (w 0x29ca321c2990c82 0x190c314894f099a 0x15c423388e505e2 0x2654374839f1ae2)) (q (w 0x191470d82990d4a 0x11844ca829d0c82 0xe9c6d2429d8532 0x245c1ac879288c3) (w 0x326468d87008c83 0x1dd411c89bd15ca 0x1d441e1876d0ee2 0x2a343338387072a))))))) (q (q (q (q (q (q (w 0x23fc1ac8917074e 0x25e44a7839100f2 0x24cc31a861d0c46 0x26444388e1b0532) (w 0x119c47282f1053a 0x31d431f88fe8c6b 0xa7414c8fb50722 0x260c23388e51322)) (q (w 0x3d1c5de463f8c6a 0xbc41d3823b1ec6 0x25e4314894f0c82 0x260c70d88710c7e) (w 0x264423388e50c6a 0xa64150829d0532 0xa7601b822c8533 0x1b42150c5791ef1))) (q (q (w 0x3442233c57b0cd2 0xba413a4635804a 0x5745d1463f8416 0x16c2320c4fb062a) (w 0x190e262843708ee 0x201a322c3a31a59 0x1e421b46698612 0x1db627185c48da3)) (q (w 0x1dbe3a882390e01 0x1e4e0a2823b1cf5 0x213635a85330d95 0x16ac2d7854f18f1) (w 0x4fc0a1870890e3 0x22be0b38b709127 0x3df2461c6b31799 0x23960a280450086)))) (q (q (q (w 0x23fe1d483a30ea9 0x273a14cc2991319 0xbc0c849179816 0x24ce0998b9a9257) (w 0x24de1a882330bfd 0x2f344a7c6890bf5 0x1554648495f8cbe 0x25e60a4870092db)) (q (w 0x260e16182c90bf5 0x1d524c6c54d0b61 0x5d24c8c79b0416 0x9ca4cac0650286) (w 0x27762048045009a 0x125e24f84970d09 0x92224fc71b00f9 0x27861388275057a))) (q (q (w 0x92251ec07304e9 0xbc41394a69851e 0x9c4153827294e7 0xa9e5fe8b0284e3) (w 0x1ea2185c7070615 0x312c6fe4a99810e 0x97430b495f92be 0x2cce00e8d1495d7)) (q (w 0x2d0e00e802304e9 0x2dbe31e863b100d 0x1d425b8c0bf00c1 0x3ea2175c2eb05c6) (w 0x2f25bfc38d0706 0xdd440340bd858e 0x1a3436542c78672 0x201e23c868686eb))))) (q (q (q (q (w 0x17c4019c0331ce1 0x31e440384589737 0xffc0348432900f 0x2e8e11d85fe80d3) (w 0xa8a5fec147192d 0xa6440642a38532 0x2bbe14c8aee901b 0x2aa2570c29915c1)) (q (w 0xa641d94aa98532 0x312e14c8c708767 0x32452c2991149 0xa64009400d8532) (w 0x5e14c80168027 0x3592431c29910c5 0xa646b14c718532 0x324614c8dc09907))) (q (q (w 0x20f264bc2991a65 0xa6475c483d8532 0x345614c8f1a9a13 0x3d02582c2991609) (w 0xa6459b4d338532 0x92e14c824a966f 0x1a1a14cc307058d 0xb1e33f866d05c6)) (q (w 0x20226a0c14b0f51 0xbc43434d63801a 0x35c61d287549acb 0x364600680170f89) (w 0x346cfc0170f51 0x370626e84d71a12 0x377e26e84d71985 0x3400b80130fa1)))) (q (q (q (w 0x386e34b86e69c17 0x358a738c6270895 0x62a6b1c0170026 0xeec1254e7b8276) (w 0x3400b83d48497 0x3af61de82a29d73 0x3c0274cc04b1d31 0x4c6cf4ed18c42)) (q (w 0xe343aa4d9f801a 0xffc28f4f018706 0x80c0ff832e9e37 0x395e1de8e569e83) (w 0x39227a2c3bd0dd9 0x19743764e49877a 0x3c6e0a48f1a9e8f 0x3d460f081e91115))) (q (q (w 0x3d760f081e71065 0xd2a7b6c1e110f9 0x3140744f7384a2 0x1ef611087bc9ef3) (w 0xec61db83b10545 0x20ca7bec4af0dcd 0x2f5a7c3c1ef03e6 0xa8c59b8e490d2e)) (q (w 0x3ae60098eb89f23 0x1a126c8c0131b21 0xb0c1234f9f8cc6 0x3ea668b8bfd1f4b) (w 0x1b4a7d9c0f91011 0x1a244e74fbb8cce 0xec459382a29f83 0x24de1cf89369f87)))))) (q (q (q (q (q (w 0x10b27e2c6670d01 0x57449d4fc788e6 0x2fac30a4fc982c6 0x284e5098ce69f97) (w 0x1a127e6c1ef0315 0xb6c0ed4fcf9692 0x2c605881b285b7 0x24ea7e8c6250d51)) (q (w 0x206a7e9c14b02a2 0xa8a7eac4db09c2 0x2f1c3fc43818702 0x387e70f8e3a9faf) (w 0x206a7ecc14502e5 0xfe47144fdb8b22 0x197c6054e29893a 0x3f760a587c49817))) (q (q (w 0x3f7e04880850f51 0x196a7f0c14b0f49 0x3cf27f1c5ed0912 0x1dec4024fe58e02) (w 0x3fa63248b549fcf 0x8641514feb899a 0x3fb61968333061e 0x13047f7c40316d9)) (q (w 0x9042fd4ff18aee 0x193c7b44ff38cc6 0x3fd60a588089ed3 0x3d7e5638f5f1011) (w 0x276c0bb4ff783de 0x3fe603a82f513b7 0x1bba7fdc2e70785 0x206c2d08ffd8cea)))) (q (q (q (w 0x5da7ffc6a116a6 0x1e5421a4d519aa2 0x16142c7881aa003 0x1f9c7b5833aa007) (w 0x339c3dc87b50ed6 0x40161738fc49ed7 0x3502803c06702e9 0x12942124d4182a2)) (q (w 0x1862804c45108aa 0xff465e500b8cba 0x2c161d88b04a01b 0x1eea7eec1511fb9) (w 0x5ca807c1510296 0x38ac622475b8eb6 0x404e1038e30a023 0x1ea280acbe907a1))) (q (q (w 0x113280bc15d02c6 0xf5c70750198962 0x1a242514e0f8cfe 0x128e3d983fd133a) (w 0x2c9a80dc4d30b61 0x5341a74b27876a 0x3b962c98ee4a03b 0x2ada80fc1990369)) (q (w 0x1cf479e4ab78776 0x10142018f2ea043 0x402e1fb900aa047 0xf0a812c4d30d09) (w 0x31c078502785ea 0xbe417b82a2a053 0x40b617a8deca057 0x2d826b8c3a11ae1))))) (q (q (q (q (w 0x3f3c5924b61824a 0x128a817c4d305ea 0xd7435544a38cbe 0x40ce54082a8a063) (w 0x2bf23a2c74504e9 0x12de33984b3096e 0x40d648586291221 0x40ca81bc6910bf1)) (q (w 0x177c3ef87d50e96 0x40ce18185d1041e 0x151214cc9bd0531 0x1ffc795485790ae) (w 0x9d439e82eaa073 0x1dac5bb49e193c2 0x40ee06582a296ef 0x24ea81ec66714b9))) (q (q (w 0x16c30b503f810e 0x3f2e7e58616a083 0x5c00680130f4d 0x40fe049903ea087) (w 0x385e13783b11c2d 0x17b2822c0070459 0x402a823ce8f0562 0xed475e500b8466)) (q (w 0x20661fe8818876b 0x38c275ec4d901d5 0x135c7734c099812 0x3ac16782fa9dcf) (w 0x130c2d742cf81e6 0x412e0398d26a093 0x2bda826c7071e01 0xe9411a8b030ec2)))) (q (q (q (w 0x11d623a87ec95ef 0x413e017802d0bdd 0x63a828c06502ed 0x2b1e0f68ac71252) (w 0x382a6c0c0791b01 0x7bc2e64e0b8b32 0x36062668d80a0a7 0x18ec6428fbd1301)) (q (w 0x291c6424fbd8c72 0x26c46b24a479a0e 0x12743328c02a0ab 0xb9c7805057897e) (w 0x2c6e58d8942a0b3 0x2fd282dc01d1686 0x19847d7505d8ce2 0x2dfe18f8b7e9f5f))) (q (q (w 0x3cfa82fc66f13a5 0x54c7ee4f3f861a 0x32ee1ad8cba9fbb 0x1e325e4c5a11791) (w 0x3d047f6478d8792 0x3d6e1e48f5a9e83 0x3da225bc66f096d 0x18dc2354f698c6e)) (q (w 0x3fb61e4902288d7 0x3ea27d7c6391f5d 0x12fc7144fa98006 0xaa610782a89c53) (w 0x201a7ffc69b1ffd 0x33c476f4807878e 0x2d0e5a18b7e99e3 0x2e625bfcf490659)))))))) (q (q (q (q (q (q (q (w 0xef47ff4edf8232 0x201e64288069e93 0x9ba603c079180d 0x7b40c84fff95ca) (w 0x20bc3488b34a047 0x2cd632f8dfd18ba 0x5e223ac4750d09 0x18a44bf4c5d80ea)) (q (w 0x1a6c1a9506192aa 0x3f6e2c38fdaa0c7 0x3f0a053c0a708f9 0x29aa23ec3b11876) (w 0x359c2fe4a6b8466 0x3eae7d5866c9877 0x2c5a7e1c38f1129 0x387e0a28e1f0d22))) (q (q (w 0x36a611d8da918e9 0x2c7a4edc07313b5 0x122c0de50658476 0x2c6e58d8274a0cf) (w 0x231c1c08de71e89 0x134c51290269e8b 0x16841de8ffc944b 0x409e04581889ffb)) (q (w 0x183a75ec0c71d79 0x41a62e9861d0cde 0x3102835c4db0b91 0x17040c8506d8cce) (w 0x7947ed85c8a0df 0x1dac3f38cf29fb7 0x273a3dac7b90f6a 0x23940bb4cf3929e)))) (q (q (q (w 0x26f44dc872f20e3 0x16c2839c7710eea 0xb9c3ab4a099412 0x135c781507585da) (w 0x92e1ad824a9e07 0x81283bc1630f75 0x41e60098017001a 0x221a7fac1511fe9)) (q (w 0x275c0b9507b871e 0x4fc3ad832093af 0x41b43aa475b860a 0x4fc4eb506d91fe) (w 0xe34836507d89e6 0x13ec5d0506d8706 0x26ce4d981729743 0x203a836d05920d9))) (q (q (w 0x83c693480f94ee 0xfdc6b0507f80f2 0x3f3e7e785ae9ac3 0x10540b1808316e1) (w 0x26840b9508184ba 0x421601b8512a107 0x2bca843c3f3161a 0xa8a579c3c90796)) (q (w 0x7943b6508984b2 0x416682c83c28edb 0x422e05481330379 0x6640e48d1501d5) (w 0x31c0ee41c9836a 0x174c30f8acea11b 0x77425380f0a11f 0x129430d5091818e))))) (q (q (q (q (w 0x131c33f5093953a 0x13448008730a12b 0x1d52800cc5d00ea 0x425284bc3850726) (w 0x425677784590c96 0x235c2788cf50f3d 0x11fc1fa4cf58a3a 0x426e01085e0a133)) (q (w 0xd4a84ec2e50785 0x28b284fc3b30626 0xa8615084f52016 0x2e6227ac1211011) (w 0x27ac1504b998242 0xa862bc81451372 0x1d44383873d1f51 0x4c00b83cea017))) (q (q (w 0x42861f983ef08da 0x320c00b83d30a21 0x428e2368013001a 0xf2e1e483cb0a35) (w 0x41423c6c0450f19 0x51476750518286 0x2e2e2bc8b8a9d9f 0x1e43a3c74704e9)) (q (w 0xc7e18f8274a14b 0xbc40bb87310dfa 0x13e423683d0a14f 0x10541f583e309f6) (w 0x114c22a850d081a 0x8041e950a98c46 0x1a7427d8617184e 0x1434289802f087a)))) (q (q (q (w 0x26aa854c6232152 0x3abc72789ab9586 0x5da561c579074e 0xb0c82650ab8e56) (w 0x429e03c90a6a15b 0x147428f85770f19 0xc7e3a5831e8f1b 0x1f4c59d85190b5d)) (q (w 0xbc4853831f0f32 0x5da59dc079099a 0xbc0754d7f9afe 0x42be1fa90a7806a) (w 0x3e02858c4f10a39 0x9482d4f8189e6 0x42ce0948fc2a0b7 0x428c5d384b50b89))) (q (q (w 0xfc401a83f31a2a 0x345628684f90a26 0x42d617882f5106d 0x42de08e812d1001) (w 0x4a85cc0bf01d5 0x222a85dc47f0952 0xd9c30050bd871e 0x430627c850ca17f)) (q (w 0x142a15fca81057d 0x2b2c0ee50c389f2 0x2b2e062909103aa 0x2542595c1451655) (w 0x1a8a848c84f00ea 0x2ccc79b50c589f2 0x38c43ef874b0e26 0x8ec181820f2066)))))) (q (q (q (q (q (w 0x2de65bc8434a067 0x2c5c19e868f1875 0x30ee70f8693162f 0x144270fc3d71025) (w 0x315a14ec5f1053a 0x16440ef50c78476 0xf742f050c9819e 0xc1c3df50cb8422)) (q (w 0x30ee0a28c3a8f7f 0xff461d50cd8476 0x106c30d50cf8476 0x3cba868c67304b6) (w 0x339c3af8dfb09e2 0x2f1c1cf8f46a1a7 0x435e26b85c2a1ab 0x170a86cd0cf12a1))) (q (q (w 0x2b5413a50db89ba 0x11b41e950dd85e2 0xa143eb901288db 0x437e3498ce6a027) (w 0x26f44dc83f71939 0x5dc119872b0c32 0x12e264ec145137e 0x163c2e550e1819a)) (q (w 0x382e2d08e0aa1c7 0x1314872c5570b61 0xb8617083c2a1cf 0x37ba874d097074a) (w 0x3d0c286818909f6 0x5440a583cea1d7 0x43ae7a190eb0a26 0xb82876c13510a9)))) (q (q (q (w 0x1dc5a642e18752 0x436088810ca1df 0x4463d9868b0945 0x6f2251c4c921c9) (w 0x157a3d9ccd91b7a 0x1fc0c3455f8eb2 0x1d660368892830f 0x280a63fc06d18fd)) (q (w 0x147a6dec6610806 0x4396449870909e6 0x144a878c61f08a9 0x1bec3bf50f38252) (w 0x43de34e85f0a1eb 0x1e9a87cc25d0c31 0x8ec5f850fb8116 0x154463c4bf199ce))) (q (q (w 0x3bba87ec5af0b56 0xe947fd50ff8cbe 0x1e6c881d0972203 0x441e0f3883aa20b) (w 0x25e267ac3f919e9 0x10c3804979828e 0x10b401083e0a213 0x1df479e510b886a)) (q (w 0x13644dd510ba216 0x443e3cd8f00a21b 0x1c22888c4a32209 0x40a2889c115021e) (w 0x1e2439f502989b2 0x1a3c28b85f8a22b 0x2e1c109909aa22f 0x2e1e3168ace8427))))) (q (q (q (q (w 0x17aa83bc15d20ed 0x426e272848308fe 0x2cb288cc00d07a5 0x224c3c2511b87fa) (w 0x31fe63f817707c2 0x425a88ec12d1c81 0x13e45a9511f9546 0x115402a844a96a7)) (q (w 0x448e52a8876a243 0x4382892c16306a5 0x54485b51278b22 0x1c1c4bc8cfaa16f) (w 0x44a61d08d710ea2 0x354a3f9c1370fe5 0x13cc6434d5380de 0x447e88f8172990f))) (q (q (w 0x3efe1fe875f1f7d 0x2a044f58fc117a1 0x11d48024fc18cbe 0x447a147c28f05ce) (w 0x1a7c2a24475a0e2 0x28f61798a3ca00b 0x28267accf50a41 0x41c607980ef009e)) (q (w 0x1bba892c25d2249 0x40cc4bf512b8b42 0x415471850339312 0x44b60a28ac2a0ab) (w 0x44be4dc8a811f7d 0xcea59dcb3b1671 0x445e34991171ace 0x29c2898c7792209)))) (q (q (q (w 0x393c6f2513386b2 0x2b162bc8145158a 0x133c03b87450b5d 0x176c4a1474585de) (w 0x1e5437e84cd05e2 0x3a4c65345db8ffe 0xccc74686a11852 0xe9c4694ca7825e)) (q (w 0x3d740c84de591d6 0xd946534e8d80c6 0x44d61af818a994f 0x1bf43bc8a6b1779) (w 0x29ae17887310e66 0x1aee35d83ab0da9 0xb5c30884af0ced 0x1bb434c90630a5e))) (q (q (w 0x133466646778dd6 0xd4436f86a8999b 0xe444c746a9939a 0x30f289cc8fd226f) (w 0x1b747484c3d826e 0x312268ecce51a3a 0x35dc4ae513b82ce 0x264c48a913711fa)) (q (w 0x262c1ac91389aef 0x238a6bbc9151aee 0x3334178894d0c5e 0x15c436b4c85990a) (w 0x2a1e1a88a87073e 0x163448a8ced12b9 0x1334766513992ba 0x33b62b88ceca27b))))))) (q (q (q (q (q (q (w 0x13342d78b491999 0x32125a4c94d19da 0x25dc3568cbd1492 0x10444c083f717ca) (w 0x238c1788bf2990b 0x18e431b8c8506ba 0x10444c083f70c76 0x270c5d68e428c77)) (q (w 0x1e8c2b88d07104e 0x18f431b8d450a4e 0x263c27b863b17ba 0x44e44b5898b1692) (w 0x18ee48a895d1aee 0x29125a4c6230c25 0x8d43b74bad86ca 0x161c2b085c48edf))) (q (q (w 0x144c88e850a97bb 0x164473585c497e7 0x139c07d8ca0990b 0x17140ec81dd0a1a) (w 0x3214850858709f2 0x3ee1f983ef07d2 0x17b2642c8151759 0x9bc2fd82070b9e)) (q (w 0x4042650c6fd0fce 0x97a676c3ad0482 0x341e30a861300be 0x17526bbc7d71a05) (w 0x181629386a30c0a 0x39ae2f682b51d1d 0x42226aac5891aa9 0x8062e9861b0402)))) (q (q (q (w 0x34da742c5891d09 0x12a42724d3780f2 0x2d4a844c6ef2023 0x5841e74b538aca) (w 0x740b9511d82d2 0x101461d513982ee 0x3f241a942438486 0xe1c78a513f861a)) (q (w 0x44e43845141872a 0x1dd44de872f1932 0x3542d751438ee2 0x3aec39587c702ee) (w 0x44240bb5145828a 0x1cd464c833f2272 0x11644b687d30ed6 0x1d443ab91450aee))) (q (q (w 0xf0c1ca838705ca 0x3cba172c1451c6e 0x44e40bb896d0086 0x1f3c64c833f0aee) (w 0x1de44de8ebb0e5e 0x38dc17287710eea 0x187430942e5828a 0x99c4144f2f8ba6)) (q (w 0x230c32f86db104e 0x15ba133c6490ba2 0x4426289850f0a7a 0x451641c809711e5) (w 0x25c049814b1015 0x21040a590faa28f 0x6440c58e05228e 0x42842b3850aa1f7))))) (q (q (q (q (w 0x45263508e92a28f 0x9bc23982ad14b9 0x1162156c2f10d0e 0x1a84293514b8a9e) (w 0xf441e98526a29b 0x1d5c3f78654a29f 0x1fbe2648c7a8cab 0xc6c1cb8a410659)) (q (w 0x454630e85ee98f7 0x147446b84f10f3d 0x1f1c32789b9093a 0x133435985a9138e) (w 0x381e7038f2aa2a7 0x358a8aac37311b5 0xfd28abc59b0b2a 0x20242458c270c3a))) (q (q (w 0x3a0c2898189037a 0x1a7449085690252 0xe44465515989f6 0x45761c88808a2b7) (w 0x431a6bcc3651af1 0x20226b3cf611ace 0x444638d7922b6 0x2e42c80150016)) (q (w 0x21661fe84cd16d9 0x3f1a6bcd0a107e9 0x1f0c2c04f6188ee 0x1f0e74983f48b03) (w 0x2b6a77bc56b1ded 0x13340fb4fc78a9a 0x456e252842283ef 0x457e4508d870661)))) (q (q (q (w 0x17e21d5c3ab1a59 0x43ca651c5fb1946 0x1e141ef4d2d8a9a 0x1e162a78d9a87bf) (w 0x457a8b0c2f11a4d 0x80c4658391072e 0x144a008c01103fe 0x3b145f541ff8ad2)) (q (w 0x80e30e8bd30c2a 0x3b928afc4810b8d 0x171a772c6f10ad2 0x15a466d51638ac2) (w 0x10e0218174a2cb 0x459e119861b0fa1 0x35c253fc15514fd 0x2642285169872a))) (q (q (w 0xf4c1e88caaa2d7 0x193c365516d8022 0x45c621485dca2df 0x441e983d119c5) (w 0x37f432e916699c7 0xf441028c411046 0xf0c3b889eb0022 0x15c48a75167874e)) (q (w 0x44178916722e7 0x338c3e2916d0f76 0xcec03387bea2eb 0x1d940bb91391932) (w 0x448b947bf8e5e 0x1f443128612a2e7 0x81436b8dfd0cba 0x1efa36bc01107a2)))))) (q (q (q (q (q (w 0x45aa3e8c52b0276 0x20a43e890430c5e 0xbb4173880b0dae 0xf548b9916705ea) (w 0x338c3e283a722ea 0xf3c23483c50f46 0xf4c22e846307a2 0x24ec8b687bb0022)) (q (w 0xf440aa852a878b 0x11741e28ea707a6 0xf16008846908c6 0x19e2234cdfb14b9) (w 0x1b5e30b861305ae 0x149a3d1c7811945 0x188c2a247d18b16 0x338e05681b29017))) (q (q (w 0x142a8b3c62915c1 0xbcc343516b8ad2 0x361c288516d89a6 0x1a8a8b9c54d0ab2) (w 0xd8c3005175861a 0x1efe1e087bea2ef 0x434e4dc8a8121a5 0x90c86987c715a1)) (q (w 0x2d541ee83d9028a 0xff432485d1099a 0x45ee3158ae0a2f3 0x1ea428783971b0d) (w 0x361e00883d3079e 0x2b827f4c5d11fd1 0x361c8ae517d8c3a 0x197c5e8515d8f52)))) (q (q (q (w 0x45fe2c48e5897a3 0x147a8c0c5831cb1 0x18d40bc51838d16 0x8ac65f463582ee) (w 0x13ec5d94af195e2 0xec489f51859d56 0x8ac49d825d118e 0x431635f90c4918f)) (q (w 0x3a9603c8ea50e61 0x2b8289fc735223d 0x461e225889f913e 0x1ce439f8a69042d) (w 0x51409f86fb0e0e 0x5e40bb80490046 0xbc403c8bbd04ea 0x85e096850e8047))) (q (q (w 0xdfc5fe8f4d0009 0x3e844824a69866a 0x4626006915c9f43 0x462e26e8d09002e) (w 0x171c45585cd0b0a 0x20c85c518d8de2 0x46461cb8898a31f 0x2cf428751938ad2)) (q (w 0x46561998b3d9d26 0x465e26d84e11985 0x3e067d490211f01 0x329c223900f0319) (w 0x2e94573803b0bd2 0x1f0c61445e986ca 0x241452a85e88f87 0x29566a98fbe8bd3))))) (q (q (q (q (w 0x18bc573cd831ab1 0x329e1b186ad06c6 0x154e2a9855b14b9 0x29522add077069d) (w 0x247452f896507fa 0xfc2e882651282 0x2b6c7b090d294ab 0xff40a291831aa6)) (q (w 0x154a52fc9b90ba2 0x1ac456d838b073a 0x297c4b284f70d46 0x207c52a8ff31bf6) (w 0x1f6c4dc8a811632 0x19242ef87d50fba 0x1ab431789551336 0x174410389411326))) (q (q (w 0x1eec01f86011312 0x4d409183271132 0xd8c30085d5194e 0xc9e110897f043e) (w 0xe2e0378067225d 0x17a443b83271209 0xfe44da43279332 0x15542d845538aee)) (q (w 0x35fa52ac4c5136b 0x3b1c3dd4a5f80f2 0x34bc8508c8d0b3a 0x143c2f386a30a7e) (w 0xdcc53384f70456 0x179e2d288eb12ca 0x2552653c5a50de9 0xf0a6bfc989219e)))) (q (q (q (w 0x13243b9879b22d2 0x19245a5893f0982 0x214c5bd88989bf7 0x37ec49683970a9a) (w 0x264c4bf8c730c92 0x23ac17882071282 0x4184867898896f7 0x1a9c5bd85d71d6e)) (q (w 0x51471b88eb194e 0x179c1ac891d1336 0x122f3c3230652 0x345c2b981732222) (w 0x3ddc39987cf0eee 0x1d043a486fd137a 0x90c3a3826f00da 0x8ec0a282f11fe2))) (q (q (w 0x17a42f3887696f7 0x264c5bd45e7920a 0x3e8444c49419282 0x333c1eb854d0ab2) (w 0x1e4266899b1aa2 0x2fdc60e895512fe 0x26640a289411312 0x15c46c0494191d6)) (q (w 0x41843dd810b1d8e 0x175c1158be5232a 0x25941b986ad09ee 0x8cc7ff4b7b94c6) (w 0x156e1e1855b0eea 0x2d6418688eb05e2 0x22fc1cf8999123a 0x250448e8b590f76))))))))) (q (q (q (q (q (q (q (q (w 0x23ac43b820716f6 0x17a419385e714c6 0x2f022f3c999120a 0x26244a0c23b0ba2) (w 0x25548308bf70c92 0x156a5bdc145214a 0x2d643dd88bf073e 0x330a2adc8eb061a)) (q (w 0x355421d8a310b06 0x4642653c4f7119e 0x13dc6539195026a 0x156c48e8b7b12ca) (w 0x23ac531899b05e2 0x51417890a48ab7 0x109c59e84f712ca 0x19244a04b7b840e))) (q (q (w 0x3a444c482f11336 0x24745bd895520c2 0x156c1ac83290d4a 0x377a2adc8eb040e) (w 0x464c28690a909f2 0xbc432489411312 0x25fc8c98ef896f7 0xca448e899b16f6)) (q (w 0x1ab4475820706b2 0x17125bdc8770ab6 0x73415a80b7232e 0x144c3d980fb0332) (w 0x7942b481b7037a 0xf0c1cf83971132 0xbc413a86fd0eee 0x1e435683291336)))) (q (q (q (w 0x25cc2ad8b7b12aa 0x21dc19388eb0bce 0x81c46789050bd2 0xec11840b79332) (w 0x389207dc5131df2 0x18a4193c3e91c82 0x3ee07d80370462 0x39022adc03b2109)) (q (w 0x12ac07445e787d2 0x179c73b45e981e6 0x9be178826e8bcf 0x2c5a5bdc5971a79) (w 0x156a653c23b07fa 0x313e096802d189e 0x330e2bb84bd16d9 0x143a05bcab1016d))) (q (q (w 0x333e27b803b006e 0x37ee30984b30a4d 0x3ea625784b30a59 0x126033804902ed) (w 0x327dfd0410a89 0x2f627ffc56d0aca 0x4040d94bd9882e 0x13ec6d1500f81f2)) (q (w 0x1054041844e9b47 0x193c79e84d4a043 0x1eb433686810d0a 0x27743c487810fea) (w 0x147c11d826b0932 0x321c2798d170586 0x1940a2800514d2 0x78476f426b80da))))) (q (q (q (q (w 0x11c623883e08f5b 0x45424eec5831a79 0x165c8504edf8ba6 0x85e1f582169e7b) (w 0x7fa820c5650a19 0xb2c5b841ff8252 0x2b2e05f8acd1596 0x2b3627d81230a19)) (q (w 0x1c04990f10849 0x26a64d4822ca0c3 0x24aa83bcdcd12e1 0x24ae721850f0b7e) (w 0x4216094881514a5 0x644286802f1249 0x7bc2b481ff1c0a 0x232c8428815124b))) (q (q (w 0x42960f48190a10b 0x111c0818b3d1819 0x62c7028191079e 0x360c2868c290b7e) (w 0x313c789892a888f 0x150c3568447888e 0x232c842890314a6 0xd143038c369257)) (q (w 0x294e2c586eb0dce 0x1f446df83450dd9 0x294c34c8dcb1892 0x37342c586f11d22) (w 0x303634c913a94a7 0x303437583451571 0x30362c586f11b9a 0x30de22d84650add)))) (q (q (q (w 0x32497c629125d 0x358a627cc970816 0x325e29d84a70902 0x26e47bb8c250a41) (w 0x29042864c25828a 0x22da842c54d0ab2 0x3e1c0ff81bd1a2a 0xe5c49088391482)) (q (w 0x23cc41587ff117a 0x3c1c47648b791f2 0x1b563598a370daa 0x209c45b89c31f8d) (w 0x164c48286b30daa 0x1b56350857111f2 0x358a45bc3ef1d85 0x277c2e34d158ac2))) (q (q (w 0x24840948569116e 0x414a761c90303d2 0x30d449084bb0ad2 0x15a44904f078c92) (w 0x3c1c48285930b8e 0x7a44818ec311f2 0x3c1e3558a0f05e2 0x3e1e27084db1ac5)) (q (w 0x197c11d8f331581 0x18ac50786ac9583 0x20a43f28ac111a2 0xe9c7b1882f0ed6) (w 0x3b0c37889051206 0x33e41788a949e67 0xe8c7b44cf98466 0x3bbc25f8fc78752)))))) (q (q (q (q (q (w 0x20ac21886811ec6 0x17fc54087e70ff2 0x17d447788c119f2 0x12fe17888f30cbe) (w 0xe7c1a686a11bb9 0x12fc47a8a9502b6 0x39a431588d105e2 0x3ccc4768abd1756)) (q (w 0x240c378890502da 0x36cc04f44bf9d86 0x17fe1e281190312 0x49467cc0b30379) (w 0x27746b1856b0bfe 0x151420b815503de 0x174c85f8ed3107a 0x30745d6861d1756))) (q (q (w 0x341a2ffc4bf11f6 0x17b4257865b052a 0x2b841f68d130842 0x242e98fbf00ba) (w 0x242b58cf88013 0x17b415c900e8013 0x2440481011352 0x42fc7df817b00ba)) (q (w 0x7bc30e8bab0ba6 0x12fc47d8c1d175a 0x2ee421040098bfe 0x28bc6138545087a) (w 0x2eac2e990bf15c2 0x30745d681ef0c3a 0x242ff84bf11f6 0x17c14a82028203)))) (q (q (q (w 0xf9424484211d1e 0x5ee22d85d30c3a 0x1b5c0bd8ed91c19 0x3b0c378810108b6) (w 0x23ec2e9861d217e 0x622080c5ff097e 0x240808125209e 0x174c60e8bad03de)) (q (w 0x2625f88fb0c3a 0x20e447984d11869 0x3a0c04580930a9a 0xab2080c1250312) (w 0x20bc56d8ea10a66 0x1dac4e186fd0ffe 0x1acc19f87630ece 0x199433383870c92))) (q (q (w 0x5ee1d382f1151a 0x2b6c29a84770e9d 0x1f5c4e1879d0bba 0xc242e7833b0ec6) (w 0x5ec119876f0c2a 0x197433281010276 0x1acc3248387072a 0x240c0d181ef151a)) (q (w 0x23445d683a705e2 0x42fc35688ed120a 0x23f44778bab1d8a 0x6c00488f90b4a) (w 0xdc0f981908203 0xb7c17a828d1072 0x4940c4417b8122 0xab67158c80851b))))) (q (q (q (q (w 0x283c55e83a711e2 0x23ec00488f902da 0x3b1448286b30202 0x8ec5d588ec8613) (w 0x2447c8fb5188a 0xa241038c08897f 0x12fc468809102f6 0x19247da8c450466)) (q (w 0x3b14482830911e2 0x40447d800911f2 0x1a9478341019206 0xa262a6810102f7) (w 0x20e404881f31b89 0x7ce17882f511a2 0x30d448286f11e0d 0x644045883909a2))) (q (q (w 0x4b4479828903e6 0x240c2a688f90c92 0x7bc49041f38012 0x24820f9c90303e6) (w 0x7cc04980071fee 0x4042a6817b1206 0x6f20f9cf4302f7 0x139a014c1250052)) (q (w 0x22ac5b081bd0166 0xa40c886a50b9a 0x7bc0f9817b0202 0x1bc482f4029824a) (w 0xa60148a448167 0x2412080ce4d11e9 0x159c4ef417b8b26 0x68c5208fcc83e7)))) (q (q (q (w 0x23b4494816d157a 0x23ea144c9210052 0x202468482672152 0x13ec27c86d5141e) (w 0x2284094850d124a 0x15c4014800911f2 0x240c490817b03e6 0x39542a68f0682f7)) (q (w 0x53c40441f382f6 0x3ed465e430982b2 0x36bc1fb88fb097f 0x14ce45083090a5a) (w 0x5b45078c751579 0x234463a82888bff 0x23c450188c10136 0x14cc47a88fb1f6a))) (q (q (w 0x7cc37889051206 0x2447c802902f6 0xb7c317828a8513 0xe9c11d8f6511a2) (w 0xa24500892911da 0x311446082330bfe 0x23ec4788fb51406 0x5ec481853311ea)) (q (w 0x241400488f90052 0x3fd2004c1f30de2 0xe5c520417b8052 0x5ec0f4818b1206) (w 0x32142b487ac82f7 0x7ce014880902f6 0x2452091590a19 0x240c64281ef0346))))))) (q (q (q (q (q (q (w 0x5ec642856902f6 0x2409489fe8013 0x5ec64281ef03e6 0x2eb2004c0291fea) (w 0x133c87740298aca 0x12c42528ba71072 0x1dc4e8417b87ee 0x1bd4337861883e7)) (q (w 0x7ca299ce110513 0x23dc2998839099e 0x5ec46888f30a9a 0xd41f58d6311e6) (w 0x3a4c2a6802907ae 0x2447b8e430a1e 0x3fd400390bf11a2 0x5fc0c086a71756))) (q (q (w 0x120422a40298d5a 0x358c21083f11e86 0x13e47df80b9095e 0x604014869d09ee) (w 0x2447b86ad1756 0xa67fa8007217e 0x5ee5038df11071 0x108425884a5186e)) (q (w 0x23dc311854d000e 0x23e448186490012 0x15e48a941f38c3a 0x1bbc25a817a8a67) (w 0x2447b861b0692 0xd2464b908882f7 0x30dc337861b02f6 0x5ee2a6800908b6)))) (q (q (q (w 0x5ec6b1856d1241 0x19240f98533120a 0x1a6434e84f91206 0x23bc552850f11ea) (w 0x6c85f813b11fa 0x23cc30e88f91fea 0x2447b80290c46 0x1a246c5417b8a9a)) (q (w 0x192433f89fd0ff6 0x14fc29d8c1483e7 0xbc1f88c7109ca 0x14cc4828503006a) (w 0x23f409d8ff50036 0x19245f3883911de 0x240c0f9865d11a2 0x15340bd83d7217e))) (q (q (w 0x23dc31188f3099a 0xa430e88f90012 0x1b5670d861a896b 0xd7c3528e110b42) (w 0x12d461b81ed0322 0x241401a802f000e 0x4ec7fa801b0a66 0x2f9c41c88ef11fa)) (q (w 0x7cc32e88d10c92 0xf5c85f88f51206 0x23cc266854d02f6 0x23e400488f70c46) (w 0x30da0f9c0290c3a 0x2c8c25ac4b1140e 0x2f9c41c81f30842 0x234400489030c92))))) (q (q (q (q (w 0x187447c8007217e 0xf5c014862311e6 0x5547fa817b07e2 0x21fc0f68b6082f7) (w 0x23f447785330ab2 0x38b43c7401b8036 0xd2430d83f7085a 0x6c482866f2256)) (q (w 0x358c3248be71072 0x23d41eb83f11206 0x1a64277869d09f2 0x5ec2868a670a26) (w 0x188c47c88f3099a 0x23447fa80290c3a 0x4ec00488f7217e 0x1f1c4c685128037))) (q (q (w 0x147c5aa89b907ae 0x23ec2e883fd099a 0xa6324800911ee 0x113441c84b50849) (w 0x1c47b84bb09a6 0x4064503417b8126 0x2af20f9c09309b2 0xf40d781910936)) (q (w 0x1a343b5893f040e 0x1a1c4fd88050ff6 0x30dc0f9883905e6 0x1534324800902da) (w 0x109479c41af8126 0x5ec0d78d6303e7 0x23ec00480070126 0x6c09d85031fea)))) (q (q (q (w 0x3fd20bdc8f309f2 0x39fc468817b1e86 0x4ec277802911e6 0x3fd20bdc01b11ea) (w 0x1a2c01488f307d6 0x340c3ed881f0d96 0x5ec287908507ae 0x6c47d88f50276)) (q (w 0xa6324800911ee 0x1a9a0bdccfd1ac9 0xeec47641af8c5e 0x126e3e787dc8693) (w 0x1d4c6b586b91799 0x1d4225ac7870f02 0x330415645338f46 0x32043f5876b0476))) (q (q (w 0xe9c11d8b34855b 0x133c5b48c5c8d73 0x5940af914e8f03 0xfdc5bc47879b5e) (w 0x13dc55c85270276 0x297c4988abe8f47 0x13343d6c7a30ae2 0x1c09c492980f2)) (q (w 0x2ef40248634931b 0x23bc42e80790da2 0x1cd446882f1099a 0x1ff438788050e96) (w 0x26a61d388ec8093 0x27fe2ee8b5704e5 0x28063b587e515f1 0x28be0aa816706d1)))))) (q (q (q (q (q (w 0x45fc293915b0b95 0x160c7c34a458b12 0x358a57cc5c70b9a 0x2be42b18e850ad6) (w 0x10748ae456b83e2 0x390c88e81210a56 0x24842b4916b14ce 0x994319836909ee)) (q (w 0x240c21380091142 0x21fc1eb916a95f3 0x13dc3eb83971a06 0x240c32488bd0ff6) (w 0x20e42b58920966b 0x234431288fb166a 0x1a9c47c890315f2 0x28bc0f280ba95f3))) (q (q (w 0xe7c2b8872301ae 0x3afc54a8a8b100a 0x267c2b5883909a2 0xbc4606890511e2) (w 0x18ac468836900f2 0x2be475b86a711f6 0x2ee004885d1206 0x13dc5188d551ac5)) (q (w 0x267e4798ee10ad7 0x2ffc11486a50bd9 0x1a7420c83b1229e 0x14a42968aa91ac6) (w 0x3a5c2e589dd0453 0xe5c43f81e502ce 0x23e432384bb1e6a 0x99c36d8a8b11da)))) (q (q (q (w 0x23c448188a10d72 0x28be46882f111f6 0x3a5c2e585310451 0x23e42c08f3502ce) (w 0x23b4323864f0976 0x1a043428f7b092e 0x20ac3f287ff1582 0x23f447788a11052)) (q (w 0x23c428a89030b4a 0x28bc46882f111f6 0x3bdc7d6422983ca 0x1a8455484b106a6) (w 0x59c294852d03ba 0x7941cf83a711da 0x20bc3b582288b03 0x23ec48185811ec6))) (q (q (w 0x1f42114c9031242 0x162c34c8dcb1b7e 0x1f648b88a028b03 0x174440b881d1502) (w 0x28be13388d08fa3 0x209610888251a35 0x1e452f85710f45 0x3fb44de8d168f47)) (q (w 0x20bc500882894bf 0x13343d14a018da6 0x12d625a8ca28f47 0x358a57cca8113d6) (w 0x15e441f4b358332 0x185402f8b12907f 0x68c5204b138c26 0x2d5e8a38d6296ab))))) (q (q (q (q (w 0xc225b0d0830b61 0x390c7d943099e86 0x15844ee91810a1a 0x2da627b8bd916ae) (w 0x2a266cc8a890845 0x1c025d3c15f1011 0x15ba5d6c06f00ce 0x3fd40eb819f032a)) (q (w 0x22c072807f1012 0x36e2408c9701b6 0x33247c840e585fa 0x3fd40eb419fa056) (w 0x2ee60f680a90356 0x1bba5ffc1551a79 0x15946b142db85b6 0x30564e989b6981b))) (q (q (w 0x3adc47c864913f5 0x23cc17a8e2711f6 0x358c7c384d71072 0x16ec240854d0976) (w 0x240c359800910ba 0x1aaa62ec5611202 0x358c26b88f30176 0x120462e88f50ac2)) (q (w 0x23da62ec5bb1202 0x5141a44c758ac2 0x20e4479839f1ff2 0x358c7c384d71e12) (w 0x21742dd848118ea 0x23dc62e89050012 0x129460a43499202 0x23d468a8c158952)))) (q (q (q (w 0x16ec62e89050692 0xd262408c9711ee 0x317648185651241 0x240c7788fb111d9) (w 0x31d63e389eb10ba 0xfcc48289d31e95 0x23e447d88c11802 0x3fd4014801b05be)) (q (w 0x6440c480e9141e 0x23bc06d84d91772 0x12ac2548c9711fa 0x3ec447681291ac6) (w 0x31742b781e10a2a 0x240c24083490b4a 0x39f45074bb99202 0x241478486ab073e))) (q (q (w 0x358c3e98c750ef6 0x2404240834918ba 0x153425d85b110ba 0x2ee441c4c018692) (w 0x325c080885d1802 0x120462e8d63094a 0x414431a86d08203 0x45e447c463580f2)) (q (w 0x189431588ed11f6 0x23cc31a88d12062 0x68c47e88ef09b2 0x1c3c3e987350ade) (w 0x393447a85b10f96 0x153464b8d63094a 0x317435381010976 0x240c24083490b4a)))))))) (q (q (q (q (q (q (q (w 0x169417e41019202 0x19248164bb98692 0x20e45dc862911f2 0x1f343ff86a70202) (w 0xd2425d854d0b62 0xf82080c9011206 0x17443bf86cb0c9e 0x1bc1c586fb0d12)) (q (w 0x270c5a6842d00ce 0x1d7c3e5870f0f92 0xe2e2d887c71372 0x3592365c8fb1182) (w 0x2ee647c877f8c92 0x240448184bb0c52 0xe1c33183ae9803 0x10c436683c3072a))) (q (q (w 0x169447e86f505e2 0x31bc46887cd0ffe 0x15342d887d30ef6 0xd2447689030976) (w 0x38e263ac1011202 0x10e429e86170686 0x174c83491671ac6 0x1bd42408c1d1c32)) (q (w 0x40448083490b4a 0x300463a88fb1772 0x1ffc4768c6f11a2 0x12ec2a685b10f9a) (w 0x14f648089030692 0x12ac61b81e31525 0x120427282fd0dea 0x169464b89e30276)))) (q (q (q (w 0x16c43e987350202 0x23cc1a484bb0a9a 0xd7430086ca9527 0x14f44798a9311a2) (w 0xd242a684bb11de 0x14f647689011206 0x2af4072902305f9 0xd242d28c370252)) (q (w 0x39629e885d1202 0x112447c80290319 0x4a45d580e51cd2 0xd242d28903186e) (w 0x2af442e88ed0a2a 0x2b1a014c9010a7a 0x13a449080e5812e 0xd242d2848109ca))) (q (q (w 0x217455e80291206 0xa648088ed0a7a 0x240c49084811819 0xfa434e91668a7b) (w 0x19245a546cb9cee 0x240c09486cb11f2 0x3da46f84a9385ea 0x5141728e37074a)) (q (w 0x20e41c38a9310ba 0x12ec47e88ef09b2 0x30dc24980290a9a 0xd242d284810a7a) (w 0x23ea549c9011206 0x78c360819f0ebe 0x18c03388d1000a 0x5dc4f181732272))))) (q (q (q (q (w 0x68c45088ef028a 0x23ec4608bf0833f 0x64409d801b141e 0x7b409480db0312) (w 0x26e4540819f10ba 0x16c43e987c70e6a 0x1bd454988f305fa 0x40464b854d0976)) (q (w 0x12ac25284a90052 0xd242d2853d186e 0x129472640299202 0x36c62e8d6281b7) (w 0x325c01488f50902 0x169471284e48053 0x13e422f84650052 0x11942c18a1c81b7))) (q (q (w 0x234435288a28203 0x1e40f585c711da 0x5cc0bc89df028a 0x23d421687990e6a) (w 0x14341eb810b0202 0x2404004885d2186 0x119427385f50976 0x23dc71288f308be)) (q (w 0xa432488f901b6 0x23fc7e0419f89f2 0x10b42bf878f0f36 0x23d41eb89050222) (w 0x23bc08090c31b9a 0x14c401484bb11fa 0x194448088f30bea 0x36c47b8e250c9e)))) (q (q (q (w 0x13e4014864911f2 0x2f6c47a419f833e 0x38940cf83f71182 0x192447c80db11ee) (w 0x67e2fa84f90052 0x110c7628dc91209 0x3b1448243498976 0x234432f862b0887)) (q (w 0x200c29ecd650cfe 0x23d4460842d1632 0xd24479810107ea 0x390c2fa845f0976) (w 0xa486183d709f2 0x340c6a687dc8693 0x36c28588f907ae 0x67c480834911ee))) (q (q (w 0x36e27c80290976 0x19fc17683871f5d 0x340c3eb87fb0d0e 0xfa41eb88f90c92) (w 0x23dc27285550a16 0x119401484bb11de 0x67e27c845f0a62 0x192468182f514b1)) (q (w 0x389427188f91072 0x3f1a1a4c0290976 0x1bc44828fc1093a 0x14f44ef81eb0b8e) (w 0x10b43c78b191006 0x4041fa88f51182 0x23bc1a488f309ce 0x117c29884650976)))))) (q (q (q (q (q (w 0x430c1eb8e430bea 0x24040cf802909f2 0x27ac48b40db81b6 0x240a0cfc65f1502) (w 0x422c49040db81b6 0xf8c2cb8d628693 0xc2429684a70a16 0x33ea184c4f70052)) (q (w 0x16746b1404b8096 0xa4658449d8b2e 0x19464ec8eb48a7b 0x37ba360c4e31a9d) (w 0xea43ab47998126 0x245e03f90b88fbb 0x27662e580290b8d 0x2a4e18a8161069d))) (q (q (w 0x3a4c285856d0271 0x3c296849d07c6 0x59427b8413000e 0xf8c24e4ac791e6) (w 0x564184852d089a 0x23cc2098ac7010e 0x2b1e0968c188613 0x35e25dcc12d1835)) (q (w 0x2a94749853b087a 0x154404811d14ce 0x2ae4563852b1d16 0x1fea5edc15509ee) (w 0x22f43248bf19aee 0x2926524867e9803 0xabc2a68ce915b5 0xf5c4e187d70a26)))) (q (q (q (w 0x21fc5208a6c855f 0x554481839714db 0x160c1144bdb97b6 0x23cc74881af0ad6) (w 0x280a2b5c6ab0176 0x23c447c8c0d9f6a 0x3a443148c1991f6 0x189460c4c1b9206)) (q (w 0x23cc3d188d10c56 0x217435389031836 0x4ec72683f717b6 0x1e8e2b588f71572) (w 0x18a40d78a2f11f1 0x240c359913d11e6 0x16bc2ed87cc835f 0x234447c84cd00f2))) (q (q (w 0x188c3128eb711e6 0x1e8c2b881af11f6 0x2174353856b11ee 0x163437a41af97b6) (w 0x11722b5c6cd035e 0x390c53383f501f2 0x121c68a47a389ee 0x3b1c55c8c910f46)) (q (w 0x2f64213856b0a4e 0x13dc450899f16d2 0x121e36681af0dea 0x1dac3f290370675) (w 0xe9c75a882f1052 0x23e431588a311da 0x8a41fb813b181a 0x1acc27b85271572))))) (q (q (q (q (w 0x1b3448181af0dea 0x8a624388fb11e2 0x23e41eb87d719a5 0x230c5ab850b104e) (w 0x15c42c185890b66 0x1bd424388fb0452 0x6bc48186cd09ee 0x8a609984f4835f)) (q (w 0x3b1c55c80f907a1 0x13dc6c244879c9a 0x15ae114892089eb 0x322a3d1c165174d) (w 0x3c4c6419d833a 0x267e0d78900931b 0x3ba517c565203d 0x1d45bc40ef817e))) (q (q (w 0x2da635f8da696af 0x24125d3c3f31a15 0x30664cf8c0d8b3e 0x13dc721848714cd) (w 0x22842a68c191837 0x322e0f885c498eb 0x1e7a648c1651ae5 0x1bc405d4c97975a)) (q (w 0x271456840bb9b9a 0x42c56f8aa49947 0x1f2c39a870f02e6 0x217456884cd0fa6) (w 0x23dc09d8c7517b6 0x393455c83f70176 0x23cc4cf89051202 0x2b7e1d38e7c8177)))) (q (q (q (w 0x197c500868917f5 0xb6433c4cc1874e 0x2fc65f8868099d3 0xd9c43a4cf98cbe) (w 0x10f476f4cfb91d2 0x18a413d827f0c2e 0x137c8c74d158ba6 0x9cc32e8f4e9a9b)) (q (w 0x12426a7c2f10862 0x1a3c74c44919736 0x2a044dc85210a36 0x3c0c2c38d9e8d1f) (w 0x10842568b109737 0xe9c376899a9623 0x51425c833f038e 0x393464089630cba))) (q (q (w 0x1d041fb89bd1502 0x8ec17782731aea 0x7ac43a885100e6 0x28e448d88e90a86) (w 0x367c2de85b51de6 0x3a444c385670ac2 0xe3c48141c78b7e 0x71e2b48897038e)) (q (w 0x2a9a2dac41515d5 0x14043614a398a02 0xcb41a3870a8d87 0xb641a94d55861a) (w 0x2fd612c8bf51ad7 0x13ec3518b151f95 0xa6c00a85d3061a 0x48c6aa4b15852e))))))) (q (q (q (q (w 0x174c27d8bb3162a 0x35560918330962b 0xc3412c82a3044e 0x33a26b9cb15002a) (w 0x3fc1a986a30dca 0x185c257830d01f2 0x3fe2e98d730c2a 0x33da6bac2270661)) (q (w 0x2fd408286a31b56 0x3fc6ba82a320ba 0x5458a8d730c2e 0x3fe18685d3001e) (w 0x4162f78b0d079d 0x184c12e83d10456 0x4407f85d30c2a 0x414115915c962b))) (q (q (w 0x35d428385ee820b 0x1b941d986a3044e 0x1745fa835317d6 0x174c082825d0c2e) (w 0x2c5400880ff061a 0x1b9620e8aea81ff 0x3cfc1ab901d2029 0x161c7824aeb861a)) (q (w 0x5741e84b158332 0x89c1d8835300ba 0x44304830d0456 0x29ac0bc4cf781fe) (w 0xcc408581371f92 0x239c4a8807919ee 0x187430f830d10e6 0x443048aeb0c42)))) (q (q (q (w 0x9646b5460981fe 0x4418682a30402 0x46146ba82018c12 0x5742e98123061a) (w 0x1b14232867884b3 0x2bae1868d7494d7 0x187457588c70661 0x231e186825901fe)) (q (w 0x4492575c2271d91 0xc3414d86790766 0x58c1004cf78022 0x117412e861b19ee) (w 0x182400888c7026e 0xfbc575845b04b2 0x431467442018ba6 0x29f4369445d8026))) (q (q (w 0x266417889970d66 0xe7c22e866f11ce 0x19741008621061a 0x18242e9825d0c36) (w 0xc3489280ff0c3a 0x19bc86280128403 0x4dc79f8af088bb 0x3fc30e820122ba)) (w 0xff84b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,19949194611137382822494212),(4,1121520014354227252),(5,1335320),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,3456759802610970293228846808983953707041439748),(13,75264155477504775639171124),(17,49187115171300904134929776155155570713),(20,121510062096436),(25,98967322140813),(28,887310291930628229),(33,10330352335408188260359),(36,913654156853283910429398433820),(37,108210298300759652438523911),(52,12101455965657785245703),(80,7379454324941129851014),(81,900812294652559497),(82,11879645328),(83,578524555094182224912445523076310490021892),(88,6383294111765882896517),(89,77078208519436541124829391),(91,17047003262),(92,9187550532977523703905),(93,999917328199483444),(94,1216014784571498502),(104,131401304367238),(109,986403229439680564),(114,497707513132744208684038627380),(119,7674638256168252833927),(123,84627611602420354080899078),(125,9187469451138377777317),(127,127008962437301),(128,1035951624051941576),(130,70126147164347283568476294),(131,100067639189659),(132,1860056471401062422),(134,168797668150216573936684183444274720972806),(136,572013783833829449),(171,6789226075723727536263),(189,111233129381133994667876356),(195,55616491349509745386070151),(205,9224371956933029240979),(206,968376736168444051),(207,1860056472005165118),(215,1121514516795875380),(224,1004423673719980172),(227,75263934301249864796700773),(228,37388999907751830774237726857619374213),(249,4665501443022380666878840074731654),(251,1585335794821308445),(252,1585320401322975249),(253,38388006954235494054682697),(254,14093884498193163231319),(255,123708212748441),(257,75264155698221294521008294),(258,124804368744580),(265,107604728577300715888910341),(266,10773132750418941878293),(267,115462211051653),(274,828761848849604741),(276,810734254589788212),(278,810742502202318980),(279,1026915284316102788),(280,1026919682362613892),(289,463918594066161671),(290,262460819745340580137078677510),(291,10847144907794660253702),(292,10847144912193109417990),(293,77075773283475643096572054),(303,819750800968704134),(304,1035927981531660455),(305,1035923583082487942),(307,4686036001307275018281),(309,1240298252897607266446453241679848205297475935193129221677609031696393),(310,10367286364749420593160),(311,162730472685604),(312,732948758531360015135107252228),(320,1049438230926401684),(324,77682044239944798824874150),(326,5903665252851260653701),(327,7464241208394552344761579363385391),(329,1806001728584532012),(332,15237452002731508555814),(334,4787215711312213245700121644335272),(335,76776050837994528946167976),(336,1022608598670229528097451335705),(337,102266259734690),(339,402911936794673563889425295793762731180036),(340,7261835529744121302002566739337220),(341,14610321265866765189166),(342,38387453520386983515840553),(343,567615581277611052274337727668880329424942),(348,1941645),(351,1022569606016082725675769102377),(354,202315508604967),(355,911234490275600572310266429481),(359,62870489056614781230874760),(362,8191183131675536392342),(365,77078245408419437501218970),(368,175930383654953),(370,2535563673064448460006931931799569),(373,1783483730447704105),(382,123159329702032),(383,125357748822163),(388,968372884991442996),(389,163425616602537183589726994436),(396,837769598330101906),(399,15975119085003753037832),(403,70126147137336682128670852),(411,968389374981496855),(420,8117378128335791497341),(441,8412530502476195242009),(442,1711436585126035507),(444,981889732597473426),(446,140200014946457),(447,1491011),(448,9408654724793481052317),(453,1393936787362091018994318260604831674604519449),(469,1720444884026351671),(471,38085074311363111413989420),(472,105015642783906),(473,1148522920622260386),(474,140200551743650),(479,8227734298966704652336),(482,118207298977924),(485,188022797295683),(486,900789751375331395),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,756685010740740136),(495,1837510434241421316),(496,1459221259950268420),(499,923348437818286213),(506,1026932878649892996),(515,12027664488512367419398),(516,12027736546106405347334),(527,1035945575865450695),(528,963883583378350214),(529,1035941177416278150),(530,1035945575865442438),(535,1040449724912705683),(536,202317522141225),(541,8597182655676917653666),(545,9187523507528045412404),(547,636371608423541608464986087572),(556,15053020595190753755202),(558,77077839584555615481380999),(560,4685936895723636596744),(561,932334193106534532),(563,14093884496543895789647),(564,487301963791058882442325576713708761366572),(565,32946955232168386186657838),(566,65894242622850078675615876),(568,1459221260285812740),(570,465557791212017642115339499372938180894742),(574,549700692145365843807141281937),(579,999917325649092740),(584,4787215711312213236697871265726632),(587,202316515500080),(589,2924897),(590,1004420928095289396),(591,123615321566895229081010180),(592,7933005284632488460420),(593,193520556679197),(602,34897343597547565584624555564750278609618363547714),(603,8818584112558756855958),(607,572025879065829446),(629,14021128846212858519629),(630,1117003217700716560),(634,15503908999),(658,5192928279894472839715865408880791),(665,487302628465916385529830490323858858819628),(668,124826092304153396034289690),(670,8449577174591314755636),(673,140754199945369),(674,70126220951332925597876358),(675,14698111124),(676,136904567095465),(681,29319661214948087363190792),(685,14765301893),(687,307041169708493860410606764060),(693,810729855536570420),(704,77078282342446031229870280),(724,12987079838376689066057),(730,8560329705973458854023),(746,15436906723),(749,15680187379546696523784),(755,70126147051756743531069572),(756,7637744768020833730696),(767,886440330586587715335321591860),(768,136904701313193),(770,75566460935595447331471538),(775,9408961004756541432034),(794,54504027117296321302345156044850954265),(797,7181353014),(799,1333121018059104264),(800,12282208403),(801,12987985061900783788040),(802,210015244632123),(808,115463853326540416083222550),(810,307042076882518952194490089516),(812,15906668748),(813,15906472108),(820,15237560097920201973779),(822,13503584176538181550126),(827,77380661294731186580938902),(828,139654017433774),(830,1585328098240086065),(833,1914090322020401200),(839,1022627332297918447693611843624),(842,17248813183),(852,5172631013196960839656943551561878),(860,572013783833567273),(861,1720444882952609847),(862,262470492037476336092465086468),(864,1153061707440529553),(865,1017933924859789459),(866,139654822838458),(869,1121522214988488852),(872,12101424440460393652249),(874,77380661366797578859495590),(875,9371990951566763475142),(877,4686036004056188305456),(882,8560329705974398378119),(893,1751936540138848260),(894,3481897),(895,1769950938648330244),(896,1787965337157812228),(897,10367462027677024051225),(898,1751958533056086060),(899,1823994134176776196),(900,1842008532686258180),(901,7748447747163028619411),(902,4686022493256701829161),(903,3449161),(904,3449175),(905,3547445),(906,3800308532600855928854),(907,178283314408939000453610389508),(908,3252489),(909,3350793),(910,3318029),(911,3318031),(912,3481873),(913,3547409),(914,3252501),(916,3318037),(919,3449113),(921,3514649),(922,3547417),(923,3318043),(926,3252519),(930,3579091728799552012305),(931,1771072098453726347272),(933,3547433),(934,1769972931565568044),(935,262472305979671133941301526556),(936,1783483730447679532),(937,14499618272979467206722),(938,1819512527466643500),(939,1842030525603495980),(940,123615875086324775648419849),(941,3209972179398599802899),(942,30528992813381748808515604),(943,12618036865012607426579),(944,2548009),(946,3449143),(949,3547447),(950,8302034753246343700625),(951,2150098843603716459575852614696964),(957,3547457),(958,3252549),(959,1657393389127729193),(960,3579082721599223398417),(961,3318085),(962,1711436585126076507),(963,1040453574143000708),(964,3318087),(965,3318109),(966,56826565865771390820551685318968942596),(969,846844682422672907173628289049),(970,3481929),(971,1616836251590639624),(972,7785431311701242953865),(973,14942340130748496445506),(974,1878068121400131634),(975,14610298737421724516418),(976,1396149973305188390),(977,968372886065676340),(978,1026900988382969956),(979,900800198816596040),(980,80273342496892),(982,532377689077271964643064225800),(983,12080021533),(985,564567156213725083344699629716),(986,12654930343813439741990),(987,3514711),(989,1143994578694602878),(990,125906363785385),(991,69952773394358379929679496254056505366),(992,963850593599782998),(993,68916520251364262515212420),(994,819735405523927094),(999,3514721),(1000,115154243088435036375621705),(1003,3416421),(1004,3449189),(1005,3481957),(1006,15090008667725433880620),(1008,38388006882169101574660118),(1010,3449191),(1011,3481959),(1014,307042076661112988414421516332),(1015,1657385142790660173),(1017,6678405983749633261592),(1023,3481969),(1024,1008886589873487968),(1027,123324010841229073163264048),(1028,810728206269186100),(1029,616563963369035775440288284806),(1030,4422080338314117699579800034803847),(1031,15385071001762416369684),(1032,1040455772025438319),(1033,13134568224770857803817),(1034,1278005),(1036,38387195238940657974698025),(1037,136354073264332),(1041,1860056471401062438),(1042,32644723813277031559536645),(1050,1544768760739938326),(1054,75264155684704446714396840),(1055,38388006895679900456771609),(1062,1711436585126060123),(1067,4848070369274782622717381442863238),(1068,3800466180030908145686),(1072,548888),(1073,1148541615004549255),(1080,123323420671528301392281666),(1084,1337599329254555670),(1085,138001058799764),(1090,900821092691943571),(1097,15089828501747556081668),(1101,8744801638765309755528),(1103,1044961022799651012),(1105,136904768413865),(1106,77075810226508334890238102),(1107,4685968444013859700798),(1108,1720444884831576111),(1109,1153045214430617760),(1111,15101255863),(1112,1042448881696495345230473117718),(1113,1148554809748234424),(1115,125909182554260),(1117,1616862093402497118),(1118,1657393389127671825),(1119,1121500773102297223),(1120,8486403092793753395252),(1121,1720444885033345118),(1122,140202162643094),(1124,15053034108739421585474),(1126,1035946125218201747),(1131,983027757818548728225922727940),(1138,103374594950219900188172295),(1144,1035926878865449012),(1151,1819524075560099884),(1155,4612235513113841639501),(1156,828761849185247365),(1163,7674566194725924208775),(1167,136902688022697),(1168,12080873597),(1169,4686035996358532849689),(1170,8301863584571713593492),(1172,7933045760948068229145),(1173,1121520014622662780),(1174,3984933591627522580497),(1175,1121522215256924358),(1176,118211593429015),(1177,125908846616709),(1178,101167217918085),(1179,886420685468218481171663208511),(1181,136349240836228),(1183,15385147566807594008612),(1184,32644797613767974040444964),(1185,1477234008990973960),(1191,1612356293946564646),(1199,945894395664112099662886658142),(1206,1585335794821341201),(1212,14647106643980540108804),(1217,1612345298024652847),(1222,810733705035423879),(1224,17614319690372888063741565640026431525),(1226,10330568516986596392967),(1230,12618036868861838114889),(1231,118209580621876),(1232,2892057),(1233,3579091739243838603272),(1234,855785096552554646),(1235,1720444885033271358),(1236,819754096751271988),(1237,103374632023873477340020758),(1238,68009752131199995640807559),(1239,279253416688271382),(1240,3023205),(1241,3468379737509561810964),(1242,1585335794821365837),(1243,1148536116574019782),(1244,3383639),(1245,8560329696078257004680),(1246,3383607),(1247,2287643984011888607240),(1248,2287643992258225815572),(1249,3416445),(1250,3121505),(1251,37783433354953239219109968),(1252,4612235516962065334364),(1253,4612235513113774637133),(1254,1071984270166614182),(1255,1720444884832018494),(1256,3579082725450735714312),(1257,1153061708313116883),(1258,170428262178854),(1259,3468379744106631577620),(1260,9445746397713320378420),(1261,2287612460463764455441),(1262,123709756727446),(1263,1013432525396541492),(1264,6003855716798971411809181540352006),(1265,1261048030589820950),(1266,16846127252),(1267,1396149973036736534),(1268,140202162667673),(1269,3383679),(1270,3137917),(1271,815249400431542409),(1272,38386863152508585411797014),(1273,1013428127551529110),(1274,115462211010693),(1275,115462211281029),(1276,138002199650437),(1277,4612235516961729675312),(1278,4612235518062315143248),(1279,267425577478455518377636315144),(1280,38387896273771049448300582),(1281,1612349146651205702),(1282,120960373399705),(1283,7674552683927042113669),(1284,170980568432720),(1285,4686022494356415168604),(1286,210562987049040),(1287,101715093651496),(1288,17114521750),(1289,13245226163519336554518),(1290,1148519072331514006),(1291,1153058407294894249),(1292,9445561728131117006888),(1293,1148519072331612310),(1294,1035949974515990728),(1295,8707894651363880632489),(1296,3579091739247999860758),(1297,3579091739247999860806),(1298,53332488470545),(1299,136353871487108),(1300,1040449725517078678),(1301,123709488251030),(1302,115465033918161135642271766),(1303,986376289861664908),(1304,123709152665801),(1305,122060220735623),(1306,140202162593927),(1307,1720444884831944759),(1308,1017935026518900883),(1309,3137857),(1310,1333088032106160145),(1311,7010469897823791005838),(1312,84122639171612),(1313,120960038019220),(1314,633894821650745764477694181536),(1315,69826169782320),(1316,197369720045648),(1317,819739254820618292),(1318,136902688047273),(1319,136349710721076),(1320,20871364656),(1321,77078208528447039115813047),(1322,1585335794821341257),(1323,905331839077220404),(1324,196270073970736),(1325,226505905651792),(1326,262470492037476332793191841836),(1327,68623545472857121149529425114755809284),(1328,101167217746067),(1329,12349513875),(1330,896315842521899142),(1331,14765711508),(1332,6287762397439232959580875475959812),(1333,1144052310101934254),(1334,6641516999750925582364),(1335,1004420927826411592),(1336,101167352160404),(1337,162730472685576),(1338,1044947826982305928),(1339,3416373),(1340,118211594494087),(1341,112713432014995),(1343,123709488152729),(1344,3383655),(1345,139654688342113),(1346,1720444883154198590),(1347,945851176566060885467527635054),(1348,77077507502626044510847176),(1349,4686036005155095838768),(1350,4686036005155565453360),(1351,101167217918109),(1352,15033172021),(1353,968375087236694163),(1354,572025879065509936),(1355,15237582613719651172374),(1356,7416280248647771259004),(1357,101166009729078),(1358,139654017458350),(1359,13423050824),(1360,13134545706772720951337),(1361,14942159953224739758086),(1362,14430011540),(1363,1017935026519163058),(1364,8301953676907440742550),(1365,112713432014996),(1366,828748653367836820),(1367,1148555359906676919),(1368,17046683701),(1369,905307647808536721),(1370,76775608134141813517041800),(1371,1148554806459515033),(1372,14899929238),(1373,85772108537880),(1374,1121498015665127448),(1375,3579091732649990471688),(1376,13209264942486424838185),(1377,4685909891718528278550),(1378,4685936918815998140441),(1379,115458989695109),(1380,16644276349),(1381,42207532655818064186526375102639046791),(1382,14765432979),(1383,1044961022799585444),(1384,193520556802121),(1385,10200981528),(1386,900803498021822473),(1387,1121496924677243028),(1388,1333156202632519718),(1389,1711436586065633372),(1390,9187523483888545759384),(1391,1441221703438245905),(1392,1044961022799610052),(1393,8744801638214412869768),(1394,3449129),(1395,8412616118704247308420),(1396,1661854653530554404),(1398,7261734054629727131314445433454662),(1399,1044961022799609989),(1401,1540300898059345987),(1402,175930383720496),(1403,454893802491338793),(1404,4605276765218004647972415901519345274388545602),(1405,4686022487209388245054),(1406,76774980719648480066453646),(1407,1148542164491976882),(1408,2810167),(1409,1333121018595975206),(1410,9187302802008508219542),(1411,1396185707164639270),(1412,1026920778988101686),(1413,188572754493532),(1414,1044961022799282309),(1415,13208332681420103868489),(1416,77078245336349749439611014),(1417,71939646596776408280121521),(1418,8302021207809422663822),(1419,31133049903827740552118294),(1420,3514697),(1421,29319144656560684773179400),(1422,24181209932205710035435528),(1423,3578997151558109806600),(1424,436899746759032880),(1425,1008921229187940551),(1426,193520556818449),(1427,9408839379524223475862),(1428,1026930674592751688),(1429,10330568524684251570193),(1430,12101392913613734617113),(1431,153941761531924),(1432,101167352160420),(1433,1333088032240345093),(1434,7600977391658902708276),(1435,1040433780048076967),(1436,3578997151558109700116),(1437,29319661187924842210730009),(1438,1049454175321366676),(1439,1044961022798503973),(1440,1477234008990990404),(1441,6003855717101498010118267185831954),(1442,1148555359906676799),(1443,114861087508179586625798212),(1444,9187550532427432140998),(1445,486442092244631600),(1446,3579082725450735730696),(1447,436899746289336328),(1448,1589814653826416708),(1449,17114554525),(1450,86321931657268),(1451,2951807853050911178769),(1452,136901480063109),(1453,571987392601653286),(1454,2695449),(1455,180871340654600),(1456,3579082725447514112020),(1457,136901480063140),(1458,1044947826981871749),(1459,756683907134595081),(1460,9445881510103007060174),(1461,1121500773102297238),(1462,3579091736498750930966),(1463,227056332455986),(1464,7305658333200229924999),(1465,279249566853939220),(1466,1657393389127729200),(1467,1950163645703176214),(1468,2951807853050911178760),(1469,14698602646),(1470,436900845800964164),(1471,120958628569236),(1472,900818888030822452),(1473,139648446742581),(1474,136904768413877),(1475,1031448572972048548),(1476,2693440830086247030804),(1477,1855552871975321687),(1478,139654688735456),(1479,1396161517908705302),(1480,12214255669),(1481,92369446740008),(1482,1540278906014556182),(1483,10469998645),(1484,120957017759891),(1485,68010305592083847234977916),(1486,9371909852130196578344),(1487,137454121574547),(1488,801727055402270867),(1489,13208364209364596613161),(1490,136904768397465),(1491,1031445275376517253),(1492,1044961022799618212),(1493,136904768413849),(1494,14647043593583743614985),(1495,1071983720074371111),(1496,990912325283455124),(1497,124258908332187),(1498,14765162565),(1499,1144038015242321948),(1500,120956547833989),(1501,1661854653530554376),(1502,10920801280799883444249),(1503,15033860192),(1504,32644723813277031559643172),(1505,1612349146651058246),(1506,1157565308677652533),(1507,15237506057473788264470),(1508,1148531716178313370),(1509,7674638264415596716168),(1510,1720444884832018526),(1511,68009493737153780857798792),(1512,13208440770560141221961),(1513,1121523316177813670),(1514,8117346603139205333137),(1515,631419243840446821342454792354),(1516,1040455223410835663),(1517,118209580834868),(1518,123709756670112),(1519,14430027926),(1520,900799093062967305),(1521,1153061709118447806),(1522,136904567234744),(1523,486428896494166033),(1524,896317493198864519),(1525,139654017376430),(1526,32644723813290777401393160),(1527,314470321470415540720478142508),(1528,4058770141607484751920),(1529,70126147137333933349601433),(1530,70126220964835477874401430),(1531,136904701452472),(1532,569517405582540486678446145689),(1533,4058770141607283261478),(1534,1396163717401862163),(1535,122060489285785),(1536,4612149944719243771921),(1537,226506777952304),(1538,13208364209366677250121),(1539,84628017435285879810891796),(1540,4058770141607484588068),(1541,1612358493842235462),(1542,1004420926484234292),(1543,1153045214095081632),(1544,9445746390018416705693),(1545,120960708944025),(1546,9445881505704490705103),(1547,828750302635278469),(1548,122609976377396),(1549,122060556394658),(1550,136904701681848),(1551,101167217918105),(1552,828761848245624985),(1553,8781474434586324025489),(1554,1022608598670675382811293573145),(1555,1044962122310688903),(1556,115461875736729),(1557,905331838540906661),(1558,124806919266468),(1559,1477220814515478536),(1560,118210654806169),(1561,1013430327111630998),(1562,4686036004055449993264),(1563,123160135065756),(1564,8523224525002509566087),(1565,3800421130838347137049),(1566,1031425481885761669),(1567,1153061709118161007),(1568,572017632124321840),(1569,38387195130844919390937096),(1570,1612349146651205670),(1571,8560329696077853819015),(1572,1148541614467727510),(1573,9445881505701738938530),(1574,1657394489109307440),(1575,8043748802220925706402),(1576,828762948696850495),(1577,14647012062339038109700),(1578,8117310574342186369157),(1579,13208332683068834390054),(1580,8781650092015966797969),(1581,1026940575633997924),(1582,121510733185076),(1583,1720444885033402430),(1584,100066028134454),(1585,12215091254),(1586,126454307201126),(1587,15436316774),(1588,109961632784456),(1589,93701196901639459355156502),(1590,495449290224156720),(1591,136902688039081),(1592,8412697197792869286036),(1593,125355601207437),(1594,118209580343348),(1595,13134644785966536564809),(1596,15053020599039849799746),(1597,828761849185116285),(1598,138003139313814),(1599,46525008308856959690852429910967001096),(1600,13208364209366676987945),(1601,8412697195593711812805),(1602,136901614076057),(1603,1540282755445891091),(1604,3023129),(1605,8302034753246813462673),(1606,118209647976595),(1607,544758600627463339923745218568),(1608,999917328870793351),(1609,4686035998008270356542),(1610,1585336894333083677),(1611,2150158270771006149771421596925961),(1612,1396149973036507155),(1613,9408956492909435797708),(1614,589329584920166268654061821960),(1615,8191210140627239051399),(1616,8620608459376649271554172371935270),(1617,209463475404873),(1618,1148536116574019785),(1619,31133049917338539434254358),(1620,120960373399709),(1621,140202162667718),(1622,4612140922126490279944),(1623,13208332681418425950249),(1624,125908847091913),(1625,7674777890300112208007),(1626,120960373399685),(1627,136354408882380),(1628,1117010919182401686),(1629,8560113501852780404871),(1630,1612358492500041798),(1631,9150400304462475493524),(1632,4685959440110522335270),(1633,3579060206902843064342),(1634,62871559003799854209179781),(1635,8191322747111268819079),(1636,53199119357155448965939336),(1637,193520556802125),(1638,202317320953929),(1639,14429757573),(1640,13023973324872827199510),(1641,1603350193733673028),(1642,23892623427),(1643,1261128856035860502),(1644,68916889231292180219560093),(1645,120960708944029),(1646,1396172513025081391),(1647,118211393142934),(1648,1044949476249239685),(1649,6383294111765882896529),(1650,127008492937417),(1651,12618036865013211799574),(1653,2804229396311583113222),(1654,38387896273771052065546287),(1655,14899929111),(1656,7220787912409933663549492291813412),(1657,115465624213971494951698470),(1658,59157582658987022389330030969271533572),(1660,4685959440113609506864),(1661,1121498020362649624),(1662,1459210814321369092),(1663,122609975935100),(1664,1396220891536703526),(1665,1603340847884836932),(1666,1603336998922854436),(1667,71939646596776408078729384),(1668,1013429776953188487),(1669,120960709066900),(1670,1603406269162233892),(1671,12101424440460527869977),(1672,19949194611138482535448580),(1673,108312969494662),(1674,75264155698207547941265545),(1675,1396163716931960851),(1676,9408965513853189996734),(1677,10920927381589449711621),(1678,9408961000907109638327),(1679,17114521783),(1680,17614238560735380151456110419145769004),(1681,815233455969321084),(1682,1265537886321950728),(1683,1771072098453726330888),(1684,990910128676315293),(1685,125908511432852),(1686,107762676867165),(1687,1008926177392558228),(1688,8412683654554367066212),(1689,77078245444448234050519202),(1690,1044945627757215825),(1691,1589810803387867158),(1692,1153061709118554175),(1693,1819512527466668073),(1694,122060489285782),(1695,2029358046731439489032),(1696,84122774044796),(1697,1148548762098712766),(1698,968389382095954055),(1699,122060220711062),(1700,108207052178234428816678950),(1701,238045945315336),(1702,7564070381716679786631),(1703,911213337948105049311302459400),(1704,2951807851951399550984),(1705,12101519016052702519301),(1706,99517749035155),(1707,13503584176538181550119),(1708,1026936177184374916),(1709,6789217058628868120709),(1710,29319919473858824393400328),(1711,9187505470039859232936),(1712,1477290092405530632),(1713,981897982156111924),(1714,202317387923497),(1715,255046176679795871702692831273),(1716,122408425186410819356295234),(1718,1337624621243465764),(1719,14429167637),(1720,1819512527802261548),(1722,1031423832416952468),(1725,1130504673687797908),(1726,1771072099553237975048),(1727,628943060570866151695617171481),(1728,3579091728799551922196),(1729,116010826244244),(1730,127008023134343),(1731,99515601305732),(1732,70125962606845551457730696),(1734,77682892794679637919211686),(1735,1661881595122647120),(1736,981897982156128310),(1737,118210990350469),(1738,8560226111637156855941),(1739,27649359920),(1740,140202431144134),(1741,1711436585126035547),(1742,118211594543305),(1743,119860593524860),(1744,8560226109437932347527),(1745,13154820243),(1746,3800308532600855928840),(1747,9445881521098660233422),(1748,38387195256941311380758550),(1749,139654822863034),(1750,14056914439506230026281),(1751,8523395679379461947524),(1752,1720444885033402462),(1753,8117490718327281189009),(1754,8412683654553561759844),(1755,139654688669880),(1756,6493974569610130817159),(1757,116010624778388),(1758,1612345298226176079),(1759,1076488417469587590),(1760,1013429776953188476),(1761,120960977502356),(1763,905324690909896837),(1764,4686036004056188289104),(1765,138003609215111),(1766,140204444491960),(1767,828750302635278483),(1768,7416419879479216906373),(1769,756688860172288040),(1770,1540353673946349638),(1771,828761847977156756),(1772,6789217058628868055173),(1773,38387195193896963441565704),(1775,9371959419221405409406),(1776,1148518522240155798),(1777,756658069953642525),(1778,1144014372185038888),(1779,140204377366732),(1780,7932928714642126086279),(1781,7342560826347343609896),(1782,1657384043010195473),(1784,59380138213393),(1785,8486470663288422318214),(1786,4665484109443757495728421985124487),(1787,828750302635163783),(1788,101165338599559),(1789,70126220951342273326080198),(1790,1720444883556876350),(1791,495449291499372592),(1792,7932928701997742358663),(1793,1049447026616762533),(1794,828750302635262087),(1795,33249260505570787199418406),(1796,4686036000207159296048),(1797,1148544363783618662),(1798,1121526065091354820),(1799,111230362923552006816268357),(1800,450660955346235410771977764998),(1801,828746454143139973),(1802,9187519006128649724039),(1803,6004048859930054122425796314603556),(1804,1121527164602982497),(1806,33249260510085932839911446),(1807,13134969048988199067689),(1808,210563859578960),(1809,14765711556),(1810,125908847050953),(1811,38387195193896963441631249),(1812,572004986734059528),(1815,118210789040263),(1816,1603340847884836900),(1817,3579091739248268337174),(1818,436899747497435158),(1819,563003285842878486),(1820,9482775003198496850098),(1821,12617964804669589348377),(1822,828762947891413139),(1823,1126026915805282482),(1824,70126147096801536703266948),(1825,14765670533),(1826,9187528000683587739782),(1827,887310293809660038),(1828,1148555359436914863),(1829,125907571515539),(1830,14899929286),(1831,12655038445049581330454),(1832,7416419867933875028103),(1833,123709488177287),(1835,9445881505701805949078),(1836,122060220809351),(1837,120959769223301),(1838,1148519072331612326),(1839,10268876925),(1840,9408884439714182586569),(1841,8301967182757513920662),(1842,17114521753),(1843,9445881514501254799550),(1845,71335183677961894102368397),(1846,1008890439305035872),(1847,7416419872882147139734),(1848,8523332621290513662121),(1849,9408879933364501004454),(1850,936859236700397701),(1851,125908175888532),(1852,8560329699926145007752),(1853,828750302635261975),(1854,175926021529617),(1855,136902687924377),(1856,7010555477762455486575),(1859,118211594215559),(1860,140754200338633),(1861,118211594543254),(1862,6789090951233842315273),(1863,71335183677961894102401192),(1864,140754200355017),(1865,14094540948),(1866,1396185707164614678),(1869,1121496924677243037),(1870,4686036005155297280092),(1871,9187518998432538239112),(1872,1720444885033271351),(1873,15101255833),(1874,10367398970685036765209),(1875,981897982155882520),(1876,76775349875234927529214087),(1877,99516138307731),(1878,1544801748974714930),(1879,1396185707164639254),(1880,122060220784775),(1881,11437553330685045284889),(1882,1720444884832075831),(1883,140754200355045),(1884,981897982156013608),(1885,15237433991081979469849),(1886,7637857358011517993096),(1887,202317522083857),(1888,828761849185116293),(1890,140204444549345),(1891,14899929223),(1893,1040453574143393927),(1894,4686022490508124471376),(1895,115465033918153988346667033),(1896,1040457421158686884),(1897,8560329705975069728903),(1898,6789090952341408063624),(1899,71637304344289428509073540),(1901,122060220211335),(1902,215426352508498191853126230041),(1903,1121523316177797284),(1905,9408970018003512787175),(1906,140204444491933),(1907,1153045214430617801),(1908,1616862088905768998),(1909,1261048029516054545),(1910,10331005444226245926920),(1911,1720444884026613847),(1912,14093884498192760496183),(1913,140754199961781),(1914,62870636581021727692275848),(1915,8302034745000006516893),(1916,125908846977172),(1917,1031445274437263513),(1918,14765162643),(1919,125907571474579),(1920,222108462784558),(1921,1013430876330598560),(1924,1153061706366836926),(1925,100617462030469),(1926,1261030437329993745),(1927,127008694264015),(1928,1474627),(1929,950360688592978068),(1930,2576128491667288936085707345477676),(1931,1044961021792952484),(1932,1026932878649892999),(1933,12617964804669790674951),(1934,124809335308436),(1935,193520556818509),(1936,136904567087273),(1937,1044945627757215877),(1938,252559716987521837668862312452),(1939,136904701305001),(1940,900799098633592913),(1941,1657385142522028080),(1942,1008926177124515936),(1943,1121527164602982598),(1944,12101501009351378804804),(1946,122060220588179),(1947,11363649242107862130708),(1949,8560329705974398263431),(1950,1031446924644434117),(1951,1031424932129742981),(1952,828761848916811924),(1953,120959769190533),(1954,633902378285772162791825047709),(1955,1153061707239112815),(1956,77078171576397250046582941),(1958,11437373172956055117849),(1959,1071983720075411495),(1960,88520954478620),(1961,10920927384338698674184),(1962,101167217770649),(1963,1071984270166999175),(1964,1026941675414061256),(1965,262474119257666047147497807878),(1966,88520953921552),(1967,4077219946676008323065723569094708),(1968,1477231810236194886),(1969,1720444885033345086),(1970,4686036001307274756144),(1971,21104030009139818081447655068085469228),(1972,37782953658532082238308398),(1973,272377941692741541310297989142),(1974,756693258352263196),(1975,968375085693083795),(1976,38387195256937462955900969),(1977,7010591510958326489223),(1978,12101528030949210136644),(1979,15237433991081509568537),(1980,6494042131851214160008),(1981,1657393389731881008),(1982,9445881521098123239623),(1983,69217054412140212074381445),(1984,465557787682868470582723969438175038078995),(1985,819750800968704151),(1986,1013431975908999325),(1987,8302016732799110881332),(1988,4685909891718528237593),(1989,4685909891719534927894),(1990,100617461989529),(1991,12282405017),(1993,2150158270771006118244577152786476),(1994,224857241853998),(1995,2693503884329522348057),(1996,309517049676330112222436474926),(1997,37782842978067640652152878),(1998,1121495824024707225),(1999,1657381293090275375),(2000,9371936889125150375988),(2001,1153061709118447799),(2002,10847144917140509089798),(2003,10920801280799883427865),(2004,131406069620886),(2005,311994441502579288907440308268),(2006,1035941177416278183),(2007,33551491928950896100589612),(2008,140754199961753),(2010,1616862093603823717),(2011,572013784035156041),(2012,4685968444013389733913),(2013,1720444884831682607),(2014,1035886744006369328),(2015,70126220951332925597876375),(2016,15237582618667453587518),(2017,16644276277),(2018,1657394489108856879),(2020,136351724003460),(2021,9371990951566763212966),(2023,495449291633590320),(2024,1153058409308160169),(2025,136349710737540),(2026,1117016417277452433),(2027,13614192578987347722262),(2028,1261055728110739476),(2029,77380403053827703516528797),(2030,84122774044726),(2031,761192459464155260),(2032,8412404431376664789092),(2033,8560320698773935587492),(2034,2150175607069896720337864199553028),(2035,3023169),(2036,37782732347143893606252612),(2037,37782658546666145734770756),(2038,262474421489161483201370275844),(2039,31133418946813199999688726),(2040,463924093772226582),(2041,1612345298024587311),(2042,810732055700734004),(2044,328796859336409105),(2045,21475344431),(2046,140204511453359),(2047,121509860581509),(2048,328801257382903825),(2049,1148554259522642124),(2050,70126220825223339737153670),(2051,10330505457795518857223),(2052,70126184003803232857030790),(2053,36997716954740925359774937684648262051865944965124),(2054,13208440770560342548553),(2056,1076483470271283400),(2057,8458220419856175396940076362293349),(2058,60150848751903525773131908),(2059,100615448461436),(2061,193520556802065),(2064,70126220870269782511984775),(2065,6789108968389184987272),(2066,1657385142521823249),(2067,5903647236803349586053),(2068,7637857366808617689224),(2069,837766848812695697),(2070,202317388062737),(2071,60479649857553),(2072,140754199961769),(2073,628943061603883831368224251945),(2074,9187527987482803634230),(2076,1914090321282146352),(2077,837764099563708551),(2078,2576140874392338483305826174320684),(2079,1117003218775326857),(2080,120410617389204),(2081,981897982156275784),(2082,810742502202318983),(2083,71335183677961894102442152),(2084,1585320401457242129),(2085,1771072098453726330897),(2086,32038969428721473016610820),(2088,1261055727171215367),(2090,3984960646213588557860),(2091,572004986734059568),(2092,1819630178432172085),(2093,3578997139463481761797),(2094,9408884439714383716527),(2096,4645201700444790253693602452676741),(2097,1130507972356915350),(2098,31133418852228260298039304),(2099,8117490738668447703188),(2100,1148554809681158351),(2101,77379554490089513927573649),(2102,1819524075560353845),(2103,77681785886426581232156808),(2104,4219236426774196512525347661684876),(2105,11843201538727361036295),(2106,224857241894961),(2107,1148554806526181472),(2108,124809201172684),(2109,109961632350261),(2110,423386195406520339),(2111,30528070408621319537238036),(2112,1040442027123286151),(2114,7748321630426986422324),(2115,1044961022799741061),(2117,990879889489010821),(2118,8191286718314249896081),(2119,127008962584740),(2120,1117002668414541833),(2121,76775312959219435050483878),(2122,555404300916011506268322922775512043036738),(2123,222108462727197),(2124,1026935627428962436),(2125,70126147164370926223081672),(2126,175926021578769),(2127,77075920906969478210011286),(2128,125908712800453),(2129,68916889267324277317238932),(2130,1013411081496985736),(2131,7674732831760427630725),(2132,9187519001181518635156),(2133,226501073223688),(2134,262463237929052725169335877636),(2135,564563529583925776382690467982),(2136,1540282755714834454),(2137,136349710721077),(2138,11275468849),(2139,1008890439305175136),(2140,7674566190327542120583),(2141,1076480171736342663),(2142,123155772080181),(2143,136904701190297),(2144,14765744276),(2145,14765744324),(2147,108202661339699891323461673),(2148,8301967182757513871510),(2149,13134536697924534214661),(2150,3800421130838347161625),(2151,3800421132487614603289),(2152,1040455772629491847),(2154,8377269068685465818510895134269462),(2155,9445746397716005118153),(2156,74960779977655086718722073),(2157,9445746397716005101769),(2158,10921373295134076379172),(2159,12618036865012607639574),(2160,8781650092566125265031),(2161,9445881507353288368288),(2162,1012738318503066872746860396548),(2163,1585320400316342301),(2164,14906410421715883859997),(2165,8117472705028484702356),(2166,815235105437220888),(2169,120959433679001),(2170,1463706163987136516),(2171,1062975420302393508),(2172,8781695141206178586759),(2173,6789122479188066500624),(2174,123323420585954960468361245),(2175,1720444883556851799),(2176,21475287087),(2177,1819630178432114717),(2178,792313664997628419433094897693),(2179,819743653135564816),(2180,1008918479871639700),(2181,446468079699696563647250176208109058965570),(2182,8560329695528098078856),(2183,32039854985043497655377966),(2184,7140200494150643926110192521371677),(2185,15089733919008555704326),(2186,2679079),(2187,272377941987911969985345806358),(2188,65894242622850079749456006),(2189,99135717629532080812924953),(2190,7932987261437885997188),(2191,693278460969210140873755639814),(2192,1044949476249731207),(2193,1143996227424518168),(2194,1040435979809603719),(2195,8781663603365007376519),(2196,3456759802611396243639982158753626492445540356),(2198,4685909891718528278553),(2200,1059708713483270558811305730077),(2201,136901480063124),(2202,9187302795410364612756),(2203,876597),(2204,153933305790469),(2207,1072088112990536504992887652358),(2208,314474552821487180410968883246),(2209,1012731970867714610003559235590),(2210,6641516992599805034512),(2212,13758783636),(2213,1010196854899879905402200621122),(2214,122060220711091),(2218,68916667739741308687400985),(2219,9408843898519966613556),(2222,9798992004),(2223,9445746397715266904224),(2224,184667377609375752),(2225,1153045214564933792),(2226,123709488013469),(2228,1819522976048472119),(2229,123709152592029),(2230,1657384043010138129),(2231,1711436586065559629),(2233,63475837468670134038831197),(2234,1126024165750923445),(2235,136904701288617),(2237,9187509997280530301097),(2238,9187519006130528944324),(2239,1013428127752904839),(2240,1013430327111729287),(2241,1540298698364862486),(2243,8560320698774204235972),(2244,981897982155833478),(2245,1013429776953229513),(2246,9408960997608910299296),(2248,139648446742653),(2249,1144038015242322045),(2250,8597128604233911148692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739529 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17aa100cad514e5 0x182632b8259a142 0x874463d09f0545 0x29ce3108ed120ba) (w 0xd7c30e86a917d1 0x32ea354c05d04ba 0x92e310824b043a 0x174c8ae86090025)) (q (w 0x974008905d118e 0xa72304d15d00ba 0x16cc075848f0916 0x29437c85b90b6e) (w 0x1a8418982a305ba 0x418c1a986ef0dd2 0x4c07f85d30766 0x92c354805900aa))) (q (q (w 0x457412e805d0022 0x124214ec6090c0e 0x1be42db85b307de 0x174c83186ef0dd2) (w 0x1aa4008824b01fe 0x1824303825d00ba 0x4574009829d0cae 0x15b44c6424b8776)) (q (w 0xa7635091490a16 0xecc1b686571c19 0x428414e8353202a 0x4c12e801101fe) (w 0x92e125915d00ba 0x17412590a114e5 0x92e8ae825d0022 0x428412c8ed71dbd)))) (q (q (q (w 0x3bca12cc61d0ba6 0x4b4231429d8de2 0x13ac8a04353823a 0x1fca247c77f0cce) (w 0x418411644918246 0x102488a8fa489d7 0x116c22f85a28813 0x61e0a881868b47)) (q (w 0x8ac196831122b9 0x1a4c78d46078666 0x2ff44bc87070676 0x45c021833e8c13) (w 0x10e3928c530e02 0x16ac2d7854f1a41 0x295452e46a99e3e 0xcec7d2833c8dd3))) (q (q (w 0x10b61ee842c8e4b 0x1fce4d382c91b61 0x206a463d02b01e1 0x76a4bcc5610ace) (w 0x165c5ff49a7832e 0x8a609a822894e7 0x12420cec3170339 0x159c86d4491825e)) (q (w 0x2b5627e918094fb 0x3052059c58f0165 0x18dc32a4aeb8b36 0x2bc60998f7e8cab) (w 0x10225f4c4171bf5 0xc0c1544409809a 0x11f60f1847c8553 0x1f0a101c5d30405))))) (q (q (q (q (w 0xfe466147c3825e 0x235e1e588d697ff 0x276a60ac2ef2095 0x43c3ad49db85de) (w 0x1ece09a87b28eb7 0x31fa1e5c3cb19e9 0xcc0de4c7f878e 0x32ee15c81bc8067)) (q (w 0x11625cdcb9b0b89 0x514449830b16de 0xa441c88143027e 0x4622148c89308b2) (w 0x112a185c199032a 0x2e42068673153a 0x1acc56d46738c46 0xdc41b7833a953b))) (q (q (w 0x2dbe2468ae086e3 0x36a2661c5d30a26 0x2bc6a64ce9874e 0x136c270904299eb) (w 0x4bc4928a9e99ef 0x34864798365115a 0x10226a6c1211df9 0x51471d851d0aee)) (q (w 0x16348af8c0e8813 0x35ce23b916e9ad7 0x10ca69bcd3715a1 0x458a219c43508e2) (w 0x205448144718b0e 0x24ac6bcc3651aef 0x3acc2c689629b17 0x2b340448d869b53)))) (q (q (q (w 0x18bc2db85b308a6 0x148c4a983f7142e 0x1a44349890917a2 0x258c0a2833b0602) (w 0x1f946d489030b1a 0x20bc414876b0e22 0xe9c30089871bfa 0x15c44d545238ae2)) (q (w 0x5141d387690f6e 0x26ae43a89031b52 0x6dc0dc80310789 0x367c5bd856302be) (w 0x7945198ef70616 0x3932018c8150b1a 0xc62c680310816 0x391437681c31489))) (q (q (w 0x31242938e591b7e 0x3b14312858b0de2 0xcd46e6836909ee 0x21d2522c16d0636) (w 0xc45224c499cca 0x2bac0e185ca8063 0x15846df8d9f0dda 0x2ae4763843b0ace)) (q (w 0x1bc44658c1b1c9a 0x10ee76289030b16 0x36fa522c58b1c99 0x162c3738ec51d8e) (w 0x369a575ca450de2 0x162c3788aeb0822 0x10ea575c45b148a 0x29f2018cc490062)))))) (q (q (q (q (q (w 0x246a21dc58b0de2 0x108c52980318062 0x2bac6e58ec50876 0x108e2c5845b148a) (w 0x1afc2c08c4f0a4d 0xd1437586ed0d32 0x162c3788ec51b9a 0x232c2c58ab90062)) (q (w 0x228c48d40318846 0x23a44958875028a 0x15fc84a434592c6 0x20ac6a981111126) (w 0x2a043f38b190ff2 0x266c806865f0fd2 0x263c495907710ea 0xff44be85a5127a))) (q (q (w 0x24ac43a442392a6 0x18ac21189868877 0x23a41a2862f0c4a 0x445c7b5434592c6) (w 0x1f743694423874e 0x20ac8c190950c8a 0x30143f487e70f6e 0x228c152862b12fa)) (q (w 0x15fc211891b160a 0xff45e387f90222 0x258c465893d131e 0x261c83b899b0cbe) (w 0x1a3475a45818c02 0x1dac41586508c8b 0x19461d387eb0fce 0x16942c08a4d12a5)))) (q (q (q (w 0x38721a2c34511d2 0x197c4be85d10846 0x40c44cd862b1236 0x261c1fe90770d5e) (w 0x169450b8fd112a6 0xd1409d896311d2 0x2a409981c88b03 0x240c1c788970ad2)) (q (w 0x1ea40f58f0b011a 0x3afc0b1815d10a2 0x2f1c21187f91236 0x261c32f83fd0222) (w 0xd1409d88e90c02 0x258c2c086f11336 0x7264748a4d12a6 0x4ec1fb86511405))) (q (q (w 0x197c29185290a4e 0xd1627b80311336 0xd14291c8af1235 0x18ac4be8601130e) (w 0x10ec47481c90d5a 0x306c2b488148393 0xd8c481858d1196 0x2bd21a2c8e90392)) (q (w 0x13e466b443b85ea 0x171427084db1b3e 0x240c40a856903e2 0x258c67d814506c6) (w 0x7241ae891b068a 0x1dc421d885111d2 0x3acc3b48733137a 0xd9c1b189ab1206))))) (q (q (q (q (w 0xd7448d834512c6 0xd1647481c919f6 0x266c1c78ee5112d 0x7241b18903068a) (w 0x419c0ff41c991d2 0x240c2b388150252 0x16446cf892b06ca 0x42aa1a2c1e90b0e)) (q (w 0x21d40a280791d76 0x164c4cd83a7068a 0x25f21a2c1c90ae2 0x1c241fb90cb17a6) (w 0x1a4434984591c76 0x2ff419d857d0afe 0x1f5c4de89b91d76 0x1cb439582330472))) (q (q (w 0x24f44c78177137e 0x433c4c38079028a 0x72423783a70473 0x1764334458190ea) (w 0x8043b783cb0a2e 0x346c5bc8d5121ba 0x12ec27082f10c7e 0x31ac75b85c312fa)) (q (w 0x26f44dc86fd06e2 0x1cb439587310fae 0x16044cd86f102ee 0x433c03c89870ace) (w 0x24f44c78875028a 0xf2e1a284270392 0xf2c28bc3651255 0x160603c8d508797)))) (q (q (q (w 0x7241d384c70471 0x16041ec82388bb3 0xe9c60e897d0bb2 0x7240a290cf130e) (w 0x72228bc51710ea 0x35da11cc3a70472 0x8e443a836503fe 0x261a11cc3d707b2)) (q (w 0x17b4309897d1ace 0x367c65d84a50952 0x11fc34e84f90d4a 0x143401985c50b8e) (w 0x7bc094856903fe 0x9941b289031af2 0x7fe1d383450392 0x194603c81451aa1))) (q (q (w 0x8e44be85d322f9 0x261c2ec865107ae 0x21d41b490cf0796 0xcd40e4826503fe) (w 0x25f41788f5283ff 0x261c3b38c1d0dfa 0x240c86780791e9a 0x7fc495851710ea)) (q (w 0x362a0ffc3a70392 0x159c6cf42399dca 0x303c2528d9e8a2f 0x7a453f8a731ad6) (w 0xd7c0ff891a8bb3 0x266c6e089531256 0x11c42ec89630472 0x164428b423983d2))))))) (q (q (q (q (q (q (w 0x8e42e685cb0b0e 0x191c650423983d2 0x197c11d82f11982 0xa36049828c88e3) (w 0x254c4c38dc12151 0x258c4be81ff1ee2 0x299c34e84f90bda 0x15a42868cbb0066)) (q (w 0x246c48181ef0252 0xd7c1b28c850d4a 0x1bc44cd82f11256 0xce0e482650472) (w 0x42a428684f91b81 0x346c31f876e8473 0x197432245d985e2 0x26f44f586190676))) (q (q (w 0xf0c4d787710466 0x15842b38d9f081a 0x5140e482f1074e 0x254c311803310ea) (w 0x9a4678464583fe 0x15f40b885cf060e 0x1ffc30b833b092e 0x26f408487d70e5e)) (q (w 0x1dd43bb8233046a 0xf0c4d787710ee6 0x1ea4847841512fa 0x8e408581370652) (w 0x24f43118645159a 0xe9c132833506d2 0x21d40a281c905e2 0x9a60ff89530066)))) (q (q (q (w 0x25f43b3862908e1 0x261c11d8ce9067e 0x7fc0a2895304d2 0xe9c01988750392) (w 0xcfc2b88cee84d3 0x11c64de83a71046 0x145a24bc13b1455 0x4242b88c1b0ac2)) (q (w 0x2b044c38bd9092e 0xf0c3b889bd1502 0xbc4134896309ee 0x9a61d381c91196) (w 0x1b9c4df86971e9d 0x3c2425284a9073e 0x171c4c385611b3e 0x1e486783cb0b96))) (q (q (w 0x99419a8369068a 0x258c0a286f10392 0x21d4134899b0062 0x438c6cf45178066) (w 0x46342b085671b82 0x266c378851712a6 0x2f944be451784d2 0x2fdc4c3865f055a)) (q (w 0x37344cd83a70392 0x2ef423887408c8b 0x18142b0829e88e3 0x15c448183011836) (w 0x26f40848eaf0676 0x8ec4c38c1d1b2e 0x1ab424b82f108e2 0x254c0ff896309ee))))) (q (q (q (q (w 0x37344cd83a70c8a 0x72413288cb0a2e 0x306a084c03310ea 0x1aaa14fc5b90b7e) (w 0x7fc4b1829f04d2 0x17620ffc1091196 0xa7e64c833b060e 0x1bb435f866f1b3d)) (q (w 0x2ef414f839f0dd6 0x3adc4de86fd12fa 0x261c178872b0e62 0xd1486783cb02ee) (w 0x41dc4b18369028a 0x7fc4cd86f10062 0x169449e898f00f2 0xcc43a81c904ca))) (q (q (w 0x1afc6cf41ff866a 0x164c7738be314fa 0xf8c6cf429f873e 0x170c226858f0b0a) (w 0x1cc1fb885109c6 0x1f9c13985fd00c6 0xa7c19f87670dfa 0x261c2e881c70476)) (q (w 0x1bc47448e9112fa 0x72417882691336 0x7fc4a986450212 0x4260198875028a) (w 0x258c01882691335 0x7fc4a986450212 0x42632f82ac8063 0xcfa0e3c0731af9)))) (q (q (q (w 0xaa20ffcbbd0ec2 0x1d8c53b8f37022a 0x9a63b387e70dfa 0x44cc48d429f867a) (w 0x42544cd42a98062 0x1c2433d84951dca 0x1a44098437165a 0x299c289896307ae)) (q (w 0x1f5c4f58b19100a 0x1d043a4874b0ad2 0x4547a988970e86 0xaa4481810f0226) (w 0x1e449e898f05e2 0x7244be803310ea 0x21d2034c10b12a6 0x724178803320fe))) (q (q (w 0xc1e0b18c38855b 0x1ab409b86330f52 0xd6418682ff0552 0x254c13282ad1206) (w 0xc448d897d0392 0xc4291406980d2 0x3f043a08bbc8553 0xab61a7839f0466)) (q (w 0xaa44b19017134a 0x3fc4cd8c3d130e 0x21d414e8359061a 0x1a417889530066) (w 0xaa60e480311236 0xab617882ad0699 0xa3c1c184790ca9 0x1e3c3fc911b0d02)))))) (q (q (q (q (q (w 0xa940ee839f1f82 0xc4c3d482a3017e 0x7ac16a82ad062a 0x44442885710afa) (w 0x261c6ed8e290cbe 0x24f46e68c1d1336 0xbc42eb80791196 0xaa448181c900d2)) (q (w 0x405c019887512a6 0x327a147c0311236 0x310c2b8885103d6 0x196a156c3fd0222) (w 0xa54747822d1752 0xab44c3861d0406 0xc541a083430f52 0xbc403c82650d3e))) (q (q (w 0x21d44a982a90392 0x1a414790170066 0x80a147c0311236 0xb5630e8bf504ba) (w 0x17147e084bb1805 0x4441568571073e 0x1ea416a89870cbe 0x20542b4864103ca)) (q (w 0x1a41788079051e 0x254c15489030392 0x246c80b803310ea 0x8cc5c4428f8062) (w 0xeec44b90630226 0x266c3788ee51f46 0x246c1789017051e 0xaa448181c90062)))) (q (q (q (w 0xa3e019887512a6 0xa3c40a85691265 0x1a6154890300d2 0x258a147d0f50865) (w 0xc448d8069115e 0xaa637886c080d3 0x422c5cd8cf50f51 0xe3c44b85690c82)) (q (w 0x1a427180311236 0x21d460a885103d6 0xab60e4820f0066 0x15a48b58e5b1c81) (w 0x72413283e9102a 0x25f403486290636 0x2f3c42842ad855a 0xd3c02b8c1500a6))) (q (q (w 0x1ea410382b50562 0x2d645988d5f202e 0x2f94186826514c6 0x21d40e4890306b2) (w 0x246c03482ad0066 0x1d2c5a142ad8062 0x25f41eb8aa10fbe 0x15a477c851305e2)) (q (w 0x240c0878113112e 0xcc43a893d131e 0x724156810b00d2 0x42c018891b2266) (w 0xd645fb41c9855a 0x225c2b4823885ab 0x21d416a89030226 0x1a4018891b0066))))) (q (q (q (q (w 0x261a019c2ad0216 0x152a019c0330392 0x3892034c1990ac6 0x2f5a0e4c4f90ac2) (w 0x10842a242399622 0xb5666e9128855b 0xb6e35f819905b5 0xaac176820b1281)) (q (w 0x1c1c38089830eaa 0xa6468b833f0bf6 0x174411d89bd1502 0xaae0498a988533) (w 0x79c6ad8d41031d 0x2c7c031807710a2 0x15346ff431386ca 0x1a8417a865d140a))) (q (q (w 0x70c48488510dde 0x21642b88d4103ce 0x6340c8887b0276 0x13347db8fdf1336) (w 0x261c5268953110a 0xd8401989710c02 0x155c3bd91048683 0xd061a089968687)) (q (w 0x6441a2cdd91a81 0x1fc3d443618316 0x1a8460f43cb8116 0x10ce5fb8c1d0f86) (w 0x2812238c365132d 0x62a23cc4f90ac2 0x4bc0f490a5068a 0xd821a2c47112e2)))) (q (q (q (w 0xfdc7394361825e 0x1a7427c851f1b3e 0x11c41b0449789de 0x63453182aa86c3) (w 0x1c7c05e42ab825e 0x1c8c73e90e901ae 0x16bc1ff87d30ef6 0x1dc5ff82ef16da)) (q (w 0x37fc1a18804817b 0x21ec377865d0862 0x2f42bc85731336 0x263c4a98f2917fe) (w 0x21441778897127a 0x30dc0f99108817b 0x2f47a183eb17ee 0x4ec0f383450b4a))) (q (q (w 0x5f40e2817f02a2 0x54c48d81c31a82 0x5544b1834111d2 0x265c1b081e1025e) (w 0x2b1c0168f12817b 0xff4189417f825e 0x5fc21989870476 0x6341558953132e)) (q (w 0xd0447480bd068a 0x246a05ec471025e 0x34ba05ec0bd1f1e 0x2f44b184f714e6) (w 0x1694097836103c2 0x168456540bd868a 0x61e0f3818683e7 0xd3a155c1591ca1)))))))) (q (q (q (q (q (q (q (w 0x103c2294313861a 0xd0e03c89a28683 0x42c1a183090ad5 0x2ae42b891571d26) (w 0x13dc4cf8c75120a 0x1d640bc43098276 0x31e44da434382e6 0x21c42bb857308b2)) (q (w 0x14c47498c4e868b 0x15c463c810b1c9a 0x1cbc2d585b102e6 0x13dc3bc87cf0eea) (w 0x23d44798c751142 0x23bc3bc87cf068a 0x31d41848ad111fa 0x1de43e7834511ea))) (q (q (w 0x2412184c8fd11de 0x4a40c84361933e 0x45141558f5e88e3 0x396c193451791e6) (w 0x105487c43278ad2 0x762291c65d11e2 0x15742b8846f166a 0x1e2c54e8eef1b62)) (q (w 0xe7c47f89c313d6 0x3dec54687fb0ff2 0xc9c47c83950a46 0x396c4048f0302c6) (w 0x21fc2b4864103ca 0x234417885a511fa 0x6bc47a890318de 0x1ebc4808ec5120a)))) (q (q (q (w 0xd4435289cc835f 0x73c0e6912504ba 0x23b41a481b91012 0x3c544ef8923015e) (w 0x11cc41c85cd0b8a 0x23bc6b288bd0976 0x7942a68d4d11f6 0x23d4480800910ba)) (q (w 0x23f4333865d18ea 0x240c3248387072a 0x235c0a182488373 0x9220e6c73d1246) (w 0x45043048f6107fe 0x346c5de81cd0d9e 0x1dac3a589b90e1e 0x6e440287f90ffa))) (q (q (w 0x199c3aa87510e7a 0xe1c1ca88ef11fa 0x31d447a890305e2 0x6e6480800910ba) (w 0x2ef439e90510491 0xe9c39a874b0ea2 0x3dec54688050752 0xe1c1ca88fd0372)) (q (w 0x31d447a890305e2 0x6e6480800910ba 0x2fdc31181af06d1 0x99400481b911e6) (w 0x29720dcc90111f6 0x3a4438688f320ae 0x1bd42a785550af2 0x1acc47788fd11ee))))) (q (q (q (q (w 0x73663a88f5120a 0x23ec0e681b91241 0x24141c383951202 0x6e6481864905e2) (w 0x1a8434e845d0171 0x156452090851556 0x26c42ee41cd8c46 0x19741eb8f7b039f)) (q (w 0x1a742e786190a16 0x7341b485b504ba 0x2fdc6a68809082a 0x19241328e5b0c46) (w 0x240c2ac887f0a9a 0x29b40318942839b 0x290400d851307ae 0x1a1c3fe80490e1e))) (q (q (w 0x15640e688f3099a 0xbc4481864904ca 0x3b9443f41cd8a9a 0x73447b8249872e) (w 0x240448188fb0372 0x240c12489008373 0x1c1c08b8994839b 0x17143948571190e)) (q (w 0x346c7e281e50eaa 0x1cd43a589b90ffe 0x12ec4108817103e 0x267c61a8a9d11ea) (w 0x7344828395070e 0x21741cb887f0ad2 0x192447788fd0012 0x73648082f11206)))) (q (q (q (w 0x1bd461a8e911701 0x8a2124c8f7120a 0xc9e55583e32042 0x27fa1a4c4151b41) (w 0x173c119806307ae 0x398430c84530896 0x15946b1866f081a 0xc9c1a482292152)) (q (w 0x134c47988390c46 0x240c32484bb099a 0x9244908b4b1202 0x19240dc81cd11ee) (w 0x23ec48082f11206 0x3dec33187568373 0x73635b86b5100e 0x9264768abd01c9))) (q (q (w 0x17443f38921195e 0xfdc41c816d0372 0x40b48a283d7089a 0x359426688f30976) (w 0x2447b89030c92 0xe540e643279202 0xc9c40f8d2d15b6 0xbc40dc88fd07ae)) (q (w 0x19246b284c11242 0x240400488f71206 0x844022807a839b 0x8ec4a08caf04e6) (w 0x116438d82490ba2 0x1d2c540881f0f0a 0x340c3ef87d50fb6 0x133441c88f3039a)))))) (q (q (q (q (q (w 0x359481684c10992 0x5b40dc88ef11fa 0x2447b892105e2 0x11648186491202) (w 0x23d409d804b0531 0x39428b818f11da 0x23f441c914503da 0x20143b585d111de)) (q (w 0x38c410887f91502 0x34b456d868b06ea 0x340c1eb892111e6 0x270c32481b90fae) (w 0x37c448180450ff6 0x2447b89211a5a 0x1f5c68183d71202 0x19240dc80450ff6))) (q (q (w 0x18cc356404b9206 0x9942eb804b084e 0x12e0dc89010bea 0x1a943588d390671) (w 0x34b42288adb06ea 0xfdc031842b11e6 0x320465782730cba 0x17fc55e89050476)) (q (w 0x2a0468183d70096 0x1dac3a587d71386 0x11440287fb0ff2 0x5b417889011242) (w 0x6e42e889030c92 0x12e1d783c2808b 0x1cd46de829102e5 0x84447a84ef0216)))) (q (q (q (w 0x142c28988050ff2 0x3ebc7bd8c0918ea 0xbc40dc854d08ee 0x11442e8395070e) (w 0x240c324878511de 0x1d543c18cfc80f7 0x8dc2fd40e5870e 0xe1c1d741cd8cc6)) (q (w 0x1a1c402877b0786 0x240c32488fd01ca 0x6e42e881cd05e2 0xbc44128335072a) (w 0x6e42e8804510ba 0x1e6a124c9030c92 0x23fc42684991ae6 0x23c47b282671b5a))) (q (q (w 0x23f43598395197a 0x6e42fa864911de 0x924148c2f11206 0x82c33180e48493) (w 0x1fe47188d651ef6 0x19243f18a810fae 0x9241b440e585e2 0xbc441280e504ca)) (q (w 0x19242e8804510ba 0x92647e89030372 0x31e214cc4990b59 0x12a193c6490f0a) (w 0xe54178833511fa 0x1f7c331877b070e 0x9246818bf119f2 0x9941b481b90c92))))) (q (q (q (q (w 0x12e1788903008a 0x1324124c3951f5d 0xce632483870f0a 0x24846b281a30091) (w 0x19241ffc4cd04ca 0x10ae022804b1206 0x192467c8fb50521 0xa4617881b91206)) (q (w 0x18cc022836d0886 0x17d4132804b084e 0x10ac47b85d70372 0x12c6e689008097) (w 0x101a1b6c291120a 0xc9c1a2807b0532 0x8f43aa87570f12 0xe1c5018bfb039a))) (q (q (w 0x1fec4e183d7072a 0x2fc407288030f9e 0x23bc32485d1104a 0xbc47bd81b911fa) (w 0x23dc481804510ba 0x15547d7407b86da 0x396324878515b6 0x1f643ff817b1a05)) (q (w 0x1e0c324881d103e 0xefc377417b8eaa 0xce407286b10d8e 0xc241e1839f02f6) (w 0x1ec32e86630eae 0xdb447b8387072a 0xbc441288ef11fa 0x6e42e8804510ba)))) (q (q (q (w 0x240c14889050c92 0x131c52c8c7680f7 0x22cc48040e58c92 0x18cc1ff88f70096) (w 0x175c2fa8265084e 0x240c3248291120a 0x12e0dc807b008a 0x23e203dc1e51241)) (q (w 0x9941b4804b183a 0x23b486788fb02da 0x6e62bc892282f7 0x18a4148c04b11f1) (w 0xc2647986ad0533 0x5b4132836902f6 0x1f3c8a1834482f7 0x26bc3bc823f064f))) (q (q (w 0x8fe0a282e70786 0xc9e0a283270ef1 0x1cd45fe91390085 0xe5c1a287d30ed6) (w 0xe1c1ca87510eae 0x240c476823f028a 0x41ca021c8fd11de 0x45c0b94339828a)) (q (w 0x60008003028a 0xcfc19d804d1729 0x439589bd1372 0xb9c1cb82930e4e) (w 0xe1c19c83950786 0x15a48c64001828a 0x17d44e788c1120a 0x1d440f8873d048e))))))) (q (q (q (q (q (q (w 0xb9c490851f1072 0xf0c346869305ea 0x1de419f833b072a 0x1ccc4de89b913d6) (w 0x240c1c388fd0e56 0x1f41fe82468007 0xb9c3a887190e7a 0x26f4534411785ea)) (q (w 0xe1c08b83c30ee2 0xc89c817302ee 0x10c47b88fd0002 0xe5c476814502f6) (w 0xcea08bc903072a 0xa4e4de89b9172a 0x91c3af8b0117f9 0x1c6439e870100fa))) (q (q (w 0xf0c17a82e70ea2 0x23bc08b82930ee2 0xc89c8177070e 0x10c47b88fd0002) (w 0xe54476814502f6 0x13e47c3407d9206 0x15c42b4850d0b8a 0x1edc0f88701190e)) (q (w 0xb9c3b488390ea2 0x1f44d7833f05ea 0xe1c4778921072a 0xc0b9810b2272) (w 0x10c47b88fd0002 0x23b40a2890302f6 0x23ec5e983f48003 0x36c861805d00b6)))) (q (q (q (w 0x138c2708f87162a 0x2fc00385690b8a 0x8a48608f868007 0xe2b480030b8a) (w 0x23e203ec3f10a25 0x18ac47d88c1097e 0x240c63788a31e4e 0x8c0d788f2822f)) (q (w 0x23ec572872f0c3a 0xf0c54a88f90eea 0x45c468804b05e2 0x8e000890311de) (w 0x9c2638c7f1a21 0x4144687817702f2 0x1cbc88d80791f4e 0x2304479870f15ca))) (q (q (w 0x3adc744877511f6 0x12c17888f90786 0x2414378903111a2 0x600088ef0046) (w 0x81c5e98d611dbd 0x2b941398fa70466 0x2172011c0790e1e 0x2412000c0090002)) (q (w 0x3b1445181179352 0x3b9449042478c56 0x230425f833b920a 0x412388f91206) (w 0x3b1408b424791f6 0x91c3178c6f022f 0x6bc08b42478002 0x47938116835f))))) (q (q (q (q (w 0x41c208bc2470c4a 0x17b48238e6b03e2 0x1a1432388390976 0x23e417886811d7e) (w 0x2482123c8d10096 0x20e42b881eb0006 0x2442e8e270222 0x240c08b88d105e2)) (q (w 0x23cc31481ae8007 0x12c47c80010006 0xe08b88d111f6 0x27621b6c4d116f1) (w 0xc19d407b80f6 0x116c55440039206 0x185412e83470842 0x21fc123865d1e5e))) (q (q (w 0x109c01187fd072e 0xbc4481800910ba 0x12c47c861d0ba6 0x6bc479424791a2) (w 0x5ec1cf8515048e 0x187460e800910ba 0x234402588f90006 0x3042000c001022e)) (q (w 0x163403d400383ca 0x2600088f51206 0x23d400486f106c1 0x317460d40018002) (w 0x1bd48ab88a1189e 0x3934000862f0d4e 0x18bc35386f522ae 0x1a748c340098002)))) (q (q (q (w 0x1234658407b8a4e 0x14f422a827f0be6 0x18bc5f2800907ca 0xf1427f85288013) (w 0x2546ca41178f46 0x12fc6068116835f 0x45e48183f70826 0x91e296859f1719)) (q (w 0x91c208811711f5 0x40d781178f46 0x6be00488f90c5e 0x23e43178001022d) (w 0x9242fc41178012 0x270c5408785070e 0x17446f687fb0ff2 0x3a7c22888fb07ee))) (q (q (w 0x20e417a8117012a 0x11bc0d784df08fe 0x18bc00088f711de 0x240c00488f90c92) (w 0x338406d88fa822f 0x18bc4508411189e 0x1bd206dc095022e 0x1a74353852722ae)) (q (w 0x36c79141af8002 0x1b5a06dc62f012a 0x13fc5f4852722ae 0x10440d78f3b078a) (w 0x40c57f41af8c5e 0xf1427e8d3d120a 0xfdc2098c4f097e 0x23ec2ea849d1c9a)))))) (q (q (q (q (q (w 0x23e408b80db035e 0x2648188a10012 0x2414004859f0175 0x121c6ac4009933e) (w 0x1dec56f40db89ee 0x3cd44044117905e 0x23e45f283ed06d2 0x2446884130096)) (q (w 0xa420d7cbdb1832 0x1ab41b4911d07da 0x234445081af0a5a 0x6be5ed8c190012) (w 0x91e025853d11f1 0x91c22a802b1549 0xda42098f351012 0x12c47c8be500f6))) (q (q (w 0x245ed8c1911a2 0x244688299035e 0x2460c80ba8013 0x45a788f68013) (w 0xe5c31a407b80f2 0x1f4c3e587350e1e 0x240c47784290b62 0x23d403d800111ee)) (q (w 0x2ce447b407b8012 0x10a46a740bb8002 0x109c05d83f71182 0x1ffc37e850b0d3a) (w 0x144c08581790e62 0x1e41eb807b0a9a 0x3c5a03dc00911ea 0x2b3a05dc50b01f6)))) (q (q (q (w 0x3ee34e8e41005a 0x15407d856b0a1d 0x2ec014892f08aa 0x240c132804b11f2) (w 0x1ec47980bb8532 0xa422a407b87ae 0x5dc08580630a26 0x2447a814502e6)) (q (w 0x6be1ca875681f7 0x3ec39a87d3068a 0x23b402183a1074a 0x240c47788fd18de) (w 0x447b800911ea 0x1ec468862f07ae 0x9261e08b4a848f 0x15547cc427f899a))) (q (q (w 0xe841d28f6904fe 0x5145ff8e370086 0x240c47788fd11da 0x2447a800111ee) (w 0x3dca13fc24711e6 0x21fc35082290776 0x15342ac850b0a26 0x230437a84cd0716)) (q (w 0x40c419a835d11f6 0x91c479827f1e4e 0x23bc1eb807b11a2 0x23dc00488f51206) (w 0x23047f4407b8002 0x3c8479388f911f6 0x1ec00488f51206 0x447b84cd084e))))) (q (q (q (q (w 0x91e3648d648453 0x156411488d10092 0x23dc266816d1206 0x3c9c46840498002) (w 0x1c3c7ba88fb0da2 0x23d40248ad10f96 0x23dc266807b0012 0xe5405340498002)) (q (w 0x44fc8b4871d0f36 0x133456887d30f9a 0x3bac1d283a11ed2 0x29e0bb80672272) (w 0x15542ac8f810009 0x5dc89c8067014e 0x1c44397876502e6 0x38dc5ff88ef11fa))) (q (q (w 0x447b8903028a 0x2b442aa879a814f 0x29a114c7cb22d2 0x38dc114870f1eea) (w 0x5ec021814517fe 0x23f4266804911da 0x447b890311de 0x12603d800911ea)) (q (w 0x1c447928b8f0f19 0x102468b40a78eca 0x192468180a709e6 0x239407d83e911f2) (w 0xe940bb91390c5e 0x5ec021814511a2 0x23dc48188ef11da 0x1ec00488f50002)))) (q (q (q (w 0x1cbc388804911e6 0x2ea03dc7d90eca 0x124479804b14ae 0x23cc637807a8097) (w 0x1ee02588d10092 0x10c053c3a5035d 0x23cc1c38c6f11da 0xd1402588d10092)) (q (w 0x23f447789030f96 0x23dc00488f500f6 0x28ec17040438002 0xa473f8bf28093) (w 0x217431483e908aa 0x2342014c2910086 0x2174014804b9cfe 0x642014c0630086))) (q (q (w 0x18c43f8a4103c2 0xe5c021885d141e 0x2904811407b9206 0x18c481839710fe) (w 0xa447980771072 0x2ee021885d00f6 0x1a443498a13195d 0x23ec46080fb994e)) (q (w 0x7b40c4813b0036 0x2af41cb887f1482 0x1ec03b88390176 0x240c031802911e6) (w 0x10c42e800911ea 0x23ec46090648037 0x2447a800111ee 0x2af442e8a0f0036))))))))) (q (q (q (q (q (q (q (q (w 0x250a014c4270086 0x1d2c3878275167e 0x197479588050ffa 0xa430e85d31c32) (w 0xbc400d800111ee 0x2174507804511f2 0x11452b40298086 0x1ee021885d141e)) (q (w 0x461c15b848309d5 0x2ee76f8e0d15c2 0x386437a866f00f6 0x447b8eb70ba6) (w 0x11447c83670012 0x10c42e8a0f0532 0x1f3c69685b080f7 0x2af411d82730e92))) (q (q (w 0x1ec47d801b05e2 0x447b802911e6 0x1ee021885d141e 0x12ec269914508a9) (w 0x23cc14c83e900f6 0x23dc02288f90052 0x10c42e8a0f0002 0x1ee08b8ef08053)) (q (w 0xc24014c02910fd 0x10c42e88f30096 0x45e0f091348097 0xb14157417b82a6) (w 0x2a044018c571b7a 0x1e443c78b1907b2 0x23042e8843517da 0x192446890bf11f6)))) (q (q (q (w 0x23f45208045099a 0x6c021885d11de 0x2447a804b084e 0x23e4481800111ee) (w 0x339c2778ac6808b 0x6440c5813b1fea 0x10d43c789b903c2 0x23dc43f801b099a)) (q (w 0x307446088fb0002 0x2447a8029008a 0x2174520804b084e 0x648183970086) (w 0x197421880230ff9 0x2617884cd1c32 0x6e25e83f9157d 0x8e2b984f11445))) (q (q (w 0x1a642778dd50ddd 0x10e25e85ae8053 0x1c12022c125204d 0x504803404b874a) (w 0xa462b48c8a84ff 0x1d4214cc46516d1 0x32645d6816f06e2 0x60008900855f)) (q (w 0x348a162c05f08a1 0x45fc00942e18246 0x3efc297430995aa 0x13dc082841d1d52) (w 0x3f8219dc5d30022 0x7cc3d2434782a2 0x6640ca82a318b6 0x22e451f81dd032e))))) (q (q (q (q (w 0x2bc056834703c6 0x19040b187a483e7 0x2d4c2d08c5a86c3 0x161c2c88c5a86e3) (w 0xefe0b28db48717 0xfb62ce859718b5 0x18406fc0df0971 0x77420c82d305b2)) (q (w 0x1e940cc81650026 0x2a40f18b99036e 0xffe05783ed018a 0xffc0d583bf03ad) (w 0x2a405781e307da 0x6e448843bf818a 0x25fc203c86b07ff 0x75c5e4834706c2))) (q (q (w 0x6ac4be8c5b12ce 0x3a02204c5650ad2 0x10ae7c48fb905be 0x110e26d89ad01e1) (w 0x19d416e80e30971 0x110c4b3842b12fe 0x17402d886b1222 0x72c1a3836100a2)) (q (w 0x10245cc87a50026 0x2bc05481e3018a 0x15406f44438332 0x18425280f081bf) (w 0xb4c16c82cd01be 0x664009844303ba 0x10245cc81b70f4a 0x31405480af03c6)))) (q (q (q (w 0x244206fc3bf12b2 0x7cc1b0886b0856 0x78c16682cb1596 0x25fc4ac80c50152) (w 0x15945d841f392ce 0x21ac61183fe859b 0x37603f80dd00a6 0x25f406e81f301e1)) (q (w 0x25fc1df8959018a 0x12cc1c5896706e2 0x78c1668c5b094e 0x356206ec0df015e) (w 0x6e443583471566 0x190427d891112fa 0x25fc4b380dd0f4a 0x256406f83710716))) (q (q (w 0x37605480af077e 0x37e1da85a103b5 0x6e44ac819d1a61 0xec41a3891110d6) (w 0x65c45c89a703ae 0x356427d87a4833b 0x21ac0c48ab300fe 0xec40e989110372)) (q (w 0xd8420341d39172 0x25640e981d5068e 0x37c4bf819d07da 0x6dc2b4897d12ce) (w 0x22e406e82a3032e 0x316c06380a9015a 0x37605781e3059a 0x259c4ac8ac31221)))))) (q (q (q (q (q (w 0xfb409d836112fe 0x76c0ea83710716 0x40d480af03c6 0x4843d280bf026a) (w 0x256206fc0a901ba 0xe2c1f689671f12 0x3e242e28966833b 0x6740eb816512b2)) (q (w 0x2bc0f182df01c6 0x4a443581a90362 0x37409087a5017e 0x24441da897f0152) (w 0x2b445c80df0762 0xfd427c916a81c7 0x259c26d84e318b6 0x1dac3db882f1d9e))) (q (q (w 0x279c4ac8ef50ed2 0x75c09d816500a2 0x21ac0d480af03c6 0x2fc09a80010252) (w 0x2a406e81210f4a 0x24441da897f073e 0x2b445c80df0762 0x44b44ac40e381c6)) (q (w 0x38c1c583ed12ce 0xec41da891112fe 0x4d4435800101be 0x2b445c80dd0252) (w 0x4840d940dd815e 0x37e06e81e3032a 0x2f32071c59b1935 0x159c03e419d9816)))) (q (q (q (w 0x6c643d80008353 0x20bec17d1bb1 0x21c6fb41b38a86 0x7ce0a5915c83a7) (w 0xb66196811b22b9 0x45721b0c5950531 0x27d21b8c1330242 0x8ec14f438b8266)) (q (w 0x28843458afa853f 0xc0c14f43bf8af2 0x1a62c38068853f 0x12821f6c15f1571) (w 0x66e35f85950336 0x15343648e1f0a25 0x101e2b38a4287ff 0x57c4f94409825e))) (q (q (w 0x110e7238aa48857 0xc5421784ff17f1 0xaac7378c1722ba 0x5848ae42ab82b6) (w 0x5748ae449982d2 0x12ce7c78000893b 0x118a275c0bd10e9 0x15547b344fd8056)) (q (w 0x147e5c880008a2f 0x14be60e852386c6 0x18742e98fe31dbd 0xda22a5c22d0a7b) (w 0xe44000455d82da 0xca46618e0c8ac7 0x307430e908f07d2 0x16447df8afc8ad7))))) (q (q (q (q (w 0x364420d90d1019a 0x353428687c509f2 0x4d42b488b71266 0x1bc41cb888103ca) (w 0x18742e98009121e 0x307418d8abd1d6e 0x15ac485852f11a6 0x250a066c51f1236)) (q (w 0x2e432e84cd1c1e 0x5a28fc61d0ba6 0x1234706452f8d86 0x174c8438aef07e6) (w 0x16b68ae85878c3a 0x2d4c0ef898d0a8d 0x385402c805d0496 0x2eac2c38b9f22ba))) (q (q (w 0x1b6436f86dd01fe 0x41a430e85d30172 0x92e2d28eb70dea 0x16b62e98b9f0b59) (w 0x254a2dac65b1d1d 0x3322e6c8e90012 0x13fc71f424b8496 0x174c3728d13062a)) (q (w 0x1ffc28f44ff8c3a 0x333c116451f8f2a 0x3fc7068edf056e 0x17641f984988bb3) (w 0x42844ee86f48bbb 0x183c2ee85d91d6e 0x174c30e8613082e 0x31f436c8bea8bfb)))) (q (q (q (w 0x17b474784ff052a 0x3adc07f861d0ba6 0x17fe5bd8f2c89ff 0x16d436b829517d5) (w 0x13fc24485ff1d8a 0x17642ee85fd1f52 0x92c07f861d0ba6 0x38542d644ff819a)) (q (w 0xa5414b8beb14d6 0x18742e985b50bb3 0x3a3a2eec48901fe 0x18742e985dd0bb2) (w 0x3fc0008bc501fe 0x161c11645d99d6e 0x3b7c07f8e0d056e 0xa5c36285ac8bbb))) (q (q (w 0x108422d84650b6a 0xfa430e80ff0ba6 0x184c307825d0bba 0x174c2ee85d90c2a) (w 0xa5c362425d8c3a 0xcc4b844219c7e 0x92c27f825c8b5b 0xe442d6424b819a)) (q (w 0x334790824a84bb 0x92e5858520819b 0x13fe8458b9922b9 0x1802290c735165d) (w 0x158a291cf270a46 0x7943d945b586c6 0x109c1cb88810bb3 0x17742b48c608bbb))))))) (q (q (q (q (q (q (w 0x1ff438786348bbb 0xe5c2ed8d650e62 0x1e43248373099a 0x177448745fd8636) (w 0x24441bf855d0bfa 0x42c1ff455d91a6 0x83c3eb893f101e 0x17fe242901087ff)) (q (w 0x157606685230ab9 0x181672d8d4d22b9 0x10343ec8d0d1015 0x159456d8d91103a) (w 0x1924302854d0ada 0x3cda304c0cd1222 0x1c043898305021e 0x1a1c40982eb0fbe))) (q (q (w 0x114425d806d07ae 0x1054041834913c2 0x1d0c3fd8609007e 0xe241ff883b1102) (w 0x17d4107892d0736 0x1924469891506fe 0xbae31180cd1222 0xf5c6b289b10bc5)) (q (w 0x20c1a484510976 0xc1620a892d1076 0x398428685651b21 0xffe555869f0d42) (w 0xcc410383050c11 0x1bd4631813507fe 0x148c46982eb0002 0x188c06689110c92)))) (q (q (q (w 0x16942ae890b1d22 0x355c3fd8f7a85d7 0x81c3f88bc1127e 0x132426083310ea6) (w 0x1b1c09a8b4b07fe 0x24741b482f118c6 0xbac34486b30d6a 0x234c48a837f0bea)) (q (w 0x2444324816d0a46 0x15744858623019a 0x42a427c8d0885d7 0x4d42b486050a1a) (w 0x243c1b48c63060b 0x148c2ae890b05d6 0x4572175c91b02da 0x2af21ffc45107d6))) (q (q (w 0x2722175c2eb1722 0x6422aec6b50ae6 0xf5c5638be7220e 0x1826485850f1ab2) (w 0x231ac3911495 0x19461c88645983e 0x192431a86090d42 0x234c06689111236)) (q (w 0x18261758bf70a46 0xdfc1c885fd0001 0x217c48588d31222 0xbac5fb890f0c12) (w 0x182648d80cd0a46 0x45fb85dd1215 0x182448d85230722 0x111a175c0cd05d6))))) (q (q (q (q (w 0x4a44924447825e 0xc341ac83068bbb 0xc1c5ac915c860f 0x3341ac8bf705fe) (w 0xc1e019856305d6 0x4572304c3910065 0x1f342d746358c82 0x2cec2ed87470a32)) (q (w 0x254c10784cd00f2 0xe44178897d12c6 0xd6433dc0010cd3 0xd7c56980cd05d6) (w 0x1a2e17583590002 0x1a2c35bc39111d1 0xbac1ac80010a46 0x429186b68d17))) (q (q (w 0x1d1a35fc2eb06b2 0x1b06449870900ca 0x16bc2a684bb2151 0x26c416346c38b56) (w 0x11642d8864b1a0a 0x1b0c2b9857718f2 0x2c0a163c7f70bea 0x1d2c1e19051215a)) (q (w 0xb1c3e9877b0e6a 0x3a4437a86cd0d82 0x45408582f1131e 0x41c8820f021e) (w 0xd64000839112c6 0x1b061c8897c858f 0xb1e1ac8001058e 0x15942b6910d1b3d)))) (q (q (q (w 0x214403190810c0a 0x83c60a9161102a 0xd64000862312fa 0xd0e1a183448d87) (w 0xd6400083910d85 0xc1c0668f11058e 0x1afc34582eb06b2 0xd64000835f15a6)) (q (w 0xd7c56942c785d6 0x1a2e17583590002 0x2d3a35fc39112a5 0x1afc03c8d371262) (w 0x15c46c086be8d87 0x15345338c1b0216 0x4427b8d1d0d86 0x4163868b0d6e))) (q (q (w 0x1b0e29182eb06b2 0x1afa363c0790f59 0x427b8e911252 0x1bd434582c706b2) (w 0x1adc17583070d86 0xbac29183590002 0x2ae42cf86f4858f 0xdcc000468b8d56)) (q (w 0xb1c183868a8d87 0xc6c33d82eb02ce 0x784444467b819a 0x1b261c889628d17) (w 0x1dc0c881ed10a1 0x1a8455b46cf80c6 0x1b3c58d83d70a1e 0x36dc5cb82f10252)))))) (q (q (q (q (q (w 0x1afc107839110ea 0xbac33d8307058e 0xb1c5fb80cd0d82 0x21f233dc5230d6e) (w 0xc344748397151e 0x1b661cb888c8d9f 0xe5c44388830bf9 0x1b9636c8abb0bfb)) (q (w 0xc345fb8a8f1f1e 0x1cc477647018d9e 0x2fdc4a980790bb6 0x1b3c380897d09d6) (w 0x334163867b0002 0x222a066c2eb0a46 0x25c41868397151e 0x148e12e8000858f))) (q (q (w 0x33418382eb058e 0xb1e16385628cf7 0x2efa367c69d1451 0xc1c066867b06b2) (w 0x6141b440cd85d6 0x390a0c2c05514ca 0x14c55a42eb9ffe 0xcd45e9880b05ae)) (q (w 0x39c216bc5d3019a 0x2183c3e30902 0x1c068bb867b9562 0x19ec382c3111aa9) (w 0x20c3dd4719816e 0x83c3ae471b811e 0x138c37a471d8606 0x188c74883490e3f)))) (q (q (q (w 0xfac38f84548e47 0x3a44311872322ba 0x4dc1b4471f8e32 0x266a391cf430a26) (w 0x1ca644c8727872e 0x10348ae87231ffe 0x1bd2396c451082a 0x457420a84530b76)) (q (w 0x1ab4380872d07d6 0x1c6406683351d22 0x5140e3473d8c46 0x42c38e91230ea7) (w 0x1a742e782330a1a 0x339405c861912ca 0x25fc27484a70952 0x23ac17780b7211e))) (q (q (w 0x105422983e307ae 0x1c0439683eb22ba 0x1c6406683350d5a 0x214c4b9873d0c46) (w 0x73c6b2471d8e3e 0xc436b86490b9e 0x114c25d871d09ae 0xf5c1f5915d082a)) (q (w 0x1ab406683350e5a 0x2dc847897f0c46 0xc638c870111d6 0x73e2dd90c31bbd) (w 0x1c8c34e8c2707a5 0x1ab406683350a16 0xac3dd471d8c46 0x1a7430c850f00a6))))) (q (q (q (q (w 0x120427486730952 0x11140e789730e3a 0x188c74888cf087e 0x1c0438c80310e36) (w 0x1a8419883688057 0x6143dd850f0126 0x33419a844b082a 0x188c35680b7119e)) (q (w 0xac38c80310e02 0x2dc2848330830b 0x1ab4380833506d2 0x21c3118c270d3e) (w 0x1c640c283eb0f76 0x1ca20e7c0cd0062 0x73c854843f826a 0xfac3dd808706d2))) (q (q (w 0x1c64018802b030a 0xcd431186ad0e02 0x1e44a1402b819a 0xc64b9802b12aa) (w 0x1c1c7808d711ff5 0x11403f83d2830b 0x36ec286407f8312 0x15cc85841cf816e)) (q (w 0x19ec21f81ce888b 0x10fe0aa8e8a839f 0x19ce2b08bd918e1 0x105e20b859d1c99) (w 0x19243eb89c3168d 0x266c8c986f48cf7 0xe5c5db80308e33 0x19ec1b2879110ee)))) (q (q (q (w 0x15341eb83910002 0x73a018c99b039e 0xc435541cf8e32 0x18944758eb712fe) (w 0x3e5a018c1cf0d4e 0x29746b88d3b046a 0x38dc1c386430f36 0x266c3ca87d3072a)) (q (w 0x1e44f187310e6a 0x2ffc4c9833506fe 0x20e7c955028a 0x1eec17f81211706) (w 0x2dc76f802b09ea 0x2e0a38cc031154a 0x1c6409b80010266 0x3e8238cc031154a))) (q (q (w 0x1c9c44c85690722 0x23aa018c0311336 0x25cc0668701039e 0xac38c89650062) (w 0x73e1b285628057 0x21dc4cd87019b6e 0xae018802b0e33 0x3562018cee30ddd)) (q (w 0x3ffc03e471b85d6 0x11c06b407d801a 0x1c1c4de8721067a 0x3bac6b8872b0e62) (w 0xcd41bf80751ff2 0xfc27f4047899a 0xdfc6b8870703c6 0x3d3206bc98f066a)))))))) (q (q (q (q (q (w 0x18144a944ff94a2 0xfc06b8851008e 0xdfc4c78d710e0e 0x16840184047866a) (w 0x15b402340318cde 0xe7c5a980311b3e 0x334181814509fe 0x35e0f18db2808f)) (q (w 0x367c17a856d10a2 0x6ea27fcb530062 0x15b405a81bd037e 0x78c0638cc8816b) (w 0x2d46cf82f510a2 0x445a984ff076a 0x1ccc0bb806305be 0x11c1e08f4d0ed2))) (q (q (w 0x42c0a28625071a 0xe4444b8115021e 0x11e08980cd0056 0x225c2378b531b3d) (w 0x15dc2b9838f0f36 0x1cec392804d1366 0x263c6b8874d0062 0x99419a837f0bea)) (q (w 0xe7c181833d0c4a 0x26f47a683a1074a 0x3340a281730e56 0xac023838d0722) (w 0x1d5c1d2823e8063 0x11e19a837f068a 0xce419387cf0742 0x44e19a837f0ef2)))) (q (q (q (w 0xb945fe82af0e2d 0x44e419a837f047e 0x1dac39a817711ca 0x11c3e389b90fa6) (w 0x35c20ddc145070e 0x23940dd83a52016 0x1cd44dc81772272 0x11c3e987c70ed6)) (q (w 0x5141c3833506fe 0xc48bb8000837f 0xabe0f9818a847f 0x1864193d0bb08a5) (w 0x167c3c344ff88a2 0x41c88cfa8c4b 0x1806300826506c6 0x457238ec9eb1d69))) (q (q (w 0x4d455d471f82b2 0x1c9e1c887218002 0x1762394c5691575 0x41cb88550ad2) (w 0x2aea2ecc6010722 0xe4400085d9060a 0x8cc56c853c860b 0x19746838615052a)) (q (w 0x1dd44f58ae50da6 0x18742e983350ee2 0xe9c35983c3019a 0xc1430e8ec50056) (w 0x216c06682f110ea 0xe947d543058c02 0xc1443445d9874e 0x1cb63378e66860b))))) (q (w 0xb66400831105b1 0x8e239ec3971ea1 0x89434d869f061e 0xb640aa832d0466) (w 0x1d2c702818b04e6 0x22f44458805024e 0x23741788077072e 0x11cc94712ce)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,1153045213625295005),(2,19949194611137382822494212),(4,75264155698150365819379737),(5,1335320),(6,119860593524869),(8,163),(9,119860593524871),(11,119860593524883),(12,3456759802610970293228846808983953707041439748),(13,3579091736498683846664),(17,436899747497435206),(20,103372566488501108851007558),(21,139654688727166),(24,616563961265769125533633126425),(25,16711950460),(28,887310291930628229),(33,1585320401457242185),(34,5903665252851260727429),(35,7139717697535322614281187126247449),(36,210564999929897),(37,14352044305545041469484),(52,1126023616599310493),(61,38388006895679899986894865),(62,981897979001733253),(63,4279989567306056674019465418129553),(80,7379454324941129851014),(81,900812294652559497),(82,11879645328),(83,15089999660526179139639),(88,6383294111765882896517),(89,9408961000907780808911),(90,923342938582524052),(91,17047003262),(92,9187550532977523703905),(93,2776758597639668821717555888510087047442399385),(94,12147957884),(102,16711999542),(104,131401304367238),(107,990904628500660369),(109,8412715214939754872964),(110,1026907036435193956),(111,1026907036569444452),(113,1148554259388358860),(114,4612140935870990065712),(119,7674638256168252833927),(123,84627611602420354080899078),(125,31133049917346786107006998),(127,127008962437301),(128,1035951624051941576),(130,70126147164347283568476294),(131,100067639189659),(132,4685936921013343674409),(134,168797668150216573936684183444274720972806),(136,572013783833829449),(137,794795288064223734269674356761),(139,9187302793761097171092),(171,6789226075723727536263),(189,1121496923066540180),(190,6789217054780443140229),(191,828761847507263621),(194,6490633536406168440485859173646340),(195,828746454008995975),(205,5172559208745083154613084496306308),(206,14094924830806597419078),(207,1860056472005165118),(212,123708816654469),(215,1842040974185283630),(216,138001058529332),(217,140754199715892),(220,4686035998007800291353),(221,20771337609743961636771302551926808597),(223,20771337622126385266511345559332397077),(224,1004423673719980172),(227,1771072099553237975057),(228,125909182669001),(230,1612345298024521769),(231,136901614051453),(233,905324690909896839),(249,84122774061188),(251,1585335794821308445),(252,1585320401322975249),(253,38388006954235494054682697),(254,14093884498193163231319),(255,180757986115227590320183255062),(256,10921373295134076379174),(257,9187519006130461589670),(258,124804368744580),(265,107604728577300715888910341),(266,10773132750418941878293),(267,115462211051653),(274,828761848849604741),(276,69787005342381147886644391282488107063),(278,810742502202318980),(279,1026915284316102788),(280,1026919682362613892),(284,1563318327233753323760524202162425923841690880939293147153),(287,75264155427950332706742297),(289,463918594066161671),(290,262460819745340580137078677510),(291,1657393388590858281),(292,486442092244631615),(293,3579091739247999762454),(300,5050891988826462662457761843183748),(302,16710893621),(303,819750800968704134),(304,1035927981531660455),(305,1035923583082487942),(307,4686036001307275018281),(308,770029838001851637697752670233),(309,1240298252897607266446453241679848205297475935193129221677609031696393),(310,10367286364749420593160),(311,162730472685604),(312,732948758531360015135107252228),(319,10330505474288394600455),(320,1049438230926401684),(324,77682044239944798824874150),(326,7416311779893550694533),(327,6652877960071084024494451570294788),(328,1013431975908974737),(329,15237402456538739040278),(332,1153061707776245979),(334,1148554809278128309),(335,31133566345106709893292054),(336,1022608598670229528097451335705),(337,102266259734690),(339,402911936794673563889425295793762731180036),(340,1148554809278275729),(341,7933005276387560652953),(342,4706091024657542326584348369027206),(343,6789122479188067008644),(348,1941645),(351,1022569606016082725675769102377),(354,8560194581489681236103),(355,1008907483882692704),(358,120407261946004),(359,62870489056614781230874760),(362,421967749342211455522458759613479662010372),(363,5152348605708966458741217505624232),(364,67706635115474013085794400),(365,77077507502626042832748701),(368,99515802632316),(370,2535563673064448460006931931799569),(373,115462546628741),(382,123159329702032),(383,125357748822163),(386,1121523311009595416),(387,8523391170284894077097),(388,1013428127752880263),(389,927853683961716870),(393,828762948898177174),(396,837769598330101906),(399,15975119085003753037832),(403,591805464519635168421253021831),(411,968389374981496855),(412,1445703312832929799),(413,5152306513329668364034736425074834),(416,8560226112736668483719),(417,58491711198742370810111272034475646996),(418,123323420671528301392224322),(419,1026904837814517860),(420,8560329696077853892743),(425,932334193576419462),(432,1153061707776221399),(438,2693539900480882352136),(440,10537312390),(441,8412530502476195242009),(442,1711436585126035507),(444,981889732597473426),(446,140200014946457),(447,1491011),(448,9408654724793481052317),(453,115462211084421),(469,1720444884026351671),(471,38085074311363111413989420),(472,105015642783906),(473,1148522920622260386),(474,140200551743650),(479,4685909894469454905366),(482,118207298977924),(485,689131017068421244),(486,900789751375331395),(487,887298196832829572),(488,896305396087570564),(489,950348591616016516),(490,756685010740740136),(495,1837510434241421316),(496,1459221259950268420),(499,923348437818286213),(502,14899929235),(506,1026932878649892996),(511,8560194582587783577734),(515,123708817088660),(516,1013422629590573209),(523,15503909071),(527,1035945575865450695),(528,76775312972735181936279725),(529,314470019238983161109105008662),(530,1035945575865442438),(533,1013428127551529107),(534,12101519019901194911749),(535,1040449724912705683),(536,202317522141225),(537,9187518981388497002628),(541,175930383720465),(543,118211594543257),(545,968375087102328966),(546,1540284404982276118),(547,77682081106389356502073497),(556,15053020595190753755202),(558,77077839584555615481380999),(560,4685936895723636596744),(561,932334193106534532),(563,14093884496543895789647),(564,487301963791058882442325576713708761366572),(565,32946955232168386186657838),(566,65894242622850078675615876),(568,828750302903738504),(570,465557791212017642115339499372938180894742),(572,123709756448921),(574,67102135271651103778979985),(579,999917325649092740),(583,4237642542518148006276986089592617838142046249),(584,99515802632216),(587,6937215503692158356499690534133782),(588,118209782145156),(589,2924897),(590,100615448477828),(591,123615321566895229081010180),(592,7933005284632488460420),(593,193520556679197),(601,12282175540),(602,34897343597547565584624555564750278609618363547714),(603,8818584112558756855958),(607,572025879065829446),(629,12147720216),(630,1117003217700716560),(634,15503908999),(638,7637681711578803675270),(639,574474001738184940913291231367),(651,2576175538225075449395465035399212),(655,128457555853060471683358728),(656,238054401056788),(657,16711581792),(658,5192928279894472839715865408880791),(663,8338856175002692501651),(665,487302628465916385529830490323858858819628),(668,124826092304153396034289690),(670,1121523316177600676),(673,140754199945369),(674,70126220951332925597876358),(675,14698111124),(676,136904567095465),(677,75264155698196002196750468),(681,29319661214948087363190792),(685,14765301893),(686,4612172460519632625751),(687,307041169708493860410606764060),(689,1474685),(693,1121523316177838261),(704,2951807851952473317398),(707,136904701681797),(721,1144037465621446861),(724,12987079838376689066057),(726,16711123040),(730,136901614182525),(742,616563963479711719786350911513),(746,15436906723),(748,274854729019061315146927759404),(749,15680187379546696523784),(750,1013411082101039257),(755,70126147051756743531069572),(756,7637744768020833730696),(766,4624884620357944293488385746870297),(767,1076483470271250573),(768,136904701190168),(770,120959769223302),(771,1031425481885515910),(772,16711950389),(775,9408961004756541432034),(786,1148544913002217604),(794,100615851131012),(797,7181353014),(799,1333121018059104264),(800,12282208403),(801,12987985061900783788040),(802,101167016386612),(808,101167016386685),(810,37480722248663321169739820),(812,15906668748),(813,15906472108),(820,68916667825270665991495705),(822,13503584176538181550126),(825,571997215223593967764895236244),(827,77380661294731186580938902),(828,139654017433774),(829,1878069770868981828),(830,1585328098240086065),(833,1914090322020401200),(837,963858841211682844),(839,1022627332297918447693611843624),(842,17248813183),(852,58488567378209363114513462012817031212),(859,11274723368),(860,572013783833567273),(861,1720444882952609847),(862,262470492037476336092465086468),(863,13422362677),(864,15301640245),(865,8412152194057900466201),(866,139654822838458),(867,64987510873690425371467801),(868,14362001461),(869,1121522214988488852),(871,1040456322922389654),(872,12101424440460393652249),(874,77380661366797578859495590),(875,9371990951566763475142),(876,125354795573348),(877,4686036004056188305456),(882,564561110883538136608736550953),(884,479138343962291101425352960164701283926060),(893,1751936540138848260),(894,3481897),(895,1769950938648330244),(896,1144051209583403133),(897,10367462027677024051225),(898,12148048019),(899,1823994134176776196),(900,1842008532686258180),(901,7748447747163028619411),(902,4686022493256701829161),(903,3449161),(904,3449175),(905,3547445),(906,3800308532600855928854),(907,178283314408939000453610389508),(908,1144051209583181848),(909,8412661166796424061076),(910,1860056473280561207),(911,968358042658816132),(912,684629065365618712),(913,66498336552729479853965445),(914,767611684168060962188527058950),(915,83572883955736),(916,1013431422394802200),(918,9445881510652964102334),(919,3449113),(921,3514649),(922,3547417),(923,3318043),(926,88520954716256),(930,3579091728799552012305),(931,1771072098453726347272),(933,3547433),(935,262472305979671133941301526556),(936,1783483730447679532),(937,26296165934661617253031953),(938,1819512527466643500),(939,1842030525603495980),(941,391842307055493139),(943,12618036865012607426579),(944,2548009),(949,3547447),(950,8302034753246343700625),(951,2150098843603716459575852614696964),(957,3547457),(958,3252549),(959,1657393389127729193),(960,3579082721599223398417),(969,846844682422672907173628289049),(970,3481929),(971,1616836251590639624),(972,7785431311701242953865),(973,14942340130748496445506),(974,1878068121400131634),(975,14610298737421724516418),(976,1396149973305188390),(979,900800198816596040),(980,80273342496892),(985,68916889186245737712976029),(986,12654930343813439741990),(987,3514711),(990,125906363785385),(991,69952773394358379929679496254056505366),(992,963850593599782998),(999,3514721),(1000,115154243088435036375621705),(1003,3416421),(1008,38388006882169101574660118),(1010,3449191),(1011,3481959),(1014,307042076661112988414421516332),(1015,1657385142790660173),(1017,1720444885033271343),(1023,3481969),(1024,1008886589873487968),(1027,123324010841229073163264048),(1029,616563963369035775440288284806),(1030,4422080338314117699579800034803847),(1032,1040455772025438319),(1034,1278005),(1036,38387195238940657974698025),(1037,136354073264332),(1041,1860056471401062438),(1050,1544768760739938326),(1054,75264155684704446714396840),(1055,38388006895679900456771609),(1067,4848070369274782622717381442863238),(1068,3800466180030908145686),(1072,548888),(1073,1148541615004549255),(1084,1337599329254555670),(1090,900821092691943571),(1097,15089828501747556081668),(1101,8744801638765309755528),(1103,1044961022799651012),(1106,77075810226508334890238102),(1107,4685968444013859700798),(1108,1720444884831576111),(1109,1153045214430617760),(1112,1042448881696495345230473117718),(1115,125909182554260),(1117,1616862093402497118),(1118,1657393389127671825),(1119,1121500773102297223),(1121,1720444885033345118),(1122,140202162643094),(1123,515039277629059442638784151688),(1124,15053034108739421585474),(1126,1035946125218201747),(1151,1819524075560099884),(1155,4612235513113841639501),(1163,7674566194725924208775),(1167,136902688022697),(1168,12080873597),(1169,4686035996358532849689),(1172,7933045760948068229145),(1175,1121522215256924358),(1178,101167217918085),(1179,886420685468218481171663208511),(1181,136349240836228),(1183,15385147566807594008612),(1184,32644797613767974040444964),(1185,1477234008990973960),(1191,1612356293946564646),(1199,945894395664112099662886658142),(1206,1585335794821341201),(1212,136354543149262),(1217,1612345298024652847),(1224,17614319690372888063741565640026431525),(1230,12618036868861838114889),(1232,2892057),(1235,8191210155471317213326),(1239,279253416688271382),(1241,3468379737509561810964),(1243,1148536116574019782),(1244,3383639),(1245,8560329696078257004680),(1246,3383607),(1247,2287643984011888607240),(1248,2287643992258225815572),(1249,3416445),(1250,3121505),(1251,37783433354953239219109968),(1253,4612235513113774637133),(1254,1071984270166614182),(1256,3579082725450735714312),(1257,1153061708313116883),(1258,170428262178854),(1259,3468379744106631577620),(1261,279245718563242001),(1262,123709756727446),(1265,1261048030589820950),(1266,16846127252),(1268,140202162667673),(1269,3383679),(1270,3137917),(1271,815249400431542409),(1272,38386863152508585411797014),(1273,1013428127551529110),(1275,115462211281029),(1276,138002199650437),(1277,4612235516961729675312),(1278,4612235518062315143248),(1280,38387896273771049448300582),(1282,120960373399705),(1283,7674552683927042113669),(1284,170980568432720),(1285,4686022494356415168604),(1286,210562987049040),(1287,101715093651496),(1288,17114521750),(1290,1148519072331514006),(1292,9445561728131117006888),(1293,1148519072331612310),(1294,1035949974515990728),(1295,8707894651363880632489),(1296,3579091739247999860758),(1298,53332488470545),(1299,136353871487108),(1302,115465033918161135642271766),(1303,986376289861664908),(1304,123709152665801),(1305,122060220735623),(1306,140202162593927),(1307,1720444884831944759),(1308,1017935026518900883),(1310,1333088032106160145),(1315,69826169782320),(1316,197369720045648),(1317,819739254820618292),(1319,136349710721076),(1322,1585335794821341257),(1325,226505905651792),(1326,262470492037476332793191841836),(1327,68623545472857121149529425114755809284),(1328,101167217746067),(1329,12349513875),(1330,896315842521899142),(1331,14765711508),(1335,1004420927826411592),(1336,101167352160404),(1338,1044947826982305928),(1340,118211594494087),(1341,112713432014995),(1344,3383655),(1345,139654688342113),(1346,1720444883154198590),(1347,945851176566060885467527635054),(1348,77077507502626044510847176),(1349,4686036005155095838768),(1350,4686036005155565453360),(1351,101167217918109),(1352,15033172021),(1353,968375087236694163),(1354,572025879065509936),(1355,15237582613719651172374),(1357,101166009729078),(1358,1711437685778587740),(1359,13423050824),(1360,13134545706772720951337),(1361,14942159953224739758086),(1362,14430011540),(1363,1017935026519163058),(1365,112713432014996),(1366,828748653367836820),(1367,1148555359906676919),(1368,17046683701),(1369,905307647808536721),(1372,14899929238),(1373,85772108537880),(1374,1121498015665127448),(1375,3579091732649990471688),(1377,4685909891718528278550),(1378,4685936918815998140441),(1379,115458989695109),(1380,16644276349),(1382,14765432979),(1383,1044961022799585444),(1384,193520556802121),(1385,10200981528),(1387,1121496924677243028),(1389,1711436586065633372),(1390,9187523483888545759384),(1392,1044961022799610052),(1393,8744801638214412869768),(1394,3449129),(1395,8412616118704247308420),(1396,1661854653530554404),(1398,7261734054629727131314445433454662),(1400,8449347462419258081413),(1401,1540300898059345987),(1402,175930383720496),(1403,454893802491338793),(1404,4605276765218004647972415901519345274388545602),(1406,76774980719648480066453646),(1409,1333121018595975206),(1411,1396185707164639270),(1412,1026920778988101686),(1414,1044961022799282309),(1415,13208332681420103868489),(1417,71939646596776408280121521),(1419,31133049903827740552118294),(1421,29319144656560684773179400),(1422,24181209932205710035435528),(1423,3578997151558109806600),(1424,436899746759032880),(1425,1008921229187940551),(1426,193520556818449),(1427,9408839379524223475862),(1428,1026930674592751688),(1429,10330568524684251570193),(1432,101167352160420),(1433,1333088032240345093),(1435,1040433780048076967),(1436,3578997151558109700116),(1437,29319661187924842210730009),(1438,1049454175321366676),(1440,1477234008990990404),(1442,1148555359906676799),(1444,9187550532427432140998),(1445,486442092244631600),(1446,3579082725450735730696),(1447,436899746289336328),(1448,1589814653826416708),(1449,17114554525),(1450,86321931657268),(1451,2951807853050911178769),(1452,136901480063109),(1453,571987392601653286),(1454,2695449),(1455,180871340654600),(1456,3579082725447514112020),(1457,136901480063140),(1458,1044947826981871749),(1459,756683907134595081),(1461,1121500773102297238),(1463,8744801651961127215300),(1464,7305658333200229924999),(1465,279249566853939220),(1466,1657393389127729200),(1467,1950163645703176214),(1468,2951807853050911178760),(1469,14698602646),(1470,436900845800964164),(1471,120958628569236),(1474,136904768413877),(1475,1031448572972048548),(1476,2693440830086247030804),(1477,1855552871975321687),(1478,139654688735456),(1480,12214255669),(1481,92369446740008),(1486,9371909852130196578344),(1487,137454121574547),(1488,801727055402270867),(1489,13208364209364596613161),(1490,136904768397465),(1491,1031445275376517253),(1493,136904768413849),(1495,1071983720074371111),(1497,124258908332187),(1498,14765162565),(1500,120956547833989),(1501,1661854653530554376),(1502,10920801280799883444249),(1504,32644723813277031559643172),(1505,1612349146651058246),(1509,7674638264415596716168),(1512,13208440770560141221961),(1513,1121523316177813670),(1514,8117346603139205333137),(1516,1040455223410835663),(1518,123709756670112),(1519,14430027926),(1520,900799093062967305),(1522,136904567234744),(1527,314470321470415540720478142508),(1531,136904701452472),(1533,4058770141607283261478),(1534,1396163717401862163),(1535,436896997912944662),(1536,4612149944719243771921),(1538,13208364209366677250121),(1539,84628017435285879810891796),(1540,4058770141607484588068),(1545,120960708944025),(1547,828750302635278469),(1549,122060556394658),(1550,136904701681848),(1551,101167217918105),(1552,828761848245624985),(1554,1022608598670675382811293573145),(1555,1044962122310688903),(1556,115461875736729),(1557,905331838540906661),(1558,124806919266468),(1559,1477220814515478536),(1560,118210654806169),(1561,1013430327111630998),(1562,4686036004055449993264),(1563,123160135065756),(1565,3800421130838347137049),(1566,1031425481885761669),(1567,1153061709118161007),(1568,572017632124321840),(1570,1612349146651205670),(1571,8560329696077853819015),(1573,9445881505701738938530),(1574,1657394489109307440),(1575,8043748802220925706402),(1576,828762948696850495),(1577,14647012062339038109700),(1578,8117310574342186369157),(1580,8781650092015966797969),(1583,1720444885033402430),(1584,100066028134454),(1585,12215091254),(1586,126454307201126),(1587,15436316774),(1588,109961632784456),(1590,495449290224156720),(1592,8412697197792869286036),(1593,125355601207437),(1595,13134644785966536564809),(1596,15053020599039849799746),(1597,828761849185116285),(1601,8412697195593711812805),(1603,1540282755445891091),(1604,3023129),(1606,118209647976595),(1607,544758600627463339923745218568),(1608,999917328870793351),(1609,4686035998008270356542),(1610,1585336894333083677),(1611,2150158270771006149771421596925961),(1612,1396149973036507155),(1614,589329584920166268654061821960),(1617,209463475404873),(1618,1148536116574019785),(1619,31133049917338539434254358),(1620,120960373399709),(1621,140202162667718),(1622,4612140922126490279944),(1623,13208332681418425950249),(1624,125908847091913),(1625,7674777890300112208007),(1626,120960373399685),(1627,136354408882380),(1628,1117010919182401686),(1630,1612358492500041798),(1631,9150400304462475493524),(1634,62871559003799854209179781),(1635,8191322747111268819079),(1637,193520556802125),(1638,202317320953929),(1639,14429757573),(1640,13023973324872827199510),(1641,1603350193733673028),(1642,23892623427),(1644,68916889231292180219560093),(1645,120960708944029),(1647,118211393142934),(1648,1044949476249239685),(1649,6383294111765882896529),(1650,127008492937417),(1653,2804229396311583113222),(1654,38387896273771052065546287),(1657,115465624213971494951698470),(1658,7564070381717485133959),(1659,8302016732800453058632),(1660,4685959440113609506864),(1661,1121498020362649624),(1663,122609975935100),(1664,1396220891536703526),(1665,1603340847884836932),(1667,71939646596776408078729384),(1668,1013429776953188487),(1669,120960709066900),(1672,19949194611138482535448580),(1673,108312969494662),(1674,75264155698207547941265545),(1675,1396163716931960851),(1676,9408965513853189996734),(1677,10920927381589449711621),(1679,17114521783),(1680,9187491968584946090036),(1682,1265537886321950728),(1683,1771072098453726330888),(1684,990910128676315293),(1685,125908511432852),(1687,1008926177392558228),(1689,77078245444448234050519202),(1690,1044945627757215825),(1691,3579082721600297181206),(1693,1819512527466668073),(1695,2029358046731439489032),(1696,84122774044796),(1697,1148548762098712766),(1698,968389382095954055),(1699,122060220711062),(1700,108207052178234428816678950),(1701,238045945315336),(1702,14765236371),(1704,2951807851951399550984),(1707,13503584176538181550119),(1708,1026936177184374916),(1709,6789217058628868120709),(1710,29319919473858824393400328),(1714,202317387923497),(1716,122408425186410819356295234),(1718,1337624621243465764),(1719,14429167637),(1720,1819512527802261548),(1721,1711436586065436741),(1722,1031423832416952468),(1725,1130504673687797908),(1726,1771072099553237975048),(1727,628943060570866151695617171481),(1729,116010826244244),(1730,127008023134343),(1732,70125962606845551457730696),(1734,77682892794679637919211686),(1735,1661881595122647120),(1737,118210990350469),(1739,27649359920),(1740,140202431144134),(1741,1711436585126035547),(1742,118211594543305),(1743,119860593524860),(1745,13154820243),(1746,3800308532600855928840),(1747,9445881521098660233422),(1749,139654822863034),(1750,14056914439506230026281),(1751,8523395679379461947524),(1752,1720444885033402462),(1753,8117490718327281189009),(1755,139654688669880),(1756,6493974569610130817159),(1757,116010624778388),(1758,1612345298226176079),(1761,120960977502356),(1763,905324690909896837),(1764,4686036004056188289104),(1766,140204444491960),(1767,828750302635278483),(1768,7416419879479216906373),(1769,756688860172288040),(1771,828761847977156756),(1776,1148518522240155798),(1777,756658069953642525),(1778,1144014372185038888),(1779,140204377366732),(1780,7932928714642126086279),(1781,7342560826347343609896),(1784,59380138213393),(1785,8486470663288422318214),(1786,4665484109443757495728421985124487),(1788,101165338599559),(1790,1720444883556876350),(1791,495449291499372592),(1792,7932928701997742358663),(1793,1049447026616762533),(1794,828750302635262087),(1795,33249260505570787199418406),(1796,4686036000207159296048),(1797,1148544363783618662),(1798,1121526065091354820),(1800,450660955346235410771977764998),(1801,828746454143139973),(1803,6004048859930054122425796314603556),(1804,1121527164602982497),(1808,210563859578960),(1809,14765711556),(1810,125908847050953),(1815,118210789040263),(1816,1603340847884836900),(1817,3579091739248268337174),(1818,436899747497435158),(1819,563003285842878486),(1820,9482775003198496850098),(1821,12617964804669589348377),(1822,828762947891413139),(1823,1126026915805282482),(1824,70126147096801536703266948),(1825,14765670533),(1827,887310293809660038),(1828,1148555359436914863),(1829,125907571515539),(1830,14899929286),(1831,12655038445049581330454),(1833,123709488177287),(1835,9445881505701805949078),(1837,120959769223301),(1838,1148519072331612326),(1839,10268876925),(1840,9408884439714182586569),(1841,8301967182757513920662),(1842,17114521753),(1845,71335183677961894102368397),(1846,1008890439305035872),(1850,936859236700397701),(1851,125908175888532),(1852,8560329699926145007752),(1853,828750302635261975),(1859,118211594215559),(1861,118211594543254),(1862,6789090951233842315273),(1864,140754200355017),(1865,14094540948),(1866,1396185707164614678),(1869,1121496924677243037),(1870,4686036005155297280092),(1872,1720444885033271351),(1873,15101255833),(1874,10367398970685036765209),(1875,981897982155882520),(1876,76775349875234927529214087),(1877,99516138307731),(1878,1544801748974714930),(1880,122060220784775),(1882,1720444884832075831),(1883,140754200355045),(1884,981897982156013608),(1885,15237433991081979469849),(1886,7637857358011517993096),(1888,828761849185116293),(1890,140204444549345),(1891,14899929223),(1893,1040453574143393927),(1894,4686022490508124471376),(1897,8560329705975069728903),(1898,6789090952341408063624),(1901,122060220211335),(1902,215426352508498191853126230041),(1903,1121523316177797284),(1906,140204444491933),(1908,1616862088905768998),(1909,1261048029516054545),(1910,10331005444226245926920),(1912,14093884498192760496183),(1913,140754199961781),(1916,125908846977172),(1917,1031445274437263513),(1919,125907571474579),(1921,1013430876330598560),(1925,100617462030469),(1926,1261030437329993745),(1927,127008694264015),(1929,950360688592978068),(1932,1026932878649892999),(1934,124809335308436),(1936,136904567087273),(1941,1657385142522028080),(1942,1008926177124515936),(1943,1121527164602982598),(1944,12101501009351378804804),(1950,1031446924644434117),(1951,1031424932129742981),(1952,828761848916811924),(1953,120959769190533),(1954,633902378285772162791825047709),(1955,1153061707239112815),(1956,77078171576397250046582941),(1960,88520954478620),(1962,101167217770649),(1963,1071984270166999175),(1964,1026941675414061256),(1965,262474119257666047147497807878),(1966,88520953921552),(1969,1720444885033345086),(1970,4686036001307274756144),(1972,37782953658532082238308398),(1973,272377941692741541310297989142),(1974,756693258352263196),(1975,968375085693083795),(1976,38387195256937462955900969),(1978,12101528030949210136644),(1979,15237433991081509568537),(1980,6494042131851214160008),(1981,1657393389731881008),(1982,9445881521098123239623),(1985,819750800968704151),(1986,1013431975908999325),(1988,4685909891718528237593),(1989,4685909891719534927894),(1990,100617461989529),(1993,2150158270771006118244577152786476),(1994,224857241853998),(1996,309517049676330112222436474926),(1997,37782842978067640652152878),(1998,1121495824024707225),(1999,1657381293090275375),(2006,1035941177416278183),(2007,33551491928950896100589612),(2008,140754199961753),(2010,1616862093603823717),(2011,572013784035156041),(2012,4685968444013389733913),(2013,1720444884831682607),(2014,1035886744006369328),(2015,70126220951332925597876375),(2017,16644276277),(2020,136351724003460),(2021,9371990951566763212966),(2023,495449291633590320),(2025,136349710737540),(2026,1117016417277452433),(2027,13614192578987347722262),(2028,1261055728110739476),(2029,77380403053827703516528797),(2030,84122774044726),(2034,2150175607069896720337864199553028),(2035,3023169),(2037,37782658546666145734770756),(2038,262474421489161483201370275844),(2039,31133418946813199999688726),(2040,463924093772226582),(2041,1612345298024587311),(2044,328796859336409105),(2046,140204511453359),(2047,121509860581509),(2048,328801257382903825),(2049,1148554259522642124),(2050,70126220825223339737153670),(2052,70126184003803232857030790),(2054,13208440770560342548553),(2057,8458220419856175396940076362293349),(2058,60150848751903525773131908),(2059,100615448461436),(2061,193520556802065),(2066,1657385142521823249),(2068,7637857366808617689224),(2070,202317388062737),(2071,60479649857553),(2073,628943061603883831368224251945),(2074,9187527987482803634230),(2076,1914090321282146352),(2077,837764099563708551),(2078,2576140874392338483305826174320684),(2079,1117003218775326857),(2080,120410617389204),(2082,810742502202318983),(2083,71335183677961894102442152),(2084,1585320401457242129),(2086,32038969428721473016610820),(2088,1261055727171215367),(2090,3984960646213588557860),(2091,572004986734059568),(2092,1819630178432172085),(2093,3578997139463481761797),(2100,1148554809681158351),(2101,77379554490089513927573649),(2102,1819524075560353845),(2103,77681785886426581232156808),(2106,224857241894961),(2107,1148554806526181472),(2108,124809201172684),(2109,109961632350261),(2110,423386195406520339),(2114,7748321630426986422324),(2115,1044961022799741061),(2117,990879889489010821),(2118,8191286718314249896081),(2119,127008962584740),(2120,1117002668414541833),(2121,76775312959219435050483878),(2123,222108462727197),(2124,1026935627428962436),(2125,70126147164370926223081672),(2126,175926021578769),(2128,125908712800453),(2129,68916889267324277317238932),(2131,7674732831760427630725),(2132,9187519001181518635156),(2135,564563529583925776382690467982),(2137,136349710721077),(2138,11275468849),(2139,1008890439305175136),(2140,7674566190327542120583),(2141,1076480171736342663),(2142,123155772080181),(2145,14765744324),(2147,108202661339699891323461673),(2148,8301967182757513871510),(2150,3800421130838347161625),(2151,3800421132487614603289),(2152,1040455772629491847),(2154,8377269068685465818510895134269462),(2155,9445746397716005118153),(2156,74960779977655086718722073),(2159,12618036865012607639574),(2160,8781650092566125265031),(2162,1012738318503066872746860396548),(2163,1585320400316342301),(2165,8117472705028484702356),(2166,815235105437220888),(2169,120959433679001),(2171,1062975420302393508),(2173,6789122479188066500624),(2174,123323420585954960468361245),(2175,1720444883556851799),(2176,21475287087),(2177,1819630178432114717),(2178,792313664997628419433094897693),(2181,446468079699696563647250176208109058965570),(2182,8560329695528098078856),(2183,32039854985043497655377966),(2184,7140200494150643926110192521371677),(2185,15089733919008555704326),(2188,65894242622850079749456006),(2189,99135717629532080812924953),(2191,693278460969210140873755639814),(2192,1044949476249731207),(2193,1143996227424518168),(2195,8781663603365007376519),(2200,1059708713483270558811305730077),(2201,136901480063124),(2203,876597),(2204,153933305790469),(2208,314474552821487180410968883246),(2212,13758783636),(2213,1010196854899879905402200621122),(2214,122060220711091),(2218,68916667739741308687400985),(2222,9798992004),(2224,184667377609375752),(2226,123709488013469),(2228,1819522976048472119),(2230,1657384043010138129),(2233,63475837468670134038831197),(2234,1126024165750923445),(2235,136904701288617),(2237,9187509997280530301097),(2241,1540298698364862486),(2244,981897982155833478),(2245,1013429776953229513),(2248,139648446742653),(2250,8597128604233911148692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739529 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21146ad8df905b1 0x381440042398472 0x222c093822514c2 0x411c83b5072e) (w 0x356c21941278722 0x30745fb81268473 0x49e2d6873d0b5a 0x2c09383650a45)) (q (w 0xc12093c601060a 0x36ba093c1270e02 0x16b216cc6a11d82 0x129436a4127824e) (w 0x1c7c6d745238cde 0x2e9422385428dab 0x49c12e800106ca 0x2093c00b060a))) (q (q (w 0x2e9405d43058886 0x2ee1f485d30c46 0xa5c18c4443a0d2 0x2e9432b9044888f) (w 0x383476f8ae1055a 0xcd42e9861d20d2 0x53c6d742ad819a 0x1b5636e85870daa)) (q (w 0x962380c15519bd 0x143212cc45d08be 0x13dc2a6855921da 0xda460e455990ce) (w 0x180406683350636 0x195c5a98ea68e3f 0x19c41c082270bda 0x27ac778802b0cde)))) (q (q (q (w 0x3cac1cb87f910aa 0x219c066800b10ca 0x174c300885b05e2 0x49c70c865d0c3a) (w 0x42b5871f0002 0x1bd474846578e3e 0x2f0238fc1270b4a 0x173c1198331040e)) (q (w 0x398433786190d3e 0x13e4820473d881a 0x1d3439e8ea68e9b 0x192417881351556) (w 0x21ac38f83910002 0x2aec311860110b6 0x183c337871a8e3f 0xd123acc69f0d42))) (q (q (w 0xcd41bf83c3014e 0x1dec3e7838705e2 0x13346b288051006 0x21ac324871f10ca) (w 0x216c43781270cae 0x29e4338601019a 0x45721a2c1e7122d 0xacc823465781be)) (q (w 0x25c5d280f3059e 0x174c30e8e1910ae 0x49c30080cd066a 0x281c063807c859f) (w 0x223409486570e9a 0x2e942b14657872e 0xd1416786568e3f 0x39aa167c0a703ce))))) (q (q (q (q (w 0x18742e98ba50572 0x1b6232bc601068b 0x29c167865701ba 0xe447ce800081bb) (w 0x18046398397111a 0xb3e0538601068a 0x311a1a2c44708b9 0x1c7c0534447984e)) (q (w 0x24c67046578c3a 0x215c307475d8c46 0x45a23b1c0cd066a 0x15542bb87658f36) (w 0x31b46ff8fcf0a9e 0x6f23b4c33506fe 0x17623c1c1250a9a 0x2d3c512838707f2))) (q (q (w 0x1da43c183f9872a 0x1dc1cb888d03c2 0x17d4269875d1292 0xbbc4bb82cf014e) (w 0x37432b88df108e 0xb3e09380cd0c02 0x133c3b4807707f1 0x188c38f43f985de)) (q (w 0x14c40887688bb3 0x62434e915d00aa 0x1534094850d1a9a 0x25241cb888d12ee) (w 0x7841fc8127019a 0x25242678397111a 0xbbc16783470bb2 0x195c46f8977108e)))) (q (q (q (w 0x180406685f501ba 0xbf206ec0a7024e 0x49c2d280d30bb2 0x8e61b28238859f) (w 0x217ec6b113f5 0x211c0f383910472 0x8e606e80a7059e 0x386425480bb2135)) (q (w 0x37411c85d30c3a 0x29c09385a50c02 0x18745d280a68177 0x2ee2b180bb12b2) (w 0x1a2a06ecba50001 0x5fc0c88239872e 0x41b28433025e 0x4212167c0a70722))) (q (q (w 0x22441fc8c7b0d42 0x78400088871eba 0xe440008dd7072e 0xb3c09380cd0bea) (w 0xaba167c0a717ee 0xabe0f38df91ab6 0x2ee441b854d1be1 0x38140a583d50116)) (q (w 0xe5c7b681910316 0x49c30082cf0c92 0x2045c0a70176 0x397c04540bb825e) (w 0x22e05381cf014e 0x187419d85870c49 0x2c30080cd066a 0x32ac37a40a78116)))))) (q (q (q (q (q (w 0x20f42088e910d3a 0x169430080cd066a 0x19ea097c08b024e 0x13dc28787fb07ae) (w 0x73e6b28559026a 0x1bd44f4859f05b1 0x49c2d283650a86 0x158c04581550016)) (q (w 0x19240e78aba859f 0x2aea0e7c4cd0a2a 0x73c43580a7191a 0x4bc43281270116) (w 0x158c30082cf10b6 0xcd4367883c8117 0x22c4be40a7819a 0x386436a8eb6825f))) (q (q (w 0x73e0058127025e 0x152c1f7800f0689 0x110c2c382ad0ec6 0x18040668335174a) (w 0x49c70c861d0ba6 0x21d404581cf12fa 0x1bd475b41cf8116 0x49c2d281cf025e)) (q (w 0x356427d83ca825f 0x4ec42880450312 0x254c2bc8ac30e8a 0x15dc2b9910e808b) (w 0x214458d874507b2 0xdfc0c4807f00c6 0xbc4107898f066a 0xe3c44b81e115ee)))) (q (q (q (w 0xe7c41a849680ff 0x16847fe86ef1f06 0x350403e845b0cde 0x1a6427d807f0276) (w 0x23a41c78897066a 0x1a9430c407f8606 0x429c70884a50a46 0x2c6c03b8851018e)) (q (w 0x2b1c1eb80350322 0x143c33785a1000e 0xac03f871b1ab2 0x258c3a681e1008a) (w 0x254c2eb800b066a 0x225c09482f1041e 0x23a405e8001071e 0x334300808b025e))) (q (q (w 0x10fc38d4045824e 0x225c09485d709ee 0x4bc05e8001071e 0x2642022c0450116) (w 0x1a2434385df0992 0x2a1451b86bb08d6 0x19944f587d70ffe 0x1dcc3bb86390cce)) (q (w 0xdfc1e18c410ee2 0x1fe1d382f1066a 0x116045804510e9 0x8cc1eb8d6d1605) (w 0x1a742e786190a1e 0x367c730840d0cde 0x225c094874d1556 0x410786f5071e))))) (q (q (q (q (w 0x3a4443a88e9017a 0x22c09385a50c02 0x1160228623025e 0x76a045ccd10cf9) (w 0xe02093c0c5077a 0x654093c12719c6 0xe54023411f823e 0x5ca0e7c387025f)) (q (w 0x26e43ff839704d6 0x1f343b587350e96 0x1cc0e787d30f8e 0x73e0a2833506fe) (w 0x9ae31182d71e5d 0x4502156cd1b0edd 0x163467242cf846a 0x45745ee801285af))) (q (q (w 0x16cc2db85b9159a 0x26ba16cc9f71462 0x2bf219dc3a7216a 0x96c02b84530b82) (w 0x96e20a805b00a6 0x10ec1a2c3971065 0x138c75a882f0ef6 0x1c7439543478d66)) (q (w 0xbc454643cb8d66 0x51446d8959074e 0x114c03183cb02e2 0x96c30c865d068e) (w 0x1584286810b026a 0x15ac19a84150026 0x45dc16b82d91462 0x3a440198ec50056)))) (q (q (q (w 0x33402280010c46 0x2b342b0801684b7 0x27dc518825b22ba 0x2a7436c425b8002) (w 0x97a16cc8271386 0x32630c84b90192 0xb6635982d91d69 0x16cc2b480c90cba)) (q (w 0x457404e8acd0a9a 0x1140b680cd066a 0x15ac0198e9122ee 0x135c2298ec50056) (w 0x12da04ec40d0c46 0x2222064c3350b7e 0x5c40a28347872e 0x324286810b026a))) (q (q (w 0x14c30c865d0796 0x114c031809d00a2 0x27dc12d84d7081a 0xac0198e91008a) (w 0xb5c06686231d8a 0x4dc1e9409d8002 0x1a7431184472152 0x342488c425b89f6)) (q (w 0x3216bc4dd09ae 0xf4c4058567081a 0x13ec16b844704b6 0x4404e869d09f2) (w 0x48bb80cd066a 0x3440ee409d8c46 0x7d430786df0dba 0x1f40068b650dea))))))) (q (q (q (q (q (q (w 0xf4c405816b081a 0x1140b680cd066a 0x1a743118e9122ee 0x141427d84f709f2) (w 0x309c228407d8022 0x3423640d1882a 0xf2e1cb888a84b7 0x34403e43d98b5a)) (q (w 0x1f6311869d0a06 0x346287801114c9 0x20da1fcc01107a1 0xb7c06a80f105e2) (w 0x1dc43e383c30b62 0x70c0e88293193a 0x3e2c01586ef073e 0x455409d8045019a))) (q (q (w 0xf64022862322ee 0x14fc2a0860b1d56 0x5c51c85650a76 0x10e421e83f90622) (w 0x105406883e307d2 0x15341fb840d0822 0xf62068c07d13ee 0x192439e40d58aca)) (q (w 0x3a4434a802b05e2 0x45dc46e86230246 0x368c1f489670b5a 0x368c1f180d5002e) (w 0x514053895683a3 0x57c053440d8276 0x45dc022837311b6 0xefa219cda307d2)))) (q (q (q (w 0x3e0c30c43bf874e 0x10e633785a11c92 0xf0a21ecb9311d1 0xe5c44882f10226) (w 0x1d1c00e876e8227 0xbc41c289af16e6 0x10f4089898f112e 0x1c141038c2b054a)) (q (w 0x51407a833506fe 0x263c1cb8890803b 0x19413690508227 0xcd41bf876f0e0e) (w 0x1f4c63c85b080cb 0x1d5c03291390e6a 0x30ac15281131ae2 0xf0421e8705040e))) (q (q (w 0x159400e83a50742 0xac21c80170a62 0x1534311837f077e 0x1a5c6d183e301ea) (w 0x5148bb800f1016 0x760668335008a 0x30aa032c2a11715 0x186412f8705052a)) (q (w 0x5c032802b0cde 0x10cc00e870b0a8e 0x368c09183e303a2 0x1140668335001e) (w 0x1f42a6862322ee 0x2ddc3e9401d81a2 0x12ec25385b10dde 0x1864119805308a6))))) (q (q (q (q (w 0x746730866f0d2e 0x114c19f84bb1411 0x1bbc1198053073e 0x282419e425f8c32) (w 0x38e422383010976 0x3622136c2330c1a 0x1cd40bb806316e2 0x13c0eb42a18fa6)) (q (w 0x12ec1a4845303ea 0x97c13682a10b62 0x159429d853f0a82 0x7440b68e930026) (w 0x1140a280650056 0x3343118e910a9a 0x120404184e884db 0x73a150c44b08a2))) (q (q (w 0xe740df41cf8226 0x6fe0e788e310fa 0x5dc0df843111d1 0x1f3439a87ff02e6) (w 0x197425d85b10fa6 0x14fc028825f08a6 0x4c13685650a76 0x74415083e30a12)) (q (w 0x514032802b22ba 0x45dc02280cd0bea 0x1f44fb854d084e 0x27400e862301a2) (w 0x3a1c6c640658002 0x45742b5837311b6 0x188c7489177008a 0xc9c73c41bf93ee)))) (q (q (q (w 0x3a1c028853b0c32 0x236c1ea80a719ca 0x1140df826b06e6 0x19431189f722ee) (w 0x27400e80d100fa 0x2d1401540658002 0x51419d81bf935e 0x18644ab86970466)) (q (w 0x12a467282f10c26 0x120400984a709b2 0x23743118045019a 0x7460fa84b6839f) (w 0xf8c02982890025 0x188c0e7844b08a6 0x74032880101aa 0x45dc03e89f701a2))) (q (q (w 0x7604e80011d22 0xf62032c3970b59 0x1f627c850d026a 0x346022840d0199) (w 0x356028805b09fd 0x4d4009834903a1 0x142c28683e32176 0xcd430b86190d3a)) (q (w 0x354022816d019a 0x6fa06ac62300fa 0x184c19d82f10d2e 0x4c85d84a7221a) (w 0x14c2298a7508a2 0x188c06680d50466 0x1f48bb80d111ba 0x200434e89f680fb)))))) (q (q (q (q (q (w 0x33419a807d1016 0x1c8a03ecacd22ee 0x105403e40d187d6 0x1ab40688acd1002) (w 0x33419a91770c46 0xcd41bf911080fb 0x225c3bf888c81ab 0x15dc2b9811301aa)) (q (w 0x1ffc3bc87d30b5e 0x5cc39887330e6a 0x3340a2810b026a 0x42ec30940d5808a) (w 0x1434289869d09f2 0x11406a8372837f 0x1f4c6f185b081ab 0x1140668fd90e6a))) (q (q (w 0x236c27b8a78839f 0x423c06a887d039e 0x6fc0858329026a 0x188c35691770976) (w 0x236c26981ce81ab 0x7720e7c83710fa 0x3ee401586dd0dbe 0x11406681cf06e6)) (q (w 0x18640fa865d22ee 0x14c0858135014e 0x114c8548051009e 0x5b406a892f0692) (w 0x188c7489177008a 0x814405405380fa 0x1ab40688acd00a6 0x33419a91770c46)))) (q (q (q (w 0x14c20a83f880a7 0x27400e8acd01a2 0x33419a86230d5a 0x255a00ec00122ee) (w 0x14e46e89471dba 0x5142bc8e4f0a39 0x156c6dd407d86e6 0x2768ae8cb5026e)) (q (w 0x15e44eb40a7959a 0x4d41ec9155028a 0x3341fa85130216 0x29c0039177008a) (w 0x34627b84ef0c3a 0x16b40ff82cf1245 0x255c1d3814505e2 0xdfc4b588dd128e))) (q (q (w 0x35602280cd066a 0x37945ce814513e1 0x11bc06a807d11b6 0xcd427784f701a2) (w 0xac30e9177008a 0x168c0ef407d819a 0x186c743805b00ae 0xa6c5d9837b0cf2)) (q (w 0x1a8c22d845f0d8a 0x3564285832507ea 0x1874053800700fa 0x5b4372407d8d56) (w 0x16020e7cb9301a3 0x23a40e8c953099a 0x5148aa41f5839e 0x1b8c30d41f583ea))))) (q (q (q (q (w 0xf620ffce4d1d0e 0xf5c35181ff03ea 0x35642858325026a 0x1c8bb8045019a) (w 0x1f4355861d014e 0x21140f187b283eb 0x4d428983d7195a 0x1e42d683971116)) (q (w 0x11446e894712ce 0x1baa0ffc61d22ee 0xcc470180b50382 0x4d428983f50916) (w 0x1e42ed40b5800e 0x5cc4be89530e62 0x7061b98145039e 0x144c1eb80d103a1))) (q (q (w 0xdcc0e081450216 0x7fc05a80d1887a 0x1f40fa86990d42 0x29c8bb8045019a) (w 0x344066407d8c3a 0x187405ad177008a 0x2b9c068c13507b2 0x29c003807d0d4a)) (q (w 0x3446ac407d8c3a 0x29c003807d0d3a 0x8cc6be407d8c3a 0x4d46ac869d0c2e) (w 0x1c17883971116 0x5142d6894700f2 0x11406688dd12ae 0x34603e80a722ee)))) (q (q (q (w 0x2ffc71b8f9305c9 0x23644748837070e 0x51419a837f11c6 0x73e37e82008383) (w 0x7045f081770e62 0x8bc15882a501da 0x11bc11980570662 0xfd42458617184e)) (q (w 0x144c0df86a10d3a 0x51405a81351ab2 0x5b406680d122aa 0x29c0039177008a) (w 0x34605384f500fa 0x14341928e390de9 0x6fe2e986ad0d4e 0x74628983291dbd))) (q (q (w 0x7441f7845d0de9 0x174c79781bf0d42 0x1f435686a701a2 0x42840e8407d814e) (w 0x2f840e040d1983a 0xac415280ed02ee 0x1640a28331045e 0x122c23f846f00aa)) (q (w 0x1c35085070026 0x455471d87b90e6a 0x13e406883d700a6 0xfdc053841d0836) (w 0x3348bb84ef00fa 0x1c0c6034053808a 0x2d446e894712ae 0x14c289810b026a)))))))) (q (q (q (q (q (q (q (w 0x33427784f901a2 0x106c1fb9177008a 0x14e053807d083a 0x251c4ab8ea5180d) (w 0x11406680b511ba 0x1f420e83f722ee 0x42c28583d7014e 0x2d6029850d026a)) (q (w 0x174c30e81bf0c29 0x1f402f8053016a 0xca429e4053814e 0x80c27c82950a1a) (w 0x41420d805f2142 0x7440088acd0ba6 0x14f203ec61d183a 0x143419483250842))) (q (q (w 0x51419d40a7983a 0x79440680b5868e 0x1a842838d7505f6 0x12a411985c5014e) (w 0x2f4c754846521a2 0xac03e86d71e5e 0x3b4c6138ec50b5a 0x41460e81d107de)) (q (w 0x11406685d30c3a 0x448bb85a5159a 0x8bc198407d80a6 0x1b5c02f8fcb052a) (w 0x11fc00180070d4a 0x1a8434e83f508b6 0x1f409a8d590a26 0xe003805322ee)))) (q (q (q (w 0x13d42b88923068d 0x1142d680cd0b86 0x400e80530b4a 0xe1c156405f8056) (w 0x22341ca82f1177a 0xdfc443889110fa 0x1d2c64c8397066a 0x29e1d3882f0ed6)) (q (w 0x16b42b880d19d42 0x33401585a5008a 0x2a3432e8c9c81db 0x2234444807905e2) (w 0xe9c1cb888710fa 0x17c35280ed01b6 0x16b403e8011019a 0x14c2d29177008a))) (q (q (w 0x7400180070056 0x5144ed405f8002 0x21f4444883301db 0x6fe1d384e1072e) (w 0x424c26d82330169 0x1a740df801321a2 0x36c1eb850b2186 0xac0538ea10ae2)) (q (w 0x3342d280450b5a 0x19205ac011000e 0x2d7436840658b4a 0x221c43e8889180e) (w 0x15c406d84bb00ca 0x16b401580a71d42 0x1c06685a5008a 0x144c08580b50022))))) (q (q (q (q (w 0x1c001805f2132 0x74029917700fa 0x4566809d0002 0x116c0598f588007) (w 0x312a02fc07d00a6 0x121424180a50576 0x4c194867109c2 0x142c861851313a6)) (q (w 0x448bb85c32132 0x457402f86f100fa 0x14c2c98053159a 0x144c0d48c8280cb) (w 0x19465a813709f2 0x1f4029800300be 0x3c4a001c001003a 0x17e65a81370ab6))) (q (q (w 0x12e43b384db039d 0x186c1198057067e 0x248c36985710cba 0x1acc0b683a7014e) (w 0x4502032c1450836 0x4c448866708de 0x248c03283970da6 0xcd41bf83a7014e)) (q (w 0x10f404ec3470d66 0x2d634e84f909ee 0x15f42bf88912079 0x248c1cb83870da6) (w 0xa941a383a7014e 0xdfc04e8c2d1c06 0x2d46c286b3066a 0xac3568ae7026a)))) (q (q (q (w 0x45dc6e685a50b5a 0x117c23780cd008a 0x2d4285843d07ea 0x17c8ae8ae7026a) (w 0xc6e685ad0056 0x2b3402985a500fa 0x48bb8045019a 0x14248ca4003803a)) (q (w 0x180c87040538a06 0xd1c009841b00ca 0x33409b848722ba 0x16942d68011008a) (w 0x1946c1850e80cb 0x159c2b086a500a6 0x10f417f85b30b76 0x45dc2b486f10056))) (q (q (w 0x3ac800883280cb 0xe5c54f83f70962 0x27412d85450142 0x13dc282833118e6) (w 0x5b419a86a10d3a 0x1f62b485670ac2 0x106c16c865d21c1 0x33409b915d0026)) (q (w 0xcf43b08200813b 0x12c411980e90143 0x1a7c80289cd1626 0x5ac19880c90602) (w 0xec0178035028a 0x143c6388347000e 0x1f404e86731ab2 0x15340b680650d5a)))))) (q (q (q (q (q (w 0x16fc2dd85670ac2 0xac21e82ff0b66 0x15a42d285ad0de2 0x33419a804522ee) (w 0x273411980a0805f 0x42bc35283310602 0x5b40668e471a26 0x6848644065808a)) (q (w 0x341c30a829b05a6 0x1a8434e89350d4a 0xcd425880650a1e 0xbfc8ae800d22ee) (w 0x1960668045028a 0x1a7449a86a50c25 0x4014198407d8d42 0x143c7238d130d4a))) (q (q (w 0x5ac064806500fa 0x16fc2dd816d068e 0x15a42d285ad087a 0x33419a804522ee) (w 0x4574006802f0216 0x1962b0856705fe 0x32203ec4f70ce5 0x1a9434e8f571f7e)) (q (w 0x4c5738d590836 0x42c03e8065000e 0x45dc0668335005e 0x36aa017c5670ac2) (w 0xc446838e3f0536 0x33419a915d10ae 0x12da032c61d0ba6 0x1947ab841b1f7e)))) (q (q (q (w 0x2b8428190a117b2 0xbc2e9861d0b0e 0x33419a86f10b7e 0xbe2b3856122ee) (w 0x197433782d90055 0x3adc2d285ad019a 0x2564076884680cb 0xe9c1788e0900fb)) (q (w 0x449c04ec4bb09b6 0x114066802b087a 0x19475b85a50b5a 0x16c0eb40a18836) (w 0xde42de85230956 0x284431872d21c2 0x16e2a680650836 0x28659e869b0661))) (q (q (w 0x19435380b30dce 0x3adc17f915d026e 0x1ffc247888880cb 0x1ddc1cb87d71386) (w 0x1f431c8af50ee6 0xe9c16c80d105e2 0x172c0f5833506fe 0x194015843d013a)) (q (w 0x16b48bb8045019a 0x16c2c88eb70b4a 0x159c2b091770a9a 0xbc75b82ff0ad2) (w 0x196009918880b7 0xbfc0328f0f00b5 0x159c2b0802f1d6e 0x16e8aa8956805f))))) (q (q (q (q (w 0x34da03ec39720ed 0x254a04ec373028a 0x251c4a488d90bfa 0x33404e83d8814f) (w 0x153421e8045014e 0xf6204ed177005e 0x31a42e640a7805e 0x45dc05380450012)) (q (w 0xc8bb843d013a 0x143a004c001003a 0x1a741988d590076 0x1bd483490a08077) (w 0x174c30e8eb715c2 0x19bc01d860e813b 0x4d435386f50eb2 0xec35280528077))) (q (q (w 0x15b404e82ff00ca 0x2a3a029c02f0aca 0x1a94029850f0d42 0x27417f80650076) (w 0xbc09a85650ada 0x1b9c4e980a080a7 0x14c337803b0b42 0x4d404e82ff00ca)) (q (w 0xee01785650ada 0xbc432484c71869 0x251c4b385ad01aa 0x5141df405391ba) (w 0x29e4e28a9c8143 0x33402d80a100a5 0xec0158417008a 0x15b404e82ff00ca)))) (q (q (q (w 0x153401780090aca 0x7400091770006 0x2600b80648007 0xc2c0da80a909cd) (w 0x1994453401d800e 0x1cd43e9812e8057 0x153c35a89c6805f 0x4d4000403b8ae6)) (q (w 0x16e009825a80a7 0x1962b985511c65 0x5ca04ec34712c5 0xa050c72b034a) (w 0xfa48bd40b3871e 0x33419a83690ba6 0x5b460e80030636 0x226c70640b5808a))) (q (q (w 0xda468a80b507ca 0x1140b680cd066a 0x307431180030636 0x32618b852e816b) (w 0x2740a285791365 0x38406c81d681a3 0x362408381030576 0x9e459b8e3908a6)) (q (w 0x151436e827704f6 0xcd45a486170dae 0x1ab406680030636 0x14040078e910c46) (w 0xc6c490896281ab 0x8fc49085ac81b3 0x38e407e874d01b2 0xda437a86cd0c1e))))))) (q (q (q (q (q (q (w 0xc18d816d066a 0x14043568045019a 0x2d432c80d50822 0x5c0648e910c46) (w 0x13e45538e42816b 0xa1c07381d88193 0xf6206ac61109d2 0x14ec01b80d50172)) (q (w 0x41c18c83770716 0x115427c850b0a1e 0x25400683eb0192 0x104420a816b07f2) (w 0x33419a8369016a 0x188c35680030636 0xffa006c04502da 0x3430b825504f6))) (q (q (w 0x33419a80b506d2 0xc18d804502da 0x1bd2006c6230d5a 0x188c748800d1cc2) (w 0x36742cb9078801b 0xde34e84110a4e 0xc205ac3910005 0x5141b480c99586)) (q (w 0xdc05a85ad12c6 0x33419a800d0d5a 0xc18d804502da 0xc44b1400d8c46) (w 0x15b41fb841101a2 0x3a4c285810b060e 0x16b402280cd0006 0xc2006c00d07c6)))) (q (q (q (w 0x2e44b1865d1f72 0x334006869d09ee 0x16b43118003008a 0x5b4066833515ba) (w 0x188c001831b008a 0x360018609016a 0x3b1c55c81030789 0x386475b8e390dba)) (q (w 0xc627b85d30b0e 0xde09d8cff1571 0x2e627b841705d5 0x35640908d850f51) (w 0x2e605c84f7001a 0x2e475b80310de9 0x2cc1c888970b4a 0x268480d40318006))) (q (q (w 0x2d42d640b39e1a 0xc600186c90062 0xeb43338e211f75 0x3f2c25782588173) (w 0xa5c18c829517a6 0xc18d80070a96 0x3430e8857001e 0xcd42e980310a2a)) (q (w 0x147c3b340d1819a 0x1e40688233067a 0x514001830304ca 0x344a98045019a) (w 0x2d42d68e190062 0x34406488e881a3 0xc406681450006 0x34605a85ad008a))))) (q (q (q (q (w 0x3340a280c90005 0xc405a85ad008a 0x32433488e88193 0xc05a85ad01a2) (w 0x1140188515001a 0x367be8da68007 0xd8c0008ee520f5 0x3b1431786f10d56)) (q (w 0x1161b180008063 0x2d61c8891f0001 0x1a0434384731f5d 0x1ab414188c68193) (w 0xf4c67b829b0182 0x1d3402f8f411e26 0x22142b481351952 0x348202fc1f106c6))) (q (q (w 0x16d42d640c18c12 0x17c54f40cd8b4a 0x20bc3bd843b1082 0x252c32f88ad1d6a) (w 0x255401986b30006 0xb7c809405f8062 0x3d8c7b28051104e 0x22fc128839f069e)) (q (w 0xc344a48b290f4e 0x17c4858f211e16 0x2554001894b110a 0x158c06680330062) (w 0x3532018c0b50066 0xc42d6405f8ad2 0x34241a040318b4a 0x132457c40b58012)))) (q (q (q (w 0x192456d89fd102e 0x33635985d10cbe 0x15542d38a490969 0x17444618467019a) (w 0x33632f86490d66 0x12a068c23b04dd 0x1c2f3404b8742 0x143c3cc8ba52012)) (q (w 0x392c1f486290006 0x3661f5900881ab 0x36e00185850531 0x2a72070cf550001) (w 0x388a066c0cd13da 0x4a455540e7a142 0x3b68b9800081d3 0x423207ec9350001))) (q (q (w 0x1a6428741078b42 0x4d62058700825f 0x2e9c1f88a2f2145 0x78c7ff80a91a16) (w 0x5140dd81728343 0xbe1d0802e8353 0x133411487111161 0x38dc47188d507fa)) (q (w 0x1d920dac1451fe2 0xe847b482490aaa 0x134c24f41bb874a 0x90c0da81bb18f2) (w 0x5cc08581772272 0x238c71b8ff1005e 0xbe46e814511aa 0x112c22a90871bd5)))))) (q (q (q (q (q (w 0xfa428584fb0d3a 0x6ee1fe868e836b 0x14a0dfd1650001 0x150a0e0c43d0722) (w 0xc47041cf8de2 0x74647586f30cbe 0x3a4a0f8c32d0001 0x7d647484f70382)) (q (w 0x7fe0a2913311a5 0xff446c8aab0879 0x2d9a100c00311c2 0x15b42668b7901ae) (w 0x7fc21e8aab11b2 0x447481c10402 0x307a06bc1f511b6 0x35c42d8a0f2292))) (q (q (w 0x35e47481c10002 0x8a0fac75f192d 0x15dc02142018a9e 0x23a41c880d68407) (w 0x8160e088e881af 0x772114cb6b0001 0x2a220d3c1df034e 0x2d420efc4650b2a)) (q (w 0x8fe46c8ad1099a 0x92629d859d1d71 0x92472683f7047d 0x153455283d701ae) (w 0x28e211fc20514ce 0x39341ea8c4f0206 0x92444e8ab91d8e 0x8fc69583eb0baa)))) (q (q (q (w 0x35c0018aa514ce 0xc4400040d7840a 0x283c6c18a048207 0xd7c0ab423f8002) (w 0x62c0bf8dd282af 0xe440008a0f0322 0x6a2124c1a31eda 0x11c3e98735005e)) (q (w 0xe5489988d3070e 0xc47085a511c6 0x92442d86b70002 0x35c46d820511d2) (w 0x2d64000402f887a 0xa1c194828a808f 0x81610c80008353 0x210cc3650001))) (q (q (w 0xcbc00042498656 0x896112800084b3 0x212dc3590001 0xccc000425f8662) (w 0x4e618d813884d7 0x2098c1310001 0x48c000411b8236 0x4ae09580008247)) (q (w 0x209bc1370001 0x87c000426d8652 0x9be4f78000843f 0x213bc3550001) (w 0xc34000427986ae 0xa26191800084f7 0x2145c30f0001 0x89c00042218442))))) (q (q (q (q (w 0x8ae1158000844f 0xda214ac9f90001 0xc6c11642978636 0x8c618d8230845b) (w 0x214cca050001 0x2d8c000429b9662 0xac65388000855b 0x2167cad70001)) (q (w 0x30a400042d986fa 0xbee618800085d7 0x2183cc8d0001 0x32fc000430b9a52) (w 0xc3e66c8000861b 0x217fc2ff0001 0x2a3c000431193ee 0xc6645f8000862f))) (q (q (w 0x2191cdd10001 0x3bec000432599b6 0xca67238000864f 0x218dc31b1c81) (w 0x304c000432b9b26 0xcbe74d8000865b 0x2198cd5b0001 0x3cfc000433394ca)) (q (w 0xd061c080008677 0x21a3c7bd0001 0x3d1400043499842 0xa06140800086ab) (w 0x21abceed0001 0x2b3400043599de6 0xd968ba800086c7 0x21b4d1950001)))) (q (q (q (w 0x298c00043739b46 0x3fe07f800086ef 0x214ec29d0001 0x35d40004105820a) (w 0xdee248800086f3 0x21bec6070001 0x11e40004381987a 0xc4e1898000870b)) (q (w 0x205ec0bd0001 0x3c4c000438b9af6 0x5fe0bf8000873b 0x21d6cf8d0001) (w 0x13ac00043bf970a 0xf1638280008783 0x20bec17d0001 0x102400042e185c2))) (q (q (w 0xabe157800087a7 0x208fc11f0001 0x32a40004127824e 0x73e0e7800087ab) (w 0x20ffc1ff0001 0x6a400043d996fe 0x9cc5d784348003 0x58c0ae87c08353)) (q (w 0x15942b6800887cb 0xffe5af894287f3 0x2d6a204c2bf0e81 0xffa205c24105ce) (w 0x297408a806f07b6 0x27ac64c83ab0032 0x15d42bd8303137a 0x6632f84cd114e))))))))) (q (q (q (q (q (q (q (q (w 0x2b4433f8f951191 0x15ec00c87c70ff2 0x102c63688a705da 0xc0c26683a70cbe) (w 0xeae37c86ec8033 0x21d42c7872921ad 0x1bc406d84071d4e 0xcc4cb43db90e6)) (q (w 0x20c73a893a87ff 0x1b2c2b48ac88817 0x103620383ff1df2 0x2612208cac907fd) (w 0x105632e866f1812 0x2d430d82810c61 0x105425c804f00ae 0x4c12f840f040e))) (q (q (w 0x1d34350869d05ae 0xe441b1850d0c0a 0x15a43b6884f05ea 0x101c80180110822) (w 0xffc206897b0c92 0x223c85a8da4809f 0x18c1cb888110fa 0x1bac257839f089a)) (q (w 0xc287812f13a6 0x15a426b84270062 0x36c004858f21ae 0x1b6202bc6f1080e) (w 0x9cc3a187d719a6 0xbc40398c610476 0xf5c1a28b9318ca 0xc400182a900ae)))) (q (q (q (w 0x163c86b8569084e 0x101c37880db0012 0x15e1c883588063 0x103402786f10062) (w 0x462a018c3ff07b6 0x2f541a0404f89ae 0x41434e8e7681b7 0x112c22a80550666)) (q (w 0xae487b428186e6 0x8ac09b803d0a1e 0x6ba199c3731276 0x1445ef41af870e) (w 0x24ec209844d00a3 0x265c1cd81230656 0x14244b089510902 0x206a1a2c961196e))) (q (q (w 0x32921b1c53b0902 0x13dc518439b89ee 0x27cc619801287b7 0x277400b40138826) (w 0x3e61ed80f913e6 0x1036729832b22b9 0x3e42068e430271 0x56400940f989ee)) (q (w 0x474005850b079e 0xf6c27b816d1e86 0x4e729915c8017 0x2c07c81211cb6) (w 0x5a005c4f70a1a 0x2c2b385610856 0x113476d84fc802f 0xfac00940f98a12))))) (q (q (q (q (w 0x313c2c480f90a1e 0x13dc0088009009e 0x5c00585670ac2 0x4e17784608017) (w 0x1a742f5848d0d95 0xfa43148e770a26 0x5c029809c802f 0x3e61d38108802f)) (q (w 0x2582084cd690d51 0x17ca09cc95b0006 0x253a1e7c62d0442 0xe9c500868d1dd2) (w 0x28043f3894e87b7 0xe9c583865f0ece 0x8ec1d38a0087d7 0x10466008842881b))) (q (q (w 0x258a20ac4fb1ab1 0x197c21842398472 0x86411c80e0882f 0x2e82070c6c912c2) (w 0x4a473b42398206 0x10861c889968837 0x1e641f484550c52 0x97a215c0111c96)) (q (w 0xd4c1e8842b0456 0x1e6422686a1081e 0xf461f48e4b0022 0xc9c2b68ac90179) (w 0xf4427c805b0c52 0x443cc83e908aa 0x15b440a442b9c96 0x13e41e8805b0856)))) (q (q (q (w 0x43cc40a43d19c96 0xf461f4842b07a2 0xc6c215c6291f85 0x15ba096c3e9025a) (w 0x4b477c431b8902 0x13e41e882d70636 0x196a096c0111c96 0x2e1c50f821d0906)) (q (w 0x8761e8869d07d2 0x4b409480d50841 0x4b610e84f70022 0x1a1218dc2e31f3d) (w 0x10ce32f85791b1e 0x12ec37c86e71332 0x26144b780e10a9a 0x187c473884f05e6))) (q (q (w 0x136425284a708a2 0x120406a805b0952 0x87409683270176 0x13dc3cc83d105ae) (w 0xfa4008869909f2 0x32cc00440d59c96 0xfa40e485671a12 0x392c8ae80871c4a)) (q (w 0x32ca096c0d5042e 0x60c0eb421d89b2 0x2429d85411bf2 0x129402e805909d2) (w 0x392c8ae812d1cee 0x3547128481042e 0x164215845080b3 0x392c8ae808705d6)))))) (q (q (q (q (q (w 0xfa406a841b042e 0x164215845480b3 0xbac725915d010e 0x35410b841b07d2) (w 0x13ec27c805a80b3 0x1762d08d4280b7 0x28b206ac1211dfd 0x2662090c9b913d6)) (q (w 0x10cc6ff839f187e 0xbc442784d3144a 0x110447389850816 0x1be4137861f0892) (w 0x1a8434e896f15c2 0x4bc555854d0ad2 0x258406a85131cee 0xfa421080531a56))) (q (q (w 0x4b60fe899881ab 0x51411d8d2502e1 0x22541cb899682e3 0x457206ac0d50307) (w 0x75e695832b0246 0x11344bc840f0665 0x3541f481c9009e 0x9be029818283fb)) (q (w 0x342175c3e90a26 0x7c4103830110f2 0xc9e0a2823b04d6 0x174c30f8b6f0bd5) (w 0xac448c8327130a 0x16443982eb07d2 0xd14519426f84de 0x34ac0eb8053112a)))) (q (q (q (w 0xbac213826f12c2 0xf3c2468ae284df 0xbac13788e70c5a 0x24ea137c0d507d2) (w 0xf140008137058a 0x123432d82b304be 0x8841e78b870d3e 0x606a83e90c5a)) (q (w 0x265c12f80531591 0xb14113865a858b 0xa2456742c5891a 0x34cc37b42898d3e) (w 0x12b425790cd1232 0x369c096432787ee 0x213c26c83630df2 0x1f1c3a589eb147a))) (q (q (w 0x153425d85b10fa6 0x4b64cb896f130a 0x18d2199c3f91591 0x24641998c37081e) (w 0x4b422783f7219a 0x26146958961132e 0x174c103822b04da 0xb142f585f30d2e)) (q (w 0x16443983e90512 0x239c0fe826f01aa 0x197c74e42898002 0x87449d42c58af2) (w 0x1e4c48c421d89f6 0x28f4427821d06ca 0x1f1c3b5874b1372 0x8762a685ab0fa6))))) (q (q (q (q (w 0x33c37683270971 0x15c41da83410cea 0x2664097896f043a 0x33e2a6896f058a) (w 0x187c1f4812f0259 0x1644398d2b12c2 0x265c0678c36825b 0x444cb812d0666)) (q (w 0x447380d507d2 0x89c1158207130a 0x7f402c88730bca 0x9bc1368d2b12c2) (w 0xc32067c2890c3e 0x33c000818300a6 0x146a000c2eb00b2 0x100c4dc8a811786))) (q (q (w 0x4582067c5770cc2 0x2206ac06d041a 0x197c090412d89b2 0x15b46d941218af2) (w 0x7f609d8d46825f 0x227460d85690879 0x163447380d711ba 0x35e47380d711ba)) (q (w 0x8fa106c56907a9 0x37947b5421d8176 0x74446c81ff11a6 0x13bc16b885b04b6) (w 0x8741ec85c50b8e 0x15a46a681e507aa 0x70421e83910e9a 0xc470889d0d9a)))) (q (q (q (w 0x7fe47380d711b6 0x7fc4758ee51725 0x7fe473803311ce 0x239c0ff802f11b9) (w 0x239c35b81b283ff 0x15c449188ea843b 0x35c46d88d303fe 0x164c474821d10b6)) (q (w 0x239c01788dd03fe 0x15e47388e900ae 0x16cc2db86290369 0x239c01788dd00ae) (w 0x7045da41b583fe 0x209c3eb85b319a6 0x1bc447581d11b62 0x15c401788dd00ae))) (q (q (w 0xc47088e903fe 0x44446c41c191ce 0x23ac0e088df036a 0xbc46e80570de2) (w 0x35c46d81ff0ae2 0xbe473800311c2 0x253a026c04d0489 0x40202bc8a9057a)) (q (w 0x260c23440d78006 0x6d62c8906a8203 0x51432f84230221 0x7468598a4e8383) (w 0x84325870907bd 0x32f20ffc5e10bbe 0x4cc0d0421d9176 0x2a044f58cf28343))))))) (q (q (q (q (q (q (w 0xb9c02642278cbe 0xba026c5fb0bf2 0x50437d423f868e 0x1dc457a4141827a) (w 0xc4ad82f1044e 0x40e43984227874e 0x2ce45c481790bee 0x1b4a122c2f100f2)) (q (w 0x1274114426d9c42 0x3e5463c426f8632 0x886110802e8513 0x96215ec6a103e1) (w 0x24ea08dc11b0206 0x14aa162c14f02b2 0x5640c68055057a 0xb5e2a4802e857b))) (q (q (w 0x38140c8802d22b9 0x216042802e805b 0x2332175c23b1639 0x3d8a0a7c003029e) (w 0x27ac1c483990202 0x15542a787f91502 0x19242e88dc90cfe 0x22080c65f099a)) (q (w 0x1d3a186c5950b36 0x1674758432788e6 0xd160b383e48667 0x33d21a3c0031439) (w 0x6040be436383c6 0x6060f581b482fb 0x33b20dac0031a31 0x4408243658cd6)))) (q (q (q (w 0xe261e386bc820b 0x47a00dc5770035 0xb0402b4015802a 0x47e00183aa80af) (w 0x1572160c59905b5 0x78c09342db8a9e 0x36e0f180da824f 0xe6619a8a9b1149)) (q (w 0xba1b3c367005d 0x86c01742f985f2 0x816102802e8437 0xba1d5c62b005d) (w 0x188401743c78c5e 0xf46313802e879f 0xba1aec35d005d 0x26401742f785ee))) (q (q (w 0x26e04d802e8133 0xba048c091005d 0x204017408d811a 0x226044802e8103) (w 0xba10fc21f005d 0x9dc017435b86b6 0x9f613e802e84ef 0xba126c24d005d)) (q (w 0x954017424f849e 0x94e129802e84ab 0xba111c223005d 0xa0c0174095812a) (w 0x946128802e8507 0xba022c045005d 0xa1c0174285850a 0x9861328260805f))))) (q (q (q (q (w 0x8ba131c26504c5 0x994116422f84ca 0x8c61328230845b 0x28a052c2650149) (w 0x9941b540a384ca 0xdae1328632850f 0x27a1ecc2650c61 0x99414b409f84ca)) (q (w 0xa5e2cf8d4684cb 0x8b21efc2210bdd 0x8b62f585ef056e 0x211a15bc0450d59) (w 0xc8206fc88d01be 0x7e08a8175003e 0x2ac17c808d01e5 0xc86128915c82eb))) (q (q (w 0x47e1de8671023d 0x70c1da81cb0161 0x3ff41a040b18262 0x72e09882250716) (w 0x8964c580031301 0x6721f2c1550a59 0x362205c82d0fd2 0x38f48ae40d9800e)) (q (w 0xd6c048808504fa 0x8f4013828e84fb 0x2b943af8bbd04ea 0x446c03c83fd0e22) (w 0x2148ae423d8e1e 0xd6e08c915c851f 0x67220dc0911c25 0xd6a0cec57107ee)))) (q (q (q (w 0x56c0c7818b1bd2 0x3ffc72d435b982e 0x36642b2819a8847 0x7ca0cdc39b0846) (w 0xee413141f382a2 0x10bc18a8a93069a 0x24c04d808722ba 0x1aaa1dcc15b031a)) (q (w 0x97a215c3510dc2 0x333c377842f8d36 0x22d42eb8d590162 0x12bc2cd80531422) (w 0xf542b68f2d136e 0xc0ef84f70722 0xfcc0af915c8867 0x2a94508843312ce))) (q (q (w 0x3cb44db841900a6 0x77c1c883d50ada 0x57e27b896f0006 0xd9c20cc3c70d59) (w 0x6440bf809e8867 0x4a40f082af1c0a 0x19443508368813f 0x15b41f7851282ff)) (q (w 0x13ec0ab915c86d3 0x86403e41578d42 0x3404377407d9116 0x2e8c657865d0d22) (w 0xfbe11d89bd1502 0xf3c2e982231619 0x14620980508873 0x2a9221dc3c7056d)))))) (q (q (q (q (q (w 0xdac356443d87e6 0x15c41198d48887f 0x2a044f5895f150e 0xfcc17d44438cbe) (w 0x4ac10f826a888f 0x112e1d580dc8893 0x2ec1d681571679 0x45720abc33b077e)) (q (w 0xb3a19dd0151c5e 0x365a167c137199e 0x59c1148443073e 0xbc438a444d84b6) (w 0x11761ae8418889f 0x37ca116c69d0459 0xb4c131445f89ee 0x58454982d3869a))) (q (q (w 0xb4c1a74161862a 0x24c400814d062a 0xb4e1af8003010e 0x20040a6827d1755) (w 0x42f20a6c0850122 0x9f60c680bb0252 0x5360a9814d06ce 0x41dc356839102fd)) (q (w 0x460c75a434d86ce 0x1fa43f387b71056 0xff44b98bd10cbe 0xd3c85b834c869f) (w 0x17444a3814d121e 0x53609d800312d2 0x356404284fb22b9 0x259c0a6841b031a)))) (q (q (q (w 0x2a4405d844b06ce 0xd360488190829b 0x286c50a83150641 0x65c81d915c8643) (w 0x7660ec81dd032a 0x1bba0a6c4330299 0x4ac0e281c30716 0x81c32e8e6d0646)) (q (w 0xe44324894117f6 0x8ec07c897312e2 0x259c2e8814d05e2 0x70e00189690c52) (w 0x1ab40e18153121d 0x81c08d41c384fa 0x259c1c886491282 0xc4b48be512e2))) (q (q (w 0x243c422915d05de 0x21c16980970126 0x862049c14d0386 0x1f2049c0931522) (w 0x5340498219013e 0x4c422407d84ba 0x62c0c681e700c6 0x4ec86f8ca68027)) (q (w 0xe9c3da80bb0026 0x864259890f0476 0x24c4a383fd029a 0x1f44b9800312d2) (w 0x27e11d83ea8027 0x385a0e1c00312d2 0x716152820905d2 0x1fb20f3c3910025))))) (q (q (q (q (w 0x197c6268685098e 0x2a0449b819e8413 0x714104419f8cbe 0x54c0cf87410ff2) (w 0xbc408890570afa 0x79c5d5836b0bae 0x4c0e1890f06be 0x251c1fe807d12e6)) (q (w 0xc4b4814d0126 0x25bc009c8b5124e 0xa0c08d915c80fb 0x1e82049c0850122) (w 0x46e1748d3b1ae2 0xbe405680811b71 0x190423e915d029b 0x19ac62f415383c6))) (q (q (w 0x108c8ae419f8752 0xfa4116850a8387 0x433c48d41c58c52 0x163c00441e7930e) (w 0x214048915c8413 0x8b6102829a8123 0x9dc12881690625 0x8b613b822c82d3)) (q (w 0x19da13ec07d12ad 0x59e2cf83bb02ce 0xd22141d07508b1 0x30c00442d3840a) (w 0x2be07780f1015e 0x30e50782d30681 0x7d2035c06b185d 0x33c7ba84351ae6)))) (q (q (q (w 0x3be4dc83fd099a 0x1392078c2f52049 0x3cc2f482bb0906 0x9f443441f5815a) (w 0x7d617c81f485a7 0xba60c8814b0121 0x78c05682f901e5 0x31417b82dc81e7)) (q (w 0xc4e338824f077a 0xfba131c0c504c5 0x14a4296869907ee 0xd3e0f68db28647) (w 0x4c60988c5504bd 0xde21c5c5551995 0x9c21f5c6e70d36 0x2ccc0a0816f0e72))) (q (q (w 0x378413181d48283 0xf9c8ae8315032a 0x41c0048363084a 0x10941f341958582) (w 0x23c0548ebd0012 0x6540b1815d22ba 0x66409341958582 0x3d6c87241998b32)) (q (w 0x75626084c918f2 0x4122131c3bb1235 0xaf418242718aee 0x2348ae42bd8176) (w 0x8140fa40818102 0x2bc2046c011076a 0x29ec62741f58446 0xe6c211819b0942)))))))) (q (q (q (q (q (q (w 0x4a41a7419b8022 0x13dc05d8e928447 0xc163668cfe8583 0xaa18ac4cd082d) (w 0xed40ec402b8af6 0x2a600880a9015a 0x213c84884cf191d 0x14845ef41d992a2)) (q (w 0x2df42d783f70fa6 0xf3c2f6434f899a 0xd7424c842a87cf 0xf8c18686f487df) (w 0x1bd220bc3c70d4e 0xd3c67d86ab060a 0x42c20b839112a6 0x388c533857107ae))) (q (q (w 0x442d2854d1836 0x167479e43058842 0xe0c3a582a6869f 0xa9e55087df071a) (w 0x261a1adc35f06b5 0x108420dc0030722 0x246c7b8899a8847 0xf8c6a2897d061a)) (q (w 0x21d412289531962 0x388c53383710252 0x4417884f71836 0xc146b788150a9a) (w 0xd6a182c4230722 0xb2c130435b82b6 0x108e0af89728597 0xd6a182c30504b9)))) (q (q (q (w 0x68c04f890f1ea2 0xc0078160884b 0xed406281a6801f 0x78c59381bd0546) (w 0x138400440c58022 0x244700416189b6 0x1aac08e915d0b72 0x13dc60d8a671c86)) (q (w 0x108208ec01106ce 0xbdc7bc41a7860a 0x9b632f826c860b 0x4572215c10110d5) (w 0x9c1f044359922 0x12f4506846687c3 0x160c2c480e68897 0x1bf43ca81a881cf))) (q (q (w 0x306a232c7310353 0x119e2c680110a9a 0x14ca234c0111835 0x132452e446d9fe6) (w 0x4f4037818488e7 0x2d841c6817904fe 0x1f4c39a877b099a 0x36740e1413d95a2)) (q (w 0x61627b86411a8a 0xa8a0e1cb7b0011 0x441d9427f8022 0xece0088c4a8547) (w 0xec2231c01108c5 0x441a043b18022 0x11e600890ea8683 0xed223ec011090d))))) (q (q (q (q (w 0x441a943b58022 0x49e008812686a7 0x1772140c0110501 0x4406d447f8022) (w 0x120600884a081b7 0x30a0a9c01102a5 0x4419d40c38022 0x72e00881ca8677)) (q (w 0x662058c0110161 0x1a400440118022 0x110c3fc80f080d3 0x55465c40f18cbe) (w 0x464048419989ee 0x195208cc18f0316 0x19740d444439542 0x1dc0fc8dff0f9a))) (q (q (w 0x2eea0d4c2f1099a 0xb8e18d82e3046e 0x15e11b805704e5 0x261c4ba8ca31539) (w 0x244211bc0031312 0x1a9a080c91d0202 0x1bd411b82738756 0xe9c13642378b4a)) (q (w 0x18dc31e863b1326 0xd74080891a8637 0xc6c1e680190d56 0x1bd45588515099a) (w 0x8dc37a82730b4a 0x662d28421034e 0x1bd443a82730855 0x2184437886d10ee)))) (q (q (q (w 0x169421080030032 0xdfc09e8b908033 0x2d041fb89b68203 0x143c1eb90a1027b) (w 0x1c3c89b81010216 0xd7427b8ad10f96 0x640ef81a705ae 0xfba11bc4210006)) (q (w 0x117c0808fad000e 0x4ec5ef88c51572 0x1e266800316c2 0x143c63883d70279) (w 0x1c3c89b80070216 0x77c27b8ad10f96 0x10840d382370006 0x118a003cad30032))) (q (q (w 0x13dc36340198666 0x1c5698101899a 0x1f446e440078d7e 0x4f632f8649153a) (w 0x1e210800704b9 0x162407385670011 0x1c1b38db681cf 0x8de0038e650842)) (q (w 0x3b1c1a383530321 0x1aac08e85b30b7e 0x8dc0a7809106ce 0x2ac2048c0070842) (w 0x2ae208ec41b013e 0x2a044f58bdf033a 0x244c18a87f902aa 0x3ec20cec003123a)))))) (q (q (q (q (q (w 0x47608e819d0dea 0x42f20cec1ed06b5 0x4744b48973084a 0x1c0488ea30006) (w 0x67444b40918842 0x24208ec91b10a2 0x1e35f80071cca 0x2442048c3c71719)) (q (w 0x33631d837f019a 0x2c2108091000d 0x105c2854091800e 0x3b140cd83f91c9a) (w 0x205427b839b078e 0x24621080070122 0x1ffc23588070bc5 0x15ec2ba8f950fae))) (q (q (w 0x1fc1c187730eee 0x25d41e1820f15ee 0xdfc178809f1302 0x10220cdc3a7066a) (w 0x8ec3268b0313aa 0x26244bf903304d2 0x66c0cec30310ee 0x27c30489688337)) (q (w 0x2f940ce819b0006 0x66e001833504ca 0xe441c78185112d 0x1c048819b1722) (w 0x347c13241858842 0xdc14f419b97ca 0xc48d898712fa 0x347c0cd86cd0722)))) (q (q (q (w 0x1c048818515a6 0x1c02c80378842 0x1d041c182be8123 0x25fc3268b03030b) (w 0x27e04f90330476 0x109c48e80cd1235 0x27e001809f0a2a 0x55444c80f11eb9)) (q (w 0xd7c155838f03c2 0x974219841b013e 0x108400380370122 0x2c0c360409f834e) (w 0x5542cf83230e82 0x2e44066c41b0476 0x1a8415d839881e3 0x29482a8d450c8e))) (q (q (w 0x7b4269823122ba 0x205408e8125035a 0xe444be820f071e 0xd7c1dc82ab001e) (w 0x106c06680f102b6 0x24404f825d0866 0x1e2108007006e 0x1acc201857f0439)) (q (w 0x10c411e87fc806f 0xf8421b409185e2 0x1ff43a5870f04ea 0xe2204fc685100a) (w 0xa941d940a5804e 0x15c42bb811f14ba 0x43c38b40cd8b4a 0x5cc00f8177205a))))) (q (q (w 0x1f5c39a87130ff6 0x11ec23b8d030fbe 0x1112078c29f0606 0x157c29b85351d5a) (w 0x1744121830301e2 0xa22078c145071e 0x4764e08b61074a 0x37c43e987171a95)) (w 0x116463c864b0b62 0x47408a810f2226 0x3c60788e35023b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136354811420724),(1,2040039),(2,19949194611137382822494212),(3,1761333),(4,14631420108),(5,15101255881),(6,9445881521098660233415),(7,9187446923794593243177),(8,9408825852231861542964),(9,1121519462786007127),(10,77077212075463598836686900),(11,9187509990683258306612),(12,118211392716932),(13,436896997912944648),(14,4462647634006995664766676052902021),(15,93097618525725993520513029),(17,436899747497435206),(20,103372566488501108851007558),(21,572010484359356478),(22,6789145001034830217362),(23,8560081975006121230376),(24,1148541613527728276),(25,16711950460),(27,4686036001307274960975),(28,887310291930628229),(29,4612172460519565484112),(33,1585320401457242185),(34,136901613223976),(35,136901479669812),(36,210564999929897),(37,1751958533391704108),(38,59485184138905808780370772040612151336),(39,123709689569481),(40,118210989990023),(41,10537312308),(43,945894399795930544750801002504),(44,15369576601),(45,14161658060),(46,1148548762098589886),(47,15100780691),(50,436899197472710678),(52,9224385462233481183389),(53,1477220814515478533),(61,38388006895679899986894865),(62,123155570753623),(63,4685927911617213161513),(64,80274080735272),(66,84121834545192),(68,110510113611816),(69,314470321249072618537153339414),(70,42373686120629159248687771185739890728),(72,2231320102276132119133488484261913),(73,8597011484801921089576),(74,110510113595432),(76,110510650499112),(77,110511187370024),(78,14362574934),(79,6571773088617881312750617196044296),(80,1855534175713697814),(81,900803498022608937),(82,32039854985043498058162213),(83,1589840495839584348),(84,77077212075463599038013581),(87,539804727765020336780639010951),(88,9408699751442496397364),(89,3579082704007037354001),(90,70125999554378543873982599),(91,17047003262),(92,4686022493255762370607),(93,10268876852),(94,10268672052),(96,1121520015696404552),(97,9408623190248964653096),(98,631416523535874650007590281356),(100,7464194160325571712986632149139500),(102,2854842511809787673245820418546346945073856558),(103,1860043277463117903),(104,1333122118241820708),(106,238713321916891141),(107,1121520016971981000),(108,8560325195776761331845),(109,77077138351537698848776244),(110,136904768167988),(111,1026901535856230416),(112,14362550358),(113,1148554259388358860),(114,4612140935870990065712),(115,1031448024693031127),(116,112713432015001),(118,63475837256996001871011892),(119,37729248601662889456951355972673686707995960426521),(120,760197116295885206503145510239180381270746667704440242182),(121,7674624743720103247912),(123,84627611602420354080899078),(124,572013784303329321),(125,31133049917346786107006998),(126,101167016222772),(127,127008962437172),(128,968327251097886745),(129,12013690932),(130,8560320698770512724020),(131,9408771827179080302737),(132,4516380041379105864276142906669658923491246124),(134,168797668150216573936684183444274720972806),(136,572013783833829449),(137,1278059),(139,9187302793761097171092),(140,6789122481387425939496),(141,122112945239815046927032358),(142,79327843672019795496580830533424854618167933610934278),(143,1148544913606688943),(144,15237582618668124790806),(145,10000425012),(147,77077212061951150754242612),(149,84122639835188),(150,981899631423725713),(151,923325895078477969),(152,8117369121137342062644),(154,118211393167513),(155,10000310324),(156,14362132566),(158,4686036001307275001929),(160,49183464248426962298819205536252354581),(166,6383294111765278810152),(167,1121514518138265747),(169,67102135204090511493201960),(171,9187509982985469501492),(175,77077286110161513351192672),(176,123709689569425),(179,140754602877111),(180,968374534258720808),(184,255041944258722998245600165896),(186,7674624745369370665000),(189,1121496923066540180),(190,689133765310586932),(191,70427308518928087256113204),(192,1153045214430617745),(193,2031772),(194,89766542590559202880880681),(195,828746454008995975),(202,42373807849752125680171745399991836713),(204,136353871921305),(207,1720444885033345071),(208,7933027803180045574277),(212,69823804447965897845710865),(215,224858517356590),(216,138001058529332),(217,140754199715892),(218,9408965504507341160638),(220,4686035998007800291353),(221,1022627332297918447693813170216),(223,123709487816756),(224,4685936913317500477465),(225,118211326083222),(226,75264081870698852899004457),(227,1771072099553237975057),(228,125909182669001),(229,77076658781231627568717876),(230,1612345298024521769),(231,1148554809277882420),(232,16644251797),(233,905324690909896839),(234,3813571725621935597955852083652986855265189892),(235,1031442525657808948),(236,614084758338628171746503278617),(239,1148544363515273416),(243,69519949801178195271426073),(248,101167016345652),(249,10268893316),(250,8449315930624192716840),(251,1585335794821308445),(252,1585320401322975249),(253,38388006954235494054682697),(254,122060220710935),(255,7220787912409269526703147860434950),(256,563003285842878534),(257,1585320400987480137),(258,95118829191208),(260,1148541615004664012),(262,123709152272436),(265,107604728577300715888910341),(266,10773132750418941878293),(267,115462211051653),(268,136901614051380),(269,95118829854760),(271,90718635196456),(272,125905154768936),(273,990904628500701329),(274,876646),(275,75263528049478649180921894),(276,1121500773102043188),(277,125905155432500),(278,100616924201000),(279,1026915284114505769),(284,707147614802567220),(287,125906362728488),(289,463918594066161671),(290,3800466168482948653076),(291,1657393388590858281),(292,101167016476724),(293,3579091739247999762454),(294,96218475716648),(295,127005338427432),(296,100616522227752),(297,127005875298344),(298,127004801294376),(300,828760198978109492),(301,136901614297140),(303,97867541938228),(304,1035927981531652137),(305,140200551350326),(307,4686036001307275018281),(309,101166076821556),(310,4686022493257306079294),(311,1121500773101895732),(312,1585320400987480081),(315,101717106917416),(316,101717107744820),(317,12282388532),(318,123159664861280),(319,12483674284),(320,8560320688878599569460),(321,32039854985043497655418929),(322,6789194543930004275240),(323,1116994424628510761),(325,12550823988),(326,7416311779893550694533),(327,689131016531509288),(328,1013431975908974737),(329,15237402456538739040278),(330,138002199257140),(331,140202162569366),(332,120960373170228),(333,101167352021044),(334,1148554809278128180),(335,31133566345106709893292054),(336,574471886228703599404045074567),(337,140200551833772),(339,2150190464163055853005164232458244),(340,1148554809278275729),(342,136901479923764),(343,828746454008995892),(344,101167351889972),(347,136904767340584),(348,1941645),(350,118209849270324),(352,118211258556468),(354,1117010915356762244),(355,1008907483882692704),(357,1035927981732978729),(358,120407261946004),(359,1121514516997251124),(361,123159664394264),(362,421967749342211455522458759613479662010372),(363,136904567095336),(364,140200014716980),(365,563009333559517271),(368,81922609872948),(369,463914745238724616),(370,2535563673064448460006931931799569),(372,6789122479188268449832),(373,255039829302720546188015509512),(379,97318524297256),(380,97318390079528),(381,118210654576692),(382,9260828534335418794032),(383,125357748543540),(386,6457081081462711713832),(387,118208037281844),(388,1013428127752880263),(389,990910128676118580),(390,140202699579596),(391,68916889231292178810249268),(392,115462210887732),(393,1148544910317723688),(395,101167016419380),(396,1121500773101920308),(399,15975119085003753037832),(400,9408668240538688847912),(402,120960708747316),(403,262472305979671135590703185948),(404,887310291594952756),(405,118210989957172),(406,120960708714548),(407,1121496923536334900),(408,6789122479187865673780),(411,968389374981496855),(412,1445703312832929799),(413,7932928714643803881604),(416,1148513574035103796),(417,58491711198742370810111272034475646996),(418,100615448461398),(419,1121518367436030152),(420,828752501926993972),(422,6789122479188067000360),(423,125909048418501),(426,633902378285772162791220944948),(427,10331005444217588883464),(428,140754199961652),(430,136901614297128),(432,1153061707776221399),(433,923348435066822791),(434,4686022490508392587311),(436,125907839983764),(437,1049465172316979241),(438,2693539900480882352136),(440,10537312390),(441,13154541620),(442,1711436585126035507),(443,12349235252),(444,1031422182813761588),(445,81922609283096),(446,1031425479670808628),(447,1491011),(448,1031425481684066356),(450,123709756219444),(453,193522435891277),(461,140202162643145),(462,950360687451996212),(470,100616321048628),(471,38085074311363111413989420),(472,12819292332),(474,17114325164),(479,136904768413748),(480,8321925144),(482,11007057972),(483,136904835670056),(485,123155772317792),(486,900789751375331395),(487,128108608659496),(488,128108608430120),(489,1013422629590343732),(490,120960373202996),(492,1117020816129425449),(493,572017632728244262),(495,8560320698773867495464),(498,122060220711065),(499,8707903660214080274472),(501,633902377916796758816055263284),(502,14899929235),(506,1026932878649892996),(508,14832746653),(511,1843324),(515,123708817088660),(517,1927610466415919174),(518,4686022494356817502249),(520,529881862755798829027230818372),(522,1026930676136566916),(524,136902688047144),(527,1035945575865450695),(528,2031669),(529,67707778899177174484361312),(534,12101519019901194911749),(535,137999716352052),(538,8191322758109539221636),(540,127008962027560),(541,136902686965800),(542,125908510998661),(543,9187514501979400765481),(545,484582695740388723586099905649049239650345),(546,1540284404982276118),(547,1031442522436575284),(548,828746453001601064),(549,38387896242242555669504073),(550,75263565195190918942457904),(551,463904850170945558),(556,15053020595190753755202),(558,136902688038952),(560,4685936895723636596744),(562,5699946427908623601534286736728072),(563,15101255773),(564,14899970263),(565,32946955232168386186657838),(566,487302628465916385529830490323858858893356),(568,828750302903738504),(569,2150175605558518093897895155974188),(570,465557791212017642115339499372938180894742),(572,990902429678772372),(574,122060220309636),(575,123707407442073),(576,968384434159108228),(588,118209782145156),(589,2924897),(593,193520556679197),(601,12282175540),(607,572025879065829446),(630,1117003217700716560),(651,2576175538225075449395465035399212),(658,5192928279894472839715865408880791),(668,124826092304153396034289690),(681,29319661214948087363190792),(687,307041169708493860410606764060),(724,12987079838376689066057),(726,16711123040),(746,15436906723),(749,15680187379546696523784),(756,7637744768020833730696),(767,1076483470271250573),(770,120959769223302),(799,1333121018059104264),(800,12282208403),(801,12987985061900783788040),(802,101167016386612),(808,101167016386685),(813,15906472108),(822,13503584176538181550126),(833,1914090322020401200),(860,572013783833567273),(865,8412152194057900466201),(869,1121522214988488852),(876,125354795573348),(877,4686036004056188305456),(884,479138343962291101425352960164701283926060),(894,3481897),(895,1769950938648330244),(899,1823994134176776196),(900,1842008532686258180),(902,4686022493256701829161),(903,3449161),(905,3547445),(906,3800308532600855928854),(908,1144051209583181848),(912,684629065365618712),(914,767611684168060962188527058950),(915,83572883955736),(919,3449113),(921,3514649),(922,3547417),(923,3318043),(931,1771072098453726347272),(934,14698127508),(936,1783483730447679532),(937,26296165934661617253031953),(938,1819512527466643500),(939,1842030525603495980),(941,391842307055493139),(943,12618036865012607426579),(949,3547447),(957,3547457),(958,3252549),(960,3579082721599223398417),(970,3481929),(971,1616836251590639624),(973,14942340130748496445506),(974,1878068121400131634),(975,14610298737421724516418),(987,3514711),(991,69952773394358379929679496254056505366),(999,3514721),(1003,3416421),(1008,38388006882169101574660118),(1010,3449191),(1015,1657385142790660173),(1017,1720444885033271343),(1023,3481969),(1027,123324010841229073163264048),(1034,1278005),(1036,38387195238940657974698025),(1037,136354073264332),(1041,1860056471401062438),(1055,38388006895679900456771609),(1068,3800466180030908145686),(1072,548888),(1097,15089828501747556081668),(1103,1044961022799651012),(1107,4685968444013859700798),(1109,1153045214430617760),(1115,125909182554260),(1118,1657393389127671825),(1151,1819524075560099884),(1155,4612235513113841639501),(1169,4686035996358532849689),(1172,7933045760948068229145),(1181,136349240836228),(1183,15385147566807594008612),(1184,32644797613767974040444964),(1185,1477234008990973960),(1206,1585335794821341201),(1230,12618036868861838114889),(1235,8191210155471317213326),(1244,3383639),(1245,8560329696078257004680),(1246,3383607),(1247,2287643984011888607240),(1249,3416445),(1253,4612235513113774637133),(1256,3579082725450735714312),(1261,279245718563242001),(1262,123709756727446),(1265,1261048030589820950),(1266,16846127252),(1269,3383679),(1285,4686022494356415168604),(1287,101715093651496),(1292,9445561728131117006888),(1293,1148519072331612310),(1296,3579091739247999860758),(1299,136353871487108),(1306,140202162593927),(1308,1017935026518900883),(1315,69826169782320),(1317,819739254820618292),(1322,1585335794821341257),(1325,226505905651792),(1326,262470492037476332793191841836),(1327,68623545472857121149529425114755809284),(1335,1004420927826411592),(1344,3383655),(1345,139654688342113),(1346,1720444883154198590),(1349,4686036005155095838768),(1354,572025879065509936),(1355,15237582613719651172374),(1358,1711437685778587740),(1359,13423050824),(1361,14942159953224739758086),(1365,112713432014996),(1366,828748653367836820),(1367,1148555359906676919),(1369,905307647808536721),(1372,14899929238),(1373,85772108537880),(1374,1121498015665127448),(1375,3579091732649990471688),(1378,4685936918815998140441),(1380,16644276349),(1384,193520556802121),(1394,3449129),(1396,1661854653530554404),(1398,7261734054629727131314445433454662),(1400,8449347462419258081413),(1401,1540300898059345987),(1412,1026920778988101686),(1415,13208332681420103868489),(1419,31133049903827740552118294),(1423,3578997151558109806600),(1424,436899746759032880),(1425,1008921229187940551),(1426,193520556818449),(1428,1026930674592751688),(1429,10330568524684251570193),(1437,29319661187924842210730009),(1438,1049454175321366676),(1440,1477234008990990404),(1445,486442092244631600),(1446,3579082725450735730696),(1447,436899746289336328),(1449,17114554525),(1450,86321931657268),(1451,2951807853050911178769),(1456,3579082725447514112020),(1464,7305658333200229924999),(1466,1657393389127729200),(1468,2951807853050911178760),(1469,14698602646),(1470,436900845800964164),(1476,2693440830086247030804),(1487,137454121574547),(1491,1031445275376517253),(1502,10920801280799883444249),(1509,7674638264415596716168),(1512,13208440770560141221961),(1522,136904567234744),(1527,314470321470415540720478142508),(1533,4058770141607283261478),(1534,1396163717401862163),(1535,436896997912944662),(1538,13208364209366677250121),(1540,4058770141607484588068),(1547,828750302635278469),(1554,1022608598670675382811293573145),(1555,1044962122310688903),(1563,123160135065756),(1565,3800421130838347137049),(1568,572017632124321840),(1570,1612349146651205670),(1574,1657394489109307440),(1576,828762948696850495),(1577,14647012062339038109700),(1580,8781650092015966797969),(1584,100066028134454),(1585,12215091254),(1586,126454307201126),(1587,15436316774),(1588,109961632784456),(1592,8412697197792869286036),(1595,13134644785966536564809),(1596,15053020599039849799746),(1603,1540282755445891091),(1604,3023129),(1609,4686035998008270356542),(1610,1585336894333083677),(1622,4612140922126490279944),(1630,1612358492500041798),(1634,62871559003799854209179781),(1635,8191322747111268819079),(1638,202317320953929),(1641,1603350193733673028),(1642,23892623427),(1653,2804229396311583113222),(1660,4685959440113609506864),(1661,1121498020362649624),(1663,122609975935100),(1672,19949194611138482535448580),(1675,1396163716931960851),(1677,10920927381589449711621),(1683,1771072098453726330888),(1687,1008926177392558228),(1690,1044945627757215825),(1691,3579082721600297181206),(1695,2029358046731439489032),(1702,14765236371),(1704,2951807851951399550984),(1707,13503584176538181550119),(1708,1026936177184374916),(1710,29319919473858824393400328),(1716,122408425186410819356295234),(1721,1711436586065436741),(1726,1771072099553237975048),(1727,628943060570866151695617171481),(1741,1711436585126035547),(1750,14056914439506230026281),(1755,139654688669880),(1758,1612345298226176079),(1761,120960977502356),(1763,905324690909896837),(1766,140204444491960),(1767,828750302635278483),(1779,140204377366732),(1784,59380138213393),(1786,4665484109443757495728421985124487),(1790,1720444883556876350),(1791,495449291499372592),(1794,828750302635262087),(1795,33249260505570787199418406),(1797,1148544363783618662),(1801,828746454143139973),(1816,1603340847884836900),(1819,563003285842878486),(1828,1148555359436914863),(1830,14899929286),(1835,9445881505701805949078),(1837,120959769223301),(1838,1148519072331612326),(1840,9408884439714182586569),(1841,8301967182757513920662),(1842,17114521753),(1850,936859236700397701),(1851,125908175888532),(1853,828750302635261975),(1861,118211594543254),(1862,6789090951233842315273),(1865,14094540948),(1866,1396185707164614678),(1872,1720444885033271351),(1882,1720444884832075831),(1885,15237433991081979469849),(1886,7637857358011517993096),(1891,14899929223),(1893,1040453574143393927),(1894,4686022490508124471376),(1898,6789090952341408063624),(1906,140204444491933),(1909,1261048029516054545),(1912,14093884498192760496183),(1921,1013430876330598560),(1932,1026932878649892999),(1934,124809335308436),(1944,12101501009351378804804),(1955,1153061707239112815),(1956,77078171576397250046582941),(1966,88520953921552),(1969,1720444885033345086),(1970,4686036001307274756144),(1972,37782953658532082238308398),(1975,968375085693083795),(1978,12101528030949210136644),(1979,15237433991081509568537),(1981,1657393389731881008),(1982,9445881521098123239623),(1986,1013431975908999325),(1988,4685909891718528237593),(1996,309517049676330112222436474926),(1997,37782842978067640652152878),(2010,1616862093603823717),(2011,572013784035156041),(2012,4685968444013389733913),(2014,1035886744006369328),(2020,136351724003460),(2023,495449291633590320),(2025,136349710737540),(2026,1117016417277452433),(2027,13614192578987347722262),(2028,1261055728110739476),(2029,77380403053827703516528797),(2030,84122774044726),(2034,2150175607069896720337864199553028),(2035,3023169),(2037,37782658546666145734770756),(2038,262474421489161483201370275844),(2039,31133418946813199999688726),(2040,463924093772226582),(2044,328796859336409105),(2046,140204511453359),(2054,13208440770560342548553),(2059,100615448461436),(2068,7637857366808617689224),(2070,202317388062737),(2071,60479649857553),(2074,9187527987482803634230),(2079,1117003218775326857),(2086,32038969428721473016610820),(2088,1261055727171215367),(2090,3984960646213588557860),(2092,1819630178432172085),(2093,3578997139463481761797),(2102,1819524075560353845),(2103,77681785886426581232156808),(2107,1148554806526181472),(2110,423386195406520339),(2117,990879889489010821),(2120,1117002668414541833),(2123,222108462727197),(2126,175926021578769),(2128,125908712800453),(2140,7674566190327542120583),(2147,108202661339699891323461673),(2150,3800421130838347161625),(2151,3800421132487614603289),(2154,8377269068685465818510895134269462),(2156,74960779977655086718722073),(2163,1585320400316342301),(2173,6789122479188066500624),(2174,123323420585954960468361245),(2175,1720444883556851799),(2176,21475287087),(2177,1819630178432114717),(2178,792313664997628419433094897693),(2181,446468079699696563647250176208109058965570),(2185,15089733919008555704326),(2191,693278460969210140873755639814),(2192,1044949476249731207),(2193,1143996227424518168),(2200,1059708713483270558811305730077),(2204,153933305790469),(2208,314474552821487180410968883246),(2213,1010196854899879905402200621122),(2214,122060220711091),(2222,9798992004),(2230,1657384043010138129),(2241,1540298698364862486),(2248,139648446742653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739529 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ca092c5d307cd 0x1ec439a879d063a 0x14dc29a84450f72 0xe3c7f885d10abe) (w 0x1cd4389801e82b7 0x13c427987d31fda 0x92c51085ab0d26 0x1fbc7f2401f82b6)) (q (w 0x1cd43eb87f90426 0x19743f587e31502 0x15c428c8aaf15da 0x4fc0a1813b0ba2) (w 0x130452d415b8776 0x58414840cf819e 0x6761db8e628337 0x69e181823b162d))) (q (q (w 0x6220d6c3f90445 0xfc42724213a07e 0x2ac10d85e9007a 0xbaa01ec2f902ea) (w 0x48439540ab87fa 0x1644be417582e6 0x1644ba421b90ea 0x354383421d90da)) (q (w 0x5d483e814320da 0x38443340d58af2 0x8c600189868447 0xc1405785ff05b9) (w 0xed44d3827f05ee 0x78c0a680bf03c6 0xd401e80c4829b 0x35348ae816b0a26)))) (q (q (q (w 0x21440a6837103c6 0x15c4031807516a6 0x30ec42c8b790466 0xff40b6891b028a) (w 0x254c7db899b099a 0x205400389630462 0x54a01ac4210b5a 0x21440f1908b202e)) (q (w 0x21645bc857100ea 0x1c4b1823107fa 0x16b44a984cd102a 0x25f2062c0350842) (w 0xf5c1f98b7d02b6 0x4cc34d86a10a22 0x31409d83211436 0x263c49e803506ba))) (q (q (w 0x254c7db899b07fa 0x205400389630462 0x17a201ac4210b5a 0xe7c16f81db0356) (w 0x201c2d080c703c6 0x2d04383870920b2 0x1c3c3ff88510ebe 0x1bc03a877b1372)) (q (w 0x1f2c3e6806300ce 0x8c24987d30f8e 0x15341fc8ad1169e 0xff47db899b006a) (w 0x24f44c785ad12a6 0x10844b188150462 0x115c00f4023800e 0x1a7444f401f8ae6))))) (q (q (q (q (w 0xd61f484550a16 0x22401a80f112f9 0xf1c2138605007e 0x5147f8898f06fe) (w 0xd62d6845d1236 0x5147f882430239 0x2d8425d912080df 0xfa4365810b06e2)) (q (w 0x25f400f806e818b 0xd42a6856d018a 0x263c2d6891b028a 0x109c1e3845d06fe) (w 0x1c4b182310046 0x1bfa00fc421102a 0x1cec7ba84f30042 0x26e40dd870f133a))) (q (q (w 0x16bc02087c70f96 0x8626683fd157e 0x4a40f082e90231 0x205400f887519f6) (w 0xff459d401f8842 0x33ac1c684428047 0xea41d19051189a 0x1f543fc810f0992)) (q (w 0x5d47e78c410e56 0xbc432f85790242 0x20bc87f40358046 0x5bc889831f18f2) (w 0x197c7e7814301aa 0x102a020c2f10af2 0x1041e48af30f6e 0x1061788579148e)))) (q (q (q (w 0x444c4028807054d 0xbc4693831f022a 0x1fec403406f841e 0x7fc44982a70fae) (w 0x15cc2bb806f00da 0x50c09f802305e2 0x3da06ac20f0ba2 0x1d2422b82a70e66)) (q (w 0x349c13a806f022a 0x201a037c20f05e2 0x1f5c4dc87fb088a 0x7fc38482a70faa) (w 0x83c3ad874700da 0xfc0e2897d0ba2 0x24f417886051cb6 0x3fc40118953131e))) (q (q (w 0x312078c003130e 0x78c0ca40c58c52 0x1084001800704c6 0x214407bc91b102a) (w 0x83c14f874700e6 0x15342b680c512fa 0x205401a899b01e2 0x261c011895305e2)) (q (w 0x108400389630006 0x354067806e806b 0x1be0a1813f0046 0x1b2a062ce5b0389) (w 0x15342b680b30216 0x1cc037897d018a 0x1044cd80f710a2 0x8c4a98035028a)))))) (q (q (q (q (q (w 0xc49e8987131e 0x1c2108963102a 0x8e21085ad003e 0x413201ac12902f5) (w 0x51c70380710cc6 0xbc411d81490156 0x10626683fd10c2 0x4a40d3817b1235)) (q (w 0x1be001898707fa 0x4ec02081171235 0x263c001898700de 0x1082020c8750252) (w 0xe340c24035806a 0x83c01a891b01a2 0x21d402089530436 0x7c01182d3130e))) (q (q (w 0x10844b188150006 0x1e2108033000e 0x457200fc02110b1 0x4572010c0950112) (w 0x51400f402382c6 0xe44003401f90b2 0x15542628b4c800f 0x12ec1e68090806b)) (q (w 0x197c08885710b8a 0x1be2bd844a8083 0xa4a038cee5111d 0x10548ae4089a1aa) (w 0x256765915c8123 0x32546b480430f35 0xc248ae4043a1ce 0x11ac63c86868167)))) (q (q (q (w 0x3984337805c818b 0x33e26f812c80bb 0x42845d3834f0869 0xbdc5e540d189ee) (w 0x457404180ae81ab 0x2d4c00440af998a 0x15548a540f180ba 0x14e4643819281ef)) (q (w 0x26e42b984f10d6a 0x279402d8068821f 0x7942b484071e06 0x1a606780ae80b7) (w 0x1d5c52e80f71b35 0x55409a81c2815f 0x4562fb8eb48223 0x2208bc1ab1d79))) (q (q (w 0x425a08ec2cd025e 0x86415e40438086 0x283c1354121800e 0x4a600380bb0442) (w 0x55a096c4b31231 0x2f2099c00700b2 0xe0480b40bd800e 0x4d6003827b1436)) (q (w 0x50e12a8c27005d 0x1a847fe83790681 0xfcc1a7809482a7 0x11416b409589ee) (w 0x1442284157800e 0xfa40eb84130c52 0x40443a4051800e 0x1444a985ad017a))))) (q (q (q (q (w 0x10f2080c99702ae 0x15c021415b826e 0x2a044f586fd0fa6 0x10e39587310e6a) (w 0x357458f83371af9 0x133417880790476 0x10740fe874680af 0x1c135837d040e)) (q (w 0x5d611f891882df 0x2d8439985572261 0x265a0bdc1451fb2 0x96c6db418582ae) (w 0x258c3668ac51236 0x16b405e88750202 0x265c00189870066 0x30dc1504193800e))) (q (q (w 0x142c1fb805305c2 0x246c34e90cd0a1e 0x18a414083bf113e 0x21d4019895307d2) (w 0x261c0808963017a 0x1c0c289970006 0x79c12d8134832b 0x21d40808963032a)) (q (w 0x6144cb8003017a 0x64c4cd40bd800e 0x1c21d40bd817a 0x4d6003823e8203) (w 0x21ca0c2c2f3038d 0x3a2c1fc41938252 0x225400384f7065a 0x2f422382c5072e)))) (q (q (q (w 0x197c2064195800e 0x6560ca80e0834f 0x2bc20d5c0070471 0x16a20ddc0070456) (w 0x1ffc3e784cd048e 0x3bc4415882d12a2 0x2f20e1c0bd00b2 0x15a445541c5872e)) (q (w 0x71444a41d783de 0x1b3437981d703b7 0x2ec45b83850012 0x65400381c300fa) (w 0xd2203ec8730326 0x6bc07b4193800e 0x38c1628528832b 0x88c27b82c1088e))) (q (q (w 0xbbc05540e3800e 0x2dc20e1c4cf00ee 0x42e409781d79646 0x7f672b80a904c2) (w 0x7f46f385a10359 0x6ec7e981ab22ba 0x70c055884f00c6 0x1be405d83350bea)) (q (w 0x13341cb889503c2 0x145413e805912a2 0x2ae00382f1017a 0x27c6ab8d3f0cd9) (w 0x1e7c3cd877d0fea 0x6a400d85550a9e 0xbc419a837f00ee 0xfac1aa4077899a))))))) (q (q (q (q (q (q (w 0x47422d85a10cde 0x26142e98077109e 0xe5c44a81e10156 0x2f42eb827d0df2) (w 0x1644a8898b0176 0x27e00385151332 0x15a414c89e502a5 0x206c56480070176)) (q (w 0x38c04f8385116e 0x2f405d81291332 0x35203ec00700fa 0x15a400a80db0102) (w 0x1c0f5859300a6 0x36c0d88e48813f 0x1c2c980530ad2 0x1f603e88728157))) (q (q (w 0x962071c3c50129 0xf7a094c1030246 0x38e2e983cf01c6 0x56a077d18301dd) (w 0x58404f4153800e 0xe1c1ca86e8813f 0x27ac3e9819f150a 0x1acc037872b0e6a)) (q (w 0x15d41c3828282b7 0x9b454a8ecd0c9e 0xac359898b130a 0x2541ef419f899a) (w 0xc1c0cf85d3079e 0xdfc1d38397112a 0x44a880bd066a 0x3204ac00712de)))) (q (q (q (w 0x4ec2cf8297085e 0x2544cc86f90442 0x772006c00700a6 0x78c51380bf011a) (w 0x7d407a893b0b3e 0x18c0339091000a 0xdfc0bb81732272 0x254404a8999066a)) (q (w 0x1f444a800d0002 0xc1c068400d800e 0x1f4c568854d0616 0x25441b0800d0e6a) (w 0x266437c896f0002 0x1c44a8053012a 0x1c11080e2801b 0x19c1cb800c80cf))) (q (q (w 0x6fc0ed400d817a 0x360038961001a 0x1e3c3e38a552215 0xff442c85710112) (w 0x262c19a837f130a 0x50c49d4067899a 0x122432d83c50566 0xf3c092843907be)) (q (w 0x266437c80670ba6 0x88405e85d70372 0x4006814512a2 0x19e003896f00fa) (w 0x3542044c0070251 0xf5c427909109a2 0x1a7c7a485f101b6 0x25440de825f0572))))) (q (q (q (q (w 0x79400380530002 0x22540298569116e 0x266403381450442 0x2544006807d0382) (w 0xe5c00389850002 0x19743414067817a 0x186439884d105ea 0x20402a8177109e)) (q (w 0x41412a802f00c6 0x122432d83c50566 0xf3c09283df0c8e 0x254411080670ba6) (w 0x3403e8001028a 0x6fc4a2400d800e 0xbe0038887128e 0x15655c89dd01cd))) (q (q (w 0x1f3c08d8a551ad1 0x1d043a489bd1046 0x56c4df81790282 0xcd41bf823b08c2) (w 0x19e00383a700f2 0x15c402b816f1309 0xcd41788d5d050e 0x14c27b807902da)) (q (w 0x2544266800d00fa 0x22540df896f0002 0x2564b081c5000e 0x25403e81b90179) (w 0x153406d884e817f 0x262c69b8077023e 0x26144cc85a5028a 0x26646f38007219e)))) (q (q (q (w 0x2f42eb8369017e 0x25486789850ba6 0x44a8800d00fa 0x3f5203bc00700a6) (w 0x276c7ed884f059a 0x51436683a70de6 0x1c0f2856900a6 0x3bac3378464817f)) (q (w 0x2d4c427800909a2 0xa1c05f89990156 0x1e40b6833505e2 0x22dc8678985028a) (w 0x174c029807712de 0x1f404a90cf130a 0x1c0008951001a 0x3ba006c0bd1592))) (q (q (w 0x1f2c4e189b90e1e 0x1940fb87c90f8e 0x1c259407787fa 0x1540a9849880fb) (w 0x474051806080ab 0x67412b80cb083e 0x14c0db819704fe 0x1c0b181e50ad2)) (q (w 0x1c006812c80c3 0x340ba409590e6 0x6546ff40a3800e 0x1334359865f00de) (w 0x2fc0b38998817f 0xbc426686f905c6 0x1e449c898b017a 0x3fc4c289510146)))))) (q (q (q (q (q (w 0x24644b0805512de 0x1c0008095001a 0x416c4498b7880ab 0x11641788245099a) (w 0x2f4100801b006a 0x28c03c89391316 0x254402a83fd012a 0x246407f89850002)) (q (w 0x24ea05fc007001a 0x15a413d80610262 0xde400381e50c82 0x5b407f827b00a6) (w 0x402a85150146 0x25bc0068919012a 0x2f45648007017e 0x45741868ec68003))) (q (q (w 0x36003814f0582 0xc34763830722b9 0x1c0a9805306d2 0x217c0d3886c80ab) (w 0xb0405986f480c3 0x1acc03081b3029e 0x54c00180bd0d9a 0x40ab805109ee)) (q (w 0x15455d4095800e 0x54c05e8719001a 0x36000809500a2 0x39c76383ed22b9) (w 0x144006805581ae 0x36000822302a6 0xf54183801907f1 0x2a7c00cc00709ee)))) (q (q (q (w 0x19c31c840c812b 0x6463240678d66 0x64445406780ce 0x19e04a8067072e) (w 0x4ec0858b7b1a5d 0x220402189e302f2 0x242c48780790032 0x175c03389151226)) (q (w 0x14427b837f0006 0x2f4000815302ae 0x40a9805100aa 0x6423e8d2e8087) (w 0xc4aa81df0b3e 0x13dc02b406789ee 0x34bc0858b8880af 0x25cc0af82f103be))) (q (q (w 0xc11d806700ae 0x24a44b4405789ee 0x24a448740679296 0x13dc03380571216) (w 0x54c02180550006 0x405e805102ae 0x1460ab80008087 0x5e00380170001)) (q (w 0x35f482d84011a21 0x1e41228b1f072e 0xbc405e8017128a 0x1c000800312b6) (w 0xe5c7728888802f 0x89c4b2801712ae 0xdfc05e80510476 0x34021895b121a))))) (q (q (q (q (w 0xada006c0010006 0x6fc2114017800e 0x3d7487d4043800e 0x1c40c88650432) (w 0x7b473d87e080ab 0x15443688490432 0xe9c00181a300a6 0x156003857900f6)) (q (w 0x154633881918d1 0x1c10640558006 0x19e8678a9e80af 0x18a414081c9009d) (w 0x1ee003800107d2 0x2f435981a700a1 0x6440be81f2812b 0x4c10c81e90316))) (q (q (w 0x87443680550176 0xc05e85d7012a 0x1c028800d0002 0x1dac4178f628027) (w 0x2f40a2823b067e 0x14c3a6819a80ab 0x276c2b8888f1092 0x1544b48923072e)) (q (w 0x20fc0a280010006 0x4c00383a7017a 0x39da009c051001a 0xa0444f869d0e42) (w 0x2f402c83e90c52 0x1ab202ac0070002 0x219405d821902fe 0x3a3458f4059800e)))) (q (q (q (w 0x70c1fe823b0432 0xb2c0eb4095800e 0xc05485e901d6 0x28e06381e30b42) (w 0x4572054c3fd01f5 0x6ac03181bb0146 0x2443b8831163e 0x14c1b4874d012a)) (q (w 0xff42d2823b0346 0x164054813b0386 0x1440098055017a 0x256003800d0002) (w 0x8640c68063163d 0x1c1fe823b0176 0x2a409d80951576 0x3405e805500b2))) (q (q (w 0x464202ac0510002 0x2f410c8dcd08fe 0x202cc0070002 0x16443b8abb1dca) (w 0x145405e805505a6 0xb202ac013001a 0x7840c9818b0296 0x2ec10c8397111e)) (q (w 0xc05e805510da 0x2d82016c0070002 0x39dc285810b0a9a 0xa0425d889f0d3a) (w 0x1c00083e90c52 0x16ac1ca80c880ab 0x8ec7bb87c70ff2 0x113c1d28f6905e2)))))))) (q (q (q (q (q (q (q (w 0x31e202cc1451fe2 0x3da40ca8b4b035e 0xbc47f8844f074a 0x38dc1c38055129a) (w 0x433c0a2837f017a 0x2560068051005a 0x457461b83f70541 0xc4428590cd00a6)) (q (w 0xdcc44f869d1cee 0xfa4314828100f6 0x19a051c0070002 0x28c6bf89471dca) (w 0x4c0008003012a 0x144006802d219e 0x35f411a819480cf 0x252c03c8d3717fe))) (q (q (w 0xb40a2837f00aa 0x1441788225001a 0x2f4000800300ce 0x25a41cb8070805b) (w 0x19c0098989005a 0x4e05e80010006 0x2ab47ee822b0325 0x2af405e83971102)) (q (w 0x4c000885f0176 0x19ac7cd402d800e 0x7ec0378201006a 0xd635983fd00f2) (w 0x1a7444080531ced 0xfa4140889f072e 0x2f42eb890b206a 0x15600380130002)))) (q (q (q (w 0x416c5bc889301ed 0x914266801b169a 0x6e178807907fa 0x341bf80bd00aa) (w 0xc489891500a2 0x156009802d0002 0x3b940f280411239 0x242c1cb88810ad2)) (q (w 0xb402a890f00f6 0x175c02880131226 0x340008003017a 0x4e5f28000801b) (w 0xb600380530561 0x286c0ae831922b9 0x1c12d827b0776 0xe7c1a282288083))) (q (q (w 0xc4ad8965152a 0xe7c1374051800e 0x252c4aa8055952a 0x21da033c0070006) (w 0x1c001886d00aa 0x1be1198c5080ab 0x1bf43bc8bbd0786 0x1e41ab87310e66)) (q (w 0xe04178806700aa 0x4cc12d801304f6 0x3409a80bd0002 0x9ec1c08041000e) (w 0x1c000800d04b6 0x3814198915c8003 0x360038b5503da 0x4e041808f22b9))))) (q (q (q (q (w 0x103c62c82d10681 0xd8c85c8009015a 0x1c0f180150026 0x15600382488083) (w 0x7c2033c00704b1 0x1c12f4071800e 0x20e003826a80f7 0x48a029c00700a5)) (q (w 0x1c095408f800e 0x28e0038136812b 0x9ea054c0070205 0x1c14540ad800e) (w 0x2f600382948167 0xa6a05fc0071495 0x1c15640c7800e 0x34600382b08193))) (q (q (w 0x11a06bc0071579 0x1c06e4047800e 0x38e00382d881bb 0xc1a073c00705f5) (w 0x1c0d840eb800e 0x3d6003830e81df 0x1207dc00705fd 0x1c3614005800e)) (q (w 0x40e003831681ff 0x3f2082c0070631 0x1c19240fd800e 0x47600383288237) (w 0xcaa091c0070365 0x1c1964125800e 0x4ae003832e8253 0x448a096c0070681)))) (q (q (q (w 0x1c1ab4133800e 0x4de00381be826b 0x19120a0c00706b1 0x1c0764143800e) (w 0x52e003837681db 0xdea0a7c0070539 0x1c1ce4153800e 0x56e00383ac82af)) (q (w 0xf020aec007077d 0x1c0be4163800e 0x5be00383d282cf 0x2ea0b9c0070709) (w 0x1c13c40bb800e 0x5f6003825a82eb 0x8620bfc007039d 0x1c0934193800e))) (q (q (w 0x65e00382ae824f 0x36a00ac0070029 0x1c02240db800e 0x66e0038a0e808b) (w 0x9da0cec007043d 0x1c102419f800e 0x24e00380928353 0x30a0d6c0070891)) (q (w 0x1c11640c3800e 0x6ce003844c8363 0x72a0dbc0070429 0x1c0b441bb800e) (w 0x6fe00382ce82d3 0x232058c0070161 0x1c098408d800e 0x4600380108263)))))) (q (q (q (q (q (w 0x4572003c0070581 0x74c6e381f31b9e 0x70e86c89608383 0x30643280c112a1) (w 0x3220e2c5ad132d 0x4446ac41c9840e 0x39c00381550072 0xe600084f70176)) (q (w 0x66200cc1250031 0x4461118873000e 0x1d5200cc0190305 0x4572084ca550212) (w 0x457207ec14b01fa 0x19a0ccc08f0146 0x342033c0a3033a 0x5a4033915d011e))) (q (q (w 0x94407e408f833e 0x2b40d883b106a2 0x23a0b4c19f01fb 0x56408e408f815a) (w 0x2ec27b83f91d16 0x39e0cd80e70252 0xe5407b80a70211 0x192405c81af070e)) (q (w 0x133401589970d66 0x25ec1d3801912a2 0x41bf89191316 0x21ca00cc96f12c2) (w 0x23c03e896f01fe 0x664b080010032 0xae0318ed5109d 0x457403ec19d0105)))) (q (q (q (w 0x1f2053c14b02a6 0x457203ed15d0146 0x52c03e40b9833a 0x31dc24d8a5480fb) (w 0x1bd402286aa8213 0xd1a08ec0190d9a 0x58a0a5c469186e 0x6fc19d41539576)) (q (w 0xdc403d4159815a 0x596296914d02ca 0x562090c1210031 0x3e4436400f801e) (w 0x217a0acc00110d6 0x8ec1ed41b1801e 0x110470941bf8cbe 0x5541f283ed0902))) (q (q (w 0x6fc4ba807f0ae2 0x56406e819306d6 0x6c20aac0010006 0x4740aa80d70242) (w 0x408e80ff0032 0x3e40d9890e8243 0x25a44b3811d05e2 0x400c80030242)) (q (w 0x38407f88668033 0x400c8957023a 0x386000897a8033 0x29a07cc19b10e5) (w 0x5a208ec84f030e 0x67c05680671f92 0x22540cf802c8243 0x7020aac919072e))))) (q (q (q (q (w 0x43c3e3416983c2 0x15e45f785170b56 0x12602487f2821f 0x324a068c17d01a1) (w 0x43c5054187832a 0x23fc3ab873701ee 0x2424981870746 0x2aac3a689cb072a)) (q (w 0x245448981a300a6 0x1acc1bf8c611222 0x42bc80490372 0x12437a81408093) (w 0x12600c80030d9a 0x242c48a80351225 0x356201ac1b906fe 0x22c7dc410f8d42))) (q (q (w 0x642bc81451f12 0x7b4238408b874e 0x2c9403e884f010a 0xe5c41688950f9e) (w 0x15e443980f91d42 0x61e4cb80190372 0x5520d8c1031129 0x2a2a0aac997030e)) (q (w 0xe1c52e86650982 0xbc44e582db072a 0x192438689391316 0x642bc815501c2) (w 0x10620aac9970d66 0x25d44a481930d72 0x61e000800310d6 0x6ce1e3809b08a5)))) (q (q (q (w 0x6e600181011295 0x15e44ba8fb7030d 0x21020c3c0010006 0x11405d8101032e) (w 0x229c04c8d348397 0x72c4328831078e 0x20a43f28cbd07ee 0x3edc32f8dfd205e)) (q (w 0x72e1d380190af2 0x6343e3813b152d 0x5c26680930b5e 0x72c43680bb0372) (w 0xc00c8579074e 0x55400c8187008a 0x1fc0c340178116 0x5c0aa80190af2))) (q (q (w 0x50448d40178116 0x4140cc407f8dea 0x5c03f408b81a2 0x219203fc1550d9a) (w 0x11435783c70246 0x3edc091886c8127 0x2c2436d41058006 0x24c0a082f11226)) (q (w 0x40018579020a 0x244c7db8a188127 0x41602280030282 0x41400180490069) (w 0x1b3437a80170126 0x50400c815500fe 0x5e0aa86cd0dea 0x25c201ac4191291))))))) (q (q (q (q (q (q (w 0x45419f4049802e 0x5144de89eb0526 0x6428a801705a6 0xc9c54e407f874e) (w 0x1cac2be826d223e 0x248c1d38243102e 0x19244b5892700fe 0x14541698145006e)) (q (w 0x259c35983650032 0x5c4b7800312d2 0x3d8a00cc0010092 0x2a044f58c4500de) (w 0xc4b4865f0092 0x243c0be80ad12ce 0x400b896f0032 0x1f540e48e3080df))) (q (q (w 0x25a400c890f00de 0x124324896f0006 0x5e000801712ce 0x5c1cb81371119) (w 0x126174818a8033 0x2ec00b819b03d2 0x16e029805a80df 0x1fe0c78c17051d)) (q (w 0x122049c2c50319 0x21ca024c1e90176 0xe5c0d8406f80de 0x62c0b38090820b) (w 0x7a40c88e050382 0x3d2048c0010176 0xad411741158d42 0x14c0de813100f6)))) (q (q (q (w 0x4c635081238002 0x5060f4856900ae 0x15a400081150205 0x3d2081c1e500b6) (w 0x15a409141158262 0x55644a812383ca 0x8a0b3c1930121 0x117403380fd01f6)) (q (w 0x25d2011c17d015a 0x3ee0008911037e 0xd3207ec1bf18cd 0x3dbc03f82c5012a) (w 0x2561ff801680ff 0x2540c3c1371591 0xcc00b418b802e 0x660008018831f))) (q (q (w 0xbc44784670279 0x5c09b80030b4a 0x4040c78019072e 0x69c4ba40198316) (w 0x3f2017c0011222 0x59209ec017026e 0x302444083f7040e 0x197c1cb84bf0b1a)) (q (w 0xbc324813d1226 0x5c001801905e2 0x660c5818f0d66 0x640be800f011d) (w 0x664b1800f8316 0x334a017c00f12c1 0x12543eb846d0852 0x9b41768827070e))))) (q (q (q (q (w 0x12fc7da8f651ec6 0xc4ad865f0ba2 0x643598649005e 0xe9c007895d12b2) (w 0xbe007890d0002 0x3d941c383950099 0x3114119834b073e 0x4e432f85d11f6a)) (q (w 0x25744ac819f0032 0xbc0568335001e 0x11c028404d8002 0x134178801912c2) (w 0x3e366800f005e 0x44bd800301f5 0x5c02280488033 0xd2017c00112f6))) (q (q (w 0x51474a869117a2 0x1dac3f2802f10d6 0xcc7b1882f1052 0xe9c4ba8019008a) (w 0x5c4bd89110006 0x3e200cc001001e 0x9c37f402f808a 0x2ff466985df0f56)) (q (w 0x241c3b587d709aa 0x9b4417882705ea 0x16941d38eb51eca 0xdc32486b3002e) (w 0x3ed480685d10cbe 0x9e00784bf080a 0x2fc04d906f0365 0x9c48c885f1432)))) (q (q (q (w 0x3ed480683f70182 0x641bf800f097e 0xbc00b85a5038a 0xc024886c806b) (w 0x1bc01a802f002e 0x370c00e83f4806b 0x6042e4816109c2 0x3fe4491884f0ae2)) (q (w 0x14c02d81e512a2 0x5141d380170ad2 0x1bcc5648001001e 0x1b34022801d9232) (w 0xd400b85a5038a 0x714366801c806f 0x7601a80170b4a 0x319a01ac103002d))) (q (q (w 0x5c2d281c5004e 0x74001803518c6 0x7600c837f006e 0xc0c9815901ad) (w 0xe5c0a08894804f 0x5c2d28873038a 0x2440304037803a 0xc01381c50d66)) (q (w 0x7400b85a5006e 0x15c0f28130804f 0x5c00180fd0ad2 0x7346b99140806f) (w 0x3ed467c82671b5a 0x2454489865f0ba2 0x1acc1bf8003006e 0x16940e280190c92)))))) (q (q (q (q (q (w 0x5c00e800f05e2 0x16c0f280f4801f 0x41444a86a10ad2 0x7140078287072e) (w 0x169400e802702da 0x484007c001002e 0x5541cb80948033 0x5c00c800f015a)) (q (w 0x40078023002f 0x2a541cf808a8033 0x25400c82f1002e 0xd46334019801e) (w 0xc00c800f02fa 0x55c10b400f802e 0xe44394017833a 0x3f4a00cc02f0446))) (q (q (w 0x66c04d818d002e 0x6b4087401783a2 0x76000819b0286 0x32c1268ffd1be9) (w 0x21405981a904fe 0x1f40a1808302a2 0xa428840278336 0x16c432e83d70a9a)) (q (w 0x1c3c3e78c051eea 0x1dd43bc89b91502 0xa61fe84cd0ee2 0x441455184c902f5) (w 0x4940494035a206 0x21cc017809b0176 0x77c2b7403792c2 0xdc00380e70252)))) (q (q (q (w 0x21cc4cc85f50b4a 0x3df201bc00f12c2 0x393407780090b7e 0x162c05d80070252) (w 0x25bc03f800b03be 0x26644398961006e 0x1e00785f5005e 0x28e201bc3f90235)) (q (w 0x45742868d2f0152 0xe6c01b8a350332 0x2584005812509ee 0x427201cc00f1332) (w 0x175401c4047874a 0x2c3a01cc0010bea 0x3dc0ec83fb0f2e 0x1264a8898b0a9a))) (q (q (w 0x9439a8c531dd5 0x7e43c089d10fa6 0x11c3ab87510092 0x262c06984cf072a) (w 0x254403a838712a2 0xf433a812c804b 0x331c376915d0342 0x14c04081e3011a)) (q (w 0x9201ec0eb0b3e 0xf4427902d1fce 0x17441bf86490df2 0x26644b08919132e) (w 0x1c01c85a501c2 0x1e4cb8ac9001e 0x1c4b78187132d 0x3bc013400792c2))))) (q (q (q (q (w 0x9e0f08118804b 0x9200bc01710e5 0xbc4cc85f50a2a 0x21cc05d8007002e) (w 0x14c0184025801e 0x2d840db893e8073 0x194c4b684cb0f92 0x12c52e80f70e72)) (q (w 0x1261d28395035e 0x1242bb84c31fdd 0x4b2024c14505ca 0x78c06780f301aa) (w 0x2d4c024884f09da 0xe44b78e37070e 0x262c4cb80e106fe 0x940a2816d1332))) (q (q (w 0x2b2400780071232 0x1d41b64039932e 0x2ffc7cc404b87fa 0x9042e88e370212) (w 0x262c1c383fd1876 0xe44a8837f132e 0x2464012814501c2 0x27c4b7404d800e)) (q (w 0x213c4cc8b53009a 0x51401c89510096 0x3c00380251232 0x2e7a003c9971592) (w 0x960cc915d01de 0xd2c15181a9018d 0x2b4033802504a2 0x17540038999033e)))) (q (q (q (w 0x1e000800f0bea 0x33c18980f30259 0x13c4dd40258132 0x149408f40398012) (w 0x9c1de8671049e 0x36a013c6f90186 0x2d4302404d8626 0x15a43a684070042)) (q (w 0x132010c05300be 0xe6c01b40518ad2 0x32b41eb80ec806f 0xf442790911be2) (w 0x1be4324859f1d96 0xdc4b78951132e 0x26644bd84f7026e 0x644b08007130a))) (q (q (w 0x660c1800f0002 0x1c4c280271331 0x5c2d28873005e 0x1c3c7984027801e) (w 0x1c1c10183dd0f96 0x51c0a49103220a 0x1c2201ec5510aae 0x16bc22c8519085a)) (q (w 0x1de438787cf0406 0x155c2a8803d0eea 0xf60a38149099a 0xf744a1806b0055) (w 0x1dec38791030e0e 0xf42d887d30f96 0x133409d8149028e 0xae000898b12f6))))))))) (q (q (q (q (q (q (q (w 0x50c01f83010e49 0x1dc439f89bd014e 0x47201ed1050f36 0x25ec2ab864b1be2) (w 0x443980bb005e 0x2ffc032803c807f 0x246401f80070056 0x21cc05d837f1316)) (q (w 0x25440138895005e 0x1f1a00bc019002e 0x33478e8b25184a 0x3c41fc846f07c6) (w 0xb941cf83a500ba 0x265c37c83871c6e 0x5142d289991316 0x94427800f00a6))) (q (q (w 0x6400b899916a6 0x26141e8837f1232 0x282012c00f000e 0x11d2013c1451d76) (w 0x1f1c3b587351372 0x432015c1450fa6 0xe4c3ab402f8672 0xe941d0802b21fa)) (q (w 0xbc0bd4027804e 0x9c2d38577220a 0x9e0a280650aae 0x16c459082e70055) (w 0x25440128182805f 0xf5c8488d50804b 0x109c4cc8513009a 0x1efa01ec00f00a6)))) (q (q (q (w 0x19241ca8b4b05ce 0xfe56887cb099a 0x262c01e854d132e 0x514003898512f6) (w 0x94266837f1232 0xf600080170032 0x2b4401783a50055 0xf444a8397004e)) (q (w 0x262c1bf8025099a 0x5e00c80171232 0xf4404d84070071 0x2ec00e81730176) (w 0x25bc003898510e6 0x840c14025802e 0x25bc003898507a2 0x32247754021802e))) (q (q (w 0x14c028402f917a 0x213c00389851332 0x5c4b78997005e 0x24640a2802112a2) (w 0x44bd80250032 0x5e4cb8ac9001e 0x26644c282531cb9 0x1c00b80ad033e)) (q (w 0x4cc0414007801e 0x3c0038045016e 0x2ec20c801c802f 0x31c200cc007008a) (w 0x2cf46ac8d2f0376 0x7627b86ad03be 0x8600080030446 0x9fc2888ffd07f1))))) (q (q (q (q (w 0x1c40d486a10166 0x9602280ef0106 0x3fac42a803987ae 0x174401083fd072e) (w 0x58c435800310da 0x6420c886510d2 0x40038045002e 0x373400c81630e4e)) (q (w 0x5e00b8007008a 0x660a2802716c1 0x1a010c00f1335 0x11454140278202) (w 0x114041403d800e 0x11f2028c007009b 0x14602880a30b1a 0xbe413f80b300a9))) (q (q (w 0x8cc040828505ee 0xff40258c3b10a6 0x25cc0288965028a 0x2240138955007a) (w 0xc48e8989016e 0x3c00b8007008a 0x11420c8952804f 0xc00e403d800e)) (q (w 0x33fc23e401d8002 0x3c2d2801d0146 0x53400a915c8097 0xd444b801103c6) (w 0x6a40ce83b50052 0x263c4be85a5009a 0x15cc2b88bff0486 0x2de4031837f003e)))) (q (q (q (w 0x2d5c4288c3b0466 0x514001898707fa 0x133448d804b12c6 0x5c00380450832) (w 0x6444b40298002 0x258c014810b00a6 0xdfc48d898f0096 0x11400b8419099a)) (q (w 0x41dc01e8027000e 0x660038045004e 0x740518a6f08f9 0x92014c00f0b4a) (w 0x106403e812f1e32 0x40f18053008a 0x1244438841007b 0x251416d8387072e))) (q (q (w 0x2ca44a6837f0052 0x242c001894b1292 0x1140138419002e 0xa60008019000e) (w 0x10640148dcd128d 0xa60038027008a 0x74051859f08f9 0x11401385a5084e)) (q (w 0x1042024c029000e 0x2564012803d07ae 0x14c003800312b6 0x9c00c809d0002) (w 0x2e2012c0490052 0x211c031804d029a 0x2de42b8823301be 0x7c5a98c3b16ae)))))) (q (q (q (q (q (w 0x1694213897507fa 0x68c0a284cd0006 0x65401f401f8002 0x18e47eb8ccc807f) (w 0xff461d8241007e 0xa40a28bff06fe 0x212201fc0170032 0x7c017803f007a)) (q (w 0xdfc00380270006 0x6401281450052 0x1dc446401f802e 0x126000897712ea) (w 0x1241cb803f111d 0x641bf80070006 0xfe00b81450052 0x9401f8053003d))) (q (q (w 0xff401c8fea803f 0x2204029801d121a 0x244448983970ba2 0x9c00185a5003e) (w 0x109c00c8007008a 0x52a00ec0010052 0x7e6e6815f0b3e 0xbc422803d0795)) (q (w 0x259c00f8957028a 0x5c00e8dcd121e 0x640038045004e 0x5e0008029084e) (w 0x400b8023000d 0x5e0078998800f 0x334c6de80a51c61 0x81c04140198c92)))) (q (q (q (w 0x7632487d71c62 0x62404381ab22b9 0x68c7ae8053051a 0x7840d58212803f) (w 0x3e12011c0530276 0x5cc0b7804f0412 0x614003402583de 0xe541388a5c804f)) (q (w 0x38dc1c3896d008e 0x1f4c3998779028a 0x1048ae40298e6a 0xeec045403980d2) (w 0xfe0648998807b 0x11600380010229 0xf6071803d10e5 0x18fc321910114b9))) (q (q (w 0x1bf43ca87790fa6 0x25d439887330e6a 0x154c1c38e37044a 0x1e40a290cf13c6) (w 0x11e000800701fe 0x1260018193087d 0x3c05b815b10ed 0x1bc41b586a68097)) (q (w 0x13600380010006 0x21dc09981930105 0x22027c00f016e 0x2aac32e857118b2) (w 0x2fec02c80530e9a 0xe5c3248e371132 0xe8442983f70042 0x5142278027219a))))) (q (q (q (q (w 0x174411d804f01fe 0x24744cc80031312 0xbc44bf895512e6 0x4007800706fe) (w 0x9e06c81f28043 0x168405e80b10369 0x7e00f83f903e6 0x13e01b8e6502a5)) (q (w 0x4432804912a1 0x13e0278049800e 0x2ec04b80271565 0x1ec180833c804f) (w 0x225440280230ed6 0x9c427839722da 0xf6411d8941040e 0x192405d82f1130a))) (q (q (w 0x8e000800712f6 0x7c37384d305f9 0x379c23c866f0a9a 0x1d3407481e10012) (w 0x192437c80bb05e2 0x2b24003800112f6 0x7e16981630046 0x20ca011c0010db1)) (q (w 0x741cb87fb22da 0x319400380230c92 0x64c0b1819702d2 0xb4c05d801f0006) (w 0x345c1ba82d4803f 0x1dac4e180f70786 0x20143fd81af0ef6 0x1c11d82f122da)))) (q (q (q (w 0x4c08b86048047 0x31640938015081e 0x2aac00485a103c6 0x20c2009c0530e9a) (w 0x844105886f0046 0x21ac17886491282 0x2aea011c0070002 0x198433180230026)) (q (w 0x8ec3248bfb0cba 0x1c178886b0ba2 0xc43681630002 0xb4c111801f10e6) (w 0x20ec0068c62803f 0x7405487fb22da 0x244c0b1864900e2 0x246406b80bb0006))) (q (q (w 0xdfc00f891110be 0x4003804f05a6 0x5aa006c0210092 0x41c81480150082) (w 0x2aac06780090b42 0x46029801103c6 0xac3b884a314bd 0x4444b8065006a)) (q (w 0x5b41bf898f10a2 0xe7c7f8823b0a2a 0x5141788715074a 0x1b4003800101fe) (w 0x90c0e38d7d00c6 0x514178823b1876 0x261c003800101fe 0x2fea00ec9970006))))))) (q (q (q (q (q (q (w 0x17441cf85711e8e 0xbc411d871500b2 0x192407f8145070e 0x1b9a00fc001000e) (w 0x379c004866f01de 0x3a4c35081048047 0x2d4c00f89850046 0x1be41cb889500a6)) (q (w 0x5b41bf897b050e 0x1c07f81451c6e 0x11cc5a5401f8002 0x9e0ca83950047) (w 0x1c7b482f11096 0x14540b680108057 0x5141788715073e 0x46003800101fe))) (q (q (w 0xac0088113004d 0x35f41d280631ed2 0x8ec7f88715038e 0x38dc1c3837f05e2) (w 0x400380ff028a 0x3fc0148b2a8023 0xe2013c001000e 0x33c00a84af1cea)) (q (w 0x9c42481e30026 0x1d345558e0b0012 0x8941cb888f00a6 0x7400f80030022) (w 0x461bf800d0042 0x25040ca820b0045 0xe844a98b291c6e 0x252c7f88715074a)))) (q (q (q (w 0x25244a689510006 0x5141bf82f10022 0x4003800d01fe 0x3401e804a8023) (w 0x21dc0b38998801b 0x945644015801e 0x1c9c018401d82fe 0x30400a8163003a)) (q (w 0xfc010400d801a 0x246a00ac00f016e 0x22a00ec9710022 0x265c00e833504c6) (w 0x6bc062401d802a 0x2a043ff81cd070e 0x174417887710eee 0xb0c5fd401f800e))) (q (q (w 0xdbc1ca83af0592 0x24249801f0786 0x14c3a68aab0ba2 0xb6c00188811226) (w 0x24445848919072e 0xbc407f8011122a 0x3c1bf801d001a 0x2112004c001000e)) (q (w 0xdc00989570ea6 0xe5c5fd888b0cba 0xc4b485d10476 0x259c4b7890f0c92) (w 0x5400682f10012 0x260008007003a 0x2dd41c5801903a9 0x1ffc3e78d1b20a2))))) (q (q (q (q (w 0x2a043eb8ae50e5e 0x1dd43bb87791372 0x3fc16d87710ee6 0x4e00080070c92) (w 0xb241618ae91ef5 0xe5403d83af040e 0x14c00983c306de 0x25ec49c8397112a)) (q (w 0xcd400e82f11316 0x3c003800d015a 0x33541a140138002 0x1de43eb872f0f9e) (w 0xf0c08587730eea 0x44c045839f00e2 0x3fc009817d005a 0x2b400e800d05e2))) (q (q (w 0x4e00080070012 0x4c4b7817d058d 0x242a004c01d0012 0x34400489470022) (w 0x244a88c6900a6 0x1344a84009803a 0xffc004401192aa 0xc40298ac88027)) (q (w 0x4c006816d1332 0x222200ac00f0012 0x2594018839700a6 0x2e007800b02da) (w 0x3c1cb805b1131 0x1cc15488328033 0xc447888102e2 0x42c0298397000e)))) (q (q (q (w 0x5400580190062 0x24006816d05e2 0x2262005c0070026 0x53c05b83970256) (w 0x4c004800b002a 0x3c0048011001e 0x3c06e88768013 0x407f89708017)) (q (w 0x265c00181e7000e 0x36003800902c6 0x1c00080ff12dd 0x69449c80048023) (w 0x5e4568813f20b6 0x1cc43e6905102ee 0x2403c82f10bb6 0x44070896f000e))) (q (q (w 0x176c3988134800b 0x25f44b8800700f2 0x340b1800502fa 0x332006c0010012) (w 0x26142d7910114aa 0x2a043e78387218e 0x20143fc88030ef6 0x24643248b750076)) (q (w 0x44400b898b12f6 0x3437c886105e2 0x1c004896f099a 0x5d432840118002) (w 0x3400880ad10e6 0x198c1c380ae8023 0x2fec10589c30cc2 0x8ec82a87fb01ca)))))) (q (q (q (q (w 0x21b43248b750ba2 0xbc4435886f10be 0x400384cd10c2 0x81c0958aba8027) (w 0x4c32484cd20aa 0x374435886910da 0x109c008800306d6 0x4003800d0012)) (q (w 0x244a002c0050023 0x3fc7de80470036 0x4003837f05e2 0x255c021888a8027) (w 0x243c4b490cf072e 0x3c00184270026 0xc1b5815d000e 0x109c0068011000a))) (q (q (w 0x1600080070012 0x109c2b481ef0089 0x240b188731592 0x61c4b0400d800a) (w 0x2ac4274011932e 0x26141cb802f112a 0x25ec48c81c3028a 0x265c0088515002e)) (q (w 0x109c006816d050e 0x400380050012 0x1c0568122801b 0x1400689971592) (w 0xdac026800a801b 0x109c00080070006 0x2e00680050012 0x1344b280432321)))) (q (w 0x109c00780330b4a 0x4600680050012 0x1346bf815d1239 0x1c007800306d6) (w 0x3400580110002 0x48427000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h96 h106 h108 h120 h122 h123 h126 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z868 65) 85),Z1775,(R Z2620 u59 59)⟩,⟨⟨Z173,Z3945,Z173,Z173⟩,Z1030,(R u101 Z1933 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z443 65),(R Z4047 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,(R u121 Z2109 121),Z3321⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,(R Z1496 u94 94),(R Z2404 u15 15),Z3635⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,Z1813,Z2677⟩,⟨⟨Z191,Z3984,Z191,Z191⟩,(R u85 Z1073 85),(R u37 Z1974 37),(R u121 Z2944 121)⟩,⟨⟨(R u106 Z492 106),Z4080,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2195 u44 44) u59 59),Z3395⟩,⟨(R Z669 u69 69),(R u32 Z1554 32),(R u79 Z2428 79),Z3666⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3906,(R u1 Z90 1),(R u1 Z90 1)⟩,Z954,Z1854,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z332,Z4007,Z332,Z332⟩,(R u21 Z1133 21),(R u56 Z2019 56),(R u121 Z3144 121)⟩,⟨⟨Z520,Z4101,Z520,Z520⟩,Z1368,(R u101 Z2311 101),Z3508⟩,⟨(R u79 Z754 79),(R u32 (R u30 Z1608 30) 32),Z2481,Z3747⟩⟩,⟨⟨⟨Z139,Z3926,Z139,Z139⟩,Z984,(R u101 Z1892 101),(R u56 Z2812 56)⟩,⟨⟨Z394,Z4027,Z394,Z394⟩,(R u32 Z1187 32),Z2052,Z3247⟩,⟨⟨Z554,(R Z4130 u60 60),Z554,Z554⟩,Z1434,(R u106 Z2356 106),Z3572⟩,⟨(R u79 Z804 79),(R Z1737 u42 42),(R (R Z2565 u52 52) u58 58),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3835,(R u65 Z21 65),(R u65 Z21 65)⟩,Z894,Z1788,Z2630⟩,⟨⟨Z177,Z3951,Z177,Z177⟩,Z1039,(R u101 Z1937 101),(R u57 Z2923 57)⟩,⟨⟨Z455,Z4052,Z455,Z455⟩,(R u57 Z1251 57),(R u106 Z2161 106),Z3327⟩,⟨⟨(R Z613 u108 108),Z4153,(R Z613 u108 108),(R Z613 u108 108)⟩,(R u30 Z1507 30),Z2413,Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,Z928,Z1819,Z2687⟩,⟨⟨Z284,Z3992,Z284,Z284⟩,(R u30 (R u21 Z1078 21) 30),(R u101 Z1987 101),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u106 Z498 106),Z4086,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1328,(R (R Z2219 u108 108) u123 123),Z3418⟩,⟨Z702,(R u32 Z1562 32),(R (R Z2456 u44 44) u64 64),Z3680⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3911,(R u1 Z102 1),(R u1 Z102 1)⟩,Z962,Z1863,(R u56 Z2764 56)⟩,⟨⟨Z336,(R Z4013 u126 126),Z336,Z336⟩,(R u21 Z1144 21),(R u56 Z2025 56),(R u30 Z3178 30)⟩,⟨⟨Z532,Z4106,Z532,Z532⟩,Z1384,(R u101 Z2322 101),Z3514⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1672 1) 37),Z2485,Z3759⟩⟩,⟨⟨⟨Z151,Z3931,Z151,Z151⟩,Z992,(R u101 Z1898 101),Z2823⟩,⟨⟨Z400,(R Z4032 u126 126),Z400,Z400⟩,(R u32 Z1193 32),(R Z2061 u120 120),(R Z3259 u123 123)⟩,⟨⟨Z558,Z4134,Z558,Z558⟩,(R Z1441 u96 96),(R u106 Z2368 106),Z3578⟩,⟨(R u79 Z810 79),(R u106 Z1752 106),Z2583,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3861,(R u65 Z26 65),(R u65 Z26 65)⟩,Z899,Z1799,Z2639⟩,⟨⟨Z181,Z3955,Z181,Z181⟩,(R u21 Z1057 21),Z1957,(R u57 Z2927 57)⟩,⟨⟨Z470,Z4057,Z470,Z470⟩,(R u121 Z1271 121),(R (R u106 Z2168 106) u122 122),Z3337⟩,⟨⟨(R Z617 u108 108),(R Z4159 u126 126),(R Z617 u108 108),(R Z617 u108 108)⟩,(R u32 (R u30 Z1513 30) 32),(R u79 Z2417 79),Z3653⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3895,(R u65 Z66 65),(R u65 Z66 65)⟩,Z933,(R Z1841 u52 52),(R Z2695 u120 120)⟩,⟨⟨Z290,Z3998,Z290,Z290⟩,(R u85 Z1103 85),(R u101 Z1997 101),Z3105⟩,⟨⟨Z502,Z4090,Z502,Z502⟩,(R (R Z1339 u94 94) u122 122),Z2276,Z3436⟩,⟨Z715,(R u79 Z1591 79),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3718⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3916 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z970,(R Z1868 u108 108),(R u56 Z2768 56)⟩,⟨⟨(R Z349 u69 69),Z4017,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R u56 Z2030 56),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z543 79),(R Z4111 u60 60),(R u79 Z543 79),(R u79 Z543 79)⟩,(R Z1392 u123 123),Z2333,Z3521⟩,⟨(R u79 Z767 79),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3763⟩⟩,⟨⟨⟨Z157,Z3935,Z157,Z157⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1906 37),Z2850⟩,⟨⟨Z404,Z4037,Z404,Z404⟩,(R u56 (R u32 Z1200 32) 56),(R u57 Z2076 57),Z3296⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4139 u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R u30 (R u21 Z1452 21) 30),Z2382,Z3614⟩,⟨Z818,(R u106 Z1756 106),(R Z2592 u122 122),Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3874,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z920,Z1809,(R Z2645 u123 123)⟩,⟨⟨Z186,Z3960,Z186,Z186⟩,(R u85 Z1064 85),(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨⟨Z486,(R Z4062 u60 60),Z486,Z486⟩,Z1282,Z2188,Z3353⟩,⟨⟨(R u79 Z648 79),(R Z4166 u60 60),(R u79 Z648 79),(R u79 Z648 79)⟩,(R u30 Z1518 30),(R u79 Z2424 79),Z3660⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,Z944,Z1845,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z4002,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1112 85),Z2009,(R u57 Z3117 57)⟩,⟨⟨Z506,(R Z4097 u60 60),Z506,Z506⟩,(R (R Z1363 u28 28) u59 59),Z2299,Z3488⟩,⟨(R Z721 u94 94),Z1597,Z2471,Z3724⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3921,(R u65 Z127 65),(R u65 Z127 65)⟩,Z980,(R u37 (R Z1888 u5 5) 37),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z383,Z4022,Z383,Z383⟩,(R u85 Z1170 85),Z2044,Z3239⟩,⟨⟨Z547,Z4125,Z547,Z547⟩,Z1424,Z2345,Z3560⟩,⟨(R u79 Z773 79),Z1724,Z2551,Z3778⟩⟩,⟨⟨⟨Z161,Z3941,Z161,Z161⟩,Z1020,(R u37 Z1911 37),(R Z2856 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4042,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1220,(R u121 (R u106 Z2096 106) 121),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4143,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u85 Z1487 85),Z2388,Z3618⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,(R (R Z2615 u52 52) u59 59),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R u65 Z873 65) 85),Z1782,Z2621⟩,⟨⟨Z174,Z3947,Z174,Z174⟩,Z1031,(R u101 Z1934 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z4048 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1239 57),(R u106 Z2148 106),Z3322⟩,⟨⟨Z603,Z4149,Z603,Z603⟩,(R u32 (R u30 Z1501 30) 32),Z2409,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,Z925,Z1814,Z2681⟩,⟨⟨Z192,Z3985,Z192,Z192⟩,(R u85 (R Z1075 u69 69) 85),Z1983,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u106 Z495 106),Z4083,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1316,(R Z2196 u59 59),Z3399⟩,⟨Z671,(R u32 Z1557 32),Z2429,Z3668⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3908,(R u1 Z91 1),(R u1 Z91 1)⟩,Z956,Z1856,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z333,Z4008,Z333,Z333⟩,(R u21 Z1140 21),Z2020,(R u121 Z3150 121)⟩,⟨⟨Z521,Z4102,Z521,Z521⟩,Z1369,(R u101 Z2316 101),Z3509⟩,⟨(R u79 Z756 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2482 u108 108),Z3752⟩⟩,⟨⟨⟨Z141,Z3927,Z141,Z141⟩,Z985,(R u101 Z1894 101),(R u56 Z2813 56)⟩,⟨⟨Z395,Z4028,Z395,Z395⟩,(R u56 Z1189 56),Z2055,Z3251⟩,⟨⟨(R u79 Z555 79),(R Z4131 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1435,Z2359,Z3574⟩,⟨(R u79 Z805 79),(R u106 Z1749 106),(R (R Z2567 u52 52) u58 58),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,Z896,Z1796,Z2632⟩,⟨⟨Z178,Z3952,Z178,Z178⟩,Z1040,(R u101 Z1938 101),(R u57 Z2924 57)⟩,⟨⟨Z459,Z4053,Z459,Z459⟩,Z1256,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3328⟩,⟨⟨(R Z614 u108 108),(R Z4156 u60 60),(R Z614 u108 108),(R Z614 u108 108)⟩,(R u30 Z1510 30),Z2414,Z3649⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,Z929,Z1822,Z2688⟩,⟨⟨Z285,Z3993,Z285,Z285⟩,(R u21 Z1080 21),(R u101 Z1988 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z499,Z4087,Z499,Z499⟩,(R (R Z1336 u94 94) u122 122),(R (R Z2220 u108 108) u123 123),Z3432⟩,⟨Z706,Z1566,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3690⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3912,(R u1 Z103 1),(R u1 Z103 1)⟩,Z967,(R Z1865 u108 108),(R u56 Z2765 56)⟩,⟨⟨(R u79 Z343 79),(R Z4014 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1156 85),Z2026,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u79 Z539 79),Z4107,(R u79 Z539 79),(R u79 Z539 79)⟩,(R Z1389 u123 123),Z2325,Z3515⟩,⟨(R u79 Z762 79),(R u37 (R u1 Z1677 1) 37),(R Z2486 u108 108),Z3760⟩⟩,⟨⟨⟨Z154,Z3932,Z154,Z154⟩,Z995,(R u101 Z1901 101),Z2824⟩,⟨⟨Z401,Z4033,Z401,Z401⟩,(R u56 Z1195 56),(R Z2062 u120 120),(R Z3260 u123 123)⟩,⟨⟨Z562,Z4135,Z562,Z562⟩,(R Z1445 u96 96),Z2370,Z3579⟩,⟨(R u79 Z812 79),(R u106 Z1753 106),(R Z2588 u122 122),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,Z903,Z1800,(R Z2641 u123 123)⟩,⟨⟨Z182,Z3956,Z182,Z182⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R u57 Z2928 57)⟩,⟨⟨Z471,Z4058,Z471,Z471⟩,(R u121 Z1274 121),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3339⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4160,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u32 (R u30 Z1514 30) 32),(R u79 Z2418 79),Z3654⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3896,(R u65 Z67 65),(R u65 Z67 65)⟩,Z936,(R (R Z1842 u44 44) u52 52),(R Z2696 u120 120)⟩,⟨⟨Z291,Z3999,Z291,Z291⟩,(R u85 Z1106 85),(R u101 Z1998 101),(R u57 Z3106 57)⟩,⟨⟨(R u106 Z503 106),Z4092,(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R Z1340 u94 94) u122 122),(R u37 Z2278 37),Z3437⟩,⟨(R Z718 u94 94),Z1592,Z2464,Z3719⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3917,(R u65 Z117 65),(R u65 Z117 65)⟩,Z971,(R Z1869 u108 108),Z2770⟩,⟨⟨Z353,Z4018,Z353,Z353⟩,(R u85 Z1166 85),(R u56 Z2031 56),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 Z544 79),(R Z4112 u126 126),(R u79 Z544 79),(R u79 Z544 79)⟩,(R Z1393 u123 123),Z2339,Z3522⟩,⟨(R u79 Z769 79),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3764⟩⟩,⟨⟨⟨Z158,(R Z3937 u60 60),Z158,Z158⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1907 37),Z2851⟩,⟨⟨Z405,Z4038,Z405,Z405⟩,(R u56 Z1201 56),(R u57 Z2080 57),(R (R (R Z3312 u96 96) u120 120) u126 126)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4140,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R u30 (R u21 Z1456 21) 30),Z2383,Z3615⟩,⟨Z821,(R u106 Z1758 106),(R Z2593 u122 122),Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,Z921,Z1810,(R Z2646 u123 123)⟩,⟨⟨Z187,Z3981,Z187,Z187⟩,(R u85 Z1066 85),(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨⟨Z488,(R Z4063 u126 126),Z488,Z488⟩,Z1288,(R (R Z2191 u44 44) u59 59),Z3359⟩,⟨⟨Z651,(R Z4167 u126 126),Z651,Z651⟩,(R u30 Z1519 30),Z2425,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,Z945,Z1847,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z300,Z4003,Z300,Z300⟩,(R Z1128 u94 94),Z2011,(R u57 Z3118 57)⟩,⟨⟨Z512,(R Z4098 u60 60),Z512,Z512⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2304 101),Z3500⟩,⟨(R Z722 u94 94),(R u79 Z1598 79),Z2475,Z3733⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3922,(R u65 Z128 65),(R u65 Z128 65)⟩,Z981,(R u101 Z1889 101),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z386,Z4024,Z386,Z386⟩,(R u85 Z1171 85),Z2046,Z3241⟩,⟨⟨Z548,Z4126,Z548,Z548⟩,Z1428,Z2349,Z3564⟩,⟨(R u79 Z774 79),Z1725,Z2560,Z3780⟩⟩,⟨⟨⟨Z163,Z3942,Z163,Z163⟩,Z1023,(R u37 Z1913 37),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z437 65),Z4043,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1230 u96 96) u120 120),(R u121 (R u106 Z2100 106) 121),Z3317⟩,⟨⟨Z594,(R Z4145 u60 60),Z594,Z594⟩,(R u85 Z1488 85),Z2390,Z3619⟩,⟨(R u21 (R u1 Z847 1) 21),Z1771,(R (R Z2616 u52 52) u59 59),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3832,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z875 65) 85),Z1785,Z2623⟩,⟨⟨Z175,Z3948,Z175,Z175⟩,Z1036,(R u101 Z1935 101),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4049,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1245 57),(R u106 Z2150 106),Z3323⟩,⟨⟨Z605,(R Z4151 u60 60),Z605,Z605⟩,(R u32 (R u30 Z1503 30) 32),Z2411,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,Z926,Z1817,Z2682⟩,⟨⟨Z193,Z3986,Z193,Z193⟩,Z1076,(R u101 Z1985 101),Z3096⟩,⟨⟨Z496,Z4084,Z496,Z496⟩,Z1317,Z2214,Z3415⟩,⟨(R u30 Z690 30),(R u32 Z1558 32),Z2435,Z3670⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3909,(R u1 Z92 1),(R u1 Z92 1)⟩,Z957,Z1857,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u79 Z334 79),(R Z4011 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1142 21),Z2022,(R Z3155 u126 126)⟩,⟨⟨Z522,Z4104,Z522,Z522⟩,Z1373,(R u101 Z2317 101),Z3510⟩,⟨(R u79 Z757 79),Z1659,(R Z2483 u108 108),Z3756⟩⟩,⟨⟨⟨Z149,Z3928,Z149,Z149⟩,Z989,(R u101 Z1895 101),(R u56 Z2814 56)⟩,⟨⟨Z397,Z4029,Z397,Z397⟩,(R u32 Z1190 32),(R Z2058 u120 120),Z3252⟩,⟨⟨(R u79 Z556 79),Z4132,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1436,(R u106 Z2362 106),Z3575⟩,⟨(R u79 Z807 79),Z1750,Z2571,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R u65 Z23 65),(R u65 Z23 65)⟩,Z897,Z1797,Z2633⟩,⟨⟨Z179,Z3953,Z179,Z179⟩,Z1041,(R u101 Z1939 101),(R u57 Z2925 57)⟩,⟨⟨Z460,Z4055,Z460,Z460⟩,(R u121 Z1265 121),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3331⟩,⟨⟨(R Z615 u108 108),(R Z4157 u60 60),(R Z615 u108 108),(R Z615 u108 108)⟩,(R u32 (R u30 Z1511 30) 32),(R u79 Z2415 79),Z3651⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,Z930,(R (R Z1839 u44 44) u52 52),Z2689⟩,⟨⟨Z287,Z3994,Z287,Z287⟩,(R u30 (R u21 Z1081 21) 30),(R u101 Z1995 101),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨(R u106 Z500 106),Z4088,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R Z1337 u94 94) u122 122),(R (R Z2221 u108 108) u123 123),Z3433⟩,⟨Z708,Z1571,(R (R Z2459 u16 16) u64 64),Z3691⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3913,(R u1 Z104 1),(R u1 Z104 1)⟩,Z968,(R Z1866 u108 108),(R u56 Z2766 56)⟩,⟨⟨(R u79 Z344 79),Z4015,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1157 85),(R u56 Z2028 56),Z3211⟩,⟨⟨Z541,Z4108,Z541,Z541⟩,(R Z1390 u123 123),Z2329,Z3517⟩,⟨(R u79 Z763 79),(R u37 (R u1 Z1678 1) 37),(R Z2487 u108 108),Z3761⟩⟩,⟨⟨⟨Z155,Z3933,Z155,Z155⟩,(R Z1010 u28 28),(R u101 (R Z1904 u69 69) 101),Z2832⟩,⟨⟨Z402,Z4034,Z402,Z402⟩,(R u56 (R u32 Z1197 32) 56),(R Z2063 u120 120),(R Z3262 u123 123)⟩,⟨⟨Z565,Z4136,Z565,Z565⟩,(R Z1446 u96 96),(R u106 Z2373 106),Z3610⟩,⟨Z814,Z1754,(R Z2589 u122 122),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,Z904,Z1801,(R Z2642 u123 123)⟩,⟨⟨Z183,(R Z3958 u60 60),Z183,Z183⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z473,Z4059,Z473,Z473⟩,(R u121 Z1277 121),Z2170,Z3341⟩,⟨⟨(R u79 Z645 79),Z4161,(R u79 Z645 79),(R u79 Z645 79)⟩,(R u32 (R u30 Z1515 30) 32),Z2420,Z3656⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3899,(R u65 Z68 65),(R u65 Z68 65)⟩,Z941,(R (R Z1843 u44 44) u52 52),Z2700⟩,⟨⟨Z293,Z4000,Z293,Z293⟩,(R u85 Z1108 85),(R u101 Z1999 101),(R u57 Z3111 57)⟩,⟨⟨(R u106 Z504 106),Z4093,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1341,(R u37 Z2281 37),Z3439⟩,⟨Z719,(R u79 Z1595 79),Z2465,Z3721⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3918,(R u65 Z118 65),(R u65 Z118 65)⟩,Z972,(R Z1870 u108 108),Z2778⟩,⟨⟨Z372,Z4020,Z372,Z372⟩,(R u85 Z1167 85),Z2033,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 Z545 79),Z4113,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1422,Z2343,Z3524⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1704 65) 101),Z2537,Z3775⟩⟩,⟨⟨⟨Z159,(R Z3938 u126 126),Z159,Z159⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1908 37),Z2852⟩,⟨⟨Z406,Z4040,Z406,Z406⟩,(R u56 (R u32 Z1202 32) 56),(R u57 Z2083 57),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4141,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1462 21),Z2385,Z3616⟩,⟨(R Z829 u96 96),Z1761,Z2594,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,Z922,Z1811,Z2675⟩,⟨⟨Z188,Z3982,Z188,Z188⟩,(R u85 Z1068 85),(R u37 Z1971 37),(R u121 Z2942 121)⟩,⟨⟨(R u106 Z489 106),Z4064,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u30 Z1294 30),(R (R Z2193 u44 44) u59 59),Z3378⟩,⟨(R u79 Z656 79),(R u30 Z1520 30),(R u79 Z2426 79),Z3663⟩⟩,⟨⟨⟨Z87,Z3904,Z87,Z87⟩,Z946,Z1848,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4004,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1130 21),Z2016,(R u57 Z3124 57)⟩,⟨⟨Z515,(R Z4099 u126 126),Z515,Z515⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2307 101),Z3501⟩,⟨(R Z723 u94 94),(R u79 Z1599 79),Z2476,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3923,(R u65 Z129 65),(R u65 Z129 65)⟩,Z982,(R u101 Z1890 101),Z2806⟩,⟨⟨Z391,Z4025,Z391,Z391⟩,Z1180,Z2048,Z3245⟩,⟨⟨(R u79 Z550 79),Z4127,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1429,(R Z2351 u42 42),Z3568⟩,⟨(R u79 Z775 79),Z1728,(R (R Z2562 u52 52) u58 58),Z3782⟩⟩,⟨⟨⟨Z164,Z3943,Z164,Z164⟩,Z1025,Z1931,(R u56 Z2869 56)⟩,⟨⟨(R u65 Z440 65),Z4044,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1233 u96 96) u120 120),(R u121 Z2102 121),Z3318⟩,⟨⟨Z596,(R Z4146 u126 126),Z596,Z596⟩,(R u85 Z1490 85),Z2394,Z3620⟩,⟨(R u21 (R u1 Z849 1) 21),Z1773,(R (R Z2618 u52 52) u59 59),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3833,(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,Z1787,Z2626⟩,⟨⟨Z176,Z3949,Z176,Z176⟩,Z1038,(R u101 Z1936 101),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4051,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1248 57),(R u106 Z2152 106),Z3325⟩,⟨⟨Z612,(R Z4152 u126 126),Z612,Z612⟩,(R u32 (R u30 Z1504 30) 32),(R u79 Z2412 79),Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,Z927,Z1818,Z2683⟩,⟨⟨(R Z268 u5 5),Z3991,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z497,Z4085,Z497,Z497⟩,Z1322,(R (R Z2217 u108 108) u123 123),Z3417⟩,⟨Z698,(R u32 Z1560 32),Z2437,Z3675⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3910,(R u1 Z100 1),(R u1 Z100 1)⟩,Z959,Z1860,Z2753⟩,⟨⟨(R u79 Z335 79),(R Z4012 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1143 21),(R u56 Z2023 56),(R u30 Z3168 30)⟩,⟨⟨Z528,Z4105,Z528,Z528⟩,Z1375,(R u101 Z2320 101),Z3512⟩,⟨(R u79 Z758 79),(R u37 (R u1 Z1666 1) 37),(R Z2484 u108 108),Z3758⟩⟩,⟨⟨⟨Z150,Z3930,Z150,Z150⟩,Z990,(R u101 Z1896 101),(R u56 Z2815 56)⟩,⟨⟨Z399,(R Z4031 u60 60),Z399,Z399⟩,(R u56 (R u32 Z1191 32) 56),(R Z2060 u120 120),(R Z3258 u123 123)⟩,⟨⟨(R u79 Z557 79),Z4133,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1440,(R u106 Z2366 106),Z3577⟩,⟨(R u79 Z808 79),Z1751,Z2577,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z898,Z1798,Z2636⟩,⟨⟨Z180,Z3954,Z180,Z180⟩,(R u21 Z1044 21),(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨Z462,Z4056,Z462,Z462⟩,(R u121 Z1268 121),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3333⟩,⟨⟨(R Z616 u108 108),(R Z4158 u126 126),(R Z616 u108 108),(R Z616 u108 108)⟩,(R u32 (R u30 Z1512 30) 32),Z2416,Z3652⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,Z932,(R Z1840 u44 44),Z2693⟩,⟨⟨Z288,Z3997,Z288,Z288⟩,(R u30 (R u21 Z1085 21) 30),(R u101 Z1996 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u106 Z501 106),Z4089,(R u106 Z501 106),(R u106 Z501 106)⟩,(R Z1338 u122 122),(R Z2222 u123 123),Z3434⟩,⟨Z712,(R Z1579 u15 15),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3716⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3915 u60 60),(R u65 Z115 65),(R u65 Z115 65)⟩,Z969,Z1867,(R u56 Z2767 56)⟩,⟨⟨(R u79 Z346 79),Z4016,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1158 85),Z2029,Z3231⟩,⟨⟨Z542,Z4109,Z542,Z542⟩,(R Z1391 u123 123),Z2332,Z3519⟩,⟨(R u79 Z766 79),(R u101 (R u65 Z1692 65) 101),Z2488,Z3762⟩⟩,⟨⟨⟨Z156,Z3934,Z156,Z156⟩,(R (R Z1011 u28 28) u52 52),Z1905,Z2849⟩,⟨⟨Z403,Z4036,Z403,Z403⟩,(R u32 Z1199 32),Z2064,(R Z3263 u123 123)⟩,⟨⟨Z567,(R Z4138 u60 60),Z567,Z567⟩,(R u30 (R u21 Z1449 21) 30),(R Z2379 u126 126),Z3613⟩,⟨Z816,(R u106 Z1755 106),(R Z2591 u122 122),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,Z908,Z1808,(R Z2644 u123 123)⟩,⟨⟨Z185,(R Z3959 u126 126),Z185,Z185⟩,(R u85 Z1062 85),(R u37 Z1960 37),(R u121 Z2939 121)⟩,⟨⟨(R Z484 u42 42),Z4060,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1280 121),Z2181,Z3351⟩,⟨⟨(R u79 Z647 79),(R (R Z4165 u60 60) u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,(R u32 (R u30 Z1516 30) 32),(R u79 Z2421 79),Z3658⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,Z943,(R (R Z1844 u44 44) u52 52),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z296 u69 69),Z4001,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u57 Z3112 57)⟩,⟨⟨(R u106 Z505 106),Z4094,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1358,(R u37 Z2284 37),Z3447⟩,⟨(R Z720 u94 94),(R u79 Z1596 79),Z2469,Z3722⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3920,(R u65 Z126 65),(R u65 Z126 65)⟩,Z979,(R u37 Z1875 37),Z2798⟩,⟨⟨(R Z378 u16 16),Z4021,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1168 85),Z2042,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z546,Z4124,Z546,Z546⟩,Z1423,Z2344,Z3525⟩,⟨(R u79 Z772 79),Z1712,Z2541,Z3776⟩⟩,⟨⟨⟨Z160,Z3939,Z160,Z160⟩,Z1017,(R u37 Z1910 37),(R Z2855 u120 120)⟩,⟨⟨(R u1 Z408 1),Z4041,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1214,(R u121 (R u106 Z2093 106) 121),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4142,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R u85 Z1484 85),Z2387,Z3617⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,Z2613,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,Z923,Z1812,Z2676⟩,⟨⟨Z190,Z3983,Z190,Z190⟩,(R u85 Z1069 85),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨⟨Z491,Z4079,Z491,Z491⟩,(R u30 Z1305 30),(R (R Z2194 u44 44) u59 59),Z3388⟩,⟨(R u79 Z657 79),Z1553,(R u79 Z2427 79),Z3665⟩⟩,⟨⟨⟨Z88,Z3905,Z88,Z88⟩,Z953,Z1851,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z331 79),Z4006,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1131 21),(R u56 Z2017 56),(R u121 Z3143 121)⟩,⟨⟨Z516,(R Z4100 u126 126),Z516,Z516⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2310 101),Z3505⟩,⟨(R u79 Z753 79),(R Z1601 u96 96),Z2477,Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3924,(R u65 Z130 65),(R u65 Z130 65)⟩,Z983,(R u101 Z1891 101),(R u56 Z2811 56)⟩,⟨⟨Z392,Z4026,Z392,Z392⟩,Z1182,Z2050,Z3246⟩,⟨⟨(R u79 Z551 79),Z4128,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1430,(R Z2354 u42 42),Z3570⟩,⟨(R u79 Z776 79),(R Z1734 u42 42),(R (R Z2563 u52 52) u58 58),Z3783⟩⟩,⟨⟨⟨Z172,Z3944,Z172,Z172⟩,Z1029,(R u101 Z1932 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4045,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1234 u96 96) u120 120),(R u121 Z2106 121),Z3319⟩,⟨⟨Z597,Z4147,Z597,Z597⟩,(R u85 Z1493 85),Z2399,Z3632⟩,⟨(R u85 (R u65 Z862 65) 85),Z1774,(R (R Z2619 u52 52) u59 59),Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
