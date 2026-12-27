import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2695529 : Store4 := (node (node (node (node (node (lf 57349) (lf 11142328842871013425166) (lf 14698569883) (lf 3457297)) (node (lf 13892722831) (lf 170427993604118) (lf 1603336999258325028) (lf 3227973)) (node (lf 12684796045) (lf 125907840311429) (lf 7584211047) (lf 3211631)) (node (lf 10846928735012546469894) (lf 16040845519) (lf 3080313) (lf 138550545711156))) (node (node (lf 10000343173) (lf 3288702993) (lf 53332690034775) (lf 3326235)) (node (lf 10134659219) (lf 136901614297257) (lf 131407143526567) (lf 3293515)) (node (lf 14966841499) (lf 126457663250566) (lf 62129856946257) (lf 3424633)) (node (lf 26940786663433) (lf 123709085573265) (lf 16846119099) (lf 123159664394326))) (node (node (lf 11208302727) (lf 3959857203) (lf 1843297) (lf 3244331)) (node (lf 3691175943) (lf 16845856923) (lf 132506789388457) (lf 3293533)) (node (lf 15100813457) (lf 1679437) (lf 8892402629997261095088) (lf 3408255)) (node (lf 8560081976655523119240) (lf 119861130453138) (lf 1139548160517701820) (lf 8560081976655523119240))) (node (node (lf 2751602697) (lf 1387141674136125460) (lf 9445746397716005191888) (lf 3424567)) (node (lf 2214764553) (lf 16980091061) (lf 13429734148748914294828) (lf 3342691)) (node (lf 99517145063557) (lf 8707854109071898083468) (lf 2056403) (lf 1376296)) (node (lf 7315234853) (lf 9076798002144061472918) (lf 3219847) (lf 7315234853)))) (node (node (node (lf 1204359) (lf 12819226791) (lf 68725987057755) (lf 3227925)) (node (lf 82209907429036952849072136) (lf 101717107859607) (lf 1044961022799544484) (lf 3293511)) (node (lf 990895282853200012) (lf 6912860231) (lf 7449927759) (lf 3342703)) (node (lf 96218610196615) (lf 6510223439) (lf 1153058410315186392) (lf 125356540198966))) (node (node (lf 13221601413) (lf 62125695639569) (lf 6510338127) (lf 3211559)) (node (lf 14161240211) (lf 136351858458792) (lf 9076870068535266394278) (lf 3211601)) (node (lf 999903581619568790) (lf 180325276237892) (lf 1657386792662171696) (lf 3539321)) (node (lf 1333088032240467976) (lf 132505178579089) (lf 1711436586065690716) (lf 136353804124246))) (node (node (lf 11208417415) (lf 11289668611578937106450) (lf 1585320401457348640) (lf 3457327)) (node (lf 47832446984199) (lf 8389107771) (lf 1117024664621465768) (lf 3277151)) (node (lf 29139809902597) (lf 5436448781) (lf 1007715) (lf 3539327)) (node (lf 385069) (lf 1540282755446358086) (lf 25636585566) (lf 385069))) (node (node (lf 92918464454791) (lf 103916265447589) (lf 9445746397715736690848) (lf 3359035)) (node (lf 153933775536136) (lf 12819292335) (lf 132507057823949) (lf 3457381)) (node (lf 125906229502117) (lf 6375989319) (lf 1728691) (lf 126455112319016)) (node (lf 15906250925) (lf 16644776150) (lf 3293443) (lf 15906250925)))) (node (node (node (lf 2483101701) (lf 16040583343) (lf 139103322218715) (lf 3326231)) (node (lf 6493974569610265067656) (lf 7010591510958326464662) (lf 61029808136231) (lf 3424585)) (node (lf 10805764239) (lf 56630687948871) (lf 132507192058063) (lf 3457393)) (node (lf 127004935774343) (lf 7583965261) (lf 2056315) (lf 138550679928886))) (node (node (lf 7231862348606289805445) (lf 132503030849705) (lf 123710025195735) (lf 3375401)) (node (lf 3556941829) (lf 11585104750433446281242) (lf 9076870067985174806694) (lf 3359063)) (node (lf 1318945) (lf 180325276237832) (lf 141303419363565) (lf 3391869)) (node (lf 101716705222823) (lf 1080978823360118928) (lf 141304224768189) (lf 126459138850916))) (node (node (lf 1122313) (lf 12550856883) (lf 123710025179345) (lf 3227955)) (node (lf 118209782145171) (lf 8389107757) (lf 62129722662989) (lf 3375457)) (node (lf 55528357404677) (lf 7315496973) (lf 811059) (lf 123154966773776)) (node (lf 1532077) (lf 119311441748167) (lf 141304224686305) (lf 1532077))) (node (node (lf 1155085) (lf 828761849185206420) (lf 194620404039779) (lf 3375425)) (node (lf 1794203) (lf 21475328032) (lf 139104127590605) (lf 3408231)) (node (lf 1368103) (lf 6375989263) (lf 16712130743) (lf 100067638165556)) (node (lf 15906349229) (lf 6376087635) (lf 3449251) (lf 15906349229)))) (node (node (node (lf 4630683653) (lf 62125695688745) (lf 15101305037) (lf 3473689)) (node (lf 7674638256168252850312) (lf 9076653869361651826838) (lf 1612349146650951718) (lf 3162443)) (node (lf 12819062935) (lf 118211393151111) (lf 131957436235950) (lf 3391859)) (node (lf 819750800968704134) (lf 6510223377) (lf 1007707) (lf 1884262))) (node (node (lf 2617434119) (lf 132503030833297) (lf 15101321423) (lf 3506473)) (node (lf 98966046916740) (lf 12819325107) (lf 136905372803303) (lf 3490135)) (node (lf 6509830161) (lf 1695949) (lf 141303419347153) (lf 3506557)) (node (lf 128105521225897) (lf 1522266157846519826) (lf 141304224653501) (lf 138553901154406))) (node (node (lf 1140924421) (lf 1482805) (lf 123709890961569) (lf 3473717)) (node (lf 118209782145159) (lf 139100906021045) (lf 62129722466349) (lf 3490145)) (node (lf 10773348927599370608644) (lf 14832738501) (lf 2023651) (lf 136349106503696)) (node (lf 3288703013) (lf 9076798002144061571270) (lf 141303889133792) (lf 3288703013))) (node (node (lf 13758505101) (lf 30239992635415) (lf 59930162274341) (lf 3506497)) (node (lf 14832328853) (lf 6778626117) (lf 1080994217999302828) (lf 3539303)) (node (lf 56628540153895) (lf 16040730831) (lf 2039929) (lf 125356405981236)) (node (lf 3288719399) (lf 16846135515) (lf 3383707) (lf 3288719399))))) (node (node (node (node (lf 141838207991812) (lf 11879702695) (lf 16846119067) (lf 3490065)) (node (lf 927837190414786694) (lf 101717107957927) (lf 1603340847750348836) (lf 3293509)) (node (lf 846764701211852940) (lf 13691822212) (lf 62129856897103) (lf 3244399)) (node (lf 10847144907794660253702) (lf 16040714383) (lf 3080313) (lf 1490998))) (node (node (lf 11074084997) (lf 7583703085) (lf 6510338139) (lf 3178789)) (node (lf 10403094675) (lf 136901614280873) (lf 127008828350631) (lf 3342667)) (node (lf 14966841487) (lf 5436399685) (lf 62129856946225) (lf 3449251)) (node (lf 26940786647049) (lf 132505178595473) (lf 138555311210682) (lf 125358687682646))) (node (node (lf 13355786375) (lf 3557187603) (lf 53332690051153) (lf 3260715)) (node (lf 5838659591) (lf 9224227824150620029082) (lf 136904835899561) (lf 3342685)) (node (lf 1351717) (lf 5436448837) (lf 9445818464107209818288) (lf 3441023)) (node (lf 8560118005452542083208) (lf 1761367) (lf 1153060608667254972) (lf 8560118005452542083208))) (node (node (lf 139273) (lf 1387137825643986964) (lf 8302034753247350751392) (lf 3473719)) (node (lf 153933775552532) (lf 16980091053) (lf 13429788193594314162220) (lf 3375461)) (node (lf 125906229469349) (lf 5436465223) (lf 2056371) (lf 117659019165736)) (node (lf 7315365933) (lf 9076798001593970114710) (lf 3227907) (lf 7315365933)))) (node (node (node (lf 9798992004) (lf 11745419407) (lf 68725987057741) (lf 3277077)) (node (lf 82209907429036952849055752) (lf 105015642841255) (lf 1062975421309026468) (lf 3342663)) (node (lf 990895282450497676) (lf 6912925767) (lf 7449927727) (lf 3375473)) (node (lf 127005338443943) (lf 7583965263) (lf 1153058410315186360) (lf 126456051843126))) (node (node (lf 11074183301) (lf 7583703057) (lf 6376087639) (lf 3227943)) (node (lf 7748434236364146507923) (lf 1531963) (lf 8781695141208057757862) (lf 3162451)) (node (lf 999903581619568782) (lf 1477224662940811272) (lf 13577312605488510795824) (lf 3187075)) (node (lf 1333091880732508168) (lf 132506252353681) (lf 1711436586065690684) (lf 138552827412566))) (node (node (lf 13355901063) (lf 12282405043) (lf 1585320401457250336) (lf 3178801)) (node (lf 10256777044238822162438) (lf 68723570860085) (lf 1117024664621449384) (lf 3293535)) (node (lf 55528894308389) (lf 6241755205) (lf 1007699) (lf 92368640737296)) (node (lf 483373) (lf 1540282755446358038) (lf 25636487262) (lf 483373))) (node (node (lf 92918464454789) (lf 101716973625493) (lf 9445746396616225063072) (lf 3391803)) (node (lf 155037179535378) (lf 105015844192430) (lf 132507057823917) (lf 3506533)) (node (lf 125906229436549) (lf 7449731143) (lf 1126035161941164210) (lf 131952670539816)) (node (lf 12684992677) (lf 16644833497) (lf 3326211) (lf 12684992677)))) (node (node (node (lf 4630585349) (lf 16040452239) (lf 15101305051) (lf 3375385)) (node (lf 7674566190327676371080) (lf 9076653869361651925158) (lf 1612349146651181126) (lf 3457353)) (node (lf 12819112087) (lf 56630687883271) (lf 132507192058031) (lf 3482023)) (node (lf 127005875364007) (lf 62128917192781) (lf 1024123) (lf 1753174))) (node (node (lf 1543577607) (lf 132503030849681) (lf 15101321435) (lf 3408169)) (node (lf 1243022085866012676) (lf 12819341499) (lf 132506789404901) (lf 3408215)) (node (lf 270353) (lf 180325276221448) (lf 132507192107217) (lf 3416479)) (node (lf 101716168335497) (lf 1728595) (lf 139105067180253) (lf 136354743648356))) (node (node (lf 2751537159) (lf 12282388627) (lf 141302345490649) (lf 3375413)) (node (lf 12282159239) (lf 68723570810925) (lf 62129722662957) (lf 3408225)) (node (lf 55528894275589) (lf 14027432133) (lf 679987) (lf 125353990062096)) (node (lf 1532079) (lf 122610110881991) (lf 141303956250849) (lf 1532079))) (node (node (lf 1207006484530044932) (lf 846776247694688404) (lf 15504023779) (lf 3408193)) (node (lf 14698111123) (lf 21475229728) (lf 139104127590573) (lf 3424615)) (node (lf 30239724216359) (lf 7449731087) (lf 16577781975) (lf 1474612)) (node (lf 15906218125) (lf 8255168603) (lf 3457285) (lf 15906218125)))) (node (node (node (lf 4630814725) (lf 7583703087) (lf 16980386013) (lf 3490073)) (node (lf 7674638256168252833928) (lf 9076653868811560468630) (lf 131407277777063) (lf 3195211)) (node (lf 14966546583) (lf 127007486173319) (lf 131957436039342) (lf 3252619)) (node (lf 1035923583082487942) (lf 7583965201) (lf 1007675) (lf 1966192))) (node (node (lf 4764917767) (lf 132503030800529) (lf 14967070935) (lf 3522857)) (node (lf 1237015) (lf 12819325083) (lf 132506789404841) (lf 3539287)) (node (lf 1319057) (lf 1794253) (lf 141303419347121) (lf 3539325)) (node (lf 128105521160329) (lf 14698602707) (lf 1153060609606910172) (lf 136355548954736))) (node (node (lf 2751537157) (lf 29140480991253) (lf 141302345441489) (lf 3522869)) (node (lf 2214780949) (lf 16980091067) (lf 68726792429645) (lf 3514795)) (node (lf 99517413531813) (lf 15906480325) (lf 2023635) (lf 138548129792016)) (node (lf 4094042157) (lf 8191327264458147414166) (lf 3162371) (lf 4094042157))) (node (node (lf 1216014783430647814) (lf 170427993702438) (lf 1603340847750594628) (lf 3522881)) (node (lf 12684845197) (lf 5167947781) (lf 1135039063399170220) (lf 3178861)) (node (lf 56627600613383) (lf 14966972615) (lf 3080313) (lf 126455917625396)) (node (lf 7449485359) (lf 14967070931) (lf 3293453) (lf 7449485359))))) (node (node (node (node (lf 1106053) (lf 12819243183) (lf 9224371956933029675162) (lf 3522833)) (node (lf 44533509398537) (lf 105015777091751) (lf 1062977070778040516) (lf 3342661)) (node (lf 990879889287708812) (lf 1630279) (lf 7584211023) (lf 3285391)) (node (lf 10847144912193109417990) (lf 8781650092566125265038) (lf 3080313) (lf 117659958689846))) (node (node (lf 13221568645) (lf 3288670225) (lf 53332690001999) (lf 3309861)) (node (lf 14161191059) (lf 101717040857256) (lf 131407143297191) (lf 3359055)) (node (lf 855771900466610318) (lf 4765294601) (lf 62129856716849) (lf 3473785)) (node (lf 10920688686960707141640) (lf 132506252353741) (lf 2072701) (lf 126458199326806))) (node (node (lf 11208351879) (lf 3959873587) (lf 53332689952801) (lf 3309867)) (node (lf 5838921751) (lf 1548349) (lf 136905372803241) (lf 3211615)) (node (lf 29140078370853) (lf 6241787981) (lf 9445818464106941382832) (lf 3473791)) (node (lf 8560118009301034123400) (lf 52232641470535) (lf 210014909087838) (lf 8560118009301034123400))) (node (node (lf 2751602697) (lf 1387141674136010772) (lf 9445746397716005191840) (lf 3506487)) (node (lf 153933104447496) (lf 1135011022429913260) (lf 13429788191944442740780) (lf 3391845)) (node (lf 125905424130181) (lf 6376005711) (lf 1859795) (lf 123156577386536)) (node (lf 11879686309) (lf 136904298930391) (lf 3252619) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 16040452263) (lf 1567305453124927564) (lf 3227927)) (node (lf 114908697059469) (lf 100617327796375) (lf 1062977070777794724) (lf 3375433)) (node (lf 990895282853150860) (lf 5839052807) (lf 7449731119) (lf 3408241)) (node (lf 100616656707719) (lf 62128917192783) (lf 1153058410315055288) (lf 131953610063926))) (node (node (lf 13221666949) (lf 91882494582086001678942224) (lf 6376054863) (lf 3309863)) (node (lf 1220629) (lf 4094124083) (lf 9076843046387410583718) (lf 3227987)) (node (lf 999903581619536014) (lf 1477224662940811272) (lf 1657386792661942320) (lf 3219847)) (node (lf 1333091880732491784) (lf 1080987069898670284) (lf 1711436586065559612) (lf 131956428636256))) (node (node (lf 13356032135) (lf 12550840499) (lf 1585320401323032608) (lf 3211569)) (node (lf 12282159251) (lf 4094074925) (lf 1941613) (lf 3318163)) (node (lf 55528088969221) (lf 7315497029) (lf 1007667) (lf 98965710602256)) (node (lf 163831125229612) (lf 1540278906820018198) (lf 141304224751857) (lf 163831125229612))) (node (node (lf 92368641532038) (lf 846777897163571364) (lf 1859683) (lf 3178813)) (node (lf 1269907) (lf 4094042145) (lf 139104396091597) (lf 3539301)) (node (lf 810742502202318980) (lf 5302181903) (lf 16712130791) (lf 136350717116456)) (node (lf 11611185293) (lf 1794139) (lf 3350935) (lf 11611185293)))) (node (node (node (lf 1409392645) (lf 1450033) (lf 16980353243) (lf 3408153)) (node (lf 7674638247921714299016) (lf 9076653869361651925142) (lf 1612349146651181094) (lf 3490121)) (node (lf 14966595735) (lf 12027736550504854511622) (lf 132507191861423) (lf 3539313)) (node (lf 127005338427527) (lf 53331750395921) (lf 8389615707) (lf 1835104))) (node (node (lf 2617319431) (lf 97318390276241) (lf 123710025162959) (lf 3424553)) (node (lf 12147925139) (lf 12685107355) (lf 136904835916005) (lf 3424599)) (node (lf 6509830161) (lf 745549) (lf 141303419363505) (lf 3441021)) (node (lf 97318121808009) (lf 6107619411) (lf 139105067180221) (lf 131956831289446))) (node (node (lf 73735) (lf 12550824083) (lf 123709890961617) (lf 3391797)) (node (lf 14429642887) (lf 11658900734477227950124) (lf 68727060930637) (lf 3440993)) (node (lf 10773132750418941878276) (lf 15906513101) (lf 1666398938913718322) (lf 126453501706256)) (node (lf 12483674284) (lf 119311441649815) (lf 141304157634800) (lf 12483674284))) (node (node (lf 9731940485) (lf 846777897163456660) (lf 1876069) (lf 3440961)) (node (lf 14698111123) (lf 175925887369248) (lf 130307497500845) (lf 3457383)) (node (lf 56628003282983) (lf 100949364644900102929432590) (lf 16577781943) (lf 117659824472116)) (node (lf 8707709976289488437388) (lf 6376087579) (lf 3514795) (lf 8707709976289488437388)))) (node (node (node (lf 78582687194285503361908741) (lf 3288703017) (lf 16980353229) (lf 3522841)) (node (lf 1543675923) (lf 101717107974313) (lf 128108608413863) (lf 3244363)) (node (lf 12819062927) (lf 127008023044231) (lf 131407076245678) (lf 3375481)) (node (lf 1384489) (lf 101553901350691461298487312) (lf 16980599003) (lf 2031736))) (node (node (lf 4765048839) (lf 1466419) (lf 14967038159) (lf 3162411)) (node (lf 3691175955) (lf 16845889723) (lf 136904835915945) (lf 3178845)) (node (lf 1843361) (lf 1794255) (lf 9445818464107210014928) (lf 3359103)) (node (lf 6789194545579406164104) (lf 14430134419) (lf 1153060609606910140) (lf 138554572243056))) (node (node (lf 73733) (lf 33538661720085) (lf 123709622460577) (lf 3359031)) (node (lf 1543675913) (lf 12685058221) (lf 68726792429613) (lf 3539297)) (node (lf 95119098552453) (lf 13758931085) (lf 2023603) (lf 98967321215016)) (node (lf 7315267629) (lf 9076798002144061571222) (lf 3187075) (lf 7315267629))) (node (node (lf 9731956871) (lf 170427993702422) (lf 1603340847750594596) (lf 3547567)) (node (lf 14832328845) (lf 6778560517) (lf 1135037413527748780) (lf 3309933)) (node (lf 56628540203047) (lf 16040714439) (lf 3080313) (lf 131953475846196)) (node (lf 3154436111) (lf 16846151899) (lf 3211535) (lf 3154436111))))) (node (node (node (node (lf 1204357) (lf 16040468655) (lf 1810525) (lf 3178773)) (node (lf 82209907356971112272592904) (lf 105015777091735) (lf 1062977070778040484) (lf 3227975)) (node (lf 990895282853200020) (lf 5839118407) (lf 7584210991) (lf 3309935)) (node (lf 100617059377319) (lf 1712209) (lf 141303956054201) (lf 123157516910646))) (node (node (lf 11074117765) (lf 7583703081) (lf 6510338135) (lf 3326245)) (node (lf 14161207443) (lf 136351858475176) (lf 9076870068535266394310) (lf 3178833)) (node (lf 999887088542466190) (lf 5436399625) (lf 1657386792662171728) (lf 3506553)) (node (lf 1333091880732508196) (lf 123709085556881) (lf 68726792364093) (lf 131955757547606))) (node (node (lf 13355835527) (lf 3691405331) (lf 1585320401457348688) (lf 3326251)) (node (lf 47832446984211) (lf 4094124085) (lf 1080992019110461608) (lf 3244383)) (node (lf 55528357437477) (lf 7315529805) (lf 9445818463007429755056) (lf 3506559)) (node (lf 8560118009301034107016) (lf 52232641372183) (lf 25636585582) (lf 8560118009301034107016))) (node (node (lf 335881) (lf 101716973740197) (lf 9445746397716005126304) (lf 3522871)) (node (lf 153933775552520) (lf 12819325111) (lf 139104396091621) (lf 3424613)) (node (lf 99517413499013) (lf 7449747535) (lf 1859763) (lf 125355600674856)) (node (lf 12685025453) (lf 15034163414) (lf 3260675) (lf 12685025453)))) (node (node (node (lf 1409359877) (lf 12819226767) (lf 1567320846287716428) (lf 3277079)) (node (lf 114910844559503) (lf 135802505322663) (lf 1892455) (lf 3408201)) (node (lf 14966595739) (lf 6912794631) (lf 13503521126143398363182) (lf 3441009)) (node (lf 127005875314855) (lf 6510223437) (lf 1121531562716496056) (lf 136351656640566))) (node (node (lf 13221798021) (lf 97318524493969) (lf 12913153249393756520526) (lf 3326247)) (node (lf 3556941843) (lf 8254890043) (lf 9076870068535266164902) (lf 3342675)) (node (lf 999903581216882830) (lf 180324605132808) (lf 1657386792527724592) (lf 3375485)) (node (lf 101716168335525) (lf 1008921229322190992) (lf 14020088513050138345532) (lf 136354475212896))) (node (node (lf 7305658333200028598407) (lf 12148170899) (lf 123710025212121) (lf 3326257)) (node (lf 14429642899) (lf 8389107765) (lf 68727060930661) (lf 3342687)) (node (lf 55528894341157) (lf 7315628109) (lf 811091) (lf 1179664)) (node (lf 1433773) (lf 1540282755446259734) (lf 141304224751841) (lf 1433773))) (node (node (lf 92368641532036) (lf 846777897163571348) (lf 6913040483) (lf 3350935)) (node (lf 1532059) (lf 21475328048) (lf 139104396091565) (lf 3359079)) (node (lf 1026915284316102788) (lf 7449862223) (lf 16712130775) (lf 138549740404776)) (node (lf 15906218149) (lf 6376104027) (lf 3416479) (lf 15906218149)))) (node (node (node (lf 2483200005) (lf 3288719401) (lf 139103322218701) (lf 3424537)) (node (lf 7674638256168252850316) (lf 9076626847213796245654) (lf 1612345298024710182) (lf 3539273)) (node (lf 10403111055) (lf 127008023109831) (lf 131407143362735) (lf 3359091)) (node (lf 127005875298439) (lf 7584096337) (lf 8389615675) (lf 1867876))) (node (node (lf 4764803079) (lf 132503030833321) (lf 15101321431) (lf 3457321)) (node (lf 12147925125) (lf 16845873339) (lf 128108608659625) (lf 3473751)) (node (lf 794657) (lf 181425459019852) (lf 132507191877809) (lf 3473789)) (node (lf 101716168319113) (lf 5839151123) (lf 141304224653533) (lf 136354877866086))) (node (node (lf 2751537159) (lf 837769598330101906) (lf 141302345474265) (lf 3424565)) (node (lf 14429905047) (lf 12685107381) (lf 68727060930605) (lf 3473761)) (node (lf 10773348923201055662084) (lf 14027432077) (lf 2056439) (lf 131951059927056)) (node (lf 1417261) (lf 118211661586583) (lf 141304157569248) (lf 1417261))) (node (node (lf 11611021453) (lf 1499191) (lf 55531981545509) (lf 3473729)) (node (lf 10403094669) (lf 1613893) (lf 139104127393965) (lf 3506535)) (node (lf 30239321546759) (lf 14027448519) (lf 16577650871) (lf 123157382692916)) (node (lf 1433647) (lf 14832853203) (lf 3547567) (lf 1433647)))) (node (node (node (lf 9463472261) (lf 62125695672361) (lf 1826911) (lf 3195163)) (node (lf 1812127763) (lf 136901614297269) (lf 131407143526599) (lf 3260747)) (node (lf 14966546575) (lf 117661570228358) (lf 1974385) (lf 3408249)) (node (lf 26940786663461) (lf 132506252353743) (lf 16980598971) (lf 2064508))) (node (node (lf 10134560903) (lf 3691421747) (lf 1008928926708973774) (lf 3195179)) (node (lf 5838659603) (lf 12550824091) (lf 136905372803301) (lf 3277149)) (node (lf 15100813457) (lf 14631420108) (lf 9445818464107210014896) (lf 3383707)) (node (lf 8560118009301034123428) (lf 14698569875) (lf 1153060609606779068) (lf 138555109113976))) (node (node (lf 2751537157) (lf 1387141674136125476) (lf 141302345441441) (lf 3408183)) (node (lf 2214780937) (lf 139100905971885) (lf 59930162339885) (lf 3309923)) (node (lf 125905692598437) (lf 15906480269) (lf 2056419) (lf 100066832859176)) (node (lf 4094009381) (lf 9076770979996205891734) (lf 3195139) (lf 4094009381))) (node (node (lf 11745239183) (lf 1396146124410372118) (lf 13134568224772871192612) (lf 3178821)) (node (lf 14832607387) (lf 1459221259950268420) (lf 1957999) (lf 3342701)) (node (lf 56628540137479) (lf 13893165199) (lf 3080313) (lf 136351522422836)) (node (lf 7449468967) (lf 14967070875) (lf 3244303) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa623e0c30b0791 0x1b52148c2910aba 0x112414cc6170e46 0x59c16e82748f87) (w 0x92c14a4167816e 0x2dc0b082748f8b 0x1f262c985c88f8f 0x1b923e5c54b0b91)) (q (w 0x1c3638686e58e66 0x184c2fc86b1079d 0x1cfc35847cd81ce 0x1f4639f865c8f9f) (w 0x1ccc39847d38c26 0x16a43ebc6d30fab 0x1f6626d840b0892 0x1f6e1ae83590215))) (q (q (w 0x1f76029805b0005 0x1f7e2ae85670951 0x9f23f0c5010b8d 0x1f962e487e38a9a) (w 0x17c42fa87430cca 0xcfa3f3c6b50d72 0xf2a3f4c4390866 0x8fc13e47eb8aa6)) (q (w 0x1fbe39f873c8fdb 0x2d408147f18e5e 0x156c1f047f381da 0x1cf42e543db87b6) (w 0x139c3cb43e18bf2 0x16ea3fac79b0f3e 0x11bc24947f78aae 0x1cf439f871c8ff3)))) (q (q (q (w 0x1c842c047fb8afe 0x1ffe36a87fd8be2 0x1a6a400c7330ce5 0x1cfc36848038e5a) (w 0x112c403c73d100b 0x17e438b85549013 0x17e439e85c88e2f 0x1c8c32b480b8ce2)) (q (w 0x20363e886528caf 0xf24402c8050d61 0x20462fc8652901f 0x19e4409c6db0db1) (w 0x205e4008654902b 0x171240cc5930b89 0x20761e4881b8a96 0x207e2f7871f0b01))) (q (q (w 0x13a410c5930b8d 0x1cfc33848238322 0x1ff63fe8674904b 0x1cb430f482785e6) (w 0xbca414c6c50c3f 0x1cf42fc882b8ce2 0x20be39f872e905b 0x9ec418c7d10ce1)) (q (w 0x1574137483385e6 0x98c40f8654906b 0x46008800f047e 0x98a0fec1fd04f5) (w 0x1cfc385481f847e 0x20e627385c2906f 0x1a823ffc7ff0895 0x73419b86450d9a))))) (q (q (q (q (w 0x20f6127826e9077 0xdb61b683731039 0xdce0e685ed0c8d 0x191e32a87330e3d) (w 0x120241fc7cb0791 0xb842df48418aa2 0x183638d860c9087 0xbca422c5010b95)) (q (w 0x1c842f888478cea 0x18462f686109093 0x1952425c1e503a9 0x13b42e1484d8e66) (w 0x15d4257484f883a 0xb841374851831e 0x21560c3829090a7 0x1cf2429c24b10a5))) (q (q (w 0x20b42e54825904a 0x215e151858a905b 0x1c8242cc4cd0b85 0x1bba42dc6750e46) (w 0x16642e4485d8e7e 0x156c2b4829690bf 0x218e2a685c890c3 0x1182432c59d0809)) (q (w 0x105419f4867882e 0x191632281cc90d3 0x20de2e388370e79 0x1012435c41b1085) (w 0x172a079c3bf01e6 0x1f2c1e5486d89fe 0x21c62bb829690df 0x1cd2418c83105e1)))) (q (q (q (w 0x1cd232bc2610cae 0x19cc17848738e46 0x98443ac6550bde 0x16b243cc23f10ef) (w 0x164c2d5487b8b26 0x21d643a825e90fb 0xff60e983fd0b45 0x1cba43fc4870f2d)) (q (w 0x1722440c27b0fa2 0x20c413d4883883e 0x200640087309063 0x221632a87330c65) (w 0x221e31a87230ce9 0xd6c27d488985ea 0xdec1ff843e9117 0x15aa1ffc12d024a))) (q (q (w 0x17dc39d443f8b42 0x223e21383c8911b 0x224619b88030e01 0x1ae441f48938a1e) (w 0x19942f885f50e86 0x20fe213827b0cc2 0x1d0c44ac7230d69 0x154c2e488978792)) (q (w 0x20fe213883f0a9a 0x1a4244cc13b0259 0x227636a889b8e46 0x2286225889f8662) (w 0x2236333888d0b55 0x19863a187230cc1 0x178a451c5c904f6 0xc32088a58e36)))))) (q (q (q (q (q (w 0x12240f784fa914f 0x7bc0e348a9890a 0x752455c4fb03d2 0x1c8c31a48ad85be) (w 0x22b2458c70f115f 0x229434e48ad85b2 0x168a452c3370006 0x15ac05588b38582)) (q (w 0x1f5c2d648b5849e 0x9c245bc44d0faf 0x105420248b98496 0x13c424348bb81e2) (w 0x22fe2cf856a917b 0x9ea460c55104f5 0xb8c0ea48c3847e 0x107443442db85b6))) (q (q (w 0x13dc016836090d3 0xcfc0ea800b118b 0x42407880ef0146 0x231e43482db021a) (w 0xcfc005859d01e5 0x21a4463807900ea 0x7d2464c13b118f 0x28c0ea800b0056)) (q (w 0x170408681090b3e 0xeb41aa8357011e 0x82c04182db118e 0x52c240408f90d2) (w 0x49c15d82ea83eb 0x17b42f548c7825a 0x17b612780aa8bd7 0x12240f4853b1115)))) (q (q (q (w 0xa8c0b18487038e 0x232e22085d69117 0x9bc17381eb03a9 0x233612587c504e2) (w 0x15aa467c0b50015 0x1b6c35c48d184a2 0x20f246ac66511a7 0x235e005883d816a)) (q (w 0x2d442947c78f8e 0x236e0a581a691b3 0x214a46ec25103a9 0x1d0c3e448df816e) (w 0x16a235ac6b50be2 0x16742b548e18b26 0xcfc27b81d491c7 0x170c2df859d0b3e))) (q (q (w 0x1622472c86905b6 0xe5c22548e787ce 0x23ae40a82f091d3 0x203c22448ed8892) (w 0x23be1cb844c901f 0x1f5c22448f1826e 0x15140f4853c8faf 0x23d609d809891e7)) (q (w 0x23de10181b10331 0xbd447cc8010b55 0x1dd409b88fb859e 0x6c42668199053e) (w 0x23f62a2853d042a 0x8fc09b82cf1061 0x664151877511ff 0x6aa3c2c1710f0a))))) (q (q (q (q (w 0x4dc11382cf1112 0xa7c3b1877500ce 0x23f43d38785031e 0x6aa3bac59302e2) (w 0x1a542fa8639044e 0x19c3c2c3970662 0x15143b187a71113 0x1dd4101818b11fb)) (q (w 0x5c4182831f06ee 0x1dd624e84a5009a 0x112c05d813107fd 0x17c435886d5079e) (w 0xcc434686910bf2 0x1104182839700ce 0x235646a827e9203 0x1e323afc9010ebd))) (q (q (w 0xc7c1bb8545107e 0x20fc3af478d860a 0x82c10482030f1a 0x1340b883050332) (w 0x1484225475f884e 0x1cc436c85c50b56 0x17e42f785f50e7a 0x164c33886730cf2)) (q (w 0x1b6626b85aa8beb 0x1cf43e44901859e 0x241636889038bf2 0x109c09b83970896) (w 0x1d5c47981d4920f 0xbd2479c13b01de 0x23ca484c545042a 0x23ce368844b0732)))) (q (q (q (w 0xf241d988b30ad5 0x4bc47985f90d62 0xc7c19e837706f6 0x11041ff85a5060a) (w 0x241c09b831f06fe 0x64c14282890506 0x128c02684270ebe 0x1274252856d0eea)) (q (w 0x1a5636d869487ff 0x22ce19886b18c72 0x1cc42e285230b55 0x1b4c2fc85ef0e7a) (w 0x17d422582f50da2 0x20fc3b882cf072e 0x1e342138593026e 0xffc0c782a30362))) (q (q (w 0x1340b883050eea 0x1dca1ffc49d094a 0x63c151878311fe 0x22641d745f582e2) (w 0x80c2a2853f06aa 0x11040cc820b0412 0x100c09d81288da7 0x14fc1aa833f075e)) (q (w 0x21fa1d7c4410a8a 0x195412f81430296 0xbd426686730bde 0x42a3b8c2cf11f6) (w 0x1dc0f880e9015a 0xfe42f781d50c2a 0xcfc39885a10806 0x1d3c26683550b56))))))) (q (q (q (q (q (q (w 0x85411285450a7e 0xfe616781370ee2 0x69230ec5f70c39 0x185c31a80e904b6) (w 0x85417a86750be2 0x1dcc16783f9075e 0xa14141829f0ad6 0x1e143cd86d30326)) (q (w 0x5c42b68305026e 0x128c252849d009a 0x17d43b080670b26 0xc5c1e883d307aa) (w 0x12742b6858907fe 0xebe033833084b7 0x6a21fcc0bb01cd 0x15b42c543ff9166))) (q (q (w 0x96e12d849d0beb 0x1b4e2f285e30005 0x1dc603381710351 0x13f23bac7c301d1) (w 0x13f629f854506aa 0x19c30a813701d1 0x1e3607781288f0b 0xc0a3e1c44107cd)) (q (w 0x1504017889986a6 0xeec21f48b3890e 0x13a40ea833f11e7 0x22cc24248fb89d6) (w 0x241e033832e9167 0x242e1c384cd0a81 0x1b44397844d0b52 0x1c0439685de921b)))) (q (q (q (w 0x304214850f0006 0x243e14085c90b8e 0x233a488c34d0b51 0x237414a49138056) (w 0x23ea48bc193122b 0x13ac0c989170516 0x246e125826c9233 0x199a31dc5f70c75)) (q (w 0x247e13d891d8bee 0xcc2490c18b03a9 0x17dc32d4923872e 0x229e45381cc8cb7) (w 0x22e2492c1691235 0x22742264927853e 0x190632081cc9253 0x3a2495c54908f5))) (q (q (w 0x1a7419b492d8262 0xb7416b81d48d3b 0x1c463898710925f 0x158c13946d78dae) (w 0x1852499c8431263 0x1a3a32ac6550e66 0x89c46d49358dca 0x24de372863291b7)) (q (w 0x9ba49cc02b04dd 0x22fc0ea493b83d6 0xf7245fc15b049e 0x101c20f85bf0b0e) (w 0x15a42b1844d0896 0x9b42d8856a927b 0x23e04788c6927f 0x1864349c7130d25))))) (q (q (q (q (w 0x23e09d808e9283 0x9ea4a1c94101d1 0x197439e894590c6 0x1b444a4c5f9128f) (w 0x246a4a5c1370896 0x18c3a5494d853e 0x250c491474b80ce 0xa64226492380ce)) (q (w 0x254614f87c4929f 0x1b724a9c4f3090d 0xb14333893d0bee 0x17de11e883104f6) (w 0x199e14087d301cd 0xef407a80a31169 0x243c097800d0016 0x15340fb820b0412))) (q (q (w 0xa0405d827b048e 0x176c00140f582e2 0x19c0d445db8bba 0x1f1e15187c6916b) (w 0x24bc4a6891304dd 0x243e0c9824b053e 0x186431bc7130c6d 0x24f603380e89227)) (q (w 0xf324aac3e70b1d 0x89c17948d591aa 0x17bc398887a92af 0x39a4acc2f10ce6) (w 0x1f74001895b8182 0xcfa2f1c5e50bc6 0x1c8c30b45e581e2 0x38c3eec6750c2f)))) (q (q (q (w 0xc14444495d85e6 0x236446f800a92bf 0x203e213880e91b3 0xc141bb831711f9) (w 0xcfc2fb88e291fb 0x151429f84ed070e 0x1d843c188890f36 0x23f418f83d507a2)) (q (w 0x12940268171060a 0x15b42c4858b0946 0x1d7a2fbc137093a 0x62c0c985f70786) (w 0x17de24e84a50406 0x1d7e074865504c5 0x23f6058805d01d1 0x11041f3831711c9))) (q (q (w 0x12742b685890bee 0x239611f827e8bef 0xeb21ffc14b07fd 0x1af420788c90682) (w 0x11342ee841f0846 0xe5c368863d1296 0x86c2fc81cd0e9e 0x197416682c70456)) (q (w 0x9ec4188833062e 0x20fc11f818b0f26 0x11041828783054a 0x1e6c2d2804d02e2) (w 0x1dcc2fb81370b9a 0x232644487608bbb 0xc142ee8961831e 0x17dc2e6879b02e2)))))) (q (q (q (q (q (w 0x177415188c88bbb 0x17343cd8171060a 0xb143e345dd8bee 0x2a464c67105e2) (w 0x8f449f88bf02c2 0x23242fc865d04f6 0xf4444487610316 0x5c4182883f0f26)) (q (w 0x17343cd84a3009a 0x17742c785f7026e 0x1e0a45fc49d0ada 0x177402688bf11b2) (w 0x5c41828960917f 0x23262fb85cd0f36 0x1d843a7818b011d 0xf4c1ea82270456))) (q (q (w 0x8fc3c98833062e 0x1dcc4648783107e 0x4dc2ee858f117e 0x11042b683050f36) (w 0x173424e804d02e2 0x1f74073408f8bee 0x19c07345dd85ea 0x62c49787c68bef)) (q (w 0x171c214850e8f8f 0x24342fc873d128e 0x73431f85e10e02 0x164c4ac82d10592) (w 0x5c4247895f0f36 0x23c3cf84a5093a 0x107c07a45e1826e 0x5c432e873d128e)))) (q (q (q (w 0x41c03c85e481eb 0x8943a7813b021a 0xbc417980ad058a 0x17e4309867101d2) (w 0x1e4c18b806701ea 0x123c182851f107e 0x23c25181710ada 0x80c2f08407026e)) (q (w 0x1f1c3b0819903ee 0x3d6026890f0f06 0x1d8407a88890f35 0x1340b883050f8e) (w 0x17860a1887e81eb 0x23c3cf88cb04b5 0x2c4074425b8a3e 0x16ac10a890a8f8f))) (q (q (w 0x1b4439782f50896 0x164c21389030ce2 0x96c3cd8137059e 0x3d43b984a5093a) (w 0x1e5a12dc08f0f3e 0x1504459838707fe 0x52c0d443ff860a 0x246414188fa907f)) (q (w 0x39c05d883f0f2e 0x1cc42f786150c66 0x5c42b684cd0b56 0x64c2c982cf00ce) (w 0x20fc2f081a48bdf 0xbd433a85f10c6a 0x1e0c2f783ff042a 0x1e6c09b82cf11fe))))) (q (q (q (q (w 0x12740b8806712be 0x3d43b984a3094a 0x1e4c18b808f0f3e 0x23fc3c141a584b6) (w 0x197413f425b831e 0x96c3b043ff8bf2 0x5c43cf8773034a 0x25a047c0f5011e)) (q (w 0x201422540f580ee 0x250407341a5879e 0x128e11c809684b7 0x1d8a252c067107d) (w 0xed440745e1884e 0x3b405545ef8812 0x17e640a844c8be3 0x18c231ac23d04e1))) (q (q (w 0x197632e87318e7e 0x15aa402c4cf0b51 0x1e6a15fc2c1057e 0x200c36242c1872e) (w 0xad417246c5866e 0xb9611282f4856b 0x982401c4270f91 0xa7c2c5480d901a)) (q (w 0x4a41bf85e4901f 0x121a40ac7e9025a 0x1ac4197487f86b6 0x154423e48898356) (w 0x3a245fc2631167 0x232603381ab1226 0x6aa46cc31707cd 0x20dc29448fb80ce)))) (q (q (q (w 0xf342a78492906f 0x240e03f809891ff 0x1d0a485c5010b89 0x174c2c5490d8e46) (w 0x24662b684b9121f 0x15b425a84730959 0x250643986e6927f 0x25324a3c43507b1)) (q (w 0xf6249cc24b1272 0xf7a4afc3bb0862 0x25862bb80d1077a 0x258e23d85490b51) (w 0x12542d5882f0ddd 0xa5a417c46f099e 0x146a4b2c04b009a 0x24d4197496786fa))) (q (q (w 0x1424285883a926b 0x25ae23984a892d3 0x171a4b6c7230e1d 0x25be37987230e86) (w 0x20ba4b8c70b0a59 0x125a417c5930a02 0x1ae42a886db0dee 0x25ce28084928d73)) (q (w 0x124a4bac5010a51 0x1ae446a49778a92 0x1c8c37346b9879a 0x1cf6408873c8dcf) (w 0x1bd2408c90d0de5 0x10dc23446f58e26 0xe7c21a8468921b 0x25ee20c846a92f3)))))))) (q (q (q (q (q (q (q (w 0x25f6218841308c9 0x16aa377c7310ddd 0x1c4c3744731899e 0x15b425a858e8dd3) (w 0x1a464b6869092ff 0x1941cd83330a5e 0x26060c9829292db 0x16b4390c8730e41)) (q (w 0x1c72439c5930af6 0xc2c2bd83cf0f9e 0x261620d85be9307 0x1f224c3c0ef0585) (w 0x8c13a49898ff6 0x139c2de498b8042 0x1e6c2808798931b 0x264618587a6931f))) (q (q (w 0x12b2425c2051095 0x159c13649938086 0x265e2b38270932b 0x12b22f5c5eb0005) (w 0x266623984b30ae6 0xa5a4cdc0650665 0x65c14b499d8082 0x268603f812c933f)) (q (w 0xa5a4d1c16b04e1 0x269612587c50412 0x140429686910661 0x11bc24a46918736) (w 0x26a62ba8980934f 0x15ea4d5c5750f89 0x24ec13849ad8e3a 0x89c11287569277)))) (q (q (q (w 0x26c615b856a935f 0x4b233dc67d0cf5 0x26ce17482910416 0x125a4dac0270219) (w 0x23324dbc30b08de 0x11404848cd934a 0x12414940458082 0x1bce39186f29373)) (q (w 0x5ba391c473094d 0x25424ddc02703da 0x15c440749518ae2 0x24e614f8938901f) (w 0x205248bc575122d 0x10b41b64815827a 0x25b6114896c86db 0xa2f4c5e90005))) (q (q (w 0x179c00145df8bbe 0x762f9801c8007 0x7322f3c63d0399 0x190c0e645f38c7e) (w 0x8063248200839b 0xac2124c6510491 0x19ac158463d8cd2 0x18fe34c83368563)) (q (w 0xcda321c69b066d 0x1a8419b46498d3e 0xcde35183368ca3 0xee21bac6a506e9) (w 0x1abc1dc46698d5a 0xee635583b88cd7 0x11c234cc6e108e1 0x1c642aa44718dbe))))) (q (q (q (q (w 0x18f639f863c8aab 0xac21bac73f06e9 0x1ccc2aa42b18e66 0x180638986008aab) (w 0x80200ec7130039 0x1b6c30142018e26 0x186e36d861a8c07 0x179a302c67d0c09)) (q (w 0x1cac31f45e78e56 0xee639583b88c7f 0x17ca2efc72d0bbd 0x1cb432145f38e5a) (w 0x182638d86088c87 0x1a02315c71b0c55 0x1c6c343467d8e36 0x92638d82488d03))) (q (q (w 0xa334c71b0cd1 0x1c140e640038e0a 0x19263828648839b 0x1a0a2fdc6cd0bf5) (w 0x1b3434446838d9a 0x1a2636686c08d0f 0x17a234dc6cd0d95 0x1b3432845e98d9a)) (q (w 0x189e33786268ca3 0x18ba310c66f0c41 0x19bc327462f8cde 0x19be48b82908c9f) (w 0x22fa34fc4c31115 0x1ff417a46a18296 0x90c12088a68d47 0x99413081490d4b)))) (q (q (q (w 0x24ec011816e8d57 0x22cc12f46ad84e2 0x1cd432d86e70d5f 0x52c26785ab0e76) (w 0x1b2e2ba84ac8d83 0x247413e46cd831e 0x7c42df46db8e92 0x191c13046df89f2)) (q (w 0x216c17846478afa 0xc3436946e18afe 0x1c161e583cf076e 0x9c2389c22b104d) (w 0x634005471982c2 0x1b7c2dd471b90c2 0x1cae458852e8dbf 0x152432c86e908f9))) (q (q (w 0x133c0a586c104be 0x24232cc6c10a9a 0x9b2360c205041e 0xe5c199472d8056) (w 0x1cfe49483328e67 0x1ff60ba817b114d 0x1ca433d813712ad 0x7bc0b745858b0a)) (q (w 0x158c136826f0056 0x1b4a42dc5c30b7e 0x108c42f488b817a 0xe341c983369163) (w 0x27e04f80ea8727 0xa02459c56107bd 0x2f445248bf8342 0x53412288a6922f)))))) (q (q (q (q (q (w 0xb52494c1a904f6 0xbca16ac5e70cda 0x89c17a466d826e 0x10ec1dd88ba937b) (w 0x33c05548bb8b3a 0x2d4076824f077a 0x32c001860e937f 0x16c02985ea8c1f)) (q (w 0x91405e827c9383 0x5dc0b983730bd6 0x6b40d5814d028e 0x2716123827c9387) (w 0x27044e149c7817a 0x18dc39249c1938e 0x9e423b85549387 0x9e607381ad0356))) (q (q (w 0x16fa23bc55304f9 0xc30549c98b3e 0x5c05980c10007 0x3a407381ad138e) (w 0x182e31d861d123a 0x103a0b7c1e502dd 0x220a4e5c63f0d7a 0x6b2441c3dd0b22)) (q (w 0x18ec4e049cd80ce 0x11bc4b949cf923a 0x6b423c852e92e7 0x19c1cb833313a3) (w 0x275603a809a93a7 0x2424ebc54d04f5 0x222a4ecc07d00ee 0x22fc073488b8182)))) (q (q (q (w 0x276e3f78612917f 0x24743f2c7ef0fc9 0x1cc24eec6dd0da2 0x1e7c3cb89df8b26) (w 0x1ca433d866c93c3 0x165c2d649e38b06 0x279e26788e093cb 0x1e724f4c1730355)) (q (w 0x7ec2e345858b0a 0x9cc12582a693d7 0xe40d449ed84ea 0x18ec30e805301ce) (w 0x18fc37d84e293df 0x27ce0ee834713e3 0x27aa4f8c1dd13e1 0x120a4ebc1f913ae))) (q (q (w 0x18fc35349f58032 0x15440cf827a93ef 0x1ca448e847b0906 0x138a4fcc71f0dca) (w 0x68413f44e383ba 0x68630e891d01ce 0xcda4fdc01901d1 0x27bc06586118c22)) (q (w 0xb1417849fd8e52 0x27f40a189ff93da 0x3a407380ad013a 0x19ec0ce8067071e) (w 0xd942c187290c3a 0xbf445249fd8846 0x27cc04e80c113f2 0x19c1c780e901ce))))) (q (q (q (q (w 0x1ca430e858513fa 0x229621183650b06 0x11224f9c20d1159 0x204c09b844d114a) (w 0x171a452c5830e4e 0x154424b49f98a1e 0x193e327833693fb 0x2ca500c1f90501)) (q (w 0x20ea501c0cb0002 0x76c2c989eb0592 0x21cc21185a909b6 0x1f5438e87ef0b26) (w 0x204c22683650e3e 0x2792502c5830e4e 0xd0c4b149e58592 0xc059496389b6))) (q (q (w 0x229409b8a048007 0x281609b8448914b 0x160c3938813114a 0x281e01d8496914b) (w 0x28260fd81f9134d 0x160423e86e90e49 0xdbc24946e988de 0xc49e4a0b86d2)) (q (w 0x27ee02d89fa927b 0x3a4073809d0bd5 0x281a506c1a3029a 0x18743944a078072) (w 0x28462c080e7141f 0x11ea509c55104f9 0x5344fa4a1588de 0xd2c1a7848293eb)))) (q (q (q (w 0x27ec48b81a0942f 0x27c423e84830aa2 0x68630e89ef142e 0xcc248bc34f13e1) (w 0x3a404e860f0076 0x4dc0d1814d01ce 0x1c044fc49ef8886 0x11f437485490c86)) (q (w 0x1fbc38f86e5142e 0x18d24f8c5830e3a 0x9dc13d80ad054e 0x68c0cf89ef01d2) (w 0x10a448b89f10286 0x22942c2819d07de 0x1a54394861d123a 0x85c09b85830e4e))) (q (q (w 0x27be1b986fe8c6b 0x2b44ff44e389c6 0x6740a181a301d2 0x4dc394861d0cf6) (w 0x22c448b49f98b06 0x11f42a485c8922f 0x1fbc38f86e5122e 0x172a48bc5830e3a)) (q (w 0x1c743f7891706ce 0x18d422589f90b06 0x1c9c40988a50b0a 0x172231ac1370b06) (w 0xd3c23d49178b36 0x27ee507858293f3 0x17124ffc46f140d 0x285e214844b06ce))))))) (q (q (q (q (q (q (w 0x274059863f0c0d 0x68c0a680e701d2 0x27c42d382f08167 0x96409b8a170166) (w 0x187433d84090816 0x27ac39388130e52 0x160c2c9871d0fde 0x68e49585aa8167)) (q (w 0x2a303c09d0005 0x2cc31a492b805e 0x2ce3cb8585114a 0x6a22c2c05312b5) (w 0x16c0d64635802e 0x19ec17948a5829a 0x2ce059882692b7 0x38a4f8c6870629))) (q (q (w 0x270c0d649fb93f6 0x1a5439349c38b06 0x286e2a48a169433 0x2ca50ec3890895) (w 0x35c14d40b3826e 0xc1420f83da943f 0x288e21485c89443 0x25a512c59b0b8d)) (q (w 0xe12513c0810746 0x2041d18511062e 0x1bf42704a29887a 0x1c242874a2b8ca2) (w 0x28be16482f0945b 0x28c610b821d0c89 0x28ce28981930951 0x2276225889d0665)))) (q (q (q (w 0x1e7251ac67b145d 0x200451740b38166 0x221c0d549e593ca 0x24142244a3785e6) (w 0x28e60b98a36920b 0x185c07380bd01d5 0xbc433886750c7a 0x18f61648597048a)) (q (w 0x1a5c31e8a31139d 0x194419b83330c42 0x102420584290886 0x27d400e463d80ce) (w 0xd0c1a4814d00b6 0x271c2c2844d0da6 0x247430e86e71026 0x1cec39a87370e72))) (q (q (w 0x190441d84db0b52 0xcda00ec217043a 0x22bc2d489c109b6 0x19cc33a87d10faa) (w 0x108c00e82f30ce2 0x764f285930852 0xbc21a4c89f0899 0x245c41d47379016)) (q (w 0x185c33a82f08e73 0x1a744e385e29017 0xbf417c891d0c3a 0x19c226873f0dba) (w 0x1cfe3ee80e88bc7 0x1f923eec5e91461 0xbcc33887e58fa2 0x270617e832e913f))))) (q (q (q (q (w 0x5e424089370351 0xcbc18a89e588de 0x108c21485e29477 0x16a44a0847a8bc7) (w 0x17124a0c4db0686 0x44404a4a3d89fe 0xc141ed41118136 0x1612520c0bb147f)) (q (w 0x1d404b4a438c3a 0x291e2cf85bc948b 0x1f723e9c7d3138d 0x247451782f3138e) (w 0x1f763e487490cf6 0xbca524c513095d 0xb144a64a4b8e7e 0x19d40d482f10286))) (q (q (w 0x3a430c86170c6e 0xa5c0b888cd015a 0x15bc06b824b053e 0x293e17b832e949b) (w 0x2cc0338a4d0f05 0x29462c987d6949b 0x24f2529c91d0df1 0x1f4430d89c70b0a)) (q (w 0xbc252ac6310c72 0x108c32848f991f2 0x290c3a44a578852 0x295c521c5c90fba) (w 0x11e447c82c91462 0xbe452a81ab0352 0x7252ac59305fa 0x27c4197401d8c7a)))) (q (q (q (w 0x182c44d8a310b0a 0x1d0c1c482450c3a 0x17244a588a30e92 0x18f62c98a55003a) (w 0x17ac2e38661138d 0x108c38383370a1e 0xbe43ee8a570852 0x11224f8c59305fa)) (q (w 0x204c17884830b4e 0x1d1c0a6867b0dca 0x17243ee87490e82 0x5cc0bb89f1003a) (w 0x290a241c5930c7a 0x29544f2801d029a 0x762c9848302f2 0x273c2c28a0d0351))) (q (q (w 0x28e2241c61d0c76 0x108c34e463d842e 0x28c413c47dd8852 0x154c122861d0c76) (w 0x22c445187490e82 0x252c1c4869d0b32 0xbe444585e90fba 0x199c06080bd05fa)) (q (w 0x27963a485c684f3 0x247431d821d1251 0xe3c19986970c16 0x199c06080bd0c7a) (w 0x1a5c51d49f184f2 0x1a044458483029a 0x108c4f887dd066e 0x9e433380c10852)))))) (q (q (q (q (q (w 0x12040a389288907 0x154448e863b0dca 0x172445187490e82 0x20cc0ed883a9147) (w 0x15342cd85991062 0x252c1c4838f1146 0x2f406082790906 0x39a13cc63d0cce)) (q (w 0x120e44586d30fa6 0x247430e89c71279 0xe2445047d38e92 0x22c42e5869d06d6) (w 0xbe424187dd0fa6 0x2894518436b85fa 0x1a5c34689cf0fde 0x1a042878315120e))) (q (q (w 0x295c3ee83370e0e 0x682241c4230852 0x1a3c30586e5033e 0xe3c2f183330d2e) (w 0x18f421484230906 0x9e40bb836b02f2 0x75415582d48343 0x151c2a284ef0a26)) (q (w 0xbc417981db042a 0x22c44e584488557 0x19c433c87ef1026 0xe1c1c4838f0556) (w 0x12e41b581a1113a 0x9e40bc81770f32 0x743cf85cd0c7a 0x147c05982590f2e)))) (q (q (q (w 0x251200eca4d00ce 0xb8442740b38fde 0x244c07341a18b9a 0x226c38889d284f3) (w 0xbcc33a8677115e 0x1e6c11387970557 0xddc1d6401d803a 0x2ec18283e286d7)) (q (w 0x3a414c844a875b 0xf8c2b284ac8533 0x7609b801c8907 0x9f22f1c233012d) (w 0xbd2305c6710fa2 0x8340cc463d9002 0x211a340c4ad094e 0xb8413947078c2e))) (q (q (w 0x20060bc8a368fa7 0x1122396c72d04dd 0x2dc13948479026 0x269c0cf85289147) (w 0xef4005491388fa 0x112440385c49253 0x24f603f8096900f 0xba44c049458466)) (q (w 0x7600e87929297 0x244e23785011225 0x112a4c0c3790a35 0x273e1c4832906d2) (w 0x11ea4e9ca0905e5 0xc524f8c2f909b6 0x2826199832900aa 0x702505ca0b0895))))) (q (q (q (q (w 0x5f413d4a0d80a2 0x28ee0bf827e9473 0x191432085e91116 0xd9c1b184929487) (w 0xbd2505ca0b149b 0x7840aa42218442 0x296616785aa94ab 0x112a52dc8130e4d)) (q (w 0x20a52ec1350732 0x10cc0948127041e 0x173c2c64083867a 0x133c2c98836841f) (w 0x297e27385ba906f 0x267a530c7470b95 0x136c2d7499f8aea 0x1a4618586908b5f))) (q (q (w 0xf2a4c9c0411325 0x298e22486d10f9e 0x11323ffc3970ffd 0x170236bc52d0dae) (w 0x5a42434a6589e6 0x12e42c54a6789d6 0x23c2544a698ada 0x234c5304a6b894e)) (q (w 0x121a530c7c10a02 0x12fc2c54a6d88e6 0x12d4239848494df 0x1fc101809094e3) (w 0x15c44dc895094e7 0x173453749b98496 0x12d42398a6a94df 0x12d42c54a758ada)))) (q (q (q (w 0x30c2f54a778ada 0xcdc3828a79817e 0xdb41ba4a7b8d3a 0x1fbc3e78505060e) (w 0x139c3fb8a6e86db 0x1a46031869086eb 0x1fde3e7885d11fd 0xcc247fc2030335)) (q (w 0xb744924a7d8d1a 0x29fe05b89a2924b 0x11f2540c0d3052d 0x2dc4674a8388de) (w 0x45408d8104919f 0x164c3fd85c6822b 0x2a1606283cc8237 0x15fc543c7d10e39))) (q (q (w 0x8fc545c27d1513 0x2a3e239856a951b 0x125a32cc2cf0cb1 0x38a548c6630dea) (w 0x109c3f34a93826e 0x2a5e109812c952b 0xcba54cc14108c5 0xf7a50cc57f1432)) (q (w 0x7bc0b643df8ae6 0x2a761d084689537 0xbc254fc56d0b11 0x12e42c44aa18c16) (w 0x12d454f4aa38ada 0xf6402583dc954b 0x2aa620c8464954f 0x129c0ca83810a35))))))))) (q (q (q (q (q (q (q (q (w 0x3541f14aab895a 0xf942e98588955b 0xf6c5558aaf8ade 0xc74256804907ca) (w 0x139c2434aab8ade 0x11ec38685269563 0x2ace09e84648e1b 0x118255ac269090d)) (q (w 0x18c0734ab7883e 0x247e48f86f89573 0x16fa545c54d1515 0x15845534abb8ac2) (w 0x140408d4abd8aae 0x291e2738a46957f 0x1222560c1f309f5 0x10e42314ac388e6))) (q (q (w 0x2b1e03c8108958b 0x118a36cc2d10db1 0x1fb2564c419027a 0xe6c2964acb818a) (w 0x104c2024acd8456 0x2b4625e858e959f 0x9d2569c2270a59 0x22f418185b9005a)) (q (w 0xa8c0b18489090e 0x2b5640485ca8b73 0x2b5e1d480790135 0xf6256cc2e11071) (w 0xeec1ee4adb8642 0x122454d848495bb 0x2b7e0c781c29537 0x162a570c5770535)))) (q (q (q (w 0x63c14b4ae38b9a 0x2b9e25c8ae295cb 0x5b2574c62b0309 0xb3c17841ed83da) (w 0xf7418e892895d7 0x208a494c57307b6 0x146a411c31d00fa 0x8c429f4aed840e)) (q (w 0x2bbe2e182db0a26 0x2bc60c582310389 0xc7a579c5750525 0x2bd625484ab0ae6) (w 0x2bde1a783ef066d 0x5b2468c57511a1 0x12140f58af9805e 0x20e42dd855f090e))) (q (q (w 0x6020f5c5cd09ce 0x2bee249849703fe 0x75257ec4730d99 0xba417388ad14ca) (w 0x29963f5827c915b 0x2bfe3e787d1018a 0x16ec0f882b303a9 0x840de4b018b7e)) (q (w 0x1a9413041bd8056 0x57411a81c08d4b 0x13d42454b0380d6 0x2bf625b8afc89eb) (w 0x1ca582c42710dd 0x202c071407386a2 0x6f60f381bc86a3 0x292a405c3970691))))) (q (q (q (q (w 0x21ca525c061044a 0x283c0744b07880e 0x64c4b54a0f8afe 0x206e40d83ca92d7) (w 0x254a584c16b0605 0x1a44114b0b82d2 0x15ac24f83e29047 0x2c3e0b588bc961b)) (q (w 0x171a1a6c34d0651 0xd6c1814b118cc2 0x164c21385c49627 0x2c5e1cc844c962b) (w 0xf8a524c18b1491 0xdf418f4b198176 0x1b3458ec4a91637 0x15c4150858e963f))) (q (q (w 0x216616288589643 0x7ce1af81f309f1 0x240a591c3e71641 0xd142074903845e) (w 0x28162138a04964b 0x285c1b1854b111d 0x25ae2ba896a964f 0x230a594c251130d)) (q (w 0xeac4864a899512 0x2cae0178302921b 0x170c2438485083a 0x151a4c6c98d0abe) (w 0x15aa596c4ed074a 0x2b02597c0f10b46 0xa7c4dc4ac186be 0x29ae2b68a6a9373)))) (q (q (q (w 0x2a3a4a5c5751295 0x17341ba4a8f8ada 0x208e06a882286eb 0x2922578c4bb15e1) (w 0xd144a04a498976 0x292e0998a4a9283 0x2c321b6c42d06d9 0x130c2dc4b0d8ae6)) (q (w 0x2bbe25d8aee8b73 0x1b6036800500dd 0x1be2558559095d 0x258a0f5c4bf03d5) (w 0xe2c1b644ab868a 0xd641ae810886db 0x7d623781f4895f 0x4324b1c41b15b1))) (q (q (w 0x2cc62e18ad983e6 0x5e4599c91d1185 0x1bb41928480966b 0x5e424b81a9166a) (w 0x54c131432588de 0x5ec02981a8966b 0x15c4150858a966f 0x26ec09e810c9673)) (q (w 0x167420a88429677 0x1734273898c967b 0x2cfe1ad85c2931b 0x121c5a0c3591655) (w 0x139c1ba84851687 0xedc05f83cc968b 0x131459c4b478616 0x2d2e1f484649693)))))) (q (q (q (q (q (w 0x12525a6c2ad04f5 0x2d3e0fd88c19182 0x11bc5a8c30b0925 0x2d5606280e496a7) (w 0x170a4c0c2071301 0xf2a5abc4ef05be 0x296c2264b59817e 0xc2c1e64b5b8af6)) (q (w 0xbe4268847a96bb 0x7640ac4b5f8a9e 0xe5c1cc875696c3 0x2d9620d85c096c7) (w 0x2d9e1d2841908cd 0x2da60fc81ff0a59 0x242a5b5c6e50d41 0x4cc1104b6d9012))) (q (q (w 0x8fc30582ee8443 0x10dc06789288c17 0x10ac2e24b6f800e 0x4fc0934b718b32) (w 0x2dd654585c696e7 0x2dde215842d1075 0x2de639d867b05dd 0xe9c5bdc3a1067d)) (q (w 0x1b7c27985ba96fb 0x112c1a2844896ff 0x2e0e1c4883a9703 0x1e2a5c2c4c31641) (w 0x2e1e590858f0ada 0x2e2641d82f908f5 0x2e2e3cf85cd0f35 0x60a5c6c5cd1691)))) (q (q (q (w 0x1afa5c7c5e90c5a 0xa5a324cb250c92 0x12dc25446bf8fbe 0x1502592c473031e) (w 0x17a4312451d8a3a 0x18ac0c0415782ae 0x10b42e541818c82 0x2e461f2820e8c57)) (q (w 0x4325c9c3970a59 0x2cfa085c10b021e 0x52c131410f86b2 0x71401181be967f) (w 0x2e5e2b185ba972b 0x103249ac93508f5 0xf6a5ccc63f0d7a 0x55a5cdc9290642))) (q (q (w 0x55e12f8261002e 0x12b25cec29d1235 0x2e7e2b98191063a 0x108621284210d39) (w 0x23725d0c1fb0a1d 0x15c41488295030e 0x15d457248dd8542 0x2e8e595848695cb)) (q (w 0x2c925d2c1710961 0x10c18f4b258aea 0x2ea60a581ac974f 0x2eae254804d094d) (w 0x230a556c31d1559 0x14045c94bad82f2 0x2ec64b485c6975f 0x1fbc5d9c5930fc1))))) (q (q (q (q (w 0x28fe51f8498976b 0x2d425dbc4d71075 0x1f445d64bb98aa2 0xc2c1944bbb8c62) (w 0x2216442825e977b 0x23ea5dfc30500dd 0xb41814bc18c76 0x2f1626785289787)) (q (w 0x2be62438af90909 0x2a5e3c0c70795 0x31444f40a38146 0x2ca44fc427026e) (w 0x2ce394871d123a 0x3145e4c4771509 0x1c743e78729123a 0x2f361f2831e9797))) (q (q (w 0x2d421eec86107b9 0xf1c1404bcf8a92 0x77c0f1847c97a3 0xb1c166837297a7) (w 0x1fbc3e587c097ab 0x205c1774bd78f9e 0x90412187fc902f 0x2f6e1e183e697b3)) (q (w 0x24740bc89fd04f5 0x27f638e885d0e52 0x2f7616482d11075 0x218606b886107c5) (w 0x2d725efc55d04d9 0x2f862c1871d0f9e 0x27f4059891d17a1 0x2ce2c181790e52)))) (q (q (q (w 0x15525e8c3730e11 0x8543364555878a 0x1fac36d85ca97c7 0x2f9621380c5152a) (w 0x98413e809d02ad 0x1cc40bf823f175a 0x164c16788c30db2 0x1f543a4865b123a)) (q (w 0x25a25f3cbb30e82 0x50c1324be98812 0x2fb6185897297d7 0x2fbe3e0854f16a1) (w 0x2c543a188950de6 0x1d143f04bf1884e 0x20ea5f9c5930dea 0x1b6a5fac4d309a2))) (q (q (w 0x3143e487e70fd6 0x2de65bc87308db7 0x25ca44bc8971215 0x1bcc5a8497397e6) (w 0x242c44b87430a9e 0x97a44bc30b0a02 0x221c0d6490b8296 0x20941774b5185ea)) (q (w 0x222c3204bf79766 0x120452a847a97f3 0x2fee120825e94ab 0x17125fec24504f5) (w 0xf225ffc4290a12 0x300618583b50856 0x300e0a3821d0359 0x11324fbc9f70739))))))) (q (q (q (q (q (q (w 0x30161c783330696 0xe3c17c89f90899 0x1542ef864c93f3 0x46a603c22d00ba) (w 0x14142964c098a42 0x19c1994c0b86ca 0x19040bb86d2981b 0x3046113852e981f)) (q (w 0x16a2609c22705dd 0x190260ac59507de 0x12c18f4c178a0e 0x306e08e80909833) (w 0xb4460ec22305dd 0x2bae09b8aea983f 0x914610c5f30c51 0xda41944c238306))) (q (q (w 0x30840c14c2586ca 0x25de4bb87e09843 0xa02613c59b0fc1 0x152424a4c2982e2) (w 0x230c0cf825e9857 0x19ec48e865b05de 0x30b60128302833f 0x17c2617c1770bd1)) (q (w 0x30c07245f184a6 0x4cc3894c3180a6 0x21ae2e8886a8e27 0x16aa619c0b50155) (w 0x7e40c24c3589ba 0x6b261bc1a9035a 0x17444b14c3980c2 0x30ee2cb85aa92c7)))) (q (q (q (w 0x3920c2c1c90309 0x2d840d54c3d80ce 0x12441404b618352 0xc342f54c3f96ea) (w 0x53c1324c41866e 0xb4461a4c43859a 0x30ee1648c3a986b 0x1c5a574cae90c81)) (q (w 0x65c2564c45855e 0x31262c885c8988f 0x6b231ac00f0c69 0x30da625c00f002e) (w 0x7740d64c4d8c52 0x314603e804e989f 0x86610f82190c81 0x7b25fdc2cb17f5))) (q (q (w 0x15c19741ed804e 0x1a0c3124c53861a 0x315625984848c4b 0x5b2063c0c71389) (w 0x11cc62a49c589e6 0x315e1a2832898ab 0xf32622c2451889 0xa42064c0c9061a)) (q (w 0x13ac2434c5981a6 0x2bea62dc4c102be 0x1d40184afb940e 0x2b0e25b8ac298bb) (w 0x317e16382cd0c89 0x13e2630c46f0901 0x4342e0807700f2 0x318e16486e089f3))))) (q (q (q (q (w 0x242561c1631585 0x43408b82db045e 0x752632c075020a 0x434083807701de) (w 0x58c5ce4c6785b6 0xba417381d4973b 0xb340a7825e98d3 0x31ae10d8826829f)) (q (w 0x2a636c18d18b1 0x171a637c0cd01a6 0xba442a4c718a0e 0x31ce0f0825e90ab) (w 0x16ac2e3852305dd 0x31de2c982cf18eb 0x31e62e38ba105dd 0x31ee2e8839f08cd))) (q (q (w 0x1e36634878d03a9 0x14a263ec9eb05dd 0xba454b4c7f8a0e 0x2a5e36684a912ce) (w 0x12b2640c0cd0015 0x12a258ec4bd163a 0x30c2f44c8392ce 0x6f60de8c68990b)) (q (w 0x12625a4c5d31691 0x12662808bb31022 0x204626282311729 0x7124c2c5cf1309) (w 0xdf40ea8237174e 0x1f7c366821112ce 0x9442b38291097a 0x17d2643c571052e)))) (q (q (q (w 0x57c4a94c89897a 0x322e1228b7692a7 0x2c5a646c5130951 0x10e463d4b178272) (w 0x276603489d8991f 0x4b2648c4f303a9 0xd641814c93840a 0x325e5da872e992b)) (q (w 0x122464ccb13090d 0x327633d87149937 0x327e2e384ff0951 0x2e3a487c4c5121d) (w 0x32862e3805d0a0e 0x2c4a568c56d15a1 0x2c4e2448487005a 0x328e2ac855d04e2))) (q (q (w 0x752652ca53134d 0x9bc13a824d02b6 0x8d44ec4ca7925e 0xe3418881a4846b) (w 0x13545db438d884a 0x276620c833e89ab 0x32741794bb78826 0x2da65b48b8e9953)) (q (w 0x8ac383c70701cd 0x107c36d4cab80c6 0x32be18188a8995b 0x2aca655c1331955) (w 0x24846464cb18836 0x157c2cf8cb383aa 0x1bd45dc827c996b 0x2d7435d86b7123a)))))) (q (q (q (q (q (w 0x2ee610d8c7e8d6f 0x296263fc18f190d 0x3b40054c878a46 0x32e60c78b1c996f) (w 0x269a46ecc6911b9 0x2594005496f92de 0x7a60f484fa934f 0x29f265dc3c1151d)) (q (w 0x29f6280830b0fee 0x138265ec4c30b1d 0x1c4456649ef93de 0x32fe1d28302959b) (w 0x32e2660c2e90535 0x1cfc1784cb98ae2 0x32261508c888e7f 0x2c725f9cbf317d9))) (q (q (w 0x8ac1794b1d8ada 0x331611781d49987 0x32c2663c5050c55 0x32340ea4cc987d2) (w 0x31a414d856704a2 0xa8463f4ccb8aea 0x333648e87ec98ff 0x29aa40ac04b1029)) (q (w 0xc1446a4a3d947a 0x333e25484a702e2 0x33461bd837708cd 0x145c1c08383118d) (w 0x33563f7884499a7 0x24fa66bcb1b0d01 0x336628d831f041a 0x24fa66dc7111725)))) (q (q (q (w 0x1a8266ec30502e2 0x22d2350c26510b2 0x26ec49848598c76 0x24c64c381d4916b) (w 0x271624289c50911 0xc9266fc0490959 0x52c33186370dea 0x338e64184ac99c3)) (q (w 0x15d414d81931261 0x339632a82649263 0x752498cc691261 0x28cc2e18ce789de) (w 0x33a62df855f0b3e 0x1bc66580d3063d 0xb6c09e8193191e 0x1afe2ba86be9997))) (q (q (w 0x752675c2030a7d 0x33845d64b299652 0x33ae1068cea99c3 0x151a676c82510c5) (w 0x2d0c5384cef83ca 0x5b25a1c4bf08e6 0x33bc2434cf1800a 0x10542e04cef95f2)) (q (w 0x15c447344158b3a 0x31263f78c4891cf 0x157c2cf8a3303a9 0xb8c2898cca99e7) (w 0x12fc4c64ccb85b6 0x33d6634812c931b 0x332e20d8ccb19d1 0x28f2536c4b314d9))))) (q (q (q (q (w 0x19ba51ec55f0b22 0x17a462f4cf798d2 0x236c32e88c299f3 0x167c6484cfb82e6) (w 0x13cc6348b289923 0x10742dd4b298b82 0x14c073441d89e2 0x4dc033829899fb)) (q (w 0x34060028cd699ff 0x1b7a491c1371245 0x32442e146df86aa 0x16ea648c2db0b7e) (w 0x205466c45bb8dbe 0x330236fc517127e 0x1b7c4b548158326 0x2dfc16d8c690326))) (q (q (w 0x12d420d841d0b7e 0x145c0698cd88dbf 0x64c174896b0536 0x27125bfc4b50ada) (w 0x330600289c58606 0xe2c1b6850512e1 0x336610d8c5e92e3 0x2dfa681c41b1921)) (q (w 0x1b7e36f8d030ac6 0x146a1b0c07906c1 0x33b443b4ac5958a 0x20562ba881496ff) (w 0x100605484010781 0xb0e12888d10586 0x98202bc0570355 0x2e42676c23f102e)))) (q (q (q (w 0x17445964b918ade 0x28ce2ba8a32965b 0x120a271c1dd09c5 0x15dc43044838ae6) (w 0xf762bb83dc90c3 0x2d3a5a2c4bf1689 0x52c1924b4f82fa 0x3416170883c864b)) (q (w 0x2ca211ac13b0469 0x4ec6324b2985b6 0x2b9e2b68ae698cb 0x2d12683c06716a9) (w 0x211a2acca6f0ab2 0x106c42d4847883e 0x2f0434b485b85c2 0x216e14f885a8d2f))) (q (q (w 0x16fc2e1859f19cd 0x18c0744b4585b6 0x11440964bc18266 0x264c02582111206) (w 0x1fc58e893f0952 0x4fc239856d0316 0x63c2ba8a969207 0x155c2b1829a952f)) (q (w 0x339e0f18528963b 0x1e3663489a10f19 0x98a1ffc3ff0c25 0x2dfc17841498292) (w 0x1ae606286b89343 0x18603081330e0d 0x33ec46d8c2f18bd 0x236e59d89328e0f)))))))) (q (q (q (q (q (q (q (w 0x119a59dc13d08cd 0x106c46d4b7f8742 0x22d45b248db85c2 0xb8420d8ad9021a) (w 0x231a45ac8db0ba2 0x30ac3f048c79926 0x2b662e68aa291b7 0x223c182886d00dd)) (q (w 0x21b621387cf0fde 0x272617089c903a9 0x1fb25b2c55f0b7d 0x13bc4984c2f8176) (w 0xb1c27144ef8b7a 0x239e473879c89c7 0x239a498c7490f95 0x98a473c4410786))) (q (q (w 0x184c42687ef10c6 0x19c0a580e90c2a 0x17343bf876d0f66 0x239e09b842711ce) (w 0x324e2ba8ccb0f29 0x1d7e033814b0ebd 0x1eba649c3c31925 0x239c64985cd0ba2)) (q (w 0x213437286a091cf 0x12e43ce46a18296 0xa9457348e791ce 0x1a923c7c8e70f1e) (w 0x239e621826502a6 0x1a825b5c84d16d5 0x19c0d686330836 0x52c3ce87950b9e)))) (q (q (q (w 0x17a46388c5e9997 0x1544121848105fa 0x98c1328c310a9a 0x213437287ef0c36) (w 0x6b431986310c72 0x1e6c113814b00ce 0x1e3c3b087730f2e 0x1fbc21385ca8f1f)) (q (w 0x4dc03380e90c26 0x7aa618ca7509fe 0x293a5a1c4e71686 0x173c36f4a4f860a) (w 0x2d0c36fc7830f2a 0x1e3e3c783c31862 0x1e725a1c3a108c5 0x15123c7c7610f1e))) (q (q (w 0x19c5074c318a26 0x223a685c78f1a13 0xe241938a7b076a 0x3a45c0844b00ba) (w 0x1c9c30e87cf1026 0x17842bf87290e3a 0xc9e3c783c31a16 0x28c22f0c0bb1879)) (q (w 0x2c9c225488f858e 0xc9e09b8326964f 0x1d82685c19303a9 0x33641794d0d9a12) (w 0x1742f44cd985e2 0x34343c74d0f99b2 0x1e5c2668b6a9a1b 0x106c1718c910b86))))) (q (q (q (q (w 0x1c7c3ca8cf7039e 0x2ca25b5c5790552 0x5c43cb82970ac6 0x106c0d681ab0296) (w 0x33dc3cd81cf044e 0x2dac2ba87950ba2 0x15fc394863b064e 0xaa405d8d0d01be)) (q (w 0x37e3b9878f0af2 0x30f2193c94b05b5 0x15fc394861d01be 0x2df404940df8f1e) (w 0x41408bc0f1022e 0x1e0c06f87608f1f 0x10e4040812c81bf 0x104420b833e9653))) (q (q (w 0x30f65d4879696d7 0x2c8a648c3e908d5 0x2c8e1e1879d097a 0x1b32474c81311d1) (w 0x32e625e8cb90096 0x702591cb2301bd 0x8140ea4cf795da 0x2c8e59187829a1b)) (q (w 0x2c7a688c5cf1911 0x1e7258fc18f0aea 0xe442934d139a22 0x2c8c68987829a2b) (w 0x1f2c4364b2381be 0x1c743e5c7ef084e 0x2832436c7950afe 0x283617a80e9042a)))) (q (q (q (w 0x2832436c18f10d9 0x21b45914a0d97d6 0x167419f486d81be 0x213c2df8c8f17d7) (w 0x8444b3841b027a 0x2d9458e84a90d9a 0x106c0c785750b7e 0x343e687879a9a27)) (q (w 0x1b340a1837d19ed 0x8f42b387df04c6 0x17446874cf7831e 0x30c50682c51a26) (w 0x38c07480bb017e 0x1ca432d867b0c3a 0x2c7a506c18f0afe 0x344c5b286cd0096))) (q (q (w 0x2d2a687c41b0786 0x2c02689c33f0866 0xa6c40a8c9f0abe 0x2602580c18f0aea) (w 0x704233806f0a6e 0xf34028841f060a 0x14de2a980e50fd6 0x50c29b80bb1601)) (q (w 0x984132823d0a9a 0x63c20d8d0f058a 0x43405181088a6f 0x31a403b8b03046a) (w 0x28e2ba818f0536 0x264c4c0c06b0015 0x28c2b3825319ee 0x1ca432d85750e9e)))))) (q (q (q (q (q (w 0x2c7a051c41b0afe 0x15d42b38cf71326 0x205416d80a29327 0x15fc394865b1326) (w 0x3bc66240a38786 0x1d401581090382 0x1d3c0058b0318ca 0x31a40ae8ade9327)) (q (w 0x34c066800b050e 0x106c0c7899282bb 0xb6a4c9c0cd01a6 0x704182806f040e) (w 0x9942a98143079a 0x1444c982c504c2 0x1f3c05180bb01ca 0x196c0c7861d0e3a))) (q (q (w 0x14dc2e8857f0e52 0x1f3c50681310266 0x196c30e871d0fde 0x28e3b9857f0e52) (w 0x2d1411d83ab1861 0x28c59145378ba2 0x344a051c86d01be 0x2dac2e88aef09da)) (q (w 0xbe4210486d827a 0xf1c02e86d30652 0x38c07480bf0186 0x1e6c09b83970ffe) (w 0x1ca430e87950f2e 0x10862bd87270d2a 0xb6c03b8c1b0211 0x205463481b90376)))) (q (q (q (w 0x63c2ba829b052e 0x118c08f80928373 0x1d408480f116fa 0xb1427c80b900d6) (w 0x8f42b1825304c2 0x4f408b411f827a 0x7dc352411780ea 0x45c08482c505b6)) (q (w 0x14402e805500ea 0x34c06680e50016 0x1d3c08f81b90176 0xfa46218bc1027a) (w 0x106c25b84bb0f2e 0x6e662f88e6823f 0x196c2bc83c3023d 0x37c2bd87290c3a))) (q (q (w 0x12ec21087731646 0x2c8c05180df096e 0xcdc2688d148147 0xbf442040df96e2) (w 0x1a7208fc153166a 0xf2c38283b516be 0x10862f48cd88377 0x3142051c0a30f05)) (q (w 0x90413044d180d2 0x1f3c3f7886e89f3 0x1c160628a8c8d4b 0xa040638ca116a9) (w 0x247430e87ef061a 0x15ec394871d1796 0x2f2a420c0c51516 0x2dd42bf84ff177e))))) (q (q (q (q (w 0x1d324c9c0c50fde 0x1d3625d8bc10a6e 0x3143e88c291325 0x1ddc20d874c9327) (w 0x12ec4c986131526 0x123c38288410efa 0x26b23a6c19d018a 0x1d3405147779326)) (q (w 0x1c14683875c8e9b 0x1d342bf87290c3a 0xd045bd474d8146 0x31c420f8b7708ce) (w 0x26142c8859d0b92 0x98c16282c703be 0x1e6c2e7823f04c2 0x106c42687490a6e))) (q (q (w 0x12f43f6865f123a 0x18c098879d0e9e 0x1d3406280e501c6 0x1f443f648418146) (w 0x3144208a0d8c26 0x320c49f48418146 0x2b7e09b8794951b 0x210450680c501c6)) (q (w 0x21063b980a3018a 0x1db4332861b1a0d 0x2a4a3b6c0c50fda 0x332c3cb4a93941a) (w 0x1d843cd84b5044e 0x2b9c22085cf0bea 0x341c0628a0c9603 0x2c040628a930eca)))) (q (q (q (w 0x28c13b82a50eda 0x28e3b9874d1082 0x327a3a6c4bd0549 0x1db62ab855f0b22) (w 0x2bf458f804b152d 0x2072420c4b708e6 0x2bf4592830509fe 0x1abe0a586ae903b)) (q (w 0x283603382250359 0x1082549c1931689 0x2bc05880e100a6 0x2e5c08a881480a7) (w 0xb6c648835506ae 0x312419f841d1662 0x332420f84390866 0x21b208ac13d0786))) (q (q (w 0x4f41e18115191e 0x1a9420f8b4a822b 0x6b412e86a301b6 0x1c741e1822700a6) (w 0x15fc394863b0cf6 0xc9a20ec79d027a 0x344c276884f172e 0x1d8420e879b191e)) (q (w 0x1c7409e81150552 0x1e743ca857f0836 0x28c05683c30f06 0xaa60c787ca822b) (w 0x14c66c8c8501cd 0x2bc05886710c26 0x107609b86e0864f 0x31242df886d858a))))))) (q (q (q (q (q (q (w 0x12ec1544a97884e 0x11242038a968553 0x4dc38e87271026 0x454213879d0afe) (w 0x30c06d8420822b 0x310254bc0af0162 0x2c06199833105f2 0x39a210c0550841)) (q (w 0x2bc0588421152e 0x15fc394861d0cf6 0x15418687cc8843 0x10840708b009607) (w 0x118c42083870f2e 0x2c41e1841f0856 0x4f43938695015e 0x1e6c2bf871d06da))) (q (q (w 0x20740dd87968843 0xf0c1f4836d0842 0x1f3c38f86e50162 0x19ec54b871d0fde) (w 0x1e6c3ce857f0e52 0xbba0ddc0a30836 0x89c02981ad04ba 0x19ec31d81bb0ec2)) (q (w 0x1e743cd857f0e52 0x45405185d90f06 0x6ee0a58c3680a7 0x45402985d10f29) (w 0xe244588a7a80a7 0x204c2258b81084e 0x1c7439387cf0fde 0x109c3ce857f026e)))) (q (q (q (w 0x14e05180b100a6 0x32da08ac5df1899 0x976083810d00ea 0x33f2029c0530ee5) (w 0x30c58144218186 0x2106382879c903b 0x11fa581c0c51609 0x1de45fa8019002e)) (q (w 0x12dc2a88245171e 0xa040638c710856 0x264c1b6830d04fa 0x247437287ef0fca) (w 0x1ca438f871d1796 0x314545848f0af6 0x5dc001430d833a 0x18ec14080c71896))) (q (q (w 0x15fc1138729123a 0x3143be830d0eba 0x11fe25d8776861b 0x19c3808c030be5) (w 0x9140b987790a1e 0xa045ba842d0966 0x1fbc3f2899304fa 0x1ca438e891d0c76)) (q (w 0x147c23f875d0afe 0x123c420877f061a 0x14e02980c50146 0x2a5c21388e90cf1) (w 0x1445f181c4861b 0x4dc338861301ce 0x31fc3ca87cb0176 0x1e0c1508d11031e))))) (q (q (q (q (w 0x1d7602984bd0786 0x4dc2fb861d1261 0x1de63e784270796 0x2c02186c0db0619) (w 0x52c1c381ad0d62 0x1b7c09e879708ce 0x173c1e1841f0856 0x21bc3b087950836)) (q (w 0x1d84113806712e2 0x1f3c05880af0f36 0x22bc0dd46b18fde 0x177c33a87970c52) (w 0xf0c0618a970dbe 0x1e6c05780b1091e 0x30f20ddc76100ce 0x6ec35886310dbe))) (q (q (w 0x1d8411383c300ce 0xc343bc41bb8f36 0x6ec186c137064e 0x13ba0ddc79b0ec2) (w 0x64c141828905b6 0x2b9c3f787cb147a 0x109c02984b90b9a 0x144c1628908864f)) (q (w 0xe1c2038b4519d2 0x19c4368844b0892 0x324c2138137064e 0x1e0c0dd85cd0972) (w 0x1d7405180530ada 0x2a54330886e8377 0x16ea193c4270fda 0x119c0c589030eda)))) (q (q (q (w 0x504437841f18ce 0x24743a788d30e92 0x2a7c3f68cab0cca 0x1e6c06283c3097a) (w 0x1c1c3cb44ef8b9e 0x198c30584b50c6e 0xa943f682270bea 0x106c277876104ee)) (q (w 0x14c05687950b9e 0x6ec06280af0162 0x314193879b0146 0x4cc55c40a38376) (w 0x19943a7861b064f 0x9dc15287ed0a6e 0x12e43e187950836 0xf0c0518ad915ce))) (q (q (w 0x1dcc0dd80c500a6 0x28e079833e80a7 0x3ce2bd8a5b11e1 0x6ee01480250125) (w 0x13be21583b50795 0x14bc29684d9182d 0x86634e82190722 0x319a26cc3b7178d)) (q (w 0xba458e45378276 0x17d603e80928b77 0x242a330c3731459 0x1fac13046b1902e) (w 0x1854309884d0f9e 0x15a414946df81c6 0x153c1e447078ab6 0x24743e78a648ebb)))))) (q (q (q (q (q (w 0x1db62c087290e3a 0x1de64db86ef107d 0xcc23becce501d1 0x153c548425b84b6) (w 0x1ae42a988d504fe 0x1dfe0bc89b68d73 0x5360a682fd0901 0x5e418580c50d71)) (q (w 0x1ae64068aca8903 0x20e40f5855f1569 0x12fc2738a5f06ea 0xdd64d789cc83d7) (w 0xbca3e5cb571391 0x8cc0ea480d842e 0x205e18589068467 0x217438f86e51225))) (q (q (w 0x210639287110e3a 0x21be44b854b14c1 0x1f1a44bc05b14f1 0xc443fc48d580b6) (w 0x1f3c59343118a06 0xb342f945038fde 0x123423984c88ff3 0xbdc26681430916)) (q (w 0x1944cd852f035a 0x14045b840658452 0xca400982fe8993 0x1c408648e98662) (w 0x240e62f82f080e3 0x241e05880af0bd5 0x1c743e787ef1605 0x124a489c5831213)))) (q (q (q (w 0x26b21e2c54f078a 0x1f1c2f4493199aa 0x266e53c86849327 0x2f2a4d6c7ef16e9) (w 0x24740628a2d987e 0x28f638e87ef0e52 0xf3a4e0c05d1381 0x2d62189c0c30626)) (q (w 0x2f3c2e34a5b876e 0x2986280885d0fde 0x30e251eca3d0b05 0xd6c2e04a658452) (w 0x160c11388489517 0x2a46213886e9093 0x192a186c30d1245 0x2a0a54bc22d0bce))) (q (q (w 0x1b8c178866d09c6 0x5d40a58bd70ce2 0xc2c450838f0ef2 0x6b2271c067026e) (w 0x19b61138bed0dde 0x154c1e28a5304f9 0x18741fc88cc878b 0x112c14c86dd015a)) (q (w 0x17242cc87388533 0x28c4120887487f3 0x294e12c80528ddf 0x19ec3f7880d07f1) (w 0x1b7436882f9060e 0x109c225889d1142 0x89c4e8873287f3 0x1c443498637072e))))) (q (q (q (q (w 0x22d609888b4913b 0x27461ee841f0b95 0x1c8a55ac8250b8d 0x5cc60747238a22) (w 0x1cec64385c69573 0x33b4329865b0fde 0x2c062c9823f04c2 0x1d72582c4391685)) (q (w 0xc7a1b2ca4d06ca 0xa5c28883d512ca 0x25ba3aec4a9095a 0x1340cc496f82fa) (w 0x261a58ec4a9094e 0x14aa58fc5570aba 0x1044559452b993a 0x39c1d683309567))) (q (q (w 0x1ca4393861d0d2a 0x4f445d8b4a875b 0x3a2591c4110af2 0x8441754b258066) (w 0x2cc6031874e964f 0x12c25a1c43708cd 0x12c25abc4731a16 0x15cc1ec8b598aca)) (q (w 0x2e5e1bb833e96f7 0x2aca54ec4351539 0x10dc6584ab38862 0x22ce2ab88b2977f) (w 0x2f1e21485050b95 0x3645e7c0d10015 0x39c00780e297c7 0x5460a8847c801f)))) (q (q (q (w 0x4dc10e82d116a1 0xb441648b7696a3 0x305e2ec85c2981f 0x59424480250381) (w 0x11cc25a84a69837 0x15844414c298ada 0x12ec65a48838aae 0xd140ef883a9863)) (q (w 0x69e113852f034e 0x125a61bc409066d 0x27fc0738035006e 0x94c06880aa892f) (w 0x2a1c50040ab877a 0x229a4ffc8270afe 0x3c0738245006a 0x18744ff827d0502))) (q (q (w 0x15fc394891d138e 0xd63fd89d6801f 0x1fee215842d1731 0x2a8a453c13f1219) (w 0x27fe1f2890d8ba6 0x192500c59316f1 0x10cc59140658736 0xdcc37f84e4950f)) (q (w 0x2c8e25a848889cb 0x64c33782110d7d 0x89c5fb466f839e 0x242c0a68bd896f3) (w 0x18c432986e31806 0x1314590465388de 0xc57584e29873 0x1a3407488170032)))))))))) (q (q (q (q (q (w 0x30c5eb86710c26 0x19c09b87cd017e 0xf9c2138c390ec2 0xc2c3cb83c30882) (w 0x256a271ca910f36 0x172432887490dde 0x52c5a883f90712 0x1f5c20487d900ce)) (q (w 0x109c09b8593059e 0x1e6412c80530f3e 0x12f41508b8687f3 0x12e416046ef84ee) (w 0x1dcc14f858f0532 0x109c2b8813707f2 0x1e64377876100ce 0x138c1e1844107ce))) (q (q (w 0x1cb446b42998f2e 0x26e41498193125e 0xb062b8824b053e 0x20621fcc13305c9) (w 0x14f423384ff083e 0x4f41fc874f0756 0x1abc43d84cd080e 0x1b943ea87ef0cee)) (q (w 0x18cc3188637109a 0x138e32c879b059e 0x1cd432d86e70d5d 0x151c2668a590e76) (w 0x854112874f0756 0x164c0a584e3035a 0x174c32c879b059e 0x1e7c32c879b0972)))) (q (q (q (w 0x2a02271c77300a6 0x59c41e800b032e 0xb044a58c69125e 0x15c4271824b053e) (w 0x1e5c14c879500ce 0x142460083368583 0x2d1c5a982f90bd6 0x1f3c42e81f5029a)) (q (w 0x11bc31986310dca 0xbe65a38cf883eb 0x2f6432d87cf1216 0x2a0c17e86ed0dc6) (w 0x52c185846f126a 0x19c3bc817502f6 0x194c0a682f889c7 0x1bdc42e86e511a6))) (q (q (w 0x150c27f8b530de2 0x1d3c1d584e3099a 0x300c0d68215044a 0x19b43cd85d303ea) (w 0x52c3bc817b02ea 0x2a0bdc46f00ce 0x31a406980cd02ce 0x7d61258293052e)) (q (w 0x40449783ab1289 0x1e6c3a789271236 0x6a411382250286 0x5c409e806711f6) (w 0x18ec2b8829f03ea 0x7d40b889b70df2 0x23320fac29f0ae2 0x39c07480bb015a))))) (q (q (q (q (w 0x5ec0fa877285f3 0x1e543cb82c10f32 0x20bc3cf417b8532 0x5c40c7879905c2) (w 0x6f414941f5858a 0x24e40b0892703ea 0x6f612582a10ae2 0xa5c0ad81f51235)) (q (w 0x92c150857111ba 0x2d243cd81bd18de 0x5ec3b082990f2a 0x173c59c41bd8f2e) (w 0x2d245f9879a83eb 0xf3a0fac1f50f3e 0x234c4f8887b0ff6 0x1bc437b86e50faa))) (q (q (w 0xb06167830b08de 0x138e5ca823718d1 0x7d63cc81f50f29 0x1d145ae854b0fc1) (w 0x2fb437b86f511a6 0x7d426285438f36 0xa643cb87990176 0x5720fac17b0ec2)) (q (w 0x32ac3a780d31302 0x174c2b3879b0526 0x12f40c78c891972 0xf0c2b880bb03ea) (w 0x1d8415082990f2a 0x150c3cc41f582f6 0x1e542b8890f0a87 0x10b457b45478542)))) (w 0x152e52c887b0f92 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,234198726703366148),(7,544965794434646038),(8,544965795038437381),(14,1026920227353051177),(26,1396182408629723183),(34,6494006103054195196039),(41,139103724535895),(43,1333091880732508167),(48,26391030710289),(50,61151141169391593414703981282243977233),(54,11275468937),(55,1071984270166769830),(56,990895282853150733),(57,1207024626471903236),(65,68010157747887788702957702),(71,1121523314164293729),(79,155037179535383),(81,9224371956932157210771),(85,968374535534575763),(89,544992185599582249),(99,170430141227027),(100,1540278906819895303),(111,1010274538049956106891910897742),(121,66528037576796),(122,7674638263316085088398),(133,1004423675800354956),(135,1153060606586691772),(136,7674638251220450508936),(138,6003845798770920023015486570676228),(139,8301732974134400450693),(141,8389599342),(143,13135468944695324999685),(164,11363433067675876753413),(166,1603336999258103813),(167,1387164214124494893),(168,13134568224772871004165),(171,6247229764068414440926157362839558),(174,70126220793698691430146184),(179,101167217877125),(183,1026918033095172228),(189,1121521663822454825),(192,17531416839961858464342022),(194,10847144912193042309126),(207,15975150614050240872489),(208,1139547611097309365),(209,114861087508179586625601596),(210,29319919505397767626555414),(211,4103740029629605220166494898863446012813713446),(220,122112871430319654238846982),(221,7674732831760427630725),(222,1121521663823224919),(230,220455974060076),(244,1135039063399170225),(245,77380587629366377950445736),(246,98967322140813),(249,131957302001805),(250,9187505470037845753943),(254,1396146124410445839),(256,15680227885003563122702),(263,9335174032859279851704),(268,119697233454442779676983337),(272,175925887344657),(281,1085469776657350801),(282,95119098388615),(292,14646976032994075500562),(301,360326455244275720),(302,8117414157133011886214),(316,163279624388616),(328,855785096552431766),(332,1121521663822536791),(340,124830483246286120871010391),(341,4169419077550258593824),(344,15385134029617613914138),(346,1135011022027194523),(351,1108009767241474203),(352,888878730939250190068209852438),(353,619039843447665078387598647479),(362,4575067281746565644332),(365,16980091054),(370,1441184868859117585),(380,84633883999871256225906696),(390,4169401057655667466281),(392,13208377720165559361615),(393,1540287703718486023),(402,108209781791927237838544937),(403,18790662161),(411,224306412503116),(420,3579082725450534092808),(422,1477240606530576454),(424,32987496497172),(432,8707854109071898083473),(434,108211478892374324280942662),(437,1080987069898653895),(438,227056735150159),(441,224854020571180),(442,1333197440761012260),(454,34155954870289456265691158),(457,1837530776884428881),(470,933481146750405785069199556616),(471,180325276237865),(476,1751949738842415122),(482,33249260496571285398544406),(493,999917878962077846),(494,67103352950426848959185046),(495,8523368657784919343254),(496,27716862046),(508,175925887311889),(510,138555311251631),(511,1265541735216627734),(512,14363025563),(522,139104060399804),(526,8120967228),(528,1261055727171272711),(543,9076816018191502762162),(568,222108194734179),(571,170429872791574),(575,8892371067958779895863),(576,56630687752233),(577,70126220933327874010955926),(587,108209191496116882018402311),(588,563012082741067814),(593,72845455256526777146785932),(594,1333121018595975206),(597,14021128846212858519629),(599,923346238124064922),(612,1720437186975457367),(616,7305671852795540676743),(618,37783101318059662709833774),(620,1540282755446136851),(625,596757223680575940098652422277),(626,37480722248663321169739820),(631,188022595969046),(634,8449626711987856973988),(636,1387141674538803220),(638,633901471333153050184327233708),(641,124834577819939200553312288),(654,596758434119235748101247860910),(661,11843318662559812943920),(667,1139531663681945745),(673,1080990361184821270),(675,616563659551016712923811340310),(677,1010274538492732014452598603829),(682,126035018141784072717393970),(684,1139547611097505976),(706,1261038134985228295),(727,114852565098902885036040252),(732,77682819084263437972709545),(733,1130504123529347222),(749,213856219611140),(750,270242368068960264),(751,216055242866692),(752,153941761662996),(753,72845455265533976401526924),(754,13826097307),(755,213858904293420),(756,222652312633348),(757,224851335888900),(758,7748447747163028619411),(759,4612122917624860950560),(760,945856537129287827),(761,216057927548972),(762,7674566190327542120583),(763,153934379614230),(764,1445708812874547232),(765,3318029),(768,3481873),(769,3514641),(770,3547409),(771,234199826416320516),(772,3252501),(773,270246217769156630),(774,3252503),(775,3173083187703512612868),(776,153387912511564),(779,3449113),(781,3514649),(782,3547417),(783,3219739),(784,3350811),(786,2662693),(787,3350821),(789,210014103593039),(791,3350823),(794,1333088032240345093),(795,3481897),(797,3547433),(798,209460992016416),(799,213861052039244),(800,217707194990636),(801,216060075294796),(802,222105241501740),(803,544968543817842708),(804,4575211414528773963852),(807,167681563672652),(808,222657145061452),(810,2531609),(811,1715904446934171668),(812,563012082606710825),(813,3547445),(814,2548009),(816,33854018585804027250196524),(819,247718872373968904),(820,1787978535861379090),(821,1837518131762454546),(823,8560329682882506645654),(829,3547457),(830,3252549),(832,609136625549358428175966994566),(833,3318085),(835,3318087),(836,3318109),(840,508963388580560913),(841,3481929),(842,3514697),(843,180872884330534),(844,224307217989731),(845,3318111),(846,217709342736460),(847,636377351706831180215142916232),(848,1032519373351505834276999733268),(849,66524480405536),(850,227055460081686),(853,762589200042650530363560067078),(854,68915560935102388437680265),(856,3726512548007385628713),(858,23019364446),(859,4058747614811979702294),(860,3210003715043231154196),(863,71939646596753318401589398),(864,7047444454062500708488),(866,192970331111500),(869,8560329705973257527462),(870,8560329705973257527465),(873,218254266122244),(875,34156213124709237045723168),(876,1711436586065731629),(877,68725785681975),(879,28412966764657727915606036),(880,8120664096),(882,3416421),(884,544994935452770340),(889,3449191),(890,3481959),(898,66526292402229),(899,950363987329343654),(902,34156213174253781957345348),(904,3481969),(905,8121098257),(907,1860053722890649650),(908,6789217068525546537093),(909,63777626210742464689619076),(912,3121529),(913,74357830281905344760897734),(917,1337631218984419376),(918,846777897163571333),(920,14020088513050473963580),(921,1477242806694608904),(923,67076518019104),(924,115455884166449796097622060),(926,3137845),(927,32987496480776),(933,11275468809),(934,9187528014426543669428),(942,40878649505574645177769134382422311078),(943,3726481021160122482708),(950,544987237797257238),(952,162738928427044),(954,3579091739244308365320),(955,1044962115263848503),(958,2213847999418753777672),(959,13208332683068834242601),(962,228704928473108),(966,8191178622027588354193),(967,557139514502138156813596590216),(992,1540287703718486098),(993,14564376673),(994,9076653869361651949718),(995,1261037034869424133),(996,25636610142),(997,9445872508950931742894),(998,3468379737510031573000),(999,3383639),(1000,3383607),(1001,1139510223473770644),(1002,3416445),(1003,37783433305411993916112928),(1004,37783433323428041827393568),(1005,923346238124015764),(1006,217709812637772),(1007,1071984270166614182),(1009,170432557146134),(1010,227055459819542),(1011,188572552847382),(1012,15101321420),(1013,1540282755446104086),(1014,170427993726998),(1015,3383679),(1016,3137917),(1017,846776246486589580),(1018,130300450308196),(1019,15237506057473788264470),(1020,1769948192554000430),(1022,31131979875570177766735876),(1023,544997683829129248),(1024,3800277003554703802376),(1025,210015110307927),(1026,14020088513050473963612),(1027,4501501003276764282912),(1028,1724931989905735712),(1029,4169401060404446363656),(1030,175925014896672),(1031,1153058409375260853),(1032,75264524430412744175698053),(1033,3514721),(1034,1040432131183337622),(1035,1477237308465381417),(1036,210015110414430),(1037,14094852763866106617878),(1038,51682885238791),(1039,1387138925356941332),(1040,25636610158),(1041,1040449722765156487),(1042,3137857),(1043,8120565792),(1044,2875675),(1045,27649245216),(1046,60479448154144),(1048,270246217567748128),(1049,247725470517608480),(1050,1112492474403037332),(1051,563012083211083824),(1052,9445872508951536042172),(1053,3320765255823988736044),(1054,103366442524819),(1055,10920927384338228887560),(1056,13909353997715435724841),(1057,1153060609606779061),(1058,210014305050718),(1059,1932166842198753312),(1060,66528037117984),(1061,105015844151461),(1062,3416373),(1063,1153060609002676412),(1064,8781695141206178586793),(1065,1139511873076895892),(1066,828762948495548566),(1067,9445854497302006636713),(1068,238047019188260),(1069,633901773859710819173389476008),(1070,3383655),(1071,25636356187),(1072,8191322751510926254246),(1073,25636356147),(1074,9335052421375286984858),(1075,77380587521269540660576461),(1076,16980353230),(1077,1139548160853287093),(1078,12684566625),(1079,62129319952471),(1080,7932928714643804045462),(1081,68727597662268),(1082,270245118056103968),(1083,270245118056071188),(1084,270246217769025556),(1085,208915598639164),(1086,208915598770236),(1087,8560320698774472663204),(1088,209460656488486),(1089,1720513060862091414),(1090,1337602078235050020),(1091,2629929),(1092,2582850441485029261320),(1093,218256749289476),(1094,1400688211777126460),(1095,1819487788119498793),(1096,201766424133708),(1097,33854018585810625662386222),(1098,3449175),(1099,1842020079101992969),(1100,14027366532),(1101,3449161),(1102,15680241424942858838024),(1103,53332152868912),(1104,3579091732649788833800),(1105,846776247694688389),(1106,1333121018260430853),(1107,9445818456959042117777),(1108,76171182117838041390874820),(1109,623994324093810174514053849224),(1110,76473782494107423842164917),(1111,3449129),(1112,25636380763),(1113,1130522268155822230),(1114,76472970819332340091879457),(1115,37783433305410893599178784),(1116,828762948898160788),(1117,16980336855),(1118,9335097462319832735908),(1119,93702081444539958680616982),(1120,13209264933140576002086),(1121,170427993727014),(1122,626464158473250091408106291333),(1123,8191174121176740053134),(1124,216195324652552212),(1125,141304157569121),(1126,9076626847213997441172),(1127,12147925126),(1128,9224412492627606724791),(1129,3514711),(1130,1261037035473600517),(1132,1040454673789214919),(1133,14094924823110485860390),(1135,1139511873076895877),(1136,208915598770268),(1137,9335160511064878760114),(1138,1396146124611698710),(1139,93091014622874453569339398),(1140,12102523333613684621382),(1141,23689920544),(1142,436900847075950624),(1143,1585329197751697440),(1144,193521630584924),(1145,9076816018191838306482),(1146,936845489248256136),(1147,833265998501306502),(1148,563017030878855200),(1149,162730942472230),(1150,153935184920581),(1151,1035925232349929606),(1152,14020088513050473570349),(1153,1819630174875271200),(1154,563003286044246048),(1155,224853684822022),(1156,207264452108343),(1158,1121528813870391512),(1160,14020088513049064480837),(1161,66526963753015),(1162,74355948497810652302508182),(1163,25636356155),(1164,1121528813870391480),(1165,846777897297813668),(1166,3547447),(1167,197366028582950),(1168,1040433780048076967),(1169,508960088904769556),(1170,1031425482020004013),(1171,1121496924677243028),(1172,8523395679932774531204),(1173,108312969494662),(1174,153942432579592),(1175,12685058222),(1176,66528037625950),(1177,77380587498732848476881044),(1179,2924841),(1181,828761849185280148),(1182,7674638264415596716172),(1183,1121523316177813670),(1184,4612235513113841639501),(1185,180871810416648),(1186,8892267488468502978700),(1187,74357239914028594649227462),(1188,227055459819558),(1190,1121499673590669476),(1191,1265564827779727392),(1192,1121500773102297238),(1193,9335097462319832473769),(1194,9187586561774072807608),(1195,175929444081696),(1196,68725651243040),(1198,26390426730516),(1199,9076811514592278274246),(1200,972895730301067411),(1201,1139543212245655733),(1202,9076694401758298259591),(1203,131957435981998),(1204,4095641104608263618604),(1205,8781695141208258961583),(1206,508966136084504593),(1207,4501501006575768625199),(1208,62128246087728),(1209,563012082741321798),(1210,1657386792527913008),(1211,14094924823110485860422),(1212,77380144799408473029337248),(1213,9445746394416664912032),(1214,9445746396066469306528),(1215,1121523316177961144),(1217,544992186069606422),(1218,1139548161390158012),(1219,1126004373065261234),(1220,8389599326),(1221,846777897163235461),(1222,1139547611097505980),(1223,16108011631),(1224,1080981565830127687),(1225,122414069651370854932611078),(1226,1022420481855627428),(1227,1022418282630906004),(1228,8892371100950437871782),(1229,178676478173188),(1230,74355727132375417770549383),(1231,8523224525002509566087),(1232,423371353878691860),(1233,8449437547608159715461),(1234,9076626847213997645974),(1235,74356280539203979342659716),(1236,8523251547150365376687),(1237,8523251547150365401238),(1238,1860053173939920918),(1239,131951059410985),(1240,9076816013242291151026),(1241,8191183131675536392342),(1242,8117414159882596286597),(1243,1612345298226176038),(1245,125355601207437),(1246,1441214007192395808),(1247,14429888659),(1248,180326685523973),(1249,544961945942654984),(1250,626467786025566779028117192836),(1251,20804198419),(1252,9445872497403442348204),(1253,558497487125069900),(1254,162730942472228),(1255,12987985061900917964832),(1256,945851479941218434641363648622),(1257,13209309965288424726560),(1258,7674638256168252801157),(1259,1720545485649223727),(1260,123709890969806),(1261,3137817),(1262,194070110986262),(1263,1711436585461653564),(1264,1711506412167635004),(1265,8120967216),(1266,28992028782),(1267,1711436585461653596),(1268,10920720216006993453064),(1269,210014908588079),(1270,9150431836806961201300),(1271,33853944789819433645621292),(1272,1603350193599430733),(1273,1139542110049312935),(1274,13134568224769045602309),(1275,33853465129440271045066768),(1276,107607384908447333017559072),(1277,66522601144340),(1278,1697913689065578537),(1279,1121528813870391511),(1280,563012082606768176),(1281,688378080897308045903734677522),(1282,193520556802135),(1283,1612345298024325127),(1284,99143944944950097314693188),(1285,108211847827261846859669536),(1286,162730472669201),(1287,66522601127944),(1288,66522601144328),(1289,170430946533398),(1290,1603340847884836932),(1291,14094897806459651350560),(1292,66525151657992),(1293,14094897793815267631136),(1294,1585320401457242144),(1295,9076766462650871070886),(1296,972895727079120967),(1297,210014908981327),(1298,25636487227),(1299,8892262985418631422092),(1300,1085494518219399313),(1301,33853944789827131569438764),(1302,945900142710055526708168548374),(1303,175930249535520),(1304,222105241526313),(1305,8892375605650314944687),(1306,238052656504864),(1307,216195324652552200),(1308,1396172513025081391),(1309,11437445226701466550279),(1310,66527366406199),(1311,886432171481282684980134993958),(1312,999917878961037335),(1313,6287802010311564371225781291073540),(1314,7674638256168252850309),(1315,9445872508951535780027),(1316,9076883578782177681577),(1317,2751627281),(1318,1612345298024800335),(1319,180333263233032),(1320,4612122919274463854624),(1321,139103723774005),(1322,881501563282706316697627066372),(1323,222657614962764),(1324,1711436586065690677),(1325,188022797295635),(1326,193520556818449),(1327,9445872513900143747292),(1328,227056735281239),(1329,29319919527919614859411478),(1330,1333127614860394513),(1331,8892375604550803300525),(1332,1153058409979633848),(1333,9187550532977523703905),(1334,1085497268072390820),(1335,9335174032860353700024),(1336,1121526065091354820),(1337,6457112614906776092808),(1338,1121527164602982497),(1339,1153058409308528824),(1340,224855966539780),(1341,103366625970308452287348740),(1342,4169428079254102523912),(1343,1031425481885761669),(1345,1603340847884836900),(1346,1540278906820018231),(1347,1153060607929049209),(1348,66524144902182),(1349,9335178522163913728188),(1350,5050929130352703849243490825650342),(1351,9224493560170953719986),(1352,62129319977047),(1353,77380587593332082769060007),(1354,1544788004340949014),(1355,33852062992223840661471248),(1356,8302034753247350751377),(1357,70126147164355531113824388),(1358,77379554463065167384281233),(1359,1153058409375654104),(1360,270246217567698966),(1361,1153058409979633880),(1362,1153058409308528856),(1363,9076798002144061571207),(1364,9445746397715736666272),(1365,75264192600716641195188359),(1366,9076838537839242788999),(1367,1121528813937500375),(1368,9335137996365948010660),(1369,9445872500154771898583),(1370,21542944878),(1371,9445746396616225063007),(1372,17531453724441157293981700),(1373,1153060607593439420),(1374,1130525566757953671),(1375,68727597834343),(1376,138554573168781),(1377,1040457421158785193),(1378,594283460476730249893303926944),(1379,8117490733720645353617),(1380,1013431976446263501),(1381,170430141227061),(1382,233653805105169),(1383,9224385468831423414426),(1384,1121523315305283753),(1385,1657386792661942313),(1386,495449291633590304),(1387,8892253978219376681096),(1388,1139547611097522392),(1389,609136020754362200886062203014),(1390,9076798003793396162710),(1391,1835041),(1392,7932955736241568268438),(1393,9335174032860353724600),(1394,8523224525002509721750),(1395,1139547611097522360),(1396,30829748465705265861550086),(1397,175930249846837),(1398,131957436039345),(1399,77380587593334832286630057),(1400,8892371076208741654664),(1401,8523251547150365376678),(1402,71939646596776409689276550),(1403,1837528577726980174),(1404,71335183677961894102401192),(1405,886453927976544622506294968343),(1406,1040457421293019305),(1407,227055460081719),(1408,4612194958174321025044),(1409,1720563080654151735),(1410,8302025743848468381841),(1411,121504424468540),(1412,1031436478075805861),(1413,9335097462319832539309),(1414,619042261483807790925434208406),(1415,76473118411324069772697733),(1416,20871856238),(1417,1044961022799282325),(1418,1720443784515035223),(1419,193520556802065),(1420,9076798001593970114583),(1421,131406002446470),(1422,609138438975003871658447847592),(1423,135802438254779),(1424,1121523865061089449),(1425,9187519006130528878756),(1426,1261025489393451015),(1427,131404458836150),(1428,8301967182756507205777),(1429,13691822245),(1430,9335137996365679403184),(1431,76171403451734880096239771),(1432,1179657),(1433,238047958835238),(1434,11363649242107861958661),(1435,1333122117302255623),(1436,1153058409375260841),(1437,1153045214564942032),(1438,140754468692149),(1439,11363649242107862130708),(1440,14832672933),(1441,9445746396616157954208),(1442,1153060609002799278),(1443,188023401275411),(1444,1121528813467394217),(1445,77380403053828803833544864),(1446,1396149423549374502),(1447,13209264929289064030255),(1448,4612122892333006225416),(1450,1261055728110698504),(1451,609138438938101360918879723692),(1452,9076870067984168173734),(1453,544988887400448032),(1455,1603343596529541197),(1456,732948758531360015135107252228),(1457,131951059804241),(1458,1153060608063275196),(1459,9445818456959444689056),(1460,7464206539423253271344979938164740),(1461,139103322218702),(1462,36876406926330942429200416),(1463,1040455223477985427),(1464,210014103625815),(1465,8302034716959037333646),(1466,1720441585491435542),(1467,3505273228957730586668),(1468,563012082740985897),(1469,71939609662750368669941926),(1470,123709689569425),(1471,77379554490089513927573649),(1472,1585320401457225760),(1473,29319771904421380357472300),(1474,1121522215793647785),(1476,7220805244477473225539284711620652),(1477,141303955292272),(1478,1139547611097129129),(1479,30829305680793252013326340),(1480,1139547610023649464),(1481,1657386792662081584),(1482,8560118009301034123397),(1483,119860794851527),(1484,432396697558696012),(1485,67103352950438941372235908),(1486,1031427681043259561),(1487,8560329705974398263431),(1488,13503521126143398363185),(1489,8707908163813707972805),(1490,9076870067985174806567),(1491,117661570228361),(1492,10920927384338698674184),(1493,9076870068535266394247),(1494,1396172513025105961),(1495,1657386792192319536),(1496,115456917242671316058193964),(1497,210015110439015),(1498,227057540669543),(1499,15101305038),(1500,202317723697199),(1501,1337625717869289513),(1502,1477237308465479748),(1503,1153060607929024727),(1504,18790645777),(1505,13691822229),(1506,13577366650333441073200),(1507,210014305001551),(1508,12618969110135272038422),(1509,207263780880439),(1510,9187491977934352736390),(1511,968374535333134468),(1512,201764276387884),(1513,1603336999258267693),(1514,224854221955118),(1516,31131795439656287464644612),(1517,15034163287),(1518,4612091385279905505326),(1519,1112492474403037348),(1520,544992185599803414),(1521,118209782145156),(1522,60479649800247),(1523,563012082740944949),(1524,309518561313305554164793163820),(1525,139105066926284),(1526,1612350795918647383),(1527,13209409048328652177495),(1528,563010433473847383),(1529,563012082741321815),(1530,34156176249234388490338350),(1531,563012082740985904),(1532,2140070035821533782020),(1533,1387177408666705956),(1534,170428262178854),(1535,1720442134777831503),(1536,188023401308247),(1537,1333121018059104264),(1538,12987985061900783452168),(1539,277313379838514095941117673481),(1540,563016481458987089),(1541,1657386791655301168),(1542,180325276221481),(1543,4612113908225844682798),(1544,1657386792527724585),(1545,175929444237353),(1546,1711436585126060123),(1547,76473708756679523212951740),(1548,117661570228375),(1549,70126147164344535259332741),(1550,175929444237357),(1551,175930249977901),(1552,30829748429675369062522886),(1553,252556392626012362523747344390),(1554,180326282944580),(1555,210014305050683),(1556,1121527164602982598),(1557,1612356293946564646),(1558,13691822217),(1559,170434436194357),(1560,76473819464168312482922665),(1561,7748447760357436604563),(1562,1711436586065633325),(1563,15053106167432971141196),(1565,208915598770235),(1570,15237452002731642806327),(1571,74357498236005667501957255),(1573,1333091880732368901),(1575,10920963408737201324040),(1577,1477228511097069575),(1578,1085497268072390852),(1579,1477231810236170308),(1580,855785096552431751),(1581,1085493419445690537),(1582,7231862348606625349765),(1583,222105442885678),(1584,1603338098971279396),(1585,68727597391904),(1588,12819292332),(1589,66528037167136),(1590,855785096552456327),(1591,12282159236),(1592,210014909112367),(1593,11363685274753373192237),(1594,115466436739913713867169852),(1595,14095024016102748201013),(1596,945896818532990976500565655612),(1597,76473450434700800018735264),(1598,1720550987703746607),(1599,9187518997881305768086),(1600,100615448477828),(1604,1153058409308151977),(1605,28715198291620080034103340),(1606,74357830281905344559308966),(1607,9335137992517053178016),(1610,14832672900),(1611,209465354625127),(1612,8560320698773935521924),(1613,1044961022799282308),(1614,3023169),(1617,9113736533432499347620),(1618,1400679964164792358),(1619,828761848916811924),(1620,24763564064),(1621,7583481873),(1622,122603935817783),(1623,76171182117838041390874756),(1625,609139345669368582630597296297),(1627,10402971780),(1628,75264155684703895750516887),(1629,619045283798388354345298444434),(1630,9187586560124268249257),(1631,1085491219281780868),(1632,626467786025566779028117192839),(1633,175929444007953),(1635,210014304919631),(1638,238047958835222),(1639,40878588658345834222172338505426288662),(1640,9445746396615621009568),(1641,8818584112558756855958),(1643,4990064567963310287404147288637574),(1644,1819630178901860384),(1645,1914091971422199856),(1646,1121523316176773159),(1647,74357498236005667501695111),(1648,463926290647785513),(1649,74357793388417197140197542),(1651,13577312605485356417069),(1653,9445818463007429484711),(1655,5192893616968946859784893688610984),(1656,810742502202318983),(1657,626473529050466816413817823404),(1658,8191178622027588354190),(1660,2250741493062791380996),(1661,4169419054460850004009),(1663,436900846270488596),(1664,4990064567963310287404147288637573),(1665,1153060608197533870),(1666,139100570427539),(1667,1261055728110870548),(1668,66523205206036),(1670,105015844151468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695529,get4 s2695529 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695529 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21bc2f5842d01bd 0x1a5438587451382 0x2fb437b885d0dea 0x30c5a4879b131e) (w 0x1e641858547017e 0xf0c3cb81f518fe 0x5ec3b082990f2a 0x263c31580de83eb)) (q (w 0xb3c2a540df8f36 0x37c5c6879f0b26 0x1bd43ea870b0e8a 0x5c44db86f110ba) (w 0xa842b880cd052e 0x1d843cb848f04a6 0x7d40de877302f6 0xf0c0668c7e81bf))) (q (q (w 0x1bdc34a89c08a8f 0x150c5f68a790a97 0x150e3cc830b0f36 0x11bc53c854b15f5) (w 0xa5a2a5c62f0616 0xb044db8171019a 0x150c5c6879f0a96 0x94c2a3879901be)) (q (w 0xa840de877303ea 0x9dc14c817b0ec2 0x22aa06fc7970ae2 0xd4c28e417b804a) (w 0x8fc35c41bd8672 0xa6600e876283eb 0x692160c4bf1535 0x2a3228ec30b072e)))) (q (q (q (w 0x139c5364543896a 0x152e1d38ac88a8f 0x2e62315c34b18ad 0x1b142174653869e) (w 0x1abe1d384628cdb 0x15ec38f87d510f9 0x293418483288d73 0x1b9e278848a8d8b)) (q (w 0x2e4a1bbc3770641 0x15b42a146ef9952 0x1bde3f78a248a87 0xbd23b1c3390a35) (w 0x31d23bcc22b0266 0x1fbc63b47e18b26 0x1c7438f87d50cf6 0xc7a3fdc57f0e52))) (q (q (w 0x35c3c6482f99a2 0x8fc1678aa09157 0x129c106851a91af 0x227430c48dd895a) (w 0x227409b80e6913b 0x242e2188aa6913b 0xc5c2b58403067d 0x6140ac440388e6)) (q (w 0x176c2f486230c5a 0xe400b80c5017e 0x23ec0d680e901ce 0x20620c2c22700ce) (w 0x2a2a487cc0b0a0a 0xa49ac55f06b2 0xb9249cc0c71596 0x16c413742e58272))))) (q (q (q (q (w 0x9e40d645638ac6 0x109418387cc8b63 0xe3c205844c9297 0x260618b872292b7) (w 0x26de25f84e90909 0x21d221dc43b15b9 0x17e417249b9859e 0xe240d242e58732)) (q (w 0xffc07341a5884a 0xf621ffc05502fe 0x17e62b984a70702 0x29361be838107b5) (w 0x2a0602a803901cd 0x20fa545ccdf0d01 0x251a13cc06704f2 0x1a8a4a3c573062e))) (q (q (w 0x432546c1e303ba 0xbfa15ac105056a 0x10c456e42ff8686 0xe7c2e984608863) (w 0x2a6e2398b22873f 0x2b260ed81d904c9 0x2942591c4371735 0xfbc0d34a51884e)) (q (w 0x1c443a488050f92 0x198c48e87d50c6e 0x133c2c982810cbe 0x14142838a010592) (w 0x1baa0d3c227106e 0x327429448059026 0x2d261d1833e9403 0x2f021d4c3a91289)))) (q (q (q (w 0x1afa4a7c399129e 0x19be1ea866f12ce 0x24a406a80cf0015 0x247437988c0819f) (w 0x23062e78bbe8de7 0x11aa348c22b0d21 0x10342d44b538282 0x764541440d89aa)) (q (w 0x5ea269c4d312ea 0x594243848906b6 0x100620082be82f7 0x1d0a5aec2451571) (w 0x1bce2e387490de6 0x14ba5c3c3970a4d 0x134417421f843e 0x12d42398c290952))) (q (q (w 0x13447b482f8ada 0x2cba026c4a70952 0x1fbc4014b2f857e 0x26025c9c5830e3a) (w 0x13a462a49818ae6 0x35c2bb83e297af 0x17402a86d297db 0x21c00a80e89817)) (q (w 0x133c608405980b2 0x21743f78976810f 0x281c51d49778a02 0x170429885be9477) (w 0x1f8e3f185c69873 0x22aa4c0c4b31301 0xe2422348ab8276 0x1ac4ea44478852)))))) (q (q (q (q (q (w 0x11cc25b8b9e93ab 0x30fe06a812c987b 0xa5a1efc31d07bd 0x31062bb825301a2) (w 0x1074621c1db05e5 0x1ca433d8137001e 0xaec6864c498b06 0x1b943ea81a2989b)) (q (w 0x3146108851a8347 0x254e23984b712a5 0x315e014835d0605 0x12a40e0853103d1) (w 0xd8e1b1836483d3 0x34321b2c4270a05 0x1f1a0f3c2b303ce 0x11cc26545038022))) (q (q (w 0x6ac0b8806f0962 0x30341978525060a 0x2e92292c067033a 0x89c56981ab09fe) (w 0x319606b8ae4974b 0xf3c1e4854f15f5 0x10fa1e4c85d0f9e 0xa242f643bf877e)) (q (w 0xa6a21fc24b04de 0x64c4b5854f8422 0x2c6c36545ed8aea 0x2bee1de800908e6) (w 0x92c159828504dd 0x26ac1348c9a850b 0x158400384730586 0x12a2053c0a7077a)))) (q (q (q (w 0x294053828515f6 0xc7a052c4730aea 0xa6c1be80a781a2 0xaf400486cb0952) (w 0x11cc12580a50ad6 0x9ac58942858aea 0xa1421f80a11356 0x15ac15f82b7057a)) (q (w 0x92c2398575014a 0x7c405a8272814b 0x64c0ea8169090e 0xa16052824b08e6) (w 0x9ac24384eb18a1 0x17b414d829703aa 0xdf4052824b0142 0x11cc14284a90d96))) (q (q (w 0x7c413940a18aea 0x17b20f8c169090e 0x2840f881d5014e 0xa1436584a906fa) (w 0x11cc2ba8009014a 0x2c4c4d140a18496 0xf044d840a582d6 0x13ac19e827303aa)) (q (w 0x5ac243831f1626 0x325424240a7800a 0xb842738cf31872 0x12c18d85ed0a36) (w 0x15d40cb86cb0952 0x2c2398b0b0496 0x2c4c3e942858142 0x92c239828502d6))))) (q (q (q (q (w 0x1fbc58a8794850b 0xb0e3ce857f0e3a 0xb0e161811b0f51 0xb0e16182850f3d) (w 0x9cc27d82d903a9 0x121c589830103e2 0x2c0b580a70912 0x12a4253896b032e)) (q (w 0x28412584730aea 0x5a458981f0814f 0x11820f8c24b08e6 0xc0c24285310a66) (w 0xf041fd83f70676 0xfa416182bd0ad6 0x12c4b3829f0536 0x15d40cb86cb12ca))) (q (q (w 0x13fc050824b08e6 0x754050800b014e 0xfdc230443f83e2 0x14cc2b5833f07f6) (w 0x13ec15b85110a62 0xc0413982c307d2 0x12242438b13053e 0x75421f816b014a)) (q (w 0x13fc12584730aea 0x2960f88285014e 0x145c2f68c190d95 0x92c23980a50326) (w 0x216439440a5814e 0x19c50c40a78afa 0x15d418e8c46850b 0xb6428884fa8587)))) (q (q (q (w 0xc041398487067e 0x11cc005802d1256 0x12240b5800a805b 0x7c40ea88f3005a) (w 0x15d425684a70326 0x29416180a10496 0x16d427d402d88e6 0x7542b58193191a)) (q (w 0x9cc19f88f30776 0x12242438b130602 0x15d40f8800b02d6 0x11cc16180a10496) (w 0xb6052802d062e 0xef420180b50155 0x15d4125831d0016 0xaf427885a28143))) (q (q (w 0xd841ba40a58676 0x122c1f58143082e 0x167419f80a51106 0x1fbc394863b01a2) (w 0x2963dd85810e3a 0x2942d1833b0141 0xbdc34a8331070e 0x19c2c082850e4e)) (q (w 0xef4570856b057a 0x11cc2ba800b01a2 0xc7424e83050496 0x1eec25b876b062e) (w 0x28601684b3096a 0x133443e82c51145 0x1c7c17b87d50916 0x11cc3de857f050a))))))) (q (q (q (q (q (q (w 0x1eec0b583050496 0x12dc259876b096a 0xeec47140a5805a 0xcfc18086e68157) (w 0x5ac05280ab03e3 0x92c23985750142 0x5ac0f840a1862e 0xc605b8030814b)) (q (w 0x77c0ac862505fd 0xbbc4e683af0036 0x1c9c33d863b0d2a 0x89c14285830e52) (w 0x2843b0879d04b2 0xc1425b84b508ea 0xed41e640a1805a 0x19fc342863f14f2))) (q (q (w 0x6c17f83910716 0x1f3c34a89cd075e 0x1ca438e87270c76 0xc1411382850b06) (w 0x11d43b0879d0f26 0x28401684b7096a 0x3c42198b728143 0x12cc050879a82b3)) (q (w 0x64c2a740a1805a 0x92c2ba81d516ae 0xcf428d41df8142 0x5a427a41f18b46) (w 0x12c427f811a86c3 0xb4259879a879b 0x12c4628829a87f7 0xb5c16e81de8807)))) (q (q (q (w 0xb144de443f84e6 0x81c1098a448917 0x9cc069892f0016 0x5c40a183870962) (w 0x27345d281310e9e 0x1c44073806511f6 0x1c9430e863b0d2a 0x19c2bd87290e4e)) (q (w 0x12d412584730aea 0x1d8411380a10966 0x33405d802d096e 0x27340a1843e893b) (w 0x12742bd87290c76 0xfec1258761044e 0xf3221fc02d096e 0x1ca431d88fb02e2))) (q (q (w 0x89c2ba879f0af6 0x233c0cb83cc893b 0x11cc2ba849d0ede 0xb425b83fb0142) (w 0x18742f043cd887e 0x1e721fdc5830e52 0xf3601684b5079a 0x10fe01684b50f39)) (q (w 0x5ac17088cf04e5 0x92c06c849d8016 0x106c12e44f5879a 0x1d3c3ca80d305c2) (w 0x6140328131026e 0xfec056879b0f26 0x18ec30e825908ea 0x1c4439386950e52))))) (q (q (q (q (w 0x1963b085830e4a 0x12d4259848f09ea 0x10fc1e6802d096e 0xfec068806487f7) (w 0x12dc25a84b3091e 0x19621f83cd005a 0x205420d8ac50961 0x23ec3ca838702e2)) (q (w 0x89c0988137174a 0x1e6c3c9818500ce 0x9641f48575091e 0x1ca431d861d0496) (w 0x1d842c187250e22 0xb7c087836081a3 0x114c21a81df067e 0x15ac1f183eb0b3e))) (q (q (w 0x34405583bd12c2 0x12dc050843f00ca 0x11d401684b3096a 0x15d4239824b079a) (w 0x2c0cb8402821f 0x19406880ab014a 0x12d425b80a1087e 0xf3423a802d0966)) (q (w 0x43c2ba84730496 0x16f422b85c0830b 0x77c2798c6883bf 0x92c24d829b05c2) (w 0xf6c2ba83e30ac2 0x1940688185086a 0x11cc25984b5079a 0xb425b80a108ea)))) (q (q (q (w 0x26bc0d541df887e 0x65c24e436180ce 0x2840ef83fb8962 0x15d4239824b079a) (w 0x29341fd41df821e 0x3440c281df07d6 0x12dc050843f00ca 0x11d401684b3096a)) (q (w 0x15d4239824b079a 0x2b4c3d6402d821e 0xd7453840658eca 0x74c2d140a186be) (w 0x305441d40d192ce 0x224a087c7c91772 0x7ec291836f07de 0x19ec17785c90b8e))) (q (q (w 0xd3c38e87ef0e52 0xb3c43d859314b2 0x303a0c2c71f0faa 0x21c39885070956) (w 0x213c19f40878b26 0x106c170813d191e 0x77e02985d1150e 0x139c62a8b410a8d)) (q (w 0x31e41a7889086bb 0xfbc2c988730b56 0x1ca433d85930b5a 0x1c743f7871f0faa) (w 0x46c4c4836f0afa 0x9bc127800a86bf 0xbc21e6c27502d6 0x10245c143fb81b6)))))) (q (q (q (q (q (w 0x100e5c084490896 0x10fe5d0803517a1 0xb4417781dd0b55 0x23841a3834c8937) (w 0x1a5438f87d50c56 0x4aa1a6c57b0e4e 0x4fc594449d81de 0x13d625987228957)) (q (w 0x287a299c3bb1215 0x155c618454f8aee 0x178618b85f88b6b 0x150a2f6c13b0f19) (w 0xd6c0de454388e6 0x69618381a4837b 0x972030c22500c1 0xd1432442258276))) (q (q (w 0x4d609a894e84bb 0xffa1a2c5750eb9 0x4e417243ff8182 0x12a41018b1c8273) (w 0x10cc59d42e58a82 0xb4411045418826 0x2b0c0b18c988443 0x164c20645f988e6)) (q (w 0x16b2206c63f0d7a 0x4322cac59507de 0x9f2312c41b05c2 0xc6c27a463f855a) (w 0x15b423989b7067e 0x58c44c82e48637 0x29b4239857302d6 0x2aba172c4b318aa)))) (q (q (q (w 0xa8c5684649897e 0x153424d8ab88cff 0x178a342c247048a 0x25f45be45e38756) (w 0x1af60a0841b08d6 0x4b41c282110a31 0x189228cc0d50632 0x26fc00588cf00ea)) (q (w 0x2af456d46cb8282 0x1b9e2b085570672 0x1a1613e86850501 0x159c1288c5b03a9) (w 0xcc417f832e8e47 0xf161e286b685ff 0xf7a3aec1331985 0x2ae21efcaab0aca))) (q (q (w 0x1dbe11388a51806 0x1e364e3827d048a 0x1eee0bc85010de5 0x197647d865d0501) (w 0x9fc33186f50649 0xc7c46e43259776 0x92c14e87188f7b 0x188c4e385da8e33)) (q (w 0x11bc630801714aa 0x3c456740178dca 0xd160c783448fa7 0x184c30e86dd06c9) (w 0x220e2138a1c90b3 0x1a0419c8005195d 0x317a448c47311ba 0xa7c2c7489999f6))))) (q (q (q (q (w 0x21c612588709147 0x2e82281c50319f1 0x222c5c78703044e 0x2d641f147038182) (w 0x1c0c006800b063a 0x288c0b8841f09fe 0xabc5a68917144a 0x76c4e382d5137e)) (q (w 0x1e0405d87b90ae6 0x1eac62480c10a06 0xd44e3861d083a 0x1ca433d82f3123a) (w 0x1f3c3f78b03026e 0x2d6a381c5830e3a 0xc545d083930c56 0x18bc32186870e12))) (q (q (w 0x288c0c186290c5a 0xb541578b4d144a 0x1f3c58187270d2a 0x76c38e87ef1162) (w 0xd462480c10a06 0x24744e3867b05e6 0x10742c187290c3a 0x16a21c9c48f026e)) (q (w 0x10fc41d84d50816 0x164c08d82c91446 0x1f542478393087f 0x22c448e80350e3e) (w 0xbcc0ed871d0fde 0x4dc2c187290cf6 0x1f5421f4393883a 0x1ca448e80350e3e)))) (q (q (q (w 0x160c38e87ef1162 0x13443aa443f83b6 0x2e8419f822b0632 0x2c32187090682) (w 0x60c00686290c5e 0x28945118171171e 0xb5445d82af169a 0x1da44df843f0e06)) (q (w 0x1f3c58187a50ef6 0x76c38e87ef1162 0x312406085030176 0x271c33d82f3006a) (w 0x160c394861d123a 0xabe1c98137083a 0x3a21c9c0670ee9 0x2382071c0e3112e))) (q (q (w 0x109c36d443f880e 0x1f443e78bc889a3 0x24fc5278a9a8a07 0x6ac4e681710286) (w 0x18b6033889b115e 0x8ca317c30511b9 0x4f44bd42338472 0x20ec51a87488c87)) (q (w 0x18f461a47038e72 0x203231ec2d1043a 0x200a384c7c9104a 0xd9239cc80d104a) (w 0x1da633886791026 0x13fc569862d0e1d 0x1dd6113839714ea 0x22823bdccb918fd)))))))) (q (q (q (q (q (q (q (w 0x1c0c183c389060e 0x128e03b84a28e07 0x1e06009801b1385 0xbba10fc4d7043d) (w 0x290414044d783c6 0x1ca448e817913fa 0x1ee61a589108f57 0x86223dc2fd08f5)) (q (w 0x18d400142198da6 0x11cc2598a669007 0x238e12282b0912f 0x3ec4a2490b8b36) (w 0x244603f813b0256 0x1c2433c5d110cd 0x2b43bc808b058a 0x1ca4507867b0c0a))) (q (q (w 0x8ac2bd813300c6 0x109c3f58aa080e3 0x23c24a7c137152a 0x1ca4b0c13711d6) (w 0x2d7200ac1e3002a 0x5e41924073848e 0xc9644587dc83c7 0x14c06281e30f31)) (q (w 0x1d843c98797047e 0x2a220f1c2590f06 0x10cc3e9496582f2 0x5f45a782008fa7) (w 0x11da0fec1fd0a16 0xfc1484201923a 0x78413244778082 0x272a0f0c2d310fa)))) (q (q (q (w 0x102c5f4487d9702 0x25ee28d8b1c92d7 0x26be27d897d839e 0x2aa4d8cb6f0015) (w 0xd7452f425784ae 0x7aa2dac9530b6a 0x1342a241eb86ba 0x15160178cbe86bb)) (q (w 0x2be222ec45d06b9 0x13ec181848702d6 0x65418f83391152 0x2c7425484a7039e) (w 0x12d42fc419588e6 0x14ae29582f49387 0xd12481c80d1205 0x12d451982a10e46))) (q (q (w 0x2ad4575434588e6 0x11cc53584ff0b26 0x1c8e0168773096a 0x1e7a1dfc3bf067d) (w 0x2bc0ab47238e46 0x13ec57c415784c2 0x1d8e3b18cae89f7 0x2e1457e866f0ef5)) (q (w 0x12d423982a1031e 0x27f645d833e8cdf 0x286633787750ec1 0x1e6a50ec2891499) (w 0x7aa50cc7831432 0x286450fc5cd171a 0x2a3a391c7830e46 0xb0c4958253077a))))) (q (q (q (q (w 0x2e12129c4b508e6 0x143de4345868a 0x22a40f7816d0672 0x11cc2b68a711536) (w 0x18b439a41ef896a 0x22123dec22714b2 0x89c3de89cd0a9a 0x1e6c3cf8773059e)) (q (w 0x29c42668a9b0286 0x2aca3dec761005a 0xcfc3ca85cf07ca 0x1ef418b8a7109e2) (w 0x22161f287948f7b 0x23744428a1d12fd 0x15b43de84ad094e 0x175a3dec4b508e6))) (q (q (w 0xcfa055c0ab0862 0x173c3ca43018602 0x15ac57c81d10b46 0x2c18183bd06b6) (w 0x25fc14180ab0602 0x1ef401682c3154a 0x129c18b84a901ae 0x2ae23984b50ada)) (q (w 0x1eb411380671111 0xc1405583e50eca 0x15b425484a702e2 0x1ef417b84b508e6) (w 0x73c4b388b28157 0x11cc2438af904a6 0xcfa129c02d096a 0x2934129835b0876)))) (q (q (q (w 0x1ef406b80ab110a 0x2ae3c187230ada 0x15ac1e08007195d 0x7c4141833d04a7) (w 0x73c0e885430a36 0x11cc2b685cf09f6 0x2a9401684b512fe 0x1e8402985d68877)) (q (w 0x10ee1ad843a8a87 0x2be401781cf0ec5 0x150c2e7843b090e 0xb425a8aa508e6) (w 0x150e2a68a588877 0x1e823b1c02d03dd 0x94a3dec0530b9e 0xcf427d81d10b46))) (q (q (w 0x65c141831f0672 0x1d8c21d84a9094e 0x15b4552897f0f7a 0x94e01684b508e6) (w 0xa2c53b845f0259 0x15ac141c283051a 0x1c0e883c10b46 0xdfc1bd830309f6)) (q (w 0x2f340f78339067a 0x12a40cb84a7005a 0xf9c239856d096a 0xdf45e6428b84a6) (w 0xf041418a8e851b 0x32bc0e8800703e2 0xcf41c0838309f6 0x12b446e81930672)))))) (q (q (q (q (q (w 0xb425a84730ada 0x2be41ad84fa8327 0x7bc0c98967039e 0x1e5401684b508e6) (w 0x1c8c05582530516 0x14c3c941938f06 0xb4055819303a3 0xdfc27a40ab8f06)) (q (w 0x113c209849d067e 0x4f415a419388b2 0x7543ca8c690326 0x26dc27581ed0056) (w 0x15b45388a9b0582 0x11cc25a8a33005a 0x1514677402b943e 0xb415a4193890e))) (q (q (w 0x2f0c62b8a1f027a 0x174c0c984eb09d2 0x7b623984b5005a 0x7be2d083f7151d) (w 0xf0446882b70205 0x10040f6845903de 0x2f0c1818251000e 0x64c27584e903aa)) (q (w 0x15b41f285d318ae 0x11cc25a8a33005a 0x1e52015c02b0f2a 0x2ac0158193921a) (w 0x19ba015c7230f06 0xae3c1802b068a 0x159c36683d50ef5 0xa842b682930522)))) (q (q (q (w 0x2ae25e8b21031e 0x31441c0818f10c1 0xa84055821112ce 0x2c010810683db) (w 0x34c066811902ba 0x79c150856715ca 0x2c8422b845f0156 0x2c841f384bd1672)) (q (w 0x2ac10889670d9a 0x32020f6c1ed097a 0x7b45ca81c5007e 0x1b342b38ae5031e) (w 0x12f4055821112ce 0x7c08141ed8542 0x44c0ae89a70042 0x2ac0f380cd0232))) (q (q (w 0x7e2b684bd0542 0xa8400f8b951901 0x1f7c02584bd031e 0x63c0f688510d7e) (w 0x7e3c184bd0542 0x23e2089ca5719b1 0x1cac53241198b26 0xe9c235415d8452)) (q (w 0xf6c2b28a8a83db 0x7be18b8435128e 0x9820f8c2d106e5 0x19643b042298a86) (w 0x94600f802b0f2e 0x22bc1ba81410d81 0x24bc4d48c130cea 0x1ab40a189bb058a))))) (q (q (q (q (w 0xa7c125892704de 0x233c069899e84a7 0xa7c125876104a6 0x1e0c01582510ee6) (w 0x18cc5d44251803e 0x19c20d82270d42 0x17ec00a42538b9e 0x1de4045890302ba)) (q (w 0x180c33b81330736 0x1af431c86370e9e 0x89c03383e51752 0x173c0a582530f26) (w 0x2efa00ac0530ee6 0x543d1808b87ca 0xac3b080530b9e 0x216c128879f003e))) (q (q (w 0x173c3c1801f0056 0x563cd82510f3e 0x1ce43ec84090e05 0x576213859314a2) (w 0x94611381370555 0x1dca00fc01f0ec1 0x9443cb4253803a 0x1e5400f879b0056)) (q (w 0x138c6374015802a 0x1e4a00fcc7f0156 0x2abc01580ab81be 0x1e0c00a84b90f2a) (w 0xa2e16789a08507 0x17ac19b876915d5 0x1f6414580b1015e 0x1024213881d0b26)))) (q (q (q (w 0xa2e167813714a2 0x295a155cc890f05 0x240c4068403180a 0x2fec033813716a2) (w 0x1a544098677056b 0x18cc31c8637109a 0x1bc1ea88148583 0x2d1451985130ace)) (q (w 0x211c31c431f9526 0x5c4144883f07c6 0xc5c535806f0aca 0xc7c20388690a22) (w 0x1e5c3b0813700ce 0x2a8c141856d0f3e 0x203c3b98a690556 0xac00a84b90f06))) (q (q (w 0xa243e18aa28513 0xad2144c283002a 0x213434986790dba 0x185430c861b0c3a) (w 0xc7e5408114856b 0xad41608067107e 0xad63be80af0162 0x1e5c3b0814b00ce)) (q (w 0xac24782cf026e 0x1dcc14482ab0506 0x5425c8783101e 0x240c4128b148513) (w 0xaae39c86511126 0x33fc04e89931205 0xe244a5876910b2 0x207420584090556))))))) (q (q (q (q (q (q (w 0x1dcc16781370fae 0xaae03384270b26 0x1ba145c28b0ecd 0x2a160c511062e) (w 0x29ac1618535172a 0xa2414180150972 0x159c3c182a11882 0x52c15a42c398ca)) (q (w 0x1e5c1678067026e 0xac247801d0ee6 0x7a15ac7610506 0x63c15080150972) (w 0xa840c782c30f06 0x1e7a00fc2b50f06 0xa2600a82890b9a 0x19c4575401f803e))) (q (q (w 0x1e0c14180150552 0xaac1458289003e 0x5428f802b091e 0xa0c00f82590512) (w 0x163c3e182828057 0x12e42b68783053e 0xf0c0158773002a 0x20943e44015803e)) (q (w 0x1f6c584401f95d6 0x24bc24284870802 0x299c289853103aa 0x2f12015c4730ada) (w 0x1c12b4283844e 0x1a0419c8cc0800f 0x95e23989670a36 0x2a7a144c5cd03d5)))) (q (q (q (w 0x62c646428b8b9e 0x106c5a942a996ca 0x16e4012869e8557 0x15b442b85f91586) (w 0x270a15ac4b508e6 0x5ee25e847302f6 0xb0e2cf8255151d 0x230c05d81710905)) (q (w 0x115441743458fda 0x5413b856d06ba 0x2a9453b84b508e6 0xdfe566867686f7) (w 0x1ce13e80730501 0x13820cfc23f033d 0x1bf40e482170d62 0xd3c1b786511126))) (q (q (w 0x16ac3e485c707de 0x85e18a832c8393 0x21ea18acbd31711 0x67c39d87490392) (w 0x67e167823f0b26 0x13458e81cf09f9 0x15b428b8256809b 0x72625a801504ee)) (q (w 0x2a6a12bc5310bad 0x147c0cf432d90fe 0x4ba0cfc015091e 0x84c04b43f781da) (w 0x1ba200caed0a36 0xa643d04403863a 0x10ee00e87608533 0x11563ca844f8786))))) (q (q (q (q (w 0xf0c3b9843b0f29 0x1dcc33f84b508af 0x1e6c44e879688b3 0x1e54235c0c500ce) (w 0x5422c82990ec2 0x116625a87730cfe 0x31433c86650d09 0x5dc34b44e3802a)) (q (w 0x247449c44f598a6 0x21c14144fb802a 0x1bb438a873b09b2 0x13d400184fb0d76) (w 0x2292043c015044e 0x89c04389f5126e 0x22940394087899e 0x68c3e8863705a2))) (q (q (w 0x341c30a86130c32 0x89c00a80c5010e 0x1f542714087899e 0x14ba0d1c6150c36) (w 0x1aec38a8a850646 0x89c00184fb076e 0xa0e17e84cf002a 0x341c1418177034d)) (q (w 0x31404382fd0346 0x24ca043c797002a 0x17740a182c50836 0x31405688b50b62) (w 0x5406280728347 0x1f4431b8c03114a 0x68c68386130c32 0x89c043879f0b9e)))) (q (q (q (w 0x19c3cd87970347 0x12d400a87730cfe 0x5040f641a788b2 0xa0e1d38a9883db) (w 0x1aba191c5e50209 0x107c19f813f13b2 0x1dbc05d89170862 0x1fbc45789c70f1a)) (q (w 0x28dc33886750fa2 0x54033856d05e6 0xc8a26cc2270f2e 0x33c14180b700ea) (w 0x13640988bb7086e 0x280417943238f36 0x2a742de8131099a 0x20dc3cf85cf05c2))) (q (q (w 0x19740b88b7b09fe 0x10d42b083db0176 0x541918947062e 0xc8e3cd82270f2e) (w 0x245c1b885fd00f5 0x22943b780890bbe 0x1fbc4578601138e 0x19dc0bb81730fa2)) (q (w 0x1d7451b86710cea 0xc8c3a781330736 0x1e4c3cd8797044e 0x69c25a801500ce) (w 0x19fc3b084590ee6 0x340465740898ee6 0x1e9a0d3c473032a 0x1e6a191c2990eea)))))) (q (q (q (q (q (w 0xc8c23583718eea 0x19fc3b080150f2a 0x152c3a743238ee6 0x1b6c03081a7083e) (w 0x1e6c3c980c5010e 0x1d8400a82770ada 0xc8c145879f0cfe 0xf6a191c0890ee6)) (q (w 0xc0454d44599516 0x2d8c195430182d6 0x4dc07386190d26 0x1eb44b687508657) (w 0xcae3a5832b0eca 0x2a3c1fe80d11639 0x2c5cd824f077a 0x9dc0f784310602))) (q (q (w 0x2aac2b6867f002a 0x74c58e43fd88e6 0xcec54780d10b46 0x11cc0058caf049e) (w 0x15b400a82771122 0x121c19d89ae849f 0xf5c127816b0602 0x22440f78aab07fa)) (q (w 0x9dc2b684730bae 0x93e54f867f002a 0x179408280750761 0x43413480308763) (w 0xa0c1a9835700da 0x233c09e84630762 0x9dc0f78437176e 0x15b42c7867f002a)))) (q (q (q (w 0x3540058031800a 0x93c227879516de 0x1dcc04483230cfe 0xf7c0188b2280db) (w 0x9dc54f85d703de 0x1b433f856d002a 0xc619187730112 0x173c191867f08ad)) (q (w 0x2240188773153e 0x30a20f7c37100db 0xcfc569831709fe 0x2a127c3410722) (w 0x30a45d58317014a 0x19b2141c4730ada 0x171c2e5838b0b32 0x93c14184ff00ca))) (q (q (w 0x1c3c3a189bf1176 0x7bc3d682270c5a 0x173c03683230786 0xc43b9867f153e) (w 0x2ec19540658112 0x315c0128add012a 0x2bb410984cd05ee 0x121c54d836b014a)) (q (w 0x2c3c182831712ce 0x107c067845902d6 0x29d409b84ff15aa 0x1943b58765072e) (w 0xc8c00a82770ada 0xc42e7806d08e6 0x1dcc33f8089153e 0xa6426887948063))))) (q (q (q (q (w 0x243422a87730f3e 0x1dcc018867f15b2 0x5ac0674065802a 0x2a8c53a853114da) (w 0x1843a8406d883e 0x315c01280bb0222 0x2a6c56e85390a76 0x33c0b58301090e)) (q (w 0x1d9420f898108e6 0x15b425c890d00da 0x22fa036caa30cfe 0x187408589290176) (w 0x172c4168749123a 0xc0c1ac8c57026e 0x5ac13582690ec2 0x13fc2988a7114da))) (q (q (w 0x163c036819314ea 0x2a8c33f856d0972 0x9ac015406d802a 0x163c53a853114da) (w 0x1b425c856d1546 0x1e54018877300ca 0x2a12015c031121a 0x247444a828119ba)) (q (w 0x3142e387490e86 0x8043a44031802a 0x5406285c70062 0xc627f85930f26) (w 0x9dc2b6845d06f5 0x174c25a8473002a 0xa8c0f5879f0062 0xf9c3b989190ba6)))) (q (q (q (w 0x11cc19640318056 0x3444484065896a 0xf040328267151e 0x335c00481a70676) (w 0x9dc25a84730546 0x170a036c56d002a 0x22f4278841704d2 0x16fc28b8bea8113)) (q (w 0x16cc65d40a59392 0x99c13480a50822 0x2241818a9b14e2 0x24002806d1616) (w 0x11cc00a827719ae 0x2615184b50ada 0x65409e841b105d 0xac1f385870012))) (q (q (w 0x5413b84b50546 0x4b2004c56d0ee6 0x12c1be804718a2 0x5ec4488195051a) (w 0x29dc2e7845f08a6 0x15b41f380310012 0xac3b9801504ee 0x13a42f24009896a)) (q (w 0x89c51b403185ca 0x4bc09880310f5a 0x5c4104820b025a 0x2c7446c83d507a6) (w 0x9dc2b68c290952 0x19c25a8473002a 0xf943b982b50eca 0xc1444840318056))))))))) (q (q (q (q (q (q (q (q (w 0x273431c8695065e 0x29c424382f70286 0x18b43878529099a 0x9dc2b687ad044e) (w 0x19c25a8473002a 0x24b2023c4ff0eca 0x3bc3ed8109015a 0x2f5c1ac861d125e)) (q (w 0x171c19f87490142 0x7542c9824d11e6 0x11c44b89810a26 0x15b43cf803109fe) (w 0xad43b2806708e6 0xc601583e50ee6 0xce434a862f065d 0x5ac0d683030c72))) (q (q (w 0x29c424382f70286 0x12d423987730ada 0x4c4096404780ce 0xf4c17982090416) (w 0x30a42548b1d07aa 0x11c266852909fe 0x89c31686750e1e 0x1d9401882890f5a)) (q (w 0x12d400483e5056a 0x5413b856d08e6 0x199a004c02b0ee6 0x129c0b885651632) (w 0x2214015403180de 0x3246388c22808f 0x1d0460f828104fa 0x164c339865f0d66)))) (q (q (q (w 0x1aa44a0839c80db 0xbf42f98c25181a 0x15342a882450fd6 0xa0413e807302e6) (w 0x2b445a879f010e 0xc9c07280e71806 0x1854319868f0d66 0x1e4c06287730cbe)) (q (w 0x19c3cb819d002a 0x13fc4f240878f2a 0x11b413e804d123a 0x9dc2b685510a92) (w 0x2082026c4b9002a 0x1cc27f891d0e92 0x5426684dd0a7a 0x32b423340898972))) (q (q (w 0x10fc1d585d3002a 0x199430d80e70262 0x22423e814700e6 0x6742d2804d029a) (w 0x1d3c1d580670f2e 0x5406285d300c2 0x144c5b587ca809b 0x157c43540738a22)) (q (w 0x1343cf807306ba 0x174c030874f0756 0x9dc2b684b91232 0x543c980c50ee6) (w 0x21c3ea86e50f2a 0x1340d1879a809b 0x1e4c3b9819d00ce 0x1363ca80150f2e))))) (q (q (q (q (w 0x1f5431386d902a9 0x27c423e806d066e 0x133c2c985510aa6 0x1b942a884cf08f6) (w 0x333a030c55300da 0xc5427f8b5f08da 0x30ec5dc85c7021e 0x1c443a489e10db2)) (q (w 0x198c48e86e50faa 0x10ac030827d0cbe 0x164c36d84cf085a 0x24642e7879b0f3e) (w 0x1d8425e82a310ae 0x1e4c3cb80c5009a 0x123c00480470f2a 0x263b980150ada))) (q (q (w 0xaa023c92f0ee5 0x136004844117b6 0x1d2c07489db0b89 0x107c09880ad0276) (w 0xf8c2c884af0fb6 0x24bc27f856b057e 0x23cc4c0833f0636 0x1dcc44b81d5049a)) (q (w 0xc745458a750a26 0x24220802b07ce 0x12e42b6801504ee 0x15844c3406188e6) (w 0x754126892f00c2 0x29d42898773112e 0xafc61940618012 0x1a041e883d50016)))) (q (q (q (w 0x934479830100c2 0x5413b856d03aa 0x1dcc44b84730972 0x110401583e71302) (w 0x10ec0048a750a26 0x18602680090ee6 0x1dcc3b083710039 0x134030801d8012)) (q (w 0xf9c4df800a809b 0x292457888110086 0x15b4220802b0316 0x2402687730546) (w 0x2c0c8840280c3 0x107c1f0406d897a 0xfc07484830c26 0x64418e81c500a2))) (q (q (w 0x14d4039c00b007f 0x2d41f3806d09fe 0x18465380ad016e 0x15b442b84410056) (w 0x12f409b87730546 0xf9a030c009009a 0x175a043c8cf173e 0x3414005408985c2)) (q (w 0x7145d385d7063a 0x81c28b8b95095a 0x21e0438ca70316 0x13a044c08904dd) (w 0x2bb44ae83830176 0x9b401f8215036a 0x233c1f388cb05c2 0x128424f8089015a)))))) (q (q (q (q (q (w 0xac27f80870ace 0x1dcc42b82a30882 0x18402684bd0ada 0xf9a01fc009026e) (w 0x1dcc05b80b500da 0x13e00484410056 0x28653585670112 0xa8c0048441007e)) (q (w 0x12f42b6877310ae 0x2c3201fc061009a 0x146c467838101aa 0x159c2af82110112) (w 0x26fc036404d8aca 0x13c4cb816107ce 0x24220802b14d6 0x13e3b982a3097a))) (q (q (w 0x2dc05a807307cd 0x144c29a8ca7015a 0x1104015804f09fe 0x15b43b988570546) (w 0x13e0048137097a 0x284043804d07cd 0x12f41518857009e 0x110401587730ada)) (q (w 0x72026c03f0012 0x110401583e70786 0x2200ec04d0012 0x1f6c4db404f826e) (w 0x1b61dd83e680c3 0x2b409d874b01d1 0xcfc4db8061095e 0xac2398a8f00da)))) (q (q (q (w 0x7402780090882 0xacc3b9824d009a 0x10ec01f82bb057a 0x2c9c2e387490c3a) (w 0x9dc3b984ff0a22 0xfc026801d002a 0x10ea01fc5930012 0x1343b9803f14ea)) (q (w 0xc201fc79f0012 0x1444514843d0e96 0x2cf41f3833f11b2 0x15b401f85cd0342) (w 0x24220802b0ee6 0x7402780150972 0x11040158bdb009a 0x141426a40098012))) (q (q (w 0x1e00389c4803b 0x54c0a5871116d1 0xae17888750cee 0xc60fc81ff0ddd) (w 0xfe004825903a1 0x17345a282a90549 0x9dc2b684b915ce 0x1360048259002a)) (q (w 0x29c2027c34b1411 0x18625a84731746 0x24fc0d78cf10331 0x5413b837d0a2e) (w 0x7aa036c00904b2 0x2a039c5cd0b6a 0x306c1ea83d307ee 0x2bb462888dd0426))))) (q (q (q (q (w 0x30f449081d515ea 0x12d4239856d12a6 0xcfa043c03f00e6 0x25f457c4007800e) (w 0x15b4043800709e2 0x2412c801504ee 0x1cc25a8473007e 0x9dc2b6897a800f)) (q (w 0x74c25a8473002a 0xf4c4348404810f 0x15b41dd82bf11ba 0x1c2cf84b508e6) (w 0xb0a044c03f00e6 0x1940b2800b077a 0x21c61e8089067e 0x1e039803f000e))) (q (q (w 0x8542df8587038d 0x4dc4188833058a 0x8340ea859f047e 0x9419c806109e6) (w 0x2c0b28a9b0f2a 0x24fc0b88c3d077a 0x236425381c9002a 0x12d4239856d07ca)) (q (w 0x1c0048259007e 0x8ac3a7408780e6 0x25409b88330f36 0x21c2db8a7711ee) (w 0x2a6c62b80250f2a 0x9dc1de800b02ca 0xce40308015047e 0xe0c1bc893f02e2)))) (q (q (q (w 0x236425381c9187a 0x12d4239856d07ca 0x1c004825900e6 0x4ec5984073807e) (w 0x1994098861b01ce 0xae405d827f0256 0x1cc15f8a8f07c6 0xe041c181d50b3e)) (q (w 0x129c2798171041a 0xce446c8061127e 0x15b423984b5000e 0xf9400a8009047e) (w 0x1a2c0274007807e 0x23bc2258113178e 0x204c338874906e6 0xb1c166821b0d26))) (q (q (w 0x198c33287d1123a 0x8fc46188311066 0x3082030c137072e 0x53c54082f1058e) (w 0x1f44426861b0ce2 0x1fe2039c65f0cca 0x60c0158629058e 0x1cc3f689c70182)) (q (w 0x67409b80610062 0x964029823f091e 0x1e5c1cb80150012 0xfc1f28795000e) (w 0xac12887608057 0x1e5c1f287950f36 0x1d3a003c03f000e 0x101c4348b171452))))))) (q (q (q (q (q (q (w 0x8fc41882c5009a 0x204c1f28795026e 0xfc00388c30cca 0x27f2015c009002a) (w 0xa944348aef09da 0x2412c801504ee 0x5c416085cd15ce 0xfc00384b90056)) (q (w 0x1f1c32a8b34800f 0x3045c7402b80ba 0xaa01fc7ed138e 0x1cc01f402b8162) (w 0x14c24780610062 0x1c56c879b04b2 0x2400a823f0056 0x3040bb82788063))) (q (q (w 0x1e6c44c8874807f 0x17a40a5800715b2 0x1d7c057802b007e 0x2400a823f0062) (w 0x1d342c64031826e 0x5413b856d153e 0x173c003800904b2 0x33a018c0310f2a)) (q (w 0x306c1cb8ad5083e 0x15b446e8aed011e 0x2b643cd80530f26 0x96413b82a508e6) (w 0x5409b897f0012 0xa2c3ca8a7509fe 0xc43cb8007096a 0x25459880e6807f)))) (q (q (q (w 0x199400580290c36 0x2ec54d81b30362 0x1b449f8345077a 0x29341c083790706) (w 0x30f401f83170bc2 0xa9453a813712a6 0x12d44bf828b0f2a 0xc43c9879708e6)) (q (w 0x964029801504ee 0xefa003c0070012 0x1fb2014ccb304aa 0x16ba018c5931622) (w 0x1c3cf403f8816 0x121c0a18874809b 0x2411f825700c3 0x1c23984b5002a))) (q (q (w 0x121c266811880db 0x24167813702ca 0xa2039c4b508e6 0x11cc4c08c5b09d2) (w 0x1d3c09d809a8053 0xd5410a822b036e 0x2b041cb852b00ca 0x1334014879b195e)) (q (w 0x11cc09b80070ada 0x2c53a84ff096a 0x1b453b8061187a 0x110400a823f00e6) (w 0x13400482cf026e 0xa653a84b508e6 0x1d843ba819f0f35 0xa602680090052))))) (q (q (q (q (w 0x17ac4458a810501 0x10244e783370d3a 0x23e401f85ad08f2 0x2bc4dc802b0b26) (w 0x8fc09b82cf10ee 0x1f5433887d1002a 0x19d430b889b0ce6 0x2457586791026)) (q (w 0xa602680290f2e 0x23e439d80db1999 0x1e6c2678b0113c2 0x164c4ff82cf0f2e) (w 0x24003879f002a 0x2aac4d8403f8f2a 0x18625a83e508e6 0x7a42d581711101))) (q (q (w 0x1942438025099a 0xb3c03081651536 0x1c00a823f0ada 0xf9455284730012) (w 0x25fc15284b50b26 0x1e7c01f879507ca 0x96400a82770052 0xa63c980070012)) (q (w 0x2b2c01885231119 0x164c06282cf0c16 0x1e7c01480150012 0x31cc2d54007800e) (w 0xd3c43d403f85a6 0x7ec3ea889314b2 0xc432f842b085a 0xb3c3058acb0db6)))) (q (q (q (w 0x242478593018a 0xa40268007002a 0x261518772800f 0x162200ac7f113bd) (w 0x329446140298b9e 0x1862b7895e809b 0x1dca032c2331489 0x2c4072406d8e5a)) (q (w 0x2e644f3407380ba 0x26b2043c71f0faa 0xf22044c0c50a02 0x1fbc3f1408f8616) (w 0x256394871d123a 0x219a04dc435073d 0x19e457540a1874a 0x25443b940a58c36))) (q (q (w 0x4ac0f380908193 0x33e16789588123 0x12ac094854b0bc9 0x2fb42b085c081a3) (w 0x42e1f482eb0baa 0x43e28389eb0a59 0xb2c12089df02ad 0xb6a088c5931202)) (q (w 0xcfc4278079128a 0xeac2e88c8f0a82 0x1e7a08cc41b027e 0x3540ac412f8fc2) (w 0x41c08488cf011a 0x31dc3b9812f058a 0x3c433d87d50fde 0xcfc394871f0e3a)))))) (q (q (q (q (q (w 0x119c1d383a10af6 0x15e43cf813f0baa 0x3d2046c79b086e 0x25a097c8cf00fa) (w 0xcfc03c810903ce 0x118c21981230242 0x1e62090c13f160a 0x15f4029871d14c2)) (q (w 0xe9c19f88bb0f26 0x1e6c09f8b050242 0x173c1f441218836 0x51e45d85410247) (w 0x81462684f70215 0x3bc2fa80970086 0x189408488cf023a 0x4fc20d877305c2))) (q (q (w 0x10e22985cf00f2 0x81429b80210171 0x3b408e80970126 0xc6410883848173) (w 0x1e40058537067e 0x3b405c807501ee 0x30bc5b940b9823a 0xcfc45580810f06)) (q (w 0x24f2085c07900ee 0x42c08482db03ce 0x106c09f83e90172 0x247412c845308b6) (w 0x173c3ce857f0e52 0xb426584828173 0xe144118cd3032e 0x1b2c18c80d50a32)))) (q (q (q (w 0x10c19f808107d2 0x116c22980b90ee6 0x4b4021c13f0b9e 0x1b2c233807d01aa) (w 0x4fc21b88bb16fa 0xfa205cc1190836 0x107c4378799000e 0x119a085c7930f36)) (q (w 0x2df4091c10b0246 0x2e408c841b027e 0x116c0a340b98ee6 0x1dcc05c8b3d02ab) (w 0x55e46782248173 0x46420d813f0245 0x48c21b8c3e8247 0x42a091c07d027e))) (q (q (w 0x51c0218467086e 0x46420d813f0246 0x1e644c786b68217 0x34c1d980530f06) (w 0x56443287930176 0x11445be80f11176 0x46420d807d0216 0x242085c0b904b2)) (q (w 0xec416d802100fe 0x1e74005898500ea 0x17942ce8a870146 0x116c1d0845116fa) (w 0x46420d813f074e 0x55423340218216 0x246010813f0836 0x20416d8ac7067d))))) (q (q (q (q (w 0xcfa051c12b00fe 0x20429b81d5118a 0x1e0a091c07500fe 0x2ec1f487ed01ae) (w 0x3b40058123025a 0x24402180a301de 0x1ca448e810b0232 0x119c2e7879d0afe)) (q (w 0x2e4010813f0836 0x14c43787988043 0x8420f84370f26 0x4643cd80b904b2) (w 0xb45aa87828043 0x1bc39484cb0c3a 0x1a45d380410af6 0x55c05685f500a2))) (q (q (w 0x1e6402982e10c4a 0x173c200879d10de 0xcfc3c982ab00f2 0x107c219843716fa) (w 0x8458281190f36 0x1e62021c13f0836 0x31443c184b1147a 0x4ac456804b0092)) (q (w 0x105403e81f302b2 0x1dcc17081570212 0x1e742ce8b050232 0x22ec3c984650b9e) (w 0x3c443285650ab6 0x106c010846316fa 0x2f82024c043027e 0x4843cc80d10176)))) (q (q (q (w 0xecc024825900a6 0x22ec3ce88650f26 0x11945be85cf01e2 0x464010804308c6) (w 0x23a2010c13f0836 0x19f415685210aaa 0x1a7423885ad0b52 0x2ddc04386511732)) (q (w 0xdb438f87d50856 0x15ec39386950e3a 0x10e2c985070a02 0x20ec2068397043d) (w 0x1ee41c883328093 0x1240e580428097 0xdb438f87d50a0e 0x15ec39287110e3a))) (q (q (w 0x1dca021c42b084e 0x56c3b9404985ba 0x1be136877280a7 0x1dca043c2710ee5) (w 0x1f143b9409182ce 0x2e613787728147 0x1dca068c29f0ee5 0x9d43b9410b84e6)) (q (w 0x4863f987728233 0x1dca05bc0b70ee5 0x5843b940b5816a 0x4fe14e87728247) (w 0x1dca0a3c24b0ee5 0xb5c3b94155849a 0x56e16c877282af 0x1dca0b0c1630ee5)))))))) (q (q (q (q (q (q (w 0x964152416382d2 0x59e12c816c82cb 0x1dca0b4c2e10ee5 0x214c3b9416b85be) (w 0x5ce421877282db 0x1dca0bbc91b0ee5 0x23343b9417b929a 0x64646f87728307)) (q (w 0x1dca0c9c9270ee5 0x262c3b94195901e 0x66649d8772832f 0x1dca0cfc9a50ee5) (w 0x26543b941a19346 0x69e4cb87728347 0x1dca0d6c9bf0ee5 0x27b43b941af8d5a))) (q (q (w 0x6ce49987728363 0x1dca0dac9f30ee5 0x29fc3b941b7924a 0x72e45c87728393) (w 0x1dca0e8c9630ee5 0x2f7c3b941d3967a 0x7ae4d5877283d3 0x1dca0f7c83d0ee5)) (q (w 0x20d43b941f3973a 0x81665187728403 0x1dca104cd050ee5 0x158c3b9420d85f2) (w 0x84e46787728423 0x1dca10fc3cd0ee5 0xb943b9402d805a 0x8ae3128772844b)))) (q (q (q (w 0x1dca119c8710ee5 0x228c3b9424b8e32 0x93e44b8772849b 0x1dca128c8b50ee5) (w 0x1c3cc412f825e 0x243a12bc79d04ab 0x1c94388871d0fde 0x99e4a1873284b3)) (q (w 0x20ca0a4c0b10291 0x99a134c17d0436 0x20ec058805d05f6 0x1fbc4e38a251486) (w 0x108c214823f0fa2 0x99e280839715aa 0x23c42938bd515ed 0x19c4368870b05e2))) (q (q (w 0x2b54111842904ce 0x140409b82690dde 0x262133c23f072e 0x11c0a082030416) (w 0x69e0d384888283 0x17a20f8c2c903e1 0x8a202bcab900ae 0x1382105c84d0faa)) (q (w 0x1bec114c5e91382 0x25a42f38645182a 0x12440bf8245069a 0x46c285828104fa) (w 0x1c9c34a871f0faa 0x1f24394891d138e 0x5fe2bf871d0fde 0x7c432286ff0451))))) (q (q (q (q (w 0x19b42ca8c150592 0x2f041ce4229869a 0x138417e8333002e 0x302c2178335182a) (w 0x1a9c37d86c90bd2 0x179c0e686450c82 0x8a4248827b048a 0x142451e817f0182)) (q (w 0x1a5430e811b0a16 0x164c33d849b0e4e 0x24744e3871f0faa 0x1c743f787c90e52) (w 0x67422080178afe 0x1ae42ca8652839b 0x15f438f87d510e6 0x5fc0a6888a8453))) (q (q (w 0x3054270846f002e 0x1b3c37f842f066a 0xb3c16481f10c82 0x1b943ea849b0452) (w 0x1404284850b0cf6 0x46c4c487290e3e 0xf0c22085930afa 0x5fe09e8b66802f)) (q (w 0x9a62bf89090f25 0x27dc203834711c1 0xe1c20f842b08c6 0x303400c868484d7) (w 0x2844098851f04d6 0x1f5448e867b00ce 0x187468387270d2a 0x1c7c352842d0e52)))) (q (q (q (w 0x77c3cf857f0e3a 0x3143ca84810f32 0x19c1f48a110266 0x9a42bc8793018a) (w 0x10ac509831483bf 0x278426789890c7e 0x14143bb84b70f2e 0x247406285a50a0e)) (q (w 0x1c7c3ea86e50e52 0x10c57f42698afe 0x1f542c980670096 0x1c9c34a871d0e3e) (w 0x9a43b0811b0afe 0x1c7404487990236 0x1e62021c7930afe 0x77c3b08a3d08fe))) (q (q (w 0x10e3c980430f36 0x2ffc20584091455 0x126c2c985ad0b56 0x1e5433d87d50fde) (w 0x734394871f0e3a 0x1e52025c5930afe 0x171c61d82d112d6 0x16ac38e87ef039a)) (q (w 0x1c7c3ea88e10b26 0x4dc22640898afe 0x108c4b4896b068e 0xb4416480890f2a) (w 0x73402587c90b8e 0x1c7439387ef1026 0x164c28f84750afe 0x107c1f587aa8097)))))) (q (w 0x15e400b857d1312 0x275c4f441cd8086 0x18ec3f7866100ce 0xdbc16882c9123a) (w 0x46c1af87290e3a 0x1d840e6857d1312 0x1df8a3e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,234198726703366148),(3,2040039),(4,136901614182452),(7,544965794434646038),(8,544965795038437381),(10,1724947384343765052),(11,8302003175816780636215),(14,37783101327077308130345006),(15,68725987065909),(16,16980385937),(20,9335174032859749687512),(21,454892702778261509),(22,127008962437172),(24,563010430252261398),(26,1396182408629723183),(31,114859316620756203868667949),(33,117656133771319),(34,6494006103054195196039),(35,12685000756),(36,12684992564),(37,596756316174288743416245706804),(38,4058747622506749141030),(39,812187196989062725698027372621),(41,95119098552372),(43,8215108767513637209278582257500164),(44,84634842762105703742160901),(48,9187491979034535583942),(50,72845455315073572302602373),(54,846777896961876020),(55,846777896962129972),(56,8117288034900619427857),(57,153935184838661),(65,68010157747887788702957702),(67,828760198978109492),(68,418461516674938018454131105844),(69,1153060609539711191),(70,76171182086307895458275449),(71,124832438024648248009343016),(72,101166680678452),(74,207265324261398),(77,75264524615085071064031439),(79,155037179535383),(80,9335137992517187469517),(81,9076653869361651695668),(82,154489773105205),(83,66523205255204),(85,136904500232375),(89,544992185599582249),(90,10000425012),(91,10000310324),(92,846777896961998900),(99,170430141227027),(100,1121500773102043188),(103,68725651185696),(104,136901614297140),(111,136904499978327),(113,15090697708021584494612),(121,66528037576796),(122,7674638263316085088398),(133,846774597487591476),(135,14094969864054763028527),(136,940927521757194292994217672710),(137,96718234970232388093124640),(138,6003845798770920023015486570676228),(139,8301732974134400450693),(140,846777896022474804),(141,8389599342),(143,13135468944695324999685),(144,846764700742025268),(145,92919806599220),(151,62870636653085369312616500),(154,53332488126481),(156,436899745416683537),(159,101717107875892),(160,68009752050129702776537140),(163,12282388532),(164,1387137825644027909),(166,1603336999258103813),(167,1387164214124494893),(168,13134568224772871004165),(170,12550823988),(171,12685107252),(172,1013430322749120654),(173,139100906020916),(174,2535551293664055579172688632217608),(176,125905424130100),(177,125905692565556),(178,101717040758837),(179,774711505958502453),(180,16980090932),(181,139100905906228),(182,1139511873076625460),(183,1026918033095172228),(185,1153060609606778932),(187,846777897297674292),(189,1121499673590530100),(191,1153054010859307213),(192,17531416839961858464342022),(193,9076626847211917049908),(194,207266331279413),(200,1139511873076502580),(201,1121496923536261172),(202,1153058409375260724),(203,846777894210412596),(204,828760199582089268),(207,9076626847213594787892),(208,8449437545956878884916),(209,1022420481855488052),(210,436896997912608790),(211,70126147029240944149037108),(214,14429610036),(215,68915560921586090655162420),(216,9150431829659867054132),(217,77380587498732847335899188),(218,1139542110049198132),(219,1031425482019938356),(220,122112871430319654238846982),(221,7674732831760427630725),(222,72846340956972236466946222),(228,1031425481684066356),(229,828762947757178932),(230,563016480787456041),(232,1139543212245655604),(233,140754468692020),(239,1085459877562622007),(240,14020912673427523215380),(241,9335079439672032952373),(243,12819341489),(244,1112492474402897972),(245,8523251547150365147188),(246,9445746396616225038481),(247,103366442246196),(248,224858516987950),(249,1031427681043161140),(250,391846156621488148),(254,128461577598983638876569647),(256,1112492474402766900),(258,9113736533432499208244),(260,139100570148916),(261,15385147566804842225684),(262,84633883999871247568863240),(263,9335174032859279851704),(264,9482766002593492795444),(265,10000318516),(267,6653437517734143567478510355283974),(268,7464206535796402106590690380136452),(271,8449455563653923258420),(272,175930249420817),(274,596759038729724023150615117876),(276,4612231006765233848380),(277,9335065899184054960180),(281,7932928714642998607924),(282,95119098388615),(292,14646976032994075500562),(293,824251650474549300),(294,9187586561773535682612),(295,1085494519158644788),(296,76472970819325191923335201),(297,1026874047126208553),(298,2039910),(299,983142),(300,1697925786579361840),(301,360326455244275720),(302,558497487125094478),(307,508963389251706933),(322,66525151658025),(328,855785096552431766),(343,544991636514857000),(344,15385134029617613914138),(362,4575067281746565644332),(365,16980091054),(383,12102523333613012975620),(387,3579091736498683510792),(390,4169401057655667466281),(392,13208377720165559361615),(393,1540287703718486023),(394,7220805244477473225539284913045550),(399,402940847483183102285829031993510476185604),(402,3579096234049386242052),(403,18790662161),(411,224306412503116),(420,3579082725450534092808),(422,68727597539398),(424,32987496497172),(431,563016481391820860),(432,1333197440761012262),(433,13209409044479287631951),(434,15238595925285077114912),(441,224854020571180),(442,1333197440761012260),(443,126457864577158),(447,176479200460817),(454,34155954870289456265691158),(457,3579091739244912443412),(468,8892253977669620867212),(470,933481146750405785069199556616),(471,180325276237865),(472,594277717488728213050944028805),(476,1751949738842415122),(482,4058747619210361757718),(493,999917878962077846),(494,67103352950426848959185046),(508,175925887311889),(509,175925887164437),(511,463901001544630279),(526,8120967228),(528,1261055727171272711),(547,193520556802127),(571,855785096552194183),(576,56630687752233),(581,1441255792191021088),(587,108209191496116882018402311),(588,563012082741067814),(589,1711543788650840109),(590,999903583431557262),(593,8892267487368991350926),(594,1333121018595975206),(597,1013423728363749521),(612,1720437186975457367),(617,13578406981846893895725),(619,175929175703597),(626,37480722248663321169739820),(631,188022595969046),(636,1387141674538803220),(641,1860034479557894166),(654,34155954870293305093259286),(658,446499651866762026700518465496358962364457),(665,9076811514592278274183),(675,1139543212379906212),(679,968378385771675814),(684,1139547611097505976),(706,1261038134985228295),(733,1130504123529347222),(749,213856219611140),(751,216055242866692),(753,72846082454832482526281868),(756,222652312633348),(757,224851335888900),(758,999899734134145169),(759,4612122917624860950560),(760,945856537129287827),(761,216057927548972),(762,7674566190327542120583),(763,153934379614230),(770,3547409),(771,234199826416320516),(772,3252501),(773,270246217769156630),(774,3252503),(775,3173083187703512612868),(776,153387912511564),(779,3449113),(781,3514649),(782,3547417),(783,3219739),(784,3350811),(789,180326148710470),(794,1333088032240345093),(797,3547433),(798,4612235513110284541984),(799,1396149423549374486),(800,217707194990636),(801,1153045214162190541),(802,222105241501740),(803,544968543817842708),(804,1121528813736173783),(807,167681563672652),(808,222657145061452),(809,490945142183379022),(811,1715904446934171668),(813,3547445),(816,33854018585804027250196524),(819,247718872373968904),(820,1787978535861379090),(821,1837518131762454546),(822,3542202753600629358668),(829,3547457),(830,3252549),(833,3318085),(835,3318087),(836,3318109),(840,62129319895057),(841,3481929),(842,3514697),(844,224307217989731),(845,3318111),(846,217709342736460),(848,1032519373351505834276999733268),(849,66524480405536),(853,762589200042650530363560067078),(858,23019364446),(862,9445872500154570563729),(866,13209345994085242626116),(873,218254266122244),(875,34156213124709237045723168),(877,68725785681975),(879,28412966764657727915606036),(880,8120664096),(882,3416421),(883,9261301474976778084557),(884,544994935452770340),(887,508967237542346784),(889,549499634591391782),(890,3481959),(891,27716862011),(898,66526292402229),(899,950363987329343654),(900,563001633622269984),(902,34156213174253781957345348),(904,3481969),(905,8121098257),(907,1860053722890649650),(909,63777626210742464689619076),(912,3121529),(920,14020088513050473963580),(921,1477242806694608904),(923,67076518019104),(926,3137845),(927,32987496480776),(942,21475762193),(950,544987237797257238),(952,162738928427044),(959,13208332683068834242601),(960,544973491284549637),(962,228704928473108),(967,557139514502138156813596590216),(988,1711436586065436741),(989,549501283858833449),(992,1540287703718486098),(995,1261037034869424133),(996,25636610142),(998,3468379737510031573000),(999,3383639),(1000,3383607),(1001,137454054760658),(1002,3416445),(1003,37783433305411993916112928),(1006,217709812637772),(1008,14095024016102748201020),(1010,227055459819542),(1011,188572552847382),(1012,15101321420),(1014,170427993726998),(1015,3383679),(1018,130300450308196),(1019,15237506057473788264470),(1021,68727597834293),(1022,31131979875570177766735876),(1023,544997683829129248),(1024,3800277003554703802376),(1025,89462429297534701574176774),(1026,2924897),(1027,4501501003276764282912),(1028,1724931989905735712),(1029,4169401060404446363656),(1030,175925014896672),(1033,3514721),(1035,1477237308465381417),(1036,210015110414430),(1037,14094852763866106617878),(1038,51682885238791),(1039,1387138925356941332),(1040,25636610158),(1041,1040449722765156487),(1043,8120565792),(1044,2875675),(1045,27649245216),(1046,60479448154144),(1049,247725470517608480),(1051,563012083211083824),(1052,9445872508951536042172),(1053,3320765255823988736044),(1056,13909353997715435724841),(1058,210014305050718),(1060,66528037117984),(1061,105015844151461),(1062,3416373),(1063,1153060609002676412),(1066,828762948495548566),(1070,3383655),(1071,25636356187),(1073,25636356147),(1076,16980353230),(1078,12684566625),(1079,62129319952471),(1081,68727597662268),(1083,270245118056071188),(1084,270246217769025556),(1085,208915598639164),(1086,871547267936407506831356313632),(1089,1585320400987480096),(1091,2629929),(1093,218256749289476),(1095,1819487788119498793),(1097,33854018585810625662386222),(1101,3449161),(1103,53332152868912),(1104,3579091732649788833800),(1107,9445818456959042117777),(1109,999917327058567313),(1112,25636380763),(1115,37783433305410893599178784),(1117,16980336855),(1120,1139547610023657687),(1121,170427993727014),(1123,8191174121176740053134),(1124,216195324652552212),(1129,3514711),(1130,1261037035473600517),(1131,562980193548107798),(1133,14094924823110485860390),(1136,208915598770268),(1137,15385134029617613955098),(1138,1396146124611698710),(1139,93091014622874453569339398),(1141,23689920544),(1142,436900847075950624),(1143,1585329197751697440),(1144,193521630584924),(1145,9076816018191838306482),(1146,936845489248256136),(1148,563017030878855200),(1149,162730942472230),(1150,153935184920581),(1151,1035925232349929606),(1152,14020088513050473570349),(1153,1819630174875230240),(1154,563003286044246048),(1155,224853684822022),(1157,1878034033922203674),(1160,72845971923003323599675537),(1161,66526963753015),(1162,74355948497810652302508182),(1163,25636356155),(1166,3547447),(1167,197366028582950),(1169,508960088904769556),(1176,66528037625950),(1178,1139535514053419196),(1182,7674638264415596716172),(1186,8892267488468502978700),(1188,227055459819558),(1191,436896996637728790),(1194,9187586561774072807608),(1195,175929444081696),(1197,1585335794821341216),(1200,62128917282876),(1202,544992183452082217),(1204,4095641104608263618604),(1207,4501501006575768625199),(1208,62128246087728),(1209,563012082741321798),(1210,1657386792527913008),(1211,227056735281222),(1212,77380144799408473029337248),(1216,1085494519158989007),(1217,544992186069606422),(1220,8389599326),(1222,1139547611097505980),(1223,16108011631),(1224,1080981565830127687),(1228,8892371100950437871782),(1229,178676478173188),(1230,74355727132375417770549383),(1235,74356280539203979342659716),(1241,8191183131675536392342),(1242,8117414159882596286597),(1246,1441214007192395808),(1248,180326685523973),(1251,20804198419),(1253,558497487125069900),(1254,162730942472228),(1256,945851479941218434641363648622),(1257,13209309965288424726560),(1258,7674638261117061832837),(1259,1720545485649223727),(1262,194070110986262),(1265,8120967216),(1269,210014908588079),(1271,33853944789819433645621292),(1272,1603350193599430733),(1275,33853465129440271045066768),(1276,107607384908447333017559072),(1277,66522601144340),(1281,688378080897308045903734677522),(1282,193520556802135),(1283,1612345298024325127),(1285,108211847827261846859669536),(1286,162730472669201),(1287,66522601127944),(1288,66522601144328),(1290,1603340847884836932),(1291,14094897806459651350560),(1293,14094897793815267631136),(1296,972895727079120967),(1298,25636487227),(1299,8892262985418631422092),(1302,945900142710055526708168548374),(1303,175930249535520),(1304,222105241526313),(1308,1396172513025081391),(1309,108210298300759652438523911),(1311,886432171481282684980134993958),(1313,6287802010311564371225781291073540),(1314,7674638256168252850309),(1315,9445872508951535780027),(1317,2751627281),(1320,4612122918174616682528),(1321,139103723774005),(1323,222657614962764),(1324,1711436586065690677),(1325,188022797295635),(1326,193520556818449),(1327,9445872513900143747292),(1329,29319919527919614859411478),(1335,9335174032860353700024),(1337,6457112614906776092808),(1340,224855966539780),(1341,103366625970308452287348740),(1342,4169428079254102523912),(1344,153934245396487),(1345,1603340847884836900),(1348,66524144902182),(1350,66527768715296),(1352,62129319977047),(1355,33852062992223840661471248),(1360,270246217567698966),(1363,9076798002144061571207),(1364,9445746397715736666272),(1366,9076838537839242788999),(1367,1121528813937500375),(1368,9335137996365948010660),(1371,9445746396616225063007),(1372,17531453724441157293981700),(1373,1153060607593439420),(1375,68727597834343),(1380,1387137825576951828),(1381,170430141227061),(1385,1657386792661942313),(1386,495449291633590304),(1387,8892253978219376681096),(1391,1835041),(1393,9335174032860353724600),(1396,30829748465705265861550086),(1397,175930249846837),(1401,8523251547150365376678),(1403,1837528577726980174),(1409,1720563080654151735),(1411,121504424468540),(1417,1044961022799282325),(1419,193520556802065),(1423,135802438254779),(1426,1261025489393451015),(1429,13691822245),(1430,9335137996365679403184),(1431,9298267022916855414939),(1432,1179657),(1433,238047958835238),(1435,1333122117302255623),(1439,11363649242107862130708),(1441,9445746396616157954208),(1442,1153060609002799278),(1443,188023401275411),(1444,1085487370991141009),(1445,77380403053828803833544864),(1450,1261055728110698504),(1453,544988887400448032),(1456,732948758531360015135107252228),(1460,7464206539423253271344979938164740),(1462,36876406926330942429200416),(1464,210014103625815),(1466,1720441585491435542),(1467,3505273228957730586668),(1468,563012082740985897),(1470,123709689569425),(1471,77379554490089513927573649),(1472,1585320401457225760),(1475,1657386792662171745),(1477,141303955292272),(1479,30829305680793252013326340),(1480,1139547610023649464),(1481,68727597703255),(1483,119860794851527),(1492,10920927384338698674184),(1494,1396172513025105961),(1495,1657386792192319536),(1496,115456917242671316058193964),(1497,210015110439015),(1498,227057540669543),(1499,15101305038),(1500,202317723697199),(1502,1477237308465479748),(1504,18790645777),(1505,13691822229),(1509,207263780880439),(1511,968374535333134468),(1514,224854221955118),(1516,31131795439656287464644612),(1518,4612091385279905505326),(1520,544992185599803414),(1521,118209782145156),(1522,60479649800247),(1523,563012082740944949),(1526,999917328870719671),(1527,13209409048328652177495),(1528,563010433473847383),(1529,563012082741321815),(1530,34156176249234388490338350),(1531,563012082740985904),(1532,2140070035821533782020),(1534,170428262178854),(1535,1720442134777831503),(1536,188023401308247),(1537,1333121018059104264),(1538,12987985061900783452168),(1539,277313379838514095941117673481),(1540,563016481458987089),(1541,26642366473),(1542,180325276221481),(1543,4612113908225844682798),(1544,1657386792527724585),(1545,175929444237353),(1546,1711436585126060123),(1547,76473708756679523212951740),(1550,175929444237357),(1551,175930249977901),(1552,30829748429675369062522886),(1555,210014305050683),(1557,1612356293946564646),(1558,13691822217),(1559,170434436194357),(1562,1711436586065633325),(1563,15053106167432971141196),(1569,175925954453536),(1570,15237452002731642806327),(1573,1333091880732368901),(1575,10920963408737201324040),(1578,1085497268072390852),(1579,1613965),(1580,855785096552431751),(1582,7231862348606625349765),(1583,222105442885678),(1584,1603338098971279396),(1585,68727597391904),(1588,12819292332),(1589,66528037167136),(1590,855785096552456327),(1591,12282159236),(1597,76473450434700800018735264),(1598,1720550987703746607),(1605,28715198291620080034103340),(1606,74357830281905344559308966),(1607,9335137992517053178016),(1611,209465354625127),(1621,7583481873),(1627,10402971780),(1630,9187586560124268249257),(1635,210014304919631),(1644,1819630178901860384),(1645,1914091971422199856),(1648,463926290647785513),(1649,74357793388417197140197542),(1651,13577312605485356417069),(1653,9445818463007429484711),(1658,8191178622027588354190),(1660,2250741493062791380996),(1665,1153060608197533870),(1668,66523205206036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695529 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec41189d50015 0x209c099874f0756 0x1e6428f866113ae 0x126c38e87ef123a) (w 0x4f42c9871f0faa 0x61402181ad0f2a 0x1ca433d82290592 0xabc08d836f0afa)) (q (w 0x3172114c989033a 0xe84091806b0376 0x2edc00582130102 0x1c4c3a7808d1046) (w 0x4f40d682290f36 0x15f415781850f2a 0x1e640ce80430b4a 0xb243c08ab8811b))) (q (q (w 0x304c11388fb0a4a 0x15e43b081df0f36 0x46c27f80430ae6 0x271c39386950c76) (w 0x1c7c3ea849b123a 0x164c2bf87290cf6 0x12a046c799011a 0x1ca44c7867b15d6)) (q (w 0x1e543b0857f0236 0x123c0218017039a 0x263c08d404b811a 0x136c04441bb891e) (w 0x108c16882cf12d2 0x46c4c486e118c6 0x77c3ca8797026e 0x6ec28f80170096)))) (q (q (q (w 0x10ba00bc043011a 0x17241f886690d8e 0x1a72025c7ef0e2e 0x2c406d86d31702) (w 0x284405682508113 0x1574043408d81ca 0x7360a28c4e8377 0x8b403d839500b1)) (q (w 0x192c2ff87dd0bd6 0x1661dc86690cd6 0x20ea03dc227175d 0x545d941df942e) (w 0x153448f8c2a802b 0x2a22128c6f30453 0x1fbc40d426983fe 0x1084483426b8f9e))) (q (q (w 0x140440d40e381c6 0x9b63e787ef084e 0x2e043a38b711395 0xf2c53186d111a6) (w 0xe34213850104d6 0x77451781de84d7 0x31f4351840b0812 0xb3c43d8a59026e)) (q (w 0x1fbc394867b0b26 0x15fc39388130e3a 0x9362b8824c83bf 0x14a20c0c03d0301) (w 0x1c2137c22309ae 0x2dc08640718736 0x14cc190410d80ea 0x1862b783e500c2))))) (q (q (q (q (w 0x2e5a138cc430dc1 0x15841ec84610dce 0x27ac0fc8c2a84e7 0x1c19e806084eb) (w 0x230c01c87ec80c3 0x9fe0b4898c84f3 0x10ba141c43916fd 0x15c322428987e6)) (q (w 0xa2e010874e80af 0x140c309828d864e 0x95c3c9830b018a 0x2ada14ec5790533) (w 0x16442ce85c916fa 0xc9c3a7841b0b7e 0x18743f78793018a 0xfa42c087290e3a))) (q (q (w 0xa2a14ec29d0f3a 0x19ec2e8879b0eba 0x173c3ce857b0e52 0x290a14ec169053a) (w 0x54c4e3804b0b36 0x1b942208c610d8a 0x1a5438e885d0e3e 0x11bc32d814f0e4e)) (q (w 0x1ca448e823f1472 0x36c370404b8b02 0x271c2f481b918be 0x12c17e81538fda) (w 0x247451d8a390cb6 0x217411f846f0e52 0x1e5c14e85810e3a 0x2ee43d3404b8532)))) (q (q (q (w 0x17042df84cd0ba2 0x308413485c70b22 0xb1c20d88c304f2 0x1c743f7891d058a) (w 0x196c0a787250e22 0x6e611f85810e52 0xbbc0fc827902a5 0x6e432380b11186)) (q (w 0x19ec11f819d0096 0x1604394865b123a 0x1c1414e82990f2e 0x95a025c29d0532) (w 0x1d840a9c7930902 0x187404641b98096 0x1ca4062806703c6 0x1d840dc87930b02))) (q (q (w 0xa32025c2770096 0x1604394861d018a 0x14041e2886e811b 0x17a448141b9818a) (w 0x1b400541e391aa 0x51c42a804703de 0x92a036c13f18da 0x1b60368c6f016e)) (q (w 0x140442e87ef11b5 0x7ce0f987608497 0x9a605e80c10bb5 0x78a146c5590f2d) (w 0x19ec30e863b166e 0x124466d86188533 0x19c49188c901d2 0x1d8214ec137044e)))))) (q (q (q (q (q (w 0x5843b041c7838e 0xa7e65e876082c3 0x1d82151ca9104ad 0x2f5417841c38386) (w 0x1f465b42a5901a 0x1982094c12d0252 0x153443185c706de 0xaa61a384e4825b)) (q (w 0x60a155c0070f49 0x1e3c3a742ad8ae2 0x2c0998023004e 0x9e09880d3019a) (w 0x26cc159c41f1311 0x2c1c01342b58262 0x1e7c1628047056a 0x9e0b682010376))) (q (q (w 0xcfc07b83a70be9 0xa3c02084ab024a 0x1f42ad85570fa6 0x212c5be812e82db) (w 0x31a4173804903d2 0x4cc3a7816d0522 0x9c05b8c6f0426 0x4c42ab855b0fa6)) (q (w 0x34c4ce85f4804f 0x12403b81210016 0x40a090c1470122 0x40e03a8197022e) (w 0x11c39889450f35 0x1d43cb8103058a 0x334109800b0342 0x48463480a301a6)))) (q (q (q (w 0x164c2bf871f0faa 0x45e0a380210f3e 0x1752090c0410be9 0xfa421984650042) (w 0xe9c1d5833f176e 0x4c43a781170742 0x45e09980270af2 0x5dc3b08143014d)) (q (w 0x2444d38bed0e36 0x67c0b88c69008e 0x10dc0d682330146 0x51c013811701ae) (w 0x29e09b8750804f 0x112013c02715bd 0x1dc005817b1096 0xb9c05b80b5008e))) (q (q (w 0xab414b819f18d2 0x51c3d785710192 0x29c0138131026e 0x29cc14940458266) (w 0x1d463480470046 0x2dc0cc80b9010e 0x4dc3d78c6f0ae2 0x51c09980a7008a)) (q (w 0xec2011c0270262 0x178c1d083a7176e 0x1fc05b8075148a 0x34c10180458016) (w 0x6bc04940a7819a 0x1b405b81a100ea 0x155c3e98c6f16fa 0x1fc05382930e0e))))) (q (q (q (q (w 0x40a03ac14705d2 0x1d40238c6f016e 0x2aa03ac1310046 0x33400580b70342) (w 0x4cc3ac80d701a6 0x9e013814700ea 0x2a03ac1330e9d 0x31a4023809103de)) (q (w 0x17c4022409385d2 0x1b42ad819b11fe 0x24c05181eb0522 0x50410040458426) (w 0x28c148847702da 0x3d40b7806e80db 0x31a402381b7046a 0x5645be806d05d2))) (q (q (w 0x1d4022800500fa 0x4c40a38023004e 0x8e099828a800b 0x2dc45580770209) (w 0x104c078800b0106 0x9e21b81ad01ae 0x4a42f680490219 0x434090800a808b)) (q (w 0x1fa403c8945008e 0xa6c2558bb7008a 0x422022c3ab028e 0x128c513811d176e) (w 0x31a402380770472 0x752036c3ab05d2 0x128c58f8079128a 0x4a403e80450fd2)))) (q (q (q (w 0xeac086800b18de 0x1e43f4404580da 0x1d6488807f0bc6 0x19203bc3ab008e) (w 0x12ac0408c6f093a 0xeac20c8bb70fd2 0x3b405a810680f3 0x1dc03c8045808a)) (q (w 0xcfa036c75900da 0x1d203bc0d30956 0xeac024804718d2 0x4ac14381268093) (w 0x1dc032800a80eb 0x1d463480ed01de 0x107c19f80810946 0x15fc38e87ef0f92))) (q (q (w 0x11420984190f3e 0x1b401183ab0092 0x4c400280d10266 0x9a022c1330e9e) (w 0x10cc5a5807500fa 0xfa2013c0d101e2 0xcfc0f683a71686 0x9e0688bb7004e)) (q (w 0x25c45581e50361 0x3fc07e80f907d2 0xa0c1d0807508d2 0x4c401384390102) (w 0x8c02285d5027e 0x1d4a013c00501a2 0x11e4024c755005a 0x30345698c110922))))))) (q (q (q (q (q (q (w 0xacc2334065875e 0xd841ba8065070e 0x18ec2ea8131176e 0x1c4439386950e52) (w 0x8c3ad857d0e4a 0x1143ab813f0ec2 0x34409980270eb2 0x30244704065800a)) (q (w 0x4c41c38467080e 0x1404267804880db 0x10e40368ad31822 0x1c943ea871100ca) (w 0x1d5c3ad857d0e3e 0x1142ea80270eb2 0x4fc3b080d10046 0x4dc3ca8133000a))) (q (q (w 0x8e09b8d08800b 0x25ba013c0cd0be1 0x109418340458a16 0x1960fd82748093) (w 0x82a00ec5070039 0x164c63e4075859e 0x1e62ab827280ef 0x1d82041c46f092d)) (q (w 0x8dc3b04093898a 0x14e02987608147 0x1d82053c4c30ec1 0x12dc3b040ed8982) (w 0x3d625d876081df 0x1d8207cc2a10ec1 0x8c43b040fd8476 0x40e117876081ff)))) (q (q (q (w 0x1d82035c06b0ec1 0x48c3b0406980d2 0x42609f8760820b 0x1d82086c1870ec1) (w 0x62c3b041178312 0x4860c78760823b 0x1d82091c15f0ec1 0x243b04129831a)) (q (w 0x4ae0df87608013 0x1d82097c1c50ec1 0x6740b3413f8382 0x5660ce82a68283) (w 0x5920afc19d098d 0x76c0074165833a 0x1222007c82705e2 0x1c840ef416782c2))) (q (q (w 0x7fc096416d8afe 0x30d413e8281048a 0x1e7a096c5930b8e 0x43c41d40438086) (w 0x164c20584290886 0x28c07f81d4821f 0x25e4030833e82df 0x5ee1f285d31552)) (q (w 0x1e4a04dc3e50135 0x40c49e4187886e 0x62652987988207 0x4520c5c2cd1839) (w 0x3941218bd90072 0x18740a58b3f023e 0x19c38f86e50cb6 0xe6394863b094a))))) (q (q (q (q (w 0x456057824304c5 0xde01b803b01c9 0x274420f8171147d 0x140442e87ef108a) (w 0x211451089768077 0x1fbc096411f8fde 0x1c7c38e891d0faa 0xec415412d8e52)) (q (w 0xee068800501ae 0x72a0c6c34313ed 0x1f841af418f82c2 0x48407a812e832f) (w 0x6c00c881e81eb 0x4be16584f88037 0x2b8a0cccbfd1461 0x79c095419b8126))) (q (q (w 0x142c410419d8526 0x6c62c98bb0835f 0x71a0ddc4270625 0x45c02081d500a6) (w 0x2ac45968b2a8083 0xadc2af816f090a 0x3b4273883914be 0xbe0178140822f)) (q (w 0x50607681610919 0x29ea020c0410255 0x1f042a983b50292 0x13cc0918486837f) (w 0x5de02981768383 0x42409480d90465 0x4240b5817681b3 0x5de5ea833682d7)))) (q (q (q (w 0x2c11e81050215 0x2ec06a827d0426 0x20419f41c5835a 0x3ac2cb88e28397) (w 0x8b4326861f0be6 0x7960b8812a83bf 0x4600d80110e65 0x196c008839716d1)) (q (w 0x1c4439386950e52 0x1ba008c57f0e4a 0x223c370401b82aa 0x26d408541e9904e) (w 0xfac55341eb816e 0x68c58941ed8016 0x7be109821e8347 0x2d82100c15511e5))) (q (q (w 0x18d413480dd0c46 0x16c6258b548407 0x87416886a280b7 0x18e0318c068417) (w 0x161405e85e903d1 0x52430e81370bee 0x8fc2c087290cb6 0x2e1c1a78112817b)) (q (w 0x4420f4c98f0293 0x155c08783ad00aa 0x1e7c20285931202 0x196c1dd88bb01e2) (w 0x1fbc38f87d50e52 0xe5c39287110e3a 0x1ffc1f7841f080e 0x160c393881311de)))))) (q (q (q (q (q (w 0x1ca433d81e881e3 0x204c47787250e22 0x43e3ff85830e4e 0x2bc02a801111c9) (w 0x35c4fd8a110f06 0x123c18b83db0176 0x107c078833f021e 0x11042bc83eb0ffe)) (q (w 0x1e6c2c18729123a 0xd0408987fe8023 0x160c394867b0022 0x72c04c40118f36) (w 0xe8c07e88f480ab 0xcfc0288b310102 0x272c45d8341180a 0x2b5c02a40998f3e))) (q (q (w 0x9c3c140558276 0x2c056888b077a 0x1ac50780e70f8e 0x3f402a805100d2) (w 0xe641c7874f0fba 0x26445d8b5b070e 0x10a4211816d0f3e 0x204c34a87290c3a)) (q (w 0x4600885830e4e 0x1fbc0b6885f1395 0x204c2248b810e3a 0x112c1c485830e4e) (w 0x160c39388130022 0x2b5c5a480548023 0x4dc008402781fa 0x3ec1d4833e8023)))) (q (q (q (w 0x1fc4558125087a 0x35c16d82e305d2 0x33d202ac8bb0276 0xe8c04084a3087a) (w 0xcda034c13b01ae 0x108c1c78445054a 0x14409d802680d7 0x1d240fc8b32804f)) (q (w 0x10a428685cb105a 0xe242848ad480ff 0x286c50540818852 0x26636e86f90e92) (w 0x19d406586171649 0x21dc17883510486 0x3012065c0810c22 0x28e44e3814f00c6))) (q (q (w 0x196c34a881305e6 0x1bb4375867b123a 0x18e11f8137142a 0x1b0c2258bd511d5) (w 0x103c214838900fe 0xb1c54b407f9396 0xbc41798a5d059a 0x1d243a3867b1026)) (q (w 0x3362078c4231162 0x103c04c86890cf6 0x18c3fa40fb9396 0x22ec19f85150a7e) (w 0x1fc1a0834b069e 0x1e0c12b813701e2 0x2d1407c81f701fe 0x147c2e6819b0126))))) (q (q (q (q (w 0x1e742b785a5080e 0x108c2cc8b6c80c7 0x60203fc39701f6 0x92c0c5821b04ce) (w 0x1c2c3f78a250dde 0xe5c29387150cf6 0x149c387889b0c56 0x16941cb807f069e)) (q (w 0x1c4c7879b04ae 0x18e3ce813700c6 0x235c00f80b10649 0x1fe09b82cf10f2) (w 0xcc2078c0a70b15 0x302c369889b061e 0x2bac05880af0cea 0x7c22187dd0196))) (q (q (w 0x102c16783c300fe 0x7e12b81370812 0x1e7a03fcc691229 0x78a031c063003e) (w 0x1212065c67b0c3a 0x297c2af8ab1005e 0x78a07dc4e7005f 0x23ec05780fd9502)) (q (w 0x19ec30e863b026e 0x1e6c113807b0e2a 0x1e6a03dc25700c6 0x95c031807b053a) (w 0x297402a874e80f7 0x272c26684230b86 0x1bb404c89f91506 0x338414c87830dba)))) (q (q (q (w 0x1e7c2038137015e 0x147c5c5846f0296 0x1fd425f802e8133 0x2d140e780990f2e) (w 0x147c203879f1716 0x17343508784805f 0x95c03d802f0f3e 0x101c031801f0f3a)) (q (w 0x2660b2828c805f 0x297c67580d70b75 0x2643cb87f5097e 0x147c3cf85cd168a) (w 0x18c00f879d00f6 0x3ea00fc02f080e 0x282017c5cd097e 0xf9404d833f030e))) (q (q (w 0x18e1e1879500c2 0x1ee0498aaf0f29 0x1e6c4c7837f0eb9 0xf942e786bd0e9e) (w 0x101c03180070f2a 0xe943214063803e 0x26c2e98061067e 0x2de204cc79507ca)) (q (w 0x2863cd809b859e 0x118c1ed812906ed 0x3e409e80d707ba 0xf0c5f38783030e) (w 0x1e5405083e5000e 0x1e7c04c82570f36 0x7e00f840700c6 0x18e3e88c2f023d)))))))) (q (q (q (q (q (q (q (w 0x1c542df867b0915 0x4c41c38ad300f2 0x1cda03cc46508c2 0x1e7204cc2cf0b26) (w 0x31ec19f401f803e 0x174421b813d02fe 0x1e5c67087828143 0x43414840fb84ae)) (q (w 0x20245ff40ff80fe 0x15cc556410d8712 0x7e41c78176821f 0xbc4179844d088e) (w 0x19e436e88c31162 0x186c30e87d10fde 0x1132088c1370c26 0x19e43ee8813071e))) (q (q (w 0x2a8417888ed1116 0xe24035411f826e 0x187433c86dd089a 0x4961c980e90c36) (w 0x1cec1c4867b00d5 0x164c43d88b70fae 0x10dc455406b859e 0x106c2e881168263)) (q (w 0x25dc0c0824a8277 0x86c11187ef144a 0x99c1cb86d70da2 0x263c3cd813711e2) (w 0x1e74003801f0f32 0x1e741f28795029f 0x1c14e879882db 0x17dc5d6860e82ef)))) (q (q (q (w 0x1b74187891d0c3a 0x2bc03388ef1016 0x1e640bb81370162 0x6aa0bbc79b000e) (w 0x5da0bac17500ca 0xf943ca81778786 0x5b63ce801f02da 0x1e7400f8177029d)) (q (w 0x173c35e874e829f 0x18c338875d0f2a 0x1e52031c2550f06 0x15bc03180f9041e) (w 0x18e3ce816d029e 0x1e7403188c10f59 0x21ea031c14f02da 0x1c3cc82cf192e))) (q (q (w 0x1e74031801f0f3e 0x3e414f40638f36 0x106c0c3807882ef 0x14042e780070786) (w 0x1843cd879d04aa 0x5b40a780630f2a 0x26c3cc40618f3a 0x1843cf879b000e)) (q (w 0x30b2030c79d00c6 0x48c0e3848d037a 0x18e0e780a309d6 0x1cfa03cc0551319) (w 0x8fc09b811f00ba 0x28c058811e8147 0xb3c3cf40a3847e 0x47e05182c5131a))))) (q (q (q (q (w 0x15bc0cd80f90f05 0x35c07f4123823e 0x1e4407c806318d2 0x33c25f856f000e) (w 0x1e5409b811f0246 0x4dc09240638c92 0x1e43a740ff80ce 0x5944c682c50272)) (q (w 0x1e6031856f14de 0x1ae09b806b0f3d 0x19243ca806300f2 0x142c0be804c80c7) (w 0x1d3a026c5e918be 0x4dc09a80e9004e 0x9c057804c804f 0x4443cb802b1176))) (q (q (w 0x28c11f813707fe 0x3e400387830f32 0x9e031856f0336 0x9c09b80cf0f3d) (w 0x21a42e1402780f6 0x1d3c266805500d2 0x1b743768b171506 0x2bc3cb814b0532)) (q (w 0x3ec3cc813701fe 0x7c0138063000e 0x1ac030879d0b9a 0x7c3ce8061004e) (w 0x173404587948057 0x174c453874e809b 0x19ec1fc879507ca 0x1e7c167887b0e76)))) (q (q (q (w 0x184013802b009a 0x1c3200fc01f0f3a 0x272c12e834f0696 0xcdc48386de804f) (w 0x1f1a015c81d034a 0xac53c805d014a 0x2944086840b066e 0xb3c09b8593084e)) (q (w 0x241c1c9402b8bde 0x1361c7825d066e 0x13460080cb0d75 0x20743e688a1017e) (w 0x19c024830b084e 0x31446b404d826e 0x2bdc0ee837280ab 0x16ac0d78a2f05ea))) (q (q (w 0x1f543f7867910f6 0x164c30a86130c36 0x2bc01f81de80bb 0x7d40fd884d0faa) (w 0x2b2c30580310cbe 0x164c167823f018a 0x21ec32985aa8063 0x1984403403f8b26)) (q (w 0x18e2b8817680c3 0x15c407c80f10155 0x23f42f440698b9e 0x18743e78cd914b6) (w 0x112c36e86d10cf6 0xe5c09b8427103a 0xedc00985de80d7 0x226c3e08629177a)))))) (q (q (q (q (q (w 0x1b4436a87cf011e 0xc2c450844b0066 0xc2c1864013872e 0x2ea433e82fe8067) (w 0x18c4346869d00e6 0x1fdc21583910c26 0x1404437897114fa 0x1122039c0670616)) (q (w 0x1b441da807990fa 0xe34213826d04d6 0x1e743c980070f32 0x2aa03dc137003e) (w 0x3143c183e700c6 0x1e743c9879500f6 0x1e643ca8033003e 0x7c3ce8793000e))) (q (q (w 0x6e43c140338f36 0x1c3cc879b00d2 0x1e743c980330f3e 0x17b43a74063803e) (w 0x21bc34880bb083e 0x340c0e7822700e6 0x1e6424087830156 0xcc3cf85cf000e)) (q (w 0x7c3ce87930f36 0x4c28e403380c6 0xfa009c51d018a 0x10ac2168bb50e5e) (w 0x264409b802a80c7 0x1e7400387b50066 0x1a63d6801f0f4e 0x1ce205838f0691)))) (q (q (q (w 0xc203dc7d5007d 0x1b6c46b842b0266 0x109c0094031818a 0x1c3cc8795026e) (w 0x26c00f87930f3a 0xcc3ce80070f32 0x5c424c401380d2 0x22e00f879280d3)) (q (w 0x1c3cc806310dd 0xb3c00984410f3a 0x4e3cd808b0066 0x162a019c4290219) (w 0x1e52031c57101f2 0x247446987491606 0x1e0c0458acb0cca 0x12c20d8116811f))) (q (q (w 0x1e7a04dc013003e 0x4c28f809b0062 0x18c3c1808b011e 0x18e3ce80130126) (w 0x1e2a047c0310f0d 0x1e7c003851f0062 0x22c00980630b9a 0xc2c01540318f3a)) (q (w 0x1e7c02a87870057 0x4c03185cd0ba6 0xc6018879d0116 0x1e7c0188137011d) (w 0x18c2e985cd0a3e 0xc63ce808b0026 0x174c049801f12a9 0x3e42b8801300c6))))) (q (q (q (q (w 0x132018c79d0062 0x12043c1402b8056 0x22c0188257009b 0xbe171802e80ab) (w 0x1942015c1370055 0x19e440b89030686 0x39c30c861b0d26 0x10ac185806704b6)) (q (w 0x1ec3394063885a 0x17405f80c303c6 0xac215842d00c6 0xeba02ec099059e) (w 0x1cd444d8817031a 0xc2c215842d007e 0xc2c35a83ce80c7 0xfc2a9865680f7))) (q (q (w 0x23e1678c010f82 0x1d1c0e680770d55 0x19ec31d865b00ea 0xb3c35d86b311a6) (w 0x98439e881880eb 0x1f0404785530a12 0x19c06180db00ea 0x1e6203ac2cf0056)) (q (w 0x22c3ce80070056 0x106c017402b8062 0x4c4c680130f3a 0x15400f80ab0062) (w 0x7e01587950f3a 0x4cc031807500f5 0x7c3cf82cf00ba 0x147c3ce80070f32)))) (q (q (q (w 0xc4045802b0026 0x7e1fd82608027 0x13a015c1db19cd 0x336408984290d0e) (w 0xe5c079806b0ffe 0x1c9c34a87290cf6 0x1e6c09b80130afe 0x3cc0a487fe805f)) (q (w 0x1c44394867b0a02 0x4dc009857b0e4a 0xbe3ca802f0f36 0xc600981850b01) (w 0x4f401080710e9d 0xbc3cf80130836 0x843fd80128043 0x124c0c084948043))) (q (q (w 0x13e145879e805f 0xbfa02ac1890f3d 0x1e6a02ec0dd1336 0x25a408d40218042) (w 0x1f3c600834d03c2 0x18e009812f0616 0x4c3ca80110f25 0x106c45d80a08023)) (q (w 0x843c9806b8f3e 0x1d602a80718022 0x52c08a813701f9 0xc144cc407b894a) (w 0xbdc0d4828502e2 0x139c2a38c550286 0x1604394863b00ce 0x23e05e80128117))))))) (q (q (q (q (q (q (w 0x19ec047807b0f11 0x1ca432d863b0c3a 0x1d43ca80130b02 0x19c46a831e80f7) (w 0x45431d84a50c3a 0x1604394865b0296 0x22c3cb81370026 0x1e5413b80130042)) (q (w 0x1d4010808b00f6 0x1ee3c987990026 0x1e5c0a58a0d0515 0x1604394863b0116) (w 0x1e6403d87930026 0x1543cf80750042 0xdc19740318062 0x90c23c8c0b11ce))) (q (q (w 0x984132864113de 0x1a5432d861d03c2 0x1ca433d80770e4e 0x29641a7871d0fde) (w 0x15fc38f87d50b26 0x4bc00982cf10e6 0xa2c3ca40378cb6 0x20c17f40558f3e)) (q (w 0x1a0c2f48c0b061e 0x33e400f40758c82 0x8fc0fe827d04f2 0xbfa00fc0af0162) (w 0x1de34185e9061e 0x166c15883f501d5 0x187c2f98241122e 0x1ee177822d0c9a)))) (q (q (q (w 0x1ca430e80750c89 0x1c9c34a871d10ba 0x19441340758af6 0x1c743f7885d00ea) (w 0x19616380130af6 0x1ca2041cc8f067d 0xde009857b006e 0x1ca433d8a2f00e9)) (q (w 0x15ec38e87ef035e 0x1d4099807a80eb 0xb3c38e87ef035e 0x2bc05887290cf6) (w 0x4c2bd871f006e 0x1e0c098874e80eb 0x75c11087930022 0x2474392801f00ea))) (q (q (w 0x1ca433d885d0cb6 0x15ec38e8071006e 0x8428f80310026 0x260c28480888023) (w 0x204c21381bb17de 0x300442e8b470e4e 0x4c2bd871d0f9e 0x2814441887c803f)) (q (w 0x2f0402a8427026e 0x1ca432d861d00c6 0x1c9c409871f0faa 0x15ec38e87cf1802) (w 0x19437040378026 0x1745f040558026 0x76412f86e90aa6 0x1541668a8d05ea))))) (q (q (q (q (w 0x1a54394865b0cf6 0x2c43e78b470e4e 0x4c2bd871d0616 0xcc4216818c80ab) (w 0x36c0708983065e 0xdc00f80550266 0x1a543e7851f1802 0x15ec38e830b0e4e)) (q (w 0xc401080110026 0x7e4b280128023 0xde0a28ac91399 0x171a011c0230025) (w 0x23ec24885cb0512 0x1aac62f82ed0d36 0xdc684830f0612 0x1fbc03381750cb6))) (q (q (w 0x1ca431d871d10ba 0x8e01180130af6 0x1aac3238551140d 0x1e0417f40558026) (w 0xa1462f82ed0d06 0x342439386950046 0x1fbc0ba80550072 0x39431d8037003e)) (q (w 0x1c7442e80670c3a 0x4c2bd87290cb6 0x1da00fc0110062 0x18ec3fe8645094a) (w 0x15ec39386950e52 0x2bc05880670026 0x10bc41480ea8047 0x1074158850907ea)))) (q (q (q (w 0x90448b859b144a 0x273201bc013058e 0xdc0118145043a 0x1ca431d871f02ea) (w 0x15ec38e87ef10ba 0x7c05780670026 0x38a00fc0110062 0x109c19b89f70266)) (q (w 0x6fc30e851f1802 0x1ca432d88170686 0x1c9c34a83af06c6 0x1c7442e830b0f9e) (w 0x4400f80130af6 0x153a008c0210062 0x102c61b401398d2 0x1ee426d8a14803f))) (q (q (w 0x24c41e389768043 0x75400882008047 0xabc61382d48063 0x86201bc011083a) (w 0xa04282863f007a 0xbbc2778bcb138e 0x247433d80c5012a 0x1c94388871d0f9e)) (q (w 0x1874113863b00b6 0x17201cc5830e52 0x342418580e70032 0x1ca430e8067102e) (w 0x662c187270d2a 0x187468482030bed 0x442c187290c76 0x44004829e80ab)))))) (q (q (q (q (q (w 0x440ad8a4680b7 0x4400480f080bb 0x19655f82ae80c7 0x22c4178895b17b9) (w 0x1fbc33c86dd035e 0xcc309861b0c3a 0x4440140718b26 0x6644ad8a5680eb)) (q (w 0x18e43e889491026 0x199c07482030c62 0x19c0bc880100e2 0x11da03bc011026e) (w 0x42409581c303ce 0x280a03dc0110252 0x190404e86090c1a 0x82c4068a2f1422))) (q (q (w 0x1ca433d80051a12 0x22600880670b06 0x142c19b81f10e6d 0x2fc401985ef00e6) (w 0xc2c0338137084e 0x5e411440338b26 0x2f0a039c5010f76 0x159c436810b126a)) (q (w 0x1e7c3fa8ab10282 0x58428f8475002e 0x22e3c1801101da 0x3422047c9130f05) (w 0x17041088099815a 0x4dc00881690b86 0x11d400b87f50f3e 0x5e402a409b8a3e)))) (q (q (q (w 0x1e4c23a89810f32 0x21a409b808f0116 0x56400b879f0136 0x7b202ac7830116) (w 0x13c405b833f087a 0x305c55d81b30aae 0x6b445d816902e6 0x1e7c22085d90022)) (q (w 0x22e0088161002e 0x1e6c045840701e5 0x4dc3c9879b1092 0x1e7404780550f06) (w 0x4413f879e80ab 0x440ab801a8117 0x2dc01281a68037 0x5bc02081c70016))) (q (q (w 0x440b081ad0036 0x1060d181188037 0xf9a045c08b00a9 0x24102805b0036) (w 0x4425f844102c2 0x15e423a825700ee 0x1e6c3c180550116 0x29c00880408037)) (q (w 0x10600881610012 0x89c3dd854d1065 0x5a42eb407782f2 0x162c008851f0882) (w 0x240538041040a 0x4400d805502c2 0x1e6400d813700ee 0x6e3c18055000e))))) (q (q (q (q (w 0x21a02ac01100dd 0x44048406f8022 0x21e00880b880ef 0x462045c0110215) (w 0x440a3408f8022 0x26e00881548123 0x5a204ec01102c5 0x4406440a18022)) (q (w 0x29600881828147 0x11a057c0110321 0x440c940478022 0x2e600881948163) (w 0x68205ec011033d 0x440d640c38022 0x32e00882488193 0xa067c01105a9))) (q (q (w 0x4430340038022 0x37600881b481b7 0x6da070c01104a5 0x440e440e38022) (w 0x3a600881d081cb 0x812075c01103a5 0x4410440f18022 0x3e6008820c81e7)) (q (w 0x892016c0110059 0x4411540fb8022 0x3fe008824c81fb 0x93a085c0110425) (w 0x4405a410d8022 0x34600880d0816b 0x69a05bc011016d 0x440b341118022)))) (q (q (q (w 0x2600880088227 0x41208ac01102c1 0x4400241058022 0x4260088108800b) (w 0x7ca029c01100a5 0x440c741178022 0x47e00881c48233 0xea091c01102d5)) (q (w 0x4406c403b8022 0x49600881ee81b3 0x80a095c01103d5 0x3c403140118022) (w 0x752097c5d30012 0x3ee08680fb0a26 0x41c00580a9165d 0x754023809b0256))) (q (q (w 0x11cc4cc8c8d063a 0x2a62b984b3021a 0x1e7a083c01b0f29 0x1e72086c1070276) (w 0x1924086812b802e 0x292c027410d820e 0x247431d82810022 0x5e423a85830e52)) (q (w 0x4407487be8023 0x2dc00540118c92 0x2a64cc80a9063a 0x8f40a18b1300dd) (w 0x2a40b8827b0352 0x12cc03380c9027a 0x2474074879908e6 0x2edc2bf87290c76))))))))) (q (q (q (q (q (q (q (w 0x56400887991302 0x17407d406f8c92 0x1edc3df84e70ba2 0x5c324801100de) (w 0x19243ce8107021a 0x2343c94011820e 0x17600881070086 0x1e740768115025d)) (q (w 0x1740a9810700ba 0x159c08940118022 0x45407e808b18ae 0xf9402d405d8142) (w 0x15a4087406f8ade 0x2a604780550216 0x463c180110f35 0x13a05bc0091721))) (q (q (w 0x41c55f80e98eba 0x442c187290cf6 0x1e7207ec79901f7 0x3f607e810700de) (w 0x242c310809f04f9 0x20ec19b82450592 0x75404d808a813f 0xe441f6866c8137)) (q (w 0x5c4194833f1292 0x129c2548305062e 0x15cc1e184ff0a0a 0x2545128bf8821b) (w 0x19ec5dc810d04de 0x1a5438e87ef0e52 0x15ec39287110e4e 0x3417b84cd0036)))) (q (q (q (w 0x454243835b0606 0x11cc07781130022 0xc419f400d81fa 0x129c2548317023a) (w 0x47404d401b8ae6 0x81c09f403181ba 0x70400d803119c6 0x15cc037800d0f7e)) (q (w 0xd6c18180251626 0x147c0838115090e 0x11cc07781130022 0x41c037812b01fa) (w 0x440398798801b 0x3dc043401b801a 0x15a409388c7012e 0x2df4087807d01aa))) (q (q (w 0x9621b88bb024a 0x160c394867b01d1 0x1d72018c011020e 0x50c3ac89cd110e) (w 0x284054813d004a 0x44113843702b2 0x1e7c0838007001a 0x85a00dc01b0062)) (q (w 0x15c000805f0f02 0x741f88717048e 0x1b434586991822 0x307c17982c903e2) (w 0x1f5434a87111826 0x141c20f867b0c76 0x1c74393872504b2 0x17544c487290e3e))))) (q (q (q (q (w 0x11d42bc85810236 0x169408383c30a3e 0x164c00687bb044e 0x1eec12b80110036) (w 0x34008801b0b26 0x3610a81e48003 0x1e7a00dc2ab0f51 0x4f4589801700ba)) (q (w 0x3ec3cc847301de 0x763ce8115020e 0x14045fb800d04a1 0x3600485790036) (w 0x40c62b81010221 0x32ac0dc8755008e 0x1e7c00680c5022a 0x16c2e7845f08b6))) (q (q (w 0x10407882c500c6 0x7400380a70012 0x40838011022a 0x460008792801b) (w 0x1e7200dc08d0f39 0x41c008801b0086 0x12043cc40118002 0x3400880070f26)) (q (w 0x42a000c7830002 0x4543cd80ed00f6 0x408b81090232 0x39405a800a801b) (w 0x408481190122 0x45a008c00101b2 0x1e7200dc0010142 0x40168799157e)))) (q (q (q (w 0x76006801b0f3e 0x29c0ce830b00d1 0x6c3cf801d0ae2 0xb404887990f26) (w 0x40848117022a 0x22a006c011001a 0x400680910132 0x2743b880128023)) (q (w 0x400680910286 0x4c05080108027 0x142c187290c76 0x29ba008c79f0002) (w 0x1e6c008879d01a2 0x463cf80010aee 0x14b44ba802b0551 0x1c444de880d144a))) (q (q (w 0x1c74392867b0fde 0x89c00284750e52 0x160c280800d0002 0xb43cc80110f3a) (w 0x35c05240138002 0x2e443ca829d015a 0x1e7c008801301a2 0xb43cc8577001a)) (q (w 0xf0c04440118002 0x34000801104ee 0x1c407c40138f3a 0x15dc00286490f2a) (w 0x19c008802d0f32 0x4009800d01a2 0x30c5f180a48023 0x6e00085770122)))))) (q (q (q (q (q (w 0xa743ca83e50075 0x1e6c113801b015a 0x1e6400980d10022 0x46000800d005a) (w 0x34405180e318d1 0x443c940138002 0x1e6400c879c8023 0x4016800508ea)) (q (w 0x2a006c00d0022 0x4c06980cd01ca 0x400680d10122 0x4dc07080588003) (w 0x11bc157400d8002 0x245c50b800d188a 0x3040ed80cf0b36 0xbc44e380351162))) (q (q (w 0x18143f78813001e 0x1c9c33d891d0c3a 0x15fc4f187290e3a 0x1e5c3ce8783002e) (w 0x1e54000813701c2 0xb14085808e801b 0x19ec03f82f100a6 0x42406c8729017a)) (q (w 0x1406b80e10afe 0x343ce80010aee 0xda006c7950f26 0x4dc1388c6b00ca) (w 0x1c7433d87ef01c2 0x1e743c1857d0e52 0x3e3ca8001001a 0x5c4090824b0f31)))) (q (q (q (w 0x42438e80d7052e 0x1e743ca80e10afe 0x3c048800d0aee 0x39a006c7930002) (w 0x184c22582f3010a 0x4dc3f289dd0ce2 0x2c03b8c68801f 0x24406b80c9052a)) (q (w 0x4606c81090aee 0x2e07980af0015 0x4e4f8880512b5 0xc5200cc0010f2d) (w 0x102437282c90b4e 0x24143a08737008a 0x1f2423780810b26 0x642bc82570f3e))) (q (q (w 0x2f3a00dc137001a 0x42c05880a5020a 0x762b7800901b2 0x3400e801b0f05) (w 0x13743e8809e8037 0xbc447c86710ce6 0x4c022833703e2 0x1e5c09b846f0b26)) (q (w 0x42bc82570f3e 0x3400d84230852 0x1e4c006801d0f06 0x11bc01340138f2a) (w 0x1b4200dc5a50a02 0x258447780cf0dee 0x2b5411184230036 0x5f41cb80810dde))))) (q (q (q (q (w 0x16943cd850104a2 0x15bc0cd8019026e 0x3400480130f26 0x343c9801d0f06) (w 0x1e5400680070f32 0x263ca800101c2 0x2e0427783670c9d 0x27743f3844b045a)) (q (w 0x253c00781db03f6 0x109c44f8be5026e 0x3162006c009018a 0x31a400581090252) (w 0x1e0c084879f0246 0x2e4c004400b801a 0x2e3ce800b001f 0x241e180ab0f05))) (q (q (w 0x2e005800d0002 0x1e438e87ef1161 0x1c9c409813706ca 0x109c3ce857d0e3a) (w 0x7c030400d8012 0x57402482c903e2 0x18f438480670066 0x109c09b800f0f66)) (q (w 0x2c00080090b26 0x2ac026400f801a 0x42bc83c304ae 0x2e007800b0012) (w 0x240068b930f39 0x342bc82a2801b 0x303a004c0090016 0x2e01f89f1008a)))) (q (q (q (w 0x1ac004c0090f29 0x1e0a007c017001b 0x1e0a008c00f0022 0x3400780110112) (w 0x106c0758082801b 0x343c9400f8ba2 0x14410a80f4801b 0x2ec0028a11104e)) (q (w 0x4242ba8121052e 0x343cd40118122 0x4f40bd400d8f3a 0x1e4c004800d086e) (w 0x28b4096400d8f36 0x1fbc394891d018a 0x64006857f0e3a 0x284427800e8027))) (q (q (w 0x2409e879f0ba2 0x296c0658716801f 0x6c45bb8641076a 0x1e642378021035e) (w 0x1e0c0028011145e 0x3c2c98013186a 0x1f5437287290cf6 0x1c743f787cf0e3e)) (q (w 0x3e00c800d0afe 0x140c14084911041 0x1e72008c7d10fde 0x534001400f801e) (w 0x1b942378d09168e 0x108438e87cf0e3e 0x15f439480050c3a 0x245a001c00d0032))))))) (q (q (q (q (q (w 0x1d44e08ae9078e 0x284460180bf01b6 0x1fbc31d8d0900ce 0x9dc39386950e3a) (w 0x14406861d0842 0x642be87290cf6 0x177a001c003001a 0x198438084df02a2)) (q (w 0x154412288930a1e 0xa041b4803d03fe 0x2dd43b6827d09de 0x31405989c71796) (w 0x1ca448e80030f06 0x1fbc3e7871f0dca 0x3400c857d0e3a 0x1e7a001c79d001e))) (q (q (w 0x2e41e187830096 0x3e00085d30126 0x2e400686db0f05 0x1cbc371800a8027) (w 0x95c062846f0022 0x164c00484410f06 0x34215842d0032 0x24c05c85790026)) (q (w 0x34001800f0ba6 0x12c3c1400b8012 0x322c3e4400f8002 0x1d1424d827b13e2) (w 0x19ec48e86e50faa 0x11437c86f10dea 0x95c237877f02f2 0x4600c8593001a)))) (q (q (q (w 0x42007c00f0f3d 0xc007800b0af2 0x1e0c004800d0786 0x2c06f80028017) (w 0xe3cd8001001a 0x19ec3ae804f0011 0x1e742be80030e52 0x305426787968017)) (q (w 0x65c0f886cf085e 0x141433d87d50fde 0x1ca438f871d0a0e 0x2afc4c4857d0236) (w 0x2c00180090882 0xba005c79d0002 0x11bc4e984d3144a 0x217438f86e50a02))) (q (q (w 0x1c94388871d0fde 0xa2006c0030afa 0x147c3cf80b702be 0xf942b780070006) (w 0x47a008c0010012 0x1d2416283db123a 0x25cc5d98015060a 0x15e40018257030e)) (q (w 0x2c008800907ca 0x1ec2009c0190f06 0x400187890f76 0x147c4c78836802b) (w 0x4c00a8003044e 0x2c0088593000e 0x3fc0af801c8023 0x2c00383e50022))))) (q (q (q (q (w 0x4001851f0012 0x8c38e400b8f26 0x1404005857d012a 0x2fd442040118006) (w 0x3418884c9144a 0x19ec42e87ef13a6 0x142be87290e3a 0x1e0c00185010032)) (q (w 0xa006c00b0022 0x542008c00b198e 0x9146108b8f17ea 0xa0401e85070aa2) (w 0x2f2c277809504fa 0x1c7c372800d018a 0x1ca448e80c70f9e 0x15f438e87ef0022))) (q (q (w 0xe400580190006 0x31a2008c0030016 0x1b84162805500a6 0x4240908af3000a) (w 0x1e6400887830122 0x144ab400d801a 0x1ca433d80110f06 0x1600680030afa)) (q (w 0x360058bf30005 0x22002c0050f39 0x2600583c3001e 0x1c00181b90f61) (w 0x1e62007c0010016 0x36003800f001a 0x343c48bf30f15 0x24003800b0006)))) (q (w 0x2a001c001000a 0x4001800501be 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h58 h59 h63 h64 h78 h96 h100 h106 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3970 u15 15) u42 42) u106 106)
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2695529 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1154 u31 31),(R u101 Z2320 101),Z3395⟩,⟨(R u79 Z335 79),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2565 u52 52) u58 58),Z3635⟩,⟨(R u78 Z714 78),Z1757,(R u63 Z2811 63),Z3820⟩,⟨(R Z957 u17 17),(R u101 Z1998 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4048⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1196 32),Z2383,Z3449⟩,⟨(R u65 Z434 65),Z1429,Z2633,Z3668⟩,⟨(R u79 Z766 79),(R (R Z1814 u97 97) u100 100),Z2862,Z3860⟩,⟨Z995,Z2046,(R u121 Z3150 121),Z4124⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1242 57),Z2435,Z3521⟩,⟨(R u12 Z520 12),(R u85 Z1493 85),Z2686,Z3747⟩,⟨(R u78 Z818 78),Z1905,Z2908,Z3882⟩,⟨Z1038,(R (R Z2112 u97 97) u106 106),(R Z3209 u122 122),Z1038⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z1311 u28 28) u58 58),Z2482,Z3575⟩,⟨(R u12 Z576 12),(R u78 Z1545 78),(R Z2776 u53 53),Z3774⟩,⟨Z923,Z1957,(R u121 Z2940 121),(R (R Z4023 u42 42) u106 106)⟩,⟨(R u21 Z1083 21),Z2221,Z3320,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1166 85),Z2332,Z3415⟩,⟨Z378,Z1375,(R Z2591 u122 122),Z3649⟩,⟨(R u78 Z721 78),(R u36 Z1771 36),(R u63 Z2823 63),Z3825⟩,⟨Z968,(R u36 Z2016 36),(R Z3099 u122 122),Z4057⟩⟩,⟨⟨(R u65 Z68 65),Z1201,(R u63 Z2390 63),Z3500⟩,⟨(R u65 Z450 65),(R (R Z1446 u76 76) u96 96),Z2642,Z3690⟩,⟨(R u79 Z773 79),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z3864⟩,⟨(R (R Z1013 u28 28) u52 52),Z2053,(R (R Z3179 u58 58) u64 64),Z4130⟩⟩,⟨⟨(R u65 Z128 65),(R Z1256 u17 17),(R (R Z2458 u44 44) u64 64),Z3540⟩,⟨Z532,(R u32 Z1504 32),(R Z2698 u100 100),Z3754⟩,⟨Z897,(R u37 Z1909 37),(R u57 Z2923 57),Z3886⟩,⟨(R u21 Z1044 21),(R (R Z2191 u44 44) u59 59),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),(R u21 Z1044 21)⟩⟩,⟨⟨Z173,Z1325,Z2486,Z3589⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u79 Z1596 79),Z2791,Z3780⟩,⟨Z927,(R u37 Z1969 37),(R u121 Z2944 121),Z4027⟩,⟨(R u85 Z1106 85),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3325,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1170 85),Z2358,Z3430⟩,⟨Z400,Z1388,Z2613,Z3654⟩,⟨(R u79 Z755 79),Z1782,Z2838,Z3829⟩,⟨Z972,(R u36 Z2023 36),Z3105,Z4063⟩⟩,⟨⟨Z87,Z1215,Z2409,Z3508⟩,⟨(R u12 Z473 12),(R Z1470 u31 31),Z2646,Z3716⟩,⟨Z777,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2887,Z3874⟩,⟨Z1020,(R Z2060 u100 100),Z3188,Z4141⟩⟩,⟨⟨Z141,(R u121 Z1274 121),Z2466,Z3557⟩,⟨Z554,(R u32 Z1515 32),Z2765,Z3758⟩,⟨Z902,(R u37 Z1915 37),(R u57 Z2927 57),Z3909⟩,⟨(R u85 Z1062 85),Z2198,Z3304,(R u85 Z1062 85)⟩⟩,⟨⟨Z247,(R Z1338 u122 122),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3614⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2796,Z3786⟩,⟨Z936,(R u37 Z1973 37),(R u121 Z3029 121),Z4034⟩,⟨(R u85 Z1111 85),(R u37 Z2287 37),Z3333,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1189,(R u78 Z2370 78),Z3436⟩,⟨Z404,Z1392,(R (R Z2619 u52 52) u59 59),Z3661⟩,⟨(R u79 Z762 79),Z1809,(R (R Z2854 u117 117) u127 127),Z3835⟩,⟨(R Z983 u81 81),(R u36 Z2029 36),(R u63 (R u57 Z3117 57) 63),(R (R Z4117 u42 42) u106 106)⟩⟩,⟨⟨(R u1 Z102 1),Z1224,(R u79 Z2417 79),Z3514⟩,⟨(R (R Z509 u76 76) u106 106),(R u85 Z1484 85),Z2678,Z3722⟩,⟨(R u32 Z797 32),(R u101 Z1889 101),Z2899,Z3878⟩,⟨Z1033,(R (R Z2086 u33 33) u42 42),Z3199,Z4152⟩⟩,⟨⟨(R u12 Z152 12),Z1288,Z2474,Z3568⟩,⟨Z558,Z1533,Z2769,Z3762⟩,⟨(R Z908 u17 17),(R u101 Z1936 101),(R u121 Z2936 121),Z3915⟩,⟨(R u21 Z1077 21),Z2217,(R (R Z3315 u96 96) u127 127),(R u21 Z1077 21)⟩⟩,⟨⟨(R u78 Z288 78),Z1355,Z2560,Z3618⟩,⟨(R u78 Z704 78),(R u36 Z1724 36),(R Z2802 u117 117),Z3792⟩,⟨Z945,(R u101 Z1987 101),Z3052,Z4042⟩,⟨(R u21 Z1130 21),(R u101 Z2310 101),Z3341,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1156 85),(R u101 Z2322 101),Z3397⟩,⟨(R Z349 u69 69),Z1369,(R (R Z2567 u52 52) u58 58),Z3639⟩,⟨(R u78 Z718 78),(R (R (R Z1760 u97 97) u100 100) u106 106),Z2812,Z3821⟩,⟨(R Z959 u17 17),(R u101 Z2000 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R (R Z4054 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z64 65),(R u32 Z1197 32),(R u63 Z2385 63),Z3488⟩,⟨(R u65 Z437 65),Z1435,Z2636,Z3670⟩,⟨(R u79 Z770 79),(R u36 Z1819 36),Z2863,Z3861⟩,⟨Z1001,Z2047,(R (R Z3155 u117 117) u127 127),Z4125⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1245 57),Z2437,Z3522⟩,⟨(R u12 Z521 12),Z1496,Z2688,Z3749⟩,⟨Z883,(R u37 Z1906 37),Z2909,Z3883⟩,⟨Z1039,Z2170,(R Z3210 u122 122),Z1039⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1312 u28 28) u58 58),Z2483,Z3577⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R u78 Z1546 78),(R Z2777 u53 53),Z3775⟩,⟨Z924,(R u37 Z1959 37),(R u121 Z2941 121),Z4024⟩,⟨(R u21 Z1085 21),Z2222,Z3321,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1167 85),Z2343,Z3417⟩,⟨Z379,Z1378,(R Z2592 u122 122),Z3651⟩,⟨(R u78 Z722 78),(R u36 Z1773 36),(R u63 Z2824 63),Z3826⟩,⟨Z969,(R u36 Z2017 36),(R Z3100 u122 122),Z4058⟩⟩,⟨⟨(R u65 Z69 65),(R u32 Z1202 32),(R u63 Z2394 63),Z3501⟩,⟨Z455,Z1447,Z2643,Z3697⟩,⟨(R u79 Z774 79),(R (R u36 Z1840 36) u44 44),(R Z2883 u64 64),Z3866⟩,⟨(R (R Z1014 u28 28) u52 52),Z2057,(R (R Z3180 u58 58) u64 64),Z4131⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1265 121),(R (R Z2460 u44 44) u64 64),Z3545⟩,⟨(R Z538 u15 15),Z1507,(R Z2699 u100 100),Z3755⟩,⟨Z898,(R u37 Z1910 37),(R u57 Z2924 57),Z3900⟩,⟨(R u21 Z1046 21),(R (R Z2193 u44 44) u59 59),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R u21 Z1046 21)⟩⟩,⟨⟨Z179,Z1328,Z2487,Z3591⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1601 u96 96) u127 127),Z2792,Z3782⟩,⟨Z929,(R u37 Z1970 37),(R (R u121 Z2945 121) u122 122),Z4030⟩,⟨(R u85 Z1107 85),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3327,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1171 85),(R u78 Z2359 78),Z3432⟩,⟨Z401,Z1389,(R (R Z2615 u52 52) u59 59),Z3656⟩,⟨(R u79 Z756 79),Z1785,Z2839,Z3830⟩,⟨Z980,Z2025,(R u63 (R u57 Z3106 57) 63),(R (R Z4114 u42 42) u106 106)⟩⟩,⟨⟨(R u1 Z90 1),Z1218,(R u79 Z2412 79),Z3509⟩,⟨(R (R Z484 u14 14) u42 42),(R u85 Z1475 85),Z2674,Z3718⟩,⟨(R u32 (R u12 Z794 12) 32),(R (R (R u36 Z1844 36) u44 44) u52 52),Z2888,Z3875⟩,⟨Z1023,Z2064,Z3192,Z4145⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1277 121),Z2467,Z3563⟩,⟨(R u79 Z555 79),Z1518,Z2766,Z3759⟩,⟨Z903,(R u101 Z1932 101),(R u57 Z2928 57),Z3910⟩,⟨(R u85 Z1066 85),Z2201,Z3307,(R u85 Z1066 85)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R Z1339 u122 122),(R u121 Z2516 121),Z3615⟩,⟨(R u78 Z651 78),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),Z2797,Z3787⟩,⟨Z941,(R u37 Z1974 37),(R u121 Z3039 121),(R (R Z4039 u42 42) u106 106)⟩,⟨(R u85 Z1112 85),(R u37 Z2290 37),Z3334,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1191 32),(R u78 Z2371 78),Z3437⟩,⟨Z405,Z1393,Z2627,Z3663⟩,⟨(R u79 Z763 79),Z1810,(R (R Z2856 u117 117) u127 127),Z3854⟩,⟨(R Z985 u81 81),(R u36 Z2030 36),(R u63 (R u57 Z3118 57) 63),(R (R Z4120 u42 42) u106 106)⟩⟩,⟨⟨(R u1 Z103 1),Z1227,(R u79 Z2421 79),Z3515⟩,⟨Z512,(R u85 Z1487 85),Z2680,Z3724⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1891 101),Z2900,Z3879⟩,⟨Z1035,(R u121 Z2102 121),(R Z3205 u122 122),Z4162⟩⟩,⟨⟨(R u12 Z155 12),Z1296,Z2478,Z3570⟩,⟨(R u12 Z566 12),(R u78 Z1536 78),Z2770,Z3763⟩,⟨Z920,(R u101 Z1937 101),(R u121 Z2937 121),Z3916⟩,⟨(R u21 Z1078 21),Z2218,Z3317,(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1363 u28 28) u31 31) u59 59),(R (R Z2562 u52 52) u58 58),Z3619⟩,⟨(R u78 Z705 78),(R u36 Z1725 36),(R Z2803 u117 117),Z3810⟩,⟨Z946,(R u101 Z1995 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4043⟩,⟨(R u21 Z1133 21),(R u101 Z2313 101),Z3378,(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),Z2325,Z3399⟩,⟨Z372,Z1372,(R Z2588 u122 122),Z3641⟩,⟨(R u78 Z719 78),Z1765,(R u63 Z2814 63),Z3823⟩,⟨(R Z962 u17 17),Z2009,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4055⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1199 32),Z2387,Z3495⟩,⟨(R u65 Z441 65),(R (R Z1441 u76 76) u96 96),Z2639,Z3680⟩,⟨(R u79 Z771 79),(R u36 Z1822 36),Z2869,Z3862⟩,⟨(R Z1010 u28 28),Z2051,Z3158,Z4126⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1248 57),Z2444,Z3524⟩,⟨(R u12 Z522 12),Z1500,Z2691,Z3752⟩,⟨Z894,(R u37 Z1907 37),Z2910,Z3884⟩,⟨Z1040,Z2181,(R (R u63 (R Z3232 u59 59) 63) u64 64),Z1040⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1314 u28 28) u58 58),Z2484,Z3578⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z1548 u96 96),(R Z2778 u53 53),Z3776⟩,⟨Z925,(R u37 Z1960 37),(R u121 Z2942 121),Z4025⟩,⟨(R u85 Z1103 85),Z2255,Z3322,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1168 85),(R (R Z2351 u14 14) u42 42),Z3425⟩,⟨Z383,Z1381,(R Z2593 u122 122),Z3652⟩,⟨(R u78 Z723 78),(R u36 Z1774 36),(R u63 Z2826 63),Z3827⟩,⟨Z970,Z2019,(R Z3101 u122 122),Z4061⟩⟩,⟨⟨(R u65 Z70 65),Z1205,(R u63 Z2399 63),Z3505⟩,⟨Z459,(R u21 Z1452 21),Z2644,Z3701⟩,⟨(R u79 Z775 79),(R (R u36 Z1841 36) u52 52),(R (R Z2884 u52 52) u64 64),Z3868⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2058 u100 100),(R (R Z3181 u58 58) u64 64),Z4137⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1268 121),(R (R Z2461 u44 44) u64 64),Z3546⟩,⟨(R u79 Z550 79),(R u32 Z1511 32),Z2753,Z3756⟩,⟨Z899,(R u37 Z1911 37),(R u57 Z2925 57),Z3901⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2194 u44 44) u59 59),Z3301,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z1336 u122 122),Z2488,Z3598⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1620 32),Z2793,Z3783⟩,⟨(R Z930 u81 81),(R u37 Z1971 37),(R u121 Z3027 121),Z4031⟩,⟨(R u85 Z1108 85),Z2276,Z3328,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1182,(R u78 Z2365 78),Z3433⟩,⟨Z402,Z1390,(R (R Z2616 u52 52) u59 59),Z3658⟩,⟨(R u79 Z757 79),(R Z1791 u33 33),Z2842,Z3832⟩,⟨Z981,Z2026,(R u57 Z3111 57),(R (R Z4115 u42 42) u106 106)⟩⟩,⟨⟨(R u1 Z91 1),Z1220,Z2413,Z3510⟩,⟨(R u78 Z491 78),(R u85 Z1481 85),Z2675,Z3719⟩,⟨(R u12 Z795 12),(R u37 Z1875 37),Z2894,Z3876⟩,⟨Z1027,(R u57 Z2076 57),Z3193,Z4150⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u121 Z1280 121),Z2472,Z3564⟩,⟨(R u79 Z556 79),(R Z1525 u14 14),Z2767,Z3760⟩,⟨(R Z904 u17 17),(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3911⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2205,(R (R Z3312 u96 96) u127 127),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u78 Z284 78),(R Z1340 u122 122),Z2541,Z3616⟩,⟨(R u79 Z657 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2798,Z3789⟩,⟨Z943,Z1983,(R u121 Z3040 121),Z4040⟩,⟨Z1128,(R u37 Z2291 37),Z3337,Z1128⟩⟩⟩,⟨⟨⟨Z61,(R u32 Z1193 32),(R u78 Z2375 78),Z3439⟩,⟨(R u1 Z408 1),Z1422,Z2630,Z3665⟩,⟨(R u79 Z764 79),Z1811,(R (R Z2858 u117 117) u127 127),Z3858⟩,⟨Z989,Z2035,(R u121 Z3137 121),(R (R Z4121 u42 42) u106 106)⟩⟩,⟨⟨(R u1 Z104 1),Z1235,(R u79 Z2426 79),Z3517⟩,⟨(R u12 Z515 12),(R u85 Z1488 85),Z2682,Z3742⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1895 101),Z2906,Z3880⟩,⟨Z1036,(R u121 Z2106 121),(R Z3206 u122 122),Z4163⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1305,Z2479,Z3572⟩,⟨(R u12 Z567 12),(R u78 Z1543 78),Z2771,Z3764⟩,⟨Z921,(R u101 Z1938 101),(R u121 Z2938 121),Z4017⟩,⟨(R u21 Z1080 21),Z2219,Z3318,(R u21 Z1080 21)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z1364 u28 28) u31 31) u59 59),(R (R Z2563 u52 52) u58 58),Z3620⟩,⟨(R u78 Z706 78),(R u36 Z1728 36),(R Z2804 u117 117),Z3816⟩,⟨Z954,(R u101 Z1996 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4046⟩,⟨(R u21 Z1141 21),(R u101 Z2316 101),Z3384,(R u21 Z1141 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1159 85),Z2329,Z3412⟩,⟨Z375,Z1373,(R Z2589 u122 122),Z3645⟩,⟨(R u78 Z720 78),(R u36 Z1770 36),(R u63 Z2815 63),Z3824⟩,⟨Z967,Z2011,Z3097,Z4056⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1200 32),(R u63 Z2388 63),Z3496⟩,⟨(R u65 Z447 65),(R (R Z1445 u76 76) u96 96),Z2641,Z3689⟩,⟨(R u79 Z772 79),(R u36 Z1825 36),(R (R Z2880 u52 52) u64 64),Z3863⟩,⟨(R (R Z1011 u28 28) u52 52),Z2052,Z3178,Z4129⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1251 57),(R (R Z2456 u44 44) u64 64),Z3525⟩,⟨Z528,(R u32 Z1501 32),(R Z2696 u100 100),Z3753⟩,⟨Z896,(R u37 Z1908 37),Z2911,Z3885⟩,⟨Z1041,Z2188,(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z1041⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1316,Z2485,Z3579⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u79 Z1591 79),Z2790,Z3778⟩,⟨Z926,(R u37 Z1961 37),(R u121 Z2943 121),Z4026⟩,⟨(R u85 Z1104 85),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3323,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1169 85),(R (R Z2354 u14 14) u42 42),Z3427⟩,⟨Z389,Z1385,Z2594,Z3653⟩,⟨(R u79 Z754 79),(R u36 Z1775 36),(R Z2829 u53 53),Z3828⟩,⟨Z971,(R u36 Z2022 36),(R Z3102 u122 122),Z4062⟩⟩,⟨⟨(R u65 Z71 65),Z1214,(R Z2404 u15 15),Z3506⟩,⟨(R u12 Z462 12),(R u21 Z1456 21),Z2645,Z3706⟩,⟨(R u79 Z776 79),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R Z2885 u52 52) u64 64),Z3873⟩,⟨Z1017,(R Z2059 u100 100),(R Z3183 u58 58),Z4138⟩⟩,⟨⟨Z139,(R u121 Z1271 121),Z2462,Z3551⟩,⟨(R u79 Z551 79),(R u32 Z1513 32),Z2764,Z3757⟩,⟨Z901,(R u37 Z1913 37),(R u57 Z2926 57),(R (R Z3907 u42 42) u106 106)⟩,⟨(R u85 Z1060 85),(R (R Z2195 u44 44) u59 59),Z3302,(R u85 Z1060 85)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z1337 u122 122),(R u57 Z2490 57),Z3613⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),Z2794,Z3784⟩,⟨(R Z932 u81 81),(R u37 Z1972 37),(R u121 Z3028 121),Z4032⟩,⟨(R u85 Z1109 85),(R u37 Z2278 37),Z3331,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1187 32),Z2369,Z3434⟩,⟨Z403,Z1391,(R (R Z2618 u52 52) u59 59),Z3660⟩,⟨(R u79 Z761 79),Z1808,Z2851,Z3833⟩,⟨Z982,(R u36 Z2028 36),(R u57 Z3112 57),(R (R Z4116 u42 42) u106 106)⟩⟩,⟨⟨(R u1 Z92 1),Z1221,(R u79 Z2415 79),Z3512⟩,⟨(R u78 Z502 78),(R u85 Z1482 85),Z2677,Z3721⟩,⟨(R u32 (R u12 Z796 12) 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2895,Z3877⟩,⟨Z1029,(R u57 Z2080 57),Z3198,Z4151⟩⟩,⟨⟨(R u36 Z151 36),(R Z1282 u81 81),Z2473,Z3566⟩,⟨(R u79 Z557 79),(R u78 Z1532 78),Z2768,Z3761⟩,⟨(R Z906 u17 17),(R u101 Z1935 101),(R u121 Z2935 121),Z3914⟩,⟨Z1076,Z2211,(R (R Z3314 u96 96) u127 127),Z1076⟩⟩,⟨⟨(R u78 Z287 78),Z1341,Z2551,Z3617⟩,⟨(R u78 Z702 78),Z1712,Z2799,Z3791⟩,⟨Z944,(R u101 Z1985 101),(R u121 Z3041 121),Z4041⟩,⟨Z1129,(R u101 Z2307 101),Z3339,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1195,Z2382,Z3443⟩,⟨(R u1 Z417 1),Z1424,Z2632,Z3666⟩,⟨(R u79 Z765 79),(R (R Z1813 u97 97) u100 100),Z2859,Z3859⟩,⟨Z990,Z2045,(R u121 Z3138 121),(R (R Z4122 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1239 57),(R Z2429 u127 127),Z3519⟩,⟨(R u12 Z516 12),(R u85 Z1490 85),Z2684,Z3746⟩,⟨(R u79 Z812 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2907,Z3881⟩,⟨Z1037,(R u121 Z2109 121),(R Z3207 u122 122),Z4165⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1310 u28 28) u58 58),Z2480,Z3574⟩,⟨(R u12 Z570 12),Z1544,Z2772,Z3773⟩,⟨Z922,(R u101 Z1941 101),(R u121 Z2939 121),Z4018⟩,⟨(R u21 Z1081 21),Z2220,Z3319,(R u21 Z1081 21)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1365 u28 28) u59 59),(R Z2564 u52 52),Z3632⟩,⟨(R u78 Z707 78),(R (R Z1737 u33 33) u42 42),Z2806,Z3817⟩,⟨Z956,(R u101 Z1997 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4047⟩,⟨(R u21 Z1142 21),(R u101 Z2317 101),Z3385,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
