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
private def s2695900 : Store4 := (node (node (node (node (node (lf 57349) (lf 1135011022429913260) (lf 132507192107217) (lf 57349)) (node (lf 14161207443) (lf 13893165199) (lf 909407) (lf 14161207443)) (node (lf 55528357437477) (lf 15101305051) (lf 3178813) (lf 55528357437477)) (node (lf 7583703085) (lf 131407143297191) (lf 3375473) (lf 7583703085))) (node (node (lf 11074117765) (lf 6912794631) (lf 2056439) (lf 11074117765)) (node (lf 14429642899) (lf 132506252353743) (lf 3293443) (lf 14429642899)) (node (lf 1026915284316102788) (lf 123710025162959) (lf 3424585) (lf 1026915284316102788)) (node (lf 1482931) (lf 136905372803241) (lf 3219847) (lf 1482931))) (node (node (lf 13355901063) (lf 1695949) (lf 2023639) (lf 13355901063)) (node (lf 10403094669) (lf 1761367) (lf 3375385) (lf 10403094669)) (node (lf 1333088032240467976) (lf 141302345441489) (lf 3473751) (lf 1333088032240467976)) (node (lf 846777897163456660) (lf 139104396091621) (lf 123154966773776) (lf 846777897163456660))) (node (node (lf 11611021453) (lf 13758931085) (lf 1007707) (lf 11611021453)) (node (lf 999887088542466190) (lf 16644833497) (lf 3506473) (lf 999887088542466190)) (node (lf 7315234853) (lf 1603340847750348836) (lf 3391845) (lf 7315234853)) (node (lf 12550824091) (lf 1648379043718676558) (lf 1884262) (lf 12550824091)))) (node (node (node (lf 1204359) (lf 4094042145) (lf 9445818464107210014896) (lf 1204359)) (node (lf 3556941843) (lf 1712209) (lf 141304224686305) (lf 3556941843)) (node (lf 55528894341157) (lf 16980386013) (lf 3440961) (lf 55528894341157)) (node (lf 7583703057) (lf 9076843046387410583718) (lf 3539313) (lf 7583703057))) (node (node (lf 13221798021) (lf 127008023109831) (lf 2056419) (lf 13221798021)) (node (lf 14429642887) (lf 123709085556881) (lf 3449251) (lf 14429642887)) (node (lf 161635054706694) (lf 14967038159) (lf 3162443) (lf 161635054706694)) (node (lf 1482805) (lf 1941613) (lf 3441021) (lf 1482805))) (node (node (lf 73735) (lf 5436448837) (lf 3080313) (lf 73735)) (node (lf 14832607387) (lf 1540278906820018198) (lf 3490073) (lf 14832607387)) (node (lf 8560118005452542083208) (lf 9445746397716005191840) (lf 3277149) (lf 8560118005452542083208)) (node (lf 101167016493206) (lf 139104396091565) (lf 136349106503696) (lf 101167016493206))) (node (node (lf 13892722831) (lf 6376005711) (lf 138555311210682) (lf 13892722831)) (node (lf 1318945) (lf 8255152219) (lf 3244331) (lf 1318945)) (node (lf 11611185293) (lf 1062975421309026468) (lf 3359079) (lf 11611185293)) (node (lf 4094074925) (lf 131957436039342) (lf 123159664394326) (lf 4094074925)))) (node (node (node (lf 4630585349) (lf 6778560517) (lf 9445818463007429755056) (lf 4630585349)) (node (lf 12147925125) (lf 6510223437) (lf 141304157569248) (lf 12147925125)) (node (lf 95119098552453) (lf 6510338139) (lf 3547567) (lf 95119098552453)) (node (lf 132503030849681) (lf 136904835916005) (lf 3375481) (lf 132503030849681))) (node (node (lf 4764917767) (lf 126457663250566) (lf 1859763) (lf 4764917767)) (node (lf 2214764553) (lf 1008921229322190992) (lf 3293453) (lf 2214764553)) (node (lf 15503581351) (lf 1585320401457348688) (lf 3293515) (lf 15503581351)) (node (lf 1387137825643986964) (lf 68727060930637) (lf 3383707) (lf 1387137825643986964))) (node (node (lf 139273) (lf 7315497029) (lf 141303956054201) (lf 139273)) (node (lf 990895282853200020) (lf 8191327264458147414166) (lf 3211559) (lf 990895282853200020)) (node (lf 1433773) (lf 1859683) (lf 3375457) (lf 1433773)) (node (lf 135252279607446) (lf 139104127393965) (lf 123156577386536) (lf 135252279607446))) (node (node (lf 7674566190327676371080) (lf 5302181903) (lf 1711436586065559612) (lf 7674566190327676371080)) (node (lf 6509830161) (lf 14698569883) (lf 3211569) (lf 6509830161)) (node (lf 11879702695) (lf 1612349146651181126) (lf 3506535) (lf 11879702695)) (node (lf 1423205656064065580) (lf 62129856946225) (lf 126458870415456) (lf 1423205656064065580)))) (node (node (node (lf 4630814725) (lf 1630279) (lf 811091) (lf 4630814725)) (node (lf 5838659591) (lf 6510223377) (lf 3195139) (lf 5838659591)) (node (lf 125905424130181) (lf 6376087639) (lf 3342661) (lf 125905424130181)) (node (lf 132503030800529) (lf 136904835915945) (lf 3473785) (lf 132503030800529))) (node (node (lf 13355786375) (lf 180325276237832) (lf 16712130775) (lf 13355786375)) (node (lf 153933775536136) (lf 5839151123) (lf 3277077) (lf 153933775536136)) (node (lf 26940786663461) (lf 123710025212121) (lf 3293521) (lf 26940786663461)) (node (lf 846777897163571364) (lf 68726792233005) (lf 3506559) (lf 846777897163571364))) (node (node (lf 92918464454789) (lf 15906513101) (lf 1121531562716496056) (lf 92918464454789)) (node (lf 10403111055) (lf 9076798001593970114710) (lf 3375401) (lf 10403111055)) (node (lf 3288703013) (lf 59930162274341) (lf 3490145) (lf 3288703013)) (node (lf 16711622825) (lf 7584211047) (lf 136351522422836) (lf 16711622825))) (node (node (lf 7674638256168252833928) (lf 16040730831) (lf 1153060609606779068) (lf 7674638256168252833928)) (node (lf 15100813457) (lf 68725987057741) (lf 3424565) (lf 15100813457)) (node (lf 16040452239) (lf 13208364209366475784230) (lf 3211631) (lf 16040452239)) (node (lf 12685058221) (lf 13577312605488510795824) (lf 138553766936676) (lf 12685058221))))) (node (node (node (node (lf 141838207991812) (lf 499761) (lf 132507192107185) (lf 141838207991812)) (node (lf 14161240211) (lf 16040845519) (lf 210014909087838) (lf 14161240211)) (node (lf 29139809902597) (lf 16980353243) (lf 3350935) (lf 29139809902597)) (node (lf 3288670225) (lf 9076870068535266394310) (lf 3441009) (lf 3288670225))) (node (node (lf 13221601413) (lf 56630687948871) (lf 2023651) (lf 13221601413)) (node (lf 1237127) (lf 123709085573265) (lf 3326211) (lf 1237127)) (node (lf 1368103) (lf 15101321431) (lf 3457353) (lf 1368103)) (node (lf 12148170899) (lf 1080992019110461608) (lf 3375485) (lf 12148170899))) (node (node (lf 13356032135) (lf 1794255) (lf 2039929) (lf 13356032135)) (node (lf 14832328853) (lf 52232641372183) (lf 3408153) (lf 14832328853)) (node (lf 1333091880732508168) (lf 141302345441441) (lf 3490135) (lf 1333091880732508168)) (node (lf 12416606375) (lf 132507057823949) (lf 125353990062096) (lf 12416606375))) (node (node (lf 13758505101) (lf 15906480269) (lf 16980599003) (lf 13758505101)) (node (lf 122056529363094) (lf 1794139) (lf 3522857) (lf 122056529363094)) (node (lf 7315365933) (lf 1062977070778040516) (lf 3424613) (lf 7315365933)) (node (lf 16845856923) (lf 132507192058063) (lf 1966192) (lf 16845856923)))) (node (node (node (lf 9798992004) (lf 175925887369248) (lf 8892402629997261095088) (lf 9798992004)) (node (lf 3556941829) (lf 6510223439) (lf 141303956250849) (lf 3556941829)) (node (lf 55528894275589) (lf 16980353229) (lf 3473729) (lf 55528894275589)) (node (lf 11216124826914660876304) (lf 9076870068535266164902) (lf 3359091) (lf 11216124826914660876304))) (node (node (lf 2617319431) (lf 127007486173319) (lf 2056403) (lf 2617319431)) (node (lf 2214780949) (lf 132505178579089) (lf 3514795) (lf 2214780949)) (node (lf 11745435815) (lf 1843297) (lf 3195211) (lf 11745435815)) (node (lf 33538661720085) (lf 68727060930661) (lf 3506557) (lf 33538661720085))) (node (node (lf 2751537157) (lf 6241787981) (lf 3080313) (lf 2751537157)) (node (lf 12684796045) (lf 1540282755446259734) (lf 3522841) (lf 12684796045)) (node (lf 8560118009301034123400) (lf 9445746397716005126304) (lf 3293533) (lf 8560118009301034123400)) (node (lf 135252279705766) (lf 139104127590605) (lf 138548129792016) (lf 135252279705766))) (node (node (lf 927837190414786694) (lf 7449747535) (lf 2072701) (lf 927837190414786694)) (node (lf 270353) (lf 14832853203) (lf 3260715) (lf 270353)) (node (lf 15906218149) (lf 1062977070777794724) (lf 3408231) (lf 15906218149)) (node (lf 8389107765) (lf 131407076245678) (lf 125358687682646) (lf 8389107765)))) (node (node (node (lf 1409392645) (lf 1459221259950268420) (lf 1007715) (lf 1409392645)) (node (lf 98966046916740) (lf 7583965261) (lf 141303889133792) (lf 98966046916740)) (node (lf 125905692598437) (lf 53332690001999) (lf 3178821) (lf 125905692598437)) (node (lf 97318390276241) (lf 128108608659625) (lf 3408249) (lf 97318390276241))) (node (node (lf 4765048839) (lf 5436399625) (lf 1728691) (lf 4765048839)) (node (lf 153933775552532) (lf 1080978823360118928) (lf 3490065) (lf 153933775552532)) (node (lf 15503515783) (lf 1585320401457348640) (lf 3342667) (lf 15503515783)) (node (lf 1387141674136010772) (lf 68727060930605) (lf 3408255) (lf 1387141674136010772))) (node (node (lf 2751602697) (lf 7315628109) (lf 1153058410315186392) (lf 2751602697)) (node (lf 990895282853200012) (lf 9076798002144061571222) (lf 3227943) (lf 990895282853200012)) (node (lf 1532077) (lf 6913040483) (lf 3408225) (lf 1532077)) (node (lf 135251876954262) (lf 1080994217999302828) (lf 136350717116456) (lf 135251876954262))) (node (node (lf 7674638247921714299016) (lf 7449862223) (lf 139105067180221) (lf 7674638247921714299016)) (node (lf 1319057) (lf 9224371956933029675162) (lf 3227955) (lf 1319057)) (node (lf 16040468655) (lf 1612349146651181094) (lf 3539303) (lf 16040468655)) (node (lf 12685107381) (lf 62129722499121) (lf 131956428636256) (lf 12685107381)))) (node (node (node (lf 10000343173) (lf 5839118407) (lf 811059) (lf 10000343173)) (node (lf 1252047976952643590) (lf 7583965201) (lf 3227907) (lf 1252047976952643590)) (node (lf 125906229502117) (lf 6376054863) (lf 3293511) (lf 125906229502117)) (node (lf 1466419) (lf 136905372803301) (lf 3506553) (lf 1466419))) (node (node (lf 11208351879) (lf 180325276221448) (lf 2040055) (lf 11208351879)) (node (lf 1269907) (lf 14698602707) (lf 3227927) (lf 1269907)) (node (lf 26940786647049) (lf 123710025179345) (lf 3359063) (lf 26940786647049)) (node (lf 846777897163571348) (lf 13429734148748914294828) (lf 3539327) (lf 846777897163571348))) (node (node (lf 1155085) (lf 14027432077) (lf 2056315) (lf 1155085)) (node (lf 14966546583) (lf 136904298930391) (lf 3408169) (lf 14966546583)) (node (lf 4094042157) (lf 1603340847750594628) (lf 3514795) (lf 4094042157)) (node (lf 136351858458792) (lf 62129856897103) (lf 1753174) (lf 136351858458792))) (node (node (lf 1543675923) (lf 14027448463) (lf 1139548160517701820) (lf 1543675923)) (node (lf 1351717) (lf 1567305453124927564) (lf 3473717) (lf 1351717)) (node (lf 1450033) (lf 131407277777063) (lf 3244399) (lf 1450033)) (node (lf 139100905971885) (lf 1657386792661942320) (lf 136355548954736) (lf 139100905971885))))) (node (node (node (node (lf 1106053) (lf 499745) (lf 132507191877809) (lf 1106053)) (node (lf 7748434236364146507923) (lf 14966972559) (lf 141304224751857) (lf 7748434236364146507923)) (node (lf 55528894308389) (lf 139103322218701) (lf 3375425) (lf 55528894308389)) (node (lf 7583703081) (lf 9076870068535266394278) (lf 3457393) (lf 7583703081))) (node (node (lf 11074183301) (lf 56630687883271) (lf 2023635) (lf 11074183301)) (node (lf 14429642887) (lf 132505178595473) (lf 3350935) (lf 14429642887)) (node (lf 56627600613383) (lf 15101321423) (lf 3490121) (lf 56627600613383)) (node (lf 1532083) (lf 1117024664621465768) (lf 3391869) (lf 1532083))) (node (node (lf 1122313) (lf 14631420108) (lf 3080313) (lf 1122313)) (node (lf 12684845197) (lf 1540282755446358086) (lf 3424537) (lf 12684845197)) (node (lf 1333091880732491784) (lf 9445746397716005191888) (lf 3539287) (lf 1333091880732491784)) (node (lf 12416508055) (lf 132507057823917) (lf 126453501706256) (lf 12416508055))) (node (node (lf 9731956871) (lf 8707854109071898083468) (lf 16980598971) (lf 9731956871)) (node (lf 122056529363086) (lf 6376104027) (lf 3162411) (lf 122056529363086)) (node (lf 11879686309) (lf 1062977070778040484) (lf 3457381) (lf 11879686309)) (node (lf 1126003273486450842) (lf 132507192058031) (lf 2031736) (lf 1126003273486450842)))) (node (node (node (lf 1089541) (lf 1613893) (lf 9445818464107209818288) (lf 1089541)) (node (lf 1243022085866012676) (lf 7583965263) (lf 141304157634800) (lf 1243022085866012676)) (node (lf 10773348923201055662084) (lf 1826911) (lf 3506497) (lf 10773348923201055662084)) (node (lf 97318524493969) (lf 9076870067985174806694) (lf 3391859) (lf 97318524493969))) (node (node (lf 4764803079) (lf 127008023044231) (lf 2056371) (lf 4764803079)) (node (lf 1543675913) (lf 132506252353681) (lf 3547567) (lf 1543675913)) (node (lf 11342766215) (lf 53332690051153) (lf 3244363) (lf 11342766215)) (node (lf 1387141674136125476) (lf 62129722662989) (lf 3539325) (lf 1387141674136125476))) (node (node (lf 73733) (lf 7315529805) (lf 3080313) (lf 73733)) (node (lf 846764701211852940) (lf 119311441649815) (lf 3178789) (lf 846764701211852940)) (node (lf 8560118009301034107016) (lf 9445746397715736690848) (lf 3342685) (lf 8560118009301034107016)) (node (lf 135252279705750) (lf 139104127590573) (lf 1376296) (lf 135252279705750))) (node (node (lf 82209907429036952849055752) (lf 6375989319) (lf 1711436586065690716) (lf 82209907429036952849055752)) (node (lf 6509830161) (lf 14967070931) (lf 3309867) (lf 6509830161)) (node (lf 15906349229) (lf 1892455) (lf 3424615) (lf 15906349229)) (node (lf 8389107757) (lf 1974385) (lf 131955757547606) (lf 8389107757)))) (node (node (node (lf 2483200005) (lf 125907840311429) (lf 1007699) (lf 2483200005)) (node (lf 1237015) (lf 62128917192781) (lf 3162371) (lf 1237015)) (node (lf 99517145063557) (lf 6510338135) (lf 3227973) (lf 99517145063557)) (node (lf 132503030833321) (lf 136905372803303) (lf 3424633) (lf 132503030833321))) (node (node (lf 10134560903) (lf 180325276237892) (lf 1126035161941164210) (lf 10134560903)) (node (lf 153933104447496) (lf 1728595) (lf 3522833) (lf 153933104447496)) (node (lf 1035923583082487942) (lf 1585320401457250336) (lf 3359055) (lf 1035923583082487942)) (node (lf 103916265447589) (lf 68726792429645) (lf 3441023) (lf 103916265447589))) (node (node (lf 335881) (lf 7315496973) (lf 1153058410315186360) (lf 335881)) (node (lf 990895282853150860) (lf 9076770979996205891734) (lf 3309863) (lf 990895282853150860)) (node (lf 12483674284) (lf 15504023779) (lf 3440993) (lf 12483674284)) (node (lf 12416622761) (lf 1135039063399170220) (lf 138549740404776) (lf 12416622761))) (node (node (lf 7674638256168252850316) (lf 7449731087) (lf 1153060609606910172) (lf 7674638256168252850316)) (node (lf 1843361) (lf 1810525) (lf 3375413) (lf 1843361)) (node (lf 11745419407) (lf 1612345298024710182) (lf 3309933) (lf 11745419407)) (node (lf 139100906021045) (lf 1657386792662171728) (lf 136354475212896) (lf 139100906021045)))) (node (node (node (lf 11074084997) (lf 6912925767) (lf 679987) (lf 11074084997)) (node (lf 1237139) (lf 62128917192721) (lf 3252619) (lf 1237139)) (node (lf 125906229436549) (lf 123710025195735) (lf 3375433) (lf 125906229436549)) (node (lf 3557187603) (lf 132506789388457) (lf 3539321) (lf 3557187603))) (node (node (lf 13355835527) (lf 745551) (lf 16577781975) (lf 13355835527)) (node (lf 1532059) (lf 14430134419) (lf 3277079) (lf 1532059)) (node (lf 10920688686960707141640) (lf 141302345490649) (lf 3408215) (lf 10920688686960707141640)) (node (lf 828761849185206420) (lf 13429788193594314162220) (lf 92368640737296) (lf 828761849185206420))) (node (node (lf 1207006484530044932) (lf 14832738501) (lf 1024123) (lf 1207006484530044932)) (node (lf 14966546575) (lf 15034163414) (lf 3424553) (lf 14966546575)) (node (lf 7315267629) (lf 1603340847750594596) (lf 3539297) (lf 7315267629)) (node (lf 12685107355) (lf 7584211023) (lf 1835104) (lf 12685107355))) (node (node (lf 5570224147) (lf 14966972615) (lf 1153060608667254972) (lf 5570224147)) (node (lf 29140078370853) (lf 1567320846287716428) (lf 3506485) (lf 29140078370853)) (node (lf 3288703017) (lf 128108608413863) (lf 3285391) (lf 3288703017)) (node (lf 16980091061) (lf 1657386792527724592) (lf 16980091061) (lf 16980091061))))) (node (node (node (node (lf 1204357) (lf 401441) (lf 9445818464107210014928) (lf 1204357)) (node (lf 1220629) (lf 16040714383) (lf 141304224751841) (lf 1220629)) (node (lf 55528088969221) (lf 15101305037) (lf 3408193) (lf 55528088969221)) (node (lf 62125695639569) (lf 8781695141208057757862) (lf 3482023) (lf 62125695639569))) (node (node (lf 13221666949) (lf 12027736550504854511622) (lf 2023603) (lf 13221666949)) (node (lf 1761431) (lf 132506252353741) (lf 3416479) (lf 1761431)) (node (lf 161630893957126) (lf 14967070935) (lf 3539273) (lf 161630893957126)) (node (lf 1466515) (lf 1117024664621449384) (lf 3416479) (lf 1466515))) (node (node (lf 2751537159) (lf 1679437) (lf 3080313) (lf 2751537159)) (node (lf 14832328845) (lf 1540282755446358038) (lf 3473689) (lf 14832328845)) (node (lf 8560081976655523119240) (lf 8302034753247350751392) (lf 3178845) (lf 8560081976655523119240)) (node (lf 12013854871) (lf 139104396091597) (lf 131951059927056) (lf 12013854871))) (node (node (lf 11745239183) (lf 5436465223) (lf 16846119099) (lf 11745239183)) (node (lf 122056529330318) (lf 6241869907) (lf 3195179) (lf 122056529330318)) (node (lf 12684992677) (lf 1044961022799544484) (lf 3539301) (lf 12684992677)) (node (lf 1548349) (lf 131407143362735) (lf 2064508) (lf 1548349)))) (node (node (node (lf 1409359877) (lf 6778626117) (lf 9445818464106941382832) (lf 1409359877)) (node (lf 12147925139) (lf 62128917192783) (lf 141304157634784) (lf 12147925139)) (node (lf 10773348927599370608644) (lf 53332690034775) (lf 3522881) (lf 10773348927599370608644)) (node (lf 132503030849705) (lf 132506789404901) (lf 3252619) (lf 132503030849705))) (node (node (lf 2617434119) (lf 117661570228358) (lf 1859795) (lf 2617434119)) (node (lf 2214780937) (lf 1080987069898670284) (lf 3383707) (lf 2214780937)) (node (lf 15503532199) (lf 53332689952801) (lf 3260747) (lf 15503532199)) (node (lf 1387141674136125460) (lf 62129722662957) (lf 3359103) (lf 1387141674136125460))) (node (node (lf 2751602697) (lf 6241755205) (lf 3080313) (lf 2751602697)) (node (lf 990879889287708812) (lf 9076798002144061571270) (lf 3227941) (lf 990879889287708812)) (node (lf 2441260) (lf 9445746396616225063072) (lf 3318163) (lf 2441260)) (node (lf 1107986675349635222) (lf 130307497500845) (lf 117659019165736) (lf 1107986675349635222))) (node (node (lf 6493974569610265067656) (lf 7449731143) (lf 1711436586065690684) (lf 6493974569610265067656)) (node (lf 794657) (lf 16846151899) (lf 3326251) (lf 794657)) (node (lf 15906218125) (lf 61029808136231) (lf 3457383) (lf 15906218125)) (node (lf 68723570810925) (lf 62129856946257) (lf 138552827412566) (lf 68723570810925)))) (node (node (node (lf 4630683653) (lf 13691822212) (lf 1007667) (lf 4630683653)) (node (lf 5838659603) (lf 7584096337) (lf 3187075) (lf 5838659603)) (node (lf 125906229469349) (lf 6510338127) (lf 3293509) (lf 125906229469349)) (node (lf 132503030833297) (lf 132506789404841) (lf 3449251) (lf 132503030833297))) (node (node (lf 11208302727) (lf 180324605132808) (lf 16712130791) (lf 11208302727)) (node (lf 153933775552520) (lf 6107619411) (lf 3227925) (lf 153933775552520)) (node (lf 1384489) (lf 1585320401323032608) (lf 3178833) (lf 1384489)) (node (lf 101716973625493) (lf 68726792429613) (lf 3473791) (lf 101716973625493))) (node (node (lf 92918464454791) (lf 14027432133) (lf 1153058410315055288) (lf 92918464454791)) (node (lf 14966595735) (lf 9076798002144061472918) (lf 3326247) (lf 14966595735)) (node (lf 1417261) (lf 1876069) (lf 3473761) (lf 1417261)) (node (lf 16711622837) (lf 1957999) (lf 1474612) (lf 16711622837))) (node (node (lf 7674638256168252850312) (lf 100949364644900102929432590) (lf 1153060609606910140) (lf 7674638256168252850312)) (node (lf 15100813457) (lf 68725987057755) (lf 3391797) (lf 15100813457)) (node (lf 16040452263) (lf 1612349146650951718) (lf 3342701) (lf 16040452263)) (node (lf 16980091067) (lf 1657386792662171696) (lf 136354743648356) (lf 16980091067)))) (node (node (node (lf 13221568645) (lf 5839052807) (lf 1666398938913718322) (lf 13221568645)) (node (lf 14429642899) (lf 101553901350691461298487312) (lf 3260675) (lf 14429642899)) (node (lf 810742502202318980) (lf 15101321435) (lf 3408201) (lf 810742502202318980)) (node (lf 168228769128466) (lf 136904835899561) (lf 3187075) (lf 168228769128466))) (node (node (lf 11208417415) (lf 181425459019852) (lf 2023655) (lf 11208417415)) (node (lf 1794203) (lf 119861130453138) (lf 3326231) (lf 1794203)) (node (lf 1333091880732508196) (lf 123709890961569) (lf 3424599) (lf 1333091880732508196)) (node (lf 846776247694688404) (lf 13429788191944442740780) (lf 1179664) (lf 846776247694688404))) (node (node (lf 9731940485) (lf 15906480325) (lf 8389615707) (lf 9731940485)) (node (lf 87971266216078) (lf 16644776150) (lf 3457321) (lf 87971266216078)) (node (lf 4094009381) (lf 1603336999258325028) (lf 3375461) (lf 4094009381)) (node (lf 16845873339) (lf 7449927759) (lf 1867876) (lf 16845873339))) (node (node (lf 10134659219) (lf 16040714439) (lf 1007727) (lf 10134659219)) (node (lf 24741763391493) (lf 139103322218715) (lf 3522869) (lf 24741763391493)) (node (lf 3288702993) (lf 127008828350631) (lf 3342703) (lf 3288702993)) (node (lf 16980091053) (lf 141303419363565) (lf 16980091053) (lf 16980091053))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb122fec21d0589 0x7422ffc2230626 0x15520e4c1c9084e 0xccc0e8c4c50b2e) (w 0x180e0d081cc8c03 0xb2a2b0c5a70ac1 0x2dc26084af0a76 0x181e2d8853a8c0b)) (q (w 0x87411b82cb0a3a 0x182e2d385a48c13 0xccc23685538aa6 0xa1dac3b505f2) (w 0xe12306c0470096 0x912307c4270862 0xb1a308c325063e 0x16c42d74613883a))) (q (q (w 0xb4421282d68c2b 0x179c1e085de85a3 0x108423a42d78bc6 0x18661a983708c2f) (w 0x186e25485950895 0x169c283461d8aaa 0x14ae2d0852a8c3f 0x16bc310c5b10aa1)) (q (w 0x107a312c3350c47 0x13e22c5c4af0b16 0x161c2a044f98b2e 0x188429d45418ade) (w 0x13d2313c2c50c43 0x156c2ac4629895e 0xcd4315c50d0ab3 0x18be22e84828c5b)))) (q (q (q (w 0xb14318c4150905 0x129c2c9844a8c67 0x18b6316820a8c6b 0x6ea30dc61b0a11) (w 0x18d427b4637884e 0x18e61e0847c8c6b 0x14c230ec61d0669 0x53c11f84ed0a9e)) (q (w 0x18f60d181ba8c77 0x9c613882750c65 0x9d60a784a509dd 0x13be27b85a70b25) (w 0x11e231fc41b06bd 0x163c25d464183fa 0x12fe25284be8977 0x11f2321c5a709ed))) (q (q (w 0x6ea322c30b078e 0x4ac0e4464783fa 0x191e0d086468c93 0x15a2325c3a908f9) (w 0x118c179464d8b62 0x194618182448c9f 0x73a276c4ed029d 0x13e42d446538882)) (q (w 0x165c2d444f9835e 0x195e22e84708cab 0x177a32cc45d08dd 0x187c2d2465b86ca) (w 0x13dc2d384da8c3f 0x6140d6813f0cbb 0x165c284465f820a 0x119c21a466189ba))))) (q (q (q (q (w 0x199618a82c48cc7 0xf8411f852b0af1 0x14fe2cb853e8a57 0x1482333c2c50b6a) (w 0x19ae2aa86698b2e 0x19be19a866d8472 0xc274858f0935 0xd9c0b583d48ce3)) (q (w 0x165c26e467386c6 0x11c233bc5830ceb 0x19e619b85538aa6 0xbca33dc1a10379) (w 0x55233ec0bf0606 0x19420fbc1f703fe 0x9c13246518616 0x4141af426587a2))) (q (q (w 0x128e25284a28cff 0x2a252c1a30109 0x69421a4681811e 0x150e2ad85428d07) (w 0x4fa31ec08f0c79 0x6940aa4685820a 0x1a2604886468d0f 0x10d2345c45d08d9)) (q (w 0xf440aa468d88c6 0x11e42318465048a 0xf4632881f708fa 0xcd2347c2dd08a5) (w 0x189c1994691852e 0x1a4e14b83368c4f 0x154c199469581de 0x1a5e07980768aa7)))) (q (q (q (w 0x7ac105861f08dd 0x13840c281428d33 0xa5c11c85250956 0xecc23744ab80aa) (w 0x82a34ec1eb0d37 0x1492207c40f02f6 0x1a7e27085258ab6 0x41432d46a18472)) (q (w 0x129c27b81ad01f6 0x1a6410583a90a0e 0x12b426546a383d6 0x1a9602a82388997) (w 0xff2353c095016d 0xa7419a46a9852e 0x1a863508140853b 0xa355c43708a9))) (q (q (w 0x502356c49d0936 0x2e2357c0550246 0x3bc05c46018c02 0x38a358c0550986) (w 0xcac16e46b3817a 0xa412b82168d6b 0x1ae61b2840b0d6f 0x914331c2bb0cc5)) (q (w 0x1aee1e283c302aa 0x8da35cc6b906c5 0x9d42bf46bd80aa 0xa241d4840a8aff) (w 0x1b06128846c8d7f 0x732361c0250d01 0x1b1609886878d0e 0x6840dc46c7878a)))))) (q (q (q (q (q (w 0x138e25684e28d93 0x154365c2970471 0x12b625684fe8d9b 0x19ea27fc671029d) (w 0x13a40a7467183ae 0x14b6296823e8d9f 0x1b460fc81f302a9 0x155c2c2c5870b09)) (q (w 0x13dc2d384c28da7 0x147e2b0851e8dab 0x6ea36bc5250469 0x161c29146d982ce) (w 0x2e436dc4c70a47 0x1b7e0eb86c88dbb 0x1b2e02a86dd0d95 0xd9236ec1d70c05))) (q (q (w 0x125400146e1879a 0x1b0c0dd4495892e 0x6840eb86d10dbe 0x161c26f44978262) (w 0x1162361c4c709bf 0x25416546df85ba 0x1b9605f82448dc7 0x1b9e28485970989)) (q (w 0x189a374c2190955 0x15fc1f04627862a 0x2e2375c4830aff 0xf42376c08b009a) (w 0x4c419582dd0452 0xf461be843708a6 0x1732350c1050d41 0x48c10c812f0956)))) (q (q (q (w 0xf4424285e30957 0x13362cf84cc87a3 0x2da373c6e7016d 0x10c24b46ef80aa) (w 0x196e07d865a892f 0x1314378c08b0171 0x126c25480030c1a 0x13a419a849d0aaa)) (q (w 0x5f4375814f04d6 0x3bc1b684830d46 0x5ec35f449b88ba 0x168c105833508de) (w 0x126a24ec5050aa2 0xb2c20e82b90132 0x12bc29d85af058a 0x7ac22e8315093a))) (q (q (w 0x173425585e301de 0xe041be8219025e 0x179c24b85d706fe 0x1a842ef449b87a2) (w 0x86420586b90512 0x12ae0828140893b 0x177c36381c30d75 0x136c05b80950956)) (q (w 0x11bc2d284a70986 0x15409184370752 0x12be098845d03d6 0x1374255865b0279) (w 0x5ec10585090952 0x3bc0f584af093a 0x48c02a86e90bc6 0x175c1bf838106fa))))) (q (q (q (q (w 0x8a41e885e7092e 0x173209ec49b0bb6 0x4f609e837f825e 0x16940d7841708e1) (w 0xcd21c0c4a709ee 0x2da1e8c2cb0c42 0x65c03a44978db6 0x127602a84aa8937)) (q (w 0x189a253c3150b9d 0x212254c2f7056e 0x18ac19b44af8176 0x13762d884d8898b) (w 0x7860f181e10869 0x8020f1c2970bc5 0x60c10541dd83ba 0x13a60eb84548403))) (q (q (w 0x39c07182810dc9 0x1a7c11b44f78c22 0xea41fb453b8286 0x1696271813e8aab) (w 0x6c42e7c41b06b9 0x50c36180b88c1b 0x1540a1462180aa 0xb2420c83708c4f)) (q (w 0x196e1ec84828c57 0xe22350c48b08a9 0x1a8e21b839106aa 0x1ae623786550ac5) (w 0x53c08784cd09c9 0xaec18e82ce821f 0x28415e82d4899b 0x10c0e746bb8882)))) (q (q (q (w 0x9fc1f440438082 0x147e28f82368d7f 0xe12363c3df0c75 0x165c2c146db86aa) (w 0x1bce21981cc8dd3 0xdc237ac58107f5 0xf641fb46f787b2 0x158e2cb85628df3)) (q (w 0x15ba2d7c6290b5d 0xc8c1a6456f8b0e 0xa84190834c8c53 0xc7418083488df7) (w 0x137626e85688dfb 0xe322b4c3ab08dd 0x159237fc3d70432 0xe4422c45658b0e))) (q (q (w 0x1ba42904587886e 0x1ba609881ca8a43 0x11c42cac6550b29 0x1c0622e8655888a) (w 0x111416586070b21 0xc2423c4703843a 0x1c1e05e81e48e0b 0x6e00d801d0381)) (q (w 0x1782384c3c108ed 0xe22385c5e307b2 0x128c001470d8072 0xe3c21e83888947) (w 0x14c11d470f86aa 0x1c4e10e83768e23 0x6f238ac06701cd 0x148411c4717823a))))))) (q (q (q (q (q (q (w 0x148614d83d907f6 0x1ba238cc35306e5 0x10fc30146e9887e 0x1c762c884448e37) (w 0x72236cc6d90379 0x60c2e3471f8246 0x77c21a4721830a 0x143e288850e8e47)) (q (w 0xdd2392c02101a9 0x72a393c21d06a6 0x165c2b6403f807e 0x165e1aa83828adb) (w 0x13a236ec43b0db9 0x10fc36244e98876 0x13de07a84f68d8b 0xa138c31b04e1))) (q (q (w 0x126400144a18942 0xe24f80028933 0x53a24fc4e5029d 0x13ac0a744e589ce) (w 0x67e279819e829f 0x8fa273c529047d 0x14c411f44eb8a5e 0x8fe299823e89e7)) (q (w 0x107a13bc53504ed 0x16c413b441f8b1a 0x107e2d3841e84ef 0x1322259c55b0965) (w 0x144425a44c98ab6 0x127e2cf849e896b 0x1262273c59f09cd 0x168427244998b42)))) (q (q (q (w 0x12de2c784b689cb 0x134a267c58f099d 0x163c28a44d38b1e 0x67e2c7819e8a23) (w 0x53a001c57d0005 0x15f4275414f8afa 0x12c62a784b089d7 0x146a28ac54f0a2d)) (q (w 0x153c29c45178a9e 0x14a62a7854a8a37 0x13ca250c54f0941 0x140c26b44f38a9e) (w 0x140e36281c889af 0x82a297c1050c19 0x67427f45318c36 0x6cc0d781030a67))) (q (q (w 0x1b6400e81208207 0x173c0d64535837a 0x16a425685630a73 0x4141d5846f0b5a) (w 0x153e21f83888a97 0x13bc0d7455b825e 0x87c35644ef888e 0x15f616382cb0572)) (q (w 0xff22c6c1150379 0x15941ae458f8cee 0x152c0d6841309f6 0x152c20b83ab020a) (w 0x152e01281b889f7 0x82c28585850d51 0x8ea2cfc1850756 0x49427f45a1852e))))) (q (q (q (q (w 0x940b581208b4f 0x11e421681b90376 0xa5411f412188fa 0x11fc20f41b9851e) (w 0xb5621582d4851f 0xfec20fc4810669 0x127c28081f088ff 0x48c09f810103e3)) (q (w 0x11ac0d480a703a6 0x82c0d0844109c6 0x1674287818501de 0x176c2f285df089e) (w 0x127e0c2820a889f 0x118c19382bb0cf9 0xaf404f80848a03 0x27e04780bb0346))) (q (q (w 0x68e2ae858908fd 0x11fe04d80030979 0x12f62798575077d 0x39a2d8c4df0b31) (w 0xc25c45cf80ca 0x139c2a382fc8007 0x19de02a81448c1b 0xff233ec3530ded)) (q (w 0x173a354c14506b2 0x11742b445cf814a 0x117c13a81b88d8b 0xcd236cc46d066e) (w 0x6e411f83fb04e6 0xa5413a86d905ee 0x3bc10583fd03da 0x6142f385df0756)))) (q (q (q (w 0x1564305859d0a1e 0x164c2cc85850b36 0x6e62f2844f089a 0x6fa14ac0870171) (w 0xbc0a0444f8342 0x138c2658047016e 0x14de27385368db3 0x8fa37bc15d0779)) (q (w 0x167436c809b097e 0x12fc0ac863a897f 0xa4405c80b700f6 0x11342ce84cb00aa) (w 0x1b3a25fc31104d2 0x12fc199419f833e 0x166c2ac80ef066e 0x404644bf889a))) (q (q (w 0xc04640018136 0x26e07d844e8007 0xdd236cc0ef0665 0x15942cc47298062) (w 0x15961a9844b06ba 0x9ce136827306e1 0x1672394c02f0e51 0x112c05b872b8996)) (q (w 0x93c12983608e5b 0x11fc018823886c3 0x41c05b80b900f6 0xcb619680ef0276) (w 0x164c2b083610c75 0xb9418b832d089a 0x14942ce84cb097e 0xcb60be844d0b36)))))) (q (q (q (q (q (w 0x1bdc1b0c2750aed 0x1cbe145863a8def 0x1ec0a784b90119 0x4ec08380b70172) (w 0x5f42ce84cb0352 0x1baa046c44d01de 0x1bdc1ae85650826 0x164430a85930ac2)) (q (w 0x1bdc1ae413b889a 0x4ec13584830826 0x164430a85930ac2 0xcd4046824b089a) (w 0x156425f81b9065a 0x5f4077844d0b36 0x4ee129835a811b 0x120a0a7c3530e51))) (q (q (w 0x6e618b833504d6 0xcb61db815b08dd 0x3bc25cc1b90c75 0x166c2ac82f705f2) (w 0x117419685910c2a 0xcb622685930c16 0x2a398c07b0005 0xcb404647338052)) (q (w 0x502046c5df097e 0x12c0a2432d802a 0xbc39844bf820e 0x1cc60a180b70172) (w 0x16c622685b10289 0x1cd605c86c30289 0x8ec39bc5250b35 0x1543984739889a)))) (q (q (q (w 0x167426584e3097e 0x6e2398c1a90896 0x234398473b8826 0x514043809a8e63) (w 0xa2c19a409b8172 0x1cfe05381d28e7b 0x26e26584e30135 0x74a398c0ef0e61)) (q (w 0x57c08747418246 0x74c0258123027e 0x11040d080a70136 0x11340f3859d09c6) (w 0x2340d480ef0a62 0x15d41dd408d8e62 0xc423f409b89e6 0x23604685da821f))) (q (q (w 0x18ea2bac17d09d9 0x4c41c2473183da 0x19ac11d474387ca 0x2342f2466b866a) (w 0x19b63368336811b 0x120a3a2c211046d 0x17c03a474787ae 0x1d2e05386dc8e93)) (q (w 0x2323a6c20d046d 0x11742a9408d8e96 0xc5c18884f28e97 0xc5c188852c8e9f) (w 0x1b0e36180b68ea3 0x74605c81d10669 0x1d4e16c842f0711 0x11b23aac19100e9))))) (q (q (q (q (w 0x187c105445f88be 0x1d5e0fe81be8c3f 0xcca2a5c54b0375 0x4e41fb47598ab2) (w 0x120a09cc35d0e32 0x1d23adc3330c46 0x176a3aec19100ce 0xf6409c408d811a)) (q (w 0x9e41f4413986a6 0x8d4024822684f3 0x9cc19a42278476 0x1d7e022814684e7) (w 0x9cc135826706e1 0x5fe0bf820a84e7 0x166a3b0c1eb08dd 0xa6419a47638ab2))) (q (q (w 0x2540e440ed81da 0x1d9e18f80e28ecb 0x11d222bc48708ad 0x87429047698782) (w 0x1c3601b870c8a43 0x115230ec2970c39 0xe123b5c437072a 0xd9209ec383027a)) (q (w 0xe6c22a476d86aa 0xe441aa83628edf 0x19c0b8806e8ee3 0x1dd609986a28ee7) (w 0x68421d803f0db9 0x1dbe242876e807f 0x10dc1c883550279 0x10dc1c884548eef)))) (q (q (q (w 0x25c04c84a28ef3 0x14b411f857d0ef7 0x9c613882768efb 0x185430383dd0436) (w 0x15062a0837084ef 0x185c3b7477f8596 0x14429046178782 0x181c326862a8a43)) (q (w 0x1e060b881348c57 0x1c5a3c1c51d0471 0xd4c1ae47858122 0x1a0604886808f0f) (w 0x35e06b80db019d 0x13ea06dc3550869 0x5e407344fb83d6 0x112439b82368f13))) (q (q (w 0x9ee13d80e68e6f 0x114a3c5c16b023d 0xe54229478d886e 0xe443c6478f886e) (w 0xb3c02082d28f1b 0x1e461838348859f 0x10e416d848b08a5 0x1e4e1e0836488a7)) (q (w 0xd923cac0f50691 0xc941a34797836a 0x1e6e03180d28f33 0xd1a34dc1ed0d35) (w 0xbca3cec30701ea 0x6141fd42f38602 0xaac03180788f3f 0x1e8615d82d280f3)))))))) (q (q (q (q (q (q (q (w 0x1e2e1b3878b06c5 0x74a3d1c12f0291 0x121422a47a58882 0x4a23d4c3950f4f) (w 0x5a408f47ab89a6 0x1ebe0b983e88f5b 0x7dc1f2818f0811 0x10fc0e5418f88fa)) (q (w 0x94c172823e8f63 0x1a0e21f86828f67 0x59c3dac029023d 0x11d4214836506c6) (w 0x59e24283c10c72 0x156a3dbc12706e9 0x14cc0d747b986aa 0x8a414282d88a67))) (q (q (w 0x64c0a3406b80d6 0xda2088c0590222 0xe4c3dc4285879e 0x17612a805c879f) (w 0x19b212ac1a10395 0xbd438047b9852e 0x112439580b88f77 0x1b6e09886da8e57)) (q (w 0x1b82318c631058d 0x94411a46e18236 0x1efe12f82168f7b 0x1f0622e83150905) (w 0x8ba3e1c299066d 0x156c3e2c38504fe 0x10ec0ec84588f8f 0x192e0f3864a8f93)))) (q (q (q (w 0x5be131816f07a5 0x6b23e5c2dd0f91 0x92c17e46358c6a 0x1b6618a86d88f9b) (w 0x6e413384150cc9 0x1b6e21f86da8f9f 0x18c23e8c1a50e0d 0x25421882cb0dfe)) (q (w 0xc5421f81c90396 0x18a615686288dff 0xc2c3e9c029042d 0x10a423e836506c6) (w 0x75c01f47098e12 0x4f621b813c807f 0x185a06dc43701b5 0x10f40354617890a))) (q (q (w 0x9de18d827680d7 0xe2a0c7c397031d 0x59a1c3c3870846 0xa3413b41678736) (w 0xe2e1a9867e84ef 0x5be23e816f01a9 0x502211c10b0361 0x115233fc125008e)) (q (w 0x19023eac43b03b2 0x1c22181c4630606 0x11f2320c4850782 0x9743e9470984be) (w 0xb223ebc3650fa7 0x1f6610e82b9012e 0xd223edc3a10fa9 0x8741b847dd85be))))) (q (q (q (q (w 0x9e23f0c3530fbf 0x25c163427982e6 0x11143b183368fc7 0x1f9e10e82c88fcb) (w 0x106410783ad06b5 0xa9c183834a8fd3 0x1fb62b0852e8fd7 0x5fa3f7c6250cb5)) (q (w 0xc64241417f81d6 0x3dc07047f188c2 0xc6418d863a81c3 0x112436b859a8fe7) (w 0xaa415182448daf 0xcd412583328feb 0x1fe61cf87c88fef 0x1fee2f384850bc5))) (q (q (w 0x15223fec4850fb5 0x15ea275c7cd09d6 0x9bc10f83e10d5a 0x73a2a4c5fd0cca) (w 0xe4c1c247cd8c1e 0x102a3ffc355025e 0x9441de43eb87d6 0x4141a9838b06ba)) (q (w 0x1b3c2698126877b 0x134e14b83fa8817 0x6c2384c25d0e11 0x10b423a4801820a) (w 0xd6e28f835a9007 0x147e273854705f5 0xf74241826907e9 0x16642c285910c2a)))) (q (q (q (w 0xc6c10d82c48a8f 0x201e0ea86c8900b 0xc3e189830f0a59 0x1ffa404c1230719) (w 0xe411747ff887e 0x202e08281448073 0x134a2d2c5a50b39 0x132c05a480d87b2)) (q (w 0x18ea407c4470b3a 0x87411a48118766 0x197632e81ac9027 0x1b8e0e982190dc5) (w 0x85a40ac43f071a 0x1ed41b14817804e 0xb6c11747b586ca 0x206e02081c89033))) (q (q (w 0x169a40ec1e904e9 0x2540e9481f833a 0x164430387e69043 0x3bc2984823889a) (w 0x209e0d5820a904b 0x6ca414c1810c75 0x87433e482b81f6 0x17f420c87de8cfb)) (q (w 0x15a410183f6905b 0x15ac326860b0b02 0x20be22e83d90756 0x20c61d783ad0c75) (w 0x1f7a333c6670cb5 0x199c2da84190ada 0x15b610e83d90cb6 0x512333c1050359)))))) (q (q (q (q (q (w 0x8c23efc20b0cc2 0xb440738833807a 0xc5c1ef8482906b 0xadc18c82c4906f) (w 0xd841dd4839843a 0x4040be814486c3 0x14de29b829e9077 0xa4411d824f066d)) (q (w 0x1bac230863a907b 0x83c09d8336907f 0x1264278413b8522 0x62e0c5804d0092) (w 0x13c613483dd07f5 0x18ea420c0550475 0x6141fe4843862e 0x211e020822e908b))) (q (q (w 0x1342424c45d0cb5 0x92c1fa44e589ca 0x164c30583b108da 0xdda425c5990b0a) (w 0x213e0e4884d8246 0xf6432d841306e5 0x214e00f821690a3 0x162a257c1a7095d)) (q (w 0x9bc31742e985d2 0xedc237426d84da 0x162e094814084df 0x120a027c04f0289) (w 0x2d242ac47b08b6 0x87c251485780aa 0x4240d94859847e 0x8140d9485b83d2)))) (q (q (q (w 0x9be0f6826e90bb 0x21423d5c7ab0d9d 0x4cc1c4471f8e3e 0xcb6007832c90a3) (w 0x3e00780150289 0x6ca42fc4d10b15 0x512430c0fd03d2 0x843d6486382ba)) (q (w 0xd541c783628f5b 0x219e125823490cb 0xd92434c0a30391 0x21ae1ce8113078a) (w 0x1eda128c25107e9 0x105c0d6486d8e52 0x21c60f484ec90df 0xf4a439c86f08e1))) (q (q (w 0x35423d806100c6 0x21d60f4863a87a7 0x3640fb818d00dd 0x21de02f80cf01aa) (w 0x34403080bd02a9 0x201a43cc1f701aa 0x4b44344807822e 0x21f6051800a90f7)) (q (w 0x5840d6487f813a 0x117434e84ec9103 0x1224150834a9107 0x1ace35981548543) (w 0x1afa442c43103a5 0x1e262ad83850f12 0x1f161cc87c50711 0x1282443c6bf0709))))) (q (q (q (q (w 0x122c3ed48898132 0x1c1624387048fb7 0xe12355c3990d55 0x3c43e1488b87ca) (w 0x223619282a08f87 0x85a447c3cd02a9 0x1efc1b2425d84ba 0x143c2c4489186ce)) (q (w 0x1a861d086a09127 0xd9c1b280270f7d 0x20461d888108f7f 0x225618083070489) (w 0x1e5244bc2170ce5 0x42c29948998612 0x72244dc1b310b6 0x88c3bf489d825e))) (q (q (w 0x10c40e5489f8636 0x228e05d800a9143 0x1e0a3e2c12f0f89 0x1e0e1ec821d0c56) (w 0x1502452c39f08b1 0x15b410e85fd0826 0xa9e15382168827 0x1f122a0c12f03a5)) (q (w 0x76435547c58876 0x20be417867c8d57 0x6bc0d881e90219 0x6360c68154821b) (w 0x10fc2a041938326 0x229e16f88988a83 0x10c40d2888b02a9 0xa72454c43f03a6)))) (q (q (q (w 0x76444e429d81e2 0x104e1ec8412913b 0x13da455c20907f9 0x1b4c19a48ad8082) (w 0x1d1c09e46d387ea 0xb1c04a871e915f 0x22c6303864d0c2a 0xfa411781770d45)) (q (w 0x134e2c284d29167 0x192e0d9864b0a5d 0x74c098870702a9 0x1b540d948b5887e) (w 0x22de1e481548dab 0x10a4232874308fa 0x211c45448b988f2 0x3d4098888d070e))) (q (q (w 0x10fc3e648bb83ee 0x10260b884088f9b 0x10223e8c7d102a9 0x594208440982ee) (w 0xd543eb8770917b 0x22f41b247d78736 0x5941b248bd8f6a 0x10ec34748bf8f6a)) (q (w 0x1b1e36384828d1f 0x10a4232874302a9 0x7fc1f288ba9183 0xe6c32048bb83ee) (w 0xc2445d88b88c83 0x1db61c7876c9177 0x22be214845b115d 0x223a461c4a110e1))))))) (q (q (q (q (q (q (w 0xf343e8488f88ca 0xc2c23a43cd88f6 0x93425e430b8796 0x12f602380b688eb) (w 0x746077805503a1 0x11f2365c0ef0d95 0x1f460fb8479111e 0x22ca23ac4750f3d)) (q (w 0x223e1f386a3115a 0x1b6a456c13103a5 0x11e40fb8131111e 0x223e1c883090616) (w 0x74c1f380a31165 0xe4421b81310db6 0x9dc1ee86f49167 0xc243e846f5851a))) (q (q (w 0x231421688b2918b 0x3f40d6488f911e 0x1e663cc83e89167 0xafa463c43f1159) (w 0x794041c08305e2 0x1d0a0f2c1a50d06 0x57437b42f1887e 0x10f621e87528def)) (q (w 0xf323a1c1fd0c79 0x3cc43b43cd83ee 0x1ea621b87a88ea7 0x1d6243bc0430ee9) (w 0xc240904759861a 0x22da090c1d703fa 0x7dc23c847d08ca 0x3ac02880b8916f)))) (q (q (q (w 0x4bc21f87889193 0x108421681d28f13 0x23360b183f69197 0x74a359c7150d65) (w 0x19c07247158266 0x234607a834a919f 0x64a469c2a30695 0x52e0e5814b034a)) (q (w 0x86404a88850711 0x10fc3038665058e 0x10a423c4193862a 0x11dc1e488b4910b) (w 0x11de34785e48793 0x1fdc24181b90a55 0x1a3e20a855d0b76 0x11de19582c108ed))) (q (q (w 0x18540d884170dd5 0x130c260817d0c86 0x41405c828b0e6a 0x174c2fb805503a2) (w 0xc5423b84850bb2 0x11de1f6836d01de 0xb0421f88bb0bb9 0x121424485f48bb3)) (q (w 0x1bda23bc4770bb2 0x148c2ae852f107a 0x131c26586430ac2 0x14be05c87350986) (w 0x41432185610c95 0x11dc1ca85e48c97 0x1bde04c82c688ef 0x21723f6c6430fd9))))) (q (q (q (q (w 0x1cd40a284db0c86 0x178c0c2810500aa 0x11dc2e685d70bbe 0x1cd6015812888ef) (w 0x1fc40e887f70e5d 0x15742608615062a 0x3bc02a80b90996 0x2e4261864310c2)) (q (w 0x1ddc1eb80ef00aa 0xf043eb816683a3 0x1d3610c874c8faf 0x21762ee8487111d) (w 0x11dc16081d10fae 0x11de151834683a3 0x175c2e681d10bc9 0x41402a852e83a3))) (q (q (w 0x1f5e02a872a8a5f 0xadc332486183a2 0x13414582330efa 0x156405c87f7066a) (w 0x16442cd84cb0c0e 0x218425384490b3a 0x215a253c1d10582 0x1f3c19a4861812a)) (q (w 0x129e07784a68f9f 0x1282447c7d70b99 0x74245dc4ed009a 0xea43f6488f911e) (w 0x7fc3e8847d0bbe 0x177428181510612 0x1f4622181db0b26 0x177c0e7842d0799)))) (q (q (q (w 0x5140a181050246 0x178c0a881850612 0x10fc2ee84890a06 0x167427184a70fa2) (w 0x25444780af0892 0x175c0e8844303b6 0xf3637481f6815f 0x167426580af10ad)) (q (w 0x1c2057c1d10892 0x36605f80d90fea 0x2bc2e641d1819e 0xc9403480e6815f) (w 0xbfc1828244894f 0x1ba640585de860b 0x1f2a3e8c2df069d 0x1f2e16085e50732))) (q (q (w 0x156a348c5590d21 0x1f161cc87c50082 0x51a3e5c7cb015d 0x121c35547ed8f5e) (w 0x4bc21f87c690af 0x223e42b85e48f8f 0x1f2a46ac29307e9 0x21d23e5c0af111e)) (q (w 0x105415b81af0372 0xc540c987f7083a 0x164430a859d095a 0x3bc224859b0ab2) (w 0x1d7a43ac5d70bba 0x1d7e10580b902f6 0x13b243ac12f10e9 0x20ac3af41818302)))))) (q (q (q (q (q (w 0x2bc43a87ca8ebf 0xe1c30786e29057 0x64c20a848307ae 0x1854303843f062a) (w 0x4bc46584788327 0x9fc3f646e38612 0x183c0d8855b01f6 0x183e097819b0862)) (q (w 0x2643af81e91175 0x132c05980b9012e 0x11242ce84ad0a1e 0x1043e3475f825e) (w 0xb0437188850ab6 0xc7c3ee46e38612 0x101413c47ed848a 0x8640a3834b070e))) (q (q (w 0x184c1648045061a 0x3ec410841d016a 0x79c0d781b30336 0x10fc09783090dc6) (w 0x183c38687c684f3 0x12b42a0843f0862 0x101616084490b3a 0x34c0a380bd0319)) (q (w 0x4443a9805f004a 0xc2409785bf0016 0x7da088c09d0146 0x51c10c838702e6) (w 0x6cc20e80fb0592 0x11408881e7035e 0x181c2028095016a 0x12b409784cb0b22)))) (q (q (q (w 0x9e424484490b3a 0x181c3af80e901d6 0x167425684cb0b22 0x2bc3e585d70892) (w 0xf1c3f641119056 0x3d41828489031e 0x8d4107830e828f 0x264161804d0d5a)) (q (w 0x187405980b9012e 0x177c2f180ef052e 0x14942ce84cb0bba 0x1c20c6c4450b36) (w 0x2fc3fa834701ba 0x24c02c805f01a6 0x69c0d781e707a6 0x24e07a819b085a))) (q (q (w 0x36602f80f501b1 0x36406981e70a65 0x114026804900be 0x28c04e80b50016) (w 0x16fc0498541012a 0xb7c42d88c901ea 0xc241c983970bbe 0x132c25684430582)) (q (w 0x1f2c05784450b3a 0x34e0c0820a8127 0xe5c0c680930bad 0x1f2c08880af0726) (w 0x8fc1d688d48127 0x84431f40af8fe2 0x14b206ec10b0846 0xb1c2be82b70fd2))))) (q (q (q (q (w 0x34e43880d28217 0x10c43d841118942 0x18c410c83d7071a 0x10fc30386150596) (w 0x63644386a28303 0x7a40d981590415 0x1f1c0208788831f 0x9e61c98355079e)) (q (w 0x10b422d87471029 0xc3e30386150852 0x1ffc10c83d70c65 0x41429c43d3879e) (w 0x1540c18144880b 0x10b609888b68847 0x22c05880470221 0x35c46340478112))) (q (q (w 0x1f4412c825b1006 0x914185816f03ee 0xc34192831f061e 0x4bc07a82c1114e) (w 0x5bc446814682df 0x1f720a3c0f50582 0x14c40558181061a 0x5140a181ab0246)) (q (w 0x16441608185008e 0x11242ce84e30a1e 0xf320b7c5e501ea 0x1fb41e386451006) (w 0x17340b785e3111a 0x164407a814703b6 0x17942ee84490612 0x51e04980870582)))) (q (q (q (w 0x166a0b7c12f0325 0x6ae07783150d22 0x11c0698889016d 0x22404585050982) (w 0x181c21686fe84b7 0xe5c0b7430b8c2a 0x5bc0ed830a82df 0x15642f1833305ea)) (q (w 0x3bc2c8859b0356 0x51c18a85e50892 0x2640558110828f 0x21620b7c0890116) (w 0x6ae11d8239041e 0x2da088c0490221 0x224045811102de 0x11242ce84cb0a1e))) (q (q (w 0x12410f86048223 0x44405881aa8477 0xd1c13c82890bbe 0x22c160830d0632) (w 0x3d42cd85250112 0x178c224859104ee 0xf4c08585de8223 0xb0416f82770222)) (q (w 0x181c2c985610116 0x143c0b785910c2a 0x178c2f284490b3a 0xfda085c0930612) (w 0x12043f9879f049a 0x50c07e81230302 0x17340c28047028a 0x16140b7810b03b6))))))))) (q (q (q (q (q (q (q (q (w 0x16442cc850f09c6 0x17942f184490b3a 0x42e0a380930926 0x1772088c1050b15) (w 0x42e0a3810b0912 0x1df415b85490fe1 0x1fdc13cc3150516 0x181c30a8559066a)) (q (w 0x112407785910b36 0xc5424983ed0bca 0x22c0a3810b0656 0x217a085c0930112) (w 0x17c45141478932 0x175a185c0d101aa 0x26425e410b8216 0x8ee04c823a861f))) (q (q (w 0x5bc18a86910a19 0x1140a585be878f 0x13042a880b7053a 0x64c04a831501de) (w 0x4bc44e87fb0bba 0x11ac3ea81d910ae 0x52e0858399086e 0x14341e6c8270289)) (q (w 0x2dc26384c909be 0x11c22dc18507a7 0x1324265850d0d1e 0xb1c15b80ef0dde) (w 0xf1a023c607062a 0x9e419a43c78156 0xc542928559107a 0x51434f81aa8927)))) (q (q (q (w 0x177c1a581050512 0xc3418c885d01ea 0x177418484870582 0x4a432f41ab8b9a) (w 0x177c24c820509a2 0xb2c309885d043e 0x6ac1b682c107a6 0x17340c280550dea)) (q (w 0x181c04580890bc6 0x134433a81108357 0x217424c85090bbe 0xdb4160809902de) (w 0x1542f180890116 0x217437441118b9a 0x15408881ab09b2 0x178c2e681850582))) (q (q (w 0x96c1e380468223 0x17341b6811101de 0x7dc1e440478bc6 0x22bc09881c3038a) (w 0x12143d486150326 0x44618a810b072a 0x22e41f281e7081d 0xccc14482f5116e)) (q (w 0x4442828551066a 0xe542ec831501de 0x42c21b8047090a 0x11e2eb814b0126) (w 0x116a049c5750415 0x138c1e6410b80aa 0xb0c19a41118a1e 0x444293855d0d9a))))) (q (q (q (q (w 0xa5c07781850216 0x1d8c34a410b80aa 0x20c41fb414b888a 0xb1a0b7c2070902) (w 0x21e20c9c319056e 0x61431641ab81e6 0x6242de421f852e 0x194038425b830a)) (q (w 0x181c30981ae858f 0x2cc26184c10c86 0x109421981ca878f 0xf3620e86648793) (w 0x157c25686070cce 0x1374255440f8ace 0x1b5405c445b8e4e 0x125e24b8238897b))) (q (q (w 0x41e083821106bd 0x18e40b384290f2d 0xe6c1e087690c2e 0xd7e390867682cf) (w 0x552293c04b1075 0x87435e41918322 0x164c2b081388a67 0x16642c285910c9a)) (q (w 0x196c20a88b08273 0x15b420a84128a73 0x10560c285308827 0x1862025c04b0de1) (w 0x1f3a1edc3db0446 0x120a2a0c6150c0e 0xd541d2448387c2 0xea407d836906d6)))) (q (q (q (w 0x1c441fe8145041a 0x144a029c18700a6 0xf643f84369892a 0x8d40088212874b) (w 0x16c06a42358472 0x22c04484a280b7 0x1c7430a8538892b 0x96412b83628a73)) (q (w 0x1dec28c4259855e 0x152605181d2855f 0xb2a2b6c04d0e89 0x1f8a2bec099044a) (w 0x89431542b98572 0x61c02742258132 0x15260998548809f 0x1b2a2c5c3150825))) (q (q (w 0x13740a2410b8216 0xef22dec1850cfa 0x2dc0be84c30ac2 0x41c13c43bd87a6) (w 0x180a13cc6070c2a 0xcd42ae84cb0d4e 0x1cd40f484e487a7 0x4140a286850416)) (q (w 0x11a272c50f09c6 0x185441f45d98352 0x19bc2a8820f0436 0x183e18a83350cd6) (w 0xa5c0c286a90b41 0x16862c2852309be 0x11da2cbc3e30b2d 0x9ec1a34477864a)))))) (q (q (q (q (q (w 0x10c117427b864a 0xe240e783e3059a 0x109c3834043870a 0x224c1fc41cf8842) (w 0x184e17f879487f3 0x110c07a85010fb9 0x3dc3ee42ff85fe 0x18b602885be8c2f)) (q (w 0x5a61b281690f69 0x184a318c3230695 0xc8c44c4613863a 0xb5621082d48c67) (w 0x2a431cc0a10015 0x5f40f687de8c7f 0x21fc0e9465b81de 0x7bc459465f8342))) (q (q (w 0x19ae17b823e8ccb 0x2dc015802d06e9 0x3dc314402b829e 0x18a6245878e86eb) (w 0xbfa029c29b00a5 0x15dc1df42ff863e 0x185424943bf84ea 0x199c27a84fd0c0e)) (q (w 0xef404a81d30336 0x128c250857710e2 0x48c09280890116 0x154085845b0a5e) (w 0x3bc21d821d08d6 0xd9a1dec5e10bbe 0x54428144938722 0x199c083881e89fb)))) (q (q (q (w 0x136427a855f1076 0xa540dd44f586a6 0x79c26381a103ae 0x13ec2cf85a10bae) (w 0x9e214ac0ef00aa 0x162c1a984f5081e 0x181404b866f0522 0x3bc18a821d00aa)) (q (w 0x7ac1de85e684f3 0x25436e85d704f2 0xc542ef80550c0a 0x9e6077821d06da) (w 0x116a1dec3a10f91 0x177c36e85d704f2 0xc540778605012a 0xef42e6821d00aa))) (q (q (w 0xcac16e858b0bc6 0x15d427242798582 0xa2c37584f30b76 0x41414a865b0c1e) (w 0x154c17b83b500aa 0xc54077845d03d6 0x17840d480470bce 0xef61cc87c8852b)) (q (w 0x11641e9839503c5 0x3bc14a85d703ae 0x173402a83150876 0xcac16e85e1077a) (w 0x78e2ef82790582 0x1b442a5863d0015 0x75c01f81cb0262 0x80201fc43b0342))))) (q (q (q (q (w 0xc34317427981d6 0xab4203834b07ae 0xbd407a82790b7e 0x142c20286570752) (w 0x190c2b0860b0c2a 0x7ac26d84d909be 0x101214ac4fb0bc6 0x16b42d484ad0ac6)) (q (w 0xab420883a90ec2 0x5140bd81830b7e 0x7ac22e8105052a 0xe5424584fb0bc6) (w 0x11c2f384fb0bc6 0x177402a803f0bae 0x8fa14ac5df03c6 0x83c25183df1072))) (q (q (w 0xe2c08387d90fc2 0x13642b086070c9a 0x230a1c5c35309b6 0x181c33383bd8fb2) (w 0x159c2af881f095a 0xd4c1ad87870422 0x116c0928105043a 0x41c1de421180aa)) (q (w 0x19342b0854309ea 0xf5c3f0856b0ae2 0xab410883a9081a 0x5140bd81830b7e) (w 0x178c245838b1076 0x41422d81250b7a 0x1d720bdc35300aa 0x1b2406586d1055a)))) (q (q (q (w 0x3ec2f185bf0ce2 0x189c0a081850306 0x95409180f500aa 0x15cc271843b03ae) (w 0x10ec12a81230e4e 0x17840bd85d703ae 0x78c2ee85df052a 0x7641cc87a28197)) (q (w 0x60e24387d482f7 0x179c3ed882f0bc5 0x60e2f085dd0306 0x1240b7c16f016d) (w 0x1f9c3f4823f0946 0x157c2c085430fb2 0x18ac2b883190982 0x1c2c33e877f113e))) (q (q (w 0x340c183a10bc6 0x178410e8353012a 0x17340f185df10fa 0x22843e2400d8196) (w 0xb0421d800d025e 0x3606585cd03b2 0x128a0b7c31902dd 0x8fc0b7804d0092)) (q (w 0x150c3ec87e70fd2 0xc64260855f0b02 0x1dfc44f862b0ae2 0xd4c2f1870b0cfa) (w 0x10ec35085e1043a 0x2ba0b7c1d90bba 0x15b420984a30636 0x15bc29285810b6e))))))) (q (q (q (q (q (q (w 0x1c2c33e85710c9a 0x25c04c87db0bc6 0x22742f0821d02de 0x78c2ee85df001a) (w 0x732006c0cb0b9a 0x76421d80af813a 0x3406585cd034e 0x90412b83ea801b)) (q (w 0x5be0f586348197 0x4fa0c1c39b0f15 0x138c080878702ba 0x4062c985610b3a) (w 0x1db20c6c3910319 0xaa43ce41e38782 0x95612788668423 0x8d61d583f30469))) (q (q (w 0x196214ac2530a3d 0xd6e22285930c16 0xe2e1ec87650c55 0x6321dec2f708bd) (w 0x9041f4418d886e 0x624075820a87a7 0xadc18c86f687d7 0x22c04482fb0942)) (q (w 0x29c3d243f38a52 0x101e05386b2880b 0xe241c1817707d1 0x13bc20b865482ef) (w 0xb3e18e82ce881b 0x25c25084d50251 0x2e405b802f002a 0x61402a8627028a)))) (q (q (q (w 0x13c41ee862e802b 0xf7604484988253 0x21ca100c0f10401 0x512207c6430c16) (w 0xf0c1b1445b8d86 0xc9c3d0445f8736 0xa642628200864f 0xc4c14583d08403)) (q (w 0x9fc14182d087a3 0x12401780b68933 0x58c0ae85308947 0x33c0ee80d4898b) (w 0x1356124821283bb 0x124a18ec31d0f41 0x5640d9449386aa 0xc543a544e582b6))) (q (q (w 0xaae155875c89eb 0xb3427e86bf0f99 0x140e0c4852089fb 0xd2a28fc0f9069d) (w 0x48c1c545218f76 0xa04419437786ee 0x1be40ac87868717 0x20c0f0452f875e)) (q (w 0x150e14b83f48107 0xb622afc0bf01c9 0x1ab22b1c0a70882 0x18ea2b5c04d0092) (w 0xffc23c456d8bfe 0x3cc203447988f6 0xc5c1458330880f 0x29605280e688f7))))) (q (q (q (q (w 0x13fe1a9802b09fd 0x8e0118261042d 0x15021eec08b07b9 0xf5c4044541862a) (w 0x15be0c2879f0286 0x10cc10c884d0e7d 0x167e05382d305a2 0xb2c162841910d9)) (q (w 0x129220cc64d0c0e 0x12960d081bb038a 0x79438d81b51121 0xaf4215800706aa) (w 0x28411740818102 0xe140e9827f036b 0xd540d080090a9e 0x6dc3df41e5887e))) (q (q (w 0x794252807f0e36 0x20421a81e103be 0x2060d08355087e 0xd940b6808f037d) (w 0xd5409881550236 0x74a0dbc0810342 0x10fc0db81a100fe 0xd940b681be80ff)) (q (w 0x6d4463416d8236 0x9fc03f816d02aa 0x2040db854f070a 0x6841aa843f0012) (w 0x4743df87168013 0x55415f872280ff 0x1efc1e28243037e 0x1408e8365045e)))) (q (q (q (w 0x11e412e83628103 0xfa40fe83c11182 0xe14020822b118e 0x68421f81330a9e) (w 0x2400583550dc2 0x4743df8756836b 0x6d60d08355036a 0x164430a87c10bb9)) (q (w 0x6de2ed85e50892 0x6de0db81b50bcd 0x6fc1ea81f502a9 0xd943df821502da) (w 0x2c08e808106ce 0xe141c186db0266 0x240d08355087e 0x46c3df816c8103))) (q (q (w 0x74a0b6c1a106aa 0x10fc099854f0082 0x2400581a106aa 0xbb417583448083) (w 0xffc2008435048a 0xb7c1ea81df07c6 0x75c10a81bf036e 0x1fc1b383650f7e)) (q (w 0x10fc0aa8041023a 0x2041eb81a106aa 0x153a020c16d036a 0x4c41f388c7108e) (w 0x2040d083550082 0x1fe02a87368083 0x20621f822d10a1 0x9140fa83e307a9)))))) (q (q (q (q (q (w 0x1ccc10a81bf06ca 0x9e1aa800b004e 0x9c1b3811d0015 0x4c40b681550cc6) (w 0x68421f83890706 0xd5402080810012 0x222c23983d4804f 0xaec0aa84350262)) (q (w 0x8540df82450cc6 0x4741b383650f7e 0x68421f816d0016 0x8a41aa80810012) (w 0x1a32004c041004e 0x198433b40278576 0x68421f873e8083 0x127a0b6c00906fa))) (q (q (w 0x1a040df41b58dce 0x1dec15b82c8836f 0xa34289851909ce 0x1a9400c84d50526) (w 0x138c30385250cee 0x11342ce85910b36 0x176c10c818500fe 0xe441ab85cd0bca)) (q (w 0x5b60b680090726 0x38605f831f01c1 0x241c7816d0bc5 0x10fc456815482db) (w 0x90c1f441e18342 0x10fc2a441e588d2 0x8ae08d828483eb 0x976004838f0bc5)))) (q (q (q (w 0x10fc07d8741027d 0x7e40f0427f8342 0xa160df81f383e6 0x5e43a4427f84fe) (w 0x28c368800b02e6 0x3ec144838d037e 0x15bc07485bf0246 0x2dc02986270cee)) (q (w 0x132c27185250b0a 0x11142ce859b0b32 0x6841aa843f00aa 0x6140b6838f0722) (w 0x25400483930b9a 0x138c13f4173813a 0x6140b984450b3a 0xe4c12e81a10b9a))) (q (q (w 0x1c5434041738012 0x9760b981a1087e 0x11342ce84cb10c1 0x173402a880e84ff) (w 0x5cc043825d012a 0x22d20b9c0090726 0x6fc042811b0856 0x2160d081f30176)) (q (w 0x2c08dc1330cbd 0x214142843f023a 0x35c30b40858342 0x17242fa805f112a) (w 0x21fc0da80eb01de 0x1b441f3848d014e 0x6fc0e281e7071a 0x6841aa843f0cf6))))) (q (q (q (q (w 0x1541c785fb02da 0xe440b983930ba6 0x35e04280950012 0x21406b811d10fd) (w 0x24408d8680810b 0x1792042c43f010a 0x6da06bc0090722 0x46e005811d03fa)) (q (w 0x47604281a10152 0x28c0fe83090615 0x3a407785bf0bba 0x178c2ed801500a6) (w 0x138c265827f010e 0x16142cd85250b3a 0x14e2e6844d0b32 0xe441c7836d023a))) (q (q (w 0x35c04280090726 0x4740508052823b 0xe4c1c8838f06da 0x14e06b80850012) (w 0x231c18487990719 0x189c2ee82890246 0x61407480ef0ade 0x178c2ed801500aa)) (q (w 0x68416f843f06da 0x16142ce84e30996 0x562e6844d0b32 0x9140fd87090455) (w 0x119419e832103c2 0x1aec21a82d905c2 0x14c00a8027057a 0xe441c9816d01ae)))) (q (q (q (w 0x6840428009071e 0x74a00ac43f06aa 0x14c21f81a106f6 0x1c840a140098012) (w 0x4cc08d405380aa 0x2140b68009071a 0x5421f83550342 0x98c13087708013)) (q (w 0x21943e981e2802b 0xbdc39740858782 0x2863fb8333066a 0x954345824d0f79) (w 0x166c29285930c16 0x2f407240d7888a 0x47607b84a68237 0xb3a0b6c38f0b2d))) (q (q (w 0x3cc35941738576 0x6361aa818c836f 0xf42065c25f0195 0x3cc18541e18436) (w 0x7ee12584ea83e7 0x802021c43f0085 0xc7c46840f181e2 0x7b40bf42018602)) (q (w 0xc240fe80d48457 0x9761cd84528497 0x1fd2130c2ad0ea9 0x3e4184834f0dfa) (w 0x1a0402f824a84c7 0x27e07c809f0016 0x92e13582690c5d 0x14c2134c86b02a9)))))))) (q (q (q (q (q (q (q (w 0x694134426b83d6 0x135411b42698862 0xa161b4827f8472 0x163215dc22f02ed) (w 0xbca164c1a103aa 0x4bc02142cf817e 0xbb618a873c8087 0x194a179c1d708b1)) (q (w 0x1ca423f430b8342 0xcf602a86008643 0x124a1a2c1ed04e9 0x48c07d86a30e9a) (w 0x19a433a81430cee 0x65c0c8414380aa 0x5f430f826e8323 0x3fc32d419783da))) (q (q (w 0x9be248878c81ff 0xf5c3cf81430b05 0xd9e0c282970eee 0x19ba1b4c7c51139) (w 0x18ec10dc28b0436 0x186030849a86f7 0xbe4198824d08d9 0x4400c85b08663)) (q (w 0xec4455846e8023 0x93c360437d8526 0xcb61968002871b 0x3cc07280c50eb9) (w 0x79c02d438f80ce 0x12d404383eb00da 0x1442ce872b0a1e 0x16e0c4844501d6)))) (q (q (q (w 0x4e0b1801300b9 0xb3a02ec403117d 0xd40e44163863e 0x5840d94035806e) (w 0x18320c4c1ef0cb2 0x2140b342cf8fee 0x59e01482a6810b 0x6b2153c3f90415)) (q (w 0x16d4256853f079a 0x24a1c9c7c10b76 0x9a4021409390e2 0xd541c882f103b2) (w 0x4cc40d87748087 0x21da134c1a70e66 0x2bc00543cd886e 0xd940148269079a))) (q (q (w 0x10dc1ff845106c6 0x2be1c88355027a 0x1741b286b70821 0xd5409e80090086) (w 0x198c16e42698722 0xf141e18155048a 0xbc4195843704d2 0xe441aa813d07c6)) (q (w 0x1f042ed4269815e 0x198c3b085a30c2a 0xf14122815508ba 0x9a43b8845f0752) (w 0xf8c17883d7086e 0x175c1c88355027a 0x3cc03742698012 0x95c158870d007a))))) (q (q (q (q (w 0xd9420881690e66 0x55435183c506c6 0x9a40d381a50386 0xcac21b80af0ef2) (w 0x10c02e83e305e2 0x241c88355027a 0x99c04d403d8bce 0x182c2ac846f066a)) (q (w 0x16cc2dc82f705f2 0x1f0418a839309ea 0xbbc234405d88ba 0x69c15e80db05a6) (w 0x176c040863f0e66 0x54c0ab80ef00ba 0xd943da80fb0052 0x1fe43c683ff06c6))) (q (q (w 0xfb42f381eb007a 0x242eb8357086e 0xe441aa813d07ae 0xa5c0c282a6807b) (w 0x9ba02ec5cd0bc6 0x1be35a803d0656 0x225a057c3d50f69 0x69c463816987a6)) (q (w 0x1bc040863f0016 0xf41c88355027a 0x95e22e869880df 0xd9c2ea426781de) (w 0x178c12d826704d3 0xfa43d7817900e6 0x90412c8015027a 0xf41aa83910656)))) (q (q (q (w 0x46400e87710752 0x175c03782150926 0x7ac02e40158012 0xf5c2f180ef04d2) (w 0x5ec1b283a9027a 0x543398733003e 0x1c01e839106aa 0x242eb806f000a)) (q (w 0xf3c27e8368802b 0xd540ec812f0ff2 0xd9c2e6401f8722 0x71424c403d803e) (w 0xf601e85e280bb 0x1be24287fd0109 0x36a00ac015007a 0x20439981a7057a))) (q (q (w 0x1fe201ec39106aa 0x1415d40438086 0x19cc0b5811f0482 0xd5421b87710926) (w 0x50c2d440058722 0x1972039c1850ec2 0x6140398677082e 0x178c2f385d703d6)) (q (w 0x1dc41d4849301f6 0x184a039c5cd0012 0x9142ee848705b6 0x1cc11487710796) (w 0x21616d85dc80e7 0x5dc042805d0b0d 0x10dc03983890706 0x124202ec39106aa)))))) (q (q (q (q (q (w 0x912013c027063a 0x121c2ee4073842a 0x10d43da815308d2 0x2c10b82bd04be) (w 0x161c0e1802700e6 0x17400480810f1a 0xe0c1148385014e 0x9e1aa8391086e)) (q (w 0x17cc0c280550a75 0x86401382db0ba2 0x10dc1c283830246 0x174106839106aa) (w 0x54435f82d4804f 0xd541b287b5007a 0x91201ec0090722 0x126401e825f064e))) (q (q (w 0x1740538027010a 0x225a013c015086e 0xf621a82bf000e 0xfa40f281c30486) (w 0x2bc0a88153031a 0x161c1aa8437090e 0x1763c680090722 0x1ce2f480470921)) (q (w 0x5a202ec25f00b9 0xd943da802902a2 0xd54039848700ba 0x17600483910f1a) (w 0x12039c4170ec1 0x121c2f440818012 0x11a401e4085808e 0x90412180af02a6)))) (q (q (q (w 0xe0c09981c3045e 0x214040805d070a 0xd5421b878d0b0e 0x39a01ec0090722) (w 0x70c0e387790686 0xafc234843500bb 0x85c057800702a6 0x904121828104fa)) (q (w 0xe0c0048819000a 0x10dc1c883850266 0x20601e82dd06aa 0x79415f805d01b5) (w 0x2bc44b8153000e 0x9041218283050e 0x10dc1c481770262 0x176004839106aa))) (q (q (w 0x5443da825f015d 0xd54002805d0d7e 0x2042ee80090722 0x1600a8027007a) (w 0x1401ec0470bb5 0x5b2002c009004e 0xc0408d82450502 0x772013c33f0672)) (q (w 0x5542ee802701ea 0x117c1e287ad004a 0x10dc3b884930306 0xd541c882f10012) (w 0x59c45e402580de 0x240ee402786ca 0x205c011806f01ea 0x122c01383c50786))))) (q (q (q (q (w 0x1761aa83910012 0x1be23382eb01b5 0xafc34181df0199 0x20c02e833f00de) (w 0x205c10b81a5000e 0x9c1e283c302aa 0x10dc16d848b0046 0xd541c882f10012)) (q (w 0x1772003c0250bba 0x5400280070c52 0x14021801e800b 0x156c1668368800b) (w 0x10dc0e581c90862 0xe643e4812f03b2 0x563a780d2800f 0x7e0c3858f009d))) (q (q (w 0x6ba011c2a9069d 0x13ec2e6402580e6 0x9e00380050bbe 0x9e013803f0bad) (w 0x61432584db1015 0xfe24380550612 0x24c00f84b10025 0x3ac14d83eb00da)) (q (w 0x137c2df84b30a16 0xb6c405826309c2 0xfc2ed818500aa 0x11c2eb8487020a) (w 0x7e16d86328027 0x11c24380130bd6 0x179c00380050b9a 0x1c0028121004e)))) (q (q (q (w 0x178c01385e7090e 0xed417b837a8027 0x9e18a845d09ea 0x156419a82c30369) (w 0x143414b80550216 0x13ec0f5849f0bd6 0x155c19a403f81de 0x42c2d0845b0586)) (q (w 0x17bc082829700aa 0xfc07781850bf2 0x68a01ec5d7007a 0x3bc14b80550222) (w 0x1c2e6403f830a 0x131c01f80b88087 0x23407785a10bae 0x2342eb403f80aa))) (q (q (w 0x1401f85de809f 0xf402182c10bc6 0x173400285e30352 0x34046403d800e) (w 0x1401e85d70b9a 0x4e00985dd000e 0x1401ec00d0bb5 0xe542ee8453007f)) (q (w 0x20f43a740438026 0x196c049805d8142 0x142c036c05501de 0x138426f85250ab2) (w 0xe1c16688c680df 0x22dc17883e50862 0x1d642704073885a 0x48c0e284ab05b2))))))) (q (q (q (q (q (q (w 0x8a409e8387085e 0x1cc17a865107c6 0x177c2e680ef00aa 0x1e3c02184370bce) (w 0x13a42eb876b0d56 0x1ce0028013072a 0x4c03986b50f1d 0x157403640738086)) (q (w 0x132426585230a1a 0x128c0a3406d898e 0x1bc02a84ab0103 0x12f4044808b00da) (w 0x1734082805500df 0xdb40f580ef0bbe 0x1cc3558043000a 0x4c1ca84e90bae))) (q (q (w 0xf8c114838680e7 0x3bc082806e8107 0x175c2ef81eb00aa 0x10c002836d011a) (w 0x179a002c0070b9a 0x140098073090a 0x14160803e800b 0x1e184851e800b)) (q (w 0x1ebc1f4817900e9 0x8e07c80228027 0x1b94067805f0565 0x10e36885d6807f) (w 0x11ba037c24f044d 0x1332039c1ef1102 0x6443a440858872 0x2be2a585d6811b)))) (q (q (q (w 0x33e026808b0169 0x15b206dc21d0831 0x6bc0c782f7083a 0x190c1c086070a1a) (w 0x7ac26184c10992 0x1b742eb411181de 0x44417c83808233 0x84437241118986)) (q (w 0x1be2090c11d01c6 0x564437412f82c2 0x7a4262820b0ec2 0x18c3ae81f68263) (w 0x223410082450c8a 0xc2407b82ad0912 0x4f624382de8267 0x27a0a1c5010402))) (q (q (w 0x27e07b83230b9e 0x104c2f0800505bd 0x54e2ed85e3061a 0x4f60a9813d0695) (w 0x4cc18480f70fea 0x50a04fc5d7013e 0x27c18181438682 0x1a040f9409f8bae)) (q (w 0xc2407b813c82a7 0xc8c052413d8266 0x29603280f7027a 0x29419d855f0fe9) (w 0x7da052c0f700ca 0xbfc2f28705119e 0xcec3fa86e508c6 0x3dc15483410546))))) (q (q (q (q (w 0xc240a1834a827b 0x9120a1c13d01ee 0x19c03481f70f36 0x994122416181ca) (w 0x19c03481ab02aa 0x29c16f416780be 0x2ec005816701ce 0x2940a18161017a)) (q (w 0x3dc184834b090e 0x104c2f040a5827a 0xc3419185db008e 0x178c04f81a9014a) (w 0x241d3409f8266 0x15c01c8037070e 0x11c0fe8153058e 0x121c00984130bc2))) (q (q (w 0x9142ed800700c6 0xc3418f83230fea 0x27c23b81330bc6 0x392003c0f70612) (w 0x175c0fe815300ca 0x27c1a387f5017e 0x4e00380f70612 0x178409080951045)) (q (w 0xad400981a9008e 0x14042f2864f0bb6 0xd243fa8487017e 0xc2404f8007068e) (w 0x7e42eb400781ee 0xe60de85d68027 0x175a023c6030bad 0x75c2eb409f8376)))) (q (q (q (w 0x2f60df85d6814b 0x175a07bc1c10bad 0x23c2eb40918122 0x45608a85d6811f) (w 0x175a090c1d50bad 0x45c2eb41338342 0x4f60d481da822f 0x175a08fc1a9023d)) (q (w 0x191c2eb414383fa 0x58634485d682a7 0x175a0b3c6710bad 0x1c5c2eb401b8036) (w 0x5ae29a85d682d3 0x175a0b6c44f0bad 0x19ec2eb41778f0a 0x5ee38d85d682f3))) (q (q (w 0x175a0c1c63d0bad 0x18dc2eb4187900e 0x6463a185d6831b 0x175a0d0c6810bad) (w 0xc2c2eb40098012 0x6a616485d68347 0x17820d5c2f30bad 0x6ee2f281b5800a)) (q (w 0x16142c886150251 0x5d403b41298b32 0x3e602180f902e2 0x96321860b0049) (w 0x26a0dec0f50fd5 0x11bc41b82f905ee 0x14b204dc45d08e2 0x22c05586ad0fee)))))) (q (q (q (q (q (w 0x7062138038837f 0x9fa0e1c0fd10c5 0x1284110867f0d3e 0x1020e2c0550a2a) (w 0x2240e280930aea 0x10602a84bd0116 0x141c30a860b0135 0x94c1dd409b8a0a)) (q (w 0x7160f584710ec2 0x16ac334855900b9 0x9d42bb81c50b52 0x10407e809b0126) (w 0x7ac22e80ef00aa 0x53c26e867e8083 0x1bbc378808908fe 0x176082806d097a))) (q (q (w 0x1cc2036c1851019 0x57425c409b8662 0x3bc29882f905ee 0x11740f586570ec2) (w 0x166c2ac85910c2a 0xbdc199414f8892 0x10ec0d541c58622 0xce019840a8357)) (q (w 0x35202dc29b00b5 0xb6206ac05f0122 0x5cc11841c78de6 0x21621c82db010a) (w 0x2120b9c4410b3d 0x234a042c0050486 0x1c2df41d5864a 0x12c250809283af)))) (q (q (q (w 0x60c057800a83b7 0x21ec09986490086 0x2440d440af8242 0x1fca057c0af10fe) (w 0x18541ec88491096 0x164c305869b0b22 0xc6c138418388ba 0x1854303824b07be)) (q (w 0x61e0c385cc8353 0x132c271867f03b5 0x134c26341dd8a1e 0x1b2c31080b906de) (w 0x77e077818500aa 0x17320a6c14d0b99 0x22942e64117822e 0x7ce2c581ba83cb))) (q (q (w 0x9d20a4c1490b99 0x7e640e820b02fa 0x39c07180651145 0x7f612683be81c7) (w 0x7401081d10b7d 0x28c04e800b01d6 0x81c2d2402181d2 0x7242e68123088e)) (q (w 0x1eec01041d18c92 0x79c02180fb03a2 0x54c0c681c10bce 0x30415482c68043) (w 0xdc08e80df048a 0x194212842102c6 0x3ac2df81c90183 0x84048887f0342))))) (q (q (q (q (w 0x364066402181d2 0x178a00dc05f0036 0x79c02185690eba 0x5a402f85df0036) (w 0x28c04e81a10016 0x11242c9860b008e 0x4cc00385e708ba 0xde01b82c6819b)) (q (w 0xc7c1a480070919 0xab4122889505be 0x16fc06682a30552 0x3ac010844301d2) (w 0x3340538046819b 0x3bc2e040218042 0x8407785dc819b 0x3bc08c85f48043))) (q (q (w 0x1dcc0e540d98042 0xe402f8043003a 0x21fc21d8091013e 0x33406c80ef0bea) (w 0x84074813301d6 0xaa444a803e803b 0x17c3a482610546 0xfe00580670122)) (q (w 0x27e04e80a302e2 0x5a402f816b00e1 0x21fc3fa80af0122 0x72c1e4842102c6) (w 0x17e0998067013e 0x10c43f80910035 0x6e074801d00be 0x2c04881690079)))) (w 0x172405380a3013a 0x84099801b01d6 0x3ac08c85c88037 0x10c01b0042)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,84030527453283572114432018),(1,234198726703366148),(2,2040039),(3,16980385937),(4,15504023604),(6,16711974999),(7,1333091880732368901),(8,544973491284549637),(9,12684992564),(10,96718234970232388093124640),(13,101165203619873),(14,123157650767905),(15,1153060609539711191),(16,101164733857825),(17,9445746396616225038481),(18,15385147566804842225684),(19,309515538777350534566978519048),(21,108209191496116882018402311),(25,39035615903783),(26,12349153415),(27,7674597723771606499463),(28,828760198978109492),(30,16711975126),(31,557126216871565249401096028212),(32,37783064397555416359673897),(33,12685000756),(35,135252279476276),(37,1261037035473600517),(39,1026874047126208553),(41,1333197440761012262),(45,990879887072829457),(46,20771276772421694196058347966367531016),(48,8892267487368991350926),(53,571993285661066193087746924678),(54,1657386792192319529),(55,812187196989062725698027372621),(57,114859316620756203868667949),(60,8892253978219376681096),(63,66525151658025),(64,49187115171283070708036377418519347204),(65,8892375605649576943782),(66,136904298946775),(70,72845455315073572302602373),(71,10000425012),(72,10000310324),(73,1819630174875230240),(77,7708187196958724974225478254182461),(80,12987070831177568190496),(82,16711622708),(87,1384500),(94,846774597487591476),(96,611610387646264357723986600071),(101,72846340956972236466946222),(103,153935184838661),(105,1819630178901860384),(106,8117414157132810461236),(107,68727597539398),(109,15238334719805694337064),(110,13135468944695324999685),(112,1013430322749120654),(113,999887088273989764),(118,193520556818449),(120,436899745416683537),(123,846777896022474804),(124,68009752050129702776537140),(127,4612122892333005996037),(128,13909308957866978517030),(129,93089501958330263856644102),(131,1603336999258103813),(133,4169401057655667466281),(134,762659319474213650280250245124),(135,387348602160300036),(136,695760084810712847835822727188),(138,92919806599220),(139,125905154768936),(140,16711335988),(141,122058341351566),(142,123708950888593),(143,774711505958502453),(144,12416524340),(148,1697925786579361840),(151,13577312601636193280037),(152,940931155286215545139826630688),(153,1466420),(156,13909353997715435724841),(157,107607384908447333017559072),(158,136351858360373),(161,16980090932),(163,732891332378140449311146688516),(164,8560118003803140194344),(165,66528037576796),(166,8560118009300698333224),(167,1711436585998491701),(176,139100570034228),(179,136900204724276),(182,103365100077108),(183,563016477431971876),(185,13208868674655000313959),(187,1031425481684066356),(188,101166076821556),(189,127005942267956),(191,175925887344657),(192,124830114099726113311481878),(193,1697925786579558487),(195,125906698272808),(196,14020912673427523215380),(197,33851730928309215472779273),(198,1112492474402766900),(199,11807303344999421444116),(200,139100570148916),(201,188022595969046),(203,4612235513110284541984),(207,28590725234706),(208,10000318516),(209,968375086095712308),(212,15237573611468198895686),(213,136904768684084),(218,2039910),(219,122057334636689),(220,14094897806459651350560),(221,983142),(222,1153054010859307213),(223,58487999441027783714322233297909989382),(225,10920963413135516311560),(226,1585335794821455904),(227,9076798001593164693654),(228,12349390998),(231,16577429691),(234,9445746396615620690065),(235,16980385808),(237,96724395984564933712035846),(238,130870020241276114984763410),(239,508963389251592212),(240,436896997912608790),(241,1139543212379906212),(242,9187586560124268249128),(248,68173814988844),(249,65978281762903),(250,15503605895),(251,16980091054),(252,1842148173012082720),(253,558497487125094478),(254,558506283889205292),(269,3579091736498683510792),(271,4169401061503286976544),(274,1860047126156468231),(277,175930249420817),(282,812186593374793230410742022193),(285,51682885238791),(287,224306412503116),(296,13577312605486631723077),(298,180326148710470),(299,563009330606374944),(302,1121528813736173783),(304,72846082454832482526281868),(309,563016477431955488),(310,210015110160455),(313,108211847827261846859669536),(314,3350572),(315,227056735150159),(316,175925887311889),(317,8302025743848468381846),(319,12102523333613012975620),(322,99135606872476204293734404),(327,1878062074086178866),(330,490945142183379022),(334,1585329197751713809),(336,76473450434700800018735264),(341,8892253977669620867212),(343,178676478173188),(348,188022797295635),(359,871547267936407506831356313632),(360,999917878962077846),(363,130300450308196),(372,15237452008780970213426),(374,1585320400987480096),(383,1153060607929049209),(386,139103322218702),(391,1261055727171272711),(400,108202661326188539329789956),(406,89462429297534701574176774),(408,114860939934234693262360653),(414,3579091739244912443412),(418,27448549437),(429,68727597793340),(431,1333197440761012260),(432,504463088360718380),(442,9445818456959042117777),(443,1022646678099490402740873125958),(446,114861530230045053041614881),(447,15503515688),(448,15385147558008749203476),(453,15436669071),(454,1711436586065436741),(455,8892330557007174426769),(466,1720437186975457367),(478,1711436585126076507),(483,28412966764657727915606036),(493,13208377720165559361615),(494,216057591799814),(505,1002834798520928818214163882005),(514,14429864102),(515,122060220498065),(516,9445818463007429484711),(517,24191940485126),(518,4612231004563861577748),(519,15385147558008749203492),(521,62129319952471),(522,544997681345667104),(527,1585328098239971360),(529,162730472669201),(542,70126220933327874010955926),(553,1121528813937500375),(555,9335174032859279851704),(570,61147003104704681321083656176239214633),(573,193520556802127),(575,387322213545590788),(577,115465919339359775612452942),(586,224853684822022),(587,360326455244275720),(590,1333121018595975206),(591,1441214007192395808),(592,222652312633348),(593,153934245396487),(596,4612122917624860950560),(598,3547445),(599,115458788458643),(603,3252501),(605,3252503),(607,1333121018260430853),(610,66527768715296),(612,3514649),(613,3547417),(615,3252517),(619,3350823),(625,3547433),(626,1387137825576951828),(630,3309612),(631,544968543817842708),(632,1657386791655301168),(633,222657145061452),(634,4612122918174616682528),(635,123708749963414),(636,1715904446934171668),(637,563012082606710825),(639,886449696736189467807937871876),(640,16980336855),(641,62129319895057),(647,3547457),(648,3252549),(650,3318085),(651,3318087),(653,3318097),(656,633893310382759229058282627132),(657,3481929),(658,3514697),(659,1333121018059104261),(660,3318109),(661,4132570628150711140428),(662,217709342736460),(663,13578406981846893895725),(664,66524480405536),(665,1477237308465381417),(667,33853465129440271045066768),(668,6788946816809346777175),(671,3449175),(672,15238595925285077114912),(673,1657386792662171745),(675,1697924137312157775),(681,37783433305411993916112928),(682,1657454962584436784),(684,3514721),(688,3416421),(689,122060220809414),(690,544994935452770340),(693,26642366473),(698,27112382505),(702,1540287703718486023),(703,504464188006580268),(706,3481969),(714,3121529),(723,3800227460110377697284),(727,3137845),(748,139103723774005),(766,1540287703718486098),(770,3468379737510031573000),(771,3383639),(772,3800452665382459850760),(773,3416445),(774,558497487125069900),(776,15101321420),(778,3383679),(780,1612349146651205702),(781,2629753),(782,544997683829129248),(785,3137889),(786,1724931989905735712),(787,162730942472230),(789,15237506057473788264470),(790,1179657),(791,210015110414430),(792,9445746396616157954208),(796,118207634522244),(797,49483258363948),(800,1139547611097505980),(801,3416373),(805,1032519373351505834276999733268),(806,3383655),(808,16980353230),(810,563017031751532604),(811,208915598639164),(812,208915598770236),(818,11363757328498919055401),(819,11363649245956354228265),(820,3449161),(821,15053106167432971141196),(822,3579082725450534092808),(823,3579091732649788833800),(826,3449129),(827,162730942472228),(828,37783433305410893599178784),(830,1612350795918647383),(835,1107986675081248918),(841,1585329197751697440),(842,193521630584924),(843,936845489248256136),(846,14020088513050473570349),(850,180325276237865),(854,218254266122244),(855,162738928427044),(856,228704928473108),(860,1607853794636169276),(866,1711436585461653564),(867,115456917242673516021121068),(871,3244076),(873,34156213174251582665654304),(875,66525822763076),(876,193520556802135),(879,9187586561774072807608),(886,153935184920581),(887,153934379614230),(888,1261037034869424133),(890,62128246087728),(892,1657386792527913008),(893,77380144799408473029337248),(896,68727597662268),(897,544992186069606422),(901,16108011631),(903,8892371100950437871782),(905,1612349146651090982),(908,1612349146651205670),(911,115465624470698664615796830),(914,8117414159882596286597),(916,1612345298024325127),(917,66522601127944),(918,66522601144328),(924,66525822746632),(925,14094897793815267631136),(935,222657614962764),(936,217709812637772),(941,4501501003276764282912),(942,8892267488468502978700),(944,1711436586065690677),(946,12349390871),(947,1013430323420283030),(948,9445872513900143747292),(951,9335174032860353700024),(957,224855966539780),(960,1035925232349929606),(961,4169428079254102523912),(963,1603340847884836900),(968,9445746397715736666272),(969,9335137996365948010660),(975,1657386792661942313),(978,118209446723734),(979,9335174032860353724600),(981,56078046126086),(985,1837528577726980174),(987,108209708004949294739423238),(988,4169401060404446363656),(991,1044961022799282325),(992,1720443784515035223),(993,193520556802065),(1003,66523205206036),(1004,188023401275411),(1006,77380403053828803833544864),(1010,544988887400448032),(1015,36876406926330942429200416),(1016,210014103625815),(1017,52232641413164),(1018,123709689569425),(1019,1585320401457225760),(1021,141303955292272),(1024,11363649242107862130708),(1026,188022327492687),(1029,10920927384338698674184),(1032,563012083143884878),(1033,1477237308465479748),(1039,31131795439656287464644612),(1041,544992185599803414),(1042,66526963531824),(1044,508956241151230001),(1046,13209409048328652177495),(1048,508966688055312462),(1050,69521425955105635424272534),(1051,1720442134777831503),(1052,188023401308247),(1053,1333121018059104264),(1054,12987985061900783452168),(1056,180325276221481),(1057,436901396697677868),(1058,1657386792527724585),(1060,1720443784716410974),(1063,13208697501578230030406),(1065,13691822217),(1066,115461750888668854173417566),(1074,1085497268072390852),(1076,12349390983),(1080,27112480821),(1087,1237124),(1089,1819663165056491573),(1098,15101305038),(1101,11363649245956353982470),(1108,8892375605646690926742),(1115,1153060609002799278),(1122,1153060608197533870),(1124,18790645777),(1125,16845684886),(1126,13577312605485356417069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695900,get4 s2695900 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695900 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4d43c084af007d 0x5ec0e480af084a 0x63201fc1a1008e 0x72401a80c101f2) (w 0x19407087f5008e 0x7400d8021007e 0x3ac0eb401b81d2 0x29c05f8766803b)) (q (w 0x6dc00980d48043 0xdc005401381c6 0x18c3ae804301aa 0x47444a80130c22) (w 0x4e156813303a6 0x73c031875d02a9 0x194009861100c2 0x354005887f01c6))) (q (q (w 0x18c3084013855a 0x10c1c7806704c2 0x46c0464037855a 0x184408e806910fe) (w 0xfe1568307112a 0x17e05d808f01a1 0xdc01f80138026 0x81432a403f8b92)) (q (w 0x4c17a85e708ba 0x3ac01f801d006e 0x16fc074801b014a 0x843ee401381d6) (w 0xb7a010c0a5063e 0x91401182a90c62 0x8605288950042 0x1d4203816502d9)))) (q (q (q (w 0x32406380c305be 0x75415180e5069a 0x3a4010832500d2 0x29400e8013091a) (w 0x242e140218036 0xdbc1ac80238b8a 0x1a94420879f108a 0x8141f7835a806f)) (q (w 0xa241a5830d0c5e 0x2254029835f006e 0x1674271848d01d2 0x166c29285910c2a) (w 0x172c22385990b0a 0x171c09085cd003a 0x3ac01085c90026 0x148201bc01b014a))) (q (q (w 0xfe0748289040a 0x21141ec83ab0045 0xdc192803f0f3e 0x172c22385990b0a) (w 0x123401085c90b8e 0x1734052801d0026 0x1774075801b0242 0x11fc377401381de)) (q (w 0x6e40e2863a8037 0x8604e84ae803b 0x92011c3130435 0x88c0d4402583d6) (w 0xfe1d88234806f 0x1732015c3530055 0x6542e640538742 0x18e1cf85cc80c3))))) (q (q (q (q (w 0x1732032c39d0b99 0x7642e64071872e 0x2360cc85cc80eb 0x173202cc0590b99) (w 0x4542e6405780ae 0x27e09085cc811f 0x1732057c12b0b99 0x4b42e640bb8226)) (q (w 0x30609b8134817f 0xe8a061c137023d 0x4dc09e40c7826e 0x3360f581108193) (w 0x3460f781c30cb1 0x35621f837f0711 0x3662248595029d 0x210a070c1eb0819))) (q (q (w 0xf7c30c40e385f2 0x1bec042824481cb 0x21616d848b0f22 0xa1207cc3230bb5) (w 0x189c0a281250032 0x87429f86750fb2 0x446334853300aa 0x602089c5d90bc1)) (q (w 0x111208ac37f0eca 0xbc0a3411b8306 0x37405a819d103e 0x12b426581051002) (w 0x127402a85930ac2 0x6c2017c59d09c6 0x2d206ec089033a 0x462016c02d0062)))) (q (q (q (w 0x2bc0aa4031814e 0x47e1248536823b 0x4861ec864d109d 0xd82092c11702f1) (w 0x14c3d3412b84a6 0xedc084835c825b 0x4260f783b70d72 0x30a09ac3150af9)) (q (w 0x2a40d140298052 0xba2054c09f017e 0x1a412240c385ce 0x3060ba80c0826f) (w 0x24604887250179 0x14c201dc03b0181 0x62a060c17d03da 0x169c3d5405180a2))) (q (q (w 0x189c33b800f02be 0x3e3eb8185093e 0x4f62a182530029 0x1a7407141458e16) (w 0x182c28085e708ba 0x1a4c30e82e50b26 0x38e226859b0ab2 0x16142ce850f0289)) (q (w 0x166c2ac86930b32 0xb420a2c61d089a 0x9140a28229014e 0xb8430e830d01c6) (w 0x38e2f1832b0886 0x38c12380150c39 0x178c226859d0a1e 0x1de09b807681c7)))))) (q (q (q (q (q (w 0x1a4152808d0d2d 0x20f412280450c5a 0x179c3068501048e 0x3cc03c8076826f) (w 0x21c15e802080ef 0x15c02c872b0016 0x234010c077008a 0x1f9414482990b7e)) (q (w 0x3642f381370a02 0x156429283170622 0x116071844d0b36 0x3642f385010041) (w 0x166c2ac83350512 0x3b42df808d089a 0x11342cd8559008a 0x912010c0ef01c6))) (q (q (w 0x37c19480c50556 0x7dc0ff8067080e 0x11628080f3014e 0x29c034832901cd) (w 0x7e411f405781e6 0x19e1888291065e 0x1a6332866706c1 0x7240ab81a50239)) (q (w 0x12b40c74077839a 0x1cec139408d8a1e 0x3162ae85730b76 0x314294850f01a5) (w 0x4b206fc60d05fa 0x1794071c43900ea 0xc4423087ee823b 0x71a06fc29701be)))) (q (q (q (w 0x86421c8075014e 0x160c3348255025b 0x94c36983f5061a 0x6ec235829701be) (w 0x474002870b0bc6 0x115206fc5e501de 0x188c050411d80c6 0x2bc0aa81570d8e)) (q (w 0x11740e681c9034a 0x1d3c03b84ec8143 0x10e403a80a70142 0x6ec07782f705f2) (w 0x1de06f85e70bca 0x16141fe84f11021 0xa5c24f821f0a16 0x28607781eb030a))) (q (q (w 0x154050805d0081 0xbdc0f582c10376 0x76a020c0ef00ee 0xd8a02ec50f0996) (w 0x1da421487930052 0x76a050c3c10053 0x3bc31380890946 0x162428784cb09c6)) (q (w 0x1dc2f1818500da 0x77c2f1406d8376 0x1b60dd807700da 0x11f407680450b7d) (w 0x1e1c30683a90622 0x15742b380c50276 0xbd4077808903ba 0x1fec1a981050bce))))) (q (q (q (q (w 0xe6c01440c587da 0x54406285df05ae 0xbd42f387fb116e 0x192c358402987da) (w 0x1b401485e7090a 0x1dc02085e50376 0x29c465402985ea 0xb5c1cd87690812)) (q (w 0x179c24288b70bbe 0x1042f2806d07da 0x282014c02905ea 0x1772020c4850736) (w 0x20d2036c05308a6 0x3e407a80a704f6 0x177416d80050582 0xa62f2802905ea))) (q (q (w 0x3d40de82a10489 0x72203bc4890646 0x31634380a1815e 0x20da00cc0190425) (w 0x19a06fc28b0c4a 0x14342ae83370516 0xcf405c84c90996 0xa2c287806681db)) (q (w 0x195c33c85530b5a 0x1e92033c1eb08ba 0xe2c2b184330076 0x4de19184068077) (w 0x11ea01dc03b01cd 0x4b209dc8370c46 0x29c38f8121061a 0x1544326861500ea)))) (q (q (q (w 0xa42f085e30d2a 0x1774090c5e5000a 0x1782096c5e505b6 0x6a0a2c00503be) (w 0x1ee42ae82210996 0x22c04480550d26 0x142f0814501de 0x177400dc2c10bc6)) (q (w 0x1794014812d05b6 0xa400d8120825b 0x1d40f2401b8bca 0x1d422b85dc8243) (w 0x1794096801b0872 0x21241868172828b 0xf642d1864d0c2a 0x142f081eb0cae))) (q (q (w 0x51409680290bce 0xea096c5e30bca 0xb0407c80a701ea 0x4b400d85dd000a) (w 0x32c429401b8bca 0xf1405d814d06d6 0x190201dc15100c2 0x29c06240bb808a)) (q (w 0x10e400280750076 0x3bc076403b8736 0x2ec2df40c580aa 0xec32081e701e2) (w 0x3bc03385e68177 0x177401d80bb00cf 0xc4431d403b84ba 0x19e42a981090522))))))) (q (q (q (q (q (q (w 0xd4c0f5845d0276 0x3bc0da85df0bce 0x1b6036803b01c6 0x11402b865108f9) (w 0x1f0c3c385bf0752 0x4140ee855d0ace 0x3bc06280890bbe 0x1b401d80050bc2)) (q (w 0x6c2f284850052 0x179400d806d00ce 0x7c2ee403b8052 0xdd42df401f890a) (w 0x9e42ee82db0916 0x7ac32b85ad0a1e 0x1b401d801f0bce 0x6e01485e50036))) (q (q (w 0x8741ec864d06ed 0x16041288812803f 0xa4c2b8864d0a4a 0x8fc24a83c68053) (w 0x1bc201dc23b03c2 0x1dec24a804d019a 0x8ec17c823f0076 0x117418a84f501be)) (q (w 0xee25481eb01de 0x7ec11f84950679 0x1742a240458522 0x19bc04b80451072) (w 0x87418a823b0c0a 0x11607780550046 0x82c3d9815d04e9 0x182c286865708de)))) (q (q (q (w 0x15e22e84c30992 0x117432b829508dd 0x63c44d812a80bb 0x190c1c080250a1a) (w 0x7ac05c84c30992 0x14cc11e83e080cf 0x84c20782fb0c5e 0x3f41dc86150cd2)) (q (w 0x14142838509032e 0x15d404984ed04ae 0x12842bc85190a9a 0x22c04483dd092a) (w 0x11740f5823b00ce 0x1b61bf88a880cf 0x48205cc57f0eb5 0x47401e40bb8876))) (q (q (w 0x316243843b00ea 0xf641d284750df1 0xe9402e40cb830a 0x4442d485b50dea) (w 0xae437684a0819b 0x143c265860701a6 0x8ec19a855d0aa2 0x38e14b80ef062a)) (q (w 0x9fa076c21d0215 0x14b4067880b0a22 0xa4c26084d90a3a 0x1bd43c1862b0632) (w 0x15410e83d90826 0x3c61678332819f 0x179416e80bb0079 0x17842ee80ed0036))))) (q (q (q (q (w 0x6c2f285db000a 0x3142f340bb8bc6 0x31600d85e50176 0x25418681b70b7d) (w 0x61406784130a06 0x178401e88c502a2 0x2ec2f38487000a 0x6c2f285db0bc6)) (q (w 0x168c02e4095818a 0x31618c831b003e 0x33e17c82910cd9 0x176a076c60b00b9) (w 0x31420941098036 0x179400285e100ea 0x2540f580bb0656 0x3342f040c58212))) (q (q (w 0x2ec0f5832b0212 0x31404a84fb030a 0x2562f185e5000a 0x115205dc31701bd) (w 0x10ec04a805300ea 0x87401d40c58bca 0x14c00d86de8077 0x10ec04a80c50916)) (q (w 0x112029c5e500ea 0x7fc020403b8076 0xee077803a8083 0x14cc049824909e5) (w 0x131c26485230a1a 0x87402a8497016e 0x141a022c31b0632 0x25c04c81db01da)))) (q (q (q (w 0xc6418d804500ae 0x15403381eb0076 0x47c35240458076 0x1742d486690a66) (w 0x15e10e83190636 0x1d841c681c306c1 0x151429e84e30c16 0x117410e86090596)) (q (w 0x17420e84f880cf 0x24e0f588390bfa 0x12b401281c30205 0x7ac2a2853d09c6) (w 0x6bc2d7862e818b 0x17f4049841d07be 0x15404c80ab018a 0x1782049c1eb0076))) (q (q (w 0x4242f280050076 0xc24020403b80a6 0x25432080950bca 0x179400d803d00a6) (w 0x19a020c03b0bba 0x11407580570126 0xd5c02085e703d6 0x1400d85e1007a)) (q (w 0xec04a83ed0bca 0x6e02980550212 0x1ba01dc15b1199 0x34c00a83170a2e) (w 0xa5c0a580e30c3a 0x166c292859d0a1e 0x178c077801b0892 0x8840248238802b)))))) (q (q (q (q (q (w 0x52c09e861c807b 0x16142ce850f07b2 0x3bc00d84450b32 0x562ee80150bc6) (w 0x16fa020c0d90035 0xc2407a800700b6 0x1e00a85e70036 0x9d413687b30c5d)) (q (w 0x1c0428a803f07e2 0x7ac441876104d6 0x166c29285910c2a 0x164c305845d0d3a) (w 0x1c01fc01b088a 0xb8c3fa8520808b 0x4a402e80f90b7e 0x7ac075848d040e))) (q (q (w 0x11ac305832b0886 0x11142c98015000e 0x11602280e90036 0x14e272812f0365) (w 0xce1b8803306e5 0x14a02bc1d70bcd 0x179a029c3d90076 0x19e022805b8226)) (q (w 0x1c4c11280cb0815 0xf6433e827700a6 0x19342ce84ad00ce 0x16642c285910c2a) (w 0x14e00d8045088a 0x1fc42b583ef0e71 0x14a4367801905f6 0x164430a88830a2a)))) (q (q (q (w 0x6c22285930c16 0x6741d883ab0766 0x9407081af0366 0x12b42c9832b03d6) (w 0x14c00d84450b3a 0x1c0200cc045002a 0x220c01f837d07e6 0x181c2c9860b03d6)) (q (w 0x11142cc85850b22 0x54195845d0036 0x1e0228019000e 0x5605682af04fd) (w 0x18ea003c0070bc5 0xdc41c80d70312 0x6600d821d0c0e 0xfd41fb828d1051))) (q (q (w 0x177401085da804b 0x140403b40218036 0x43c11b40378612 0xbfc03b403f816e) (w 0x20c00d83050912 0x179c003807106fe 0x16c2ed80210bc2 0x48c10c870e808b)) (q (w 0x3ec106814100fe 0x1541e081e310ca 0x14e225859d09c6 0x132c02a804b0101) (w 0x41406e84e3093a 0x6c225859d095a 0x14c2ef80ef0097 0x1142ee801b000e))))) (q (q (q (q (w 0x75a033c5db0bc2 0x14c2ef81050846 0x6c225859d09c6 0x1c2f080670bb6) (w 0x11602d85e7008a 0x14e2bd87510905 0xd6410c82890dad 0x5bc06a83610822)) (q (w 0x66c218815700c2 0x94c053840500da 0x7ac3b087010752 0x17a4038837f091e) (w 0xfb422180410be2 0x11422e846b000e 0x6c22485930c16 0x94c0cd806880b7))) (q (q (w 0x1d840648701039a 0x117422180a703d6 0x164c305859d095a 0x17c421f801b0892) (w 0x1c1f680450082 0x11402d80410bd2 0x2c02c807880b7 0x69c11684f700d6)) (q (w 0x39c0a880610866 0x3d44548405087a 0x3e4038837f014e 0xb411b40598bc2) (w 0x6741ac856b1136 0x6bc0d986cf06c2 0x149425684cb0312 0x1d84129859d0b36)))) (q (q (q (w 0x11242c9860b08ba 0xb600d81eb0e02 0x16c00380590bb5 0x202c103804a80b3) (w 0x1d84380825306c2 0x16402a80d103d6 0x11422e800707da 0x164c305859d09c6)) (q (w 0x172025c01b0892 0x2ac20e8193100a 0xfcc276813100e6 0x1674256850f005a) (w 0x1c0412985910c0e 0x182c22e876103d6 0x10400d84490b26 0x11400383ed0096))) (q (q (w 0xd4c14787188083 0x1b3c20584cf021a 0x164c23f819d00fa 0x23426580b3095a) (w 0x1cac02680490b3a 0x11142c8864d01de 0x75c2ee40458036 0x132c464804b8bce)) (q (w 0x11400d84450b3a 0x145410940458082 0x13b441e803f09fe 0x1674265882500a2) (w 0x22c2cd85590a4a 0x164432680ef0112 0x9fa01fc01b088a 0x12842b582210056)))))))) (q (q (q (q (q (q (q (w 0x21c4015c6cf0a2a 0x14942ce84cb007e 0x3bc044808b0b36 0x6c22285910c9a) (w 0xdcc119841e807f 0xf7426881270f6e 0x15642c8864d0092 0x12600d84450b36)) (q (w 0x106c0248321016d 0x7a44128159035a 0x167425684cb007e 0x193407780890116) (w 0xfe00d84450b22 0x1454250822104fd 0x13b402884ff0093 0x1674265850f0416))) (q (q (w 0x166c29285910c9a 0x39414f404d888a 0xf411b827f041e 0x145428d84a10442) (w 0xf607580b109da 0x14942c8864d009a 0x22c00d84450b36 0xac276404d8112)) (q (w 0x1644326859d0996 0xae222859b0a4a 0x13410280518036 0xfe01f80890116) (w 0x7a40bf80570041 0x11142ce850f007e 0xfb402080450036 0xf4015403f800e)))) (q (q (q (w 0x16442cd85250c9a 0x53c01680890116 0x6c22285930c16 0x8409b85be8057) (w 0xac0ab822b0bb6 0x111401f859d0a1e 0x1c1f680410036 0x1c0c1ef81be8043)) (q (w 0x156418a8135105a 0x20e432687d90b36 0x6c22285910c0e 0x1b6417682ce8057) (w 0x2324025831501de 0x167425684cb0032 0x166c2ac85930c16 0x11142c886071072))) (q (q (w 0x5441140198036 0x5640d68565083a 0x1440f484c50416 0x14942ce84ad0a1e) (w 0x22c30387d90b36 0x6c2228591043a 0x8e418d811e805b 0x2ac0588703046e)) (q (w 0x64015802d01d6 0x149430383ed1072 0x11142c8821d0b36 0x10400380210036) (w 0x3f42728676800f 0x88410281028033 0x138c25680190fae 0x8600d84450b3a))))) (q (q (q (q (w 0x40c277841b0e51 0x4413f402b8036 0x1fc43882090a2a 0x1f5c2cd85250042) (w 0x138c00c802b005e 0x193402a84cb016a 0x11142ce84ad0b22 0x4600380410036)) (q (w 0x169c276849d0091 0x166c292859d09c6 0x22c02a801b088a 0x5f433b40198112) (w 0x1674271801901fa 0x104008801b088a 0x155442a4007800e 0x19aa008c1e70406))) (q (q (w 0x7d4005401985f2 0x2dc00b80148037 0x15429987d7043a 0x166c292859d0996) (w 0x1c1964015889a 0x135c06d852a802f 0xccc176801905ee 0x182c18a87c10662)) (q (w 0x15642c886150b26 0xc5430e845d0b36 0x522010c44901de 0x1c05f809f006a) (w 0x12dc25d80008057 0x30439686cf00f6 0x1c02a80130fae 0x1dec07f84ec8003)))) (q (q (q (w 0x33c30284f3047e 0x3bc18a80bb0952 0xb622e821d00aa 0xe2017c0870fad) (w 0x1c0234035800e 0xf600380bc8073 0x4ca01fc00701ed 0x1c0a14041800e)) (q (w 0x11e0038118808b 0x10a024c00702c1 0x1c0b34043800e 0x136003819e8097) (w 0xa028c00703e1 0x1c0274003800e 0x15e0038176809f 0x64202cc0070319))) (q (q (w 0x1c004405b800e 0x17600381aa8013 0x292030c0070341 0x1c08b4067800e) (w 0x1ae003808e80d3 0x4a02fc00700bd 0x1c04f4013800e 0x1be003818680db)) (q (w 0xc2038c0070249 0x1c0544031800e 0x1e003809080e7 0x10a028c15f00a1) (w 0x10422081cb015e 0x18203bc06f00da 0x1a42f180650056 0x1ba015c06d00e2)))))) (q (q (q (q (q (w 0x46c2f24065808a 0x242f080770bb6 0x1be01580650bce 0xc6401488110049) (w 0xf641bc85810636 0x7c209812306a2 0x18c0e587bf043a 0x1942f3806f0876)) (q (w 0x2402085e10bb6 0xac036807100d2 0xbc01e401f80ee 0x1012012c01f0082) (w 0x7c02080fb0d5e 0xa402280248053 0x4c226859d09c6 0x19c3b740258bce))) (q (q (w 0x11042f180250bca 0xec0fe40258bce 0x161424f83fb0df2 0xd5c2ce85990a1e) (w 0xf6400f81850026 0x178401285e5089a 0x29c01c40258012 0x110401280670053)) (q (w 0x941608000804b 0x9601885e5003e 0x10140918051027d 0xae223859d09c6) (w 0x1792012c0250bb5 0x4c1ab85e1002a 0x2600f80250012 0x28c04e80570015)))) (q (q (q (w 0x240338041008e 0x13c03681cc8013 0x242208041014e 0x7e0358034802b) (w 0x562ee80150bb5 0x9603684410051 0x2e02d80490015 0x12c01c806b0c71)) (q (w 0x10e403a807300c2 0xbe03680a08053 0xc603680bf10d1 0x2e03685e70016) (w 0x179400580210029 0x8600485de8017 0xd6004800d0029 0x404026400b8016))) (q (q (w 0x1fc406182c506de 0x18543038315056e 0x1ab201dc3530b22 0xec029857f0a4e) (w 0x1fdc07884610fe2 0xc3c15c86d90a82 0x181c30a855901de 0x16442cd84cb09c6)) (q (w 0x177c2f284470b3a 0x2400a800b062a 0x1854060801c8077 0x166c2ac83310b22) (w 0x11242c9860b08ba 0x2e200ec015062a 0x9c01183450032 0x17dc0cb8055005a))))) (q (q (q (q (w 0x117418a80ef003a 0xec0058009002a 0x4542f0400b806a 0x6a00cc06d0a72) (w 0x1c2c079805f000e 0x6420a81e70022 0xa7419985bf05ea 0x166430a85590b0a)) (q (w 0x4c22685910b36 0xc5402085e50bce 0x1e00583ed002a 0x156436283bd0135) (w 0x164c2cd85470c16 0xeac22e8315089a 0x5400380210bca 0x110c0f940078016))) (q (q (w 0x177400a800b000e 0x1c01b85e6800f 0x600080248017 0xdfc0e5400b8016) (w 0x46020806d087e 0x2e2f1800b0bb5 0xc8c2f280f50109 0x562ed800b000e)) (q (w 0x6600a80250bd9 0x1400c80c700b9 0x17b400585fb05b6 0x2e0048007002a) (w 0xfc01c806b10fd 0x56018806100b2 0x10c017801f10fd 0x104018801500c2)))) (q (q (q (w 0x41c001401580da 0x15841a987d70fb2 0xc3c2c886070b26 0x111c2ce80130996) (w 0x5a001c00b0042 0x1cb441d80970f56 0xc3c27187d700aa 0x111c2ce80130996)) (q (w 0x54001800b0042 0x24005800d0bca 0xd4c29780328007 0x19342c9856107b2) (w 0x111c2cc85850b22 0xac24f400b8006 0x1040018025030a 0x42f2861b0026))) (q (q (w 0x31c01440018bca 0x400282db00ba 0x2400183ed000e 0x20c409c40018bb6) (w 0x185400583db074a 0x8422385910c9a 0x1782002c0010006 0x3a002c0050022)) (q (w 0x181c1fb84810572 0x138c2cc85850b22 0x4c0c2850f061e 0xc223859d0996) (w 0x1282003c0050002 0xeb427687f30572 0x12fc1878007075e 0x138c2658013030a))))))) (q (w 0x111c2c886070b3a 0x1400080210006 0x24000800d0bca 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h14 h15 h28 h31 h32 h33 h36 h42 h44 h52 h58 h59 h63 h64 h78 h96 h100 h106 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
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
  have u91 := (R (R (R Z4054 u27 27) u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2695900 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1548 u96 96),Z2888,(R u1 Z3 1)⟩,⟨(R u65 Z447 65),(R u101 Z1997 101),(R u63 (R u31 Z3231 31) 63),(R u65 Z447 65)⟩,⟨Z896,(R u78 Z2359 78),Z3598,Z896⟩,⟨(R u32 Z1197 32),Z2639,Z3826,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z67 65),(R u36 Z1775 36),(R u121 Z2935 121),(R u65 Z67 65)⟩,⟨(R u91 Z554 91),Z2045,Z3325,(R u91 Z554 91)⟩,⟨(R Z932 u81 81),Z2413,Z3654,(R Z932 u81 81)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2691,Z3868,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1889 101),(R u121 (R u91 Z3041 91) 121),(R u65 Z129 65)⟩,⟨(R u78 Z702 78),Z2170,Z3432,(R u78 Z702 78)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2478,Z3721,(R (R Z1013 u28 28) u52 52)⟩,⟨(R Z1340 u122 122),Z2790,Z3909,(R Z1340 u122 122)⟩⟩,⟨⟨(R u78 Z287 78),(R u101 Z1938 101),(R u63 (R u57 Z3117 57) 63),(R u78 Z287 78)⟩,⟨(R u79 Z772 79),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3514,(R u79 Z772 79)⟩,⟨(R u21 Z1083 21),(R (R Z2567 u52 52) u58 58),Z3776,(R u21 Z1083 21)⟩,⟨(R u85 Z1490 85),(R (R Z2829 u23 23) u53 53),(R (R Z4117 u42 42) u106 106),(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1620 32),Z2907,(R u65 Z25 65)⟩,⟨(R u12 Z462 12),Z2011,Z3304,(R u12 Z462 12)⟩,⟨Z901,(R u78 Z2371 78),Z3616,Z901⟩,⟨(R u32 Z1202 32),Z2644,Z3832,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z71 65),Z1808,(R u121 Z2939 121),(R u65 Z71 65)⟩,⟨(R u91 Z558 91),Z2052,Z3333,(R u91 Z558 91)⟩,⟨(R (R (R Z962 u17 17) u23 23) u27 27),(R u79 Z2426 79),Z3661,(R (R (R Z962 u17 17) u23 23) u27 27)⟩,⟨Z1288,Z2753,Z3876,Z1288⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u37 Z1906 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u36 (R u12 Z150 12) 36)⟩,⟨(R u78 Z707 78),(R (R Z2194 u44 44) u59 59),Z3437,(R u78 Z707 78)⟩,⟨Z1039,Z2484,Z3746,Z1039⟩,⟨(R (R u91 Z1388 91) u95 95),Z2794,Z3915,(R (R u91 Z1388 91) u95 95)⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1960 37),(R (R Z3155 u117 117) u127 127),(R u79 Z335 79)⟩,⟨Z777,(R u37 Z2284 37),Z3521,Z777⟩,⟨(R u85 Z1108 85),(R Z2592 u122 122),Z3784,(R u85 Z1108 85)⟩,⟨(R u32 Z1511 32),(R (R Z2856 u117 117) u127 127),Z4124,(R u32 Z1511 32)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u36 Z1728 36),Z2911,(R u1 Z39 1)⟩,⟨(R u78 Z502 78),(R u36 Z2022 36),(R (R Z3314 u96 96) u127 127),(R u78 Z502 78)⟩,⟨Z921,(R u63 Z2385 63),Z3620,Z921⟩,⟨Z1218,Z2675,Z3858,Z1218⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1814 u97 97) u100 100),(R u121 Z2943 121),(R u1 Z103 1)⟩,⟨(R u12 Z576 12),(R Z2059 u100 100),Z3378,(R u12 Z576 12)⟩,⟨(R u91 Z980 91),(R (R Z2456 u44 44) u64 64),Z3668,(R u91 Z980 91)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2767,Z3881,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u37 Z1911 37),Z3097,(R u36 (R u12 Z159 12) 36)⟩,⟨(R u78 Z720 78),Z2218,Z3500,(R u78 Z720 78)⟩,⟨(R u85 Z1060 85),Z2488,Z3758,(R u85 Z1060 85)⟩,⟨(R (R u91 Z1392 91) u95 95),Z2799,Z4025,(R (R u91 Z1392 91) u95 95)⟩⟩,⟨⟨Z401,(R u37 Z1971 37),(R (R Z3181 u58 58) u64 64),Z401⟩,⟨(R u32 Z797 32),(R u101 Z2320 101),Z3546,(R u32 Z797 32)⟩,⟨(R u85 Z1156 85),(R (R Z2615 u52 52) u59 59),Z3791,(R u85 Z1156 85)⟩,⟨(R (R Z1525 u14 14) u29 29),Z2863,Z4134,(R (R Z1525 u14 14) u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1765,(R u57 Z2926 57),(R u1 Z45 1)⟩,⟨(R u12 Z521 12),(R u36 Z2029 36),Z3319,(R u12 Z521 12)⟩,⟨Z925,(R u63 Z2394 63),Z3641,Z925⟩,⟨Z1227,Z2682,Z3862,Z1227⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z3028 121),(R u65 Z118 65)⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u57 Z2080 57),Z3417,(R (R (R u12 Z591 12) u28 28) u44 44)⟩,⟨Z990,Z2462,Z3694,Z990⟩,⟨(R Z1336 u122 122),Z2773,Z3885,(R Z1336 u122 122)⟩⟩,⟨⟨Z179,(R u101 Z1934 101),(R Z3102 u122 122),Z179⟩,⟨(R u79 Z761 79),Z2222,Z3508,(R u79 Z761 79)⟩,⟨(R u21 Z1077 21),Z2560,Z3762,(R u21 Z1077 21)⟩,⟨(R u91 Z1429 91),(R u63 Z2811 63),Z4047,(R u91 Z1429 91)⟩⟩,⟨⟨Z405,(R u101 Z1987 101),(R Z3207 u122 122),Z405⟩,⟨(R u78 Z818 78),Z2343,Z3566,(R u78 Z818 78)⟩,⟨(R u85 Z1171 85),(R Z2620 u59 59),Z3820,(R u85 Z1171 85)⟩,⟨(R u78 Z1543 78),(R Z2883 u64 64),Z4146,(R u78 Z1543 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u32 (R u31 Z1608 31) 32),Z2889,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z450 65),(R u101 Z1998 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u65 Z450 65)⟩,⟨Z897,(R u78 Z2365 78),Z3613,Z897⟩,⟨(R u32 Z1199 32),Z2641,Z3828,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z68 65),Z1782,(R u121 Z2936 121),(R u65 Z68 65)⟩,⟨(R u91 (R u79 Z555 79) 91),Z2046,Z3327,(R u91 (R u79 Z555 79) 91)⟩,⟨Z936,(R u79 Z2415 79),Z3656,Z936⟩,⟨(R u121 Z1271 121),(R Z2696 u100 100),Z3873,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1895 101),Z3052,(R u65 Z130 65)⟩,⟨(R u78 Z704 78),Z2188,Z3433,(R u78 Z704 78)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2480,Z3722,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u91 Z1369 91),Z2791,Z3910,(R u91 Z1369 91)⟩⟩,⟨⟨(R u78 Z288 78),(R u101 Z1941 101),(R u121 Z3137 121),(R u78 Z288 78)⟩,⟨(R (R u79 Z773 79) u95 95),Z2276,Z3515,(R (R u79 Z773 79) u95 95)⟩,⟨(R u21 Z1085 21),(R Z2588 u122 122),Z3778,(R u21 Z1085 21)⟩,⟨(R u85 Z1493 85),Z2838,(R (R Z4120 u42 42) u106 106),(R u85 Z1493 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2908,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 Z473 12),(R u36 Z2016 36),Z3307,(R u12 Z473 12)⟩,⟨Z903,(R u78 Z2375 78),Z3617,Z903⟩,⟨(R Z1205 u23 23),Z2645,Z3833,(R Z1205 u23 23)⟩⟩,⟨⟨(R u1 Z91 1),Z1810,(R u121 Z2940 121),(R u1 Z91 1)⟩,⟨(R u12 Z566 12),Z2053,Z3337,(R u12 Z566 12)⟩,⟨(R u91 Z967 91),Z2435,Z3663,(R u91 Z967 91)⟩,⟨Z1305,Z2764,Z3878,Z1305⟩⟩,⟨⟨(R u12 Z155 12),(R u37 Z1907 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R u12 Z155 12)⟩,⟨(R u78 Z714 78),(R (R Z2195 u44 44) u59 59),Z3439,(R u78 Z714 78)⟩,⟨Z1040,Z2485,Z3747,Z1040⟩,⟨(R (R u91 Z1389 91) u95 95),Z2796,Z3916,(R (R u91 Z1389 91) u95 95)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1961 37),Z3158,(R Z349 u69 69)⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 Z2307 101),Z3522,(R u32 (R u12 Z794 12) 32)⟩,⟨(R u85 Z1109 85),(R Z2593 u122 122),Z3786,(R u85 Z1109 85)⟩,⟨(R u32 Z1513 32),(R (R Z2858 u117 117) u127 127),Z4125,(R u32 Z1513 32)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1737 u33 33) u42 42),(R u57 Z2923 57),(R u1 Z40 1)⟩,⟨(R (R Z509 u76 76) u106 106),(R u36 Z2023 36),(R (R Z3315 u96 96) u127 127),(R (R Z509 u76 76) u106 106)⟩,⟨Z922,Z2387,Z3632,Z922⟩,⟨Z1220,Z2677,Z3859,Z1220⟩⟩,⟨⟨(R u1 Z104 1),(R u36 Z1825 36),(R u121 Z2944 121),(R u1 Z104 1)⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R Z2060 u100 100),Z3397,(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨(R u91 Z982 91),(R (R Z2458 u44 44) u64 64),Z3670,(R u91 Z982 91)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2768,Z3882,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u36 Z160 36),(R u37 Z1913 37),(R Z3099 u122 122),(R u36 Z160 36)⟩,⟨(R u78 Z721 78),Z2219,Z3501,(R u78 Z721 78)⟩,⟨(R u85 Z1062 85),(R u57 Z2490 57),Z3759,(R u85 Z1062 85)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z2802 u117 117),Z4031,(R (R u91 Z1393 91) u95 95)⟩⟩,⟨⟨Z402,(R u37 Z1972 37),Z3193,Z402⟩,⟨(R u79 (R u78 Z805 78) 79),Z2325,Z3557,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1159 85),(R (R Z2616 u52 52) u59 59),Z3792,(R u85 Z1159 85)⟩,⟨(R u78 Z1532 78),Z2875,Z4137,(R u78 Z1532 78)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u36 Z1770 36),(R u57 Z2927 57),(R u65 Z63 65)⟩,⟨(R (R Z538 u15 15) u27 27),(R u36 Z2030 36),Z3321,(R (R Z538 u15 15) u27 27)⟩,⟨Z927,(R u63 Z2399 63),Z3649,Z927⟩,⟨Z1235,Z2684,Z3863,Z1235⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 (R u91 Z3029 91) 121),(R u65 Z126 65)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u121 Z2102 121),Z3425,(R u79 (R u78 Z645 78) 79)⟩,⟨Z1001,Z2466,Z3716,Z1001⟩,⟨(R Z1337 u122 122),(R Z2776 u53 53),Z3886,(R Z1337 u122 122)⟩⟩,⟨⟨Z247,(R u101 Z1935 101),Z3105,Z247⟩,⟨(R u79 Z763 79),Z2255,Z3509,(R u79 Z763 79)⟩,⟨(R u21 Z1078 21),(R (R Z2562 u52 52) u58 58),Z3763,(R u21 Z1078 21)⟩,⟨(R (R Z1446 u76 76) u96 96),Z2812,(R (R Z4114 u42 42) u106 106),(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1988 101),(R Z3209 u122 122),(R u1 Z408 1)⟩,⟨Z883,(R (R Z2351 u14 14) u42 42),Z3568,Z883⟩,⟨Z1182,Z2627,Z3821,Z1182⟩,⟨Z1544,(R (R Z2884 u52 52) u64 64),Z4162,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 (R u31 Z1609 31) 32),Z2895,(R u65 Z19 65)⟩,⟨Z455,(R u101 Z1999 101),Z3301,Z455⟩,⟨Z898,Z2369,Z3614,Z898⟩,⟨(R u32 Z1200 32),Z2642,Z3829,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z69 65),Z1785,(R u121 Z2937 121),(R u65 Z69 65)⟩,⟨(R u79 Z556 79),Z2047,Z3328,(R u79 Z556 79)⟩,⟨Z946,(R u79 Z2417 79),Z3658,Z946⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2698 u100 100),Z3874,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z141,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z141⟩,⟨(R u78 Z705 78),(R (R Z2191 u44 44) u59 59),Z3434,(R u78 Z705 78)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2482,Z3724,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u91 Z1375 91),Z2792,Z3911,(R u91 Z1375 91)⟩⟩,⟨⟨(R u79 Z331 79),Z1957,(R u121 Z3138 121),(R u79 Z331 79)⟩,⟨(R (R u79 Z774 79) u95 95),(R u37 Z2278 37),Z3517,(R (R u79 Z774 79) u95 95)⟩,⟨(R u85 Z1103 85),(R Z2589 u122 122),Z3780,(R u85 Z1103 85)⟩,⟨(R Z1496 u95 95),Z2839,(R (R Z4121 u42 42) u106 106),(R Z1496 u95 95)⟩⟩⟩,⟨⟨⟨Z35,Z1712,Z2909,Z35⟩,⟨(R (R Z484 u14 14) u42 42),(R u36 Z2017 36),(R (R Z3312 u96 96) u127 127),(R (R Z484 u14 14) u42 42)⟩,⟨(R Z906 u17 17),Z2382,Z3618,(R Z906 u17 17)⟩,⟨Z1214,Z2646,Z3835,Z1214⟩⟩,⟨⟨(R u1 Z92 1),Z1811,(R u121 Z2941 121),(R u1 Z92 1)⟩,⟨(R u12 Z567 12),Z2057,Z3339,(R u12 Z567 12)⟩,⟨(R u91 Z970 91),Z2437,Z3665,(R u91 Z970 91)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2765,Z3879,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u37 Z1908 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R u36 (R u12 Z156 12) 36)⟩,⟨(R u78 Z718 78),Z2205,Z3488,(R u78 Z718 78)⟩,⟨Z1041,Z2486,Z3749,Z1041⟩,⟨(R (R u91 Z1390 91) u95 95),Z2797,(R (R Z4023 u42 42) u106 106),(R (R u91 Z1390 91) u95 95)⟩⟩,⟨⟨Z379,(R u37 Z1969 37),(R (R Z3179 u58 58) u64 64),Z379⟩,⟨(R u12 Z795 12),(R u101 Z2313 101),Z3524,(R u12 Z795 12)⟩,⟨(R u85 Z1111 85),Z2594,Z3787,(R u85 Z1111 85)⟩,⟨(R u32 Z1515 32),Z2859,Z4129,(R u32 Z1515 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1757,(R u57 Z2924 57),(R u1 Z43 1)⟩,⟨Z512,Z2025,Z3317,Z512⟩,⟨Z923,(R u63 Z2388 63),Z3635,Z923⟩,⟨Z1221,Z2678,Z3860,Z1221⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R u121 Z2945 121) u122 122),(R u65 Z116 65)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z2064,Z3399,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R Z985 u81 81),(R (R Z2460 u44 44) u64 64),Z3680,(R Z985 u81 81)⟩,⟨Z1325,Z2770,Z3883,Z1325⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u37 Z1915 37),(R Z3100 u122 122),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u78 Z723 78),Z2220,Z3505,(R u78 Z723 78)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2516 121),Z3760,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u91 Z1422 91),(R Z2803 u117 117),Z4032,(R u91 Z1422 91)⟩⟩,⟨⟨Z403,(R u37 Z1974 37),(R Z3205 u122 122),Z403⟩,⟨(R u79 (R u78 Z807 78) 79),Z2329,Z3563,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1167 85),(R (R Z2618 u52 52) u59 59),Z3816,(R u85 Z1167 85)⟩,⟨Z1533,(R (R Z2880 u52 52) u64 64),Z4138,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u36 Z1773 36),(R u57 Z2928 57),(R u65 Z64 65)⟩,⟨(R u91 (R u79 Z550 79) 91),Z2031,Z3322,(R u91 (R u79 Z550 79) 91)⟩,⟨Z929,Z2409,Z3652,Z929⟩,⟨(R u57 Z1245 57),Z2686,Z3864,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z127 65),(R u37 Z1879 37),(R u121 Z3039 121),(R u65 Z127 65)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u121 Z2106 121),Z3427,(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1010 u28 28),Z2467,Z3718,(R Z1010 u28 28)⟩,⟨(R Z1338 u122 122),(R Z2777 u53 53),Z3900,(R Z1338 u122 122)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u101 Z1936 101),(R u63 (R u57 Z3106 57) 63),(R (R Z272 u5 5) u14 14)⟩,⟨(R u79 Z765 79),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3510,(R u79 Z765 79)⟩,⟨(R u21 Z1080 21),(R (R Z2563 u52 52) u58 58),Z3764,(R u21 Z1080 21)⟩,⟨(R u85 Z1481 85),(R u63 Z2814 63),(R (R Z4115 u42 42) u106 106),(R u85 Z1481 85)⟩⟩,⟨⟨(R u1 Z421 1),(R u101 Z1995 101),(R Z3210 u122 122),(R u1 Z421 1)⟩,⟨Z894,(R (R Z2354 u14 14) u42 42),Z3569,Z894⟩,⟨(R u32 Z1193 32),Z2630,Z3823,(R u32 Z1193 32)⟩,⟨(R u78 Z1545 78),(R (R Z2885 u52 52) u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 (R u31 Z1614 31) 32),Z2906,(R u65 Z21 65)⟩,⟨Z459,(R u101 Z2000 101),Z3302,Z459⟩,⟨Z899,(R u78 Z2370 78),Z3615,Z899⟩,⟨Z1201,Z2643,Z3830,Z1201⟩⟩,⟨⟨(R u65 Z70 65),(R Z1791 u33 33),(R u121 Z2938 121),(R u65 Z70 65)⟩,⟨(R u91 (R u79 Z557 79) 91),Z2051,Z3331,(R u91 (R u79 Z557 79) 91)⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R u79 Z2421 79),Z3660,(R (R (R Z957 u17 17) u23 23) u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z2699 u100 100),Z3875,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨(R u12 Z149 12),Z1905,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R u12 Z149 12)⟩,⟨(R u78 Z706 78),(R (R Z2193 u44 44) u59 59),Z3436,(R u78 Z706 78)⟩,⟨Z1038,Z2483,Z3742,Z1038⟩,⟨(R u91 Z1381 91),Z2793,Z3914,(R u91 Z1381 91)⟩⟩,⟨⟨(R u79 Z334 79),(R u37 Z1959 37),(R u121 Z3150 121),(R u79 Z334 79)⟩,⟨(R (R u79 Z775 79) u95 95),(R u37 Z2281 37),Z3519,(R (R u79 Z775 79) u95 95)⟩,⟨(R u85 Z1107 85),(R Z2591 u122 122),Z3783,(R u85 Z1107 85)⟩,⟨Z1500,Z2851,(R (R Z4122 u42 42) u106 106),Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u36 Z1724 36),Z2910,(R u1 Z37 1)⟩,⟨(R u78 Z491 78),Z2019,(R (R Z3313 u96 96) u127 127),(R u78 Z491 78)⟩,⟨(R Z908 u17 17),Z2383,Z3619,(R Z908 u17 17)⟩,⟨Z1215,Z2674,Z3854,Z1215⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1813 u97 97) u100 100),(R u121 Z2942 121),(R u1 Z102 1)⟩,⟨(R u12 Z570 12),(R Z2058 u100 100),Z3341,(R u12 Z570 12)⟩,⟨(R u91 Z971 91),Z2444,Z3666,(R u91 Z971 91)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2766,Z3880,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u12 Z158 12),(R u37 Z1910 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R u12 Z158 12)⟩,⟨(R u78 Z719 78),Z2217,Z3491,(R u78 Z719 78)⟩,⟨(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53),Z2487,Z3756,(R (R (R (R u21 (R (R Z1059 u5 5) u17 17) 21) u23 23) u29 29) u53 53)⟩,⟨(R u91 Z1391 91),Z2798,Z4024,(R u91 Z1391 91)⟩⟩,⟨⟨Z400,(R u37 Z1970 37),(R (R Z3180 u58 58) u64 64),Z400⟩,⟨(R u32 (R u12 Z796 12) 32),(R u101 Z2316 101),Z3525,(R u32 (R u12 Z796 12) 32)⟩,⟨(R u85 Z1112 85),Z2613,Z3789,(R u85 Z1112 85)⟩,⟨Z1518,Z2862,Z4131,Z1518⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1760 u97 97) u100 100) u106 106),(R u57 Z2925 57),(R u1 Z44 1)⟩,⟨(R u12 Z516 12),(R u36 Z2028 36),Z3318,(R u12 Z516 12)⟩,⟨Z924,(R u63 Z2390 63),Z3639,Z924⟩,⟨Z1224,Z2680,Z3861,Z1224⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z3027 121),(R u65 Z117 65)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u57 Z2076 57),Z3415,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨Z989,(R (R Z2461 u44 44) u64 64),Z3689,Z989⟩,⟨Z1328,Z2771,Z3884,Z1328⟩⟩,⟨⟨Z173,(R u101 Z1932 101),(R Z3101 u122 122),Z173⟩,⟨(R u79 Z757 79),Z2221,Z3506,(R u79 Z757 79)⟩,⟨Z1076,Z2541,Z3761,Z1076⟩,⟨(R u91 Z1424 91),Z2806,(R (R Z4039 u42 42) u106 106),(R u91 Z1424 91)⟩⟩,⟨⟨Z404,Z1983,(R Z3206 u122 122),Z404⟩,⟨(R u79 Z812 79),Z2332,Z3564,(R u79 Z812 79)⟩,⟨(R u85 Z1168 85),(R (R Z2619 u52 52) u59 59),Z3817,(R u85 Z1168 85)⟩,⟨(R u78 Z1536 78),(R (R Z2881 u52 52) u64 64),Z4145,(R u78 Z1536 78)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u36 Z1774 36),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z65 65)⟩,⟨(R u79 Z551 79),Z2035,Z3323,(R u79 Z551 79)⟩,⟨(R Z930 u81 81),(R u79 Z2412 79),Z3653,(R Z930 u81 81)⟩,⟨(R (R (R Z1256 u17 17) u27 27) u29 29),Z2688,Z3866,(R (R (R Z1256 u17 17) u27 27) u29 29)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 (R u91 Z3040 91) 121),(R u65 Z128 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z2112 u97 97) u106 106),Z3430,(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2474,Z3719,(R (R Z1011 u28 28) u52 52)⟩,⟨(R Z1339 u122 122),(R Z2778 u53 53),(R (R Z3907 u42 42) u106 106),(R Z1339 u122 122)⟩⟩,⟨⟨(R u78 Z284 78),(R u101 Z1937 101),(R u57 Z3111 57),(R u78 Z284 78)⟩,⟨(R (R u79 Z771 79) u95 95),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3512,(R (R u79 Z771 79) u95 95)⟩,⟨(R u21 Z1081 21),(R (R Z2565 u52 52) u58 58),Z3775,(R u21 Z1081 21)⟩,⟨(R u85 Z1482 85),(R u63 Z2823 63),(R (R Z4116 u42 42) u106 106),(R u85 Z1482 85)⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1996 101),(R u63 (R u31 Z3226 31) 63),(R u65 Z434 65)⟩,⟨Z895,Z2358,Z3570,Z895⟩,⟨(R u32 Z1196 32),Z2636,Z3825,(R u32 Z1196 32)⟩,⟨(R u78 Z1546 78),Z2887,(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
