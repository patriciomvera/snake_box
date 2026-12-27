import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s2676027 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9664225296) (lf 155653) (lf 155653)) (lf 26940786663433) (lf 14430036103) (lf 61029942616135)) (node (node (lf 1207006484530044932) (lf 12885450816) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11879702695) (lf 7449862223) (lf 1007699)) (node (lf 1237015) (lf 9002857885867424759956) (lf 9002984002601856041108) (lf 9335178535360133824700)) (node (lf 1297089473536073744) (lf 1564735) (lf 14832804045) (lf 3309885))) (node (node (node (lf 1409392645) (lf 12886237248) (lf 1409392645) (lf 1409392645)) (lf 828755251310133384) (lf 114362498449544) (lf 1108012517094375590)) (node (node (lf 13892706439) (lf 15033983072) (lf 13892706439) (lf 13892706439)) (lf 26941055115281) (lf 53331750412305) (lf 2056403)) (node (lf 1476558856) (lf 136352328261812) (lf 9076798001593970114710) (lf 3293443)) (node (lf 1351843) (lf 35738289143840) (lf 15101321431) (lf 3260747))) (node (node (node (lf 2617319431) (lf 1925155) (lf 2617319431) (lf 2617319431)) (lf 1433763) (lf 1925325) (lf 1941613)) (node (node (lf 1543675923) (lf 14227955796) (lf 1543675923) (lf 1543675923)) (lf 11879686289) (lf 1843409) (lf 16712130791)) (node (lf 12684845197) (lf 16845889723) (lf 8255168603) (lf 3244315)) (node (lf 95119098552453) (lf 680003) (lf 8302034753247350751392) (lf 3293533))) (node (node (node (lf 7305658333200028598407) (lf 11275165736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992677) (lf 14832771277) (lf 7449927727)) (node (node (lf 3556941843) (lf 138553498501216) (lf 3556941843) (lf 3556941843)) (lf 1482805) (lf 14430134419) (lf 16980599003)) (node (lf 14966546583) (lf 106115557187765) (lf 12839366271999406669900) (lf 3162411)) (node (lf 6912548903) (lf 15369543813) (lf 59930162274341) (lf 3309933)))) (node (node (node (node (lf 1106053) (lf 123154966773776) (lf 1106053) (lf 1106053)) (lf 468396903785332744) (lf 127008023044231) (lf 56631493189671)) (node (node (lf 112711552868493) (lf 123158187999296) (lf 112711552868493) (lf 112711552868493)) (lf 12819226791) (lf 14027448519) (lf 679987)) (node (lf 5838659591) (lf 4228276247) (lf 52232641372183) (lf 8255168575)) (node (lf 12953329809) (lf 532543) (lf 1826911) (lf 3195205))) (node (node (node (lf 4630814725) (lf 1597603) (lf 4630814725) (lf 4630814725)) (lf 368675) (lf 647245) (lf 66527500754985)) (node (node (lf 44533509398537) (lf 15436636262) (lf 44533509398537) (lf 44533509398537)) (lf 11215841098488869093392) (lf 15101206735) (lf 1728691)) (node (lf 155035032051730) (lf 4228358203) (lf 15101272279) (lf 3227913)) (node (lf 1351717) (lf 106115691389105) (lf 1008928926708973774) (lf 3211601))) (node (node (node (lf 2617434119) (lf 16644333688) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 1794243) (lf 13429788191944845393964)) (node (node (lf 5570224147) (lf 123159664394326) (lf 5570224147) (lf 5570224147)) (lf 12953460881) (lf 1728595) (lf 136905708437720)) (node (lf 14832279693) (lf 1548349) (lf 16846135515) (lf 3211553)) (node (lf 125905424130181) (lf 1728707) (lf 1013430876934635680) (lf 3293535))) (node (node (node (lf 1140924421) (lf 105565196386356) (lf 1140924421) (lf 1140924421)) (lf 15906218125) (lf 13758931085) (lf 16040911023)) (node (node (lf 5704425477) (lf 136354743648356) (lf 5704425477) (lf 5704425477)) (lf 32988906012692) (lf 51132995624981) (lf 2072701)) (node (lf 14966841495) (lf 139100906021045) (lf 139103322218715) (lf 3309867)) (node (lf 6912532487) (lf 125908377182341) (lf 486444291670442020) (lf 3244399)))) (node (node (node (node (lf 1597575) (lf 15771762704) (lf 1597575) (lf 1597575)) (lf 101716168335525) (lf 14564335815) (lf 468430992672604198)) (node (node (lf 918828891648401540) (lf 15772155968) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 14966972615) (lf 2007267)) (node (lf 14429642899) (lf 4161159190) (lf 51682885550102) (lf 8188051518)) (node (lf 15100813457) (lf 12953575611) (lf 6510338135) (lf 3342661))) (node (node (node (lf 10000375941) (lf 14362632278) (lf 10000375941) (lf 10000375941)) (lf 483375) (lf 647235) (lf 893035)) (node (node (lf 114908697043081) (lf 16643981379) (lf 114908697043081) (lf 114908697043081)) (lf 106114751783057) (lf 123709085573265) (lf 16712114389)) (node (lf 1532059) (lf 4228341787) (lf 136904298930389) (lf 3244301)) (node (lf 55528894308389) (lf 869299194305118384) (lf 53332689952801) (lf 3342673))) (node (node (node (lf 11208302727) (lf 105564391079976) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 5436448837) (lf 16980484301)) (node (node (lf 12013707411) (lf 15772336214) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 6107619411) (lf 136905708208312)) (node (lf 990879889287708812) (lf 35738221977645) (lf 1810525) (lf 3227941)) (node (lf 6641602578041397330052) (lf 55531042021381) (lf 15504023779) (lf 3309923))) (node (node (node (lf 92918464454791) (lf 117659824472116) (lf 92918464454791) (lf 92918464454791)) (lf 4228259887) (lf 8707854109071898083468) (lf 15906513073)) (node (node (lf 12147925139) (lf 136354877866086) (lf 12147925139) (lf 12147925139)) (lf 103916265447589) (lf 50583239802900) (lf 68727664771132)) (node (lf 999903581619568790) (lf 139101174472885) (lf 16980353243) (lf 3244337)) (node (lf 127004935774343) (lf 47834057990151) (lf 1099008066820260036) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (lf 101716168319113) (lf 14564237449) (lf 131407143297191)) (node (node (lf 11745239183) (lf 14228676692) (lf 11745239183) (lf 11745239183)) (lf 35737416622121) (lf 14966972559) (lf 2023651)) (node (lf 1543675913) (lf 136902151184565) (lf 8191327264458147414166) (lf 3195139)) (node (lf 303139) (lf 35738356260913) (lf 12913153249393756520526) (lf 3342663))) (node (node (node (lf 13221666949) (lf 15302156388) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 12175328519692063703106) (lf 1941739)) (node (node (lf 7674638256168252850316) (lf 117661971955796) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 14027432081) (lf 16980549813)) (node (lf 12550627475) (lf 12685107379) (lf 1794139) (lf 3326223)) (node (lf 88253503491431971867082756) (lf 869298094524989600) (lf 53332622835744) (lf 3293523))) (node (node (node (lf 13355835527) (lf 117659019165736) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 7315497029) (lf 139104127590573)) (node (node (lf 12013756563) (lf 126458870415456) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 14430150867) (lf 8389615707)) (node (lf 990895282853150860) (lf 11658630518499585720364) (lf 53332555767885) (lf 3211559)) (node (lf 1368103) (lf 15369609413) (lf 59930162520101) (lf 3342697))) (node (node (node (lf 9731907717) (lf 12080472116) (lf 9731907717) (lf 9731907717)) (lf 7449468967) (lf 7449747535) (lf 130857723101360)) (node (node (lf 14295408773) (lf 16912449643) (lf 14295408773) (lf 14295408773)) (lf 134702859460773) (lf 121510330671253) (lf 1139548161054703836)) (node (lf 4362346513) (lf 12685058221) (lf 139103322218701) (lf 3178813)) (node (lf 1384489) (lf 14430101703) (lf 9003074083391570215076) (lf 10939924496))))) (node (node (node (node (node (lf 286725) (lf 13087408144) (lf 286725) (lf 286725)) (lf 26940786647049) (lf 15503777927) (lf 61029942616103)) (node (node (lf 9731940485) (lf 13087801408) (lf 9731940485) (lf 9731940485)) (lf 12819243183) (lf 6375989263) (lf 1007667)) (node (lf 188435) (lf 9002839869819446395028) (lf 9003002017000365523092) (lf 1139544861982818492)) (node (lf 1319057) (lf 4362592315) (lf 16980353237) (lf 3326269))) (node (node (node (lf 2483134469) (lf 548899) (lf 2483134469) (lf 2483134469)) (lf 828759099802173576) (lf 118760544960648) (lf 1108016365720617126)) (node (node (lf 13892968591) (lf 15301640259) (lf 13892968591) (lf 13892968591)) (lf 35737416605713) (lf 53331750395921) (lf 2056371)) (node (lf 2147663880) (lf 136351858458792) (lf 123709622509781) (lf 3326211)) (node (lf 1368227) (lf 35738289045536) (lf 15101321423) (lf 3293515))) (node (node (node (lf 4764803079) (lf 1335403) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 1695939) (lf 68726792429645)) (node (node (lf 1812111379) (lf 15772319828) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 15101206673) (lf 16712130775)) (node (lf 14832328845) (lf 12550824091) (lf 6376087579) (lf 3277083)) (node (lf 125905692598437) (lf 811075) (lf 1013431976714764448) (lf 3342685))) (node (node (node (lf 1122313) (lf 15771959336) (lf 1122313) (lf 1122313)) (lf 11611185293) (lf 15906513101) (lf 7449731119)) (node (node (lf 5704425491) (lf 126459138850916) (lf 5704425491) (lf 5704425491)) (lf 33538661834789) (lf 14698569875) (lf 16980598971)) (node (lf 12819062927) (lf 12953559227) (lf 12839492374438441861196) (lf 3195179)) (node (lf 56627600613383) (lf 125908377247941) (lf 486445941139456068) (lf 3342701)))) (node (node (node (node (lf 1335429) (lf 125353990062096) (lf 1335429) (lf 1335429)) (lf 468400752277372936) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 11610988677) (lf 125357211287616) (lf 11610988677) (lf 11610988677)) (lf 11745419407) (lf 14966989007) (lf 67076786634802)) (node (lf 712727) (lf 3422871575) (lf 51682885648454) (lf 7449862207)) (node (lf 15100813457) (lf 4362592303) (lf 53332690034775) (lf 3227973))) (node (node (node (lf 10000343173) (lf 14227767331) (lf 10000343173) (lf 10000343173)) (lf 483373) (lf 630851) (lf 66527500738601)) (node (node (lf 1771031555610981269512) (lf 876611) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 11215908654132681342992) (lf 1712335) (lf 9224480056518695862450)) (node (lf 155037179535378) (lf 4094124083) (lf 136904298930391) (lf 3293449)) (node (lf 29140078370853) (lf 106115557171377) (lf 1843297) (lf 3244369))) (node (node (node (lf 4764917767) (lf 16912449571) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 1925339) (lf 16980484325)) (node (node (lf 3025491222364862709779) (lf 125358687682646) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7084346957107568115856) (lf 5839167571) (lf 136905708437688)) (node (lf 14832607381) (lf 35738222026805) (lf 14832853147) (lf 3293473)) (node (lf 99517413499013) (lf 1859779) (lf 1859683) (lf 3318163))) (node (node (node (lf 2751537157) (lf 12080144436) (lf 2751537157) (lf 2751537157)) (lf 8707709976289488437388) (lf 15906611405) (lf 16040714415)) (node (node (lf 5704687637) (lf 138553766936676) (lf 5704687637) (lf 5704687637)) (lf 29140413874196) (lf 46734814781461) (lf 68726792364093)) (node (lf 14966841487) (lf 16980091067) (lf 15101305051) (lf 3326251)) (node (lf 88859811084653856798556166) (lf 8412670172895966150788) (lf 486445941139210276) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 136349106503696) (lf 1335443) (lf 1335443)) (lf 101716705222823) (lf 14564253833) (lf 495453140528185382)) (node (node (lf 1216014783430647814) (lf 136352327729216) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040452239) (lf 16040714439) (lf 2007251)) (node (lf 14429642887) (lf 3355754518) (lf 423386199232135190) (lf 7382745150)) (node (lf 15101075617) (lf 12953575599) (lf 6510338127) (lf 3211591))) (node (node (node (lf 11074117765) (lf 15033172003) (lf 11074117765) (lf 11074117765)) (lf 876591) (lf 745551) (lf 909419)) (node (node (lf 97317584773257) (lf 16644595832) (lf 97317584773257) (lf 97317584773257)) (lf 12953460911) (lf 14027448465) (lf 16712114357)) (node (lf 1794203) (lf 8254906427) (lf 16711885013) (lf 3260685)) (node (lf 55528088969221) (lf 869299194305118368) (lf 53332555735073) (lf 3162451))) (node (node (node (lf 13355786375) (lf 11274838056) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 6241787981) (lf 16980484269)) (node (node (lf 14161191059) (lf 136353804124246) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 5839151123) (lf 136905573990584)) (node (lf 990895282853200020) (lf 68723839311925) (lf 53332555817045) (lf 3260709)) (node (lf 8412490009117514285188) (lf 11953868503918561476612) (lf 8634112179769926238370) (lf 3342691))) (node (node (node (lf 9731907719) (lf 123157382692916) (lf 9731907719) (lf 9731907719)) (lf 7449485359) (lf 1695823) (lf 15973843152)) (node (node (lf 14295408787) (lf 138553901154406) (lf 14295408787) (lf 14295408787)) (lf 103916265447573) (lf 46734747664404) (lf 68726725247036)) (node (lf 999903581619568782) (lf 12953559213) (lf 123709890928845) (lf 3260721)) (node (lf 127005338427527) (lf 56630687883271) (lf 1099008066820260004) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 12080021539) (lf 1409359877) (lf 1409359877)) (lf 101716705222793) (lf 14564335753) (lf 1108016365720846534)) (node (node (lf 13892722831) (lf 14362001475) (lf 13892722831) (lf 13892722831)) (lf 26941189333009) (lf 16040714383) (lf 2023635)) (node (lf 2214780937) (lf 136901614280873) (lf 9076798002144061571222) (lf 3227907)) (node (lf 319523) (lf 35738356260897) (lf 123710025195735) (lf 3162443))) (node (node (node (lf 13221798021) (lf 15435874339) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 1695949) (lf 1958123)) (node (node (lf 7674638256168252850312) (lf 123159530176596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686313) (lf 15101206733) (lf 16443547861)) (node (lf 14698373275) (lf 16845873339) (lf 6376104027) (lf 3178773)) (node (lf 88255274378863047984037892) (lf 1597507) (lf 53332488618016) (lf 3342675))) (node (node (node (lf 11208417415) (lf 123156577386536) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 7315628109) (lf 9298226494919463764140)) (node (node (lf 14161240211) (lf 15033262176) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 14698586323) (lf 8389615675)) (node (lf 10805797007) (lf 11658900736126696767532) (lf 68725987057749) (lf 3227943)) (node (lf 3154452519) (lf 13758931077) (lf 55531981545509) (lf 3178861))) (node (node (node (lf 11342520453) (lf 15772057652) (lf 11342520453) (lf 11342520453)) (lf 4228243471) (lf 6375989319) (lf 15973613744)) (node (node (lf 14295670933) (lf 16913358972) (lf 14295670933) (lf 14295670933)) (lf 134702322458773) (lf 9003002018649834406084) (lf 1139548161054703804)) (node (lf 6509830161) (lf 139100905971885) (lf 15101305037) (lf 3195197)) (node (lf 26940786663461) (lf 15503843527) (lf 1099008066820014244) (lf 92368640737296))))) (node (node (node (node (node (lf 286727) (lf 116557896908816) (lf 286727) (lf 286727)) (lf 216195324652584968) (lf 127008023109831) (lf 57731273252903)) (node (node (lf 11611021453) (lf 116561118134336) (lf 11611021453) (lf 11611021453)) (lf 11879702671) (lf 7449731087) (lf 811091)) (node (lf 5838659603) (lf 9002857884217955877012) (lf 9003002018649834291348) (lf 8255299679)) (node (lf 1581217) (lf 4362592315) (lf 16980353229) (lf 3350935))) (node (node (node (lf 2483200005) (lf 1597475) (lf 2483200005) (lf 2483200005)) (lf 828759099802157192) (lf 118761216065672) (lf 66527500755045)) (node (node (lf 927837190414786694) (lf 15302418532) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416572945) (lf 1513262256791076940) (lf 1859795)) (node (lf 2147647496) (lf 136352328261800) (lf 14564384981) (lf 3350935)) (node (lf 1466531) (lf 35738154827808) (lf 14967070935) (lf 3342667))) (node (node (node (lf 1543626759) (lf 1925283) (lf 1543626759) (lf 1543626759)) (lf 1925295) (lf 1794255) (lf 68726792429613)) (node (node (lf 5570207763) (lf 136353669906516) (lf 5570207763) (lf 5570207763)) (lf 12953460905) (lf 1712273) (lf 16577781975)) (node (lf 12684894357) (lf 16845856923) (lf 4501428942933745877018) (lf 3293467)) (node (lf 99517145063557) (lf 1614019) (lf 1013431976714698912) (lf 3211615))) (node (node (node (lf 1140924423) (lf 136350717116456) (lf 1140924423) (lf 1140924423)) (lf 15906218149) (lf 14832738501) (lf 13503516619794991923246)) (node (node (lf 46732801122323) (lf 15301697636) (lf 46732801122323) (lf 46732801122323)) (lf 33538661720085) (lf 1744981) (lf 16846119099)) (node (lf 12819030159) (lf 139101174472891) (lf 12839492372788973043788) (lf 3244331)) (node (lf 3154436103) (lf 117111747289221) (lf 486445941139456036) (lf 3162479)))) (node (node (node (node (lf 1597573) (lf 126453501706256) (lf 1597573) (lf 1597573)) (lf 468400752277356552) (lf 14027382981) (lf 495453140528414790)) (node (node (lf 13758472325) (lf 126456722931776) (lf 13758472325) (lf 13758472325)) (lf 16040452263) (lf 16040730831) (lf 2023669)) (node (lf 5838659603) (lf 4228177943) (lf 51682885648406) (lf 8188182622)) (node (lf 15101075617) (lf 516155) (lf 6510338139) (lf 3260741))) (node (node (node (lf 11074084997) (lf 14228414548) (lf 11074084997) (lf 11074084997)) (lf 876589) (lf 745549) (lf 1621353597059760168)) (node (node (lf 2951623176328392572936) (lf 1925187) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 106114751783081) (lf 14027448465) (lf 16980582645)) (node (lf 155037179789339) (lf 8254890043) (lf 16711885015) (lf 3326217)) (node (lf 55528357437477) (lf 106115557171361) (lf 53332690051153) (lf 3260753))) (node (node (node (lf 4765048839) (lf 16912769148) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 1053962173398220994) (lf 15906676941)) (node (node (lf 10134659219) (lf 126458199326806) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 6107603027) (lf 1121531563521802424)) (node (lf 14832607373) (lf 68723839311931) (lf 14967070875) (lf 3326241)) (node (lf 125906229502117) (lf 1613893) (lf 6913040483) (lf 3195235))) (node (node (node (lf 2751602697) (lf 13087703092) (lf 2751602697) (lf 2751602697)) (lf 1433647) (lf 14832738445) (lf 1076488969238724782)) (node (node (lf 46732801122309) (lf 15435915366) (lf 46732801122309) (lf 46732801122309)) (lf 32988905898004) (lf 51132995510293) (lf 68727664902236)) (node (lf 855771900466610318) (lf 106115557138605) (lf 139103053766869) (lf 3178801)) (node (lf 96218610196615) (lf 1630279) (lf 130307497681061) (lf 3309935)))) (node (node (node (node (lf 1597587) (lf 138548129792016) (lf 1597587) (lf 1597587)) (lf 101716168335497) (lf 14564335813) (lf 495452590436827174)) (node (node (lf 9731956871) (lf 138551351017536) (lf 9731956871) (lf 9731956871)) (lf 8781505959783715618958) (lf 13893165199) (lf 2007219)) (node (lf 117657878806662) (lf 4161060886) (lf 122610110882003) (lf 3162371)) (node (lf 123708011454609) (lf 105565935583406) (lf 6376087639) (lf 3227975))) (node (node (node (lf 13221601413) (lf 15033720928) (lf 13221601413) (lf 13221601413)) (lf 876603) (lf 745539) (lf 876643)) (node (node (lf 6493974569610265067656) (lf 16912449603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702673) (lf 15101206733) (lf 16980549861)) (node (lf 14698111123) (lf 4501284810151336230938) (lf 16711950553) (lf 3211535)) (node (lf 55528894341157) (lf 869299194305052832) (lf 53332622934096) (lf 3227987))) (node (node (node (lf 10134610055) (lf 13087604776) (lf 10134610055) (lf 10134610055)) (lf 7315234853) (lf 7315529805) (lf 15906480301)) (node (node (lf 10403111059) (lf 138552827412566) (lf 10403111059) (lf 10403111059)) (lf 483379) (lf 6107586579) (lf 2056315)) (node (lf 990895282853200012) (lf 68723839311917) (lf 68725987057755) (lf 3309861)) (node (lf 8412526037914533249156) (lf 11953940561512599404548) (lf 1876069) (lf 3211625))) (node (node (node (lf 11342520455) (lf 125356405981236) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 5436465223) (lf 15973843120)) (node (node (lf 117110136283283) (lf 16643981419) (lf 117110136283283) (lf 117110136283283)) (lf 101716973625493) (lf 50583239688212) (lf 139105067180253)) (node (lf 999903581619536014) (lf 139101174472877) (lf 139103322218709) (lf 3309873)) (node (lf 783718705347707014) (lf 12027664488512300269574) (lf 1062975421309026468) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 12080930868) (lf 2483101701) (lf 2483101701)) (lf 828759099802173604) (lf 118761216065732) (lf 1108016365720846502)) (node (node (lf 113811198713999) (lf 14362894422) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622097) (lf 8781650092566125265038) (lf 2023603)) (node (lf 2214764553) (lf 136902151184553) (lf 9076770979996205891734) (lf 3252619)) (node (lf 417827) (lf 35738356162593) (lf 15101321435) (lf 3195211))) (node (node (node (lf 1105927) (lf 15436374118) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 1679555) (lf 1925347)) (node (node (lf 7674638256168252833928) (lf 125358553464916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751766673) (lf 123709085556881) (lf 16443547829)) (node (lf 14832378011) (lf 12819325107) (lf 6241869907) (lf 3227925)) (node (lf 88255274414894044026257412) (lf 565315) (lf 123710025212065) (lf 3178845))) (node (node (node (lf 13355901063) (lf 125355600674856) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 6241755149) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 15772418144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824083) (lf 14295916691) (lf 1007707)) (node (lf 14966595739) (lf 11658900734477227950124) (lf 68725987057741) (lf 3309863)) (node (lf 56628003282983) (lf 15369674949) (lf 59930430971973) (lf 3195245))) (node (node (node (lf 11342585993) (lf 136351522422836) (lf 11342585993) (lf 11342585993)) (lf 7449600047) (lf 7449731143) (lf 15839396016)) (node (node (lf 117110136283269) (lf 138555109113976) (lf 117110136283269) (lf 117110136283269)) (lf 6936804533563976614036) (lf 8117540287063797563540) (lf 1139548161054572732)) (node (lf 6510092321) (lf 16980091061) (lf 16980386013) (lf 3244349)) (node (lf 22542605918217) (lf 13893165191) (lf 1892455) (lf 98965710602256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117657408552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277372964) (lf 118211393151111) (lf 61029808365607)) (node (node (lf 13758505101) (lf 117660629778496) (lf 13758505101) (lf 13758505101)) (lf 16040468655) (lf 4058707078566841466894) (lf 811059)) (node (lf 188423) (lf 9002857885867424645268) (lf 1761367) (lf 8255299647)) (node (lf 1843361) (lf 4362592303) (lf 9298167940976811344076) (lf 3178821))) (node (node (node (lf 4630683653) (lf 1335363) (lf 4630683653) (lf 4630683653)) (lf 385069) (lf 118761216049288) (lf 57731273498665)) (node (node (lf 1187857) (lf 15435874371) (lf 1187857) (lf 1187857)) (lf 11215908654132681343016) (lf 1513254010252525584) (lf 1859763)) (node (lf 1269787) (lf 1531963) (lf 136903762043093) (lf 3178761)) (node (lf 1859747) (lf 106115691421881) (lf 14967038159) (lf 3178833))) (node (node (node (lf 4764852231) (lf 16643981347) (lf 4764852231) (lf 4764852231)) (lf 1532067) (lf 1925327) (lf 13429720636300764741676)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (lf 11879653521) (lf 15101206673) (lf 2039929)) (node (lf 12684796045) (lf 9224227824150620029082) (lf 14967087323) (lf 3326235)) (node (lf 125906229469349) (lf 1630403) (lf 1013431976446263456) (lf 3244383))) (node (node (node (lf 2751537159) (lf 138549740404776) (lf 2751537159) (lf 2751537159)) (lf 15906349229) (lf 15906480325) (lf 16040911055)) (node (node (lf 3556941829) (lf 15772450916) (lf 3556941829) (lf 3556941829)) (lf 32988906012708) (lf 51132995625029) (lf 1135045110511911098)) (node (lf 14966513807) (lf 12685107381) (lf 123709890978005) (lf 3260715)) (node (lf 6912598055) (lf 125907840311429) (lf 468429893160960036) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 9664552976) (lf 1335431) (lf 1335431)) (lf 97318121824421) (lf 14564253893) (lf 495453140528414758)) (node (node (lf 13758734477) (lf 12885778496) (lf 13758734477) (lf 13758734477)) (lf 12819226767) (lf 14027448463) (lf 2056437)) (node (lf 5838659591) (lf 4161159206) (lf 47834259308566) (lf 8188182590)) (node (lf 12953329809) (lf 516143) (lf 53332690001999) (lf 3293509))) (node (node (node (lf 13221568645) (lf 14362001443) (lf 13221568645) (lf 13221568645)) (lf 385059) (lf 876621) (lf 1621361843598311464)) (node (node (lf 2951695233922430500872) (lf 1597547) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879702697) (lf 15101206735) (lf 16712114405)) (node (lf 1269907) (lf 4228341811) (lf 15101272277) (lf 3178765)) (node (lf 29139809902597) (lf 7121298999747529801888) (lf 53332690051105) (lf 3293521))) (node (node (node (lf 10134560903) (lf 98967321215016) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 1679437) (lf 15906676909)) (node (node (lf 10403094675) (lf 14362173526) (lf 10403094675) (lf 10403094675)) (lf 434227) (lf 5704933395) (lf 1121531563521802424)) (node (lf 846764701211852940) (lf 68723570860085) (lf 9224371956933029675162) (lf 3178789)) (node (lf 125906229436549) (lf 55531042086981) (lf 106993846205060452603936802) (lf 3228003))) (node (node (node (lf 9740061023700435124228) (lf 116560312827956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719399) (lf 15906480269) (lf 16040960209)) (node (node (lf 10182981059645083369476) (lf 15772467302) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 99517816152213) (lf 50583239802948) (lf 68727664902204)) (node (lf 999887088542466190) (lf 12953559221) (lf 14832853205) (lf 3211569)) (node (lf 127005338443943) (lf 56630687948871) (lf 130307497435301) (lf 3342703)))) (node (node (node (node (lf 873787397950718084) (lf 11274616867) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222821) (lf 14027366537) (lf 127008828350631)) (node (node (lf 96216999387271) (lf 14227767363) (lf 96216999387271) (lf 96216999387271)) (lf 1450033) (lf 16040845519) (lf 2056439)) (node (lf 2214780949) (lf 106115288703145) (lf 9076798002144061571270) (lf 3187075)) (node (lf 1335331) (lf 1581121) (lf 6376054863) (lf 3293511))) (node (node (node (lf 11074183301) (lf 15301640227) (lf 11074183301) (lf 11074183301)) (lf 10994736881380318609442) (lf 876635) (lf 1007723)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766697) (lf 1712333) (lf 16980549845)) (node (lf 14698373275) (lf 12819341499) (lf 1117015867454570708) (lf 3244303)) (node (lf 55528894275589) (lf 869299194036617376) (lf 53332622934048) (lf 3277139))) (node (node (node (lf 11208351879) (lf 116559507521576) (lf 11208351879) (lf 11208351879)) (lf 4094009357) (lf 6241755205) (lf 139104127590605)) (node (node (lf 12013723795) (lf 125359358771296) (lf 12013723795) (lf 12013723795)) (lf 417811) (lf 102157552558725185994768402) (lf 1024123)) (node (lf 990895282450497676) (lf 68723570810925) (lf 68725718605909) (lf 3326245)) (node (lf 8412526040113556504708) (lf 14295867589) (lf 59930162520133) (lf 3228009))) (node (node (node (lf 92918464454789) (lf 126455917625396) (lf 92918464454789) (lf 92918464454789)) (lf 3154436111) (lf 6376005711) (lf 130857723101360)) (node (node (lf 12147925125) (lf 16644923512) (lf 12147925125) (lf 12147925125)) (lf 103915996881045) (lf 121510599237829) (lf 139104127525053)) (node (lf 1318945) (lf 16980123837) (lf 15101305045) (lf 3326257)) (node (lf 1035923583015338118) (lf 12027736546106338197510) (lf 1099004218327990436) (lf 9663963152)))) (node (node (node (node (lf 4630585349) (lf 12885426211) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 972891882010476680) (lf 1071983720075411622)) (node (node (lf 11745222791) (lf 15033172035) (lf 11745222791) (lf 11745222791)) (lf 35737416605737) (lf 1712209) (lf 2056419)) (node (lf 2147663892) (lf 105565532881064) (lf 9076798002144061472918) (lf 3260675)) (node (lf 811043) (lf 35738289143856) (lf 123710025162959) (lf 3244363))) (node (node (node (lf 1543577607) (lf 876579) (lf 1543577607) (lf 1543577607)) (lf 1925293) (lf 1794253) (lf 2056427)) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (lf 12953460909) (lf 14027432081) (lf 16443416757)) (node (lf 10403094669) (lf 12819325083) (lf 6376087635) (lf 3277077)) (node (lf 99517413531813) (lf 581699) (lf 1013431976714764496) (lf 3277149))) (node (node (node (lf 13356032135) (lf 126455112319016) (lf 13356032135) (lf 13356032135)) (lf 15906250925) (lf 14027432133) (lf 7449927759)) (node (node (lf 1220629) (lf 136354475212896) (lf 1220629) (lf 1220629)) (lf 837768498751226002) (lf 14698602707) (lf 1007675)) (node (lf 10805764239) (lf 11658900736126696718380) (lf 68725718556749) (lf 3326247)) (node (lf 2751782919) (lf 14295801989) (lf 57731139018789) (lf 3244397))) (node (node (node (lf 756683911430455428) (lf 138550545711156) (lf 756683911430455428) (lf 756683911430455428)) (lf 4058562945784431820814) (lf 5302181903) (lf 1007715)) (node (lf 954862087049461892) (lf 9002857885867424759972) (lf 9003002018649834406036) (lf 1139548160517701820)) (node (lf 53330676293649) (lf 16980091053) (lf 139103053717709) (lf 3277117)) (node (lf 57727112241189) (lf 15503909063) (lf 57731273482279) (lf 105562780467216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47a47fc5830e01 0x1a54183490181d6 0x72c1bc82fd85fa 0x71417e430781ee) (w 0x1b5c388490381ee 0x241e265850c920b 0x24261308263029d 0x242e376868109dd)) (q (w 0x1272486c6810e21 0xa1c2d1817500ba 0x1afc1f5490f8506 0x1a3c37f49118d7a) (w 0x3ac17446ff8e06 0x17ea489c2cf0e07 0xc3a2fac5f50d22 0x6ec11b838f03b6))) (q (q (w 0x1c5c38e874f0eca 0x17ee00387150e36 0x1872149c2930149 0x47a48ac69d0d4e) (w 0x1a0c18849178216 0x168c2ce844c9233 0x2476344850c9237 0x13f6282869309f9)) (q (w 0xc42282c6a109fd 0x132c278491f859e 0xc1410c83009243 0x4bc078814e9247) (w 0x146434d851e924b 0x147e2cf83f90a33 0x3f4493c3df0a01 0x21fc32588749253)))) (q (q (q (w 0x231c32588bc9257 0x1acc35c88fc925b 0x24c634b86f8925f 0x24ce470818d1129) (w 0x24d61c883930491 0x21ba49bc5cd0c19 0x221249cc87d0a66 0x224a49dc8930a66)) (q (w 0x1b4249ec8df031a 0x1e72368c6d30d1a 0x13042df46d38fea 0x250635886c8927f) (w 0x1824a1c6c10d91 0x192c2f849458802 0x25261ff8620928f 0x146a4a5c3ff0a39))) (q (q (w 0x1a04386494d8b42 0x13ea4a8c50b129f 0x100428c495387ae 0x255e1c4871092ab) (w 0x235a4acc1f100c1 0x1a74180495b8c4a 0x257e15b824892bb 0x9de13d8277061d)) (q (w 0xee213dc3d709f9 0xb3c1754961858a 0x1acc356887e92c7 0x259e32586fe92cb) (w 0x25a635686b71189 0x21ba4b5c2c50ce9 0x1e8a4b6c6b90d6e 0x8dc21c87690f96))))) (q (q (q (q (w 0x25c616d830092df 0x11fe23f848512a1 0xbf24a8c401002d 0xdc437e4973837e) (w 0x8dc392876a92eb 0x25de26c84fe8ed7 0x1bf24bcc6870bcd 0x13fa4bdc37d0d72)) (q (w 0x10924bec5830d6e 0x9224bfc42308be 0x22cc00b498184b6 0x194437f48b39092) (w 0x14724c2c5851307 0x3cc27e49878802 0x140a4c4c3d70b02 0x71c1ee83050d52))) (q (q (w 0xc6c365498b8d7e 0x25461e38950931b 0x1bfa4c7c2c50449 0x132c27949918c82) (w 0x265636e87109327 0x153a4cbc64b0ce5 0x33c0b649998dc2 0x26762bc85be9337)) (q (w 0x8da4cfc68909e5 0x7c411147698ed2 0x268e2be897a9343 0x19ca4d2c4930cd9) (w 0x119422649a788ce 0x171c2e484910a8e 0x138c09a854e9353 0x194c15d867c826b)))) (q (q (q (w 0x26b634b86fc9357 0xc524d7c2c50445 0xb3c17449b18712 0x15262a486aa9367) (w 0x109a4dac58104f5 0x1bc24dbc49f00c6 0x16244ab49b98dae 0x26f61c483a29377)) (q (w 0x26e24dfc389061d 0x15342d449c186a6 0x15360ba816d0922 0x1aaa2d4c3dd0bed) (w 0x37c17649c38dca 0x271e25b8426938b 0x1a0c37849c987ae 0x273634482e89397))) (q (q (w 0x1f9a4e7c5910a15 0x19944e8c4390da6 0x2756341895693a7 0x1fc438d49d7937e) (w 0x276e003876513b3 0x27761b4837b0491 0x10e400389d90f3d 0x277e32086ee93b3)) (q (w 0x1e7a4f0c2cf05cd 0x19fc2f249e38fe2 0x279e26589ce93cb 0x27a609985710a9d) (w 0xc3a4f5c6570be1 0xdfc12449ed859e 0x6c42f349ef86d6 0x5bc19f839493e3)))))) (q (q (q (q (q (w 0x1c9439149f382ea 0x1c9606f84f48e47 0x178a4fac6410dd9 0x27d24fbc4ef0d0a) (w 0x3c44b849f98dae 0x27ee36a871092e3 0x4a24fec1b1040d 0xe244f640c38186)) (q (w 0x27fe32086748253 0xc3a500c6d70dda 0x7644df4a038d06 0x281e0d482ea940b) (w 0x25aa504c3530de1 0x104433d496b8c82 0x28360be85b69417 0xe044f64a0f90d2))) (q (q (w 0x284e32685f09423 0x283250ac0eb09e1 0xd241da4a178ab6 0x19ec12f86729433) (w 0x1ac429386c89437 0x19cc50d865a943b 0xa0410981f49437 0x28861a983a4943f)) (q (w 0x288e2c8810b0a21 0x68c0fa82811415 0x1b043648a2580be 0x84c5054a278c32) (w 0x1b043648619144e 0x21bc09488849453 0x28ae0ec831b063a 0x288414b89df0ce9)))) (q (q (q (w 0xb9a516c35302fa 0x6141da8a2f8692 0x7d41448281059e 0x28c642b81b10346) (w 0x2012519c5a50a35 0x19ec51082a5098a 0x28d414b8a20946b 0x215c518888502fa)) (q (w 0x1abc43788bd1456 0x17c51486b30d62 0x18645164a218c32 0xdcc49a4a298dae) (w 0x28ae0c283b9076e 0x92449a83630765 0x28b60c28a2b056e 0x28c646181a303de))) (q (q (w 0x81403682c91009 0x48a102c2970362 0x7641024a358202 0x18645188a0b10ae) (w 0x1abc45e8a29110a 0x1ac436886b310de 0x81651086c10d96 0xa5c510c17d1379)) (q (w 0x25ac4ff88691453 0x186435986d70dda 0x127c2dd496b8ab6 0x28c636b86ec93ff) (w 0x25ac36582131401 0x25ae2ad86190d82 0x263251bc9f50be5 0x1864500498d8d66))))) (q (q (q (q (w 0x1a042784a018ab6 0x28ee1a989129473 0x1b0436582131401 0x1b5c2ad8a089403) (w 0x28fe0c283b2947b 0x13d416785e105d5 0x28b2520c55b01d6 0x28b644588e7063a)) (q (w 0x1c6e38e871b000d 0x7bc0d18a411459 0x1b5c2ad86ed147a 0x1c764b58a010d5e) (w 0x13c24b5c6af146d 0x1abc2f84a018d12 0x29062ad8a00945b 0x6a40d8896b1195))) (q (q (w 0x185c1ff8a4105d6 0x3ac2ad86d71242 0xa041d84617840a 0x2804175496b8512) (w 0xa2414083b49403 0x185c1ff88589483 0x1c742ad80eb1242 0x5f40924617840a)) (q (w 0x19ec231865a9487 0x4c40b84a458cea 0xffc4f38870948f 0x1bc2524c3ed0d66) (w 0x1b40914a4b8692 0x185c5248a26949b 0xc52102c2050e3a 0x137c4e146178202)))) (q (q (q (w 0x270e3b587ee8e3b 0x1bb2513c101023d 0x7bc1244a4988b2 0x294607584f4949f) (w 0x8da529c0eb12c5 0x1a0c17449db93b6 0x2826504835301d6 0x8da52ac851109e)) (q (w 0x1a1c18747658eca 0x13c434086ec94af 0x296e33f85e294b3 0x10e252ec1770249) (w 0xd84124479f8f3e 0xde41b3824894bf 0x1bc2531c89114c3 0x153a532c4ef0d02))) (q (q (w 0x192c2f94a678266 0x29ae4cf82ea94d3 0xc02536c1830179 0x3ac1754a6f84c2) (w 0x29ce06c82de94e3 0x17ca53ac2cd0609 0x1a0c3884a778cb2 0x1c5c38a800694f3)) (q (w 0x25940d888ea8e2b 0x42c28747178d5e 0x235426583ed14f7 0x3ac4904a7d87fe) (w 0x132c53d4a7f8ab6 0x6640ce8a709503 0x2a162c485b69507 0x13ba543c06d100d))))))) (q (q (q (q (q (q (w 0x41c0914a89879a 0x29f61028a7c9517 0x287a546c0df023d 0x17c33d8a1f8346) (w 0x1b2420886cb0c32 0x29f63608a7d0d5a 0x2892547c4cb0a1d 0x1b04364861903de)) (q (w 0xe144e14a258d5a 0x1c34388827d0cca 0x282e50586c89387 0x17c0d18a2503e9) (w 0x84c3568a0a944b 0x1b043658619144a 0xb3c18946198d5a 0x289603181229417))) (q (q (w 0x2a4606f855109fd 0xc4a549c5330d9d 0x17da54ac50f0d12 0x16442db4a9787d2) (w 0x2a6e07381249533 0x186453e8205118d 0x18661a989de840b 0x54a53ec185075d)) (q (w 0x21405c4a9d825e 0x2a864e582e8953f 0x13f2551c10b1529 0x164442c4aa587d2) (w 0x2aa629986c8954f 0x2ab63608aab8d62 0xb341814205840a 0x2ac60998152955f)))) (q (q (q (w 0x13c2559c0cf02dd 0x156c3784ab581be 0xd141a186aa956f 0x2ae615283a4868b) (w 0x1b4e21c86d30f89 0x297a55dc28b0149 0x19043794a5f86da 0x2afe0d482ec957b)) (q (w 0x1702560c5350d91 0xf3427e4ac38b42 0x2b1e26c8500958b 0xbac564c6870bc9) (w 0x2a4e3588a929597 0x2b3633d84630ce9 0x2b3e28786850c19 0xedc1d982b114bd))) (q (q (w 0x2b4e04c80ba95a3 0x2b5629484c1083d 0x2b5e36085d10c41 0x145a56cc59f0a2d) (w 0x21ba56dc4df0b36 0x92256ec6b1120e 0xee256fc36306e6 0x1fd43c44ae1857e)) (q (w 0xbfa571c7a90f13 0x2b9611e82d903a6 0x2b9e32f866112dd 0x1b42574c4c1084d) (w 0xdb45704aeb8a6a 0x2bb625a85c895c3 0x21ec48d4aef8af2 0xafc49a487b90da))))) (q (q (q (q (w 0x171a48dc3b30772 0x167c2e34af18b42 0x15ec2e44af3895e 0xeda57bc4bb15eb) (w 0xdb452f89350502 0xee415e893495f3 0x26414a4afb8766 0x2be449a82b115fb)) (q (w 0x2be657d836d14be 0xd1a57fc3ed0c21 0xf342f34b018262 0xac01682fc9607) (w 0x2c1e32e861a960b 0x1bea584c13102a5 0xa0c4c04b0b8c96 0x2c3602986209303))) (q (q (w 0xbfa587c02f0bed 0x17cc588c6910d4e 0x1a4435383029627 0x2c5e23185c8962b) (w 0x1a58cc4c10cf5 0x1b1431047238e46 0x2ea58ec5d11637 0x73c1814b1f812a)) (q (w 0x17343074b218d7a 0x29be53783029647 0x562592c64b0bf1 0x17343084b278066) (w 0x2cae04d849c9653 0xeda596c4c10849 0x13fa597c18d126a 0xd941244b318aea)))) (q (q (q (w 0xfb45834b3386ea 0x2cd62e8861a960f 0x2cb259bc6d70e1d 0x278c3c54b398806) (w 0x17e24f1c3d50872 0x74a59dc6f90d3e 0xa4a59ec03304c6 0x15c55d42938936)) (q (w 0x2cf60d08b3c9577 0x1b9a16fc1a505bd 0x18ec33646e78c7e 0x102e1e3840a8cdb) (w 0xfaa2e9c3cb0ba5 0xf1448843eb878a 0x147e294851e9223 0x7da0fac1a303e9))) (q (q (w 0x18e432d41f78346 0x74e0d081d28cb7 0x7520e8c1a103a1 0x6840eb41d58342) (w 0x269631d89a483af 0x1c5a50ec6c31439 0xd0c53947178d5a 0x26060d089808687)) (q (w 0x191a324c6310c91 0x66c0f546478c62 0x135e1e084d683d7 0xfd21eac3bd07a9) (w 0xefc1fb43f5877e 0x6e60cc81b887ef 0x19921e9c3bd07a5 0x18d42e746658c66)))))) (q (q (q (q (q (w 0x6ee0cc81ba8b9f 0x26820dec1990379 0x208453149a180ea 0x16a635d85a894c7) (w 0x2a5a539c6b514ed 0x1ad459d4a778d76 0x26a61e289a8952f 0x2bea572c24715c9)) (q (w 0x165c23f4afb8312 0x2b9e3198ae688ff 0x243a57cc18915f1 0x1acc56e4285850a) (w 0x17ee0cc85fa921f 0x1a390c721000d 0x1c7c00347198e32 0x1c7e3b08236800f))) (q (q (w 0x8da3b0c763046d 0x1e6c21c42378ece 0x1d9e3ce84388ec7 0x10e23cdc7a10871) (w 0x1e9421c479d8f46 0x1e863dc84d68873 0x135a3d1c7b509ad 0x1eec26b47a58f6e)) (q (w 0x135e3d984d68f6b 0x173a3d9c7cf0b9d 0x1f342e747b78fa6 0x173e3e885ce8f73) (w 0x1c7a3ddc7f30fc9 0x1fcc3b1471f8fe6 0x135e3f984d68ec7 0x1f723bdc7f50ef5)))) (q (q (q (w 0x1fd438c47cd8fea 0x1d863fa87608e33 0x1ee23b3c7f50ecd 0x1fc439447b98fea) (w 0x1cf63f8873c8e53 0x1d6a3a8c7f10ea1 0x1fc43c5475b8fe2 0x1e563f887948f17)) (q (w 0x1e8a3e7c7f10fad 0x1fc43d947a38fe2 0x1d4e3f587528f67 0x1cca3c6c7eb0f19) (w 0x1fac3b947338fd6 0x1eb63f587ac8ee7 0x8da003c7eb000d 0x1fac3cd42378fd6))) (q (q (w 0x1cae3e5872a8f37 0x1d2a3a2c7cb0e89 0x1f2c3c7474b8f96 0x1e5e3e587968f1f) (w 0x1f023d7c7cb0f5d 0x1f2c3e447c18f96 0x1c863e587208f93 0x1e823cec7cb0f39)) (q (w 0x1e1439c47a18f96 0x1d5e3c287568e73 0x1d7a3a3c7850e8d 0x1e14396475f8f0a) (w 0x1e0e3c287828e5b 0x1dda3a6c7850e99 0x110c00b47778f0a 0xf261e480168887))))) (q (q (q (q (w 0x5a1e2c3c5002d 0x22bc00b4785904a 0xeee1dd80168f97 0x5a1e3c3c7002d) (w 0x10f400b43cb8796 0x11262248016887b 0x5a3e8c855002d 0x226400b47d3914a)) (q (w 0x1f7644180168faf 0x5a3f2c8b7002d 0x22a400b47eb913a 0x1fce45080168fe3) (w 0x5a3fac86d002d 0x5422640179006 0x200e414844c802b 0x1132006c00d0899))) (q (q (w 0x211440140118022 0x174e0d385d2889b 0x1e121a1c1a50685 0x210c3e54785832e) (w 0xeee41383ba8f97 0x1eda1e5c1a70795 0x67c2e747b7833e 0x1ee60cf87b88b9f)) (q (w 0x1f423d9c19f0f65 0x20e43e947d19032 0x1f5e41687d68fa7 0x1f923eec8210fb9) (w 0x20c43f547e5909a 0x1fc641e87f08fd7 0x1fd23f9c8350fe5 0x1fe400b47f5903a)))) (q (q (q (w 0x200e0d88aca802f 0xb9a412c1b10bd5 0xf22414c1b112f2 0x13fc27e84dd07be) (w 0x109a422c6b70aea 0x22ca42ac4c107ba 0x23dc0068011002a 0x88412d81d690db)) (q (w 0xc0a0ebc1f11342 0x16fa441c1c705b6 0x160c37f4899895e 0x22861e68502913b) (w 0xc42452c65d0e1d 0x149428048a9859a 0x22de1a483a4915f 0xb644bcc03705fd))) (q (q (w 0x1e1c1e949a195ca 0x2b7659e81589597 0x2b962f2867f0dd9 0x2cee26784cd13b1) (w 0xba259fc5890a41 0x78c4ed4b41933e 0x26841804b4383ba 0xac412449a185b2)) (q (w 0x18c05e4b45857a 0x7e40d48b3d041a 0x2d26081871a968f 0x1da25a5c58502a9) (w 0xc341c68207035a 0x16344ca4b4d871e 0x82c1868120932b 0x2d4607887d6969f)))))))) (q (q (q (q (q (q (q (w 0xc52063c0c70255 0x2c8a5a9c1210402 0xb645804b5583c2 0xed45a28b578dc6) (w 0x48c186820a96b3 0x2d7608189d896b7 0x81a5afc2d513b5 0x276a5b0c19b0332)) (q (w 0x6b40d981df01c6 0x2d3e106820b169e 0x1b842d284df13d1 0x2d8e08880dc93d3) (w 0x4bc16d8b6589c2 0x6244054b6781e2 0x40c3908b4c96d3 0x2d6c08f806b00ce))) (q (q (w 0x2dae08b8310969b 0x24343418b6d89e2 0x16ce2d985b10e22 0x37c08b88a90609) (w 0x2dbe22c84f49153 0x4ac2a984cd09e1 0x1d0c1af86df066a 0x1c8400387810ed2)) (q (w 0x22a409081030616 0x6b40d981df03b6 0xb84106820b0352 0x1c8a454c6b90dd2) (w 0x48c07480e3020e 0x38c08f4b71824a 0x19c3914b738206 0x2dcc5b88b7580d6)))) (q (q (q (w 0xb54081831096e3 0x77c0ed876b0e46 0x83410581b3035a 0x2de616b831096ef) (w 0x2dd45bb4b7b8206 0x37c2794b7596f6 0x2df60bb8a2696ef 0x16da5bfc55309dd)) (q (w 0x16da5c0c5530b1a 0x1a241884b838aa2 0x2e1e37186fc970b 0x2e261ae82370efd) (w 0xb6c28d81130789 0x96c0e94b8b8d3a 0x16245c58305168e 0x14042a883df0b6e))) (q (q (w 0x149426c81f909fe 0x17940d983d29717 0x60c3ff4b8d8bc6 0x2e4629284fe971f) (w 0x1ae42c18b9381f6 0x9645c44b9589b2 0x2e660f08610972f 0x3f41dd4b9b8b9a)) (q (w 0x3ec27f4b9d81ea 0x2e862bf8952973f 0x21b25d1c0fd09fd 0x2e8a5d2c5a70b4a) (w 0x44443683c70ada 0x145c28d840107f2 0x13645d08ba51092 0x543ee4ba38d72))))) (q (q (q (q (w 0x2f25d3c00d0022 0x46c1044ba98106 0x66c0ce81990626 0x2eb60ef83129757) (w 0xc4407481df16bd 0x2d4e5bd8b53062a 0x2ebe04180790179 0x13c25d8c073163d)) (q (w 0x2544a24bb38aa2 0x12b405e4bb580e6 0x20c03c800d176f 0x2eee273868a9773) (w 0x6640cf85e5106d 0x2d260838b48977b 0x3bc0904bbf8626 0x6cc5df830905ae))) (q (q (w 0x2552184c73d0412 0x14945d1473d8226 0x2e8e2ad85ba92ab 0x18c431b86ef11f1) (w 0x2f063bc8358977f 0x2f161968bc38e3e 0x77c07480e30e35 0x1b6c18984f10eca)) (q (w 0x2f0a5e3c6830d02 0x2d4c5e386f10652 0x2f2604a87e4978f 0x1bcc37686371789) (w 0x2f2e31b86ec978b 0x2f3626c86bf1725 0x1e743b483290e1d 0x261e0898986979f)))) (q (q (q (w 0x8342f5806b07a5 0x2f4e16a868a97a3 0x100400885a70a31 0xf7c3e98bd58226) (w 0x13fc280856f0b02 0x2f5e47384d90a4a 0x22ca5ecc6db0de1 0x24a25edcbaf1762)) (q (w 0x44c45949298d7e 0xe343b04bdd8222 0x18c41558b530ede 0x9cc3874b5384a2) (w 0x45c5a94bdf84e2 0x1dbc3b383cf09ea 0x9443188bdf0556 0x1bea5f0c17b02fa))) (q (q (w 0x2f8e1be86b90daa 0x2f961e083bd09dd 0x2f8c2c9858d17c1 0x2eac3208be50b6a) (w 0x9c4139871297c3 0x1f8c3bb82ab17c7 0x2f8422a85b10c92 0x16c60bd817d04a2)) (q (w 0x2ebc5b38bb10fb9 0x22925f0c7ff098a 0x12438a4be78daa 0x178409182090336) (w 0x13bc03680e901c6 0x1ebc26684a709e2 0x19243ed87e10ec6 0x16ec2db845508ee)))))) (q (q (q (q (q (w 0x1f923d7c63117ca 0x2d9c2628baf1762 0x5ec2d88be9902a 0xa5c12887af02ee) (w 0x1ebe04289348b63 0x24d422683f91655 0x19e431c86510ca6 0x1a045b64beb898a)) (q (w 0x194c33a4b6d8d06 0x2fac40887f9126a 0xe045b6870f0cba 0xdf40bb89e9076a) (w 0x16cc1c083b497db 0x5dc5f685890b6a 0x5dc5f0837d02f6 0x19e22d9c17b02fa))) (q (q (w 0x2fb63878be18cba 0x129c5f7cb710f61 0x2fce5b8843897e3 0x18dc5fac6330e1d) (w 0xed41c08b710872 0xa5c5c0837d030a 0x4925fbc477079e 0x223c5f94bf981be)) (q (w 0x2fbe5f784a7054a 0x8225fdc32505f9 0x2ff603381230092 0xd7c3b4830d0669) (w 0xa8414d81230412 0x1ec4253806d054a 0x1c39187210efe 0x6a42f2868717fa)))) (q (q (q (w 0x13c406f80e317f6 0x10dc26685430a82 0xb841be8bf717de 0xf3c5de8be503f2) (w 0x11dc2d889f707a2 0xa5c2d985bb0b6e 0x5dc0bd8be88a87 0x23e45c08bf297d3)) (q (w 0x2fa42dd85b708ee 0x2ef44fb83cf0a86 0x150e5f282970b62 0xaac32487cd0edd) (w 0x2fbe12884550b63 0x19225fbc11709e9 0x11545ffc7630fb6 0x822600c63104a2))) (q (q (w 0x18c45ff4c0380d6 0xe045f38bea97ff 0x2e541da86fb100a 0x5dc1b886b913d2) (w 0x20b449a4be782f6 0xdc43298b95076a 0x24d41da4beb8c72 0x5dc5f58be6980b)) (q (w 0x5f45ca888497cf 0x24d40b58a9e980f 0xed4402882d1186 0x16d424f8371172a) (w 0x5dc6038be70b12 0x301e5f48be782f6 0x2f7a604c25117fd 0x280e138826f1406))))) (q (q (q (q (w 0x1734605c6650e19 0x1c7c3b64c0d8cfe 0x9c2f54c0f8556 0x150c14b8c069823) (w 0x129c3b187a6980f 0x304e1c6830e8f4f 0x1e243b383c31719 0xc3a60ac4a70f52)) (q (w 0x178c2f5868703f6 0x30661c68c0e982f 0x11442f58c17049a 0xffc28b4c1b982a) (w 0x9443244c1d8d8a 0x7ec16a8c12983f 0xf0c3ed85e70e3e 0x2ffc3248823077a))) (q (q (w 0x1c8c3c84c138c62 0x30861de802707a6 0x18d41e181b313b1 0x2ef461085e30bd6) (w 0x163406081071826 0x1c5439d80ee93b3 0x4944ec81229847 0xa8414d89d98946)) (q (w 0x18d45c64c2580da 0x1e243e68c1f182a 0x146a60ac4a70f52 0x305a613c4d90a4a) (w 0x7ec5ef89bf1832 0x2ef4343867f049a 0x114422a85e30bd6 0x16346128c15085e)))) (q (q (q (w 0x8041894c1788ee 0x9c0924c198246 0x16ec2a18c16984b 0x29d22a1cc070b6e) (w 0x18d42f24a758352 0x18ec14689dc980f 0xa844ec4c178346 0x163423b8c1b00da)) (q (w 0x199438749d99406 0x30a634386109837 0x190c15587770871 0x1bb45ef824f0c62) (w 0x1b5c4dc858d0b26 0x9c413783149857 0x2f125e3cbc7185b 0x1bb41278b6d04e2))) (q (q (w 0xcac3454b6d8de6 0x22ac1e18c0f185f 0x2f7c12783c11046 0x30c636b89b91856) (w 0x30c25e5c6311795 0x30c2619c17d02f6 0x6644df820900da 0x10e45b8819b033a)) (q (w 0x16ec23b8bcb17ca 0x1b5c37686430b1a 0xa5c1cc8bec986b 0x173434543998dae) (w 0x25bc5e782d50cca 0x8225e7c79d0fda 0x2f3a5f6c19b0332 0x29d25e7c79b0f4a))))))) (q (q (q (q (q (q (w 0x225c2f3868b0d7e 0x30845e783c10786 0x37c060810717da 0x30c403681250246) (w 0x19043218c350732 0x1bb45ef8349049e 0x2f2c36b89b90b1a 0xe662dd8477093e)) (q (w 0x19145e7c24f0de5 0x190c1e789f69863 0x30de1a68bd8986b 0x190c2288a5b0dd9) (w 0x2b8e57184a694b7 0x30ce2a18c330731 0x2f8c1948bab181d 0x2fea61cc9b9120a))) (q (q (w 0x5ec61c4c3b8352 0x30c461985b702fa 0x18422a1c5431796 0x9bc5914c318096) (w 0x41c60c4c3384e6 0x303c3b782d50e32 0x3a40924c3d8556 0x1792620c06b187f)) (q (w 0xf3c59d4c438b9a 0x31165f284f109ea 0x311e23d84810c19 0x1c8a612c06b1849) (w 0x6cc09281230182 0x1246184c498406 0x1a1c5f785e49863 0x48c60c8c2d0406)))) (q (q (q (w 0x313622883d29897 0x2ef2627c455183d 0x2c6a628c22f17de 0x17342f14b1b87fe) (w 0x30460d98c1098a7 0x1f8c38a8c491805 0x10b42534c038fb6 0x116c2f54c558866)) (q (w 0x38c2b24c5788ae 0x1e7c3cd871b0f7e 0x14f406284d698b3 0x9442d844e989d2) (w 0x316e26c8b908b63 0x1c6262ec37d17f5 0x31860838c5f8206 0x6cc15581230ede))) (q (q (w 0x318e0cc824d0406 0x18d46128b5d1831 0x2ef42f285eb0d0e 0x2d765fe8c571812) (w 0x24c056845d0101 0x1c6438a87350e5e 0x318c09181070206 0x66412682030366)) (q (w 0x16b429d859316ba 0x2d4c2f1445d8b5e 0xc4c184868709da 0x7ec1018121062a) (w 0x318412682ab0ee2 0x9340d982ab0ede 0x1f9c3c483d28613 0x1e341e947718cca))))) (q (q (q (q (w 0x1dc421985650f7e 0x8040908c1109da 0xc3410442018626 0x1c4438682010236) (w 0x17942f586870cfe 0xc2462b85b11886 0x806501817b1756 0x1c343f484790cc9)) (q (w 0x40c33f8c250e36 0x310c2f285eb17fa 0x2fbc6288c631896 0x13b42f143099406) (w 0x313c6068565971a 0x312460187910fde 0x26523b8c45303f6 0x1dc41048b5d061a))) (q (q (w 0x4945f681070206 0xc2403684a10246 0xb8410043098b72 0x178a100c5430b5e) (w 0xef41e1842b0b62 0x5ec2d78be30402 0x194c49a42018a86 0x1176501845c8b63)) (q (w 0xc143b8c6a30df9 0x2d4e35c83710f1b 0x150c22e8be30611 0xdc44c842018402) (w 0x22d444083098bc6 0x154410083bd0786 0x116c60442018a86 0xe143f38c1a88bb)))) (q (q (q (w 0x19fc31a896f0ece 0x2d7662b85e51886 0x26fc06f8325155d 0x6a410181fb024a) (w 0x164c22e8bbd16ba 0xe5c2a181f90a76 0x80414f829902fa 0x1dac3f14aaf8d72)) (q (w 0x1c325c6c631183e 0x3ba5f7c6370c66 0x19fc3864c038aa6 0x300c4b784790aca) (w 0x8dc3b5873f0f22 0xd241d08385171a 0x49406f80c117f6 0x66410181b30246))) (q (q (w 0xe5c0fc82e10352 0x16e4229829f0532 0x265260fcbef02fa 0x30965c6845d070a) (w 0x1794621867f1385 0x17924e1cbef184a 0x1c341c2867f171a 0x114c4e184790e26)) (q (w 0x66c0ce89be9387 0x16e460f89c3184b 0xa640be8543155e 0x1592557c201053e) (w 0x1b7c38786650b9a 0x25bc3f3878b070a 0x316a624c7670f3e 0x31242ac88c70d7e)))))) (q (q (q (q (q (w 0x2d74101812501be 0x154429d859308ba 0x23e414f829902fa 0x1b7c3884c4b9096) (w 0x307c4e14c4f870a 0x212c62589c38b72 0xa640be8543155e 0x178a557c201053e)) (q (w 0xf0c21584351826 0xa7c5578431077a 0x2212100c2010532 0x116c2f14431979a) (w 0x10e42ac8c22886b 0x1c8c003873f1806 0x48c0928103020e 0x1e3635c878c955f))) (q (q (w 0xc12601c6bf118d 0xffc30d4c1386fa 0x312e2e68c30983f 0x1082628c37d0f19) (w 0xd241d04c61898a 0x13a4064812098c7 0x1bbc2ec868b09ae 0x1db4607832f0652)) (q (w 0x16bc155890517de 0x2f7c2aa855b02f6 0x302a197c24d0dae 0xaac05685ad0942) (w 0x1eec39987730102 0x114625873b0e7e 0x4940608c2301de 0x80c0d9832f0246)))) (q (q (q (w 0x2f7c2ae855b049a 0x11e438640ef8dae 0x301a197c5930b72 0x93c37744e98c62) (w 0xe3448247338c8a 0x2f7c0bd85af181e 0xc3460d473b8dae 0x1b4104812303c2)) (q (w 0x1d9c3b687e70556 0x13a439d832f0ec6 0x15542ae82e101de 0x1cee36b873317be) (w 0x49406081071845 0x1cfe10181b30246 0x1bac3b9c3850741 0x1cfc2748b5d12de))) (q (q (w 0xb8439d817d065e 0x2f7c2aa855d0ab6 0x2e4a39dc6d70e66 0x2f3444b473f89b2) (w 0x136407d88a08f77 0x67c41585e70d7e 0x3046114b938332 0x302e01d83c4980f)) (q (w 0x279632289e50e65 0x156c3dd8b930e75 0x8062a185510402 0x8042ad8bcd1179) (w 0x3d43e945438aa2 0x147449484ff0802 0x2e4239dc4d90a4a 0x2e4626c811f01be))))) (q (q (q (q (w 0x2a2a5c9c65303a5 0x1b541974a8b80ce 0x154c5b8843912f6 0x23945ca88bd0ab2) (w 0x23ac2a888a3106e 0x1bfc2d88b5898cb 0x5ec445880b06fa 0x23ac632817702fa)) (q (w 0x239c41c85510a86 0x309c45e45438402 0x319e012820898cb 0x1ac471812503c2) (w 0x40c63287210d8a 0x2a2c45188370202 0xb5c035872098d3 0x1da46348c190246))) (q (q (w 0x2a2c451883711ca 0xd345ca88ea9833 0x22f460c83830742 0x2e5614f829902fa) (w 0x306607180c909e1 0x1c843a881bd17f9 0x306a5fec7690eca 0xe84187832d03c2)) (q (w 0x2ff43f7838305aa 0x2e546208b7316e2 0x16dc2dd858908ee 0xb840be8299053e) (w 0x2e56451883711ca 0x238c20486c50a41 0x8245b381e10fa6 0x640358125004a)))) (q (q (q (w 0x2a2c45188370e46 0xc3a60dc1030202 0x184430986870e16 0x1b1447181e107ea) (w 0x40460d879918ca 0x162454588bd09b2 0x443e94c1b88ee 0x2f5a632c00d002a)) (q (w 0x22f435f80fb16ce 0x191c3764bd78402 0xaac5fe84a30db6 0x2f3e1288bce97fb) (w 0x92c49a4bfd97fa 0x128c5b48c3d076a 0x23ac1b88b810872 0x20e41708a0317fa))) (q (q (w 0x11dc44588e511ce 0x1dbc5b887e30b76 0x20dc4518b730e32 0x310414b85b71516) (w 0x45c5b7843897fb 0x2f1c2c9858d0eee 0x2f3c5b68c390556 0x23aa5b6c17b05c2)) (q (w 0x2ff45018b6d0b66 0x228c2a18b9517ae 0xa5c10088e5106e 0x6cc035820c8403) (w 0x2db629284fa8a87 0x2e5626c85251295 0x26f25e3c1fd0625 0x1246034bd78402))))))))) (q (q (q (q (q (q (q (q (w 0x2d841058123024a 0x300e35c8c0297fb 0x301e210846907d5 0xb241ff8159175e) (w 0x201445f818f098a 0xb5c18981e118b6 0xb8408f80df1846 0x4261cc36f1516)) (q (w 0x21c3cf87d708e6 0x230440281330106 0x316c0a981591186 0x30f65b3818506de) (w 0x1f5c26282c9163d 0x30f407d80f7100a 0x40c38d818516ce 0x18c5b08a8b1872))) (q (q (w 0x1eec5fe843100da 0x2c7e2a882e10a86 0x30e65b380950fad 0x131416480bb175e) (w 0x1afc402818f187b 0x18c0368431163e 0x15742aa87bb17fa 0x2c7e2a1855105c2)) (q (w 0x231c1648beb0dfd 0x300c0c2873f100a 0x2ff4036843106de 0x2fae2a182e10f76) (w 0xef41e183091169 0x80458f8bea8613 0x30ea58fcbd70aa2 0x2fae092820d01be)))) (q (q (q (w 0x190438985651699 0x19fc2dc870108f2 0x1e1c19785930daa 0x1c6c38a837d0f3e) (w 0x2254440888f0d72 0x15965b08a8b0aa2 0xb6c12480970fc9 0x25e47d884d05b2)) (q (w 0x25c18280f11791 0x2d1c05d80bd010a 0x63c26282c9175e 0x1b4031836f102a) (w 0x2cf40c28158812f 0x2fd43cf4c3b96a6 0xdbc1da832f0702 0xacc3fc824897eb))) (q (q (w 0x1b8c5fa8c698592 0x25ec31c86530daa 0x1b40c2836f0dfe 0x2dcc545871b012e) (w 0x2f2204bcb611882 0xb245d780bb16ce 0x1ae440a818f098a 0x25e031806d012e)) (q (w 0x19fc31a83350ec9 0x4ac1af86490bc6 0x13b40d681db0616 0x48c092820d0416) (w 0x1dfc3ef809716b6 0xc24003871b0e86 0x31045b98b610aca 0x156c2ac85531516))))) (q (q (q (q (w 0x8041708bd7163e 0x5f421840978aa2 0xc2e61e88048613 0x1afc185435f8e7e) (w 0xd7e031830b86be 0x201403980790fad 0x22fa2b2c73f16ce 0x1a3434886bf1292)) (q (w 0x76418581e10aca 0x159607d85028617 0xc2c105474389b2 0x1544184830b86be) (w 0x80404b817b02ee 0x1f7e56e8bfa8613 0x21c4a4c3eb0841 0x1cc20084c5016e))) (q (q (w 0x1f7c07b87dd012a 0x1ffc44a8b6706fa 0x2c7e0bd817d02ee 0x5ec40a82c917d1) (w 0xed41c0871096b7 0x1b543718c6906de 0x1bfc4bd86390ca6 0x5ec5ad817706de)) (q (w 0x13942ad8b1f1793 0x154404b85af0612 0x1cfc402409783f2 0x2f5e0d08c0a8613) (w 0x2ff403681830611 0x2fa617085430f76 0x47c0808c3902e9 0xc2406f80fb01ee)))) (q (q (q (w 0x2fa42c483810fbe 0x16dc1a48bfd00da 0xe941d185430f76 0x8040fc82e10862) (w 0x150c5fe4309812e 0x7e45f547bb912e 0x2e9e4488ba697d3 0x1ea45f5c38b0ec1)) (q (w 0x16dc52d8477094e 0x1eec03683a30b76 0x22141d28355069a 0x1afc601882b1182) (w 0x25c10082e10612 0x20140c7835e8613 0xb842a18bfd00da 0x80439f835f912e))) (q (q (w 0x1afc1af473f8612 0xc2610083090e7e 0x129c071871b0f55 0x2f94033806d188a) (w 0x1cfe1a489b886bf 0x2f2c1af87bb97d2 0x2fd623b8c41186a 0x27de228845513ed)) (q (w 0x1ea41d2877b06b9 0x129c11a822d111e 0x22521afc06d06be 0x2fa41a483a506fa) (w 0x27dc62082e106be 0x16ec2db847717ea 0x1b45f8435f96c2 0x16dc4fb847717ca)))))) (q (q (q (q (q (w 0x24c0554bf18b76 0x1eac0ed8081094e 0x12438d87310e6e 0x8341058c19035a) (w 0x2fc45f28c410246 0x16ec2db89f708ee 0x1cc604b820116c2 0xc2c21843098612)) (q (w 0xc240bb817d02f6 0x4045da430b8402 0x37c07b81210fba 0xca4188443196ce) (w 0x9643be83590e6f 0x133c37686f10e36 0x46c27886890d02 0x2ed61708067023a))) (q (q (w 0x2fc62a1881f1102 0xd2453285e10de5 0x6a40ec843117f6 0x2c7c5f8820d0416) (w 0x5f43ff84e503f2 0x164c388443182f6 0x150c0be8bb4963f 0xca45a74bb597ca)) (q (w 0x299434481170622 0x2f142f084ef09ea 0x82c5e58be503b6 0x2ed45fac20d035a) (w 0x300e0be82e1176b 0x7f427485931889 0x46c27886890626 0x2d3a08ec067023a)))) (q (q (q (w 0xb2440788a9071a 0x2f2408e820b03b6 0x300c1b78b5b0b66 0x5f45b0854317ca) (w 0xc24185843102f6 0x2faa08ec0970402 0xe941d18c3706aa 0x2e2a184cbcb16c2)) (q (w 0x26e40c180fb0692 0x221441087ff0d7e 0x1ea424f82010612 0x16dc23b8a5b094e) (w 0x1eec03680970b76 0x2b8a184c0970402 0x2e5a185cc4d08a2 0x81c27485eb04ea))) (q (q (w 0x2e22218c32916c2 0x1eb4253842f0716 0x10c40d6835d0efe 0xc2c194847716c2) (w 0xe8c1a48be900da 0x11dc2a182e1074a 0x110a217c5bb0b6e 0xfe428c81110226)) (q (w 0x15b42928ba71252 0x208444a84d90afe 0x16dc2c4842f110a 0xc2404b811d0402) (w 0x1c641948b7a8613 0x179c32283c306b2 0x1dec2a18b6115ca 0x1eb662f83148863))))) (q (q (q (q (w 0x17643d683c10d15 0xcac36d8329178a 0x6b40fe83590462 0x150c5b082e10862) (w 0x26e43bd8067072e 0x1b418584a70f52 0x296c2db84770a86 0x1a7418244318b76)) (q (w 0x225c35f8c2706de 0x48c08082e117fa 0x8340d4812501be 0x16242a184310bb3) (w 0x16343b344318b6e 0x1dee23b84a70f52 0xc4c18781191699 0x178c2f5868703fa))) (q (q (w 0xc2c5b0877b08aa 0x1dee2a1847700da 0x1eb631886350bc5 0x11dc036830b0ef6) (w 0x1f34324477b8a86 0x179c25381ad0f52 0x1dec1e1842b0bc6 0x11dc2a1806d0616)) (q (w 0x10ae36f870e8617 0x162418585430bb1 0xc242dd85b70862 0x2aa184c0970402) (w 0x6b40ed80930102 0x1cbc036820d0416 0x1c6438a84a70e6a 0x2dc45458b730f62)))) (q (q (q (w 0x1cc418440819882 0xc265d783ea841b 0x922185cbf117e9 0x2fec5a3825b056a) (w 0x26e425983491342 0x15bc2c08895174e 0x7e435f858301f6 0xc2a218c8911042)) (q (w 0x922185c81f05c2 0xdf416082b51342 0xc2c44a86b90b66 0x7e41928431110a) (w 0x5dc08e80970402 0x5f43ff88911042 0xf12185c20d02f6 0xc1434e81a5130e))) (q (q (w 0x13144948501168e 0x136435f82c90a4a 0x5a218cb6701f6 0x2044292892917aa) (w 0x15bc2c08b670862 0x10c60bd817709b2 0x30e43eb80730175 0x13145da8baf16ce)) (q (w 0x5f40bb82e10592 0xb845da88048bb3 0x2eac2ec817b02fa 0x16ce2d98be68bb3) (w 0x1fe4124893516ad 0xafc16482b31022 0x10c42ec8b5b0b66 0x1272218c36f02f6))))))) (q (q (q (q (q (q (w 0x26c2598667080a 0x10c418545b38b4e 0x80404b811d041a 0x2e44080873a812f) (w 0x44c3e9411d8d7e 0xc2e00a83c6841b 0x25c1008a211115 0x114422a890a8863)) (q (w 0x1e743f086468bb3 0x1bb42ec82590e5f 0x2e042ad85bb1372 0x115439747318dae) (w 0x26e4376858d04b2 0x2f342a885bb0b6e 0x1b5c1978731117a 0x1992398c8a311ca))) (q (q (w 0x2da4602473b8fde 0x10e42ac85bb0946 0x2f3445e8b8116e2 0x1b8c19782490566) (w 0x1bfc37e86530daa 0x20dc47288e71072 0x1dee35c83711146 0x1b44058b691715)) (q (w 0x306c08f812301be 0x1ec624f883909ca 0x1eee042865304d5 0xb241da8b47126a) (w 0x10e4251880b16d2 0x16343d888bd16e2 0x16ec2db849f08ee 0x1ae41b8877b0aa2)))) (q (q (q (w 0x239c41c873111d6 0x1cc6451883711ca 0x13145d78bb10fa5 0x202c5b382c90ef7) (w 0x1cc40bb817b0f63 0x25e10080970862 0x145a100c35513b5 0x10c626c8525150a)) (q (w 0x202c5b381830ef5 0x26f43158297054a 0x1cc604b862b1116 0x1f4c31081f30491) (w 0x3c434f86e30ca6 0x30ec4bd86ff01ee 0x20e42ad88eb06de 0x37c61d477b91ce))) (q (q (w 0x114447584f506e2 0x11dc5b884390bb2 0x1dec5c085b70b76 0x23940fc811d117a) (w 0xffc36288a3106e 0xed42d8867c823b 0x2da41b882c90b63 0x176425188eb1016)) (q (w 0x11dc24f8b710872 0x22f45c085b70b76 0x1cc408e85510862 0x20dc47288e71072) (w 0x238c1ff86c51146 0x47604b862b0c52 0x5f40bd87b11115 0x25c315811d02ee))))) (q (q (q (q (w 0x47636c86f0812f 0x1da2398c34d0ee5 0x25ba3b9c299053e 0x1dee1d183550716) (w 0x1e743988773074a 0x1b5c2ae8555065e 0xa6431589c28f63 0x312409247cd853e)) (q (w 0x18ac6048b5d0406 0x3172101c29f0532 0x1fe662b81a901f6 0x1f3429d85930405) (w 0x1fe4101c9bd0f62 0x20bc0fc87b111aa 0x18ac44388cf1136 0x1f361c583a28f63))) (q (q (w 0x30dc52d83990ef5 0x233c44d882f1372 0x16dc2c685bb08ee 0x1dee04b88cb0c56) (w 0x178c0fd8687137d 0x300460a84510bd6 0x16343bd842f054a 0x1ec42db85bb08ee)) (q (w 0x18ac443889b09ca 0x80a217c0971196 0x233c44d882f0ab2 0xa9423b87a68407) (w 0xd7c2db85bb13ee 0x10bc45c8b810406 0x18ac44388cf1136 0x2352101c0971196)))) (q (q (q (w 0x443f5435f8b06 0x10be4688015001a 0x17ac1c686eb0669 0x280c077873312de) (w 0x15542ae86d70c56 0x201c16480ba81df 0x3bc2a18bfd00da 0x10643f5842f0142)) (q (w 0xf341ef83d7082a 0xb3435484ff0a06 0x49c099812f060a 0x6140ac8153167a) (w 0x22e435f836f01f6 0x7e417085510ab6 0xe5c467889b105e 0x232c31586d7065e))) (q (q (w 0x2dd41c6835881df 0x49e3ce84390f02 0x16341cc8a5b0c8a 0x16dc2dd89b90dda) (w 0xb8436b832f01de 0xe5c467889b105e 0x25c465862b0406 0x4946088aae81df)) (q (w 0x63c05d43998c56 0x1b440384ab013a 0xcbc159839900c6 0x1b8c370842f0492) (w 0x190432886530daa 0xb842a886ff0dfa 0x226c417883111a2 0xdc435c88cb119e)))))) (q (q (q (q (q (w 0xe6631589d8813b 0x30041cc89f717e5 0xe5c467889b105e 0x16dc2c685bb08ee) (w 0x232c31588d5013a 0x924335867a8733 0x194c37186e1085e 0x234437f86fd0ca2)) (q (w 0xdc435c85831062 0x2ff2399c5bb093e 0x1ccc164880700da 0x150c44d82e109ca) (w 0x27dc04045438c56 0x11dc1cc85431172 0x235404e85b70b76 0x226c417820301de))) (q (q (w 0x20604b88cb0c56 0x196c21784b30ced 0x54c04280870266 0x22e432e80fb02b2) (w 0x15442d7855b0e1a 0x27636b86e902ee 0x164c2c68c2b024d 0x1bb432286431372)) (q (w 0x2f0a077c6d70c56 0x3bc482838d071e 0x2744dc86ed0c8a 0x226c41782e10dae) (w 0x201c164836f119e 0x232c0be888702f6 0x1c3c2598be0813b 0x16142b886d5085e)))) (q (q (q (w 0x24d432986ff0df6 0x235435c8b590702 0x201c1b782c9013a 0x5dc0be817b110e) (w 0x25c46888310102 0x156c5e688c48103 0x60c5ed40978aa2 0x1314077cb67013b)) (q (w 0x49e1528813052e 0x25bc101c6430dd9 0x16341d18299053e 0x30dc1c486d70b26) (w 0x150e26484ee8733 0x13ba399cc4f12dd 0x1b8c380477b899a 0x95c02280aa8f63))) (q (q (w 0xe2409383a2808b 0x2ae040889311a6 0x49e5ee8ba50a31 0x179a3fcc9d50621) (w 0x115437648a98b9a 0x27562dd87a71387 0x22c447a86d7012e 0x1b8443649d980da)) (q (w 0x24d432980890df6 0x212447e892f076a 0x27640c482c911ee 0x2ec04c809b14be) (w 0xb242628189017a 0x2124031806d1026 0x29c4ea408991ee 0x275604b88b111ea))))) (q (q (q (q (w 0x309c38d8c3f1189 0x211c0808103020e 0x23d43cf81231162 0x275440949d99162) (w 0x1b5c2dd89d90946 0xfd430849d5812e 0x27660f085cd020e 0x80c3cf87950246)) (q (w 0x25c4ea86c511e2 0x234c45888f50dae 0xfe4255849c8407 0x924436866b0146) (w 0x194432986e30dc2 0x23dc42486ff0dfa 0x23d44238bf293ab 0x28d42904a5b9162))) (q (q (w 0x27a443683f90a86 0x231452d844f079e 0x15442c6859312aa 0x150e2c4837113aa) (w 0x25563cf879513b1 0xb244ecc1890769 0x128c557c813150b 0x24d409189550b76)) (q (w 0x1b1437d88f10ca6 0x27542a885430d2e 0x80c47e892f06e2 0x22c447b88f51092) (w 0x234c2c685930b12 0x24bc1b889d48407 0x150e2a8809711fa 0x1b142188a5b1189)))) (q (q (q (w 0x10c631388f107fe 0x128c40982c901dd 0x150c2dd849f0862 0x13140c485b081df) (w 0x3bc10144318592 0x16242c9858d0112 0x2ac04088d311d2 0x2d5423e86108113)) (q (w 0x3be0f085cd0c4e 0x307204bc0970b6d 0xfd2101c52509b2 0x150c2db45b18f32) (w 0x224055808111a6 0x27561ff84248a87 0x296e25584b710d9 0xdc43288b830dfd))) (q (q (w 0x150c5d2809711fa 0x20446980ab0112 0x25e4c2886c8113 0x2d9c16484c517b5) (w 0x5f40bd88931026 0x204469808902ee 0x22637186fa8103 0x2ae1c483991209)) (q (w 0x11dc2db43998ab6 0x2b8e1c489048a87 0x1bea5a3c6690c45 0x2d3612489dd0ca6) (w 0x1e725a7c01117ad 0x1e7a5abc5930b1a 0x26fa5acc5930b1a 0x19743894b5b8d06)))))))) (q (q (q (q (q (q (q (w 0x199c1fd862296bb 0x2dc62a885ba96d3 0xc3a5b9c4cd16fd 0x149c27f4b7585aa) (w 0x28d428e4b7f89b2 0x16942d38ba6946b 0x2e2e3138b9a9707 0x2be4568829114bd)) (q (w 0x16ea568c18915f6 0x2bee2ac8af98946 0x164c2c6812312aa 0xacc12449558b6e) (w 0x68417f4b91857e 0x1a8c1814b97834a 0x2eae5c883b09737 0x2ed608083ed0a41))) (q (q (w 0x2f0e29086a50c41 0x20425e2c2c90771 0xdbc5cb4bc98592 0xfe4200830a97ab) (w 0x24a626c89288617 0x14625edc3db084d 0x145a5f0c10107fe 0x10925f3c3f90b4e)) (q (w 0x108a5f4c40100e6 0x1fe25f5c97f07d6 0xa340fa47f98712 0x16e25f8c6210c36) (w 0x18f42e94bf38b12 0x1094017841c8ba7 0x2ff61f5841c97eb 0x1bca600c0f50a01)))) (q (q (q (w 0x25e41804c038692 0x30160f0820692f3 0x1b22604c6170a31 0x302e29686c30d66) (w 0x13841e44c118102 0x306636b870c982b 0x56260dc3190d99 0x26405c4c1d810e)) (q (w 0xff42174c27856a 0x20c426e84db0792 0x2da45c588cc9857 0x10943c9805107ea) (w 0xf423984ab0ece 0xf7c3f5842f1856 0x1a6c26e84db07ae 0x15742aa84ff09fa))) (q (q (w 0x2ac467889b0aa2 0x204359853301f6 0x232c467889b105e 0x2ae608888702fa) (w 0x22e21ccc17d0731 0x226c41783990156 0x232c46a8887119e 0x19ac5a640ab9822)) (q (w 0x1bd42b882d9085e 0x20c4468878d060a 0x1faa1ccc37d0ca2 0x74c1cc80f11762) (w 0x194c2628183175e 0x201c262867d0cf6 0x1acc0fc8297054a 0x304444380810156))))) (q (q (q (q (w 0x221c0be83890746 0x156c4aa40ab9822 0x1b40bd85331172 0x23343138ad1100e) (w 0x1acc36586d10d82 0x233c44d883111a2 0x2ac18c8c111196 0x26845d543998102)) (q (w 0x25e45c982fe8deb 0x255634b869d0df6 0xe6446a83710d96 0xc6460886b303f2) (w 0x13fa1ccc0810156 0xd541d249a18d36 0x2e2e2ee84ee95a3 0xe8a5c9c0fb0609))) (q (q (w 0x225a5d5c3871866 0x311c2dc4c2b97ca 0xf543c787e09873 0x9640138c3b8c8e) (w 0x17743bd4c3d89e2 0x190c1e7890a987f 0x150e2a185ba9217 0xe1c623c1e7061d)) (q (w 0x31360f483129893 0x1da43b287211692 0x18340f483f498bf 0x11e423a860c98d3) (w 0x20c3ee4c399872 0x31ae05d80bd012a 0xe92636c1a90605 0x4443e94c6f8546)))) (q (q (q (w 0x31ce12a81b898e3 0x31d61e880e909e9 0x74a63bc3530ddd 0x14cc3684c7987ba) (w 0x168c25485c698f7 0x5bc14780a498fb 0x124420540a582e2 0x3206358850098ff)) (q (w 0x1be2641c5890e21 0x1b84642c6b50c96 0x322601d81d2990f 0x17d2586c0511619) (w 0x193433e4c8b8c9a 0x323e00687d0991b 0x1b32648c6530dfd 0x162439e46cd8d5a))) (q (q (w 0x540088c8e9927 0x31e61ef8c78991f 0x325638a878707a9 0x325e1818a6f03a5) (w 0x17ca64cc4db0a05 0x1b2a64dc64f039a 0x132459f4c9d8d82 0x186c102861c993f)) (q (w 0x32862e885f2840b 0x1f42651c5d11459 0x3d43e84ca581e2 0x1abc36540fd81fa) (w 0x1b042e88204994f 0x11fe23f84869953 0x1abc32589310d95 0x24c626c84fa890f)))))) (q (q (q (q (q (w 0xeba655c52d0d9d 0x13ea656c189168a 0x25da657c52f07ba 0x15d437f49778a46) (w 0x32ce260867c9963 0x3292590c0f71641 0x162c2db4ca581ee 0x2f3c1d24cb58aaa)) (q (w 0x79c5af4bcf86aa 0x2d7e18a831116f6 0x14a465bc4c10b8d 0x14ec29f84f09973) (w 0x66c0ce830e9977 0xf041df8a7a997b 0x330607584f2997f 0x228a661c3bd0782))) (q (q (w 0x6a4320864b0bd2 0xf0c1de878d0dfe 0x258618b8960998b 0xee41d9833f1301) (w 0x26062d08cb8867f 0x156c44f8cc78326 0x37c1b78cc5116a 0x226c61584f30aa2)) (q (w 0xef41e084e5197e 0x225a662ccc310d6 0xe427f4cc19982 0x332e3588cc989f6) (w 0x2f92666c1e10625 0x5f408f4ccf8ab6 0x334e279889699a3 0x225a66accbf1135)))) (q (q (q (w 0x1b5c3454cd7999e 0x336e1e183c119b3 0x337626085290b7d 0x13f266fca7b1135) (w 0x1bf2670c0f907be 0x339645a8ce386ee 0xeea673c52519bd 0x339a674c0cf01f2)) (q (w 0x13fc673c3c1077e 0xe241d04ceb99d2 0x1bf4677c34919db 0x33ce26385c499e3) (w 0x186a675c6b719d5 0x18ac2f34cf587f6 0xf041df89ce99ef 0x33ee1968bd299f3))) (q (q (w 0x1a2a67ec3c30782 0xf0c1e08cff859e 0x340e3628c1e9a03 0x34161e083bf0a1d) (w 0x341e00a800d0775 0x15445f24d09895e 0x1ad45854be5912e 0x342e67b88529617)) (q (w 0xf0c1de81b119ed 0xffc2e88bf09a1b 0x229c4518d0f8d8a 0x344642986290c56) (w 0x1bfa689c26503a1 0x1b144a54d1586ee 0xf0c1df8b989297 0x342625d8d089a2f))))) (q (q (q (q (w 0x2cba19fc33f05f9 0xcfc1b68a5f055a 0xbf21b6c8ad104e 0x140a68cc1c7062e) (w 0xf842fb45ef8bde 0x346c53d83989a37 0x214c1dd89a3113e 0xc5c35186a705b6)) (q (w 0xf041df82fd060a 0x342a68dc3710d72 0xef468ec3bb038a 0x342a68fc1a90786) (w 0x347c06c8301062e 0x1ae41e183bd1146 0x1402685c1a906e2 0xffc5f84d1f87ba))) (q (q (w 0x343c4534d218d8a 0x32fc44d8d111a2e 0x346c6858d1910a6 0x31e42804d0b86e2) (w 0x32fc44b889b0a4a 0xd143734d1b999e 0x229c2e886c50d56 0x214c0998d111a2e)) (q (w 0xeec06d80d919aa 0x342c35e81cf038e 0xdb60c6836c868b 0x1b9e1e183bd19ed) (w 0x33de18b836f0601 0x225c667836d113d 0x214c18b8cf70d7e 0x347445180d90dce)))) (q (q (q (w 0xef40d483451146 0x36668588b50786 0x14a41ff84c117e9 0x226c1cc88a7113e) (w 0x214c3158a7b1a2e 0xeec1b782fd062e 0xd1645183c1077e 0xdb616283170439)) (q (w 0x345c594885303b2 0x1b9e45183bf0c4a 0x149466bccd7113d 0x229c4a58cf78a52) (w 0x35466a88b50dce 0x336206dc34501b6 0xf041b78305059a 0x36c35e88b50786))) (q (q (w 0x334a06ccd0b01b2 0xf0406c80df173a 0x5844a540d9877a 0x189445385250406) (w 0x1adc47f40db89b2 0xd1636b88b482c3 0x178c32086d502c2 0xf0c34588a3077a)) (q (w 0xddc1a241618782 0x225c06d868b02c2 0xf0465f8cc31136 0x36443582cf0786) (w 0x2fd45fe40db9146 0x1304294865102c3 0x1b5434546e79966 0x339247fc3c30782))))))) (q (q (q (q (q (q (w 0x1ba42c1868b0daa 0x1aec16783c30782 0x22d25feccc3112e 0xb3c06d8bfd19b6) (w 0x336206cc0d910d6 0xf0c1e0886b059e 0x32fc494889a81b7 0x24fa5fec8b501b6)) (q (w 0x333c2a8889f0b42 0x226c5fe88971856 0x226a5fec8b5197e 0x2ff2669ccbf0a52) (w 0x22d465f889b19ee 0x2ff409783ba97fb 0x33662e885a897fb 0x337a66dc6b71661))) (q (q (w 0xf041df8cc90a46 0x342e26c8cd499ef 0xeec35b857519ee 0xc140e2832499ef) (w 0x21ac1be8d118602 0x1aa434986c71986 0x225c1de83c116ee 0xc44080894c96ef)) (q (w 0xe24688869d059a 0x1ae427980df06fa 0x330c65f886b1136 0x2ddc36383bd0782) (w 0x33dc440889719a6 0x4bc1dd8bfd01b2 0x33f41278b88929b 0x2dde1d183a11406)))) (q (q (q (w 0x22ac4118cc30712 0x33de440817d0dd2 0x225c2c18d0b19d5 0x2ff44a6889f19ee) (w 0x37c66840d981b2 0x13642c18cc8929b 0x1ab467c889b0a4e 0x33a44224bfd8776)) (q (w 0x227a675c8270a62 0x27c25fecceb17fa 0x2aa675c3c3077a 0xc6c0e78853197e) (w 0xdf44bc80f7060a 0x330c44b40ab8d5a 0x33f61c4839e99ef 0x2ac685ccf710d5))) (q (q (w 0x3644588bfd0776 0x168c231800c8157 0x244c43544638b92 0x170a688c34906fa) (w 0x14ac66a446388c6 0x1bfc0c384631a3b 0x227c68888ad0afa 0x4cc5fe88970156)) (q (w 0x2ae1dd80d91162 0x118e2a885831855 0x2ac1a186a312f6 0x3dc09e833e8157) (w 0x1a8c1a189750632 0x25e219fc3770d5a 0xb3c47f43438632 0x23fe1bb86ad0dfa))))) (q (q (q (q (w 0x21ac47f85831981 0x22b41bb833f0686 0xeec35683bd0782 0x2ae06c88b10156) (w 0xcfe28d84910a39 0xd0e36185270a35 0x144a47fc0eb122d 0xc6418045138216)) (q (w 0x2ff667c889e92eb 0x2cc635685311661 0x1402055c12f0155 0x249a660c4ff08ca) (w 0x36445886b119d2 0x136466f49278776 0x249e1e083bf124e 0xefc493852719bd))) (q (q (w 0x4bc06c88b10782 0x2ae05588b519ae 0x25fa493c2a50745 0x22b46844cd787fe) (w 0x171c09e85be99bf 0xf041df8512827b 0x144c2d0889a8a27 0x64c2e245138b12)) (q (w 0x144c66f813c99d3 0x22c405581331a3a 0x17428d40ab81b2 0x12bc00840d98a2e) (w 0x101c28c413d8976 0x149c06c45138226 0x1b2266fc6c309b2 0x1b0c3568cf98a5a)))) (q (q (q (w 0x34462c48ae29a13 0x1abc451862719d5 0x347636186c899d7 0x1b0c67c4d238d5a) (w 0x122c26f801099f3 0x10944bf851d0a32 0x14402d86c30a5a 0x349e08985209a4b)) (q (w 0x34a6361852b0d91 0x2faa692cd250c41 0x1a4435886af161a 0x1b0400484030d92) (w 0x34b62c4893e9a57 0x1bec178c2f10be5 0x1b2434b89a29a5f 0x25d635989749a63))) (q (q (w 0x19ea699c10b0621 0x16445714d35858e 0x34e626c88ae9a6f 0x16da68fc6bb1a3d) (w 0x136427f85511926 0x344445a4c938a4a 0x324c34686b701b2 0x34460be84d90a4a)) (q (w 0x14945d0c6b71741 0x331444b4d3b89b2 0x34fe20385209a7b 0xe626a0c4ab084d) (w 0x13645b64d43997e 0x16dc2a88cbf1136 0x2d43d783b496db 0x2540988b4500e6)))))) (q (q (q (q (q (w 0x5dc0bd836f1002 0x34023d7c8ad104e 0x21ac45a88018dae 0x33926a2c6bf0d6e) (w 0x1b5436b88b50b06 0x324a672cd451a02 0x339443580fb0f5e 0x1ebe69e8cd51a8a)) (q (w 0x324e35b86b91a15 0x333c44b86bf01b5 0x344206dcc93116a 0x226c667889701f6) (w 0x2204400886b197e 0x200645a80ab0f5e 0x1a8434b84010a41 0x220436a89bb0226))) (q (q (w 0x2f944bd4c938f5e 0x2f9644b8cc310d6 0x324c5f2858319e1 0x1ebc44080db02fa) (w 0x36e66a88010156 0x2dda3d7c0a102e9 0x20061c488ab1046 0x22ae34b86a101b1)) (q (w 0x1cf258bcb170dfd 0x226c5bbc5a10a52 0x36c44f80ab197e 0x36e25a85c08157) (w 0x2f962a885771855 0x54a615c4c10b89 0x19f2649c19306de 0xdc44b04ce5858a)))) (q (q (q (w 0x1af40e3830299e3 0x344603681249a17 0x334c0c384c10b91 0x34f626e84fe99a7) (w 0x334a6a2c203114d 0x1b8c5c84be597ca 0x341e0088d0699a7 0x341a044c64b0111)) (q (w 0x17442fb4d07915a 0x352635086f89a8f 0x352e36283ff0c45 0x35362bd81870b81) (w 0x171a6a7c3890621 0x15ac2a74d51830e 0x1b0c6928bf09aa7 0x28f444f4d2587fe))) (q (q (w 0x1b2435688b517ca 0x14b4605886b0d86 0x349467588a69aab 0x3554440831d10a6) (w 0x22b436486910da2 0x302c435852d0d86 0x33ac50e889699d7 0x21c05e4ceb99aa)) (q (w 0xc643654d55897e 0xdf44b34d578d66 0x333c0be88009ab3 0x20066618be5113e) (w 0x20064008cc51101 0x331633584ab0cf5 0x19446838b910492 0x1bfc37086e30ca6))))) (w 0x22b441384630dfa 0x118e40088970d6e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(6,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(34,151043193563002863555249766407),(64,9150611980787290652713),(68,1139544861512794299),(75,9335169513865214394488),(78,9150521906049252991096),(82,67102983767830900373586054),(85,1269827),(97,155035032051733),(99,155037179535383),(108,9076798002144061571207),(109,8302034753247350726816),(119,56631627472937),(126,7859128219301800099880),(142,68725651497020),(147,74961370777932934717407352),(148,4362510374),(154,1126021967399051411),(158,1053966022494265479),(176,8412688191693260423366),(220,10773132750418941878276),(221,10773348923201055662084),(222,10773348927599370608644),(232,810742502202318980),(233,1026915284316102788),(234,1026919682362613892),(235,571997213710776280842255786116),(245,10847144907794660253702),(250,95668787273862),(251,126455515504774),(256,170158797070213366351379405195609278300164),(257,127008492937429),(258,9187586565073077551201),(262,8412683654554367066212),(283,14794766160564486242338),(315,3355828239),(317,990910679573176468),(322,68009752131199995640807559),(329,131401304367238),(367,102266662445202),(376,73753182891143742732312757),(382,846777897163456660),(387,101167217877125),(388,564564738657337358001124933777),(389,70730204196258027511496836),(407,67076719501344),(415,9076770979996205965462),(417,9187478466036428849302),(418,16912441411),(431,995413179688255574),(438,869294245227577508),(460,1026920227353051177),(477,80273342496835),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(489,1459212463857246212),(490,1459221259950268420),(501,1026937276964839556),(506,1468220762757849094),(507,1468229558850871302),(517,1035945575865442438),(533,7382483003),(535,981902380337037398),(536,9335106449725327687825),(538,3837377684776262672452),(540,15053020595190753755202),(542,923326993851793540),(545,932334193106534532),(548,986377388634980484),(550,119860593524899),(558,37480722217145821701881905),(561,139101174464579),(575,4058707082415199346758),(579,1139547610292125880),(619,14351972260597132320786),(628,58830852235300),(638,990910679573102740),(642,9261364524272049627284),(649,999917878962151559),(652,999917878962077846),(655,123709488226454),(673,53332488609824),(676,74357940935342691024781490),(678,67707742001203571661652110),(690,9003002017000365523125),(724,125909249728676),(728,1837515932202229766),(729,127008023109777),(743,1819510331262394434),(745,15436906723),(748,563000536661106765),(759,604186376475677435718452682900),(762,129757741613220),(765,17614299348536116937945032780293390340),(779,10133946406),(780,1067421839351357493),(803,1639370194458083372),(804,1639378441399271468),(813,1135037413527748780),(818,1648378493358686254),(822,131407076245678),(870,1139547611432943800),(872,16711876792),(873,12950091770787864870978),(883,76472970819351034742751408),(890,40546200519846184209984656113824759970),(895,139104060407996),(897,46733271146546),(906,14351864145614343290884),(907,1121531005711491109),(908,14499438098204019703812),(909,14647012050793696116740),(910,74357940935341591244529842),(911,14352044302795457003554),(912,14942159955973048942596),(913,15089733908562725355524),(914,81919790981188),(916,3252489),(917,3318025),(918,3350793),(919,269902968788186869195566759980),(920,68723839295520),(921,17614177713505662502048601857558151202),(923,33539064479766),(924,3350799),(925,1837529677708247086),(926,122060287959175),(927,12684599388),(929,9003002018100078477493),(930,3318043),(931,3350811),(933,3318049),(934,3350817),(936,3252517),(937,3285285),(939,3350821),(941,3252519),(943,3350823),(944,14499618255385133416482),(945,14352044320389790793794),(946,14610298719827390726178),(947,14499618272979467206722),(948,14905446625006743552034),(949,15089914065743839068194),(952,1139544860908814515),(953,122105418783587037975224354),(955,3350833),(957,50583642480708),(961,3350845),(962,80273342496803),(964,3219781),(965,3252549),(966,9335043396581295685780),(967,3318085),(970,3252551),(971,3318087),(973,14794766178158820032578),(974,14942340130748496445506),(975,14610298737421724516418),(976,14942268070955837972498),(977,14647120165776485146642),(978,14757800630218742456338),(979,32039854998555396720312336),(982,58830852235332),(983,8191286718314249896071),(984,9335151509363249086651),(985,1787985133870800962),(986,15052948535398095282194),(987,1837524729771876418),(988,1769970735361318978),(989,9334899274795613192337),(992,3318109),(996,3318111),(997,80273342496875),(998,35737349513248),(999,3252585),(1000,756685010740740136),(1001,1026900988382969956),(1003,954843394345042004),(1006,864771401797632064),(1007,5030602148861532873849428419805332),(1010,1134987379439861884),(1013,963850593599782998),(1016,1035908187637710950),(1017,1008886589873487968),(1018,810728206269186100),(1020,6308765718),(1024,696387),(1025,3984965149811403989012),(1042,3984965149812410720297),(1044,3837377668281373466665),(1058,76472860098353092971626630),(1066,1031448024223228040),(1078,1117012568181407864),(1085,1013432525396541492),(1089,73752924434039987212812435),(1100,1013431976714764495),(1102,139104060350652),(1104,9003002017000365129797),(1106,16040017982),(1108,468430992873914404),(1109,1130525566757953671),(1111,9002979499002228670612),(1113,1116972980930379896),(1115,103908211294240),(1151,47834460495904),(1152,46732801212438),(1153,846777897163497605),(1154,8389378110),(1155,51682885672982),(1156,779213455983067284),(1157,563005484933226573),(1158,6308913214),(1159,9187581982298947878934),(1160,1103494072113733764),(1161,5704745013),(1162,130857387319462),(1163,5838733332),(1164,8254898198),(1165,8633945524590595031200),(1166,51682885394454),(1167,4161183766),(1168,50583374045204),(1169,73751411787513494880026761),(1170,846776246486589580),(1171,292768063391268881),(1172,972895731307683973),(1173,1067452076055625780),(1174,1067469668241670228),(1175,134702322122872),(1176,9003002018649968648388),(1177,1134995625105686592),(1178,1053948428495978658),(1179,495453140528439366),(1180,977380083239649332),(1181,977386680309416000),(1182,1116981226327769152),(1183,123709958095064),(1184,136905708208341),(1185,136905574113496),(1186,7932847631706153353351),(1187,1139544861513105604),(1188,68916594074382001775902852),(1189,1040450275608510614),(1190,81920126361622),(1191,7382745171),(1192,968383332164452484),(1193,9003002018649834406093),(1194,626472320050801654502239150248),(1195,8188051521),(1196,69822771754588833749991559),(1197,8412724170455587283040),(1198,9113790554088039424148),(1199,70729281728435107755532450),(1200,869298094323605664),(1201,3557064724),(1202,136905640345652),(1203,139103590645948),(1204,139104663568468),(1205,869298094524981415),(1206,139104663273524),(1207,2150158270771006118241827568320546),(1208,1098981675520925843),(1209,6936804533563641110676),(1210,9187347846801680384148),(1211,9003024538847128756372),(1212,9002857885867424759941),(1213,139104999932085),(1214,1139529467276443796),(1215,118761014739080),(1216,15101255840),(1217,139102986543292),(1218,16980222140),(1219,1108004270019068039),(1220,118761551667347),(1221,69219120699700039325655188),(1222,136905707921577),(1223,869295894495002760),(1224,139102986403949),(1225,47834460618772),(1226,6510305342),(1227,139104194699472),(1228,9335052421375286984858),(1229,7010483406423381401742),(1230,9335065933273479381197),(1231,46733808001044),(1232,9113790571682373214356),(1233,139104999973045),(1234,131407076188334),(1235,130855844028613),(1236,70730462455180858096132256),(1237,139102180974761),(1238,1139546511787131068),(1239,869295894495019144),(1240,4362387478),(1241,4026966036),(1242,118761551667348),(1243,118760409800713),(1244,8389361724),(1245,14966276161),(1246,4362469408),(1247,4362485798),(1248,68725651284021),(1249,563017029805285453),(1250,81917643235364),(1251,118761014722696),(1252,118761551667336),(1253,68725651243059),(1254,45633759518740),(1255,53332153090118),(1256,13540387581146570522690),(1257,274854729019115366590001463342),(1258,1040450275608494216),(1259,6308765734),(1260,869299194305052817),(1261,2150098843603384418178676142686212),(1262,9335106447525834768546),(1263,130300517498940),(1264,4026966052),(1265,262473514794756239832709087236),(1266,4612154448317260341284),(1267,53332153114694),(1268,16980336855),(1269,9335151505515361181892),(1270,4161183782),(1271,1139539361270186146),(1272,3837377684774584754217),(1273,8191219155523746316430),(1274,130300517498972),(1275,3837377681477190950989),(1276,15905824860),(1277,16845094974),(1278,3837377660034230853670),(1279,114905475416096),(1280,414377898519330836),(1281,401455),(1282,11207712818),(1283,90713266470932),(1284,563000536660975669),(1285,3557081110),(1286,53332622934081),(1287,7084360425570017443892),(1288,12818227238),(1289,1099004218328064196),(1290,50583239802933),(1291,563003286044188737),(1292,869299193499615293),(1293,9298230998519091167436),(1294,16711868629),(1295,101716705206406),(1296,6510092336),(1297,6510272582),(1298,9194176534),(1299,10133700628),(1300,11879063617),(1301,1053948428026249378),(1302,1121526064957112516),(1303,103907406004260),(1304,8389492828),(1305,9076784491345179459734),(1306,74356907868128918664118280),(1307,73752924623181822760534108),(1308,67626139820052),(1309,68725181521973),(1310,563003285440045109),(1311,106115624304824),(1312,869298093920936096),(1313,53330676187144),(1314,9298230998519090905260),(1315,999903583431557270),(1316,563017029805252677),(1317,103912238432348),(1318,22542136033297),(1319,70730683680981960566825122),(1320,50583239688245),(1321,5704687652),(1322,58035080926042198874169384),(1323,6644285478),(1324,563009333223923732),(1325,136354073288824),(1326,10804690952),(1327,8633945525140149616802),(1328,1053946228801650850),(1329,864795044452089920),(1330,563000536661000252),(1331,1126021967399051474),(1332,1139544861513105572),(1333,382843355278901268),(1334,936845489248239752),(1335,9002839869819446468756),(1336,46732801359908),(1337,1139536614974136484),(1338,9002857884215941685285),(1339,1031448573777313925),(1340,6308741171),(1341,5839142982),(1342,869299194305118384),(1343,563003285574426677),(1344,5839167558),(1345,5704687651),(1346,106115624304785),(1347,963849490866184201),(1348,108308070047826),(1349,2751725575),(1350,9999482902),(1351,47834460635158),(1352,9002984002601855197205),(1353,136905708183736),(1354,47833453740054),(1355,9335115476717939490980),(1356,53332488675360),(1357,29139205685253),(1358,990895282853150867),(1359,7674638263316085088398),(1360,563000534983155732),(1361,5839044646),(1362,8449599696438547349637),(1363,963862685744357416),(1364,136905708437717),(1365,16712122581),(1366,16711999701),(1367,9150454359754242195472),(1368,990912327162527892),(1369,8191075027140792705166),(1370,81919790981202),(1371,563017030140862524),(1372,292766963879641105),(1373,113260906021007),(1374,130300517253180),(1375,90713736257556),(1376,136905708437729),(1377,8302025743849005645984),(1378,990910679572709445),(1379,9002984003701568995476),(1380,486445941139071012),(1381,1747442840008957956),(1382,15973589168),(1383,4058752127208035762198),(1384,562985690770808864),(1385,7674638264415596716168),(1386,1013428126947508360),(1387,1121523316177813670),(1388,74357239914028594649227462),(1389,9076811514592278274246),(1390,68916889132195395157622932),(1391,1053948428361777314),(1392,869295895300382880),(1393,8389378113),(1394,4612172464368527310884),(1395,274853821881965740856030101538),(1396,123709555245192),(1397,16711950520),(1398,1013430876934611104),(1399,1139534415280054432),(1400,1013428677844271264),(1401,1013428677844263072),(1402,1013428677374484640),(1403,123709555318944),(1404,436899746557460497),(1405,436895898266763281),(1406,8781505959783715618961),(1407,896273507364388902),(1408,1126004373065261234),(1409,887266307975430180),(1410,846777897163235461),(1411,1108012517093662791),(1412,990895284665188500),(1413,139105000005820),(1414,1108012517093875847),(1415,9003042556540749947013),(1416,1022420481855627428),(1417,73753182891122851675807908),(1418,1022418282630906004),(1419,76472860116369143634559136),(1420,15973753008),(1421,127008761372838),(1422,1040457422433992870),(1423,67076719501374),(1424,1031425481885761669),(1425,495453140528439334),(1426,9335151505515361108132),(1427,8117414159882596286597),(1428,468430992873930790),(1429,8781650092566125265041),(1430,123709555261576),(1431,70730462351584870983368866),(1432,9335174021313602404500),(1433,9335106449725394895010),(1434,1108016365720871110),(1435,8389509182),(1436,1040455223477338247),(1437,2150145892881844370974053398265860),(1438,125355601207437),(1439,9076766473646993752159),(1440,382843355748802580),(1441,17614360195764927671581866039235985412),(1442,8633945523490613641361),(1443,1108012515215138982),(1444,1787965338231693316),(1445,9334975842585475760268),(1446,626473226745193385972171391138),(1447,70730204155725630730969234),(1448,7822234720708013883476),(1449,9335043399330074755220),(1450,495453140528439337),(1451,14942340134597927993410),(1452,14610298741271156064322),(1453,8254922790),(1454,16039788606),(1455,2150190453584733471358636001378308),(1456,57177826205731),(1457,7933045805483725848723),(1458,968371786755506323),(1459,14429888659),(1460,135255434059942),(1461,34088216174613),(1462,73752334192226639513411616),(1463,490942942623146004),(1464,121502545084448),(1465,53332421550148),(1466,4161232934),(1467,15101255815),(1468,4160929811),(1469,507923),(1470,10805764116),(1471,9187577547977144311956),(1472,53332421550112),(1473,1004420928095387712),(1474,5570543638),(1475,1139544860908814523),(1476,307041168527758110209454997538),(1477,4021863141561068068946),(1478,307042075775525141743355133986),(1479,105563921317904),(1480,1053948428160475298),(1481,9002970478057132277924),(1482,1108012516356300950),(1483,1098981675520925859),(1484,468430992672604201),(1485,9261364504478491115668),(1486,959366236432547907),(1487,9003002018649834406069),(1488,1139529467276443853),(1489,563003285440167968),(1490,1117015317564457080),(1491,981897982156210240),(1492,7674638256168252801157),(1493,3837386693622905561120),(1494,27490542338055),(1495,936845490254913669),(1496,936845490254913671),(1497,121501739794452),(1498,9076798001593969074199),(1499,7637744768020833730696),(1500,70730204146703035830247557),(1501,4501446957881608413234),(1502,125351574175779),(1503,16912310332),(1504,14314961665113761153068),(1505,74357461301979076122427542),(1506,869298094524858513),(1507,225202523840102409),(1508,129205569724432),(1509,8389484636),(1510,120960709206197),(1511,563000535318634528),(1512,6571768138067424790125688861827108),(1513,67076786634811),(1514,1098984424299995299),(1515,108312969494662),(1516,68725651243067),(1517,972891882479747205),(1518,1117010915222388856),(1519,8187682863),(1520,1040453574210543639),(1521,6308634671),(1522,1843267),(1523,1108004270019068111),(1524,972895730971844743),(1525,8412688191692588777604),(1526,57177356394504),(1527,876638),(1528,9076838540037124849798),(1529,122602056712224),(1530,118761216065669),(1531,414377899525939223),(1532,9999482888),(1533,74960485212607560323203220),(1534,15033098307),(1535,37480722203628425615786028),(1536,73752444949314404689027219),(1537,103912238317660),(1538,468430989316923428),(1539,68916594074378699415814276),(1540,8191327264457340993574),(1541,16711868597),(1542,13503471579949890650158),(1543,262462633281657466569179283472),(1544,8412683671043752771625),(1545,9335151479123860553876),(1546,968389929234120836),(1547,1139542110049312935),(1548,8389509214),(1549,9187586568370605531317),(1550,8117490733720645304465),(1551,1108016365720846551),(1552,25390246427773483916345350),(1553,207993875794582045163639586820),(1554,532515),(1555,936844940499099788),(1556,468430990793400358),(1557,123709958095008),(1558,3288719382),(1559,549493036112388155),(1560,468430992672219143),(1561,468430992873758767),(1562,4612154448320146350157),(1563,68725651284027),(1564,3837386691975785865248),(1565,4021840609817492029444),(1566,269901155104287026273338302525),(1567,4021863141561068118101),(1568,46731995906053),(1569,486445941273698340),(1570,2150185509683442860682403876225028),(1571,56629009989679),(1572,56629211316271),(1573,468430992873545735),(1574,56628204453895),(1575,6308765755),(1576,1139531664151838868),(1577,486445941273698372),(1578,184724061036560),(1579,468429892825489444),(1580,168797668150216573936684183447023231483908),(1581,1098999269787607188),(1582,76473708540476500770848916),(1583,17614360195764927892965315670666526724),(1584,108864805675144),(1585,103908211408928),(1586,8634103167071704154212),(1587,3837107435808439205893),(1588,807170154911494033511581073447),(1589,515041091276034266718643748928),(1590,9002839869819446263845),(1591,292766964148076561),(1592,8412683654553561759844),(1593,10773389459995748507652),(1594,55531511914501),(1595,563017030878896181),(1596,959375034069352613),(1597,16711852216),(1598,123709555335328),(1599,1035950524204638342),(1600,9187451443338951557268),(1601,14966276158),(1602,139105000005852),(1603,139103590645979),(1604,1026929028479910053),(1605,125907840303268),(1606,125908041703600),(1607,8634058124478226169896),(1608,139102986404013),(1609,8302025731202339782804),(1610,247610979993596671374374518788),(1611,604183654732200676539210301572),(1612,9003002020299101733012),(1613,1099004218327867565),(1614,136905574113464),(1615,9076766467046702309459),(1616,1099008066954502308),(1617,1121526065091354820),(1618,815243901531111464),(1619,136905708314808),(1620,1121527164602982497),(1621,1121531563521794232),(1622,579414276066963901516975718545),(1623,9003042555994752852178),(1624,1139540463198052540),(1625,15839535280),(1626,563003285842878496),(1627,123709958062240),(1628,123709958054048),(1629,52232909922324),(1630,507939),(1631,712771),(1632,9002984002601856114836),(1633,5704802357),(1634,13892976815),(1635,15101255873),(1636,9003002018649834406021),(1637,9187469459386929922181),(1638,56628204609558),(1640,53330676203540),(1641,9335183033459317022882),(1642,1753155),(1643,1040450275608469640),(1644,127008962683044),(1645,9335065929974743187604),(1646,123709958095063),(1647,1121518367436087431),(1648,120960776315013),(1649,1139548161054572737),(1650,129756332302505),(1651,14564368451),(1652,1013431976714698945),(1653,2039875),(1654,4362567712),(1655,12684107808),(1656,1139516820744904864),(1657,1013431976714305681),(1658,1108016365720846543),(1659,14227628085),(1660,16712106199),(1661,53881573187643),(1662,4362567728),(1663,67076786634805),(1664,8187830325),(1665,130857387704535),(1666,5839020054),(1667,119860593524803),(1668,16980582615),(1669,8449437547608159887508),(1670,544991084745760809),(1671,1040457422433747078),(1672,22542136016913),(1673,1067452079008948356),(1674,139104060408001),(1675,57181517406249),(1676,8449478083853298245780),(1677,4949427930097516535771718633660483),(1678,136905573990615),(1679,1031443076219551892),(1680,1040455773166305414),(1681,139104932790487),(1682,9187532518028922773672),(1683,9076798001593970114695),(1684,136905574064343),(1685,136904701575303),(1686,123709823844447),(1687,626473226745202416813946118325),(1688,9335174031759768223925),(1689,5838979122),(1690,130855843733649),(1691,68725987008577),(1692,1098996520874180756),(1693,139102651064525),(1694,9003002018649833898131),(1695,74357129229057803783684231),(1696,118761148940424),(1697,1026920227352895529),(1698,999917329071259715),(1699,1099005318040944804),(1700,1139544861982818515),(1701,130857387614374),(1702,1013431976446263501),(1703,4362485782),(1704,123709958062288),(1705,9224385468831423414426),(1706,923334691372802184),(1707,136905708019893),(1708,139103590645941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2676027,get4 s2676027 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2676027 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209e33e848d0ce9 0x220445a837708c5 0x25844848d1a88c7 0x2ac1b78185060a) (w 0x32fc44d84d91102 0xf0c1e0868b059a 0x1b5c680886b0d7e 0x225c5f2889f08c6)) (q (w 0x340443580fb1002 0x118c40088970dae 0x225c673892888c7 0xb6c5b149099002) (w 0x2ac5ce89090776 0x2426400889709b2 0x33045b485470021 0x1b1410181f109fe))) (q (q (w 0x179c31288a719ce 0xef445681c71146 0x1afc67588b10786 0x347a456c1a909b2) (w 0x22b44298d4319ce 0x225c26c8be5113e 0x108a456c9091002 0x73463c8ce70802)) (q (w 0x200444b88531a86 0x2d8e4848be5113e 0x18944538ce71295 0x2d8c0e388a30bce) (w 0x3344092810100c6 0xef40d488ad01be 0x5f467588b10786 0x13645f2889f08c6)))) (q (q (q (w 0x153a453c801112e 0x341c2a885891156 0x127c25585bb0b72 0x100403a897f084a) (w 0x2f9444f80ab19ce 0x5f4400889709b2 0x24245f2889f08c6 0x1a642c480d88157)) (q (w 0x339c1ee85a916da 0x229c05588531a86 0x2f9444f846302fa 0x200444b84d90d7e) (w 0x1be2055ccd51212 0x1aec36a864b0b06 0x34044008897068a 0x35121a2c0ab10d6))) (q (q (w 0x178c68386250b4e 0x27a437c86410ca2 0x1b5c45a86b70b06 0xf0c1de83451146) (w 0x340436a8801112e 0x2ac4358cbf1136 0x16ea055cceb1162 0x10721a2c125136e)) (q (w 0xfe4255846387ba 0x229e33586749003 0x28ca455c3dd1261 0x137c28d48ad89be) (w 0x17dc68985f09213 0x17d2498c6930d4a 0x1ab436549b78c9e 0x15d435b84fa9467))))) (q (q (q (q (w 0x2db62a8870096c7 0x7425cec6bd0605 0xd4c1d04be584c6 0x2fd423383ea98f3) (w 0x24741894ccf883a 0x3400a87d699ab 0x3052673c8c30022 0x1b1428c851b0812)) (q (w 0x102404a8958982b 0x15ec043815092b3 0x71c16c82fe99d7 0x257e156895e9a0f) (w 0x346e0f782af0445 0x109c24980530815 0x13e41f54493883a 0x14ec21c44f98072))) (q (q (w 0x1b145ca4d4388b6 0xe341c7896e972b 0x250629889409a8b 0x9846adc03b03a1) (w 0x1be434f85f3145a 0x2caa6aec64b12ce 0x3ec1814b2b895a 0x9244f787b09abf)) (q (w 0x35862ad8a648f63 0xc42559c0cd1565 0x358e085891d923a 0x1bbc01287231a85) (w 0x359617386f105d2 0x254a455c6bb1155 0x2eb40dd49538ae6 0x1d943908751021e)))) (q (q (q (w 0x9543794d678ed2 0x143a6b4c35705ce 0x35ae0878313009a 0x241a6b6c10b0625) (w 0x27ec3804d6f8b22 0x35c629984fe93f7 0x16e2494c5251251 0x19042f24d7382f6)) (q (w 0x2c761ff8b1c9aeb 0x35de2f8855113e9 0x20ea4a7c94f0a19 0x66c1f683ff1652) (w 0x343c41b4d79884a 0x205c314862b1076 0x6740cd83129a1f 0x35f60318bec9af7))) (q (q (w 0x3400880150f09 0xffc308883a9aff 0x14a42d0851907da 0x35ec080810b105e) (w 0x32ca6bdc19f0336 0x17cc0e682490566 0x192c37d869f0dc6 0xdc435c8841032e)) (q (w 0x25826c0cc25103e 0x18ac40b8d83831a 0xdc46bd8d81106e 0x34c26bdcc25103e) (w 0x35ec42386b90a6a 0x35ee08589069a63 0x36060ce819b1ad9 0x1ae46c08cf9105d)))))) (q (q (q (q (q (w 0x361e0e68a729b0b 0x1b414b89d90fed 0x6640cd820916c2 0x17c420a898693b3) (w 0x17443508b910cfa 0x20ec37d80890d8a 0x276468786290c96 0xdc418b88171822)) (q (w 0x65c1c08389103e 0x20cc41786b91082 0x32f46c288471a62 0x13642928d1e93b3) (w 0x66c6b689d89823 0xb1437a49d9833a 0x65c1b883b11616 0x1bd64ec86b91082))) (q (q (w 0xec2687c3811979 0x21040cb86f519a6 0x207c687837113b2 0x71c58946f5984a) (w 0x2566038895893b3 0x1482589c5d1183d 0x16443864c1f8d42 0x42c6b74cd38dae)) (q (w 0x35b66c0882e9a63 0x156c4904c0b9816 0x2d1e0f78b469b0b 0x29f26c4c1010a41) (w 0x309440f8cbd0702 0x65c1628b4714be 0xc5c1ff86c51082 0x1c3252fcc25103e)))) (q (q (q (w 0x1b5c34584c9167e 0x186c5f8865d00b6 0x212c0cf819d0c42 0x297c1ff86c50dea) (w 0x14a46be8b2c967f 0x20dc040862b1066 0x297c40b8b3f0ba2 0x302c423850707fe)) (q (w 0xd8468340819ada 0x266a1b0c3170d7a 0xac092878502ee 0x1e12419c06301be) (w 0x1af44418b15161e 0x257c10e822500a2 0xc5c420819706c2 0x220e0e38c25103e))) (q (q (w 0xac3c280cd1065 0x7dc144828b1106 0x257c112821d00a2 0x65c18b81c706c2) (w 0x204612881f1082 0x1e643bb82aa8f0b 0x1844036847d07ea 0x66c5b08bed0c1e)) (q (w 0x8bc114819f000a 0x205c3148c251b02 0x211c040883b0f0a 0x13341e942299816) (w 0xfd43c987890ece 0x183c308864308fa 0x1b5c3458bbd0bce 0x14001819d0336))))) (q (q (q (q (w 0x20fc411819f0332 0x18946c086f51096 0x20441d8229106e 0x1442001cc0b108e) (w 0xf742814005822e 0x17446bb40818d76 0x20dc35d83dd0102 0x66e314862b1076)) (q (w 0x15dc114c1930b91 0x1882117c4c10a5e 0x206a155c1f10806 0x13c237ac0031506) (w 0xd244c847778ab6 0x6640ce82ea8f0b 0x1bf23c4c0031036 0xd244e248238afa))) (q (q (w 0x20ee35085029067 0x172241fc0df1589 0x164450648838916 0x130429785c89323) (w 0x15d44e2c18d1337 0x11d434089ce94bf 0x5f41d24ac5865e 0x2cfe29686d0961f)) (q (w 0x20bc37a8a1d1055 0x156c55046f59b02 0x2ef64208d7e96c3 0x19f4605c48d0cd9) (w 0x2a0c4154cbd8cea 0x35b6001881b0b06 0x19f4335845f1779 0xec0e882af0cea)))) (q (q (q (w 0xdfc4f785f30be2 0x32144b3869f0dc2 0xc42081970c96 0x28ba0cbcd6d0d6a) (w 0xc40d8199033a 0x140c1e685e89083 0x3ac41584d90d6e 0x67c0cc878901be)) (q (w 0xc40d8d81105e 0x20dc42086ff0c82 0x19f20cbcd6d032e 0x2c5a420c6510976) (w 0xddc5854a2f8af2 0x2ef626385c6962f 0x26120cbc1971095 0xa5c33a484b86ee))) (q (q (w 0xb1468783b49adb 0x20da687cc25103e 0x36044178d1f1af2 0x1b43fb84c50a4a) (w 0x20bc0cd8bed00c6 0x67c34584c91b02 0x67436b86f5108e 0xc40d8a831056)) (q (w 0x205c0c28d0e8337 0xd24612881f0336 0xc40d819905ce 0x1e2406f819d032e) (w 0x6442618bae8007 0x6661e185ce832f 0x1eda0cdc3c30f65 0xf0c3dc419d8786))))))) (q (q (q (q (q (q (w 0xf0e23284f8833f 0xd0a27cc6b116fd 0x1494455434389b2 0x1bd629788548b9f) (w 0x2ca23a1c6bf0e85 0x189462547898c4a 0x81636082048f67 0x32ba3dbc6c11955)) (q (w 0x14b466b47b98d76 0x22635a80888fef 0x33aa40bc11312b1 0x1494400481b8322) (w 0x207e3188d429003 0x2112415c6bd1a0d 0x1894621482f8a5e 0x21162af890a906f))) (q (q (w 0x75a423c6bd13b1 0x1a344aa41d78012 0x22ae3578d5c90ab 0x2d32485c179124d) (w 0x189c5aa49558d72 0x276612689e492b3 0x188a4f2c18318d5 0x75a30fc61f0d32)) (q (w 0x157c61a41d780ea 0x27de22989f68c47 0x238a2ecc55f0bb1 0x204a541c6290c56) (w 0x20325a6c86500fa 0x22ca5aac80b0c4a 0x258a5bfc86500ea 0x11a40aa4bed8362)))) (q (q (q (w 0x156421c4c2588ca 0x17344f84c358aa6 0x312e2be8d5893e3 0x1bfc3c686a10bdd) (w 0x3ec1be85830dfa 0x2d3e00a8b4e8bdf 0x85c20a867b0cd6 0x92401d846703a6)) (q (w 0x99427f85030602 0x1a8c37186e10342 0x1e3437f863f0d42 0x160c07d837d12f6) (w 0x18944f8403b8d6e 0x30461889da8c7f 0xbac17382710652 0xb3c4f68313040e))) (q (q (w 0xb9a3c6c00303c2 0xb3c3c68207049e 0x6c175478d83c2 0x82405582cf0f1a) (w 0x17340f086270f1b 0x256431989db8362 0x32be0db82ea98d7 0x78e0f180670411)) (q (w 0x19f264ac0031929 0x222266bc6530582 0x221c08585351ade 0x33ae363893b0a5a) (w 0x341e370857112f5 0x1a5c3568ceb0d91 0x1a7c2f9497b92f6 0x33e44434ceb9616))))) (q (q (q (q (w 0x22146988cf98d5a 0x25ec2be88890b06 0x343e490888692f7 0x143a6a1c4670dfd) (w 0xc3a6acc4d3020a 0x183a6aec3290656 0x295e139827114ae 0x31926bbc10b0241)) (q (w 0xdec37f4c6591ce 0x14bc2df437b8ca6 0x3046104d798982 0x35f600181250246) (w 0xc4a6bfc1050a19 0x13ba6c0c10d05ae 0x8026c5c55f1492 0x13c427786f1004e))) (q (q (w 0x9340de42018006 0x36360858cd4837b 0x179c2f182550c91 0x5400b46498d0a) (w 0x363e4088011001a 0x1712441c8830b85 0x1e926c8c4bb0af6 0xd543784d938a7e)) (q (w 0x31be0bc8c6e9b2b 0x365e02780530a31 0x2b6e36283ff15b5 0x366636e85950e19) (w 0xfda6cdc9190e1d 0x165c4b74d9d8f32 0x1c0a6cfc0030b2a 0x1a942814da185a2)))) (q (q (q (w 0x114c2db4da38d22 0xc57344538b72 0x2d0e0018b4295cf 0x1a38ac0030e29) (w 0xc38c40078006 0x2cee0018b3a8e33 0x1c6a391c0030e45 0xc390471b8006)) (q (w 0x1da600187688e43 0x1d923b5c0030ed5 0xc38f47658006 0x1d8600187608e3f) (w 0x311211bc003046d 0xc3994c458006 0x25be001896e8e67 0x303a3b9c0030ee5))) (q (q (w 0xc5c44c0f8006 0x31660018c589713 0x3082611c0031845 0xc5c64c218006) (w 0x2d260018b48971b 0x2d7a62fc00318bd 0xc6a24b5f8006 0x35960018d649a8b)) (q (w 0x1f42001c0031acd 0x1d740f54d6781e6 0x33644664da58e42 0x1c843b44da79196) (w 0x1e9c151896e9b53 0x232c0d888589b57 0x36be33686769b5b 0x36c6132825b0ced)))))) (q (q (q (q (q (w 0x5400680110fe5 0x1c8c21c4db391ba 0x36de343860e9b6b 0xe3c4f64db98626) (w 0x5740ac4dbb83ce 0x11946a1415d82ae 0x36f60d882ea9a87 0x36fe134826702b1)) (q (w 0x187c527c1a3149d 0x1d8c3de85609b83 0x99c12f83b48f7b 0x2cdc13c89ec84bf) (w 0x157c2ab8d4512de 0x1e7a6e1c357069e 0x19926e2c58f0b16 0xb3c6994dc784e6))) (q (q (w 0x372e16288629b93 0x19ca6e6c1b11401 0x373e31c863b0982 0xfda6e8c5911209) (w 0x349a6e9c79f0f2a 0x7841874d278812 0x375e0f0820a9bab 0x1c3a6eac2cf1ba9)) (q (w 0x18a46e54dd995ce 0x2f260368bc89b97 0x1b426edc4151459 0x19cc6ad8319082a) (w 0x8fc3578a2d0be6 0x377631e86390c76 0x30126efc17b0b75 0x18e414b85f30352)))) (q (q (q (w 0x23dc6e588630c7a 0x3ac09048f79bba 0x36cc2ad8dde9b97 0x18ec3398dcf093e) (w 0x18e422584470882 0x1aec35a88c311f6 0x11041648d8f11ee 0x32aa461c44b088e)) (q (w 0x239a47bc6c30d5e 0x7846c648c39186 0x23ee3138dd691cf 0xa5c47d8bc910c5) (w 0x27f2431c8c310c6 0x1c2c18a48c383c2 0x2f261a789b291f7 0x1722431c2c510c5))) (q (q (w 0xfb430f4195832a 0x335428881d91bbb 0x373c6d985910216 0x112c31e8d0311a2) (w 0x218c4778441088e 0x16446c644418c76 0x112e3918d9c888f 0x17c231ec76b0e75)) (q (w 0x1a2a431c5f31ab6 0x66c34548d189a6 0x36761a4830491df 0x237646e84c70ce5) (w 0x373e02e805913e5 0x378601c80cf078d 0x378e2c8810b0ff1 0xe8a6f2c5770b89))))) (q (q (q (q (w 0x29e41874de782fa 0x2e165c28a7a9bd3 0x5e44084deb8216 0xa5c1c483a3058e) (w 0x2c0c28148119122 0x37b603e84269607 0x1e246f7c5090629 0x37c601281b88f13)) (q (w 0x37ce12982590bc9 0x37d61a583510ed5 0x230a408c4411021 0xb4c5a148c38c4e) (w 0x1c6c5ac4b4385a2 0x37e626286729bef 0x37ee0f08c29137d 0xb2c31c863b11b9))) (q (q (w 0x11044088245047e 0x11045148890847f 0x1d443b2423f847e 0x1b642ab86ec848b) (w 0x784614830e8597 0x7843c488e68883 0x1a3434e82fe8f13 0x37ec6f78de89023)) (q (w 0x1fba448c1e10712 0x14bc59648dd8ed6 0x30a636b86ee9453 0x8fc31c863b0ce9) (w 0x16441c48712847f 0x18ee2aa8ae68c73 0x16d26f7c1b105cd 0x132c2774dfd8b22)))) (q (q (q (w 0x38060758b409bff 0x317a701c3811b91 0x1d92702c0e701c2 0xd241744e079692) (w 0x382e081811e9c13 0x178a706c7230f69 0xb9a639c5e718e6 0x197c3864e0f85a2)) (q (w 0x148c2e04e118b26 0x6e2709c5770b42 0x1c7c3ed4e158eaa 0x386607181209c2f) (w 0x1c6a62dc6b718b5 0x47a705cc591c16 0xe142154e1b9692 0x2b0e2948ac29c3b))) (q (q (w 0x1c6a70fc4c30b81 0x1c8a710c76503be 0x1bba711c1050212 0x264a712c6db069e) (w 0x5f463c4e27879a 0x38a65a4831098f3 0x42c02180411529 0x4b6198812c952b)) (q (w 0x1d620dcc1b90bd5 0x1da2198c1eb0ec2 0x362a715c38b070a 0x2440ac4e2d8996) (w 0x38c62be8d149c5f 0xc52552c0f91549 0x131c33c4e3383b2 0x2be62ae8af89c6b)))))))) (q (q (q (q (q (q (q (w 0x38de13a827d0c1d 0xe7c4f681fb05cd 0x127c20f41fb859e 0x6c42e6878c9c73) (w 0x38ee0bf89268f1b 0x38f603381090241 0x38fe021804d0415 0xfcc2874e4187ee)) (q (w 0x391671187231c87 0x208a723c53b0ef5 0x10d42774e4986fa 0x15f46284435879e) (w 0x392e0f089b098a3 0x11f460c4e4d8216 0x39462cb850b1c9f 0x30ac4c285a3191d))) (q (q (w 0x8fc0c3837d1a0e 0x394e0bc806e991f 0x1efe3cd87bf0ac5 0x2ec24a80950815) (w 0x130429b44958842 0x172272ac4230842 0x1cb40374e578316 0x38fc2874e598872)) (q (w 0x47271fce230e46 0x15f43ef411d8aae 0xe5c363818706fa 0x396e32286ee8fbf) (w 0x25646c086331b69 0x13a43b34e5d83c2 0xfdc6c0879303fa 0xf4454a8e5d0896)))) (q (q (q (w 0x13cc6bb8cbb08ae 0x29ec23d8cbf09e2 0x397608589070996 0x112a72fc3890f11) (w 0x398607180e908f6 0x19c18a839d0415 0x397c7308a8b03be 0x132c53d8cbf1cba)) (q (w 0x39621cec10b120e 0x115c1e88179152a 0x13cc48b8d771976 0x29ec23d8cbf09e2) (w 0x396608589070996 0x8046ca838716bd 0x1a2c3ef82d510ce 0x371429d854110b6))) (q (q (w 0x391421a871b0872 0x32fc2ea85cd07e6 0x241c2658a7b08f6 0x38c07480df0216) (w 0x8061ce88611cb2 0x29ec23d8cbf0895 0x3a408589070996 0xe744308e5901c6)) (q (w 0x1344d842018402 0x42c53d8201070f 0x15ec5d342018996 0x19c090439d8ad6) (w 0x1f7e1c08b368a83 0x19c287804d0411 0x1c2c4ac4b5f8212 0x1e2608589070f12))))) (q (q (q (q (w 0x6b413884351b3d 0xc5434382d50416 0x77c6b5806716be 0x29ec72e87891cc2) (w 0x1e2608589070996 0xc1435c86ed11f1 0x6a4276836f059a 0x13a43d6888f0d16)) (q (w 0x1e2431886370c6a 0x132c0558e5d01be 0x4b406547ad8402 0x1d1c3918b7b05ae) (w 0x115c1e88a950872 0x13c42798d771976 0x241c2658a7b08f6 0x165421c40cb8216))) (q (q (w 0x214c2e68e45086a 0x132c53d847b10c2 0x30aa096c10b120e 0x216a4acc1930afa) (w 0x16242838959154e 0x35146f98e5a9b2b 0x1a1c18a8e598b2a 0x112c6b5804d0d06)) (q (w 0x219c2658a7b08f6 0x3a4071812d1b2a 0x241c42988610196 0x365443386230216) (w 0x1eb4428810b120e 0x1cc4f2412d8402 0x41464a42018fba 0x1c0436a870c8f5b)))) (q (q (q (w 0x397e36d86ee9b2b 0x414730c3bd1929 0x203c26184209cc7 0x1b42d789e311b6) (w 0xfb423d806300d6 0x42c2878121023e 0x32ec1e683bd08ae 0x4b426584f109e6)) (q (w 0x6f45af480f9af6 0x1d5e3ab8e3f0e46 0x2e9c26182850401 0x4cc04887dd0492) (w 0x73c0e682d905b6 0x3174180815302b2 0x225435e837d030e 0x8fc44588211112))) (q (q (w 0xc540ef844a98bb 0x317471fc3891122 0x154406f844f0abe 0x143c23d86c7064a) (w 0x38c0858d051af6 0x132c096880f01d2 0x399e1c4870e9ccb 0x10e431b8633111e)) (q (w 0x1d5c287847b1cca 0x3a4071810b1a0a 0x132c170812d101e 0x112a732cd7b0a76) (w 0x30d4545888f1c9a 0x38c3ab8e650b5e 0xb84096880f01d2 0x42c287847b1a0a)))))) (q (q (q (q (q (w 0x3172732cd7b0996 0x116451888950afa 0x1b1c2ca8439089e 0x1b1c1928889111e) (w 0x35ec287847b01be 0x38c0858d050eae 0xb84096880f01d2 0x31762658e6509de)) (q (w 0x143c23d8d051c7d 0x42c6bd8c5d0996 0x317640780e901c6 0x390271fc0630845) (w 0x1d4c1f98b5f037a 0x1e643bc877f0e2a 0x6f410447538eae 0x112c3aa81e11bae))) (q (q (w 0xb346364e418e42 0xc947208d6b16be 0x37c44586bd1c7e 0x3414287847b07da) (w 0x203c07480e30216 0x13bc1e682e1025a 0x14dc6bd84cb1cca 0x1b1c2838c5d0b56)) (q (w 0x11441ea453789ca 0x317429b817d0b76 0x42c68287570f22 0x4b440780e901c6) (w 0x132c73284ef05c2 0x235c4ac88ea8a6f 0x8b41ac86ee98bb 0x10e42b18637046a)))) (q (q (q (w 0x29d45af42358f86 0x1c2c6db45639ad6 0x112c0f083150626 0xdbc62e86bd0ac6) (w 0x1d4c11a855f0ac7 0x14ec40f83970b12 0x34143ab850f08f6 0x38c06f84cb05c2)) (q (w 0x28c42b1423581d2 0x11ec2c483d508b2 0x34143ab87910a1e 0x8d426584ef05c2) (w 0x8d607480e301be 0x6f610481bd0415 0x42c29b85910469 0x8d60968d7b101e))) (q (q (w 0x325229bc4571929 0x7c4f14563803e 0x1d4e287812108f6 0x1d4a3c8c01f0249) (w 0x4b46bd8cbb0216 0x13cc22b886110a6 0x1f0e11a84cb09e2 0x115c4838cbb0ea5)) (q (w 0x203e26584f109e6 0x15f4647481f8216 0x278a53aca3110ce 0x11ec43088530b2a) (w 0x31b6305831498bb 0x112c1c48c8f9b36 0x214c1c38c9588f6 0x2144265850f120e))))) (q (q (q (q (w 0x42c3e180e301d2 0x3a462e4387846a 0x42c48384cb0a1e 0x317611a87c3025a) (w 0xc1409781cf0fa1 0x1c8c01e8d6b059a 0x154429d8c930872 0x21844298c5d09de)) (q (w 0x143c23d80e301d2 0xdbc08589070996 0x217435e87c301be 0x8d442d8387025a) (w 0x116453a885a98bb 0x317411a87c309da 0x73c261809094eb 0x38c45a98dbf0b8a))) (q (q (w 0x15442af815910ce 0x31742278a7509de 0x2174265885b0326 0x241c2c480df025a) (w 0x1f0c1c3836f0216 0x42c4838aa7046a 0xbb2096c507046a 0x31dc44742358dd6)) (q (w 0x1dfa1c3c6310c6e 0xed23e1c35b046e 0x398c3a94a7586ee 0x1d4e1de8e3d10f2) (w 0x18dc31a82d30d15 0x158e090880f0ac6 0x158c1de8e3d0f59 0xef465d8e3d0ea6)))) (q (q (q (w 0x132c27884f308ae 0x158e6bd812d1cba 0x3ac43c886b0f11 0xc540ef83f68ea7) (w 0x42c3cc83891122 0x1d5c2658a7b08f6 0x38c075886b0ea6 0x38b421c47898996)) (q (w 0x1e662ca85970dae 0x3ac6bd878910d1 0x2423c4c563025a 0x1b8425484c3001a) (w 0x17140ac82690cae 0x38c41bb86b50dfa 0x1eb611f81930afa 0x1e243d6879910fd))) (q (q (w 0x21cc3a988750eae 0x3ac071886b10f2 0x4b4265856301be 0x35da2b1cd7b0b12) (w 0x34c42b180e900d6 0xd440da82ec8ac7 0x1d5e0218e528ea7 0x3ac43088530195)) (q (w 0x207c2b1812d109e 0x213c075886110a6 0x396a096c12d0ac6 0x130420e478986aa) (w 0x2246325867c8f5b 0x397a5a9cb5d0c3d 0x6c6334b5d869a 0x18dc31a868a98bb))))))) (q (q (q (q (q (q (w 0xa6e14d876498cf 0x6c416781ab0bf5 0x324e04a80608bf7 0x341636f83290e21) (w 0x662592c6b51649 0x155c3cf41998f3a 0xa8414d4db78abe 0x38fe2be88d68537)) (q (w 0x2222720c64b0be9 0xd3c7074e538afa 0x13c429b84f29c1f 0x3b40d789628a6f) (w 0xcce199868a9cb7 0x2c2a58bcb1710e9 0x2afc54b4e5d86e2 0x2a5e32589670692))) (q (q (w 0x2f9255fc1871855 0x7843094be58066 0x397e715842a8c27 0x2de2731c69f0be1) (w 0x7841fb4b79821a 0x39a62e885f09ccb 0x21d443b892b0d6a 0x92611f82489cd7)) (q (w 0x24d24d4c23f1351 0x8fc5154935847e 0x291611f8a449457 0x29824f7c23f13dd) (w 0x8fc56f4a61847e 0x286e11f8a1a95bf 0x2cba48dc23f1235 0x8fc5994b2f847e)))) (q (q (q (w 0x277611f89dc9667 0x2d12006c23f0019 0x8fc0084b45847e 0x5611f80148023) (w 0x2552218c23f0861 0x8fc5dc4955847e 0x2e4611f8b909773 0x32b2185c23f0615)) (q (w 0x8fc6924cad847e 0x257e11f895e9a4b 0x1ec209ec23f0279 0x8fc5a747b1847e) (w 0x370611f8dc0969f 0x23e211fc23f149d 0x6345de4a4f9796 0x2f4e36d8bd2977b))) (q (q (w 0x1fd2736c36f1235 0x1c7c5e04e6f801a 0x39c663e8ba69783 0x1f92739c18b19e5) (w 0x4f40068e75802a 0x1fc209ec4b50952 0x39de00680150022 0x2e3a2b1c1f90ac5)) (q (w 0xc5c7364b8f830a 0xdbc6c14e79831a 0x37c53182fc9b07 0x39ee1f6850e94c7) (w 0x2cba73ec2cf1ad5 0x39ba570c2c515c2 0x39be00a8b2f8022 0x6940d08b9d1071))))) (q (q (q (q (w 0x26de0e189b6973b 0x21ca601cc030609 0x257c1d74e7f92b2 0x1f42741c9351d03) (w 0x2572742c00d002a 0x38c722495d8d1a 0x1bca743c4cb10ee 0x1a0c1734e8986a6)) (q (w 0x340088e749d17 0x3a3630481ea9ceb 0x3a3e1a583510ed1 0x1bc2748c0eb10fd) (w 0x61c2e24e8b9d16 0x15442c48abe9d27 0x3a5e16382229d2b 0x351a74cc34d0741))) (q (q (w 0x48a74dc6bd038e 0xaec1244e9d80ca 0x3a8610f8e9f855e 0x922065c0cb103d) (w 0x54c042881f8262 0x1a2a751c9ef02b2 0x115c2794e8d9d1a 0x3a060988e809d4b)) (q (w 0xed2753c6a31c91 0x18c71c4ea9858a 0x3aae2b88ba69c73 0x10822a2c6d90a89) (w 0x4bc3fa4ead80ea 0x3a160088e849d5f 0x10e2758c27503d5 0x2e042298e2308ea)))) (q (q (q (w 0x164408b80e90b72 0x6a46ba4475877e 0x175c61783589aeb 0x28c44dc83d50c8a) (w 0x1e62617c6d709de 0x3a040a94eb39c46 0xe0472c8b9d06de 0x1a1c61783150aa2)) (q (w 0x6143918d6b009a 0x42c53d80e301d2 0x1e6406f812d0996 0x1d8c3c3879d0f02) (w 0x1b5c7168597197e 0x342c4454b9d8b2a 0xb3434383151cb2 0x3a43918d6b009a))) (q (q (w 0x2e740858a7b01c6 0x132c06f8cbf0f32 0x1b5c7168597025a 0x342e0988e82973b) (w 0x2e7427983bd0195 0x342c0a94b9d8996 0xd8c3348dc09d03 0x35141258e8115be)) (q (w 0xfb46178551062a 0x3acc391850f009a 0x37c07180e91d0e 0x1e6440e812d0996) (w 0x21a46988873031a 0x1d8c3c3879d0f02 0x1b5c716859710d6 0x21ac0658b9d0b2a)))))) (q (q (q (q (q (w 0xd244ef4b9d973a 0x71c2e883050be6 0x1a1c72c888b0d7a 0x35ac4468315059a) (w 0x3a43918e45009a 0x42c53d80df01c6 0x165c26583170196 0x32fc3cc86d71c5a)) (q (w 0x30bc2a88c2a93bf 0x21a40c680cb01d2 0x1e043c389df10e6 0x2e7465f879d0ec6) (w 0x4b426586d71c5a 0x165c2ca85891a62 0x11b4161809093bf 0x24d4740814f075e))) (q (q (w 0x6fc0e28b9d9a16 0xdbc0c282fd0342 0x3a9c1804c2f81be 0x222444a86b906fa) (w 0x32a617c0df185e 0x277c6178d0b8156 0x21fa617c12d1a62 0x30bc6b5c8691cfe)) (q (w 0x30be4ef85891a62 0x85c04884b10175 0xe3c7464dc1837e 0x391618883130e12) (w 0xb3418289231b81 0x113c00880a11c8a 0x1c8c38c84390eb2 0xc5c05587dd007a)))) (q (q (q (w 0xc441c081749247 0x3412482cd0146 0x2340458115060a 0x4bc4918009038a) (w 0x5640a981310266 0x1ae41be8e53030e 0x225406f80e301d2 0x2a0406588891042)) (q (w 0x132c28383170216 0x165c2ca85890ac6 0x277c6178d6b0156 0x35ec698812d0b12) (w 0xd844af82248117 0x1b8c124412d838e 0x277e2ab89d29247 0x1cee0f5875f0e75))) (q (q (w 0xc543058279009a 0x165c265850f1b36 0x1cea617c5630712 0x37a423e860b04f2) (w 0x12c2b183890e26 0x1cee48384cb0a16 0x35ae07180e90e45 0x30ba6e0c24d0749)) (q (w 0x9f43324c2f8216 0x10d62e684349ca7 0x22e0458c2f0e75 0x1cee3878dc7073d) (w 0xe7a617c4af0b89 0xb145154e5997be 0x192c35a8e629d03 0x94c0dd4e83990a))))) (q (q (q (q (w 0x18241fb4e8785d2 0x1d7438487970d16 0x142472283130622 0xb3c2b18a810b2e) (w 0x35ec04584cb1cfa 0x95c12780ae8117 0x39165c883b484af 0x223a746c18d15c1)) (q (w 0x16441c488db1cf2 0x18dc421870d0e1e 0x158c04588610c66 0x33fa2b1c08b10f2) (w 0x3a9e31a86370996 0x319a045c5630116 0x154439f4563859e 0x22c575887c8e7f))) (q (q (w 0x241c23a850a9d67 0x9645e044758996 0x2a6275bc27d1d6b 0x2f544104eb98ab6) (w 0x2b8649e8ae09d77 0x8720e1c1c314e5 0x212417c8a61055e 0x334027811485f3)) (q (w 0x88a75ec2fd0442 0x35475fce9f16fe 0x3b0642481f90262 0x11b4048807d1d2d) (w 0x3a5e760814f02a6 0x240c75e81bf05f6 0x5ca17cc18705f2 0xbe2761c28b0512)))) (q (q (q (w 0xe2408085071c66 0x2b8444942f98116 0x21242d582f915c3 0x5e409142f98116) (w 0x88c0318b4d1d8b 0x21240fc8a61055e 0x309661283ea9d8f 0x4545bf805d0842)) (q (w 0x3b040df8e97019a 0x130476389031d7a 0x13940c3810103f2 0x17604585d50a0e) (w 0x3541808ec314c1 0x16c08a82db019a 0x61c571858900ba 0x22c28382f91092))) (q (q (w 0x240c4b98b9c80bb 0x174570411586de 0x21240808d6f11be 0x19a430e405d8116) (w 0x25ce2b5886c85f3 0x3b1c145828902e9 0x3afa570c84914c2 0x21240fc8131025e)) (q (w 0x8840788b7e973b 0x3a5e48181f905fa 0x11b42b580a110d9 0x3740a781531166) (w 0x2860c3869305f6 0x22cc6e78c251ca9 0x28418080f116fe 0x5c4147839505b2))))))))) (q (q (q (q (q (q (q (q (w 0x61c0fc8b9d02de 0x141c2728e971206 0x162457083970baa 0x22c0c3810b15c6) (w 0x2861c4810b1c66 0x284147cd3111bd 0x3a3202ec05d0116 0x174449828f1092)) (q (w 0x168c04b405d8116 0x168c43640978dc2 0x392404b8c2a8143 0x61c47e837d125e) (w 0xa3e2d18c2e812f 0x25a17dc66b0cf1 0x23f446f80978afa 0x204a236cd310116))) (q (q (w 0x1742364ae182f6 0x8740ec89b080bb 0x11b64248a61055e 0x89410e80511165) (w 0xbf44818e9f01e2 0x71c424846d1056 0x174085808b11d2 0x360c6b788de80bb)) (q (w 0x42c045805d1126 0x11b616682fe80bb 0x1872415c6590491 0x10e24d8c70f0cba) (w 0x1342254b9d9ad6 0x4843ab8a7a984b 0x1b3a3abc10b023e 0x2bac02e4e498d82)))) (q (q (q (w 0xdf44ae8a329cab 0xff42558eac9d1b 0x346c2098b469d2f 0xb640df82488827) (w 0x346e530830105fa 0x104e36084131c91 0x132c7218d6b0f31 0x23623ccc10b120e)) (q (w 0x37c68d87990826 0x104e41a88e10d66 0x1e663ab83d109e5 0x13c42658db70e52) (w 0x132c483859703f2 0x238446b84130216 0x3a02209c10b1ade 0x35bc2098889106a))) (q (q (w 0x395402e80ab0216 0x346e09781728827 0x13ca740c0df1d19 0x1ba426587bf079e) (w 0x165c2ca84f111ae 0x2ac265810b120e 0x1efc0be89168f7f 0x35d437d47bf9d02)) (q (w 0x236434b88110b9a 0x222464e86cb06e2 0x1efc69886b311ae 0x104e02e8e550826) (w 0x1acc181869d1319 0x298423647bf838e 0x8840ec81ed0626 0x3c407b87f300ea))))) (q (q (q (q (w 0x1acc69888350216 0x1743df8aeb038e 0x15ec00a405d8826 0x17475944138ad6) (w 0x11b46b7887288db 0x21a202ec05d0216 0x35ac3cc446d86ee 0x157c6db84390e52)) (q (w 0x1e66265810b1c86 0x10e43968d6b0ead 0x1e6427783cf07a2 0x390c48385950b2e) (w 0x2c62396c4cb0216 0x3a7c124886d0cd6 0x1bfc37186e10ca2 0x13044d588490dfa))) (q (q (w 0x23f41be857d0f33 0x224c055872d125e 0xc6c04581f9062e 0x1bac0dc472d80ba) (w 0xe2439d41b986aa 0x241c2cb80e90372 0x132c27986d70216 0xf4427687568373)) (q (w 0x1ca43a887ed0372 0x132c2af8db70f3a 0x42c48385950b2e 0x23f41be87988373) (w 0x1cb42a881b9125e 0x22c18d83171126 0x6e6055805d03f2 0x1c3c33281e50629)))) (q (q (q (w 0x1fb436b83890216 0xf3c21c879d1ad6 0x2ac26584ef09e2 0x224c48385950b2e) (w 0xc6c045810b062e 0x25c47e466580ba 0x22c39681b90cca 0x237c474805d0636)) (q (w 0x35bc045805d0636 0x154455f40978216 0xc6c74a88de8373 0x5dc48b46658116) (w 0xa5c5a6821e8e5b 0x7e41d0839f02f2 0x224c3328ae28ea3 0x1996045831b062e))) (q (q (w 0x7641668d9d0ea1 0x71c35e83150622 0x224c08584cb156a 0x19941c4831b062e) (w 0x22c18d83171126 0x11643538c028ccb 0x13bc1e689e30bee 0x16dc06f80e90b1e)) (q (w 0x5f42ad8cb50eee 0x224c05584cb0cca 0x1754045831b062e 0x23f2332c1c70d7a) (w 0x34c404588df1896 0x17418d80970cca 0x19960208da4812f 0x21cc29a84c11aa1)))))) (q (q (q (q (q (w 0x25c2c4808b10fa 0xc7443483891ac6 0x25c02e808b10fa 0x25e2be893e80bb) (w 0x1760858d6f00b9 0x17d23a8c57b12e5 0x24d23abc64d07b2 0x1bec5cb87998ca6)) (q (w 0xb1434b83710762 0xc6c3598a3312f6 0x15ac2098b2e8f7f 0x2ad66ed867c92e7) (w 0x2cbe2b485791cdd 0x1bec1d986591269 0x300e1678d4e8cb3 0x187a6a8c38b1cb1))) (q (q (w 0xf842fa4d9d8cba 0x11ec6124ddb8392 0x132c28789070626 0x289e0758a26984b) (w 0x25ba721c1d90625 0x13ca72ac55f0aae 0x385c32345db8bb6 0x39661a489129c2f)) (q (w 0x3a060858589120d 0x300a746c4b70cf9 0x14d465b4e958216 0x3ab66678cb2996f) (w 0x3ace03183ed0841 0x244c480839b1b91 0x4cc0a8439b8216 0x6840d1821c9d7b)))) (q (q (q (w 0x3b061c08a3e9d7f 0x42c48983110692 0x6a45384ec3859e 0xfbc6da4ec7859e) (w 0x7a46d44db587e6 0x36761f68d9c9d93 0x6ea765c09b0175 0x194c12441bb848a)) (q (w 0x27bc74f88a6848b 0x3a7c413436b86d6 0x3b36325836b0112 0x195c1ec8e630df1) (w 0xe0450c4e638d6a 0x3b3e12987c29433 0x4bc0aa4ed18652 0x3b5634e80dc9da7))) (q (q (w 0x86c534884107d5 0x2cb45fa841d0432 0x16147554ed78982 0x3b660d08a689d57) (w 0x245a76dc9350765 0x24866bd89210b5e 0x396437e4edd81d6 0x28562658a150aa2)) (q (w 0x3b7e35686cb0d2e 0x2222770cec300b9 0x17476e8ee115d6 0x2ecc39685c29dc3) (w 0x132c29a89070b12 0x42c76e888901d6 0x3b8602e8ee1063a 0x208a2fdc1af0bf5))))) (q (q (q (q (w 0x1904412482386ee 0x24d40b84ee38dfe 0x39ee73d861a9dcb 0x2c2a019c033029d) (w 0xd244144ee78d3e 0x17340d885e49dd3 0x132c5d986fc9dd7 0x3bbe58588549ddb)) (q (w 0x3442778c97b10d1 0x5ec5264d1182f6 0x3bd649a83b49de7 0x216a77bc1b114a5) (w 0x7f40904ef98a6a 0x42c167831314a6 0x15a47424efb81d6 0x63463e8a2f0b86))) (q (q (w 0x35ec2c489130692 0x28be77d885b0a6a 0x1ab45608d5710e5 0x290417c4a2f945e) (w 0x1ba44958e309dfb 0x3b846988a2e9dff 0x17cc1ba8d5a945f 0x21da780cb0b145a)) (q (w 0xdc47774f0391ce 0x1ab450a4eef8632 0x2152782ca2f0d2e 0x170a42ac31906e2) (w 0x2bbc43d8c7d165e 0x3c260c685351e0f 0x196242ac85510e6 0xdc44ba80df0e5a)))) (q (q (q (w 0x1ab441a88730632 0x196472e8efe8cb3 0x1a7434b88550baa 0x3c146988a2f1dc2) (w 0x208e35688228cb3 0x214242ac10b1415 0x25d677086591df6 0x200a517c65d0409)) (q (w 0x3bc23c2c2ed0f0a 0x1b3232cc65912ea 0x1b3646d83190a6a 0x34c43668ea710f1) (w 0x3b6a366c659111e 0x994421891702ee 0xc644ae881101be 0x33fc43c83710df6))) (q (q (w 0x18d431b86ad0996 0x196444786cd0d2e 0x1b36333861e8cb3 0x10c2408c0511291) (w 0x2c04124484386ee 0x25d6170831e9293 0x3be2753c53510e5 0x3bec7534edb8c4e)) (q (w 0xc746ab86c91df2 0x1b2e3568d310d96 0x3a9e42a81ff14a5 0x1b2436585351111) (w 0x2ad2365c6ad1a62 0x236255ac64b058a 0x1b0434b8d311046 0x32da770c6cb1047))))))) (q (q (q (q (q (q (w 0x162442d8ef9831a 0x3bee18e8d7b1a62 0x3b7c3df8aeb10e5 0x3bec3688d311db6) (w 0x3b6e32c8ee10c4e 0x3a9c43a892b1e01 0x1a6434b86ad0dd2 0x33fa495c31d0632)) (q (w 0x372418987090bfe 0x213c08582cf120e 0x132c18c831d1256 0x1a5c58b45ff9046) (w 0x3a9c0fc86971dde 0x208e55a86d08e13 0x1b2c76d85ff1d85 0x3974427492b8cb2))) (q (q (w 0x21d255ac69710ba 0x1a6455a88230f7e 0x3b6c2ff87091256 0x7422ffc6cb0cb2) (w 0x25ec18f465984c2 0x2854434470983f2 0x1ab438488510636 0x1b2e36585ff0d2e)) (q (w 0x25ec4448edd10d1 0x17fe2ff86cb15d6 0x19ea2b1c56310f1 0x2c045c846cb8cce) (w 0x27c1244709876a 0x1efe087850c813f 0x17da411c2810c3d 0x1882495c3e1039e)))) (q (q (q (w 0x15f442d497b80b6 0x2d3a50ace3f0c56 0x1b845c883d9104e 0x235a413c5f30be2) (w 0x29a255ac85b0c56 0x18ac41c8a698d6a 0x2c5e0d081a71032 0x2c2c044869f104d)) (q (w 0x213a413c64b0d6a 0x217267fc8750c56 0xc8a72ec819104e 0x3b0e0fc8ea785c2) (w 0x215276dc6b511d1 0x256446f485583c2 0x17fc6bd85890b22 0x224626088909dbf))) (q (q (w 0x14de66182d30a6d 0x2c5a770c82711ad 0x25647704b1783f2 0x22c2c88b170c56) (w 0x391258bcd7b0b12 0xddc58b4eef926a 0x13044d58934962f 0xdec49a49ab876a)) (q (w 0x64c56e8c509df7 0x285642d80df142a 0xa4417c8b1911b1 0x1a9c16c824912d6) (w 0x257417e8301037e 0xb141d886b901be 0x63448d43b1862e 0x39fa4b5c32310b6))))) (q (q (q (q (w 0x177c4c94add81d6 0x2cba2efc08b12c6 0x63458c8c2b0cce 0xb142ef887710e6) (w 0x164456e8b1712d6 0x22c3128d7b0b12 0x6345d985c492d7 0x6344d54c518982)) (q (w 0x26ae72e8ee1058a 0x285642d8a1518a1 0x28541d8872d12c1 0x17542c885890996) (w 0x26ac4b5808b0c4a 0xec66bd8591162e 0x177c41c86b51db1 0x16442c4881d15ba))) (q (q (w 0xc5c5cb472d834e 0xec440c872d0d72 0x17fc76f8d7b162e 0xf345d98e828763) (w 0xec2396c4cb1326 0x2245c843b186ee 0x177e07585de92c3 0x21a2366c3fb0d99)) (q (w 0xec42ff88930bbe 0x177c396888a8bbf 0x177e1d8886901d6 0x298a396c3d913d5) (w 0x19ec10981ef041e 0x2e9c25586670d9a 0x1b2a107cd07130a 0x194433e42138956)))) (q (q (q (w 0x84c5d384b70d97 0x208437086e31d3e 0x1ae41078eec92d7 0x2144312888d12d6) (w 0x224c04585df0c56 0x177c1be83b10bfe 0x19a42558672841f 0x2243708249174e)) (q (w 0x25ae32588211616 0x19cc33a840d1045 0xf644b589dd0cd2 0x22342e88d870be2) (w 0x192c35c88210c52 0x305c20b8ea09047 0xda415786750cfa 0x17cc34f8b0b13ba))) (q (q (w 0x208c42881c71c82 0x2084107888b0c96 0x17fc1d888930116 0x2b4a107c5df0d72) (w 0x4dc2a743b1856a 0x33d209bc6930d1e 0x189c77545df8cce 0x208e3138c428bff)) (q (w 0x39ba4b5c3891ba9 0x19ac33949ab8956 0x28562a98bfe93d7 0x17cc20a825b0cf9) (w 0x17ca531ca2d10c6 0x1c02569c86304b6 0x367256ec6e10ae2 0x61c2e44b1783b2)))))) (q (q (q (q (q (w 0x305e3608ac09767 0x492621c4a10b71 0x3a3a628c06d02f2 0x1b8c4154cf58e42) (w 0x1be434f88629057 0x19e033812290c7 0x1bfa6c3c2d112dd 0x20ae4f786fd1056)) (q (w 0x21c2384e5d8afa 0x195c1ec85850972 0x39fe0d582e68caf 0x2c4a56dc52915b5) (w 0x1abc4a14b138d8a 0x27c631389f09d43 0x384a2f7c6bd0bdd 0x1abc5604e13830e))) (q (q (w 0x3b660d38ed89583 0x2cea495c6bd1255 0x9445c643c18782 0x2e363148dd69677) (w 0x39aa5e1c6c51785 0xefc2254dd78dd2 0x4b618b812c8897 0x3972415c6b51055)) (q (w 0xef44f14e5d8d6a 0x374e1df8dd293c7 0x36d208ac3170229 0x22443734db5877e) (w 0x295e0f38a568dcf 0x10aa4fec62713f9 0x1abc5314e6b871a 0x309665f8c2494c7)))) (q (q (q (w 0x25c264ac3bf1929 0xea76fc6b906fa 0x1ad476c403b8bde 0x3b6618d8aea8bdf) (w 0x28ca08ac1850229 0x192c6974ee18d82 0x2d3e1ec8b4e9a5f 0x3bae2ce85690b7d)) (q (w 0x1bf437f86e30489 0x1082776c9ef048b 0x16740504eff87fa 0x3c0634f87008143) (w 0x12a625a84a90019 0xbaa09dc13b068d 0xa040fa4347835e 0x3425ac6cd0426))) (q (q (w 0x28942104f058012 0x3c2e3358248944b 0x1082762c06d1d89 0x1342254f0d80c6) (w 0x3a40858a7b062a 0x217a787cb790996 0x2a0e541885d0c4a 0x3c4642d862911b1)) (q (w 0x3c4e27881170b6d 0x203c787c5971e1d 0x21da407cd7b0216 0x236278ac8750c4a) (w 0x3c3c6bd495b92b6 0x27745c382489e1f 0x189441e4b878d72 0x18cc6cd4f179072))))) (q (q (q (q (w 0x83c05583890196 0xfcc64a4f198216 0xe244838a8f1e1e 0x42c78c80e301d2) (w 0x341e5420f841e 0x1bf278cc011002a 0x374a78dc69f0d22 0x6c43c24f1d88fa)) (q (w 0x3c7e082811e8f0b 0x298a790c6e10df1 0x298e2e889430c96 0x3c8e2b6857f1d09) (w 0x25f607984dd12f9 0x345277ecf1b1df9 0x160c3eb4f258b06 0x3c9e009800b001e))) (q (q (w 0x3bb4794c2b30769 0x11f42254f2b86ee 0x3cbe14c87cc9e5b 0x3c1a798c62b1005) (w 0x15fc4364f078a5e 0xa0c1244f338ada 0x3cde32e894e9e6b 0x1a843708ba110d9)) (q (w 0x3cee36089409e73 0x29da64ec31d1939 0x3cf62e88a778392 0x2e82130c2610491) (w 0x379a6a4c6511a92 0xb441744f3f853a 0x19746ee8dea85a3 0x42c719810b1b36)))) (q (q (q (w 0x21a47a0c3891bbb 0x3d162698da49e87 0x1d642698c670ec1 0x94c19481eb1b4a) (w 0x26cc13a801d152a 0x258c6e483131aee 0x3d1e08580ab059e 0x33547a4cb17129d)) (q (w 0x21cc2c88f4b9446 0x42c08f81771e0e 0x1fd2783c20f10de 0x2f1c7a34f4d81e6) (w 0x3c1c08582cf12c6 0x2a725e3c5fd1aee 0xe3c7a24a9d81e6 0x2ac6b18cd50a1a))) (q (q (w 0x37041764f078216 0x42c7a54dc186a2 0x207c0b94f458b22 0x3d2e246848b052a) (w 0x3b2a7a7c6c11551 0x1342884ecb80fa 0x1a7c36a89b09ea3 0x14bc66d49b18d2e)) (q (w 0x61c4cd4f538d42 0xf127abc5751eab 0xf8c2268011002a 0x5f41d043e387d2) (w 0x3d4e7a986fc87d3 0x1432617c187185d 0x4240334f598992 0x3d147ab888880cf)))))))) (q (q (q (q (q (q (q (w 0x42c1078c03110a 0xf7c3f94f5b9e86 0x160c35b8503153a 0x16244ac88bb06ee) (w 0x48c511851102ee 0x39f4020804d0992 0x83c0fc8da5007a 0xb3c08583130156)) (q (w 0xa4accdc9071e 0x28fa001c1b10356 0xc8c6e4838106ee 0x39c06f85fd12b2) (w 0x25667ad8bc701c2 0x42c66a8f511e0d 0x15d41bb8f52947f 0x21bc06f8f4510e6))) (q (q (w 0x3d6c4ac820f12da 0x1ab47a74959978e 0x11341e3496d92b2 0x39f66018884978f) (w 0x39f41bb81931df9 0x20b445d857d1dda 0x1ab4107896d1e8a 0x256608589590d82)) (q (w 0x83c4ac896d10dd 0xe841c2877292b3 0xb3c001496d874a 0x4d400a40038156) (w 0x15b42bf8e6e9cfb 0x3bf6268850c8aff 0xe4c7954f078b2a 0x35fa7a9ceed1ea3)))) (q (q (q (w 0x60c7514d7f89a6 0xe3c0ed89ec9d47 0x2de04a80b69eb7 0x3d7622f848d0021) (w 0x37ba087c10f1759 0x235c32081b11592 0x2282564cc850df2 0x1adc3c2882901be)) (q (w 0x20a441f82ec9143 0x194c777483f8362 0x2eb637e86ff0dc6 0x37ba777c6b51941) (w 0x18944724f5f859e 0x33361678ccc9ec3 0x1adc2c181851759 0x1a145814bad86ee))) (q (q (w 0x42c7794b038992 0x329e18e8ca69ec7 0x1aac28180d105bd 0x1adc2c18ce285bf) (w 0x3a0c37083e299c7 0x1a845644e83990a 0x2092450c6b71142 0x19042818ac9879a)) (q (w 0xd2437e86ff0d42 0x1adc3c280df1142 0x3d9635084fa9143 0x1adc28180df152d) (w 0x336c0bb8a8c952f 0x3d9e2ba852f1336 0x9127b4c0a30939 0x20d45d642459666))))) (q (q (q (q (w 0x3dae2558424906b 0x70c74f88a70491 0x70e325869f0dc6 0x15d4122818d1ea1) (w 0x63453a48a78d6e 0xbfa53acdc90702 0x6840d28371062e 0x3bac6a48ba69ea3)) (q (w 0x15d435b852f0982 0x1d6e3ad87e89dd7 0x30be2ba85a3185d 0x17bc64281c31d05) (w 0x2a8e0f08aa29d07 0x259c455869f05e1 0xbc63258c85090e 0x2e1a243c44d0791))) (q (q (w 0x7843c6437b86f6 0x22ae1c687688f1b 0x25ba5c3c03b10e5 0x160c4504f6d84f2) (w 0x2eb27b7c85b156a 0x3b8a7b8c8511032 0x114c2db8c210aa2 0x30847744ee3841e)) (q (w 0x14345af80c11dc6 0x15443c280df1606 0x1adc10784530b6e 0x1432060c1b10c56) (w 0x1e1406f8b03022e 0x160c0d8862b0d6e 0x21a2060c5910182 0x20745d64b038076)))) (q (q (q (w 0x2c0c7b880c10076 0x2eb2060cf710182 0x306060888b1072 0x2e1c0608f6f11ad) (w 0x2e1a060cde30182 0x235c55a885b1142 0x2a5a060c5830182 0x228664286a107ba)) (q (w 0x1adc1b8837510c5 0x228458189670c96 0x19e2431c0c10b06 0x16e41d2849f052e) (w 0x192c386865d02fa 0x259c1a48c850daa 0x30443185830b22 0x2a5e15a824890c7))) (q (q (w 0x218c5c388a10181 0xdf423640c18b06 0x218e32085f088db 0x228635b8f650df9) (w 0x30255acb971039 0x2ec43e84b038b56 0x14325afc183175e 0x2e5e2688b878216)) (q (w 0x16e2771c06b1535 0x1c32562c591158a 0x1a044868e539ca6 0x14340258dd29dd3) (w 0x12b4742404b8a16 0x215444644ad8972 0xfb42848a249ecb 0x1aac17780808a13)))))) (q (q (q (q (q (w 0x39c070872285df 0x3ba43ad81ea8d57 0x7e44a7847d0c16 0x1444026850d1606) (w 0x3ec08a475b8216 0x1e5e3cb875c822b 0x358c66a82750eb5 0x31ba3adc5910216)) (q (w 0xf742104a259be6 0x19ac05182949607 0x3354302851098df 0x2234312888a9edf) (w 0x368c41987009ee3 0x21ca419c69f0d6e 0x236442d88d70f1a 0x3d647b3478d91b6))) (q (q (w 0x42c2ba8d790b12 0xec541875b0f1a 0x1be435087b88f1b 0x15d43c686b70c96) (w 0x198438740c18182 0x634428478d8716 0x15d435b8d489ecf 0x14c20e4d498a5e)) (q (w 0x30bc7754f73884e 0x1d6c41a8888985f 0x29d61628a74906b 0x29d44538f511039) (w 0x30641a86b70182 0x3060608c2f1069 0x42c1c48c8f1bd5 0x12ac25b800c906b)))) (q (q (q (w 0x30641a80c0914f 0x20d608483f30a21 0x144253ac1911c3d 0x42c6f58acf0e16) (w 0x30be14b8cfc959f 0x3043ad8f5711b1 0x1a6c15540c192b2 0xec06042ab8d4a)) (q (w 0x91c121837a8183 0x2454143821e848f 0xf1411f8249161a 0x8fe34e82db05b2) (w 0xb6e154871f0ed9 0x48a3adc2e112b1 0xe34388491582fa 0xd245df4c8f8dbe))) (q (q (w 0x23940d884e89c3f 0x3bae358894289d3 0x4400680150f95 0x3d5e0bf8ab89ea3) (w 0x18d431986290c1d 0x2cd63338b349eeb 0x13c27bbc6930a2d 0x76c71049cd939a)) (q (w 0xb3c00182e683b7 0x16742b385c08007 0x3de65a483129c43 0xb3c07080e703b6) (w 0x3df60f38b229ef7 0x187430d805f03e9 0x1a5c34e8b009eff 0x24fe2b4893e9f03))))) (q (q (q (q (w 0x3e0e44280c1110d 0xe5255fc569157d 0xdd464843958522 0x21bc10788709923) (w 0x30410787d69f0b 0x4c005800f1062 0x2afe2ce8abe9f0f 0x145a7c4c5751335)) (q (w 0x167c44c4f8b87f2 0x167c2948f8a9f1b 0x54c01880909f17 0x14a4579403182aa) (w 0xf1418587ac9f1f 0x14a40088015001a 0x234c31588ca9f23 0x83c6734f9390b2))) (q (q (w 0x1a9428b4f95885e 0x3e6625d8e6e9f2f 0x3dda49fc59b127d 0x2df428f4f778d1a) (w 0x36742854b7d9f1e 0x6c08f4d9d9832 0xa7c568401b8246 0x30dc3b24ad182fa)) (q (w 0xb0405e4f9b979e 0xfc6224f9d898a 0x3e7e63a811f024a 0x3e8636283fb1669) (w 0x146a73fc3571cfd 0x94c1034c839906 0xfc00f83c09f47 0x47c09284f509e2)))) (q (q (q (w 0x10402186109f4b 0x1e9a7d3c7b30246 0x3ec4bb4fa9853a 0x30b41d149778d7e) (w 0xb540208da8985b 0xc4418a801b0246 0x145a616cb7b185a 0x145a7d5c69d0d52)) (q (w 0x1f5a7d6c3c70792 0x1d0e2a8855b0e86 0x2ae27d7c65d19a5 0x14ac3684ab982f2) (w 0x1a0c30c85f49f63 0xd4c17682e90352 0x10ec22f8dae8c33 0x83c06088ba88bf))) (q (q (w 0x3ece1cc88589b5f 0x69c3104fb590e2 0x20c436283ff0346 0x21c40608f849f6f) (w 0x17dc6898a2c9f73 0x15ac2264d138d5e 0x3afe1628ebe9f77 0x6b44118251040d)) (q (w 0x3bbe3258eee9047 0x1ef27ddc57b1f75 0x1b4c2cc47bd88b6 0x3ef61c48d9a8da7) (w 0x2c960d381a11649 0x13c206dc57b01b5 0x6842d44fbf899e 0x15cc57641a7834e))))))) (q (q (q (q (q (q (w 0x6840d28d5e95db 0x2e4e5c9881c9abf 0x37c0758c131039 0x183a609c1a1034a) (w 0x1ae440e460f98d2 0x2baa609c0eb1826 0x6345784c69863a 0x357e6af881c9f83)) (q (w 0x6941a483531725 0x159c2e14b938342 0x25de2bb89769f87 0x1c8426885950f7d) (w 0x39c07580e10ac2 0x159c22645618f82 0x130c56147bf8ae6 0x1b0c29585168f83))) (q (q (w 0x38c07487209f8b 0x148c35d85009f8f 0x32062938c809f93 0x15927e5c6bf09f5) (w 0x13ea2b2c6bf0aa2 0x1afc64c4fcd8a66 0x65626381949933 0x37ba7e7c073016d)) (q (w 0x189c61c49cb9396 0xc6c3684fd18b9a 0x3f566e285b69fa7 0x8e412d82651979) (w 0x3f661a98e8a9faf 0x109a5dbc18f176d 0x13646404fdb914e 0x3f7606f89629903)))) (q (q (q (w 0x2fc27efc2cf1c85 0x15bc006497b92f6 0x101456c4fe18b02 0x1afc6004ad98d8a) (w 0x3f8e2c184fa9803 0x9441d24fe58d6e 0x3540a74fe784b2 0x13746004fe9819a)) (q (w 0x3fae1a781da9803 0x278473f80e101ce 0x3fb6167831312c6 0x16ec2db8477094d) (w 0x24262cd8908894f 0xf8a6a3c6af1a8d 0xffc3d643e38b4a 0x3fc62b784fe9fdf))) (q (q (w 0x1afc26e80f509fd 0x3b6e3568eda9fe7 0x16ea7fac5a111a9 0x3a322ecc55b0bb2) (w 0xfe40064ff78caa 0x1184737430b8616 0x39ba7fcc5470916 0x12ec43d4ffb8ace)) (q (w 0x9227fec5c30b92 0x34247c24fff8522 0x21fa800c87f09ca 0x111c43950039a12) (w 0x3d3c43b81e11e12 0x213c4b2900110de 0xc7c801887110fe 0x111e800886f18f6))))) (q (q (q (q (w 0x1a6c5d0887b1af1 0x21bc43f85751282 0x3c2636390011272 0x1b4418e8de310d1) (w 0x400c43886c71272 0x3c244399001088e 0x2b342598e6e888f 0x12fc6134acd8cf6)) (q (w 0x60c3358e6f010e 0x1b2a566cacd1e13 0x4447d646cb897e 0x2f1260acc150226) (w 0x12bc7cc4bc5831e 0x36444b985c29e9f 0x25ce2d0818715e6 0x25ca579c31d0da1))) (q (q (w 0x11947fe49738a56 0xfb420e8161031a 0x213c29a84c11546 0x1ac43578c691547) (w 0x3e664b9887110ee 0x21ec509c3d91425 0x2b0434c818d196e 0x2a8c4384fad9f32)) (q (w 0x254c43d8ef89547 0x3eb4364869b1546 0x25cc7cc8c690a6a 0x99c7ff487b90ee) (w 0x2a8e19b867d0cf6 0x3e6633982b30cd9 0xed27d6c189076d 0xb540ed4ffd95be)))) (q (q (q (w 0x213c4a18f0283b7 0x243c43e8591063a 0x243e43e85910216 0x3c0e1c6838f1781) (w 0x1bb43788645120a 0x111c1cb86d710f2 0x21f4357887510fa 0x243c68e88709fff)) (q (w 0x30627ffcfff10fa 0x3e6433e50018cba 0x400e35786c89f33 0x3cc3fa84d9130d) (w 0x1ac426c84f91992 0x111c2a8855b10de 0x250c43e50058d86 0x401c1ff8f76a00f))) (q (q (w 0x21c48028fff0b12 0x2ca2803c87d121e 0x3ddc43a83ed0c4e 0x3022594c1e10d5e) (w 0x2ca43644c0987da 0x3ffc2c4900710ee 0x243c43886c3200a 0x243e43e831d109e)) (q (w 0x243e48786d110f9 0x1b0410286910d9d 0x40162c88f6e9fff 0x2b7c1b986691489) (w 0x40260998172a00f 0x2a1456f8acd0132 0x2b3640e82c90312 0x2b34805c17b0ff9)))))) (q (q (q (q (q (w 0x246c1598ade959b 0x403e5158185201b 0x24e42968d3110e1 0x287a487c90f10fa) (w 0x287e30d861d00be 0x21ec6bd8f3b10dd 0x21ee43e890f10e6 0x21f4487897310e5)) (q (w 0x21ec2c48ef89e77 0x243c4398f3b10e2 0x2c1c285487b90fa 0x12dc646490f9832) (w 0xacc5998960960f 0x2b6c1eb8e6e92c3 0x2b6626c8ad91fde 0x173c40089531ff5))) (q (q (w 0x136456c8f150d76 0x19347344ad98a46 0xffc7fc841c9df3 0x15bc7374f3b8406) (w 0x3fe62e78801096e 0x1ff47fdc17b0249 0x3fe4213806300fa 0x213c1ee8c1101be)) (q (w 0x173c79d88770c52 0x5ec0914f3b87ba 0x18c03e87fd1ff3 0x13644a5810113aa) (w 0x122c2d28e6e93ab 0x33fc10189d5096e 0x27562928f3b1e2a 0x27564ea8ad910e5)))) (q (q (q (w 0x13f256cc1110fe9 0x15444ff4f3b882e 0x13143fe49ff90e6 0x27fe43989ff02f6) (w 0x27fe4ff856b1e9d 0x127c2628ddf0ff9 0x3c0e1c48f029bbf 0x4927a7c17d1745)) (q (w 0x8603480ad0042 0x1b0c29384d90a2d 0x40463278e68815b 0x398a618cc311899) (w 0x3c541fc8e6f165e 0x14a47f7841d127e 0x111c43e8fb90982 0x27a47dc4c4d8dd2))) (q (q (w 0x398e374844710fa 0x404e2dc858914cd 0x27ba80acb33104d 0xffc67f86c5168e) (w 0x111c43e8fb91e2a 0x404a80bc81d0dd2 0x12ac73784df0dc2 0x3ee424f89ff096e)) (q (w 0x404e374844710fa 0x3ef41c48dc71bcd 0x21f47dc85210202 0x1bf280cc6e9088e) (w 0x4064349901b8d42 0x16242c98b570fda 0x16ec2dc85510ab2 0x21d4312887910d6))))) (q (q (q (w 0x275443783ff0d8a 0x21f478a817d1f72 0x108280ec6e9088e 0x39bc37e807b08ca) (w 0x137c15585df0fea 0x1a8434986a509c2 0x3c541ff86c519fe 0x1ba4223887d1f72)) (q (w 0xe240208314a03f 0x38c09187e90e36 0x14847cf81012032 0x16dc63a85890b26) (w 0x21f47dc887910d6 0x40860be86e9088e 0x3c6c31081d913ad 0x407c81085510b5a))) (q (q (w 0x18940be9013203a 0x405c1ff86c510ea 0x3c547dc89d510de 0x4076374844710fa) (w 0x14a46268d4302c1 0x405c80e88730982 0x3ee478a83ff13aa 0x3136374844710fa)) (w 0x19446a1c9e91cdd 0x21a4162821319ca 0x3c547dc8cff189a 0x405e374844710fa))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150150837689940076354300782198788),(2,423386198426525717),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,2147663877),(16,360305563516649477),(24,66498447197157976790220944),(25,6936718953624573739141),(29,16980287669),(34,151043193563002863555249766407),(37,262474119405294048980687765580),(46,6235476935654773530676),(51,47831507533831),(64,1031445275242807444),(68,139103590383803),(69,66527433515093),(75,139103322226904),(78,9150521906049252991096),(79,837764099563708551),(80,1117016417612955768),(82,67102983767830900373586054),(85,67),(86,1121518367436087494),(91,7674566190327542120583),(96,139102516093015),(97,155035032051733),(99,155037179535383),(101,477429394961874964),(108,9076798002144061571207),(109,1013431976446238880),(119,56631627472937),(126,7859128219301800099880),(135,47832111587335),(138,959372835650085026),(142,68725584339004),(147,74961370777932934717407352),(148,4362510374),(150,8449478080004202184840),(154,1126021967399051411),(155,1103503969262198971),(157,9224358429639392583858),(158,1135030815786934396),(174,1004423675800354956),(176,8412688191693260423366),(202,1013430876934512785),(203,123706870472837),(204,262474119626695511910847709250),(205,218259904036963),(206,224307217989731),(207,216060880781411),(211,15369674915),(220,15101313117),(221,262473513614020486333089488900),(222,722988418703555085364703068164),(225,9335183030711477412002),(232,810742502202318980),(233,1026915284316102788),(234,1026919682362613892),(235,8523422683936004055175),(237,262463237486290336104581316612),(241,468430988847120391),(245,10847144907794660253702),(250,95668787273862),(251,126455515504774),(253,292768064666509353),(256,62871226962398830050443328),(257,127008492937429),(258,1121527164602957921),(262,8412683654554367066212),(263,16979255381),(265,15503843504),(276,1013430876934635713),(279,15101239489),(282,4612176961917619044372),(283,1806001728584532012),(287,38386042690662957084099721668462919812),(290,9335151500565344010402),(291,139102986395829),(292,102266259734690),(299,2951753796110950449160),(303,1067459227310989472),(304,851282595832701090),(315,3355828239),(317,990910679573176468),(322,68009752131199995640807559),(327,123709823770784),(329,131401304367238),(333,14610298719827592028177),(341,127007754363015),(357,68726725238869),(360,32989308690452),(365,32038674262801896899411984),(367,41543364945224170936768836971429052596),(375,41543364945225077852526003675423219877),(376,9335174031760036692136),(380,1108012517094187174),(381,1062963875161702575),(382,846777897163456660),(387,101167217877125),(388,564564738657337358001124933777),(389,981902929958592674),(407,67076719501344),(408,262474118076930293647676858374),(409,441397847687389234),(415,9076770979996205965462),(417,1121518367436087446),(418,7969876198701979140116),(419,238718270792957957),(431,995413179688255574),(432,1031430430090764457),(437,9335115464621230989474),(438,869294245227577508),(445,1139531664151920802),(451,105561505751093),(458,131404525985978),(460,1026920227353051177),(461,47834460594229),(462,1013431426019229760),(472,936844940499099784),(477,80273342496835),(480,32039670540121858879045636),(481,125359158239381),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(489,1459212463857246212),(490,1459221259950268420),(497,8449613206687674122437),(500,53330676531260),(501,1026937276964839556),(506,1468220762757849094),(507,1468229558850871302),(517,1035945575865442438),(521,123709890871443),(533,7382483003),(535,981902380337037398),(536,1139516821214609553),(538,3837386693624248025165),(540,15053020595190753755202),(542,923326993851793540),(544,468430990793490473),(545,932334193106534532),(547,136901278269492),(548,986377388634980484),(549,3763487110841554223108),(550,119860593524899),(553,53332622811168),(558,37480722217145821701881905),(559,8707899143418367312046),(561,1031443076219535558),(566,139100905013300),(570,3911146644473165553685),(575,4058707082415199346758),(579,65894242622850078675615876),(585,8818579613909079687364),(586,569517103277352646072343863432),(595,12396648917279309037584),(596,123709689569413),(598,981899629007347752),(602,127007485919366),(619,14351972260597132320786),(628,1026879545892315177),(636,1121517267924459668),(638,990910679573102740),(642,9261364524272049627284),(644,7674728292422779461664),(649,999917878962151559),(652,999917878962077846),(655,123709488226454),(667,247613700556247612757293187076),(672,22541464928263),(673,53332488609824),(674,4612109407376003186714),(676,74357940935342691024781490),(678,67707742001203571661652110),(688,1002760449472315026431912878101),(689,12080472146),(690,959382182505652317),(703,9335047913926496256052),(724,125909249728676),(728,1837515932202229766),(729,127008023109777),(743,125908847091925),(745,15436906723),(748,563003285440143392),(749,3726688205987186515988),(751,135255434215631),(759,16980418723),(762,129757741613220),(765,262463237744585285533027155974),(767,486445391383273513),(775,98531513050719486512644174),(777,495453140528185385),(779,10133946406),(780,8449491560009778503700),(783,130857387475110),(785,563007134804648013),(796,60479649800257),(797,2535576054278599099717986134999084),(798,33551602663459632861003820),(799,4464575992129231691817),(803,1639370194458083372),(804,110016824845891427021455428),(811,139103590523025),(812,851279296895164548),(813,1135037413527748780),(818,252559716987521837668862337028),(822,131407076245678),(853,1842008535035191302),(869,139101979672721),(870,15503843494),(872,16711876792),(873,262472306053458114634320543810),(883,9335065929424920166576),(890,125909182619784),(895,139104060407996),(897,46733271146546),(900,75564985024914070546170016),(906,1751936540138848260),(907,1121531005711491109),(908,1769950938648330244),(909,1787965337157812228),(910,74357940935341591244529842),(911,1751958533056086060),(912,1823994134176776196),(913,1842008532686258180),(914,81919790981188),(916,3252489),(917,3318025),(918,1139544861513105613),(919,269902968788186869195566759980),(920,68723839295520),(921,2150168177918171692144604718940204),(923,33539064479766),(924,3350799),(925,110621213959702601924067388),(926,122060287959175),(927,14832607357),(929,4361203391989789400602839052197981),(930,3318043),(931,3350811),(933,3318049),(934,3350817),(936,1117016417478754424),(937,454899300049461268),(939,15369609380),(941,139103723774005),(943,3350823),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(952,1139544860908814515),(953,14905446628855839596585),(955,563003285440184340),(957,50583642480708),(961,3350845),(962,76472675126447617643716628),(964,563017030409134125),(965,3252549),(966,67077122039855),(967,3318085),(968,37935298805765),(970,3252551),(971,2679079),(972,1139541010806202530),(973,14794766178158820032578),(974,14942340130748496445506),(975,14610298737421724516418),(976,14942268070955837972498),(977,14647120165776485146642),(978,14757800630218742456338),(979,32039854998555396720312336),(982,123709555261636),(983,8191286718314249896071),(984,76473561164703735578198178),(985,544992186538844167),(986,15052948535398095282194),(987,1121530463137751224),(988,1031448024491663570),(989,9334899274795613192337),(990,269902968640626434002379194434),(991,1013431426489106595),(992,1013430876867133585),(993,37480611406061045989883948),(996,3318111),(997,80273342496875),(998,35737349513248),(999,3252585),(1000,756685010740740136),(1001,1026900988382969956),(1003,954843394345042004),(1006,864771401797632064),(1007,12818817134),(1010,1134987379439861884),(1013,963850593599782998),(1016,1035908187637710950),(1017,1008886589873487968),(1018,810728206269186100),(1019,1121523315238346888),(1020,6308765718),(1024,125908511531215),(1025,3984965149811403989012),(1031,32040297805986507075895358),(1032,564564738657337358550276563076),(1035,1040449722765156487),(1037,1013422626436186257),(1039,95669055668379),(1041,3837386693621563334694),(1042,3984965149812410720297),(1043,1139536612759666850),(1044,3837377668281373466665),(1045,1139536614571491490),(1047,9335065928322052685958),(1049,626468994877572400713564594212),(1050,56631157776391),(1051,544994935452770340),(1053,9261364524271848161428),(1055,544758907138607916221928480809),(1056,139103322087600),(1057,139101174251665),(1058,68726255427661),(1059,8707894630472018731177),(1061,16980222145),(1066,56630687735849),(1073,1099004218327990381),(1078,1117012568181407864),(1085,106114952658996),(1089,1013430876934627488),(1096,139103590686896),(1100,1013431976714764495),(1102,139104060350652),(1104,9335043411976606220476),(1106,16040017982),(1107,14631444613),(1108,468430992873914404),(1109,1819512527802187820),(1110,1108005919353659542),(1111,9002979499002228670612),(1113,1116972980930379896),(1115,103908211294240),(1121,463926290513526825),(1128,549493036447842323),(1134,1652879341253935148),(1139,56631157776425),(1143,14647264289761727758386),(1147,136904567349432),(1149,61029270994966),(1151,47834460495904),(1152,46732801212438),(1153,846777897163497605),(1154,8389378110),(1155,51682885672982),(1156,9076811514592278274198),(1157,35738288988177),(1158,6308913214),(1159,74357461319943989628690514),(1160,1103494072113733764),(1161,5704745013),(1162,53330676203528),(1163,5838733332),(1164,8254898198),(1165,869298094524874912),(1166,51682885484566),(1167,4161183766),(1168,53332153114644),(1169,1139548706112372898),(1170,846776246486589580),(1171,292768063391268881),(1172,118211795656837),(1173,125909249466501),(1174,1067469668241670228),(1175,134702322122872),(1176,8449559153044570308740),(1177,1134995625105686592),(1178,106115691282594),(1179,495453140528439366),(1180,977380083239649332),(1181,977386680309416000),(1182,1116981226327769152),(1183,1139534415481471191),(1184,136905708282069),(1185,136905574113496),(1186,7932847631706153353351),(1187,1139544861513105604),(1188,75564874335436931207626914),(1189,1040450275608510614),(1190,81920126361622),(1191,60479448473622),(1192,968383332164452484),(1193,9003024536647971258573),(1194,9335178503470605254818),(1195,8188051521),(1196,139103724535895),(1197,8486529217774857560160),(1198,1112492474403037332),(1199,869296994543542434),(1200,1139536612759576738),(1201,3557064724),(1202,136905640345652),(1203,139103590645948),(1204,139104663568468),(1205,56629211340841),(1206,14905446628855973748768),(1207,262470492037476332793191841836),(1208,1098981675520925843),(1209,1121520016703258676),(1210,105565532782645),(1211,123709488275637),(1212,9002857885867424759941),(1213,9076838540037124849815),(1214,139102718173331),(1215,118761014739080),(1216,15101255840),(1217,139102986543292),(1218,16980222140),(1219,1108004270019068039),(1220,118761551667347),(1221,69219120699700039325655188),(1222,136905707921577),(1223,869295894495002760),(1224,53332488675393),(1225,47834460618772),(1226,6510305342),(1227,139104194699472),(1228,9335052421375286984858),(1229,123709823819936),(1230,9335065933273479381197),(1231,46733808001044),(1232,9113790571682373214356),(1233,139104999973045),(1234,131407076188334),(1235,130855844028613),(1236,8302007725051375820960),(1237,981899631423553588),(1238,1139546511787131068),(1239,869295894495019144),(1240,138004212793406),(1241,4026966036),(1242,118761551667348),(1243,125907236135081),(1244,8389361724),(1245,14966276161),(1246,4362469408),(1247,4362485798),(1248,68725651284021),(1249,563017029805285453),(1250,123709823819969),(1251,118761014722696),(1252,118761551667336),(1253,4612140932571314167849),(1254,414377898989232148),(1255,53332153090118),(1256,13540387581146570522690),(1257,274854729019115366590001463342),(1258,7933059317379904643124),(1259,6308765734),(1260,563007134804353069),(1261,477438192128532521),(1262,1139514621721690274),(1263,20771439044079435217917081348699865134),(1264,4026966052),(1265,32040223973969267557703684),(1266,62871226962398830050476096),(1267,53332153114694),(1268,16980336855),(1269,129756332417199),(1270,4161183782),(1271,139100905914530),(1272,463926291520200745),(1273,8191219155523746316430),(1274,130300517498972),(1275,468429892288651341),(1276,15905824860),(1277,76473561164703736517083198),(1278,3800484171886811750438),(1279,121510062096436),(1280,414377898519330836),(1281,401455),(1282,11207712818),(1283,90713266470932),(1284,563000536660975669),(1285,3557081110),(1286,53332622934081),(1287,7084360425570017443892),(1288,12818227238),(1289,134155788370125),(1290,2515288691101253948370709012561964),(1291,563003286044188737),(1292,869291495843684413),(1293,1135037963283595468),(1294,16711868629),(1295,9076870067985174700209),(1296,6510092336),(1297,6510272582),(1298,3837377684774383362065),(1299,83018832584736),(1300,123709353934984),(1301,106115221553314),(1302,1121526064957112516),(1303,1121523315975774305),(1304,8389492828),(1305,139104933036216),(1306,74356907868128918664118280),(1307,73752924623181822760534108),(1308,67626139820052),(1309,68725181521973),(1310,563003285440045109),(1311,459418844877094916),(1312,869298093920936096),(1313,53330676187144),(1314,1135037963283333292),(1315,999903583431557270),(1316,563017029805252677),(1317,103912238432348),(1318,22542136033297),(1319,16912310364),(1320,50583239688245),(1321,5704687652),(1322,58035080926042198874169384),(1323,57181517258799),(1324,563009333223923732),(1325,136354073288824),(1326,10804690952),(1327,139103322153153),(1328,103915996954786),(1329,76473745668179320697684136),(1330,563000536661000252),(1331,1126021967399051474),(1332,139103590695076),(1333,382843355278901268),(1334,936845489248239752),(1335,9002839869819446468756),(1336,46732801359908),(1337,1139536614974136484),(1338,1013431976714764433),(1339,1031448573777354885),(1340,6308741171),(1341,5839142982),(1342,869299194305118384),(1343,563003285574426677),(1344,5839167558),(1345,1035953269896061033),(1346,106115624304785),(1347,963849490866184201),(1348,108308070047826),(1349,2751725575),(1350,9999482902),(1351,47834460635158),(1352,9002984002601855197205),(1353,136905708183736),(1354,5838544903),(1355,837766849014022289),(1356,53332488675360),(1357,29139205685253),(1358,990909028627644563),(1359,7674638263316085088398),(1360,563000534983155732),(1361,936853738538533026),(1362,1031445275444158597),(1363,963862685744357416),(1364,136905708437717),(1365,16712122581),(1366,16711999701),(1367,9150454359754242195472),(1368,990912327162527892),(1369,999887088206897294),(1370,1098981675520778292),(1371,563017030140862524),(1372,35738154770449),(1373,113260906021007),(1374,130300517253180),(1375,16980386011),(1376,136905708314849),(1377,1013430876867526816),(1378,53332153065504),(1379,9002984003701568995476),(1380,7268503610982702424105),(1381,1747442840008957956),(1382,67102504287607262839996449),(1383,57181517570118),(1384,563003284097703977),(1385,73753182891143742128267432),(1386,1013428126947508360),(1387,1121523316177813670),(1388,7932910682650155450420),(1389,127008694296791),(1390,1139544861982810300),(1391,106115557081250),(1392,1116971880478941217),(1393,8389378113),(1394,4612172464368527310884),(1395,33551491928950896100589612),(1396,123709555245192),(1397,16711950520),(1398,1013428677710028960),(1399,1139534415280054432),(1400,1013428677844271264),(1401,136903694753961),(1402,1013428677374484640),(1403,123709555318944),(1404,563003284902903825),(1405,436895898266763281),(1406,8781505959783715618961),(1407,896273507364388902),(1408,1126004373065261234),(1409,1031441426616467592),(1410,846777897163235461),(1411,15369609392),(1412,990895284665188500),(1413,139105000005820),(1414,1108012517093875847),(1415,53330676514864),(1416,1022420481855627428),(1417,130857387729111),(1418,1022418282630906004),(1419,127001042673703),(1420,15973753008),(1421,127008761372838),(1422,127008962699430),(1423,67076719501374),(1424,1031425481885761669),(1425,495453140528439334),(1426,139103590449315),(1427,8117414159882596286597),(1428,5050926649031868722322210707374121),(1429,1071978770998018193),(1430,123709555261576),(1431,9335065932723052249140),(1432,9335174021313602404500),(1433,1139516821281816738),(1434,1108012517295775942),(1435,8389509182),(1436,1040455223477338247),(1437,4575283464424686755886),(1438,125355601207437),(1439,16711868600),(1440,382843355748802580),(1441,2150190453584401461496005454520324),(1442,869296994543485073),(1443,1108012515215138985),(1444,218257487486980),(1445,9334975842585475760268),(1446,1116968032187777040),(1447,1031444175261311141),(1448,7822234720708013883476),(1449,1040440376714575934),(1450,8486529173794392449040),(1451,14942340134597927993410),(1452,14610298741271156064322),(1453,8254922790),(1454,68726725025851),(1455,7674638260566366494760),(1456,4612122914324513988628),(1457,9335065929974743187652),(1458,968371786755506323),(1459,14429888659),(1460,135255434059942),(1461,34088216174613),(1462,9335178535360133562461),(1463,490942942623146004),(1464,121502545084448),(1465,53332421550148),(1466,4161232934),(1467,15101255815),(1468,5838979091),(1469,507923),(1470,123709488226324),(1471,9150242661430939549736),(1472,53332421550112),(1473,1004420928095387712),(1474,47833453936662),(1475,6308946002),(1476,37480611392548597437677612),(1477,4021863141561068068946),(1478,544992182982221832),(1479,10805051408),(1480,106115355779234),(1481,9002970464309477908541),(1482,127008023158934),(1483,6308978775),(1484,468430992672604201),(1485,9261364504478491115668),(1486,262470492295739762522475110406),(1487,9003002018649834406069),(1488,1139529467276443853),(1489,563003285440167968),(1490,1117015317564457080),(1491,981897982156210240),(1492,7674638256168252801157),(1493,3837386693622905561120),(1494,139102516682914),(1495,936845490254913669),(1496,936845490254913671),(1497,123709823844560),(1498,9076798001593969074199),(1499,7637821338010592051336),(1500,8043699247229109936261),(1501,4501446957881608413234),(1502,1013431976446140561),(1503,16912310332),(1504,32038895677780574549164076),(1505,8523395679381877997718),(1506,106115490054289),(1507,65894058146399393546289284),(1508,68723436593172),(1509,8389484636),(1510,120960709206197),(1511,563000535318634528),(1512,6571768138067424790125688861827108),(1513,68726054076475),(1514,1098984424299995299),(1515,108312969494662),(1516,68725651243067),(1517,972891882479747205),(1518,1117010915222388856),(1519,8187682863),(1520,1040453574210543639),(1521,6308634671),(1522,98967322140813),(1523,1108004270019068111),(1524,972895730971844743),(1525,8412688191692588777604),(1526,55528894308372),(1527,876638),(1528,9076838540037124849798),(1529,122602056712224),(1530,118761216065669),(1531,414377899525939223),(1532,9999482888),(1533,74960485212607560323203220),(1534,15033098307),(1535,37480722203628425615786028),(1536,972894630655205523),(1537,4362510358),(1538,468430989316923428),(1539,68916594074378699415814276),(1540,8191327264448818167846),(1541,131407076270254),(1542,13503471579949890650158),(1543,32038895664264827462058000),(1544,125908511531156),(1545,139099160354837),(1546,74357461301979627019059332),(1547,136905574113505),(1548,8389509214),(1549,9187586568370605531317),(1550,8117490733720645304465),(1551,9261373532570748764310),(1552,3099395315889445421062),(1553,25389877416323669033009156),(1554,30830818516475327010717700),(1555,936844940499099788),(1556,8389492796),(1557,123709958095008),(1558,32038969482773466383122454),(1559,11878801468),(1560,468430992672440327),(1561,468430992873758767),(1562,123314344747336099095494722),(1563,68725651284027),(1564,3837386691975785865248),(1565,4021840609817492029444),(1566,269901155104287026273338302525),(1567,4021863141561068118101),(1568,46731995906053),(1569,436900846203306001),(1570,262473817100029646078455365636),(1571,56629009989679),(1572,56629211316271),(1573,139103590686901),(1574,9335079420975167053876),(1575,6308765755),(1576,35736879530001),(1577,486445941273698372),(1578,184724061036560),(1579,468429892825489444),(1580,20605184100368234123130393486312914948),(1581,1139531666433941652),(1582,468396903785209861),(1583,2150190453584585924434242635448324),(1584,108864805675144),(1585,103908211408928),(1586,1026940575633997924),(1587,7181320242),(1588,136904298733737),(1589,56631627259945),(1590,499956188252192790),(1591,932349588282925222),(1592,8412683654553561759844),(1593,722988418740655753939327975428),(1594,55531511914501),(1595,563017030878896181),(1596,563003284097843253),(1597,16711852216),(1598,123709555335328),(1599,1035950524204638342),(1600,1121514519011033236),(1601,74356907868128915443630142),(1602,139105000005852),(1603,139103590645979),(1604,1026929028479910053),(1605,125907840303268),(1606,125908041703600),(1607,770107),(1608,139102986444973),(1609,7305658333200229924999),(1610,28714607946251981270597636),(1611,604183654732200676539210301572),(1612,8117553797861740028052),(1613,1099004218327867565),(1614,1121530463137570985),(1615,9076766467046702309459),(1616,1099008066954502308),(1617,1121526065091354820),(1618,815243901531111464),(1619,1121531562514981033),(1620,1121527164602982497),(1621,1121531563521794232),(1622,58337681405932864185581713),(1623,454892702778163205),(1624,1139540463198052540),(1625,15839535280),(1626,563003285842878496),(1627,136904298971296),(1628,123709958054048),(1629,52232909922324),(1630,129757808558254),(1631,712771),(1632,9002984002601856114836),(1633,5704802357),(1634,13892976815),(1635,15101255873),(1636,9003002018649834406021),(1637,9187469459386929922181),(1638,56628405936150),(1639,8744783630414852522182),(1640,53330676203540),(1641,68726859505751),(1642,51682885287958),(1643,139102180974737),(1644,127008962683044),(1645,9335065929974743187604),(1646,123709958095063),(1647,1121518367436087431),(1648,120960776315013),(1649,139104999874753),(1650,129756332302505),(1651,981901280825409620),(1652,1013431976714698945),(1653,9335151509363853066404),(1654,4362567712),(1655,12684107808),(1656,1139516820744904864),(1657,1013431976714305681),(1658,2150098845719558045365482201071620),(1659,14227628085),(1660,1139547607808000064),(1661,53881573187643),(1662,4362567728),(1663,8412526037911579992116),(1664,8187830325),(1665,130857387704535),(1666,6308732987),(1667,16980336821),(1668,16980582615),(1669,58279955439636),(1670,544991084745760809),(1671,7896071205259382882324),(1672,53329065574417),(1673,75264081897717705106325636),(1674,139104060408001),(1675,57181517406249),(1676,8449478083853298245780),(1677,999903581619511438),(1678,136905573990615),(1679,1031443076219551892),(1680,1040455773166305414),(1681,139104932790487),(1682,1121523315976626344),(1683,9076838537839242788999),(1684,136905574064343),(1685,136904701575303),(1686,123709823844447),(1687,76473782561666368403873973),(1688,6510272597),(1689,5838979122),(1690,130855843733649),(1691,68725987008577),(1692,1098996520874180756),(1693,139102651064525),(1694,9003002018649833898131),(1695,74357129229057803783684231),(1696,118761148940424),(1697,9335020888480307118132),(1698,32039854985043497655459884),(1699,1121523316177797284),(1700,139103322153165),(1701,130857387614374),(1702,1013431976446263501),(1703,4362485782),(1704,67074571862063),(1705,9224385468831423414426),(1706,923334691372802184),(1707,136905708019893),(1708,5839044627),(1709,887308094182588581),(1710,4094124070),(1711,1098995419416125492),(1712,563003285440069692),(1713,6308945982),(1714,170161456337575601869779096912309474443270),(1715,7859069662060277170216),(1716,563000534513369133),(1717,1842018981268070406),(1718,15973842993),(1719,53332153114646),(1720,9187577547977010069652),(1721,53332622835729),(1722,1067443828376248418),(1723,5838635016),(1724,123709958095061),(1725,6308946005),(1726,3099395315890183536646),(1727,6308945939),(1728,5838782483),(1729,123708011618473),(1730,563003285574426644),(1731,2150158270771006118239079124811820),(1732,9076798001593970114583),(1733,563017029335531597),(1734,6308945958),(1735,981897982155816976),(1736,123709957972128),(1737,14757823148216879308818),(1738,76473561164703736517214302),(1739,999917878961578119),(1740,7382720599),(1741,7382482966),(1742,8523143428317742030930),(1743,262472003526792244406432153644),(1744,46733271195701),(1745,1022438075987951764),(1746,252559716987521837668862312452),(1747,7896165820435117408342),(1748,262463237744553761983627837444),(1749,17614096561584327188230061121174118446),(1750,8412679160296561352741),(1751,1139533859148005463),(1752,130855843766437),(1753,1008926177124515936),(1754,262474421489161483201370275844),(1755,119688268305299409180672066),(1756,495453140527923222),(1757,6912647215),(1758,454892702778335252),(1759,1067474069577007252),(1760,292763115857379348),(1761,309517049787042102961597030453),(1762,119687567288493311217205314),(1763,1648378493358686257),(1764,5838979125),(1765,46732801130504),(1766,3726656680787848798228),(1767,8191250690617682165895),(1768,68725987008574),(1769,32040297760945562395926534),(1770,56629010014249),(1771,9334935305786890158132),(1772,302088502746244106904079384620),(1773,129757741392005),(1774,15502860350),(1775,941351284677247028),(1776,7342691439533838475398),(1777,6510272577),(1778,1013431976244936864),(1779,53330676531248),(1780,6308741158),(1781,5839044670),(1782,972891881876037777),(1783,454896551270432809),(1784,10773132750418941878293),(1785,468429893160902701),(1786,15089914069593136472110),(1787,262472608284849956897687650308),(1788,15973843089),(1789,468430990793515049),(1790,53332488675408),(1791,50583374045252),(1792,46733808074805),(1793,12818505781),(1794,2150190453584585937947240675246101),(1795,32038969451239472898433028),(1796,103907406004244),(1797,540389003854550648213962006995134970904580),(1798,222855202075917003446466691076),(1799,68723436593188),(1800,67077122302031),(1801,123709488275664),(1802,14905203422929881440260),(1803,32947139744644019507281964),(1804,46730720731144),(1805,1787965338097451012),(1806,7382507579),(1807,16912982123),(1808,8302021240249244057760),(1809,1842020080779714564),(1810,68726724976693),(1811,108307734503444),(1812,1787965340110962692),(1813,1819512527936544812),(1814,563017029469773901),(1815,544755279439118145865087320196),(1816,139104060448961),(1817,11207688214),(1818,1071986468787191953),(1819,468430992672546863),(1820,972886384317177865),(1821,436884902143926289),(1822,47831507435527),(1823,1139536064882180192),(1824,139103590449316),(1825,11207589910),(1826,7121298999747663904928),(1827,52232909922372),(1828,1121530463137759416),(1829,56629211242518),(1830,56630687834153),(1831,68725785616455),(1832,68725315878991),(1833,13503566157191332872255),(1834,2535563671855448907461402672087084),(1835,1013430876934635665),(1836,12684271669),(1837,46732801286149),(1838,1139536614907035810),(1839,14905464665794807291948),(1840,3689691126247949647876),(1841,139102919229492),(1842,12027628455864977121286),(1843,8188182593),(1844,1099008066954502340),(1845,901179),(1846,869295895300292768),(1847,981897982156111924),(1848,68010121106628711025999936),(1849,123709958094993),(1850,1135026966690889852),(1851,1035947774888738918),(1852,1013416031178530978),(1853,74357719596934544566665238),(1854,9224371956932157210771),(1855,562979093835259945),(1856,14965989461),(1857,1139536614571810985),(1858,981897982156013608),(1859,722987208043732520057752944644),(1860,563009333223759925),(1861,563000534983155748),(1862,15839371440),(1863,14905446628856040955950),(1864,1135006070466060309),(1865,123709958095056),(1866,5839003701),(1867,113812608196743),(1868,562985691710447648),(1869,1040457421158785193),(1870,17593662578695),(1871,102266461036706),(1872,136904701681880),(1873,9335043388883439091857),(1874,418881500093194260),(1875,136351858360373),(1876,869299194304995488),(1877,1139532215585603648),(1878,68917073725761113961316528),(1879,810733154071511092),(1880,10847144917140509089798),(1881,114362363207689),(1882,32947139582506186584784942),(1883,274855635860936928313903366196),(1884,563003285574426656),(1885,1098979476296196160),(1886,990912325283381388),(1887,106115221495971),(1888,106115490054207),(1889,136351857418281),(1890,35736879546385),(1891,11073658933),(1892,2150190453584585906418744278794244),(1893,7674777876554405118097),(1894,1139536613699035298),(1895,37480611406061045989883941),(1896,37480611406062145702838309),(1897,990895282853142668),(1898,9113637413006729183379),(1899,5132053812775654698786604050751657),(1900,136904298635433),(1901,139104663568484),(1902,53332153114677),(1903,139100570427539),(1904,139104932913336),(1905,29139809861637),(1906,67102504206532578171371670),(1907,139103590703292),(1908,1648373545019531342),(1909,136904701575381),(1910,1139544860908699810),(1911,139103724937380),(1912,1139547607807819828),(1913,53329065590801),(1914,7121289985950399873184),(1915,55531041890345),(1916,1099005318041018564),(1917,9335043399330745983138),(1918,51683154124822),(1919,936862535100989575),(1920,9335151509363719110844),(1921,477416199211614252),(1922,1040451374381596805),(1923,6107619350),(1924,8818525550919724179508),(1925,1076474122878681250),(1926,114362498449417),(1927,459414996452360213),(1928,8486511172590022500448),(1929,3579091739247865643031),(1930,8486529193585601749044),(1931,1035953269560516713),(1932,124809201172684),(1933,139103456428220),(1934,33551602663466231138934790),(1935,47830903455763),(1936,1139544861982818523),(1937,9335047913926496157736),(1938,139104060350657),(1939,139103053307988),(1940,869299194305044640),(1941,76473561092631299206955168),(1942,4095636590559383044100),(1943,35737282355232),(1944,4464598510126361813012),(1945,9335169515514951745656),(1946,860289795288826018),(1947,131397948465174),(1948,76473819473161766634635384),(1949,8117540287063730061449),(1950,1040457422299537541),(1951,436884902143975441),(1952,15502860353),(1953,1040437079119159348),(1954,15502942295),(1955,459414994304696340),(1956,8522819148252306530326),(1957,4239536171769933726358021562695822),(1958,7859123705255805616180),(1959,563003285440168001),(1960,119860593524843),(1961,9335151500565343912096),(1962,15101296853),(1963,436884902009708561),(1964,116004785676310),(1965,3557154857),(1966,1076480171736342663),(1967,55529364168745),(1968,1026887242675462247),(1969,53332152754193),(1970,8486367012867900088361),(1971,1013402285940146216),(1972,8781650092566125265071),(1973,118761148956808),(1974,2251609936497372893390938084573223),(1975,472934592031678486),(1976,8486529200182671515712),(1977,118761216049287),(1978,544994385696464934),(1979,1103503968993730758),(1980,1787965339305558020),(1981,982956430162043181591093911573),(1982,495453140528439343),(1983,9076870067985174610088),(1984,135802438254779),(1985,9335016377178527531072),(1986,1139528367697461300),(1987,139102583545977),(1988,139103322153120),(1989,1108009217821393103),(1990,1013430876934693071),(1991,123709488226464),(1992,8302016736099391078562),(1993,9150611998933997396054),(1994,9335034403677772824780),(1995,9076820523440800456902),(1996,1062975969856962753),(1997,119688268305298858082418720),(1998,779210706197250184),(1999,32040260876468462656159764),(2000,127008962699471),(2001,3837197513300155637798),(2002,32039928803546090067722260),(2003,36573843430036157654892551),(2004,2150158271677774314969489882882095),(2005,999917878962077875),(2006,869299194036617361),(2007,131400028921943),(2008,136904298913976),(2009,8412679167448890220630),(2010,8412679160297299820596),(2011,15503482966),(2012,1139528365549494324),(2013,123709890871459),(2014,7382507542),(2015,50583239294995),(2016,1013428677844271297),(2017,8302034752697594978464),(2018,9187491980683735875782),(2019,1824004582758588422),(2020,69219305176161721517637780),(2021,8117540287063797563573),(2022,9187577547977010069700),(2023,936836693155217543),(2024,3800484196078147936288),(2025,136903694655657),(2026,980480551227323694692463820832),(2027,15436456101),(2028,563000535318700068),(2029,981903479177019525),(2030,9999654948),(2031,11207614486),(2032,121510330744965),(2033,9335151498367663227076),(2034,1139529467276443844),(2035,59927746158624),(2036,846764701010518156),(2037,20771337532983820851159295846537904132),(2038,37782842869967503350857750),(2039,1040455223477985476),(2040,9002997515050207035540),(2041,990910679572979859),(2042,1135030816121782358),(2043,13758759085),(2044,53327790481416),(2045,53327656263688),(2046,7121298993149788831904),(2047,9187550532426760912993),(2048,16040042590),(2049,136905708314840),(2050,472934592233005078),(2051,76170850058410522416906402),(2052,999919526551486606),(2053,810727104273874977),(2054,869295895031857312),(2055,12953518242),(2056,1099005318040944813),(2057,9334993852581710037024),(2058,1139536612759552162),(2059,9335079436373363335220),(2060,4081380777964692109938900110841481129189974068),(2061,1139544860909002940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2676027 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x405c262900b2025 0x21a416286e710e6 0xffc67f89d5189a 0x111c43e8f151f72) (w 0x321c73749d58dd2 0x19f466289ff189b 0x20744b09015160e 0x3132643c9d50c96)) (q (w 0x2c1c33e89ff0956 0x39ba626c9d50c96 0x169c7374cff9cc6 0x18a46eb4e638b4a) (w 0x17546ed83e1109e 0x111c43e89d50c96 0x174443b4dd78dd2 0x3c564278ad30c52))) (q (q (w 0x24fa805c17f0745 0x21f47dc88730a52 0x402a809c6e9088e 0x365c56c50178712) (w 0x39bc21284970a3e 0x14a4260881d0616 0x32146cbc6730af2 0x375c43990130982)) (q (w 0x192c78a8e9f0dc6 0x3ee440e89d50d6a 0x3134374844710fa 0x3c5416387fd202e) (w 0x321c4348c4d052e 0x21f44ea86b50c96 0x15fa4eac6e9088e 0x21f47dc85cf1002)))) (q (q (q (w 0x2cba2bfc6e9088e 0x3ee451088731f16 0x2b4c3528699052e 0x2584434864b0d6a) (w 0x1ba4223887d103a 0x1ad4569869f190a 0x22dc3804ad38c96 0x405a45bc64b0d6a)) (q (w 0x20744b08869052e 0x365a626c2c70ffa 0x27fc7dc88732026 0x3134374844710fa) (w 0x1ff43718179116e 0x2b4c6ed82c71d3e 0x207414b896110d2 0x288443948b78c96))) (q (q (w 0x21ca510c8b71122 0x2b4e45b889102fa 0x12843fe86571a85 0x16e45f18dab08e6) (w 0x21e44358c4f08a6 0x2b4c5c08a211f72 0x21bc45b889110e6 0x1ba4223887d0afe)) (q (w 0x1a063408e668caf 0x11445f1c02713c5 0x1a04626c4ef09e2 0x127c2d686770cba) (w 0x278a643c59310f2 0x3a8a276c4ed0f22 0x3ee44f4881d1e12 0x1e46374844710fa))))) (q (q (q (q (w 0xa8c14e8e5f12dd 0x13143c886768547 0x13cc06f82a30ffa 0xa8e43c886b0d02) (w 0x197433b84b71355 0x2d5c4f484ed0546 0x321c5b885bb0ab2 0x2e047dc887910d6)) (q (w 0x164c374844710fa 0x21cc5698a210cae 0x15fc43788b71122 0x3c82151c5d50c96) (w 0x19f46628e6f13fe 0xa8c4349015160e 0x1ad440e864b116e 0xf6c04684708547))) (q (q (w 0x36ac6f983a487b7 0x16e42a98c4f0e66 0x9e405285890b6e 0x5fc49b8c390c22) (w 0x21e44358ac310e6 0x17341fc83ed13aa 0xa8c43a83ff10ee 0x34ec437844f0ffa)) (q (w 0x4bc088884b10d2 0x19442c283db0fea 0x20744f4830b096e 0x111c43e8fb90802) (w 0x154c39940a58dd2 0xf4462944ed8b6e 0x2e045ac8bff0e36 0x30e45d58a2509da)))) (q (q (q (w 0x5dc0c388731f4e 0xf6c3fa80bf014a 0x212c2c2886f10d2 0x113c25b86511a76) (w 0x21e443589e90616 0x173420089d5103a 0x21f47dc83ff10ee 0xa8c43a86e9088e)) (q (w 0x2cbc2df40a58ffa 0x3ee443984c10a52 0x13b6374844710fa 0x29426282c90cf5) (w 0xa8c43a89370cba 0xffc43b89d507da 0x1ba4223887d1f72 0x195e2628d348aff))) (q (q (w 0x27541f68dfb109d 0x21f47dc83ff10ee 0x15fc43486e9088e 0x19dc6ba821e8aff) (w 0x7642bf82c700fa 0x275449b86110cba 0xffc43b85cd07da 0x1ba4223887d1f72)) (q (w 0x29426282a310ea 0x10ec2d084ec814b 0x111c43e8fb910e6 0x15f443944ed8dd2) (w 0x404c2768e6f1f1a 0x21f47dc88730a52 0x38ea276c6e9088e 0x3abc0aa457f8712)))))) (q (q (q (q (q (w 0x1ff404381831f9e 0x3b4a340c3490afe 0x3f3c61387f513de 0x3d5c3fe80870306) (w 0x20742c283db0d02 0x213c2768651096e 0x146439e8ad88d03 0xf3432484f28e67)) (q (w 0xf403a8d6b0842 0x1a5c67787008c93 0x138408885210d1a 0x10e40be86490fea) (w 0x2d5c2c685930fc2 0x3ee443c886b0b12 0x275427680a510ea 0x1ba4223887d0546))) (q (q (w 0x89c6068df28c93 0xa746d5422786ba 0x1de43f38227074a 0x313c3b187670f4e) (w 0x21c53642278b72 0x12843fe82c700fa 0x5f45c085b9044e 0x12dc227887910d6)) (q (w 0x1a042c283db0c92 0x12dc3288d3b10de 0x21d44ea8fb9089e 0x1ba4223887d0546) (w 0x1624399464989da 0x19263248cfe8d03 0x350c324884b10d1 0x1ba4223887d1f72)))) (q (q (q (w 0x1e465fa86808c93 0x1e9c38d8b491d39 0x3e7c4fb80e316b2 0x22de63a858d0b76) (w 0x21a423684310ff9 0x13b440e817d02f6 0x21dc2e6860e926f 0x141c59585b30cba)) (q (w 0x8438d49ab88e6 0x1c2c3308b7b0126 0x1e542e6860f1f4e 0x57c7a988689443) (w 0x148480c849d0d22 0x21dc36286670bbe 0x1e544d587fd1442 0x1ce45ab8b590fda))) (q (q (w 0x15442d68c350ab2 0x14944378937116e 0x207443c886b0f22 0x29443a8fb90a0e) (w 0x275432484ab08e6 0x111c43e82a309da 0x24d44a447918dd2 0x914329868f0d2a)) (q (w 0x255a4a4c9ef1a2a 0x252443482270dba 0x21d440e887910d6 0x1544229864908e6) (w 0x1ba415189d50b6e 0x1ff4051817b09da 0x12ac0528b2b093a 0x114a051c4ed0c92))))) (q (q (q (q (w 0x183c3c98767159a 0xe2433f86dd10d2 0x1c4c38688770702 0x21ac051865d0cce) (w 0x11cc4ea850710f2 0x111c43e8fb90c92 0x1e44051c4ed0dd2 0x111c43e8fb90b4e)) (q (w 0x1ff2113c6490dd2 0x16b44d587351442 0x163445b87950ece 0x1454051893716b2) (w 0x21e4435843502c2 0xa8c43a89d50a0e 0x12ac239843b014a 0x3ee426c886f0992))) (q (q (w 0x1a942ef887709da 0x21f4113869b0c92 0x1c42051c6e9088e 0x3adc60c40a59ca6) (w 0x24144dc83290dda 0x1dc5d442278dae 0x171c4ff85c28547 0x3a41e084ee886b)) (q (w 0x14560be8cec89db 0x2c0a324c17d044d 0x38d239ac07507fa 0x160427d47918592) (w 0x14643468e6307ae 0x136429284010a3a 0x3e47a6451d8226 0xd0c06683c6916f)))) (q (q (q (w 0x283a49bc0ad19be 0x398a4d5c6c710f6 0x44c56c49d58b02 0x4e609c8b64941f) (w 0x398a2f5c2530bd5 0x3b524eac9d504f6 0x283c185851b0a96 0x14741ef87f50e66)) (q (w 0x152e4ea84d9103a 0x1a3428d83df141d 0x275426c854b09fe 0x1cce57182268a97) (w 0xc4418a82d51ed9 0x1ccc2c68d45166e 0x190c39985931443 0x26e4518810104b2))) (q (q (w 0x154428d887f10ea 0x13f434686b70d76 0x21ac439854b0a02 0x14064ea84d910f2) (w 0x14022a5ce370e1d 0x35422445018aee 0x136418583df0a9e 0x1a3c7bb851b01b2)) (q (w 0x140427f84fd0d1a 0x3564ea84d9103a 0x146c27e83e5141d 0x35466089d50d1a) (w 0x35606a858109b2 0x35606a851d116d 0x21fa06cc6490b6d 0x15bc53345018146))))))) (q (q (q (q (q (q (w 0x19265a4879e8a3b 0x1cce27d8de10a9d 0xe8a4eac56f1d79 0x29b628a8a25849e) (w 0x2b360be8389185a 0x30b206ac52501a9 0x1ac47e64ad3849e 0x332c49b84f895b3)) (q (w 0x36a249bc4d90a4e 0x2c0e2e68c331f4e 0x97619b825d1e69 0x2a6c073801d12c5) (w 0x12e625c8fce9537 0x294682827d11b9 0x1b5c2ca8d99120a 0x2d9600f83d2965f))) (q (q (w 0x13cc27884571cc1 0x22d4060889696e3 0x152627185489753 0x303635e85d11935) (w 0x30ce42681a11ddd 0x2162643c6bd1935 0x234a64dc857041e 0x11c267fc8c5041e)) (q (w 0x155c2a24be597ca 0x12043884545899a 0x191c3ed8763166e 0x120429d89d28fb7) (w 0xe7c388870f04e6 0x31dc22d86e9177e 0x9ce1a989b90dae 0x34d635d83dd2021)))) (q (q (q (w 0x350e1e383c50845 0x1bcc138845512dd 0x2f3c61b83a50742 0x35d61948eb48de7) (w 0x1e5e1fb87971d61 0x61c147898519cd 0x30455f857d06fa 0x204255fc959041e)) (q (w 0x209c78286cd07f6 0x116c4e844b5896a 0x1b5c4dc86ef0e76 0x120436b86f10a76) (w 0x207239dcb37120a 0x20465c983530d7e 0x42c6f586050629 0x2e4e08b83a093a3))) (q (q (w 0x2372276c4ed09e9 0xc5246ecdc71406 0x18f413c8d978216 0x21e439d834d06aa) (w 0x255c240838910d6 0x3ee443f88710dae 0xe7c12886ee9baf 0x9f460c439f86aa)) (q (w 0xa2c0fa4ddb920a 0x15e30f849d00ae 0x32726f0c13102e5 0x1ab44a14c9d8d5a) (w 0x22de07d88b69c6b 0x1cb209cc2dd0271 0x15f4739472d8d6a 0x254e29789529c6f))))) (q (q (q (q (w 0x186a4c7c31d131d 0x62c3e04e3b8d82 0x118e29984628f83 0x3f22729c5291fdd) (w 0x1ab45544e5f89b2 0x147626d851c9553 0x70a730c5ef1d99 0x1abc17841c38bde)) (q (w 0x30563628c1485e3 0x35d2551c25d1545 0x1343cb4d758c62 0x18f6319863c809b) (w 0x184a3cbc6ad14c5 0x11347c846138c52 0x117e233845e94c7 0x34ba411c6271045))) (q (q (w 0x8cc7d44d2f8d6a 0x123e2478f4a9ce7 0x8fa177c6bd05dd 0x39cc6d5423f834a) (w 0x39ce5e58f9a9b57 0x1bca751c6251f4d 0x189458146f39796 0x3abe079827a9607)) (q (w 0x3ac6479862511d5 0x264c06f8e1f0609 0x3d0444a4e1f841e 0xfc42778db71d6b) (w 0x2ac265820f151e 0x35ac1818e23062e 0x1f3c3ec80df01d2 0x17f42ea81f90c5a)))) (q (q (q (w 0x321c11f8e1f0156 0xf3404585d11256 0x264c35e81c71d36 0x30a211fce9b079a) (w 0x165c3b343f18692 0x1b5c6bd8e2d0b2a 0x2ac107887f10f2 0x1f640758f468fb3)) (q (w 0x7e431687d5047e 0x8fe2fe808b0baa 0x18b63268be50ead 0x13bc2788bcb17c5) (w 0x1a2c1678f428fab 0x17f42ea8db70336 0x13bc2b186d70156 0x1904734419b8996))) (q (q (w 0x243c025868d0596 0x132c72885d10bfa 0x16540dc87d48fb3 0x66c1e687d90b12) (w 0x158c36b8e2d0baa 0x33a20cdc4cb1ca2 0x16242ca87d50aa2 0x155c54441b98996)) (q (w 0x66c0dc804b0fb2 0x1b5c71685631ca2 0x17f42ea84c10996 0x294c0ff83128337) (w 0x21fc167808b0216 0x8fc107819b10ce 0x7fe1fd80568337 0x158e26086670b46)))))) (q (q (q (q (q (w 0x3a4a3ecc3d91df1 0x1304487c56b0b3a 0x8fc10785631cea 0x158e0cd86bd0fb2) (w 0x11245f886970269 0x20841f68dd3007a 0x3d0453d8589111e 0x14e42fe84cb1af6)) (q (w 0x132c72886d71c5a 0x394429c87d50aa2 0x2a2626586d71c5a 0x2a225f1cbef0095) (w 0x130429c8be30372 0x394436b8e2d0bfa 0x199c0ff4a898996 0xe247a8880e83ff))) (q (q (w 0x16240dc81ff174e 0x2ac2fe84c117c6 0x132c72886d71c5a 0xb2c12c8b2e83ff) (w 0x2a240ff8437023a 0x24ac3ec85631ca2 0x1754265819b0d7a 0x66e11f85d10bfa)) (q (w 0x4741658c3d0ef5 0x7fe265842d0aae 0x19dc30e82811efd 0x32c1f98d6a847f) (w 0xa06447888d0872 0x399c4e88633101d 0x362a1f9c08b0712 0xa0418984378d06)))) (q (q (q (w 0x132c045888d0c0a 0x35ec0858a8f08f6 0x223431488508503 0x83c47c8d0a8ac7) (w 0x22541c489d0901f 0x18a44338e911b06 0x23cc407820f0116 0xa02407c20f0336)) (q (w 0x10dc6da42818156 0x181407480e30626 0x22c0ff8a8f0196 0x33a2065c10b0996) (w 0x218406544378b12 0x3b2a065c0ab10be 0x400458c49d1858e 0x2a2626082c50372))) (q (q (w 0x32c54483f30501 0x17540ff80ab0336 0x203c72886d71c5a 0x6e42b140cb8996) (w 0x22c36b83f31c5a 0x203c0cd85d50982 0x42c5478d7b08f6 0x32e06580ab03f2)) (q (w 0x2cdc1c0818504bd 0x83c758843b0cb6 0x2c6432e84c10cfa 0x32c0458a83058a) (w 0x13047408ce88337 0x2a0c162867d08d6 0xa06260808b0196 0x158e32d82390cd9))))) (q (q (q (q (w 0x19f4107819b0502 0x2a0c1628b190982 0x3c320cdc0cb0116 0xfb44c98121079a) (w 0x1f45aa4281951e 0x2a0c284842102f2 0x5dc2e2450987da 0x3d8421c480f8982)) (q (w 0x48c0218d6b0896 0x15442ab855f101e 0x38c28483cd09de 0x11ec2c4828101d2) (w 0x132c5478907077e 0x3ac40cd8f710982 0x66e045820f0196 0x155c1658c3f03fd))) (q (q (w 0x42c0cd41ff8116 0xefe5c58a308337 0x18ac433444b8faa 0x269c50d450991d6) (w 0x64c8038ef4901f 0x37724d3c67d0caa 0x196a12fc25f0702 0x32c107825f134e)) (q (w 0x6140cd84c10cfa 0x3eec21b425f858a 0x97c0d1884d1b3a 0x132c10782c50426) (w 0xefa12fc19b0982 0x16240dc8ce90aa2 0x1b5c7288e2d17c6 0x22c12f850903fe)))) (q (q (q (w 0x32c26084cb041e 0x222a0dcc19b0bfa 0x264a12fc6d707e6 0x4247118d6b07a2) (w 0x191412b8c28877f 0x48c0c08f0f1a8a 0xa046e98043008e 0x1ea425283bf151e)) (q (w 0x223c21c87670e9a 0x394442280ab1e82 0x130426585ab03fe 0x3ad40dc819b0bfa) (w 0x10e0dc819b041e 0x10c47588a304bd 0x10e065820f0372 0x11e63381990d15))) (q (q (w 0xd5c614825513c1 0x2b6c1ec8a628197 0x215a0ccce531f42 0x1bc20cdc8bf0c52) (w 0x22f212bc6d90a76 0xa06465825f841e 0x48c1dfc1071ad5 0x195423843f3824a)) (q (w 0x10c4434437811e 0x1cda252c893110a 0x21c25c45098656 0x2b7c04281548973) (w 0x34f232ac393126a 0x103411f46d981e6 0x1744362861b038e 0x8fe35e8e691942)))))))) (q (q (q (q (q (q (q (w 0x29ea206c6051849 0x38b46e947378c0a 0x16540f081df14f6 0xe2457183150b2e) (w 0x4823a6c10b0996 0x22fa035c06b01d2 0x393a4c9c20f0182 0x11dc60c49a788f6)) (q (w 0x9740b94a8988f2 0x2d56559812f029e 0x2e2e43380c110ad 0x3fd25f1c59d1f85) (w 0x8542124be59d2a 0x32cc24b8562984b 0x28a4231821b1436 0x254c26085311286))) (q (q (w 0x158e4a0869b0d62 0x32da514cbe510fd 0x2f964b2818717ca 0x30f64338c69112a) (w 0xc6c0c38a29196d 0x219c575831d112a 0x107423281609453 0x319e0f08d96987f)) (q (w 0x34a44798e4d11a9 0x28a429a8be51286 0x111c4b28c1a97cb 0x306e18c8e6c92cb) (w 0xc4c49982cf088e 0x16ac5f28895109a 0x3f02685ca2903c2 0x23543618909027a)))) (q (q (q (w 0x14d468581010216 0x231a09ecbe5112a 0x2ab44b2871714a6 0x22545148535182e) (w 0x4f447986c117ca 0x1c5e2bb8ce0827b 0xb54062833316f5 0x31cc3a7871f0e2a)) (q (w 0x22a4629802504aa 0x36c18540c58b9a 0xcce0998d5281b7 0x159e26d85670f71) (w 0x8723dcc5771af1 0xc5c0e3836112be 0x24260bd881486c3 0x16444afc60b129d))) (q (q (w 0xfa24b2c10b159e 0x161a514cde7049e 0x2f960aa816f0a8e 0x23f2685c0851f39) (w 0x13269ec13d0086 0x36045bc8a8f0c0a 0x2382086c08b021a 0x288a302cd3d1a62)) (q (w 0x15bc0404b7987da 0x16944bd85209a7b 0x10826a9c4df0d8a 0x354c73a83d9096e) (w 0x354a6c1cbf100a2 0x1b146c14d538ba2 0x360e2e88b1d1f42 0x15c0ec858919a9))))) (q (q (q (q (w 0x15e36684ab0cce 0x39d42b38f4511c1 0x1aec3ec810b00ae 0x360c46a8605118e) (w 0x159c5bc88e080af 0x231c35d87d91cea 0xffc1fd88d50c0a 0x229c20f405780ae)) (q (w 0x2de63478b9a8acf 0xaa25cdc1cd1269 0x2a6c67a4d8380d2 0x1fbc6e34d9d8156) (w 0x387458f81eb0ebe 0x1d7e5c4832d1aba 0x2cdc1a68b1f11b9 0x1d7c12783890dae))) (q (q (w 0x2b340838d9d049e 0x2dec4de8a030156 0x1d7e0be85150712 0x2e8a46ec62518a5) (w 0x132c0be84ef08a2 0x21bc4388f850c0a 0x19c38d8fd49b3b 0x36740be886b10f2)) (q (w 0x132c27880e901c6 0x21a2033c87110de 0x196a6cec87b186e 0x30a2134c26908de) (w 0x89a237c6451be6 0x376a113c5910aaa 0x2b9c2a54db78b22 0x1d8c5654dd38b9a)))) (q (q (q (w 0x13942ad80669597 0x14b429a893910e6 0x19e363887b10d2 0x376e2ad80d510dd) (w 0x399a70ec5a11f89 0x187c70fc65d0dae 0x21a4223850f07da 0x42c0ec86c710f6)) (q (w 0x393e69b84469c47 0x10d21f2c3e509f9 0x14c45718589030e 0x1b1c43d8869088e) (w 0x132c39b8314886b 0xc5239bc3890216 0xe2408584cb1c46 0x21e402e873710ee))) (q (q (w 0x21bc363887b10d2 0x86c659405d886a 0x1cde1608a96886b 0x39ba54bc18715e9) (w 0x61c4878a9718fa 0x17442780670982 0x25cc438405d888e 0x10d4574405d80ba)) (q (w 0x21c2033c46508d6 0x1abc69444358b42 0x2bd67e3876892e7 0x388e1f0807b084d) (w 0x320a729c07b17b5 0x111c36b8389141e 0x1b0c363887b10d2 0x1fd620087f509c2)))))) (q (q (q (q (q (w 0x1fd436b868112ad 0x1b1c43d8869088e 0x137c73185168d03 0x1b0c5fa897f114e) (w 0x25bc0f386148feb 0x60c3fe84a315ce 0xe42e68133029e 0x109c43a830b006a)) (q (w 0x3d3c24f8e231ca6 0x26541a483550b26 0x20744dc8d9d0b6e 0x21a41c4886b10f2) (w 0x21bc2ad86c710f6 0x174439844701aa 0x1fd41ff887707da 0x21a40be868100f6))) (q (q (w 0x17443986c710f6 0x21cc6ed8446806b 0x17443989ab00ba 0x2ca436746158b12) (w 0x185442786c3063e 0x21dc01a86c710f6 0xc7c367468187fe 0x1b1c43d86811eee)) (q (w 0xd630a80350d86 0x161e21d84450b0d 0x1a94498802d0b51 0xd472788708c2b) (w 0x21ec434805d10e6 0x156c6ff40358d8e 0x1fd66ac8c228d03 0x1f8c21c86470595)))) (q (q (q (w 0x21c40be8eb88597 0x21cc01a89390a5a 0x1b1c43d886900ba 0x3f9c6144035888e) (w 0x28c46ba86f080bb 0x1aec65044478dae 0x10c4e2886e8fc7 0x26e43de8c2890eb)) (q (w 0x24e63278cb290f7 0x27e24bfc6950e01 0x14bc38b49ab8aa2 0x1bce37985ba8e2f) (w 0x270e2ae89c30b69 0x283e16484c51761 0x246a594c76b0595 0x2d245104bb186ee))) (q (q (w 0x3642c6886b0f3e 0x21ac3978c7510f2 0x21e406c85930b1a 0x2daa611c86f0ab6) (w 0x116434484f51e06 0x156c43c85d91b16 0x96461182590dae 0x156c36b86f10dda)) (q (w 0x2ed43084c2390de 0x1a2426486850626 0x21cc6118500976b 0x239c4d389d29847) (w 0x334c6db85911446 0x208e0f088229907 0x270c43588791905 0x1b5c06a88710b22))))) (q (q (q (q (w 0x3544388d37044e 0x308c439884f10f2 0x21f406a8fb8844f 0x89c43f4c83806a) (w 0x21c2113cc231906 0x308e43980d51e8a 0x320e7b7896519a9 0x164461188770216)) (q (w 0x308e43980d510e2 0x156c1c4838f088d 0xb146ef86769943 0x35d6113887310d2) (w 0x195c14b900b0ff9 0x28c43208d750cea 0x156c6508b370cba 0x28c43f8c2310de))) (q (q (w 0x274a113c873044e 0x76458e48738aaa 0xc540f08dd69847 0x3ee4085887f166e) (w 0x21a41c480d510e2 0x3dfa650c03510fa 0x37ea6bac63d04da 0xe240f086291812)) (q (w 0xffc7cb8d029813 0x197460488770d8a 0x14a443f8b370b42 0x21bc02188710146) (w 0x21a411383891942 0x213e427803510fa 0x197c5188b5d1ca9 0x2cdc320839f0cc2)))) (q (q (q (w 0x5e43fe4c098dae 0x213c14b82c7137a 0x302433b47fd90d2 0x1ff405184c110fe) (w 0x21ac43c80d510de 0x21a41c48877044e 0x213e6368dea8ffb 0x3ee4085887f166e)) (q (w 0x302601a887d10e2 0x1ff432e8b370a01 0x21a443b83891812 0x30dc2af89de8a03) (w 0x14a45f047fd8462 0x1ff431e8279062a 0xe7c2d089050902 0x21c406a886f166e))) (q (q (w 0x28c43f86d71bba 0x89c43588790712 0x35628085fd10d2 0x21f406a8875044d) (w 0x89c21a8501806a 0x140466e8870886b 0x1f7a21ac227086a 0xb1433c83b50cba)) (q (w 0x246c51883230c82 0x21fc36b86f10692 0x35440e818d0146 0x10d44ff8551044e) (w 0x14a406d4035806a 0x42c47d8d8c8147 0x89e226830a81ab 0x2e3221ac9611121))))))) (q (q (q (q (q (q (w 0x140614b82c9150e 0x338a3efc8310869 0x22e23fec6b71076 0x20941e687fd14e2) (w 0x37c2be8e310c82 0x232c7c98dad1b7a 0xb3c36388590fbe 0x20c43cc86fe8fbf)) (q (w 0x1f7c1bb82c5076a 0x247c0838c448f33 0x3ac4678a01036e 0x70c585481d88e6) (w 0x15e47ca881d1196 0x22e43cc85510ad2 0xddc16283b50702 0xe4c12247998fbe))) (q (q (w 0xed43cc86b70aea 0x20c41bb87df058a 0x15f44188efa8f33 0x3e523efc371076a) (w 0x23342b48579096a 0x1f7c5c88501048e 0x21641b888310982 0x1832123cf8919e2)) (q (w 0x15e421747df88f6 0xdc401a481d8ad2 0x21a622b8a489077 0x1c3a435c83115bd) (w 0x21be1c481e116b6 0x456060884d0229 0x213435f8a6f1269 0x2e6c1cc487181f6)))) (q (q (q (w 0x25dc07d88e105fa 0x21d6426850706de 0xe0443a8d3311a9 0x21c64338871059a) (w 0xeba43ac10318bd 0x3ec60848779722 0x141c4bb88e10732 0x213443b487990ce)) (q (w 0x63c526881490ef 0xc0416c887702ee 0x2354085836f01f6 0x219c35f887110f2) (w 0x21c60138aca831f 0x78432e861f11e5 0x36344a783ed03b2 0x2bf243bc10b1446))) (q (q (w 0xe3419a48798cd2 0x97a43ec6df05aa 0xce406e425f8182 0x319412487d309b6) (w 0x5b404d8099012a 0xcec12443399072 0x59c04c8c650a3a 0x21c04288390136)) (q (w 0xa540ec8d8c82cf 0x222c56f8363168a 0x35c214ac8391bc6 0x3ebc14a433b8d62) (w 0xd8e2c4825f11d6 0x136c63284970529 0x5341b188e90676 0xce40b381730b12))))) (q (q (q (q (w 0x60c0428083028e 0x319214ac0870282 0x31c219dc59d0b46 0xa5446583638226) (w 0x59c0b9833b11ae 0x21c04281830672 0x5060a081470106 0x51e2d385a518c9)) (q (w 0x51c0b3cde31195 0x379214ac33b11ae 0xd241f488d70986 0x24d444582951116) (w 0x60c41c81410702 0x12720a0c087010a 0xa4403080b18162 0x440ba84070512))) (q (q (w 0x54c3e981330226 0x5040418183153a 0xce604381470132 0xce40a1836302dd) (w 0x20c0438183028e 0x34dc46b41438132 0xce62c1857711d6 0xa1625882850175)) (q (w 0x13c1428de311ad 0xce454e87d30022 0x20c0a081830132 0x2c21b1c133010e) (w 0x122405d40b180a6 0xa4414180b100c2 0x441b181750512 0x2a740a987d30266)))) (q (q (q (w 0x20c04381830672 0x50c46580990282 0x59e0b388d68673 0x59a1b1c56f1561) (w 0xce4043833b0286 0x232c09c820c8287 0x59e098816f1a6e 0x59c0a38d371195)) (q (w 0x160c2bb88eb11ae 0x50c124813102a6 0x26c04180851072 0x60c0a0836318ca) (w 0x5045424143810e 0x50c44589350283 0x2ea0a1c839010a 0x1f4c027805b091e))) (q (q (w 0x300c0a0888a82cf 0x4fc0c1816d0202 0x1f4c04a80fb006a 0x506041814301e6) (w 0xa540b78101123d 0xd409f80870306 0x3cc3e9809501f6 0x222c1c080830286)) (q (w 0x21441c8141126a 0x51c6bd88ca827f 0x4fc45e8589010e 0x2d140b38c648283) (w 0x37840ba8133025e 0x20c043818302e6 0x20e404289350282 0x1b9416e8b008287)))))) (q (q (q (q (q (w 0x31941248adf0fa6 0x50c04d8099012a 0x21c0428839126a 0x53458041438106) (w 0x1f4c372813505ba 0x26404a8c650492 0x21c04288390136 0x235a09ac1410106)) (q (w 0x13c46582851ade 0x40463287d30226 0x5d4099812f0492 0x20e409a81731bc2) (w 0x20c04380850306 0x4d60a0813f117a 0x235c0898d311195 0x2ec24484b100c2))) (q (q (w 0xe5414482830162 0x1272030c8390492 0x235c36b84b1114a 0x232c1078d3111d6) (w 0x90c6e789f30226 0x235a030c38100c2 0x235c2638d31121e 0x319409f88bd1a62)) (q (w 0x5bc08988cb010e 0x60c0308c650266 0x50409f88bd010e 0x18604281350286) (w 0x130c29a8ded10b9 0x23ac36b88e50e9a 0x235c02188e9041e 0x5bc08888cb1a62)))) (q (q (q (w 0x60c03087d3025e 0x21c09f83eb117a 0x50c44581410106 0x3740a4854e80c3) (w 0x1f4c2718341067a 0x2540b18c650492 0x1840b2809b0132 0x21c0418141026a)) (q (w 0x23aa030c839010a 0xccc2b888d7147a 0x222c19b834102aa 0x60c41c89350492) (w 0x2560b5809900c2 0x294c0d489f504d5 0x28f444582bd0dae 0x104c0a588eb11ae))) (q (q (w 0xd403085510ae2 0x2c607988bd01e2 0x228c47287db18ed 0x1b544458a090abe) (w 0x266473e865511d6 0x14e404a824b0162 0x4bc0c1883918ca 0x34c0b5809b0702)) (q (w 0x3c401a80f3117a 0x99c20c8470812b 0x97419b80bd0492 0x104c25e81550b82) (w 0x11ac763826a8163 0xe4432a8adf168a 0x20e451e888b126a 0x34e01a80610306))))) (q (q (q (q (w 0x34c47589ef1695 0x22f404a80b111ae 0x60c41c80f301e2 0x26404d812f00c2) (w 0x26e4475409582d6 0x5441a489ef0aa2 0x20e404c8095029e 0x25609780610306)) (q (w 0x2e4230848b18c9 0x53c0a8825d0a8e 0x83c46540b19072 0x18419d814717ca) (w 0x4d645e818302de 0x2e4475828301a5 0x15ec230858511ae 0x5bc058814b026a))) (q (q (w 0x34e45e818300c2 0x290c46b84bd0675 0x222c05a80b900c6 0x34c0aa865504ba) (w 0x2c406f80f301e2 0x60c41c809502de 0x104a04ac12f00c2 0xe4c56f40b18962)) (q (w 0x34c48a888a81a7 0x2e403180b111ae 0x3fa45aa8151016a 0x4040b28169019a) (w 0x1840c18839012a 0x5f46314095825e 0x168c0b940b18712 0x2c446b84130136)))) (q (q (q (w 0x1840c180cd02a2 0x23aa05ac095025e 0x162404c89ef15c6 0x20e405a817102da) (w 0x2d604a812f0306 0x5442a3846118c9 0x5b405c80cd0916 0x2b7c04c82b102e6)) (q (w 0x60c41c80b51116 0x26604a812f00c2 0x29643978a890b69 0x2a841ab84f1099a) (w 0x113c2c488a311ca 0x161447588d718ca 0x26c63288bd0826 0x151c01a80df01e6))) (q (q (w 0x53c0b8816d0aa2 0x2647f48155124a 0x1840c1812f012a 0x25616b81da80c3) (w 0x12e2c88e510095 0x231a04cd00d1455 0x306a05ac8d50c0a 0xd4359831917aa)) (q (w 0xffc3488bf0819b 0x14d46348d2b182e 0x1b460741358d86 0x50663a8c44827f) (w 0xf344f841438ab6 0x263c14482608293 0xcdc551841b135e 0x3afc36883b70772))))))))) (q (q (q (q (q (q (q (q (w 0x2d820a5c31d058a 0x3b74418414d81d6 0x1b442968099105a 0x3de43b2409998f6) (w 0x174446681e11b76 0x6bc35786d7146e 0x39fc1a781a91b5a 0x156c07589b314a6)) (q (w 0xb3c0a58859119e 0x294a0a7c0ab14fe 0x83c41888271b5a 0x53c05a82cf1c12) (w 0x22fa0a7c14b01d6 0x42c66a8f4503c2 0x53c42b88b90b22 0x9a4613414f8296))) (q (q (w 0x1314542867d15be 0x3d8c40641638592 0x20f42ea8ce302c6 0x16a401b8d1282c7) (w 0x59629983dd1a3e 0x594556885511c5 0xb8455586990d36 0x5a642a80cc82cf)) (q (w 0x5a46e4838102c5 0x2ab4555869702ce 0x58e066814b029e 0xd241da8f811721) (w 0x1ba0b3c81913c2 0x38478f812102f6 0x6dc38f8c5f0e4e 0xe3c1c68167036a)))) (q (q (q (w 0xb3c4308dc90702 0x217442f88350216 0x2ab4055859102c6 0x2aac34c869b02ca) (w 0x334170814b029e 0xa5c50c8f5e82c7 0x23340f088c313da 0x5940b188cb10b2)) (q (w 0x2ab455586990d36 0x3340a582e1029e 0x3d6c6ae813e829f 0x3d7c104863104a2) (w 0x6c431385ff1186 0x1a3c384413f83c2 0xd2450881638d2a 0x23ac075855b1542))) (q (q (w 0x78409f88bd1072 0xa446054165872e 0x59e1d486750cfa 0x400c50e8d0902c9) (w 0x596361852d0d92 0x59445f8ef711c5 0x1a446929003143a 0x52c361852d0d92)) (q (w 0x58c4fa816682cb 0x156c36b814d0692 0x59440c885710ce 0x287436486911a4a) (w 0x53c361852d1a12 0x266066814b0132 0x24d41c9864f1979 0xeac803414f8752))))) (q (q (q (q (w 0x59e0758dbc82cb 0x26a463f805315d1 0x4fc73b40538982 0x203c24b8e8518ca) (w 0x15d4029841d08c6 0x13042e48547155a 0x339a0b4ccb70a6a 0x151c2c4890718fa)) (q (w 0x32dc29a84c10b92 0x52c1cb81690216 0x14d426085c90af6 0x5ae29a8af682d3) (w 0x5a40b58c7d085d 0x14d426085c90a8e 0x11ac1134169996e 0x4d450e8c3f1f32))) (q (q (w 0x151c0b48f8f12e6 0x14d42608cb70b92 0x4fc69288d8826b 0x400c36488d70d22) (w 0x5a642d83970d86 0x5ae0858ccd10b5 0x3a8445d816711ad 0x23240b588d9155a)) (q (w 0x59e42d82cf02d2 0x1d243f980bf0e31 0xb242628a0f175e 0x48403688090302) (w 0x3ac03588ff1c7a 0x14cc46488bb0216 0x4d442d81670a5a 0x2641cb814b0156)))) (q (q (q (w 0x215a04cc185019a 0x2fe42d885914fe 0x822066c6911a49 0x41c2fd89630232) (w 0x27b4666838d0206 0x1674199413583c2 0x24144e18d448297 0x36320b3c6d70196)) (q (w 0x9fa0b4c59112ca 0x9dc33081e714ae 0x2a6c5a4416b871e 0x5ce1c78c4682df) (w 0x3fb20edc34f17b1 0x9d4767420d8362 0x89e18983110a12 0x13f2121c4591875))) (q (q (w 0x9762a886eb1592 0x13d401485e11875 0x3b22130c96314b2 0xb3c48f831304ea) (w 0x5cc708896e84cf 0x9ee2b9827a84ef 0x16ea13fc3fd0839 0x3e7a141c1251c72)) (q (w 0x12640b642858a86 0xb4c468416d82e2 0xa4672a84f08513 0xa561fc859f0939) (w 0x171a158c2bf1fed 0x151c2e442bd831a 0x3ac50042d38b8e 0x20b4021883085bb)))))) (q (q (q (q (q (w 0xcce2cd8cdc8633 0x22fa13dc52f04f5 0x1cba19bc8cd0086 0x13c427a8869099a) (w 0x1bc450082590362 0xd219cc6d714b2 0xddc542433b92aa 0x164c3318c18867b)) (q (w 0x30a412a82ec8683 0x2b7c584439586ae 0xfa60c282b31722 0x235405a8115031d) (w 0x63e2a88080822b 0xff63668b95085d 0x2332231c30b0a41 0x36bc46444719326))) (q (q (w 0x97e12f88ca8913 0x20dc454845916c9 0x123e22c8c208917 0x368224cc55d0c75) (w 0x3a3c4b6449d8696 0x14b405a44b19e5e 0xf9e1f3800c897b 0x2382271c68318ed)) (q (w 0x83c46444fd827a 0x200c06f825c8a87 0x1eda12ec1b115ca 0xd543b540cd819a) (w 0x138e27182e88ae7 0x17ee41f85511395 0xd231dca610601 0x37c31d43998732)))) (q (q (q (w 0x195604c88888c77 0x19d62bd856b0019 0x1c260fc8099063d 0x17ea3a4c39d1765) (w 0x3614443474d86a6 0x339a3dbca3d01d6 0x187a3edc5710b0a 0x2d42202c667080a)) (q (w 0x2ae4403483581ee 0x20f635989429073 0x395a41fc6c11aad 0x1a444a1487f8afa) (w 0x230e1a989b2914b 0x39222c5c58b1df9 0x149c27d48d1863a 0xf9247dc6b109b2))) (q (q (w 0x10921f2c00d1fc2 0x23fe211861f1eba 0x40448ac1d91785 0x22ea48dcc030252) (w 0x1acc18f45438a86 0xc524aac9430da2 0x2560558311012a 0x25862fe865d1ae9)) (q (w 0xd24b2c35303f5 0xd5c7f5483d907a 0x25de173896d8156 0x39607280ed12d9) (w 0x25924b6c4db1fe1 0x156c42b49658712 0x15fc402498f9372 0x19d420983c68aff))))) (q (q (q (q (w 0x12a62548bf49327 0x108a4ccca1710ad 0x121a4d4c403161a 0x288c3f54487801a) (w 0x23fa4e5c3ed0fe6 0x1b4a027c04f00b6 0x83c443405b8902 0x14b441e48ff910a)) (q (w 0x2a2c6208da893bf 0x2ac3988f2f16f6 0x38cc30f49f38712 0x399c1f683890cba) (w 0x42c30286d71502 0x277c44485431192 0x277c29a883c93bf 0x20f429a88ba93bf))) (q (q (w 0x298401a49df93be 0x20f429989de93ff 0x121a41fc035107e 0x3d1445c44878022) (w 0x14cc41e883f0a5a 0x14b47d949df907a 0x280641f883d006a 0x303469786691245)) (q (w 0x28042e88ca91866 0x1ba41078ee10636 0x248e4ef883f006a 0x248c25e8e1f1951) (w 0x20f441f89df09ca 0x248c4c68fb29247 0x14b441f80350d82 0x34c44ef4923907a)))) (q (q (q (w 0x221a491c923107e 0x264491852d1e8a 0x386a41ec83f107a 0x2ac5458c411ad6) (w 0x248e2968858907f 0x277e299852d1171 0x232225ec5330979 0x20f417089590a6a)) (q (w 0x8442078ad69403 0x1e5c3258eef1946 0x1e5e41e82e11dc2 0x41c6d2826f1379) (w 0xe2460189bf16f6 0x36b464e888702fa 0x17f45388dbd195e 0x232c07582cf0156))) (q (q (w 0x9be41e82e112b2 0x9ba508c099110d 0x277c2968a010f2e 0x9be41e82e112b2) (w 0x38d2331c6630e25 0xe6c444426f84de 0x22121cdc8bb1192 0x2d43db88b90c72)) (q (w 0x28bc31cc83d04de 0x18e41cd47978736 0x34ac5f847b7907a 0x26a24acc6c115e6) (w 0x1b42500c00907d6 0x28045f88621042a 0x1b0475089430d62 0x1edc2d285169403))))))) (q (q (q (q (q (q (w 0x25645008beb001a 0x38ec0b0865d091a 0x3a844a186b10d26 0x1e5c41e448d8d82) (w 0x42c2658e7a8a2f 0x1b0410288c91176 0x232454088ba840b 0x19741cb86388f2f)) (q (w 0x2644424205840a 0x1e5c53f82050f6f 0xfb41ff826f016a 0x28f45084205907a) (w 0x1e5c10289599172 0x12341f683ff016a 0x9bc41e89430d62 0x12364ac88c8840b))) (q (q (w 0x1e5e13780b5107a 0x1c2641e82e10e11 0x2d441e88d1017d 0x34dc44240bf84de) (w 0x1c2405f839b14fe 0x2d436086cf107a 0x2fe348879704de 0x812384c5a51b65)) (q (w 0x33c1e24205914a 0x33e27d8cc90a9e 0xfec36684ab1849 0xf5c2c08ad88a9f) (w 0x44421e4797840a 0x252c3fb81a300f6 0x1a4434985171636 0x1b047248a9303ae)))) (q (q (q (w 0x814750883d05c2 0x8543fb41d78132 0x1ac428b88a59636 0x75c04c82050d22) (w 0x13740798cc091a3 0x85403d86211396 0x145c1eb89a911a2 0x81404c81d7114a)) (q (w 0x145c1eb89c70d82 0x75c04c8205114a 0x1d408883ca83af 0x2fc3fb894b00f6) (w 0x75c10286a50f2e 0x334549839a817f 0x20f417086c1063e 0x18e20ebc099017e))) (q (q (w 0x3345498fff0cba 0x2fc0eb8099063e 0x2fe41e82e10d82 0x1b442a784c10e91) (w 0x20f2066c0bf12aa 0x244c45c41d79d2a 0x4f441e835303ae 0x3bac066826f017e)) (q (w 0x188410a8fb0819b 0x2fac4a186911a4a 0x3a8456d84a91dd6 0x2fc36080cd07fe) (w 0x3bdc41e40bf8132 0x75e04c893a819b 0xb3c36382e706a6 0x20f40d8826f097a))))) (q (q (q (q (w 0xc42066c0bf019a 0x143c286847b009a 0x42c41e82cf0bfa 0x14d4246404d819a) (w 0x2fc25e852d0a66 0xc4a066c83d04de 0xb3c066810b009a 0x34dc0eb404d907a)) (q (w 0x13406684cb1176 0x12f429985350d8e 0x32a2026c26f017e 0x14d445d88bd1f5e) (w 0x9bc05f84bd0a66 0x329c44441d7809a 0x216c46b891306a6 0x14d436081d714fe))) (q (q (w 0x20f413780bf097a 0x351a0ebc0cd009a 0x29fc0d488d71c4e 0x14d441e80eb14a6) (w 0x13413780bf097a 0x390c56b4205819a 0x20f4167831f881e 0x81445e80cd0216)) (q (w 0xe6e02680bf0a66 0xb3c1cd8a071a8d 0x14cc10288bd107a 0xc4a1cdc04d017e) (w 0x12f40d482cf12ee 0x33408581d704de 0x2fc29982051182 0x20f41cd80e701c2)))) (q (q (q (w 0x75c18f8d4683af 0x3340858205117a 0x2fc299883d059e 0x2d2448f404d809a) (w 0xd4c67640bf9a8a 0x1d920ebc17d019b 0x39fc4d982059ef6 0xd2137c2cf0156)) (q (w 0x1684465431b8636 0x1bf40a2899a863f 0xfaa0a2c57509fe 0x1be46428ae90ca2) (w 0x102c2de800900ea 0x51476b849100a6 0x1b2434b86990d36 0x2bac02686ad1a46))) (q (q (w 0x167400840538a6a 0x19f414389a4828b 0x5141ec8467101e 0x13403a8ae9165a) (w 0x51602984c10a6a 0x9041e2859d0029 0x2c64659866d08ce 0x2cb420e8bf50436)) (q (w 0x1304026814518fe 0x51629a8d2915d6 0x125c596821b1631 0x2bac0a2839b8922) (w 0x196c65941458a6a 0x269411cc2870472 0x123626081611436 0x32cc23385a10925)))))) (q (q (q (q (q (w 0x1abc24689a5050e 0x14d40268053028a 0x86c57444bd8982 0x86e260867b101e) (w 0x19b414384bd1d59 0xe6c0a286af0436 0x13045758535009a 0x8e4336414580a6)) (q (w 0x254c03a86f50436 0x158c34d8c7f0922 0x5143588aab143a 0x13429a8aeb00a6) (w 0x3374033848c80a7 0x1343688d0912e6 0x3f4c01a41458a6a 0x8e62bb86d88437))) (q (q (w 0x130424680670b7d 0x19e29a804d0da2 0x44428d439b8d5e 0x6a451b449189c2) (w 0x16fc17686990aa2 0xe6c26080671582 0x14c09e86d706a6 0x25a09ec0eb0a6a)) (q (w 0x25e029813d0a6a 0x4f63568d1d11fd 0x343a1cdc2e31775 0x19c2df89730aa2) (w 0x3ac04b813d0982 0x86c29a8c6900a6 0x3a5401a40678a6a 0x25e63488851db2)))) (q (q (q (w 0x19c04b81451171 0x14e02987b900a6 0x19e08881130fb9 0x13fa04bc58319c1) (w 0x1b842b686b70e66 0x5161b78034827b 0x2f8c5768c7d1d09 0x345210dc3971ece)) (q (w 0xe4458044bd8aa2 0x3aba1c8c36f05b2 0xd2270c5810a4a 0x4bc0b644ff8aca) (w 0x1bb42ee87d48a2f 0xc4a2a7c4cb1c5a 0x9c2a78683081a 0x1a04490810d151e))) (q (q (w 0xd2086c55b0116 0x7a457a440d92f2 0x10c42b454f83ce 0x1596327867c8ac7) (w 0x6e442b852f0435 0x331c04c886510b2 0x219c42187fa8373 0x216c40c85d90946)) (q (w 0x1941f945bd8372 0x10e43d38d6b0bbb 0x214c2dd85bd1f4a 0x6e442d8b8110c2) (w 0x209c25a8a828b7b 0x16f42ad886706ee 0x11cc222843b1032 0x6e442d88570956))))) (q (q (q (q (w 0x92231cc09910ca 0x331454f8ab30272 0x1fec164809b16be 0x6e442d881902f6) (w 0x80c54146c18956 0x1b0431c46f59002 0x26443286f5030a 0x11d623a89208c73)) (q (w 0x15544e986011445 0x36dc66985b708a6 0x26c68d8b5e8deb 0x5dc0bd87fb0592) (w 0x2e2c48283810dea 0x18e442c8aa708ea 0x6e442d886110a6 0x12ac239809910ca))) (q (q (w 0x162c30089d28c73 0x7fc22547338a22 0x112e2ad86d71c5a 0x2d7a3a4c5a70c71) (w 0x1fec0b682c9025e 0xe040bb817b0202 0x270c48286f50e66 0x2e2c36b8cd31b6e)) (q (w 0x11cc430885308ea 0x216431c85890956 0x21940dc885b0e92 0x5a44e9416d8132) (w 0x1b5c4e1886110a6 0x2e2c6db8cd30b22 0x11d604c88650116 0x11d623a810b0b15)))) (q (q (q (w 0x217c10185bd10ad 0x1634397896f1ba6 0x1b042dd85b708aa 0x2184429834f030a) (w 0x11cc23a88590b4e 0x26e451882590dae 0x16f60dc885b02da 0x1cf428c81110fa1)) (q (w 0x10e231cc5251252 0x17647d28a21077e 0x18e442b81850d82 0x16f401a80d90b1a) (w 0x214c51889b904b2 0x21642d383f910c2 0x216c239816d08ea 0x38c6fb40d98372))) (q (q (w 0x16dc7cf8ea313ee 0x17340c286c10b76 0x12d442e885f18ea 0xdc431c882710ae) (w 0x10ec40c886110a6 0x169c1fc84ab088a 0x11cc0b6847510b2 0x36443381b910b6)) (q (w 0x403a06cc09910ca 0x206406c83238646 0x1cf43e840d98132 0x26440c832286e3) (w 0xe4c1598c6e8647 0x219c0c289491482 0x18e442b855b06de 0x169c06c85510646)))))))) (q (q (q (q (q (q (w 0x206423a885907f2 0x5b423981b910b6 0x5b64f48e8481b3 0x246478984bd0ca2) (w 0x2414388890d10ce 0xc8e0dc885b01b2 0x1dda0b6c84b02d9 0x1d1426685450186)) (q (w 0x341412c876912de 0x156c5188ab71386 0xc8c383816d10ce 0x216c06c886110a6) (w 0x30e330865f0372 0x362c345832b15cd 0x156c4348bf68647 0xf02195c1b910b6))) (q (q (w 0x17621b7c72f18ea 0x7a4188836f0656 0x1a24385865f10c2 0x156c51882590646) (w 0x16343828607156e 0x214c0dc885b0186 0xc8c0b688668647 0x35745e0432381b2)) (q (w 0x28c455b825913da 0xc8c0b688670ab6 0x1984061870b0e0a 0x216c06c839710c2) (w 0x2d5c3c040c38372 0xc8e7818359120a 0x357419180eb04c1 0x7641cb886110a6)))) (q (q (q (w 0x211436b8ab71a96 0x216c2ad8a310c8a 0x3640b688670372 0x30c42f8b1310ba) (w 0xb741ac40c38cba 0x1cbc3cd85e10efe 0x3c0a191c25910d2 0xc8c528432b90c2)) (q (w 0x163412c83290656 0x306455b8b370b26 0x219c2ad86d71462 0x218442980c302da) (w 0x6e442d80d9072e 0x219c4d3844a8187 0x326c04589e70996 0x216c27280c310b2))) (q (q (w 0x30e04c88650372 0x36dc4e18d0512dd 0x21844298859154e 0x1b5c37686f104b2) (w 0xc8e6a2890482db 0xd8c35f8cc11d09 0xd3c01a88b7030a 0x2a0c2e6860f15ce)) (q (w 0x1624101873d10be 0x1d9c2ea87930646 0x219443088530e5e 0x9641a480d90132) (w 0x215c29284d90a0e 0x15bc2e7432b8186 0x113c3218e8510ba 0x215c06c816d0656))))) (q (q (q (q (w 0x216c37686f10186 0x31520b6c6d70372 0x9f43b087a902f6 0x30642db85b51a0a) (w 0x964430858d132a 0x6e442d86ed0de2 0x164c2da432b8dae 0x216c195816d1512)) (q (w 0xb245af416d8372 0x216c25b817b0ff6 0x283c3fd432b8372 0xd8c07c87d102f6) (w 0x216c54e832b1d0a 0x30c42b80d90372 0x5ec3fd436f830a 0xacc3208677098a))) (q (q (w 0xdbc1a48adf0dde 0x164c1978c190cba 0x5b42a886d71032 0x3721b7c1b910b6) (w 0xefe07986d90d2a 0xd8c4ea83730121 0x2d221e0c43f030a 0x37c092811f00d2)) (q (w 0x283c3fd817b0782 0x136c09983bf0fa2 0x214c2aa836f0f3e 0x216c0c288610aba) (w 0x215c0b685510372 0x10042a643bf8186 0x494031841f00b2 0xcac3e880df126a)))) (q (q (q (w 0xf5c75789b5086e 0x20641df8e85096e 0x5b42a881b9030a 0x16606c80c310ae) (w 0x3abc4da832b1519 0x30c42b816d0aa2 0x16bc1ca83228657 0x37c07d811f006a)) (q (w 0x59a1dfc55d0aaa 0x1afc28e80350b12 0x3a141df896d0d1e 0x214c02c81010656) (w 0x216c1b7855510c2 0x30c42b816d0372 0x180c6c6405981b2 0x2a9c6698475014a))) (q (q (w 0x1620b3c6d710b2 0x1f9c0b3852519c2 0x15542ae836f0ece 0x2184429816d0aa2) (w 0x30c42b81b910b6 0x169439e80ce80b3 0x34ec62d8e850dc2 0x1adc42c84d90a4a)) (q (w 0x20644338b8b1e46 0x364061805910ae 0x29c202cc09910ca 0x3ac34386850bb6) (w 0x17602e8e2a819f 0x2e2a06cc4bf0179 0x158c43241678116 0x21420b6c5350a5e)))))) (q (q (q (q (w 0xcae02c81b982fa 0x219a07dc0fb0069 0x37c04c88511186 0x149c35884d91982) (w 0x2644288353131e 0x30043e8436f90ce 0x13641eb8929130e 0xf065738e66877f)) (q (w 0x26e44ca8355069a 0xe241df88570ab6 0x217c361844f10a6 0x214401a86d7009a) (w 0xd346ec43bf8132 0x156c36b89b906aa 0x156c2db858d0712 0x5f41df852710ae))) (q (q (w 0x217c433885306de 0x113c04c8851009a 0xefe29989b486df 0x12b45af441f81f6) (w 0x214c38d80690ff6 0x21c0c180b68897 0x16e424f80a90ff6 0x214c14b844b1b8a)) (q (w 0xf421f844f10c2 0x5f41d28063020a 0x49404c885106a6 0x3e407987d1023e) (w 0x21440be83bf01be 0x2164433841f0132 0x36d428740b786de 0x13c465a80e901c6)))) (w 0x2144430817d0216 0x13442f844f0132 0x215c433855b0996 0x2de1b78859016e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150150837689940076354300782198788),(2,423386198426525717),(3,1805979735667294212),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,657604719426961424),(13,2147663877),(16,360305563516649477),(24,66498447197157976790220944),(25,6936718953624573739141),(26,1474612),(29,16980287669),(33,123703179010133),(34,151043193563002863555249766407),(35,2474706541639984282934696663859250),(37,309517050119137546082376630348),(38,2040039),(39,8523377665533124206727),(41,16711950505),(43,1135034115059679356),(44,12953387048),(45,274854728797776962301364633666),(46,122106119944513272890753056),(48,125354191757412),(51,968379483135443008),(53,46731995824133),(64,1031445275242807444),(68,139103590383803),(69,66527433515093),(74,3910988990995329368068),(75,139102718173317),(76,2040001),(78,9150521906049252991096),(79,837764099563708551),(80,1117016417612955768),(81,68010268689594547740885152),(82,1648384540672770126),(85,67),(86,1121518367436087494),(88,12684369985),(90,138552828133500),(91,9298280522168046198824),(95,8052379083141750634639851616829444),(96,139102516093015),(97,106114147065896),(98,144297005627761386033050421403847577739270),(99,155037179535383),(101,8389042221),(102,68723839246368),(103,55531981676597),(105,106115691421858),(106,7449796646),(108,7563957791725995524232),(109,557140121105163047491534602400),(114,309517049491786097645614063637),(119,56631627472937),(125,14295408692),(126,7859128219301800099880),(134,2535600811265737796467859264962582),(135,47832111587335),(138,76170222711481080994562169),(142,68725584339004),(147,74961370777932934717407352),(148,4362510374),(150,8449478080004202184840),(154,3911178174616949923881),(155,1103503969262198971),(156,118210050556051),(157,9224358429639392583858),(158,5131999341297973902823682334802054),(159,463926291251765289),(160,32040260876468462656061446),(161,309517050082244055185573969926),(162,12953559092),(163,1026943325017047140),(164,887265758219247657),(165,137454054760658),(166,563003285440004149),(167,8486533704336752976034),(174,1004423675800354956),(176,8412688191693260423366),(177,9039773895311985229984),(178,76170850058410522416980130),(179,6198664521647636799528),(180,57181517652055),(181,57181517266991),(182,1013429224444977192),(183,1787965339506835479),(185,6912622639),(199,1031441426750275677),(202,1013430876934512785),(203,123706870472837),(204,127008962781399),(205,8486457129394494054484),(206,224307217989731),(207,216060880781411),(211,15369674915),(220,864783493941755937),(221,262473513614020486333089488900),(222,722988418703555085364703068164),(225,1139548709803647145),(232,810742502202318980),(233,1026915284316102788),(234,1026919682362613892),(235,68725986828341),(237,68725651234869),(241,468430988847120391),(245,10847144907794660253702),(250,95668787273862),(251,126455515504774),(253,292768064666509353),(255,563016479982411861),(256,62871226962398830050443328),(257,127008492937429),(258,262463237744585288282276175893),(262,37782843027600637939752982),(263,16979255381),(265,15503843504),(269,8302007727799751999528),(275,37480611406061045452939286),(276,1013430876934635713),(279,15101239489),(282,4612176961917619044372),(283,1806001728584532012),(284,1099002018633785491),(287,8781713155606768705717),(289,490947339595644932),(290,9335151500565344010402),(291,626465669851831499782345400406),(292,102266259734690),(299,68725852823612),(302,4381527874628413211676686955225129),(303,1139536064412590180),(304,37782326446714477592543252),(307,2150190453584585937943940529537028),(308,138554371768461),(311,37782842842948655171092521),(313,4612145421877625995317),(315,20272877126182922003518230591793676332),(317,123709353992340),(319,972891882614456455),(320,1139536064413335652),(321,65289300052602023869415444),(322,32040260898990309553471508),(324,549493036447866899),(327,123709823770784),(328,20771337580031890126993015319470374932),(329,131401304367238),(330,8781663607213365256334),(333,14610298719827592028177),(337,7674638261117061832837),(341,127007754363015),(344,13758898349),(350,1013431976446263489),(357,8275532635339926829490472726577196),(360,32989308690452),(361,1013430327178821792),(365,32038674262801896899411984),(366,50583239565348),(367,41543364945224170936768836971429052596),(375,5071211536631588105249930264092837),(376,1139547610292125864),(380,1108012517094187174),(381,1062963875161702575),(382,846777897163456660),(387,101167217877125),(388,564564738657337358001124933777),(389,981902929958592674),(396,1013427578130948217),(397,136901614182452),(399,1026944425064693846),(401,309517049823958109107824115756),(405,92365486620705),(407,67076719501344),(408,262474118076930293647676858374),(409,123709823869143),(411,8486515701484524347494),(412,2535563671553217452557745042825236),(413,9335178503470135394356),(414,139101174481041),(415,9076770979996205965462),(416,68725986943023),(417,1121518367436087446),(418,7969876198701979140116),(419,238718270792957957),(431,995413179688255574),(432,8449478080004202217634),(433,986405429000274068),(437,9335115464621230989474),(438,869294245227577508),(440,67103352950418050382856232),(445,1139531664151920802),(451,105561505751093),(456,137451907014837),(458,68723033874452),(460,1026874047126208553),(461,302086991699690587105714937893),(462,1013431426019229760),(463,563017027993190445),(472,936844940499099784),(477,80273342496835),(480,302088502746244106904280711212),(481,125359158239381),(482,887298196832829572),(483,896305396087570564),(484,950348591616016516),(485,124804368744580),(489,1459212463857246212),(490,1459221259950268420),(493,1062970472298815621),(497,8449613206687674122437),(498,8043753310768690528389),(499,1031444175261311109),(500,990898032773185684),(501,1026937276964839556),(504,12684599404),(505,1842018981268160520),(506,1468220762757849094),(507,1468229558850871302),(510,69823509822539854161035350),(514,127008023109798),(517,1035945575865442438),(518,9002857885867223064628),(521,123709890871443),(533,7382483003),(535,981902380337037398),(536,1139516821214609553),(538,1139536614907191458),(539,990906280989720749),(540,15053020595190753755202),(542,923326993851793540),(544,468430990793490473),(545,932334193106534532),(547,4612100384781706362926),(548,986377388634980484),(549,8052656407705776410706901911805958),(550,119860593524899),(553,53332622811168),(558,37480722217145821701881905),(559,1035940627458949294),(561,609133602755144512689226924182),(566,139100905013300),(567,563007134804754477),(568,1139537163924217958),(575,4058707082415199346758),(579,981900731069595794),(580,1139533865389334624),(581,802221719300356454291347898377),(582,76170813164939968996081868),(583,4021768548371941965830),(584,1108007568621101203),(585,8818579613909079687364),(586,569517103277352646072343863432),(588,309518561313305554164122075180),(590,46733606740021),(594,9150598488138068787264),(595,12396648917279309037584),(596,1013429777422925957),(600,14905446628855503986720),(604,112710680453255),(619,14351972260597132320786),(624,118211795853459),(625,4612172442925298786324),(628,1026879545892315177),(630,32039928803546090068017158),(636,1121517267924459668),(638,138555176222816),(639,959382182504931380),(640,64684652589798774144679977),(642,9261364524272049627284),(644,4094124054),(649,999917878962151559),(650,6510092348),(651,932349587208978579),(652,999917878962077846),(654,137453853434069),(655,123709488226454),(667,247613700556247612757293187076),(672,22541464928263),(673,1139533865390080096),(676,74357940935342691024519315),(677,4501501007125659009071),(679,262474421304599456974683562005),(688,1002760449472315026431912878101),(690,125908041466029),(691,8043753302521682133125),(697,123617277219031559224901678),(703,7822068058931142860841),(707,1135030266232471759),(709,53332421566486),(724,125909249728676),(728,1837515932202229766),(729,127008023109777),(745,15436906723),(750,15089819494548771053575),(751,135255434215631),(757,3984965149812410785837),(759,16980418723),(762,129757741613220),(765,534854476883333206077973372969),(767,486445391383273513),(770,138546787311701),(775,98531513050719486512644174),(777,544996034964144169),(778,69218862436280206116585609),(779,10133946406),(780,8449491560009778503700),(783,130857387475110),(785,563007134804648013),(790,69219120677191388044361896),(796,67103316047939198732533800),(797,73751264213560905539272725),(798,4095636594410358423596),(799,4464575992129231691817),(803,1639370194458083372),(804,32039854985043497655132164),(810,136904230830144),(811,15973294225),(812,851279296895164548),(813,1135037413527748780),(817,51682348613679),(818,252559716987521837668862337028),(822,131407076245678),(826,123709890871429),(832,563003285574426692),(853,1842008535035191302),(869,139101979672721),(870,15503843494),(872,16711876792),(873,262472306053458114634320543810),(876,1098999269854716051),(883,9335065929424920166576),(889,2535541388632694783153534759567392),(895,139104060407996),(897,46733271146546),(900,8265145765950108827744),(906,1751936540138848260),(907,15101239429),(908,1769950938648330244),(909,1787965337157812228),(910,74357940935341591244529842),(911,1751958533056086060),(912,1823994134176776196),(913,1842008532686258180),(914,81919790981188),(916,3252489),(917,3318025),(918,139103590695117),(919,269902968788186869195566759980),(920,68723839295520),(922,8449568166842706763911),(923,102266460979345),(924,3350799),(925,37782843032104238372601916),(926,122060287959175),(927,14832607357),(929,4361203391989789400602839052197981),(931,3350811),(933,3318049),(934,534854476883333206078308917289),(936,1117016417478754424),(937,454899300049461268),(939,15369609380),(941,139103723774005),(943,477437642104381480),(944,1769972931565568044),(945,14352044320389790793794),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(952,1139544860908814515),(953,14905446628855839596585),(955,563003285440184340),(957,50583642480708),(961,3350845),(962,76472675126447617643716628),(964,563017030409134125),(965,3252549),(966,67077122039855),(967,3318085),(968,1071986468787331217),(970,3252551),(972,626465669851831488234855776309),(973,14794766178158820032578),(974,14942340130748496445506),(975,14610298737421724516418),(976,14942268070955837972498),(977,14647120165776485146642),(978,14757800630218742456338),(979,32039854998555396720312336),(982,123709555261636),(983,8191286718314249896071),(984,76473561164703735578198178),(985,544992186538844167),(986,15052948535398095282194),(987,136903425425472),(988,15101313237),(989,9334899274795613192337),(990,269902968640626434002379194434),(991,1013431426489106595),(992,123709823836305),(993,37480611406061045989883948),(996,3318111),(997,80273342496875),(998,35737349513248),(999,3252585),(1000,756685010740740136),(1001,1026900988382969956),(1003,954843394345042004),(1004,134155922612429),(1005,1139532215988371540),(1006,864771401797632064),(1007,4058752127208774164559),(1009,1062976521022120100),(1010,1134987379439861884),(1013,963850593599782998),(1016,1035908187637710950),(1017,1008886589873487968),(1018,215426956860709511528571781124),(1020,6308765718),(1022,9335043410326197903508),(1025,3984965149811403989012),(1031,1135037963283595461),(1032,959356339216719933),(1035,1040449722765156487),(1037,1013422626436186257),(1038,9335065932723589333078),(1039,95669055668379),(1041,56631627194409),(1042,3984965149812410720297),(1043,1139536612759666850),(1044,3837377668281373466665),(1045,1139536614571491490),(1047,9335065928322052685958),(1049,626468994877572400713564594212),(1050,954862636805177428),(1051,544994935452770340),(1052,7895855029177392005161),(1053,139101174472756),(1055,1842190506357235744),(1056,139103322087600),(1058,68726255427661),(1059,8707894630472018731177),(1061,16980222145),(1063,499956189325934614),(1066,56630687735849),(1073,1099004218327990381),(1076,68727664648261),(1077,963876435814367318),(1078,1117012568181407864),(1079,60480052273193),(1080,262470492258846274375257702421),(1081,20771439044079435365527062735395242030),(1082,2150190453584585924434242635489284),(1083,9297717512836030849065),(1084,8523251542751781896337),(1085,309517049897745088701331423292),(1086,4027015194),(1087,1139534415280078993),(1089,1013430876934627488),(1096,139103590686896),(1100,1013431976714764495),(1102,139104060350652),(1104,9335043411976606220476),(1107,14631444613),(1108,468430992873914404),(1109,1819512527802187820),(1110,1108005919353659542),(1111,9002979499002228670612),(1113,1116972980930379896),(1121,68723839246356),(1134,544994935452770372),(1139,56631157776425),(1143,14647264289761727758386),(1147,136904567349432),(1149,1121517267924459716),(1151,1139528367697559616),(1152,46732801212438),(1153,846777897163497605),(1154,8389378110),(1155,51682885672982),(1156,1134986279256858657),(1157,35738288988177),(1158,6308913214),(1159,15101288656),(1160,1103494072113733764),(1161,5704745013),(1162,8523395679381877866535),(1163,5838733332),(1164,8254898198),(1165,8523395679381877170229),(1166,51682885484566),(1167,4161183766),(1168,53332153114644),(1169,1121515615501860904),(1170,846776246486589580),(1171,292768063391268881),(1172,118211795656837),(1173,125909249466501),(1174,1067469668241670228),(1175,134702322122872),(1176,8449559153044570308740),(1177,1134995625105686592),(1178,106115691282594),(1179,9187478468785342161058),(1180,125909182316717),(1181,977386680309416000),(1182,1116981226327769152),(1183,1139534415481471191),(1184,136905708282069),(1186,7932847631706153353351),(1187,1139544861513105604),(1188,1139531664957227170),(1190,81920126361622),(1191,60479448473622),(1192,968383332164452484),(1195,8188051521),(1197,8486529217774857560160),(1198,1112492474403037332),(1199,3800452665382661316630),(1200,609136323133174827167454281772),(1201,3557064724),(1202,68723839246377),(1203,139103590645948),(1204,139104663568468),(1205,56629211340841),(1206,1098998720098902164),(1207,262470492037476332793191841836),(1208,1098981675520925843),(1209,136904567431383),(1210,105565532782645),(1213,9076838540037124849815),(1214,139102718173331),(1215,9335178530961013309619),(1216,15101255840),(1217,139102986543292),(1218,16980222140),(1219,1108004270019068039),(1220,118761551667347),(1221,69219120699700039325655188),(1222,136905707921577),(1224,53332488675393),(1225,8302030241950000758918),(1226,6510305342),(1227,139104194699472),(1228,64079267108587398712795176),(1229,123709823819936),(1230,9335065933273479381197),(1231,46733808001044),(1232,9113790571682373214356),(1233,139104999973045),(1234,131407076188334),(1235,8389255239),(1237,15906611325),(1238,1139546511787131068),(1239,869295894495019144),(1240,138004212793406),(1241,4026966036),(1242,118761551667348),(1243,125907236135081),(1244,8389361724),(1245,14966276161),(1246,4362469408),(1247,4362485798),(1248,68725651284021),(1249,563017030140936269),(1250,123709823819969),(1251,118761014722696),(1252,118761551667336),(1254,414377898989232148),(1255,53332153090118),(1256,936862533289246865),(1257,274854729019115366590001463342),(1259,6308765734),(1260,563007134804353069),(1261,477438192128532521),(1262,1139514621721690274),(1263,136903760986196),(1264,4026966052),(1265,32040223973969267557703684),(1266,62871226962398830050476096),(1268,16980336855),(1269,129756332417199),(1270,4161183782),(1271,139100905914530),(1272,463926291520200745),(1273,37782842955542493542031392),(1274,130300517498972),(1276,15905824860),(1277,76473561164703736517083198),(1278,3800484171886811750438),(1279,103915527094324),(1281,401455),(1282,11207712818),(1284,563000536660975669),(1285,3557081110),(1286,53332622934081),(1287,106113610686599),(1288,136903559659584),(1289,134155788370125),(1290,2515288691101253948370709012561964),(1293,1135037963283595468),(1294,16711868629),(1295,9076870067985174700209),(1297,6510272582),(1298,292768064733552672),(1299,83018832584736),(1300,53330676531245),(1301,106115221553314),(1302,1121526064957112516),(1304,8389492828),(1305,139104933036216),(1306,74356907868128918664118280),(1308,67626139820052),(1309,68725181521973),(1310,563003285440045109),(1311,459418844877094916),(1314,1135037963283333292),(1315,999903583431557270),(1317,103912238432348),(1319,16912310364),(1320,50583239688245),(1321,5704687652),(1322,58035080926042198874169384),(1323,57181517258799),(1324,563009333223923732),(1325,136354073288824),(1326,10804690952),(1327,139103322153153),(1329,1013429777355882700),(1330,563000536661000252),(1331,1126021967399051474),(1332,139103590695076),(1333,382843355278901268),(1334,436884902143959072),(1336,46732801359908),(1337,1139536614974136484),(1338,1013431976714764433),(1339,1031448573777354885),(1340,6308741171),(1341,5839142982),(1342,869299194305118384),(1344,5839167558),(1346,106115624304785),(1348,8389271631),(1349,2751725575),(1352,9002984002601855197205),(1353,136905708183736),(1354,5838544903),(1355,123709555343565),(1356,53332488675360),(1357,3557031941),(1358,990909028627644563),(1360,563000534983155732),(1362,1031445275444158597),(1363,963862685744357416),(1364,139104933036245),(1365,16712122581),(1367,9150454359754242195472),(1370,1098981675520778292),(1371,563017030140862524),(1373,113260906021007),(1374,130300517253180),(1375,1139537714418229335),(1376,136905708314849),(1377,1013430876867526816),(1378,53332153065504),(1379,9002984003701568995476),(1381,262470492258846274375257702404),(1382,477434891244937238),(1383,57181517570118),(1384,563003284097703977),(1385,262463238002880245957528911894),(1386,1013428126947508360),(1389,127008694296791),(1390,1139544861982810300),(1391,106115557081250),(1392,1116971880478941217),(1393,8389378113),(1395,33551491928950896100589612),(1396,123709555245192),(1397,16711950520),(1398,1013428677710028960),(1399,1139534415280054432),(1400,1013428677844271264),(1404,563003284902903825),(1405,436895898266763281),(1407,896273507364388902),(1408,1126004373065261234),(1409,164714279950016639465063052577125869699076),(1410,846777897163235461),(1411,15369609392),(1413,139105000005820),(1415,53330676514864),(1416,1022420481855627428),(1417,130857387729111),(1418,1022418282630906004),(1419,127001042673703),(1420,15973753008),(1421,127008761372838),(1422,127008962699430),(1423,67076719501374),(1424,1031425481885761669),(1425,495453140528439334),(1426,139103590449315),(1427,8117414159882596286597),(1428,20771337617170997999964174933450670124),(1429,1071978770998018193),(1431,309517050119110522834740813868),(1432,9335174021313602404500),(1433,1139516821281816738),(1434,1108012517295775942),(1435,8389509182),(1436,1040455223477338247),(1437,4575283464424686755886),(1438,125355601207437),(1439,16711868600),(1440,382843355748802580),(1441,2150190453584401461496005454520324),(1442,869296994543485073),(1443,1108012515215138985),(1444,218257487486980),(1446,1116968032187777040),(1447,1031444175261311141),(1449,1040440376714575934),(1451,14942340134597927993410),(1452,14610298741271156064322),(1454,68726725025851),(1455,7674638260566366494760),(1457,9335065929974743187652),(1459,14429888659),(1460,135255434059942),(1461,34088216174613),(1462,9335178535360133562461),(1463,490942942623146004),(1464,30226281806164425760096260),(1465,53332421550148),(1466,4161232934),(1467,15101255815),(1468,1130504673687797908),(1469,507923),(1470,123709488226324),(1471,9150242661430939549736),(1472,53332421550112),(1473,1004420928095387712),(1474,47833453936662),(1475,6308946002),(1476,37480611392548597437677612),(1477,6198664521646495924264),(1478,544992182982221832),(1479,10805051408),(1480,106115355779234),(1481,292768064666263573),(1482,127008023158934),(1483,6308978775),(1484,468430992672604201),(1486,262470492295739762522475110406),(1487,9003002018649834406069),(1488,1139529467276443853),(1489,563003285440167968),(1490,1117015317564457080),(1491,981897982156210240),(1492,558512880086581315),(1493,3837386693622905561120),(1494,139102516682914),(1495,936845490254913669),(1496,1139516820946174112),(1498,74357129228999522687541286),(1499,7637821338010592051336),(1500,8043699247229109936261),(1502,1013431976446140561),(1503,16912310332),(1504,32038895677780574549164076),(1505,8523395679381877997718),(1506,106115490054289),(1507,65894058146399393546289284),(1508,68723436593172),(1509,8389484636),(1510,120960709206197),(1511,563000535318634528),(1512,6571768138067424790125688861827108),(1513,68726054076475),(1515,108312969494662),(1517,972891882479747205),(1518,1117010915222388856),(1519,8187682863),(1521,1013430327178862752),(1523,1108004270019068111),(1524,972895730971844743),(1526,55528894308372),(1527,876638),(1529,122602056712224),(1530,118761216065669),(1532,9999482888),(1533,74960485212607560323203220),(1534,15033098307),(1535,37480722203628425615786028),(1536,972894630655205523),(1537,4362510358),(1538,468430989316923428),(1539,68916594074378699415814276),(1542,127008962420909),(1544,125908511531156),(1545,139099160354837),(1546,8523395679932774629508),(1548,8389509214),(1550,8117490733720645304465),(1551,9261373532570748764310),(1552,3099395315889445421062),(1553,127008962699303),(1555,936844940499099788),(1556,8389492796),(1557,123709958095008),(1558,32038969482773466383122454),(1559,11878801468),(1560,468430992672440327),(1562,123314344747336099095494722),(1563,68725651284027),(1564,3837386691975785865248),(1566,9298280544162104180776),(1567,8412710711890688999622),(1568,46731995906053),(1569,436900846203306001),(1570,262473817100029646078455365636),(1572,56629211316271),(1573,139103590686901),(1574,262473514868597264271750602830),(1575,6308765755),(1576,35736879530001),(1577,486445941273698372),(1579,468429892825489444),(1580,20605184100368234123130393486312914948),(1581,1139531666433941652),(1582,468396903785209861),(1583,2150190453584585924434242635448324),(1584,108864805675144),(1587,56630687809577),(1589,56631627259945),(1590,499956188252192790),(1591,932349588282925222),(1593,722988418740655753939327975428),(1594,55531511914501),(1595,563017030878896181),(1596,563003284097843253),(1597,16711852216),(1598,123709555335328),(1599,1035950524204638342),(1600,1121514519011033236),(1601,463924094242054166),(1602,139105000005852),(1603,125909249466541),(1604,1026929028479910053),(1605,125907840303268),(1606,125908041703600),(1607,770107),(1608,139102986444973),(1609,7305658333200229924999),(1610,28714607946251981270597636),(1611,604183654732200676539210301572),(1612,8117553797861740028052),(1613,1139528367697362984),(1615,9076766467046702309459),(1618,815243901531111464),(1621,1121531563521794232),(1622,58337681405932864185581713),(1623,454892702778163205),(1624,1139540463198052540),(1625,15839535280),(1627,136904298971296),(1628,123709958054048),(1629,52232909922324),(1630,129757808558254),(1631,712771),(1633,5704802357),(1634,13892976815),(1635,15101255873),(1636,9003002018649834406021),(1637,9187469459386929922181),(1638,56628405936150),(1639,8744783630414852522182),(1640,53330676203540),(1641,68726859505751),(1642,51682885287958),(1643,139102180974737),(1644,127008962683044),(1645,9335065929974743187604),(1646,123709958095063),(1647,1121518367436087431),(1648,120960776315013),(1649,139104999874753),(1650,129756332302505),(1651,981901280825409620),(1652,1013431976714698945),(1653,9335151509363853066404),(1655,12684107808),(1657,1013431976714305681),(1658,2150098845719558045365482201071620),(1659,14227628085),(1660,1139547607808000064),(1661,53881573187643),(1662,4362567728),(1663,1139547059529613432),(1664,8187830325),(1665,130857387704535),(1667,16980336821),(1668,16980582615),(1669,95118494408840),(1670,544991084745760809),(1672,53329065574417),(1675,57181517406249),(1676,8449478083853298245780),(1679,1031443076219551892),(1680,1040455773166305414),(1681,139104932790487),(1683,9076838537839242788999),(1684,136905574064343),(1686,123709823844447),(1688,6510272597),(1690,127008962683053),(1691,68725987008577),(1692,1098996520874180756),(1693,139102651064525),(1694,1031444725486993556),(1695,74357129229057803783684231),(1696,118761148940424),(1697,7969723103255637049476),(1698,32039854985043497655459884),(1700,139103322153165),(1701,130857387614374),(1702,1013431976446263501),(1703,4362485782),(1704,67074571862063),(1705,8523427206779433959592),(1706,923334691372802184),(1707,136905708019893),(1708,5839044627),(1709,887308094182588581),(1710,4094124070),(1711,1098995419416125492),(1712,563003285440069692),(1713,6308945982),(1714,170161456337575601869779096912309474443270),(1715,7859069662060277170216),(1716,563000534513369133),(1717,1842018981268070406),(1718,15973842993),(1721,53332622835729),(1723,5838635016),(1724,123709958095061),(1726,3099395315890183536646),(1727,6308945939),(1728,5838782483),(1729,91880170278820815613009925),(1731,2150158270771006118239079124811820),(1732,9076798001593970114583),(1733,563017029335531597),(1734,6308945958),(1735,981897982155816976),(1736,123709957972128),(1737,14757823148216879308818),(1738,76473561164703736517214302),(1739,5838979110),(1740,7382720599),(1741,7382482966),(1743,262472003526792244406432153644),(1745,1022438075987951764),(1746,252559716987521837668862312452),(1747,7896165820435117408342),(1749,2150158271677774314969489882955825),(1750,8412679160296561352741),(1751,1139533859148005463),(1752,130855843766437),(1753,1008926177124515936),(1754,262474421489161483201370275844),(1755,68725987008559),(1756,495453140527923222),(1757,6912647215),(1759,1067474069577007252),(1760,292763115857379348),(1761,309517049787042102961597030453),(1763,1648378493358686257),(1764,5838979125),(1765,46732801130504),(1766,3726656680787848798228),(1768,68725987008574),(1770,56629010014249),(1774,15502860350),(1776,999903583431557262),(1777,6510272577),(1778,1013431976244936864),(1779,53330676531248),(1780,6308741158),(1781,5839044670),(1783,454896551270432809),(1784,10773132750418941878293),(1785,468429893160902701),(1786,15089914069593136472110),(1788,15973843089),(1789,468430990793515049),(1790,53332488675408),(1792,46733808074805),(1793,12818505781),(1794,2150190453584585937947240675246101),(1795,32038969451239472898433028),(1797,540389003854550648213962006995134970904580),(1798,222855202075917003446466691076),(1799,68723436593188),(1800,67077122302031),(1801,123709488275664),(1802,14905203422929881440260),(1803,32947139744644019507281964),(1804,46730720731144),(1806,1121520016703504582),(1808,8302021240249244057760),(1810,68726724976693),(1812,1787965340110962692),(1813,1819512527936544812),(1814,563017029469773901),(1815,544755279439118145865087320196),(1817,11207688214),(1819,139103322226833),(1823,1139536064882180192),(1824,139103590449316),(1826,7121298999747663904928),(1827,52232909922372),(1829,56629211242518),(1830,56630687834153),(1832,68725315878991),(1834,2535563671855448907461402672087084),(1836,12684271669),(1837,46732801286149),(1838,1139536614907035810),(1839,8449622213886928781460),(1840,139103590539433),(1842,12027628455864977121286),(1843,8188182593),(1844,1099008066954502340),(1845,901179),(1846,869295895300292768),(1848,68010121106628711025999936),(1849,14610384306913283522592),(1851,1035947774888738918),(1852,1013416031178530978),(1854,9224371956932157210771),(1855,562979093835259945),(1857,1139536614571810985),(1858,981897982156013608),(1859,722987208043732520057752944644),(1860,563009333223759925),(1861,563000534983155748),(1862,15839371440),(1863,14905446628856040955950),(1866,5839003701),(1867,113812608196743),(1868,562985691710447648),(1869,1040457421158785193),(1870,17593662578695),(1871,102266461036706),(1873,4464575992131244785671),(1874,418881500093194260),(1875,136351858360373),(1876,869299194304995488),(1877,1139532215585603648),(1881,114362363207689),(1885,1098979476296196160),(1887,106115221495971),(1888,106115490054207),(1889,136351857418281),(1890,35736879546385),(1895,37480611406061045989883941),(1896,37480611406062145702838309),(1901,139104663568484),(1902,53332153114677),(1903,139100570427539),(1905,29139809861637),(1906,67102504206532578171371670),(1907,139103590703292),(1908,1648373545019531342),(1910,1139544860908699810),(1911,139103724937380),(1912,1139547607807819828),(1913,53329065590801),(1919,936862535100989575),(1920,9335151509363719110844),(1921,477416199211614252),(1923,6107619350),(1925,1076474122878681250),(1928,8486511172590022500448),(1931,1035953269560516713),(1932,124809201172684),(1933,139103456428220),(1934,33551602663466231138934790),(1938,139104060350657),(1939,139103053307988),(1940,869299194305044640),(1941,76473561092631299206955168),(1942,4095636590559383044100),(1943,35737282355232),(1944,4464598510126361813012),(1945,9335169515514951745656),(1947,131397948465174),(1948,76473819473161766634635384),(1949,8117540287063730061449),(1950,1040457422299537541),(1951,436884902143975441),(1952,15502860353),(1954,15502942295),(1955,459414994304696340),(1956,8522819148252306530326),(1959,563003285440168001),(1962,15101296853),(1964,116004785676310),(1965,3557154857),(1967,55529364168745),(1970,8486367012867900088361),(1972,8781650092566125265071),(1973,118761148956808),(1977,118761216049287),(1978,544994385696464934),(1979,1103503968993730758),(1981,982956430162043181591093911573),(1982,495453140528439343),(1984,135802438254779),(1985,9335016377178527531072),(1987,139102583545977),(1989,1108009217821393103),(1990,1013430876934693071),(1991,123709488226464),(1993,9150611998933997396054),(1994,9335034403677772824780),(1999,32040260876468462656159764),(2000,127008962699471),(2001,3837197513300155637798),(2002,32039928803546090067722260),(2005,999917878962077875),(2006,869299194036617361),(2007,131400028921943),(2010,8412679160297299820596),(2011,15503482966),(2013,123709890871459),(2014,7382507542),(2015,50583239294995),(2019,1824004582758588422),(2021,8117540287063797563573),(2024,3800484196078147936288),(2027,15436456101),(2028,563000535318700068),(2029,981903479177019525),(2030,9999654948),(2031,11207614486),(2032,121510330744965),(2033,9335151498367663227076),(2034,1139529467276443844),(2041,990910679572979859),(2044,53327790481416),(2045,53327656263688),(2046,7121298993149788831904),(2049,136905708314840),(2050,472934592233005078),(2052,999919526551486606),(2055,12953518242),(2061,1139544860909002940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2676027 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a82082c92110b1 0x1694742436f86a6 0x44c652433f867e 0x14642038ca4877f) (w 0xefc4568e850b4e 0x2dc4338a3d006a 0xefe361809910a2 0x1364361833f0685)) (q (w 0x3f40668034867f 0x21440be833f0226 0xefc42b80b70132 0x126466940fd90ce) (w 0x31e454c83851b82 0x2164082885701f6 0x37c026885f10a6 0x41604c885102fa))) (q (q (w 0x41407e85071245 0x115451840fd90ce 0x2642ad88511e9e 0x2640dc410590ce) (w 0x26e41aa83c08373 0x1cc41c486d7132a 0x2144026885f10a6 0x4142ad81b90132)) (q (w 0x3a12082c86710ae 0xcfe2a381b98b4e 0x1f4418580d70a91 0x20641a18cdf015a) (w 0x174c19f86b10d86 0x320427c8c1107be 0x3f405b804d020a 0x2de6f18850815b)))) (q (q (q (w 0x361c17440d78132 0xe841d282711b82 0x4162aa85b681fb 0x9c605680d710b1) (w 0x15dc33a841301fd 0xefe55f8488867f 0x24740b383811d51 0x33a42c4810b11ce)) (q (w 0x22fc1bb86e90982 0x634107857d157e 0x22fc28381690912 0x182c06a4167841e) (w 0x59c47f8fbd02d3 0x22fc0858507159e 0x19747de4167841e 0x378c24484c10ce6))) (q (q (w 0x150a1e0c10b0a0e 0xf0447f8435200a 0x59c312825f125a 0x20b428386e9117e) (w 0xefa0b3c10b041e 0x59e28381671e8a 0xd21bcc3790069 0x6fc01a41cb8396)) (q (w 0xbfe17f8034837f 0xd2181c3030069 0xc0401a4307860e 0xc1618280348603) (w 0xd217ec2fd0069 0x240c01a43bf924a 0x3fe17080fe8783 0xd2203c9110069))))) (q (q (q (q (w 0x3c401a40f781ee 0x3d607a803481e3 0xd2179c2f30069 0x1acc01a42f585ea) (w 0x107e35c80348827 0xd221ac6bf0069 0xc5c01a443f8d7a 0x7160e28034862f)) (q (w 0xd216cc2d90069 0xda401a436786ce 0x71e0e3803486d3 0xd20e6c1cd0069) (w 0xb8419041cf839e 0x74617081d08643 0xd20eac2e103a9 0xdf401a42f785ee))) (q (q (w 0x11d6497803486fb 0xd2256c98b0069 0xb8452a44b5931a 0x12fe5828034897b) (w 0xd22a2c9dd0069 0x2c5401a45479622 0x15365b380348a93 0xd22b1cbfb0069)) (q (w 0x2f3401a45bd9346 0x174e65280348b9f 0xd22eccd190069 0x211c01a45db9642) (w 0x181e17089308c07 0xd2359c9290069 0x341c01a46b99896 0xee01d80348d7b)))) (q (q (q (w 0xd235fc2e11ab5 0x3a6c01a412d825a 0x1bd673c80348d83 0xd2382cebb0069) (w 0x25c401a470792ba 0x1d1676f80348e67 0xb7a3a4c92b0069 0xbbc01a42df85c2)) (q (w 0xdee1bd803485df 0xd23bfce6d0069 0x3fcc01a47438e86 0x1e5e7e580348f03) (w 0xd232cc2e10cb1 0xdb401a47a9992e 0x1f56600803486db 0x18b23fbcc990069))) (q (q (w 0x321c01a462d85c2 0x8fe11f80349003 0x185241ecb790069 0x355c01a461585c2) (w 0x45608a80349087 0xd241ac8350069 0x91c01a463b8c76 0x211e6068034848f)) (q (w 0xd21b0c3610069 0xe4401a48a5973e 0xd631c80348723 0x32ba170c2e1067d) (w 0x29aa19fc3d1133e 0xf2200fc01f003a 0x22fa155c4dd0556 0x15021e8c8c5009a)))))) (q (q (q (q (q (w 0x1e641234541820e 0x21144b74247831a 0x9e42408cbb1196 0x27b438789051272) (w 0xb141da8381126a 0x22e444d8831119e 0xd24075818d0dae 0x2d44898357069e)) (q (w 0x20c437a88b9048e 0x1c3c02d89048c73 0x20c43bf405b8dae 0x1a7c50f477f831a) (w 0x23341c88f810cba 0x16242808b911832 0x5143bf8c2b076a 0x18e442c818d1062))) (q (q (w 0xe0412380b50aa2 0x1b1c753900e8a03 0x16c28086391062 0x233c2d585570abe) (w 0x22e412380b51136 0x1f1c0748e288a03 0x362c2cc84f50d12 0x2f4a3bfc42d10d2)) (q (w 0x1df416583590bae 0x2540838b491ad6 0x133465d877b01d2 0xe5c2d5877f00b6) (w 0x18e442c889b119e 0x14043788a3104b2 0x22e438789050902 0xb2e12380b50dae)))) (q (q (q (w 0xb2c4f680e50671 0x233c38789050902 0x1bc431c88591136 0x91c05a86d70a02) (w 0x3a9c1d940e59172 0x1b1c07283811e06 0xd2431c818d119e 0x14043788a3104b2)) (q (w 0x39612380b50dae 0x1b4a123cb490241 0xe4c43542cb9976 0xb140c683b70772) (w 0x14e43e485988673 0x12bc1a7842f0ed2 0x12046c88de51aca 0x2cdc48282790b12))) (q (q (w 0x24d446a824b0dae 0x247c18781070f32 0x233c2d5838116f6 0xb3c072889b1062) (w 0x3592125c339062e 0x1b5c59b89050cbe 0x247c18781071b4a 0x94167889b119e)) (q (w 0xd244d980e113c2 0xddc46a886b04da 0x92c1da8339062e 0x5921dbc859058a) (w 0x190462f88cd0fc6 0xedc0658c29071a 0x94070886b04da 0x27844d988d50352))))) (q (q (q (q (w 0x92c1da834906ee 0x39444d8831119e 0xce418b82cf058a 0x381a125c18d10b2) (w 0x9b616783131eb6 0x2c2c325869f1459 0xd1e07383468673 0x6ac4f6838d04d9)) (q (w 0x83c46641ab835e 0xd9c182426d87a2 0xc5c30143b785b2 0x14062a485f68773) (w 0x6ea29cc34d0ae5 0xc4c17581e7003a 0x3cc21e41bb859e 0x130470941e799c2))) (q (q (w 0x15ce1628cb28a93 0xeb62e383ad0f52 0x20b41c486f51109 0x61c4c98ac28c07) (w 0x36c5fa463996ee 0x153456187d70ad6 0x61c416852916ee 0x22e40b48dea8deb)) (q (w 0x130448285890dea 0x1f5a0b4c603166e 0x36c28c811117ea 0x20b40c385c10ad6) (w 0x2ddc29484c10b42 0x30a412b87bc81b7 0x182c45f45c19372 0x33547a28511129e)))) (q (q (q (w 0x180e45c85910216 0x144666a8f490a21 0x339c37282d90275 0x199c5c88ea7089e) (w 0x19cc33e83b31a8a 0x1bc4320834904b2 0x16542e285511462 0x63428885890b2e)) (q (w 0x37747a08381110a 0x42c44b882d1182 0x231c36b84c10d8e 0x3546dc413b82ce) (w 0x22fc0cd80d583c2 0x7e409d81f90216 0x4ee30188bb1172 0x3644487821319cd))) (q (q (w 0x22142c4818d058a 0x22e40858f410a22 0x66e30188bb0982 0x17162b989ab1855) (w 0x3cda37ace9502d1 0xb142e28b190b12 0x22fc37a8885031a 0x42c30188bb0336)) (q (w 0x66e45c8167118e 0x42c6ee870b0a21 0x4ec0cd88568b8b 0x66e3438b988277) (w 0x209a301c4131a51 0x35b46f346f59076 0x5a473388bb0cba 0x1b5c1dc88850712))))))) (q (q (q (q (q (q (w 0xd5424c88ba8773 0x225c0b48e6716ba 0x5a651886d70dde 0xac17f80d10fad) (w 0x4b418b85d900a2 0x19040b4888506c2 0x71c21f882d0772 0x14e408385b081a3)) (q (w 0x22ec3308515159a 0x36c4828b3708f6 0x225c46086291bf6 0xd861c4813b0a0e) (w 0x12041aa834d12c1 0x17444828b370e76 0x22fc36288971182 0xe6406d88ba8773))) (q (q (w 0x215c1b089650772 0xee61c4813b0a0e 0xb1c40b82a30fad 0xe8c0bc8805098e) (w 0xe7c45f863d1406 0x153445d81870dae 0x17041a682730276 0x7e43af8b370902)) (q (w 0x230444b8389120a 0xd2406842738772 0x215c0be8c790742 0x4ec06d83611176) (w 0x5a2068c2730712 0xd541a98ae70c86 0x24141d08e990b1a 0x22ec45e817d166e)))) (q (q (q (w 0x9cc06d80d10772 0x34609d88970712 0x2a2c18783f50335 0x83c30240db83c2) (w 0x13d4434826082d3 0x9820cdc6d70ab6 0x2e9a130ca5916de 0x9ce410830b1ed6)) (q (w 0x2bc41ce815f0529 0x36e432e84c119ba 0x7842d085190202 0x18e20afc6290a52) (w 0x20840af83f90982 0x24c251802082bf 0x9940e840218552 0xa561a9835e8127))) (q (q (w 0x25ba151c45b0c8d 0x71c2fa435f865e 0xc0e166830286c3 0xee613c827d13d9) (w 0x383c71281b10545 0x384247422b8456 0x29c42f289631152 0xa8e16785cd0c4a)) (q (w 0x19ec403849f1ae5 0xa54443448f8cae 0x171c059867a8b63 0xac30a8d1e8167) (w 0x42015c3dd00f6 0xf2450980751a82 0x1b6435284db0c0e 0x1aec0d384fb154a))))) (q (q (q (q (w 0x12ac39a45c187ba 0x137424386070792 0x9fa2ecc3dd034e 0xd1213fc0110956) (w 0x1074262801702f6 0x37c07983c70fe6 0x15440d385d91a3e 0x16042b7827f0aee)) (q (w 0x3f6a1a2c3dd0b82 0x17042b783450056 0x1d24221402b87ba 0x25b4352848704fe) (w 0x69c07d89b51a3e 0xf7401587d50d76 0x5ec6fe88068057 0xd1607d8d3c84ff))) (q (q (w 0x9fe292827f0b75 0x363c2e0c0fb0fed 0x2032302c3dd02f6 0x18140bd880710aa) (w 0x9fc19585250aa2 0x127c26284b70956 0x1644403432b8056 0x37c2dc8aa71a22)) (q (w 0xcac2a884db0102 0x149424f84c504fe 0x24c2f8432b8056 0xcac4538f190b52) (w 0x12ac25b83dd0d76 0x541e484fe8127 0x12ac25b88a70022 0x9fc2a880930b82)))) (q (q (q (w 0x127c01583dd034e 0x74407d4093898a 0x16ec2a88081006e 0x181401b81d084ff) (w 0x9fc51885510102 0x19bc02b861b0d36 0x39a469a86410c96 0x1aec04985d119b2)) (q (w 0x12dc262849f07ba 0x15e01584110956 0x1544049cfdd0101 0x3364195c1a91462) (w 0x10447a288d48823 0x3cf4320864b0556 0x1aec0d386c11cd2 0x15c015852507ba))) (q (q (w 0x15c19581c68557 0xe5424c432b8c82 0x368c0bd80df101a 0x164466985510b72) (w 0x2fcc28e44119bfa 0x383c208880702f6 0xcac2f88f190d3e 0x131424f85250d76)) (q (w 0xaac1ee84ab096e 0x71c0d4802b0156 0x37c0c742ab80ae 0xd4c30c818f9d16) (w 0x63c176432b87ba 0x104607d8080831f 0x123e2d78d8d091d 0x16e224cc5890a39)))))) (q (q (q (q (q (w 0x7645188499091e 0x1904338866f043e 0x16a42fa869f1e32 0x12ac25b849f0556) (w 0x14941ee80570836 0x5ec40342ab8056 0x2352247c9090182 0x16e42a88e830b22)) (q (w 0x123c02b849f0b76 0xac29284c50556 0x137426d848680af 0x12660d489628557) (w 0x6ea27fc0df1a79 0x258c6bb8253069e 0x13fc0858f471366 0x7e46d988db0baa))) (q (q (w 0x15c464848911c2 0x149425b84ab0556 0x1fd20ddc02b0a5e 0x48c00d8a95192a) (w 0x36046c6810b122e 0x19c40bc821f03b2 0x71c09683611112 0xf740d384e50376)) (q (w 0x1314404889f0836 0xaac02b85251192 0xac29784b70956 0x1b427f8d76825b) (w 0x13144048db310b6 0xaac02b85251192 0xac29784b70956 0x15bc079808080af)))) (q (q (q (w 0x15e09680568377 0x108402f8499043d 0x20407c87f300ea 0xb1402b856f0376) (w 0x238427f86191112 0x14bc1ee85250912 0x92202fc3450056 0xedc74f812d998a)) (q (w 0x26dc35d81a701f6 0x3bfa0ddc1c707ba 0x6ec6d9434580ea 0xac29781c70eae) (w 0x3cc22141bb80be 0x15c1a281a701f2 0x1544518441b87ba 0x36cc320841b0102))) (q (q (w 0x23841ee87570bea 0x14bc02f85250912 0xe04580441b8056 0x19743358b370492) (w 0x17c433b869f0d4e 0x2042a88a310c82 0xd2444482c501e6 0x238435d818f0656)) (q (w 0x6ec4db85250912 0x110c0d4802b0a5e 0x69c1ee8057068a 0x22221a2c41b0392) (w 0x36cc326832b19ca 0x6ec20d81a9068a 0x1224470805700be 0x17e015852f0a4a))))) (q (q (q (q (w 0x284c53b85d9038d 0x17c35284db0b52 0x215446c405f8d76 0x284c24385df0377) (w 0x1a6c35284dd09b6 0x216c29288c90d76 0xd16015852f00be 0xb421083fb0375)) (q (w 0x15c1ee864f03a2 0x1494464805f10b6 0x6ea1fdc02b0a5e 0xf7435d83fb1cd2) (w 0x1494464805f10b6 0x18b21fdc02b0a5e 0x17c02b83dd0b02 0x74415f85648837))) (q (q (w 0x15c2b7808101f2 0xd1402f832b1112 0x36cc292848911c2 0xac29781a90836) (w 0x33640dd432b87f6 0x216c29288c90656 0x6ee015852f00be 0xcae32781cd0be9)) (q (w 0x190451885510821 0x1aec34c869b0be2 0x122447081bb07ba 0xd16015852f0a4a) (w 0x216c46c8f1101a9 0x7cc17c43fb8216 0x1b9407a82490fe6 0x28c42a882ef0102)))) (q (q (q (w 0x1d243208db30556 0x33643ec8e690bbe 0xcac1a283fb0ba2 0x1224470805f0376) (w 0xf7435d81a71192 0x17e015852f0a4a 0x253c4d3860b13a5 0x15546c68a2317de)) (q (w 0x3744518838f0aba 0x3d608585910156 0x190407a887710cd 0x3e8a0ddc5910c96) (w 0x2ac0f08ae7049e 0x6ee0dd805e83e7 0x20406f896301f5 0x274c0d484730556))) (q (q (w 0x233c05585d51b4e 0x7ca177c02b0a4a 0x24141c782ef0c52 0x36a0f9cc8f1832) (w 0x2a2c1fa86130e16 0x1a6c2ef82aa81b7 0x23346d385d104fe 0x193c326805f0baa)) (q (w 0x36a13fc02b0a4a 0x16bc3ca827f0c52 0x7cc2d6859316b2 0x15442ae85551852) (w 0x233c46a88591462 0x2ac01585250376 0x192c326864100be 0x32c712827681b7)))))))) (q (q (q (q (q (q (q (w 0x157436b80ab059e 0x12b20ddca310aaa 0x2a6c05f41f381f6 0x2ac2c98b590b5e) (w 0x30641a082ee817f 0x32c0dd80bf0646 0x1554614834903e6 0x235451885510aba)) (q (w 0x2ac0158525119e 0x192c326864100be 0x190407a40db81b6 0x23ca07ac05f01b6) (w 0x3634511894f0c16 0x164407a810b1e8a 0x36e02f864b01b6 0x3634511895f147d))) (q (q (w 0x16c207ac5910216 0x39c07a41bb99ca 0xb9c0fc81bb03e7 0xb3c4b180df0102) (w 0x15c015852506c2 0x1aec2f886a500be 0xf7406d85f50352 0x82475986108377)) (q (w 0x2164466862903c2 0x42c31480d484ef 0x253c0ef8f1c81ab 0x33544e18a230b16) (w 0x35447688f30dae 0x2da0efc10b0b22 0x9dc06081df00b2 0x17d42e581a90376)))) (q (q (q (w 0x1aec06d85f11cd2 0x15c015852507ba 0x136c2ec405780be 0x2de55e85f480bf) (w 0x224a06dcffb002d 0x234a0ddcd37126a 0x14bc46f85251a6e 0x77e02b802b0a66)) (q (w 0x237c292859111a5 0xac29980570a5e 0x15447ac808084ef 0x9dc07d810b0b6e) (w 0x14bc46f852511a6 0x9de015853300ae 0x51413b817b155d 0xcac0dd81df1126))) (q (q (w 0x237c29288d307ba 0xac29980570a5e 0xbdc38041bb834e 0x15120efc6bb0102) (w 0x160c0ef427793d6 0x39042f8869f0d4a 0x1aec0dd88fd0c96 0xac299805707ba)) (q (w 0x2b7c15982fa8377 0x77c4c8893a83bf 0x15bc2c08a5b10da 0x237c27281a70bda) (w 0x154429288d30a5e 0x77e015853300ae 0x23f413fce891275 0x2b7c1598cc485df))))) (q (q (q (q (w 0xbbc159c56f10da 0x77c2f88a130c82 0x13941ee86bb034e 0x14cc02b85830aa2) (w 0x9fa0efc1bb0056 0x1d5c2fa86410566 0x13941ee81a703be 0x15c2c188fd0aa2)) (q (w 0x77e0dd802b0a66 0xeba13fc6411d11 0x274416489351d4e 0x5ec2b7881310da) (w 0x16d42db849f02ee 0x193c13f88930b22 0xf740d387570bea 0x1494469852f11be))) (q (q (w 0x15c2c188fd0aa2 0x77c0dd802b0a66 0xb245dc81d083bf 0x5dc0bd881313a2) (w 0x9fe54c886d14b6 0x5dc0bd80b91025 0x36c413185b70936 0x296c436827f04b6)) (q (w 0x15442c8856f0b02 0x1494469852f11be 0xac29980570376 0x3f6449d40b983be) (w 0x23f40ef81a90172 0x15c27285510b06 0x2e60dd802b0a66 0x2046d18a130555)))) (q (q (q (w 0x77e05c83dd0d76 0x272131c0f30139 0x98e131808109ba 0x1a0c35288630ddd) (w 0xf7435d82e7031e 0x24ec0dd83530376 0x63e015805709ca 0x23f432588330be1)) (q (w 0x15c1ee86bb031e 0x2e40dd802b0a66 0x17c049418f8352 0x6ec05c81a9160e) (w 0x17e0c782c50392 0x29f2049c3811ba9 0x24c12d86591d4e 0x21940e88d3511e2))) (q (q (w 0x15c0dd818f00be 0x273a02fc02b0a66 0x1324255842107da 0xdc016808103be) (w 0x14bc46f83dd00be 0x1494299805711a6 0x98a01bc0b90056 0x5ec40984c50592)) (q (w 0x14bc299805711be 0x138a02fc0b90056 0x245c469408186a6 0xac29980570a4a) (w 0xdc2d48da301be 0x224a01bc0b907ba 0x237c01b817d00be 0xac299852f00ae)))))) (q (q (q (q (q (w 0xde2c8894e8057 0x17e0fe8b4305d5 0x399a049c1691715 0x42c1c480b9909e) (w 0x6ee049818f8dae 0xe820e4c4c11bc9 0x2bb4742405d80ba 0x15dc2d1889883bf)) (q (w 0x77e5f181de84b7 0x3a1425d89bb1a99 0x216404986d704b6 0x86e10d88510a92) (w 0x61c10d859d0391 0x2e5c4e9421b8a5e 0x26440dd887284b7 0x21844d3805910a2))) (q (q (w 0x270c6db8cd310a6 0x1b5c10d885b0b22 0x2b144e942638126 0x214c430817d0376) (w 0x16444e18db719a6 0x2142049c0930dae 0x134404981bb80b2 0x86c42d8263139e)) (q (w 0xde40e583048127 0x98e0e683048397 0x1554128873106bd 0x5f46a883a50aba) (w 0x1b5c1a989b918ee 0x9fe2c6810484a3 0x86c42d82510375 0x1c3a0ddc86110a6)))) (q (q (q (w 0x16940dc421b8772 0xace2c08c1c8373 0x173a173c1130f5d 0xbbe04988590b02) (w 0xbbc0dc830b0069 0x6ec04988591032 0xd42b785ce806b 0xd60dd809310b2)) (q (w 0x6ee01a858310cd 0x33240dc873d1acd 0x14945d081bb18b6 0x136401a88670d6e) (w 0x2aa201ac09310b2 0x24e01a88650d86 0x216c40c8577126d 0x24c01a8865015a))) (q (q (w 0x24c056885b0b42 0x31ea049c03510ca 0x216c138803b12ea 0xd443280990f72) (w 0xd406b8864815b 0x2cc2049c09310b2 0x1a5c34d86fd05e6 0x31ec2ba8aa912ea)) (q (w 0x264358809310b6 0x77a049c03510ca 0x14c405685a3030e 0x2194049827110b6) (w 0xd2c1684035806a 0x216457181688127 0x3372056c03510ae 0x2b8c43340d78b42))))) (q (q (q (q (w 0xd24381837c8373 0x6ee3868d950d06 0x6ec573838914d9 0x214c0be8b8108a6) (w 0x6e4627864b0d6a 0x216a0dcc03510ae 0x2b605681b901ae 0x2b4061c0c310a1)) (q (w 0x3f2056c03510ae 0x6e61a4837d01d6 0x27820efc0351331 0x77c42d42d1849a) (w 0x219442c81690086 0x214401a8857009a 0xa3440c882a85df 0x1641778b1d1626))) (q (q (w 0x77c43380ad10be 0xbbc0cc885b10a2 0x2b6056885f00b2 0x3a120efc3ff1aa5) (w 0x77c2e8872d1f42 0x132431d877683bf 0x25ec19285210d52 0x156c02c84bd087e)) (q (w 0xa3442d81df10ce 0x2c4c58e83ff0332 0x174405685891032 0xd442b804d0d8a) (w 0x3ac11a82dc8333 0xf340d48a6a83bf 0x8d607585f10be6 0x216a177ca250741)))) (q (q (q (w 0xd442b855b1a5a 0x2b42ad885b0a52 0x166217bc03510ae 0x10b422a87c51e9e) (w 0x218470b87610852 0x1644288c370a0e 0x21443c6803510ae 0x1bc4518825900b2)) (q (w 0x2b42ea86d705ee 0x219a0ccc19910be 0x183a0ccc19912ce 0x1c3c3b0867f0f26) (w 0xd240cc42f78856 0x337428a885a8333 0x16240cc805910a2 0x2f5c2f94199815a))) (q (q (w 0x10c2c8885a85f3 0x215c0cc8859015a 0x162465b42fb806a 0x9c442d8323830e) (w 0xd464d82fb10ca 0xc12056c0ad0332 0x198459b4199839e 0xc540f28bc085f7)) (q (w 0x27b2195c1070a12 0x247a0f2c38f03ca 0x3e921a0c9ed0092 0x1fea1a2c4f508a2) (w 0x1245af84ed0946 0x26f44df8311052e 0x3ac275854d0712 0x164c6268689068a))))))) (q (q (q (q (q (q (w 0x2e042db8859093e 0x175443089910b76 0x215c0be80ad0aa2 0x34241384049806a) (w 0xd86392830486bf 0xd442b80490185 0x30e1918ae28093 0x10c432809910a2)) (q (w 0x216c01a885702d2 0x16419243238092 0x2164024885b1a52 0x3a121eec43f0646) (w 0x216c056857b0ad6 0x4441b843fb8092 0x216c19188590a52 0x167c7d585db0092))) (q (q (w 0x15ac1fd830b0a3e 0x2b440c83dd0af6 0x216c19188590a52 0x16425e43238092) (w 0xd442b857d10ce 0x12442d80ad0aa2 0x36ac6f340498646 0x30dc5ab80ad9c56)) (q (w 0x2e042dd8845179e 0xc8e0be85b70b26 0x1f445eb802d0841 0x21845ac871b007a) (w 0x17a2016c49f10a6 0xf3c22a84ef0d0a 0xc2c2b181a9005a 0x219c2b8858506fa)))) (q (q (q (w 0x3ac071854d0646 0xa142db85bb01be 0x2064430855118ea 0x5f4024885d10a6) (w 0xd442b805910a2 0x1ecc091437186be 0x1c6c1ff806510be 0x1fec2518b59005a)) (q (w 0x158c59e81590306 0x3ac071837d0a9a 0x16dc2dd886701be 0x21841918c75050a) (w 0x5f4024885d10a6 0x21941b8805910a2 0xb601a885706be 0x2c3c091804506b9))) (q (q (w 0x30d46d580650f06 0x60c3fd84a118b2 0x3a42b18b3d02b2 0x124429886101be) (w 0xdf42ac885102fa 0xd442b855b10ce 0x214c4308648808b 0xc8e01a88570ab2)) (q (w 0x11e474286510375 0x6ee01a885708e6 0x6ec3d380690645 0x107c022811f024a) (w 0x5f45c0885310c2 0x313c2ad88670ab2 0x214401a88570b5a 0x2b63ce80ac808b))))) (q (q (q (q (w 0x1c4c037872b1c55 0xfc05684790942 0x24040928753067e 0x16b4627804501d6) (w 0x12442e885310c2 0x1564428817d1702 0x37d2022c03510ae 0xfc0378e2b1e7e)) (q (w 0x4943a9833f01fa 0x5f45c080eb1202 0xa5c5bd844a815b 0x3f64308e2b1bce) (w 0xfc07e83891451 0x2b42a6811f024a 0x2d5c61a8b590e52 0x27a402285b90b26))) (q (q (w 0x5f41b8855b10ce 0x21441af802d0ab2 0x215c024885d00b2 0x3f64308853006a) (w 0x5640c185dd0ff5 0x3a462c8563167a 0x1ca405680fd01be 0x2d5c5ac8c350372)) (q (w 0x27a402285b90b26 0xb42ad855910ce 0x217442988611702 0x164428817d0092) (w 0xdc41af803510ae 0x1162be80d6805b 0xc02056c02d10b6 0x26e42e98349064a)))) (q (q (q (w 0x28c7bb8fab1412 0x2b0c65b85510ad6 0x20642d08b77030e 0x164428803510ae) (w 0xb442d84c10a52 0xe42016c0ad10ce 0x3b419f40598dc6 0x3b612c85ea815b)) (q (w 0x3f60748fc71c29 0x12320dcc6eb09e9 0x2a5c0248035009a 0x219464d816d0982) (w 0x216401a88570086 0x163c0864049805a 0x7fc0b4810b120e 0x12442d827110ca))) (q (q (w 0xb442c8c9b02d2 0x2672016c03510ae 0x15e44c140358b42 0x331c0b380e48093) (w 0x43404c8cfe821b 0x39da086ca5f198e 0x234a0b6c86d009a 0x68418241bb8496)) (q (w 0xd046d241ff834a 0x86e1c7821a8497 0x2a2432f859708fd 0xc8e54886f084e3) (w 0x1c5219fc55b14b1 0x22aa1aec103020e 0x322a1afc38f0196 0x9b21b8c00d07ce)))))) (q (q (q (q (q (w 0x189c3158f93009a 0x3da21eec28103f2 0x103c20a85890cd6 0xf6480185b71f2a) (w 0x154434b86e10492 0xbc458580890672 0x7e40be8831039a 0xfee3258cea87cf)) (q (w 0x104620f8fb50162 0xbc440e84af04ed 0x1ab4418864b07f6 0x241f58f72882b) (w 0x16fc3288ccf18fe 0x1a5c260804d0df2 0x2635685350d92 0x13040048aff187d))) (q (q (w 0xa041ee85cd0a6a 0x1344668dd5082a 0x3224574400983f2 0x14d444884c119ae) (w 0xa5c1528063100e 0x6a40fc82070412 0x78408688870012 0x13446688cb0c4e)) (q (w 0x15d417986fc840f 0x1a5c34d820719b6 0x375457585350d92 0x81e02688cd0d5a) (w 0x3f5c4cb80891e15 0x375400484af04ee 0x192c1788575103a 0x221c4188389040e)))) (q (q (q (w 0x23340f081f9021a 0x14c0164009809a 0x2682004c009040f 0x22e44ef8aab052a) (w 0x1b4213bc0df01d6 0x3314217429592ea 0x1bf477686e1056a 0x3e7a1eec9851062)) (q (w 0x15442b8842f08e6 0x233c628880707ba 0xa544ef8277130a 0xd24356839703f2) (w 0x9de00488c902fa 0xfec19c8fd70d7d 0x232a19cc6ad009a 0x7e41a4833904ee))) (q (q (w 0x277a19cc2ed04ef 0xe5c0fc829501d6 0x22e219cc33907bb 0x17d42a884f7139a) (w 0x6a46d6864b05e2 0xa5413b83dd0672 0x232213bc1f9072e 0x9dc0fc80090822)) (q (w 0xac05883e685e3 0x9dc00488c90732 0x2c437e427785e2 0x2446486ad0d2e) (w 0x10ba178caab0b06 0x19443298e9f025a 0x1bf437f86e10dc6 0x9dc01686ad1062))))) (q (q (q (q (w 0x24040838140825b 0x16142b8842f08e6 0x22e40be88cf01d6 0x154400488c905e2) (w 0x31120a0c349025a 0x31d44a681070b26 0x12d438380df0b6e 0x5f446781410636)) (q (w 0xbc445c8277005a 0x4b42a880091192 0x284c21740098692 0x1a7c37081c30283) (w 0xd2400488cb1616 0x2613b802d0d5a 0x70c5348b4f1459 0x70e325869f0dc2))) (q (q (w 0x323434c82171465 0x11942308e41145a 0x244c25a42178c96 0x39842b8842e8673) (w 0xb40e18c85042e 0x1a5c19c41c384ee 0x1ab4418836b0df6 0xbc445c8277005a)) (q (w 0x3a5c3f542178012 0x1c1c1e087450786 0x1bdc489831b096a 0x16142b8842f042e) (w 0xbc445c8277005a 0xdf20e1c1c30012 0x240e1812d1226 0x2650882f11172)))) (q (q (q (w 0x20e2096cb451f59 0x15d44b383490316 0x43467788868317 0x23742ef84708387) (w 0x1a5c37083cd085e 0x3c6c37e88a10c82 0x35240bb81c31962 0x15d4465899b0a5e)) (q (w 0x162467941c38d6e 0xe840bc880712ae 0xb436a83490316 0x70c7418c8512ce) (w 0x43444385750712 0x1b8414781408317 0x1ad42be8c850d3e 0x2f7c3e64141830e))) (q (q (w 0x1e7421c805d0a72 0x1b5c0bf8af904fe 0x5fe112802c80bb 0x2ca20e1c14505f9) (w 0xb1401642179b16 0x71e0e3802c844b 0x22ea13bc68102d1 0xc8c4d9405780ae)) (q (w 0x886110802c85e3 0x10aa191c9af0059 0x1a1c6f943398652 0xdae76787c305d6) (w 0x235a1e0c5a70e11 0x4f418543c38056 0x4f620084d91a76 0xe941c2829f0ed5))))))))) (q (q (q (q (q (q (q (q (w 0xe167978df50742 0xf767998f390df9 0x399c1f3c4810c79 0x23321fdc68314f2) (w 0x157c02d4401809a 0x14bc11c44118aae 0x10560be88088473 0x106e321886911b9)) (q (w 0x54a214c2c104d5 0x1662215c12f01e2 0x160c3ed442d9976 0x112e35a8946885f) (w 0x14a43f989db0731 0x11463e985070f96 0x41c22c80eb1841 0x333431f89630206))) (q (q (w 0x114e1cc81b10bfe 0x1f5c6098a5d15dd 0x1fa23ccd3b087a 0x11442608ad510fe) (w 0x342445984530fe6 0xb43e987f10a0e 0x11fc1f6844088ff 0x1fcc086815f0712)) (q (w 0x18ac28387f108a6 0xb468488b30fa6 0x130401a83ea82bf 0x114422987f30a92) (w 0x141c01687d302be 0x22cc1e58d210fe2 0xbe422540359a12 0xf2c01a86b50c96)))) (q (q (q (w 0x166c2cf844c806b 0xbe62a88cdc82bf 0x1efa220c9f10731 0x266c33c8451892e) (w 0xc1419283ab075a 0x35dc0bb80df0f52 0x130408581a50246 0xeae29781a70d8e)) (q (w 0x1e445de84510329 0x6541928d5e832b 0x101c1d5806d002e 0x14bc3e9865b041a) (w 0x1b1c18c81a707ae 0x2f5c01683bb0f96 0x42c37483c50476 0x392c41041958fd6))) (q (q (w 0x212402680990fe2 0xb43f5810b032a 0x119406b4195878a 0x3dda18cc54907d6) (w 0x19042f98673134a 0x57c2df85511462 0xc642f783d90fca 0xf2c7db85290982)) (q (w 0x141c1e2824117ae 0xeae0d383c48633 0xeac32d85730329 0xf1411d810d0fca) (w 0x113211dc3d70632 0x61c2978e211106 0x204426089b90aa2 0xf5c1e2823b1042))))) (q (q (q (q (w 0x1bf41798cda8757 0x14c34b869b052a 0x1adc4248aa915d6 0xeac42680c10aea) (w 0x8ec18c87eb0a5e 0x14c0ca423b878a 0x1f5c021884902d2 0xf1418c87eb0476)) (q (w 0x9043368672832b 0x10ec25b83c5009a 0x50a11dc3eb08ce 0x30e47518bff01fa) (w 0x68c1b6882102fa 0x3f601682550b9a 0x156c0bb8c3917fd 0x3ac1a484f502b2))) (q (q (w 0x110407e8e0101fe 0x2dcc4548c5304aa 0x3edc3f88f170b9a 0x2f5c1e683bb0f96) (w 0x119422787d3078a 0x8ec45983eb08d2 0x3f63eb81950fe6 0x6543f983cd04ed)) (q (w 0x227207ec0fd0fae 0x20840be83a50692 0x6543f98297058a 0x3f41208cbd078a) (w 0xf143f888dd0c82 0xf1442687d3079a 0xf343f88441005a 0x3edc0ca87f30fa6)))) (q (q (q (w 0x3edc78b40ff878a 0x9067db83c48477 0x1dbc3b382570209 0x2eac40883a50552) (w 0x94391410582fa 0x48c09284390206 0x105c33e427784fe 0x68c5eb82c5043e)) (q (w 0x174082427f878a 0x9fc410817d1872 0x95401686410c86 0x1734454844118a6) (w 0x3fc11d82410fe2 0xf141e683bb0f96 0x3f43e981950fe6 0x212450e80fc81ff))) (q (q (w 0x3fe1e287eb01fe 0x1a140258e51165d 0x20942f382590c86 0x12e0d8863f1052) (w 0x101c07d81450609 0x22cc06087e50096 0x2f5c1e687cb0132 0x1fcc3e983c5034a)) (q (w 0x3f41eb80ff032a 0x4166f188208097 0x6543f983c50096 0x3fe400b404b81fe) (w 0x87c031807d0216 0xf140d18bd7058a 0x1fcc07f804b005a 0x18c10f4241832a)))))) (q (q (q (q (q (w 0x2c3c14b810b0246 0x904410817d1022 0x68c5eb80c10fca 0x6543f980fd078a) (w 0x12e025802d01fe 0x6543f980990209 0x12c42480fd81fe 0x3f41e2404b878a)) (q (w 0x22cc7a28f1681fb 0xf1407f804b01fa 0x3afa025c1950fe6 0x3ac21f40fd863a) (w 0xd241b040ff89ea 0x156c528855b1ac2 0x17bc4264105834a 0x4120d2c3c50096))) (q (q (w 0x1f5c0d2855b01fe 0x6543f98bd7079a 0xf140d383c50096 0x26443f9404b8096) (w 0x1a6c3cb8b630aa2 0x21242998aa9052a 0x208402587eb1f0e 0x15e43e040ff806a)) (q (w 0x14a45be893f089a 0x4164108c51002e 0x3cc46e084591429 0xe6422082851fa2) (w 0x22cc08287f302fa 0x1fac7db8d090fe2 0x3fc3eb81691826 0x1f4c1dd87cb005a)))) (q (q (q (w 0x20843f2804b164a 0xca40348e0681ff 0xe946f380171be6 0x18c10f8297058e) (w 0xeec3e5811f024a 0x1adc69c410582fa 0x65606f8c13105a 0x17340be8bab0209)) (q (w 0xfe423c844c820b 0x2ba449f841d00c6 0x4143f985290982 0x1fc4459823b032a) (w 0x68c0d08fb71a12 0x141c0258b250fa6 0x41607f88210fca 0x21246f180530fe5))) (q (q (w 0x3fc08287eb1f0e 0x36a029c7e51042 0x18c0ca80ff80fa 0x68c0d0804b043e) (w 0x3f44598f87058a 0x1f94029810d0fe6 0x20dc299884881fb 0x12cc33d86670fe2)) (q (w 0x1b840d88641089a 0x338c01d8f251142 0xb2479383771096 0x20b40258b250fa6) (w 0x160c3fe4105805a 0x12c0bd806d17f2 0xb4416810d0fe6 0x1f9407e8105002e))))) (q (q (q (q (w 0x2fb41cc40fd80a6 0x18c07f41059826 0x41401682c5043e 0x68407e81691826) (w 0x12c59287d30346 0x1f94029810d0fe6 0x3f63f28bad00a7 0x3f942988de30fe5)) (q (w 0xf2402580c110da 0x14c21e84490886 0x3f607e87dd0fca 0x3f43f585251fc5) (w 0xf243f2804b0d6e 0x5f414140fd80a6 0x5ec218801681ff 0x112c3e987cb050a))) (q (q (w 0x1f5c07583cb0096 0x4163f2805301fa 0x12c07f87dd06ee 0x3f43eb80eb078e) (w 0x15f43f987e500a6 0x1f7207fc7e50aa2 0xd24142810502fa 0x112c3e987cb139a)) (q (w 0x1f5c07583cb0096 0x1fcc082c7e501fa 0x3e5407f8529032b 0x110c21e844901fa) (w 0x3fe2a887e500a6 0x1f426080db0fe5 0xf1c6a1841d00c6 0xd43eb80eb0096)))) (q (q (q (w 0x10f422480fd1f2a 0x36e3f280530886 0x9140ec81290fb9 0xf2c3628b470c42) (w 0x3f47ca8035078e 0x110c21e87e50892 0x40c7de41a580a6 0x323c1b58c5f15ce)) (q (w 0x4142ac8553017e 0xba40da816b017f 0x1fc43128caf12c6 0x36c29487f3034a) (w 0x1f4c1dd87cb059e 0x3ac1e5804b0896 0x3e5468488b30fae 0x110c21e844901fa))) (q (q (w 0x36e07f87e500a6 0x7644a489bf0fb9 0xf2c73b8b471636 0xb3c06d868d078e) (w 0x1f9407e8f95006a 0x14c224843d0886 0xeec3e580be806b 0x258c0da82e9195e)) (q (w 0x1894167816b01d6 0xf2c025844b0fa6 0x3e5468488b30fae 0x110c21e844901fa) (w 0x1fca05fc7e500a6 0x3e5401a80bf01ae 0x110c21e844901fa 0x65201ac7e500a6))))))) (q (q (q (q (q (q (w 0x3e5401a855114c6 0x110c21e844901fa 0x28ca01ac7e500a6 0x38743f940bf8636) (w 0x1b0c05f802d0732 0x11247ca83c9078e 0x14c221843d0fca 0xd407e87d702d2)) (q (w 0x36e0b48ba8817f 0x30f2029c01300a5 0x3ec41a40ff8d5a 0x6562d38512820b) (w 0xf020d2c47104d9 0x5e420a41a78b42 0x9562f788268483 0x12e2136c189141d))) (q (q (w 0x3e41f2427f8306 0xa5621a88a48507 0x5a2162cfbb1325 0xdfc3dd43199c5a) (w 0xdae06081668653 0x14021b6c6311c2d 0x1524373437f887e 0xeb602587428757)) (q (w 0x274a1e0c6611ef9 0x18c439743c58c66 0x101e1de8aca87cb 0x35421dec3bd10e1) (w 0x6140b144158dae 0x2ce26380b282c7 0x7a138c3ef04e1 0x1734751401f81d2)))) (q (q (q (w 0x97612e85fa87df 0xb215bc2b70059 0xaec01642b98572 0x7060e0802c8577) (w 0xb20dfc1bf0059 0xb0c01642ad855a 0xc7618e802c8587 0xb218bc3170059)) (q (w 0xabc01642c7858e 0x1f603e802c855f 0xb203bc0770059 0x1d4016407180e2) (w 0x7160e2802c80eb 0xb20f6c1ed0059 0x7c401641ef83de 0x1ee03d802c83e3))) (q (q (w 0xb210ac2150059 0x86401642118422 0xc6e18d802c8433 0xb210ec21d0059) (w 0x87c01642238446 0x7d60fc81f4805b 0x7420e9c1f903a5 0x7e40ea41d183f2)) (q (w 0x87e0fc832483ab 0x25d203fc1f900fd 0x117427a41f983f2 0x31631280c511ba) (w 0x13ac27383cf1f49 0x1fc42e68cfb018a 0x2c7c2c485210d8a 0x40408386df189e))))) (q (q (q (q (w 0x28a45018c2d1712 0xe244de83a11702 0x3e541e483c702fa 0x14c21e84430892) (w 0x1f9410783990fa6 0x1f5c3e583bb006a 0x2fe05f88b301fa 0x1f7418b82251455)) (q (w 0x83c1cc8053017e 0xd43f280fd0fae 0x148434b85bc817f 0x16841e483c70202) (w 0x3e5405f87f3006a 0x10f407e84430892 0xe8201ac7e500a6 0x5a062c3a315a6))) (q (q (w 0xd406281791c6e 0x4343ee83890b42 0xeec3e580bf0fe6 0x10f422184491f2a) (w 0x112c07e87e500a6 0xd63f2804b0796 0x397c29182e109f5 0xa340fa40538d76)) (q (w 0x2fe36286210c36 0xdb207ec3c70796 0x9f40fac6ed04b2 0x270c647855b156e) (w 0x16240d38c19120a 0x270c0fa428d8dae 0x331c6d9855b156e 0x241464787dd04fa)))) (q (q (q (w 0x112421e8ae31832 0x7d601a86d70886 0x17c46c5868d1769 0x1bb412c864107ca) (w 0x156c55b8e110b1a 0x1eb213ec6d70baa 0x9f40fa42e18a52 0xf2c1dd81e1051a)) (q (w 0x3f43f885d5006a 0x12c1e382e11b66 0x1f5c21e84430892 0x71c2fb40fd8056) (w 0x27e42f841f5887e 0x9f61e5804b006a 0x17d2146c1a905b9 0x7d42ad828d13f2))) (q (q (w 0xa3601a83cb0096 0x9f42a88fdd0a05 0x1aec2fb81a90792 0xa343eb804b03ea) (w 0x24d40b1427d8796 0x17dc2fa864f051b 0xd241a981a90fba 0xb3c07582e912c6)) (q (w 0x9f43f980530fae 0x12c1e580fd03ea 0x14e22183c9006a 0xf1c02582e10fe5) (w 0xb7601587d681fb 0x1fc207ec27d01f9 0x14c07e8629017e 0x1f5a029c3c70796)))))) (q (q (q (q (q (w 0xd43e58a1d13e6 0x2b4436188430fba 0x74442187dd02fa 0x17dc6d9826501fa) (w 0x1abc3618973145a 0x12c1e580531166 0x110c224843d006a 0x2fe13281d080a7)) (q (w 0x3f63578a2d0bee 0x2fe2fb80bf0be1 0x28d2132cbf9158d 0x2e8c3eb82650d1a) (w 0xd41e483c70096 0x2e045ce814284cb 0x12842518123020e 0x1f429280170fae))) (q (q (w 0x127c210841d00c6 0x1f4c1dd87cb0b76 0xb846d9803500a6 0xf1c21e84430892) (w 0x1f463041438096 0x18c24f826484fb 0x1f5c2928423083a 0x5c0bd81430ab6)) (q (w 0x12c1708db304fa 0x112421e83c7006a 0x19842a541438886 0x1a2c26a8c5e84cb) (w 0x15544dc834f05c6 0x99636b82650f3a 0x1f4a13ec6bb0bed 0x20da170c62b0056)))) (q (q (q (w 0x1f7404c88b303be 0xd40d882ed06a6 0x3b0c76042e381d6 0xd4c3ee83491baa) (w 0x1f4c07e89b3006a 0x3ac1e5804b05c6 0x18ac0ef880281fb 0x22cc07580350362)) (q (w 0xb8e07e87f1009a 0xb8c3e98fb700a5 0x3f628380fd0fe2 0x156c3f9815f05f1) (w 0xd4075864114b2 0x14c0d085f50c9a 0x8ec0a1415f8096 0x6e470042e38a0e))) (q (q (w 0x6e607581df0bc2 0x1b5c518839b1851 0x33c0dc85e50bc6 0x1f4c07e803505c6) (w 0x2643ee40cf82be 0x1f720afc035147a 0x14ac368831d1476 0x3f401a815f0fe6)) (q (w 0x1f5a067c0cf1166 0x129a07ec0cf143a 0x35f43c5806d0f56 0x1fc431f81e307a6) (w 0x1bac2db85890406 0x17ec12e81b10c86 0x3b8c01585250fa6 0xd406787d705c2))))) (q (q (q (q (w 0xa8a0afc0fd1166 0x41c57c8c3904ee 0x1f42e68123002e 0x1f4c01687f100c6) (w 0x6840d1823b1f6e 0x1f2c1dd81430056 0xd406787d70a0e 0x57c11280fd1166)) (q (w 0x14c0d0827c82bf 0x1f5c1e5804b0fa6 0x45c10641b9819e 0xd43e583bb17da) (w 0x77e3ee81b902be 0x106c2e68e1104c9 0xd3c3b486d70662 0x282c4d982750082))) (q (q (w 0x1f2c1dd811b123e 0xd44b181b5036e 0x175407e88b305c6 0x1f740dc815f03be) (w 0xee41af8b368237 0x2d24390834f0eca 0xeec08381031366 0x258c0da81b70f96)) (q (w 0xd40dc811b0242 0x19742d78c188237 0xd4362861d1372 0x14f43d241df8796) (w 0x1b6c5e980070de2 0x1fc42e6826703d2 0xeec4f081b503be 0x39c06785070f96)))) (q (q (q (w 0x45c50581d901c2 0x1f740dc815f0236 0x2f1c3104007806a 0x99c3f886c5080a) (w 0xd5c1a783630566 0x282c0ec80070692 0x37c07380e1022e 0x5dc0bd80170236)) (q (w 0x1f2c1dd87dd02be 0xd406787d70796 0xd43e583bb04a2 0x1c2a487f2800f) (w 0x3d52003c0cf0fae 0x3dec4b140cf8aee 0x1f2c6db80cb0eca 0x1fac01a8e0f0776))) (q (q (w 0x46e06787f3000e 0x1fcc08d81f312c5 0x46e00387eb019e 0x9f43e981b701e9) (w 0x1c3f583cb0096 0x3d60d480cf0fe6 0x6c43e986bb017d 0xf2c025811b01ea)) (q (w 0x2fc51d87d6817f 0x3d604c87dd006a 0x1fac0218edd0fe5 0x1e05f87d7000e) (w 0x22ca059cc7f0165 0x1fa003c00701ea 0x109c249841d0166 0x2bac26085350636)))))))) (q (q (q (q (q (q (w 0x141c02680070096 0x2646f187dc80ff 0x1fe459807f0fe6 0x1c209831b1955) (w 0x22cc03f87eb0d86 0x14c0d085f68167 0x22cc20983cb0096 0x2fe03f87eb000e)) (q (w 0x2fc1cc86030fe5 0x22cc03f87eb0166 0x61c561407f800e 0x14a420e83f9058a) (w 0xb6a059c04b0982 0x9e41fd40bf97be 0x3d6188831505aa 0x10d40258105115d))) (q (q (w 0x46e00387d709b2 0x16ec23b82570de5 0x37c320833e82bf 0x5140d081ff0bf2) (w 0xe6410f843f00a6 0x1b1c00383cb0096 0xd405987f30a0e 0x39ca0dcc11b00fe)) (q (w 0x77e1f78bab0e36 0x5f414280e30ebe 0x1f4c17187dd18ea 0xeec0dc81f5062e) (w 0xeb41e5804b0f96 0x2cc3f9811b000e 0x77a025c03500fe 0x1f740bd828501c6)))) (q (q (q (w 0x1fc403e8225002e 0x6840d18221043a 0xb8c63a81431f6e 0x1f2c1dd87d30732) (w 0x46c00383ad0a0e 0xd403f80b30fe6 0x57c2db40178096 0x2ad4382834902fa)) (q (w 0x12c00b843f00a6 0xeec05987f3075a 0x1fca00bc035000e 0x1fac03f80431a62) (w 0x130415e404b802e 0x1fcc3ee85890a5e 0x42c7a28f410a22 0x5c3f5804b0fae))) (q (q (w 0x1fc31287f100a7 0x57e2038c728237 0x1c6f8801d1aed 0x35da0d0c0170fd6) (w 0x684454848b077a 0x1d8c3aa878702be 0x1c3e583bb0f3a 0x106c2e6846f0096)) (q (w 0x14c3f882710dae 0x5c3f580350236 0x16545c3405380fe 0x5c3f5805309a2) (w 0x270c23e825a80a7 0x16446db8cd31446 0x1e2407a415f8dae 0x3d636b83891cce))))) (q (q (q (q (w 0x1fac06a8ddd0fe1 0x686029807f002e 0x1fc400b85c50fd5 0x30a40768bc08347) (w 0x3b636b864310d2 0x27640d6878717a1 0x3b46cf87630c8a 0x68c6cc8c190b2e)) (q (w 0x3d40d0838f071a 0x46c029810b01aa 0xd400387cb0776 0x12c03f80170fd6) (w 0x12c16e40078fa6 0x1844054007800e 0xd618b8114802f 0x39c090801d05d5))) (q (q (w 0x14e48481248097 0xf52030c6890a6d 0x362076c4f308ae 0x3dc0e540d9858e) (w 0x1c8208ac6a30d1e 0x146a08dcfc71f7e 0x2e940d0c521081e 0x17d42f983d90d32)) (q (w 0x2e9434681a08347 0xf641f08bdd0346 0x26444741a38bea 0x33e444a41b991ea) (w 0xaec0bf41cb8132 0xaec157824883c7 0x3340bb8cb883d3 0x104c07f8ae30b12)))) (q (q (q (w 0x14ac7c640cd9a52 0x7d62d088b881ff 0x282a0e1c0fb0385 0x1a140858a7b0c12) (w 0x886021813a83ff 0x141c3ad80c10349 0x3e407980068477 0x9467f08ce081f3)) (q (w 0x22ea12bc62b0e99 0x96e06f80eb1822 0x13ea12ec3d9138d 0x27c03f42658d1a) (w 0x5c40ba812f0262 0xa40138962813f 0x143c23d850c804f 0x1dcc7158b7484cf))) (q (q (w 0x116c1b64271853e 0x9de1c582fa84eb 0x9f632281b50bc9 0xb214fc02b12b5) (w 0x229c5ed41c18382 0x9240df817e8567 0x298a15dc1ed00a2 0x19b215ec5790ad2)) (q (w 0xb6e7468673055e 0x29a216ec10d1109 0x71c2fa42e19dce 0xbe60c98d9085c7) (w 0x8720c9c1931ff9 0x3400342bb8576 0x168c006c0150022 0x56576801197c6)))))) (q (q (q (w 0x3217dcfdf0059 0x3e3c16985c908d6 0x442e342d38a52 0x370443a401195da) (w 0x45c2a783148623 0xd7e04d800c864b 0x4c005800f0165 0xe6e08282fc8167)) (q (w 0x9821d6c1d90439 0x47a130c2cf1ad2 0x2b0a0b7c0ab02de 0xdb404043bb8982) (w 0x6fc0f140819792 0x10942b580a283c7 0x130c03e8a750322 0xd82051c5290166))) (w 0x17d42f983cd0d4e 0x64632080b3887e 0x2de53283cd016d 0x1b0c1d90059)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2150150837689940076354300782198788),(2,423386198426525717),(3,9798992004),(4,139104932773974),(6,14631420108),(8,1013428677710053536),(10,1013432526202118304),(11,125354191388688),(13,2147663877),(15,46732801024005),(16,3390080791251400998552736499807782449195302917),(19,4630945797),(21,1876181),(22,792724804889280552),(24,66498447197157976790220944),(25,6936718953624573739141),(26,76170222711448091618607144),(27,60479649800214),(29,16980287540),(33,123703179010133),(34,16980386007),(35,2474706541639984282934696663859250),(36,139103322087612),(37,29140413759493),(38,2040039),(39,8523377665533124206727),(41,9297807599672186011656),(43,1031447468091113556),(44,139101174456372),(45,309517049897745089800708833342),(46,37782843009592837372649489),(47,17614360195763416514307347751828004868),(48,30226281675577079130800132),(51,968379483135443008),(53,46731995824133),(56,79723788034088),(58,9195020328),(59,79723788017704),(61,9195003944),(62,9731907624),(63,80273342496888),(64,309515235771033296773925142548),(68,139103590383803),(69,66527433515093),(73,35738087759892),(74,3910988990995329368068),(75,139102718173317),(76,2040001),(78,9150521906049252991096),(79,549702807765550169407727108216),(80,1117016417612955768),(81,1013431976378638376),(82,1648384540672770126),(85,67),(86,55531041890309),(88,12684369985),(89,71335072812815776356147252),(90,138552828133500),(91,8449347444823514849340),(92,4501469472579868147734),(95,36876148469225535628967952),(96,139102516093015),(97,136904298176577),(98,3911007016940120309782),(99,155037179535383),(101,8389042221),(102,1121520016702316584),(103,1843413),(104,954831848600141889),(105,106115691421858),(106,66527366406185),(107,15101296855),(108,7563885725885284810792),(109,68177841807427),(114,8301998720050741059670),(118,97926681156481205154250756),(119,56631627472937),(120,10000425012),(122,563006035292856342),(123,10000310324),(124,14295408774),(125,14295408692),(126,9187446902900583858229),(127,1121520017039089871),(130,81922609545268),(134,16980385985),(135,47832111587335),(138,138000320208948),(141,14942277077604128309252),(142,68725584339004),(147,74961370777932934717407352),(148,4362510374),(150,7121298998648018059409),(154,3911178174616949923881),(155,1103503969262198971),(156,118210050556051),(157,117661972242516),(158,76472749417889753648914594),(159,463926291251765289),(160,1139536614907363414),(161,7932829615108083712040),(162,12953559092),(163,1026943325017047140),(164,887265758219247657),(165,137454054760658),(166,563003285440004149),(167,8486533704336752976034),(174,1004423675800354956),(175,4612163456069492465730),(176,8412688191693260423366),(177,1103488024330076322),(178,76170850058410522416980130),(179,139102448984151),(180,8322211925),(181,57181517266991),(182,981897982155620454),(183,218256615145492),(185,6912622639),(191,828759099466383400),(197,9335065928875230830678),(199,68726389661761),(200,69217939887359503490523188),(201,8301904132362797957282),(202,118761685901447),(203,123706870472837),(204,73752924452052735045443636),(205,4612122914324044152852),(206,224307217989731),(207,216060880781411),(208,9076798001593970106518),(209,74962108710752326002180216),(210,1139537163924963430),(211,122609976574048),(213,3911007010341641306149),(220,8053940288),(221,9150598488136792850472),(222,722988418703555085364703068164),(223,95118829191208),(224,6494033127949890265128),(225,959372835851370548),(226,90718635196456),(227,125905154768936),(228,123709958037664),(229,136897519861824),(230,125905692565556),(231,125905155432500),(232,774709854475821097),(233,1026915284114505769),(234,1026911433608568873),(235,68725986828341),(237,68725651234869),(239,170161290143531123540902929677075100090372),(241,828757448319205416),(242,3557154823),(243,66498890031623878579757190),(244,102266460979240),(245,10847144907794660253702),(246,96218475716648),(247,127005338427432),(248,127004801294376),(249,436896996167843861),(250,1013432525932642388),(251,126455515504774),(252,105565531840553),(253,292768064666509353),(255,56631493320757),(256,62871226962398830050443328),(257,127008492937429),(258,262463237744585288282276175893),(259,16711950376),(262,37782843027600637939752982),(263,16979255381),(264,101716034101288),(265,15503843504),(266,101716033871912),(267,170161456337587983386382511922958882422828),(268,101715899654184),(269,8187715631),(270,828759099600830504),(271,136352328261673),(272,1013427578130604119),(273,828759099600601128),(274,12953460776),(275,37480611406061045452939286),(276,1013430876934635713),(277,13429792686745225437225),(279,15101239489),(282,9003074083391569305653),(283,1806001728584532012),(284,134155519828115),(285,1139477233024032821),(287,8781713155606768705588),(288,123154966519841),(289,490947339595644932),(290,9335151500565344010402),(291,1787965337292046340),(292,102266259734690),(293,2068969206397961819525047444979716),(296,118761551675525),(298,139103590424764),(299,534854476883409767271974215721),(301,8449617710279448502293),(302,125908578574472),(303,1139536064412590180),(304,563000536660877332),(305,73752924452052736723288116),(306,9113682483092091715780),(307,47834259382294),(308,138554371768461),(310,12953198727),(311,37782842842948655171092521),(312,14905446628855235551270),(313,65894427130823215504490560),(314,4021840619162602684460),(315,68726389481519),(317,123709353992340),(318,4612154448320548741165),(319,13758505095),(320,1139536064413335652),(321,981903480318443653),(322,32040260898990309553471508),(324,549493036447866899),(326,1103488024195727522),(327,123709823770784),(328,20771337580031890126993015319470374932),(329,131401304367238),(330,990910679573217332),(333,14610298719827592028177),(335,8486511197329034125408),(337,4464575992128224919558),(341,117112150016204),(342,106114751782952),(343,11879702568),(344,13758898349),(345,981903479780999301),(347,106114751766568),(348,97318390079528),(349,460569311695856328558663598120),(350,1139534415615680718),(353,106114751537192),(354,1013431426019287174),(355,11879456808),(357,2150173131189781296628164591108116),(360,32988906004525),(361,1067476821175042208),(364,12550823988),(365,8707899145068238970920),(366,1139534415010627648),(367,41543364945224170936768836971429052469),(368,139103590383780),(369,1062975419294580776),(371,8191322756459131043975),(375,35738289020960),(376,604180029024783564175888056373),(377,103916265185332),(378,101715899752500),(379,2231327531125883973864472034263084),(380,123709957972161),(381,6493992579054998716438),(382,846777896022474804),(383,9002857885867223318580),(384,9002857885867223187508),(385,9002839860471583375411),(386,9002857882567748780084),(387,101166680678452),(388,564564738657337358001124933777),(389,981902929958592674),(392,1182079702824743918615197957918186139373699076),(395,106115287646248),(396,67076048461901),(397,136901613223976),(398,136902151184424),(399,1026944425064693846),(400,136352328261685),(401,869295894293446696),(402,2150190459327278769558703166464021),(404,1139507474359156881),(405,32038895682285823443959815),(407,67076719501344),(408,262474118076930293647676858374),(409,123709823869143),(411,8486515701484524347494),(412,7382474811),(413,9335178503470135394356),(414,139101174481041),(415,563009333559468052),(416,4161183751),(417,1121518367436087446),(418,32039928803547739469381652),(419,29140413915141),(430,213859440975876),(431,119860458823823),(432,792723703497818151),(433,986405429000274068),(435,12685107252),(436,139100906020916),(437,16979533911),(438,4021840609816753848364),(439,563000535318700052),(440,1031444175261040773),(444,12684992564),(445,1139531663682060340),(446,16980090932),(447,8449491592452016078900),(450,15089914069592599502880),(451,105561505751093),(456,137451907014708),(458,68723033874452),(460,1026874047126208553),(461,6936804524215174332468),(462,1013431426019229760),(463,563017027993190445),(469,1139534415212888240),(470,828759099465596967),(472,936844940499099784),(475,1098981124422664244),(476,7449518127),(477,123709823836320),(479,846764700742025268),(480,57181517684783),(481,123159597318240),(482,33551455035463848864268334),(488,116556286443604),(493,1062970472298815621),(494,626472622282202528709376180344),(497,8449613206687674122437),(498,32946918338680239438708780),(499,4095636603756207259692),(500,990898032773185684),(501,1026937276964839556),(504,12684599404),(505,1842018981268160520),(506,1468220762757849094),(507,1468229558850871302),(510,69823509822539854161035350),(512,136903559790678),(517,1035945575865442438),(518,9002857885867223064628),(520,309517049897758600600194924606),(521,16712114228),(522,68723839303727),(527,16980549684),(532,8707709974639616860300),(533,990895282853142580),(534,105784551419031454325784596),(535,139103053660244),(538,16443416628),(539,990906280989720749),(540,15053020595190753755202),(543,16443547700),(545,932334193106534532),(547,4612100384781706362926),(559,1035940627458949294),(561,609133602755144512689226924182),(566,139100905013300),(568,1139537163924217958),(570,134698496884788),(580,1139533865389334624),(582,76170813164939968996081868),(583,64685390310944585299009569),(584,1108007568621101203),(586,569517103277352646072343863432),(590,46733606740021),(594,9150598488138068787264),(596,1013429777422925957),(600,14905446628855503986720),(607,846777894210412596),(619,14351972260597132320786),(624,118211795853459),(628,1026879545892315177),(636,1121517267924459668),(638,138555176222816),(642,9261364524272049627284),(648,126999901954070),(650,6510092348),(651,932349587208978579),(652,999917878962077846),(654,137453853434069),(672,2751627271),(673,1139533865390080096),(675,1022420481855488052),(676,15101255893),(678,14429610036),(688,1002760449472315026431912878101),(691,8043753302521682133125),(703,7822068058931142860841),(707,1135030266232471759),(709,53332421566486),(729,127008023109777),(738,15503056983),(751,135255434215631),(775,98531513050719486512644174),(779,10133946406),(783,130857387475110),(785,563007134804648013),(798,4095636594410358423596),(810,136904230830144),(813,1135037413527748780),(817,51682348613679),(818,252559716987521837668862337028),(822,131407076245678),(826,123709890871429),(853,1842008535035191302),(857,118211795263540),(860,139103590686772),(862,16980336692),(869,139101979672721),(870,15503843494),(872,16711876792),(873,262472306053458114634320543810),(876,1098999269854716051),(890,1139536612759453748),(895,139104060407996),(897,46733271146546),(899,1112492474402766900),(906,1751936540138848260),(907,15101239429),(908,1769950938648330244),(909,1787965337157812228),(910,74357940935341591244529842),(911,1751958533056086060),(912,1823994134176776196),(913,1842008532686258180),(918,139103590695117),(920,68723839295520),(921,1098981675520647220),(923,102266460979345),(924,3350799),(925,37782843032104238372601916),(926,122060287959175),(927,14832607357),(930,139100570148916),(931,3350811),(932,125909249073204),(933,3318049),(936,1117016417478754424),(937,454899300049461268),(939,15369609380),(941,139103723774005),(943,477437642104381480),(944,1769972931565568044),(946,1783483730447679532),(947,14499618272979467206722),(948,1819512527466643500),(949,1842030525603495980),(952,1139544860908814515),(953,14905446628855839596585),(960,990910679572701236),(962,76472675126447617643716628),(964,563017030409134125),(967,3318085),(970,3252551),(973,14794766178158820032578),(974,14942340130748496445506),(975,14610298737421724516418),(976,14942268070955837972498),(977,14647120165776485146642),(984,76473561164703735578198178),(986,15052948535398095282194),(987,136903425425472),(993,37480611406061045989883948),(996,3318111),(997,80273342496875),(999,3252585),(1004,134155922612429),(1007,4058752127208774164559),(1020,6308765718),(1024,125909249400884),(1025,3984965149811403989012),(1031,1135037963283595461),(1037,1013422626436186257),(1039,95669055668379),(1041,56631627194409),(1047,9335065928322052685958),(1053,139101174472756),(1054,1130504672546816052),(1055,1842190506357235744),(1056,139103322087600),(1057,136905708019764),(1058,68726255427661),(1059,127008962355252),(1061,16980222145),(1066,56630687735849),(1078,1117012568181407864),(1079,60480052273193),(1082,2150190453584585924434242635489284),(1084,8523251542751781896337),(1085,309517049897745088701331423292),(1086,4027015194),(1089,1013430876934627488),(1096,139103590686896),(1108,468430992873914404),(1110,1108005919353659542),(1121,68723839246356),(1143,14647264289761727758386),(1147,136904567349432),(1149,1121517267924459716),(1152,46732801212438),(1154,8389378110),(1155,51682885672982),(1156,1134986279256858657),(1157,35738288988177),(1158,6308913214),(1159,15101288656),(1161,5704745013),(1162,8523395679381877866535),(1164,8254898198),(1165,8523395679381877170229),(1167,4161183766),(1171,292768063391268881),(1174,1067469668241670228),(1177,1134995625105686592),(1178,106115691282594),(1179,9187478468785342161058),(1182,1116981226327769152),(1183,1139534415481471191),(1184,136905708282069),(1186,7932847631706153353351),(1192,968383332164452484),(1197,8486529217774857560160),(1201,3557064724),(1202,68723839246377),(1203,139103590645948),(1204,139104663568468),(1205,56629211340841),(1207,262470492037476332793191841836),(1209,136904567431383),(1214,139102718173331),(1215,9335178530961013309619),(1216,15101255840),(1218,16980222140),(1219,1108004270019068039),(1220,118761551667347),(1224,53332488675393),(1226,6510305342),(1235,8389255239),(1238,1139546511787131068),(1240,138004212793406),(1241,4026966036),(1242,118761551667348),(1244,8389361724),(1246,4362469408),(1247,4362485798),(1248,68725651284021),(1249,563017030140936269),(1250,123709823819969),(1252,118761551667336),(1259,6308765734),(1263,136903760986196),(1264,4026966052),(1265,32040223973969267557703684),(1266,62871226962398830050476096),(1268,16980336855),(1270,4161183782),(1271,139100905914530),(1273,37782842955542493542031392),(1274,130300517498972),(1277,76473561164703736517083198),(1278,3800484171886811750438),(1279,103915527094324),(1281,401455),(1282,11207712818),(1284,563000536660975669),(1285,3557081110),(1286,53332622934081),(1288,136903559659584),(1289,134155788370125),(1293,1135037963283595468),(1294,16711868629),(1297,6510272582),(1299,83018832584736),(1301,106115221553314),(1304,8389492828),(1308,67626139820052),(1309,68725181521973),(1310,563003285440045109),(1311,459418844877094916),(1314,1135037963283333292),(1315,999903583431557270),(1317,103912238432348),(1319,16912310364),(1321,5704687652),(1323,57181517258799),(1325,136354073288824),(1331,1126021967399051474),(1332,139103590695076),(1336,46732801359908),(1337,1139536614974136484),(1344,5839167558),(1346,106115624304785),(1348,8389271631),(1349,2751725575),(1353,136905708183736),(1355,123709555343565),(1357,3557031941),(1358,990909028627644563),(1364,139104933036245),(1371,563017030140862524),(1373,113260906021007),(1376,136905708314849),(1378,53332153065504),(1389,127008694296791),(1390,1139544861982810300),(1391,106115557081250),(1392,1116971880478941217),(1393,8389378113),(1395,33551491928950896100589612),(1397,16711950520),(1404,563003284902903825),(1405,436895898266763281),(1409,164714279950016639465063052577125869699076),(1417,130857387729111),(1419,127001042673703),(1421,127008761372838),(1422,127008962699430),(1423,67076719501374),(1425,495453140528439334),(1427,8117414159882596286597),(1429,1071978770998018193),(1432,9335174021313602404500),(1433,1139516821281816738),(1434,1108012517295775942),(1435,8389509182),(1436,1040455223477338247),(1437,4575283464424686755886),(1439,16711868600),(1440,382843355748802580),(1444,218257487486980),(1446,1116968032187777040),(1449,1040440376714575934),(1451,14942340134597927993410),(1452,14610298741271156064322),(1460,135255434059942),(1461,34088216174613),(1462,9335178535360133562461),(1464,30226281806164425760096260),(1467,15101255815),(1469,507923),(1470,123709488226324),(1471,9150242661430939549736),(1472,53332421550112),(1473,1004420928095387712),(1474,47833453936662),(1476,37480611392548597437677612),(1478,544992182982221832),(1479,10805051408),(1480,106115355779234),(1481,292768064666263573),(1482,127008023158934),(1484,468430992672604201),(1489,563003285440167968),(1490,1117015317564457080),(1494,139102516682914),(1495,936845490254913669),(1496,1139516820946174112),(1499,7637821338010592051336),(1503,16912310332),(1505,8523395679381877997718),(1506,106115490054289),(1508,68723436593172),(1509,8389484636),(1513,68726054076475),(1515,108312969494662),(1518,1117010915222388856),(1523,1108004270019068111),(1524,972895730971844743),(1526,55528894308372),(1527,876638),(1530,118761216065669),(1534,15033098307),(1537,4362510358),(1538,468430989316923428),(1539,68916594074378699415814276),(1546,8523395679932774629508),(1548,8389509214),(1551,9261373532570748764310),(1553,127008962699303),(1555,936844940499099788),(1556,8389492796),(1559,11878801468),(1560,468430992672440327),(1562,123314344747336099095494722),(1568,46731995906053),(1569,436900846203306001),(1572,56629211316271),(1576,35736879530001),(1579,468429892825489444),(1580,20605184100368234123130393486312914948),(1581,1139531666433941652),(1582,468396903785209861),(1583,2150190453584585924434242635448324),(1587,56630687809577),(1589,56631627259945),(1590,499956188252192790),(1591,932349588282925222),(1594,55531511914501),(1595,563017030878896181),(1597,16711852216),(1598,123709555335328),(1601,463924094242054166),(1607,770107),(1608,139102986444973),(1609,7305658333200229924999),(1615,9076766467046702309459),(1622,58337681405932864185581713),(1623,454892702778163205),(1625,15839535280),(1628,123709958054048),(1629,52232909922324),(1630,129757808558254),(1631,712771),(1633,5704802357),(1635,15101255873),(1636,9003002018649834406021),(1637,9187469459386929922181),(1638,56628405936150),(1640,53330676203540),(1641,68726859505751),(1643,139102180974737),(1648,120960776315013),(1652,1013431976714698945),(1658,2150098845719558045365482201071620),(1659,14227628085),(1661,53881573187643),(1662,4362567728),(1663,1139547059529613432),(1664,8187830325),(1665,130857387704535),(1668,16980582615),(1669,95118494408840),(1670,544991084745760809),(1672,53329065574417),(1675,57181517406249),(1681,139104932790487),(1683,9076838537839242788999),(1684,136905574064343),(1688,6510272597),(1691,68725987008577),(1693,139102651064525),(1695,74357129229057803783684231),(1700,139103322153165),(1701,130857387614374),(1702,1013431976446263501),(1703,4362485782),(1706,923334691372802184),(1708,5839044627),(1710,4094124070),(1713,6308945982),(1717,1842018981268070406),(1723,5838635016),(1724,123709958095061),(1727,6308945939),(1728,5838782483),(1729,91880170278820815613009925),(1732,9076798001593970114583),(1733,563017029335531597),(1737,14757823148216879308818),(1739,5838979110),(1741,7382482966),(1743,262472003526792244406432153644),(1746,252559716987521837668862312452),(1749,2150158271677774314969489882955825),(1751,1139533859148005463),(1754,262474421489161483201370275844),(1755,68725987008559),(1757,6912647215),(1759,1067474069577007252),(1761,309517049787042102961597030453),(1763,1648378493358686257),(1764,5838979125),(1765,46732801130504),(1766,3726656680787848798228),(1768,68725987008574),(1774,15502860350),(1776,999903583431557262),(1777,6510272577),(1779,53330676531248),(1780,6308741158),(1781,5839044670),(1783,454896551270432809),(1786,15089914069593136472110),(1788,15973843089),(1789,468430990793515049),(1793,12818505781),(1794,2150190453584585937947240675246101),(1797,540389003854550648213962006995134970904580),(1798,222855202075917003446466691076),(1804,46730720731144),(1810,68726724976693),(1813,1819512527936544812),(1815,544755279439118145865087320196),(1817,11207688214),(1823,1139536064882180192),(1826,7121298999747663904928),(1827,52232909922372),(1830,56630687834153),(1832,68725315878991),(1834,2535563671855448907461402672087084),(1836,12684271669),(1837,46732801286149),(1838,1139536614907035810),(1842,12027628455864977121286),(1843,8188182593),(1844,1099008066954502340),(1845,901179),(1848,68010121106628711025999936),(1854,9224371956932157210771),(1855,562979093835259945),(1859,722987208043732520057752944644),(1863,14905446628856040955950),(1866,5839003701),(1870,17593662578695),(1874,418881500093194260),(1877,1139532215585603648),(1889,136351857418281),(1890,35736879546385),(1895,37480611406061045989883941),(1896,37480611406062145702838309),(1901,139104663568484),(1902,53332153114677),(1906,67102504206532578171371670),(1908,1648373545019531342),(1911,139103724937380),(1912,1139547607807819828),(1913,53329065590801),(1920,9335151509363719110844),(1921,477416199211614252),(1923,6107619350),(1940,869299194305044640),(1941,76473561092631299206955168),(1942,4095636590559383044100),(1949,8117540287063730061449),(1952,15502860353),(1955,459414994304696340),(1959,563003285440168001),(1965,3557154857),(1967,55529364168745),(1970,8486367012867900088361),(1977,118761216049287),(1978,544994385696464934),(1981,982956430162043181591093911573),(1985,9335016377178527531072),(1989,1108009217821393103),(2000,127008962699471),(2007,131400028921943),(2014,7382507542),(2019,1824004582758588422),(2049,136905708314840),(2052,999919526551486606),(2055,12953518242),(2061,1139544860909002940)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2676027 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfa0c8c3490321 0xb6417f433f81d6 0x38ac05483a285ff 0x128421c879d07e6) (w 0x2f2054c17d0156 0x2160c180850572 0x19da054c4a30151 0x44c64940bd84d2)) (q (w 0x1c620481f100e2 0x1cb215cc1fd12c5 0x2c9c18243bd8ba2 0xde413143c781ee) (w 0xb6438e4263887e 0xb5c267868a8793 0x4643a781bc85af 0x1bb208ccc5d06ba))) (q (q (w 0x33420dec6f104b2 0x2ac3908fc70206 0x91e12387648797 0x33420e8c3db03a1) (w 0x5f41678c490622 0x44e0898d3e8623 0x2a6c4d9834b0621 0x71c016431182fa)) (q (w 0x2c0078006879b 0x21c06c400b8026 0x282a007c7ff171e 0x79c79d40139692) (w 0x108c20e804f08c2 0xf5c29283ff172a 0x3b3c4d9404f8016 0x17405f40d992c6)))) (q (q (q (w 0xd7c05d405d8e62 0xb1c05dc1831aaa 0x79e259800c817f 0xd7e1638d550176) (w 0xf4e31b86331ccd 0xee61c783b90e25 0xd7c10c83291269 0xb0c4f48bb1067a)) (q (w 0x3c0453442198016 0xce619c87c28653 0x33d219ec3851869 0x3d6c1c481fb0682) (w 0x39fc6f7836c83f7 0xba476882ea86db 0xe1601489e285d7 0x198a1afc18306bd))) (q (q (w 0x19444fd43d58b26 0xfbe6578eda87c3 0x1c84239886d07c2 0x23d4747896f16ae) (w 0xd241c482cf1162 0xef45d243e186a2 0x32bc362852111d2 0x312447883ff2036)) (q (w 0x23d42a88c350e46 0xf521dec2cf1162 0xfbc39143d58712 0xf841ea8c35077a) (w 0x40c083834913d2 0x240438180930202 0x22c447a80eb02fa 0x15442a985591a12))))) (q (q (q (q (w 0x197c38943bd859e 0x1a8c4bf43d58b26 0xbb43a9838487c3 0x2ec40943859682) (w 0x37d41c243ef969a 0x15642a98c3512de 0xa741f743858126 0xa766f38a5b052e)) (q (w 0xe121f7c65d1a95 0x2fc409438587aa 0x2d2205fca5b169a 0x3ac1678901195e) (w 0xe16624838487ab 0x10941a484ab07b9 0x37c5bf89511366 0x149462d80970db2))) (q (q (w 0x23144b485510016 0x277c36443dd877a 0x1b0c1de89690a0e 0x4f409343bd87ba) (w 0x149469d8cc9174a 0xef40eb88fc87bb 0x3cc4c380fc87f7 0x332c26c852d0d86)) (q (w 0xe12202c4d909f2 0x231c07582cf0712 0x23cc47c88b5143a 0xef41fd81d7009a) (w 0xac7af88e8870b 0x321dec353118a 0x7e436843fb8b4a 0x742203c52d072e)))) (q (q (q (w 0x101c1de41d1886e 0xf8a1dec3850ab6 0x75421443e38b4e 0x2fb20eac9ef0f62) (w 0xac62d88e901be 0xef447e83850aa2 0x17443258234880f 0xf6c61381d4846b)) (q (w 0x16cc4368651010e 0x175462888130306 0x75600589e914b6 0x23a43ec8b350019) (w 0xffc36289e903aa 0x4bc03f41d581d6 0x21c13f83db02aa 0x27a40c1886d0ca2))) (q (q (w 0x31444f78813098a 0x1a4468185df0cd2 0x2c36280eb03aa 0x1f6456e800c80ff) (w 0x1fc47841d58c96 0xef447e8407118a 0x1d5a03fc551070a 0xcf20e8c3d903a2)) (q (w 0x192c0e8886d08e6 0x5f42a88c6b11d2 0x23d445889e914b6 0x23f420388c500fe) (w 0x23ca03fc385077a 0x1fc02683bd1a12 0x49402f89fc83a3 0x2cec401405f9882)))))) (q (q (q (q (q (w 0xd441a5805f0532 0x189c0d8817d05da 0x13e468488c680bf 0x23ea13fc55101be) (w 0x15443c288c70292 0x189c1de807f04fe 0x23ea0a4c1d1070a 0x231c475893707c6)) (q (w 0x1fc684800b0aa2 0x23da0a4c149077a 0x3424475839703f2 0x23e4075805e84ff) (w 0x156413f8d09116a 0xef403f81d10292 0x12ec54b405f870a 0x14ac07f8333001a))) (q (q (w 0x154450e88bb00ff 0x14b480140ff80be 0x342451d84fc8293 0x3207fc05f01fe) (w 0x154406b4087810e 0x17e07f805f11be 0x141c02f86e90395 0x1edc2a8840481ff)) (q (w 0x156c44a41d180be 0x74404c827f9112 0x3fe296805f01fe 0x403a0e8c27f1109) (w 0x3caa14cc00b063a 0x2c6488185126a 0x7840d58a70863b 0x1b0c0a44333859e)))) (q (q (q (w 0x6141c983b48293 0x1adc26c83dc867b 0x289c0ba43858016 0x1a946c4428b8516) (w 0x162432e8d031202 0xc721dec3ff0d8a 0x2c6488377051a 0x3fc4498551051b)) (q (w 0x34c0b8431d80be 0x614088812f153a 0x254428c40d38016 0x2c2928ce101a6) (w 0x13845bf89c887b3 0x33845ee83d9174a 0x154446283d98a4a 0x23f42ad805f1126))) (q (q (w 0x1b1469343db91be 0xf8e2928ce087bb 0x1c1ee813f11e1 0xac47484d907c6) (w 0x154402f855b118a 0x169c292828287bb 0x9944c342838b4a 0xa0c003852507ae)) (q (w 0xf6c26c83dd174a 0xc7447e855b118a 0x99607f855111be 0x1a9c5d2846905bd) (w 0x54434e86a30d2a 0x4bc09c80dd01a6 0x61413280f30222 0x136402f88930aa2))))) (q (q (q (q (w 0xc7447e855b118a 0x8a2069c0ff11be 0x224c2a885290982 0x34c03f80d300be) (w 0x1dc5db405f8aa2 0x26c0ba8bdd0106 0x148203bc2c3030a 0x1694027407f8222)) (q (w 0x49a041c203174a 0x4f404dca5b17ea 0x34ec1c28ba50ada 0x84c65e40d38016) (w 0xed443689350ca6 0x8940c289e9067a 0x376005884b06ee 0x3ce2c0856f0019))) (q (q (w 0x16042b7830b0135 0x26e00583d90a4a 0xc207fc28b18dd 0x702018c00b103e) (w 0x145c003412780f6 0xb9c0fb812717ba 0x23142c380ff0062 0x4cc4368077174a)) (q (w 0x6141128ba502e2 0x2d3404240778136 0x2e8c57c849f1026 0x2d5c2278077126a) (w 0xd244588a270b6e 0x23c46dd83570ed2 0x17c46f89b3069e 0x26c46288f511fa)))) (q (q (q (w 0x44477240778016 0x2742d28133010a 0x204c05f8b4d098a 0x89446f807702f6) (w 0x1de005818501ba 0x10846df803907d5 0x199c01882150cee 0x12ac5b480ff1f42)) (q (w 0xc61ff86c50b0e 0x349c55d82931a95 0xc400684df2012 0x1b140c28225075e) (w 0x24141de870e8063 0x289c04f40398dae 0x131403e8baf010a 0x2e9401c83810062))) (q (q (w 0x26cc1a48185044a 0xc600588c511fa 0x2163b48b570b6d 0x113c042838f0071) (w 0xd3c45888f50062 0x17c46f89b306ae 0x1fa018c8c511fa 0x131404e84df0b4a)) (q (w 0xc40bd8813017e 0x1dc362808307fe 0xc606e822511be 0xe61a783570ec9) (w 0x26c46240779692 0x159a018c03101d6 0x1ec1ef844507f2 0x34c47e407f84a2))))))) (q (q (q (q (q (q (w 0x1494449805f1382 0x2d2414e87648107 0x27a405f812500d2 0x26cc480809306a2) (w 0x5f445888f50712 0x231451e88fd01d6 0xc446f88930106 0x2f9c1288bdc8063)) (q (w 0x4fc47886c5172a 0xac474852509b2 0x160c1c240838062 0x20c02f89c111fa) (w 0x6147618bb08107 0xd1c12140938016 0x13c427a86ed0d12 0x1b5c02f809b81d6))) (q (q (w 0x3734449809311fa 0x24c47e814d06ae 0x3ac46f803100be 0x24e4498083118a) (w 0x26e0758a390135 0x132453881a90345 0x3ac02f84f10d12 0x3ac6e688e90c96)) (q (w 0x24c02f8a3d11fa 0xc446f8083118a 0x20e00582488063 0x28aa049c00b1269) (w 0x2c4ff40bf8016 0x3760058ade81a7 0x20ba07fc00b1665 0x2c22141278016)))) (q (q (q (w 0x4fe005833a8273 0xc2a0a8c00b1721 0x2c65641c18016 0x8a600587b0842b) (w 0x912121c00b1cb9 0x2c5d642458016 0x996005837a8493 0x3912141c00b1829)) (q (w 0x2c39b428b8016 0x53e005814e8527 0x118a14ec00b201d 0x2c1f442c38016) (w 0x596005816485bf 0x2ec20b1c00b02c5 0x2c37a42e78016 0xc7600589508617))) (q (q (w 0x4f2096c00b0259 0x2c04f413d8016 0x64e0058192813f 0xaea0f4c00b03d1) (w 0x2c0a142bb8016 0xc466388928017 0xd4c02f89b88287 0xc20a1c8fd0286)) (q (w 0xeaa018c143008a 0x14a449f88410382 0xadc04983b28287 0x317a05fc0bf030a) (w 0xade1678b7b093a 0x36ec1a783570109 0x295c10540859366 0x65409c41dd83ba))))) (q (q (q (q (w 0x348c4e084fc8273 0x33445d433b8a4e 0x4044568272819b 0x494480844f00c6) (w 0x2160758881010a 0x9cc5d780671159 0x1f416384c504ba 0x2140bb817b0ffe)) (q (w 0x1b0c02f802b110a 0x13444681b90a5a 0xc428381cb0132 0xd0c4c48b82810b) (w 0x2f9c1288067000e 0x14b436184d9130e 0xe2033c0310132 0x36ec07589b307aa))) (q (q (w 0x3c184842684a3 0x1ffc03e82c7098a 0x2204128817702f6 0x21403388851116) (w 0x13444681b90a5a 0xc428381cb0132 0x1b0c0fc8a92801f 0x175404d40678132)) (q (w 0x141c0e5814d06ae 0x2146e6888a810b 0x3c033888501d6 0x3e018809900be) (w 0x130416d818705a5 0x14b44b98d09091a 0x1a4c7c58549009a 0x2bac0fc86c31a52)))) (q (q (q (w 0xc404c800f1112 0x70403182b2801f 0x124428c812501fa 0x4042c488ad0e7a) (w 0x231c075811f0b6e 0x34240be852d0d86 0x332042ca1d1382 0x21427e833b1412)) (q (w 0x282445d409b9a12 0x3340fc8aea819b 0x26c04284fd00ce 0x264684805f001e) (w 0x2594479400f8062 0x17e34785048063 0x2912033c28918bd 0x234c1da83731f5e))) (q (q (w 0x3742042c8fd001e 0x23f4042809b8702 0x234c0158249030a 0x33344498225001e) (w 0x234c0858edd118a 0x42042c8f1001e 0xed2008c4c10a5e 0x4446282251cb2)) (q (w 0x333400788d31c06 0x23c404288df127a 0x3c469810b1126 0x59404d83b4810b) (w 0x26e0c288fd053a 0x372066c17b1d39 0x37626283630762 0x231401582250135)))))) (q (q (q (q (q (w 0x3c469875b1dba 0x26c761829c8137 0x64c15880928137 0x19ec109866910da) (w 0x243c14e8ec3044a 0x21404d88df0982 0xf1460c40859126 0x2060d880808137)) (q (w 0x3f667f85751af1 0x2140078e9511a5 0x3f46a480a0810b 0x1314163809c81fb) (w 0x9140498f28829b 0x24c04f41659922 0x5441d48a46813f 0x6c62ba8cfe8327))) (q (q (w 0x36d2004c00911a9 0x42c511804b0b16 0x6e62c88d7f059e 0x1ee03d8075000d) (w 0x706042800f1421 0x3c042800903ae 0x250434d82f0848b 0x1b5c12288c90a62)) (q (w 0x21400483530d62 0x91600788b90382 0x702128c02b1195 0x3c04280091476) (w 0x194c04941c1848a 0x9762c88c82848b 0x972139c2990109 0xec40fb42898216)))) (q (q (q (w 0xa2444641f7805a 0x13404c88890533 0x170a158c0850382 0x14c40c38577002a) (w 0x2141588273110a 0x9ce04c8084802b 0x132c107827f09e1 0x5413981c101d6)) (q (w 0x31f41ce85c8802b 0x2140c385350982 0x70474a801504e6 0x13404c8f64802b) (w 0x83e00a81c1010a 0x3c0188c7b0349 0x702018c085009a 0x150a0d2c20f1bc6))) (q (q (w 0x70627e8c7b15d6 0xc45758c6b0785 0x83c1cb81f9034a 0x22ea018c085002a) (w 0x7040188aeb1476 0x83c1cb81f9034a 0x3e00a8085001e 0x235a00ac03d000d)) (q (w 0x32018c02b1282 0x3dcc205408598fa 0x7cc7a341a5883a 0x8c40f58d5c8383) (w 0x1de438c835b0eb2 0x2ac113835d0206 0xcc400941f984a6 0xcc2009c0ab0eca))))) (q (q (q (q (w 0x2e4c174420f8682 0x4ac5a487408463 0xe3419a858d123e 0x9405586df191e) (w 0xb3c17480e113c2 0xdd4049812c804b 0x9ba095cbc506ca 0x169c089412d804a)) (q (w 0x9ce23888f284df 0x23e4733810d111d 0x221a13fc6370c66 0x40c0fd42b1821a) (w 0x2f2412341fb9806 0xace16e88c6848f 0x1f82158c2b111a9 0x3894115845b0ac2))) (q (q (w 0x15b40f38cd68457 0x62454281650126 0x7bc43c41658d6e 0x59409580ff074e) (w 0x221a07fc2250d96 0x1ad411a412b8492 0x364c2198ee882cb 0x14ec02d41e78f46)) (q (w 0x76c1c68c8f0c86 0x2d6405241db9c4a 0x334c46d40a58fd2 0xb1c4f241ef8c66) (w 0x26547068cfa846b 0x7a41d642d396f6 0x258c1938d5d0352 0xb6e16780d905d2)))) (q (q (q (w 0x381216ec34f0049 0x33d411842f1859e 0x5ac1c48d4f0682 0x5ae07080e7059e) (w 0x21d2147c28f0019 0x238219ac2cf1892 0x89c4d9433b9b5e 0xd0e167810b12c6)) (q (w 0x4d21a7cf831129 0x4d600781e11eea 0x94e4d9825312c5 0xb461a882d119f9) (w 0x33ea13ec5cd04f9 0x16bc0cf84f50f42 0x9c07387590eba 0xd046d281eb1536))) (q (q (w 0x942c68b7b13da 0x7e2013cc8f071a 0x26cc65782eb0682 0x27b20cfc2cf12c6) (w 0xac446441eb8496 0xac615988ba8497 0x4a21abc58318b5 0x7e2107c389041e)) (q (w 0x41c2a888e318ea 0xd24113828d04aa 0x92445f891314a6 0x926479888d059e) (w 0x9e0cf802701b1 0x222c46582191015 0x2a6c0db817702f6 0x3bbc01381e503f2)))))))) (q (q (q (q (q (q (q (w 0xb3c4b189b30352 0x221c07f848e833f 0x104091858318b6 0x1d940098b491416) (w 0x37c00781eb071a 0x9240cf80e101ce 0x113c28e83fc81ff 0x1aac080843903b2)) (q (w 0x24642c4859313da 0xe3c0f286d50dba 0x67c07f821b0772 0x10bc14640ff8492) (w 0x3fc44282250426 0x26d400640ff8492 0x9c06f85a70b4a 0x80c29285890772))) (q (q (w 0x92407f88d5118e 0x162448a89ec81ff 0xee41c783ff0202 0x294c01388d5044e) (w 0x3ac167819f1226 0x67e03e835e804f 0x9e124802701fd 0x3fe4468cc711b1)) (q (w 0x3fc1018d3b034d 0x222c08688d683cb 0x89c08381f9015a 0xac44898a5302ca) (w 0x59607f82cf03ca 0x5944708cc71129 0x2022013c0270496 0x87416388071972)))) (q (q (q (w 0x5e408b89630352 0x280c2c483a302ee 0x7641a5820f0772 0x4a460183210462) (w 0x3c36382cf0712 0x9e013875f072e 0x282c6e5804b0cc9 0x1484460810105ae)) (q (w 0x132438685890406 0xb3c1ff86c50d16 0x18cc31a88ed119e 0x9e01386370466) (w 0x1fc4be81390019 0x5964f48d3b0a4a 0x282c0ec8b1d028d 0x27a4109800c828f))) (q (q (w 0x79644282251096 0x169c2d2804f0019 0x16245a9404f8406 0xe24094891b03b2) (w 0x7ae4f4819e8253 0x2ac01341f98482 0x1c03d8b38804f 0x722107c7170472)) (q (w 0x42c28889330b12 0x9cc0e0833b016a 0x84e74a800f0a0e 0x9e00780270476) (w 0x37c0758357117d 0x8c647982530433 0x3ac094804f03c9 0x9c11883ff04a6))))) (q (q (q (q (w 0x3ac02788c683cb 0x9c11881e504a6 0x22e4168812a83cb 0x1d6c013825301d6) (w 0x9e00781e504e6 0x794013821311a9 0x22341a48254804f 0x238c0d781fb05d2)) (q (w 0x23b410c8bed12c6 0x3bba0d7c0ab059e 0xd1c0fd41e58352 0x37ba0fdc0ab059e) (w 0x51c5f78c8f0f86 0x80c69d81010b12 0x51e7ad82cf172a 0x40c6478c9f16e1))) (q (q (w 0x22f411387c30202 0x150417481e511ca 0xffc3628bed12c6 0x51c16783471eb6) (w 0x22140c282e683cb 0x3b0c0f280eb0407 0x6bc0a3800f0d8e 0xffc0944147804e)) (q (w 0x4a601381af028e 0x3ac0fd83570405 0x1b1c761825301be 0x4a4013822d001e) (w 0x1ad47d081d48253 0x6ac61188ea828f 0x231c0758a5317da 0x23cc47c88b5009e)))) (q (q (q (w 0x4aa094c0270252 0x29cc049412b8eb6 0x201c19385d1042a 0xd2476781a91196) (w 0x244c5298bed1a22 0x92c09588b901d6 0x7ec7ad8ec3110e 0x1d6c46780270d8e)) (q (w 0x4ae007812904e6 0x288c1a38f2d006d 0x35fc167810f0216 0x4a446a80270b22) (w 0xae46bb40378256 0x32087c10b1416 0x15dc1a4888306c6 0x37c070827b0006))) (q (q (w 0xd1c1c68933021e 0x23e41678dc91eb6 0x3c46a833b0a5e 0x4ac0138037016a) (w 0x4ac46a8e950252 0xbac16940038252 0x2ac16789b301b2 0xbc41728024804f)) (q (w 0xa8c0da81b7004e 0x2ac31285cd1862 0x9600782cf02e6 0xcf41da82451979) (w 0x9e1128377030a 0xc8444280eb05b5 0x17f4013800f0d8e 0xc167817302ca)))))) (q (q (q (q (q (w 0x18941868b22806f 0x9540bb88e51202 0x8941c08349076a 0x2304447870f1226) (w 0x3c01b86370c66 0x2ea01bc1650006 0x7ac3ff40bb93d2 0x221c2fe802681b3)) (q (w 0x3c1b58003006e 0x18a468b8134804f 0x9e0018027001e 0xcd201bc6290269) (w 0x300c16883a10696 0x2a6c05583d30712 0x9e013800302fa 0x2ac1a8834b05e1))) (q (q (w 0xbc2094c2cf1892 0xe844f0824d0706 0x5f41888129074a 0x4a61678c490156) (w 0x146408880970015 0x14940d3813d0e7a 0x2b446b40979a76 0x50c3e282e10e32)) (q (w 0x323c0f48cbb0b32 0x41c081865f064e 0x6a411383391d9e 0x294c12981730692) (w 0x3ac28382cf1226 0x29c2056c0970562 0x18607580611d0e 0x1e3c08d80c901d9)))) (q (q (q (w 0x1843a787550e2a 0x9fc46d406181d6 0x30415940ad815a 0x326244824b0086) (w 0x25c0568cc30561 0x3c01b800f0192 0x19fc3ef40378156 0xf4c73382f70e26)) (q (w 0x96c46b40ad8712 0x11404b88ba8193 0x1e543e34045804e 0x183423d860f0b32) (w 0x1c3c389867f0dba 0x243204bc6610716 0x1f2427984cd0b32 0x2b43b480290cbe))) (q (q (w 0xe241688a53056e 0x1274075809707a6 0xdc28380450053 0x22e2022c003004e) (w 0x12240078e950316 0xa204bc037001e 0x11424480970086 0xc0138037001e)) (q (w 0x25e14f88ba808b 0x50c076c2af0485 0x17f404b8549117a 0x3c0228625004e) (w 0xfc030411b8006 0x3ac08f8125003e 0x2df415e85c8803f 0x5dc0fc85290982))))) (q (q (q (q (w 0xdc08d80eb003e 0x3c0228625004e 0x3b4448403f8006 0x189401f848904be) (w 0xc013800f008a 0x226c2a48896807f 0x3c06d8cc3113e 0xfc4b58036808b)) (q (w 0x9e0018027008a 0x23e4015802511d5 0x9c46385070006 0x9447c8128804b) (w 0xd0a012c0270006 0x23540f9802711f2 0x23e40948027004a 0x1a01bc003004e))) (q (q (w 0x215401b403f975e 0xc013802511aa 0x18c03e8052804b 0x6a44f681d9005a) (w 0xb3c529817305d6 0x23e4012800301d6 0x4a40138895044a 0xde001802711f2)) (q (w 0xdc45a88f90665 0x960138003004a 0x3a54470822f1129 0x231c470854911aa) (w 0x2d201bc027004a 0x238444a84e5198e 0x20542d080a2808b 0xa4312801f02f2)))) (q (q (q (w 0x5a447088b5008a 0xccc00784e5016a 0x22d40018025006e 0xfa001c02711f2) (w 0x7e0c482c904da 0x96476804f119d 0x91c5a480411415 0x26cc01c8bc90026)) (q (w 0x32bc0f388ee804f 0x8dc3f380270002 0xe545e480390ec2 0x1b5c10d89b3059e) (w 0x2ac27280250053 0xcfc46040378006 0x66c01440458c62 0xdc02283950156))) (q (q (w 0x16940b840298006 0x2c0cf812f0222 0x149458d807f101a 0x1f406e819e8017) (w 0x172c0058887100e 0x48c0bb81e70d16 0xe0450581d90082 0xd0408380cd0fce)) (q (w 0x1d8411b8765007a 0xb3c07080250026 0x1b5c10d82dd0196 0xa406f80eb01ce) (w 0x79c345400b8006 0x282c0ec86210b96 0x1b141ff81070fce 0x4c3b082370eca))))))) (q (q (q (q (q (q (w 0x2c02288bf1172 0xb3c06582dd0436 0x39c07580030dae 0x2b12005c02901c2) (w 0x162c889a7000a 0xc0eb81c10015 0x4e03d802c8017 0x32bc618806f048d)) (q (w 0x5cc05586250b9a 0x9600780cb059e 0x202c00fc4c5003d 0x7da00bc88b002e) (w 0x89403e826d098a 0x5c0158885100a 0x5dc0bd819b004a 0x258c393816f0352))) (q (q (w 0x17f4178871f0eca 0x32c16781730156 0x1cf43e5402585ba 0xd242c48ce1153a) (w 0x11429281850aa2 0xe1c5e58bbf17de 0xc3748025119e 0xe1c09440258016)) (q (w 0x2c0018025072e 0x16444e181b8804b 0xa62d586d703de 0x2e001800b004a) (w 0x1b5c012c21b004d 0x12a41414027872a 0xf61178886806f 0xe5436b8a9b0049)))) (q (q (q (w 0x4a012c0030156 0x5c40ba812f1576 0x14e07f88cc8027 0x18646481bb110d) (w 0x2bc24184851831 0x79c1308dc31512 0x1db43458181054e 0x8c3f7819d0e96)) (q (w 0x1c7c11b8001003a 0x32bc3b587690eca 0x26cc4b1821b004e 0xe5436b80ab059e) (w 0x2c00180251792 0x7666388848003 0x2364464804f1175 0x14a40fa80368047))) (q (q (w 0x962a48adb07fe 0x17c155814b0019 0x15dc297827b1106 0x14c0128022804f) (w 0x3c00586c700c2 0xbea000c00101d6 0x32bc1238b4900c6 0x222402b822511ae)) (q (w 0x6a45e48765059e 0x72012c00f12c6 0x5cc012401d8a92 0x2ac1ca801d059e) (w 0x282c03d8360804b 0x89400981010222 0x162405383bb1112 0x30640bb81810702))))) (q (q (q (q (w 0x197c3a5816f00b6 0x15442ab855f08e6 0x39543b487650352 0xb3c0b9896304c2) (w 0x2ac0128bc9072a 0x4e00786c700c2 0x9f41e081db05e1 0x7444f80970192)) (q (w 0x17f400980eb00c2 0xc00786c70002 0x61c01340018016 0x190c1f883628027) (w 0x15c36688d7001a 0x5dc0e4844f11b2 0x16240ec80410246 0x28fc50583311b3e))) (q (q (w 0x32c1c6838f0276 0x141c65f8dc90216 0x39c07580df001e 0x400580031e8e) (w 0xe340258066803b 0x42c0ff8dbb0196 0x1b5c1678cbf1b92 0x60018001003a)) (q (w 0x764478cc7119d 0x7402180111181 0x444788db031a 0xfda000c00b001e) (w 0x1344783850b0212 0x4a008c4330b2a 0x3a54000401381be 0x3c00980d0804b)))) (q (q (q (w 0x4e001800101d6 0x324011862502d5 0x4c46d889f1192 0x4005800f01d6) (w 0x230c000400b804a 0x942000c00b0006 0x14bc2a4800f04ae 0x15240018001007a)) (q (w 0xbb420a80808017 0x3ac1b7855f072a 0x4e00780d106a6 0x4c4428cc71171) (w 0x967bd80388047 0x6aa013c0e5110d 0x7401bc24703fa 0xe5472d821b14a6))) (q (q (w 0x1b5c01180eb1986 0xc000800b0026 0x3d6c01b8a528017 0x4e07583951cb6) (w 0xd1c10680771ebd 0xb74012401d859e 0x5c46b8d11025a 0x3d6c36b8d01003a)) (q (w 0x18ac47240178196 0x3c015801709d2 0x340401b8962802f 0xd1c0658f5b0dae) (w 0x259400b401d859e 0x236c00988ba8047 0x3dec00e401399ee 0x4c16e80450eca)))))) (q (q (q (q (q (w 0x8c67b8f5b0196 0x2e001800b0002 0x3c686802b1145 0x32c1c682048027) (w 0x4c6e4810f1eb6 0x2f2c2a889c48027 0x21ea009c013070e 0x45c3448f071ca2)) (q (w 0x3a00ec4b106da 0x3e00985070442 0x8ac22d85610039 0xd4c4dc8c77082a) (w 0x3c00540138dae 0x42007c0030002 0x270c05283c50f2a 0x334c2c88029000a))) (q (q (w 0x22ea002c6d71b6e 0x3ac0028013002e 0x3c5fe81ef021e 0x600080030016) (w 0x19b2001c71b0535 0xb1473e4005850e 0x21041a48c2e8017 0x15fc442400f8092)) (q (w 0x4e00083c88023 0x401d40178106 0x8e18b81c2803b 0xe7c58f805d1bcd) (w 0x1b5c055838902fa 0x8e0008022804b 0x42c055825d02bd 0xc4c06f83028053)))) (q (q (q (w 0x87403181d91aee 0x71c21f822502fe 0xde00083170216 0x36046ac82671cc9) (w 0x2ac3ca871b09a6 0x11541f240398216 0x16ac0f780288077 0x26e413a8c28807b)) (q (w 0x153409c80f28083 0x11600084d9052a 0x421f8b6d0165 0x12e0c88a308093) (w 0x3012027c001016e 0x12c55b40538c52 0x200435382628097 0x4040d040578002))) (q (q (w 0x15442db8589023e 0x2c4182870101be 0x1a6434f86a70d4a 0x231c4968a6905c6) (w 0x10fc2ea88b901a2 0x40e3817d0056 0x16ec1f98c3480bb 0x19ec1e6849f00c6)) (q (w 0x3574197865d03b2 0x945c4832d1cd6 0xe8414b8a03049e 0x5f41c489bd07a6) (w 0x12202ec00100ba 0x192c534837d0d3e 0x172024c001038e 0xdf437f405d8156))))) (q (q (q (q (w 0x24b4463800100bf 0x18601585d501a2 0x19741f68b2b0021 0x22fc314886f1bf6) (w 0x15442db85891f42 0x1741cb88b900c2 0x46015817d1bc6 0x1f6433480170019)) (q (w 0x4421740179626 0xac06888c700c2 0x7841978dc68023 0x1dcc138832d1cd6) (w 0xe241e989bd0742 0x31041e587ed02fa 0x1740be80111516 0x360c1f940119bc6))) (q (q (w 0x2d5c61a871b0eea 0xcb4647832f16b2 0x93c2ad85591712 0x1dd4154405d8002) (w 0x164c1a280a91f8e 0x41c02e85b70b76 0xe845bd8a03049e 0xf4c4de8b81018a)) (q (w 0xe6a02ec17d0712 0x5fc0288001028a 0x71c18b8225043a 0x15c71740618002) (w 0x34445a480df0032 0x1d5c00f88051de6 0x40c281450056 0x172c3148b988033)))) (q (q (q (w 0x2443ec8a13117e 0x73c68880df02b2 0x7c00c8805039a 0x1d9c3cf879307ea) (w 0x230421f832f1516 0x6140a286d700c2 0x401588b90a9a 0x5ec00f88048033)) (q (w 0x15742aa854d0032 0xac45c8885118e 0x259a00cc0010aa2 0x22142a880191076) (w 0xea00cc0010056 0xcbc2db85bb0b1a 0x20142a6801e8077 0x28c412c803b02f6))) (q (q (w 0xac2ea86d71372 0x418540578002 0xa400c805680c3 0x221403088c70276) (w 0x24a00cc02b1182 0x6141d785471002 0x225418b8225028a 0xa60248001038e)) (q (w 0x2ac00880190ab6 0x436b804a80af 0x640e380570052 0xa600080ab0022) (w 0x2d2462c8b591885 0x12e5458ef31a22 0x12c02bc01f1029 0x23e42ac85531882))))))))) (q (q (q (q (q (q (q (q (w 0x7c484404b8ab6 0x2d42a6804b00cf 0x156c01585ab03a2 0x11b44b3404b8002) (w 0x4400c85510096 0x12e00080290156 0x5ec32e8df90ffd 0x3c0c320803b166e)) (q (w 0x1b5c55b81bd1462 0x6452785d5112a 0x128c02b406f8002 0x164c1a28d6b0872) (w 0x2e042db85bb1516 0x293c05a854d00ce 0xa4025806f0032 0x4055802b0022))) (q (q (w 0x13d43448b6a80af 0x2c7c1f284591b16 0x28c4781803b132a 0x15c36b8ab7037a) (w 0x4400c85d5149e 0xee000804b0156 0xf8400381131d55 0xc0438381cf0d52)) (q (w 0x164c1a280df05fa 0x10fc2db85bb0b12 0x15e000854d111e 0x73c02982970401) (w 0x1314059888d0352 0x42a6864b028e 0x11b402b817b0ffe 0x646988887043e)))) (q (q (q (w 0x12c01480ab0022 0xc2c000803b0c96 0x1a008c0010076 0x40a28733097e) (w 0x89410e817f00a2 0x421f81c7062e 0xa600080588033 0xca201dc199000d)) (q (w 0x156c47e864b06fa 0xac462843f0aa2 0x2ca025c001038e 0xd24028c00113ea) (w 0x436b81c71372 0x12c01588c500a7 0x29a435281a28097 0x5a447e88d30c96))) (q (q (w 0xac46281c70096 0x192c02f404b8002 0x23142a8855b11fa 0x27ca02bc0010056) (w 0x1660be89b906aa 0xac46288f500ae 0xa4a02bc0110096 0x242c409809d0112)) (q (w 0x192c56e8a5b0712 0x1d14000837d087e 0xe5c10f805711fa 0x15e00080110096) (w 0x15442ad896711f9 0x10e202fc02b118a 0x204c57c8b59107e 0x164c469854d003e))))) (q (q (q (q (w 0x23d42db8b810b22 0x7c57040678002 0x34c4469854d00ce 0x224c0a2805f0096) (w 0x401588c511fa 0x184055801100ae 0x4600880571126 0x1c39e819507f5)) (q (w 0x421f8a130e92 0x5246f180088097 0x15e04c802b110a 0x73c1b885a514cd) (w 0x1a944c38be7000e 0x15442a6804b0d3e 0x185c456405f8002 0x2f9c00381cf06e2))) (q (q (w 0x402586a5130e 0x7841c4854d00cf 0x3424296831b11e6 0x240e586c311ee) (w 0x4026805702d2 0xd9c17f40578022 0xbc1bf406f8002 0xaec0bf800701ee)) (q (w 0x10fc2a6806f03d2 0xea017c001038e 0x1a9c3528987020a 0x15344dc804b0692) (w 0x22e44ef86c300be 0x4015843f1a6e 0x14a01dc02b110a 0x14e04c803b0ab6)))) (q (q (q (w 0x14c2ad8bcb00b1 0xc12029c0990076 0x1c0e780f71496 0x12c35386a5130e) (w 0x436b843f0a9a 0xec361852d0ab6 0xa24443403b8132 0x134029888d0076)) (q (w 0x4602b80110132 0xee0398079000d 0xc1a025c00106f1 0x418040538002) (w 0x166000830480af 0xefa02fc00105f9 0x407d40738002 0x1e600082f280ef))) (q (q (w 0xd6203ec00105e9 0x4209407f8002 0x226000841e8103 0x10fa04bc0010869) (w 0x416c40a38002 0x29e0008368814b 0x20ea054c001039d 0x41be40af8002)) (q (w 0x2ce00084748163 0x153205bc00101a5 0x409f40c98002 0x34e0008b888197) (w 0xe6206dc0010289 0x420640dd8002 0x39e00086b281c3 0x1af2075c0010d71)))))) (q (q (q (q (q (w 0x477840ed8002 0x3ee000870681e7 0x1d2207fc0010e65 0x413241058002) (w 0x43e00087808213 0x8fa088c0011e05 0x441e41138002 0x49600084468237)) (q (w 0x211a094c0011085 0x414a412b8002 0x3c600080f0825b 0x3da09ac0010721) (w 0x41db40f78002 0x4f6000832a8273 0x71a09fc0010635 0x418b41438002))) (q (q (w 0x51e00081c4828b 0x6fa0a4c0010855 0x401a415f8002 0x59600081e2806b) (w 0x4520b5c0010575 0x41e341158002 0x466000811882df 0x85a000c0010799)) (q (w 0x269c1cf868905aa 0x37ec1c489bf04ee 0x5c631486d703c2 0x44c0b9c6690105) (w 0xd541f341138256 0x1cec4828b37069a 0xac02488ba82eb 0xb2c75284f08093)))) (q (q (q (w 0xc5423d86890232 0x18a46fd89bf1bd2 0x17541c4804903c2 0x4445d88db0156) (w 0x18444440498056 0x1b4a024c0110092 0x1204027855f0aae 0x5c45718e670286)) (q (w 0x22ec46d80ab0baa 0x141c02488e10dae 0x102030c0110056 0x155c02d838d0222) (w 0xa840d480510abe 0x1b45c6820903ba 0x36c064801f1012 0x18a446d80ab0baa))) (q (q (w 0x184444801903c2 0x141c02488e10dae 0x66008802b1176 0x1a2416a81190521) (w 0x2222020c30f062a 0xdc36b86011cce 0x2d406a808b1502 0x22ec00c85431192)) (q (w 0x3200cc02b0022 0x1b8c009870108ca 0x1b147348113014e 0x2384464864b1f42) (w 0x4445d80a302d2 0x5a009c5d10056 0x3e8409585d10146 0x4400c88d90d8a))))) (q (q (q (q (w 0x5bc00a8038802f 0x1544166806b0292 0x11c3cf803701b6 0x22240c2838f024a) (w 0x39446ee83191e0e 0x23240858f410996 0x236400986d7002e 0x2ac05185d50032)) (q (w 0x4446d802b1176 0x5609f802e8027 0x78429680c900cd 0xe2402688d9002a) (w 0x4436181291112 0x56008801311be 0x7a41c48e330439 0x28c0a1813f00de))) (q (q (w 0x13446c8e4d0216 0x5446486550022 0x4e008801311be 0x5636e853b0e21) (w 0x2cdc3198411009d 0x44055802b01a2 0x4e404140178712 0xbe07b80068033)) (q (w 0x4c01bc1871301 0xac0b38140808f 0x18a413b80408093 0x1b5c1cf863303c2) (w 0xe2459b8ae30902 0x100c00580068083 0x2e30f89b10d9a 0x1a2408b8d8b0595)))) (q (q (q (w 0x764027c9bf062a 0x10419b87d90016 0x5c054814313e6 0x10c00880a30baa) (w 0x2ac319865d0276 0x12042c486d7073e 0x12405a8b3715c6 0x11c009802b0712)) (q (w 0xac07580b48017 0x4e40f48000802f 0x47c09180df00c6 0x42c0a180a303b2) (w 0x2d3416380008083 0x76402081791026 0x81c46983891b2e 0x600980470016))) (q (q (w 0xe241e88c671171 0x1a5c34d814a8083 0x38cc366862102da 0x319c47885d10fb2) (w 0x234c0858a8107da 0x402083890146 0x4c023800b0056 0x4c02380170186)) (q (w 0x2e0a2829c8003 0x18cc02d4017910a 0x8840134041966e 0x243c73840278056) (w 0x2b0434c8a13030e 0x28c25284c10a6a 0x15400340498056 0x284039809f1bc2))))))) (q (q (q (q (q (q (w 0x1a7c0828a130122 0x2a140a882bf026a 0x14605180db076a 0x26449e829d029e) (w 0x442fe8049004e 0x1260098001008e 0x186446804d0949 0x4ac49e809300a1)) (q (w 0xac030809911e2 0x11c0088049004e 0x26a000c0130002 0x462af85570da6) (w 0x4e0c3890f0109 0x21f43a380c71a9d 0x25bc21c82d5069a 0xae27e88fc804f))) (q (q (w 0x234a023c1031c31 0x2a5c00940498802 0x32401d80ba8027 0x14940224051898a) (w 0x843cd404581ce 0x364c3b687390e46 0x5f406e84d70f6a 0x17343af40218002)) (q (w 0x323c197802119f6 0x41c12780d30dbe 0xe845bd8a03132a 0x344010cde7018a) (w 0x22f446088c50712 0x5f406e80ab008a 0x9401040618002 0x18446588cf0712)))) (q (q (q (w 0x405580dd02fa 0x221c02288848043 0x11445d40218042 0x8601088c9004b) (w 0x310a030c0e103a5 0x37402e40638b26 0x19e00080ab00bb 0x1b4c0d483cf1151)) (q (w 0x33ec0ec84cd005a 0x1ae2e68d5d191e 0x34c5818e5518e9 0x2dec056865f00d6) (w 0xe2417783a107a6 0x1ae4de8a03052e 0x357473581d907dd 0x23640ba80d300e7))) (q (q (w 0x280c064807b00d6 0xf4c4de83a105de 0x1ae000838911ae 0x3554685865b0cf9) (w 0x324163803b098a 0x1ac0bb824103f2 0x401080670156 0x202402888e080d7)) (q (w 0xbbc14b82a513e6 0x1ba028c389137a 0x18600080a500c2 0xb2c07481170129) (w 0x1e2459b88450902 0x22447086d715c6 0xec404180b700c2 0x32401d84c51a16))))) (q (q (q (q (w 0x87c02881770482 0xe2446b80ab00d6 0x401083d300ce 0x2cdc240842c80a3) (w 0x34c4eb87c91f8e 0x41c03983310ed2 0xe840628a03049e 0x1ae1e98389137a)) (q (w 0xb1c2628071007d 0x1ac0bb82410192 0x1444ad86250c56 0x8403388d70156) (w 0xc74603403f8002 0x2e9416140518002 0x23434e86a900cf 0x3240ac805102de))) (q (q (w 0x25140f6845e80d7 0xfac098815b03d2 0x1c028842102ae 0x4064807b063a) (w 0xf84328806680df 0x2f0a033c69d0d52 0xc74028806f02ba 0x1ac02c8211028e)) (q (w 0x1ae52d80c900f6 0xb413581ed0451 0x194438086e303d2 0x1c028842107d6) (w 0x2c403e80f7063a 0x1aa028c00100f6 0x296c02880b100ce 0x88a028c0c913d2)))) (q (q (q (w 0x194411482af03da 0xc74003842107d6 0x19c02880e102ca 0x1ec52d87f90202) (w 0x154427280c913d2 0x156c47e80b10166 0x1a5c60f406b8002 0x10841f586510e02)) (q (w 0x19c02880e1063a 0x296c064807b0162 0x162028c00113d2 0x2f740a380f70ee2) (w 0x2c4035858900a2 0x15442ad88fd0166 0x36ac1d1406789ca 0x26e41a68f4f0946))) (q (q (w 0xe240be899511fa 0x5344098a0d0b26 0x2ac47a80670192 0x16141f5406b91be) (w 0x2f7418e80510842 0x296c04480c900f6 0xb2028c00113d2 0x1640f482cd140a)) (q (w 0x1440a380f70272 0x162403580890162 0x19c064807b141a 0x18ba016c8df09ca) (w 0x2d643e7870f15ce 0xd541a68f4f0946 0xe244ca86d71372 0x3740164051941a)))))) (q (q (q (q (q (w 0x4010803f11be 0xfe0cf87fe805b 0xfcc03280691c15 0x5ec0318c350f3e) (w 0x15642a989e9007e 0x2224272855b03a2 0x8d43ff4063911e 0x16dc2da817b093e)) (q (w 0x4f438d40659112 0x21140de811116b2 0x19e63a86d71372 0x2d645a480cd0e35) (w 0x22544f4803f15f6 0x31d414280e300ce 0x1ec03180651116 0x444788890192))) (q (q (w 0x19c0888b7a807f 0x19e36b89b9037a 0x5ec03380d91129 0x1ec0318065007e) (w 0x223c44480c91116 0xb444480dd0002 0xb600080210156 0x84464889b00b9)) (q (w 0x86000802d110e 0x36c0c28093075d 0x29404182ad005b 0x8c06d815f00ae) (w 0x8e04b814500ee 0x2fa01fc1450645 0x1a02bc0af028a 0x8f40af805302d6)))) (q (q (q (w 0x8940a280c9005a 0x37402ec02100a7 0xfa012c0250002 0xba01fc07503e2) (w 0x406e402f81e2 0x3954411801080c7 0x23c0b986768023 0x4cc134800d096e)) (q (w 0xb7c0a981590262 0xa032c00101b6 0xc34104820b0366 0x19406f85410242) (w 0x7c404806d008e 0x446d889f11ae 0x4423980ef11b2 0x155c020838d071e))) (q (q (w 0x614422862b0aa2 0x235c44f88db11c2 0x2f4c03f40038002 0x391c5a485d70efa) (w 0x241402d80950a7e 0x31d437681bd0222 0xc42286d71372 0x236c47083970192)) (q (w 0x403188d7113e 0x45413780068007 0x24c06586970d42 0x324014828b0726) (w 0x212c076800d030a 0x1740108003015e 0x3740054003804a 0x401080031192))))) (q (q (q (q (w 0x237c06e80528007 0x4010800311a6 0xf04311896e8007 0x4609f8b3e801b) (w 0x1cfc096401f8006 0x204367869b01f6 0x2409f853300ee 0x12546aa83088043)) (q (w 0x201c0c182c7098a 0x3fc006807b00a2 0x164c1a4834d06aa 0x156c4ca89051372) (w 0x1341c480211172 0x233c44d813f0102 0x1b1c02488cb0012 0x7c44380010006))) (q (q (w 0xc00888c88013 0x2600180990012 0x46000800d81ba 0x7e4048241124d) (w 0x342c0178bd70031 0xec5f483b1084e 0x324040852d098a 0x22241c4801f0306)) (q (w 0x26400480030022 0x3446440038006 0xd3a001c0010006 0x260b485071bc6) (w 0x22006cde31125 0x26001800d007a 0x137408784190a05 0x88c03a807b01f2)))) (q (q (q (w 0x2252006c109055e 0x241c44240119bc6 0xc2c8810b1a6e 0x2aa41a489ac8033) (w 0x264400885150aa2 0x4600480030102 0x2400880f31129 0x4469b80028023)) (q (w 0x4402682988023 0xa008c0090006 0x6444a401f9bc6 0x24008801f01e6) (w 0x15c01a88fc8013 0x23ca008c0030a0e 0x23c200cc8fd01aa 0x42c00c80c104ba))) (q (q (w 0x442c8810b0a22 0xa008c0030012 0x2d2008c011007a 0x5a4462850706d6) (w 0x17a008c0110006 0x36c017802d02be 0x66112803f028a 0x264001803d0021)) (q (w 0x97c47540098012 0x74a008c00111d2 0x74470401f8066 0x31b407a401d8012) (w 0x42c1c48fbd170a 0x2444488d70043 0x74012c0010006 0xc08580b88053)))))))) (q (q (q (q (q (w 0x8c014402d8712 0x6b462b81bc8047 0xce31587650f3e 0x42c545801b0071) (w 0x12ac33380bc8037 0x154416f806502b2 0x1ba406d8077024a 0x6c0bb8001072e)) (q (w 0x39ac1c785970066 0x227c2e28ddd0a22 0x3c1c01486d711b6 0x236446b810b003a) (w 0x4004800301aa 0x26400488df0046 0x18ac00c401b8052 0x235c045802512b6))) (q (q (w 0xc00d88bb02d2 0x222200cc0010012 0x13446c8099005a 0x5a436b801911be) (w 0xc004801b1176 0x16ac71f80d68007 0x446580030002 0x2cc2004c00111d6)) (q (w 0x1a5c34d86fd00f2 0xa0463d85750062 0x22400485070022 0x400185ab11d6) (w 0x5841fc86748013 0x3246a683bb000e 0x2ddc2608529030e 0x114001831f0002)))) (q (q (q (w 0xe8a003c0011196 0x16ac5018279009e 0x2b8c24083890006 0x18f2008c6d71cce) (w 0x165c13c860b05aa 0x399c1cf83151a9e 0xe240858ae31bd6 0x2600480070dae)) (q (w 0xc02180cf1179 0x222a003c001000e 0x1c47480090132 0xdc00140078002) (w 0x2f4c19281de8013 0x133400a85cd01d2 0x211401381750596 0x120400185ab0022))) (q (q (w 0x2ac59b8633120a 0x1c5bd86d7073e 0xd3431e40158712 0xe7c0208433023a) (w 0x2cdc31988450022 0xe2400380030b56 0xa3a008c6d70156 0x15f40768019830e)) (q (w 0x2446a8003001e 0x5406788b8801f 0x83a00ac8870006 0x4445c80970a5e) (w 0x54312862b119a 0x221c00780070006 0x8bc072400f8012 0x3e0048003001e))))) (q (q (q (q (w 0x62008c0f9024d 0x15f405880ed130a 0x14d42608012802b 0xc004800f11a6) (w 0x182c7a082728013 0xe246cd83151bd6 0x22007c5070216 0xa003c0070042)) (q (w 0x1c0074013819e 0x4c00b40078012 0x240018043000e 0x3e07e8cfe800f) (w 0x2e1418a8b17166d 0x63c004401791e2 0x5e1c4810b002e 0x24283800f11fa))) (q (q (w 0x1c0a288930006 0x440f6800c8033 0x2cc0d88cff0212 0x141c00185ab0056) (w 0x240038019002e 0x340058892801b 0x5405a4007800e 0x2428380030026)) (q (w 0x10c009813a8017 0x3600485070006 0x206c0e9811b1cf9 0x3c40a4812f0096) (w 0x1d440c38197013a 0x4dc04340118002 0x2dc098806102aa 0x4415a82930582)))) (q (q (q (w 0x162432e8b2b0ea2 0x2b8c1f68e671026 0x231454084c11d8a 0x23f436b8187019e) (w 0xc1cb821f001e 0x3408580070a0e 0x8bc449400f8012 0x46001800d001e)) (q (w 0x319c47886671435 0x162467482f90ea2 0x43400380091ac6 0x1304006800f1126) (w 0x16200ac0010006 0x378200bc001003e 0x241c2c4819300aa 0x2940988017005e))) (q (q (w 0x58c1da8151057e 0x5e06d818d053a 0x1c00b83810029 0xc00788930216) (w 0x240068011118a 0x203c0028cb2800f 0x123421d81a508ce 0x14d4260800b0dd2)) (w 0x1c02680090a0e 0x80130006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h15 h27 h28 h44 h58 h59 h63 h64 h76 h78 h79 h91 h100 h116 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2676027 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3904,(R u1 Z5 1),(R u1 Z5 1)⟩,Z995,(R u100 Z1800 100),Z2600⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4065,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1156 85),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨Z512,Z1337,Z2167,Z3209⟩,⟨(R (R Z801 u14 14) u15 15),Z1553,(R u78 Z2373 78),Z3603⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3988,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1039 u116 116),(R (R u100 Z1867 100) u116 116),(R Z2644 u116 116)⟩,⟨⟨(R u79 Z344 79),Z4086,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1194,Z2020,(R u121 Z2940 121)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1443 u76 76) u91 91),Z2222,Z3325⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2415 79),Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1065 85),(R u101 Z1892 101),Z2753⟩,⟨⟨(R u1 Z408 1),Z4118,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u120 Z1224 120),(R u120 (R u100 Z2054 100) 120),(R u121 Z3027 121)⟩,⟨(R u78 Z705 78),(R u85 Z1488 85),(R u37 Z2290 37),Z3445⟩,⟨Z921,(R u37 (R u1 Z1677 1) 37),Z2483,Z3747⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,(R u85 Z1107 85),(R u101 Z1933 101),(R u63 Z2824 63)⟩,⟨⟨(R u12 Z462 12),Z4139,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1288,(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨(R u79 Z763 79),Z1527,(R Z2351 u14 14),Z3517⟩,⟨(R u27 Z945 27),(R u100 Z1754 100),Z2560,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3909,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1013 u28 28) u148 148),Z1811,Z2610⟩,⟨⟨Z289,Z4070,Z289,Z289⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨(R u12 Z521 12),(R u27 Z1353 27),Z2188,(R u63 Z3227 63)⟩,⟨(R u79 Z811 79),(R u63 (R u27 Z1560 27) 63),Z2382,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3992,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1045 21),(R u37 Z1873 37),Z2656⟩,⟨⟨Z372,Z4090,Z372,Z372⟩,(R Z1205 u56 56),(R u100 Z2042 100),(R u121 Z2944 121)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u21 Z1449 21),(R u100 Z2254 100),Z3353⟩,⟨Z883,Z1637,(R Z2429 u127 127),Z3690⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4012,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1898 101),(R Z2777 u56 56)⟩,⟨⟨(R u1 Z421 1),Z4124,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u120 Z1228 120),Z2064,(R (R Z3099 u116 116) u128 128)⟩,⟨(R u78 Z715 78),Z1500,(R u101 Z2310 101),Z3470⟩,⟨Z925,(R u101 (R u65 Z1703 65) 101),(R Z2487 u128 128),Z3755⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4035,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1112 85),(R u101 Z1938 101),(R u120 Z2839 120)⟩,⟨⟨(R u12 Z474 12),Z4145,(R u12 Z474 12),(R u12 Z474 12)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2124,Z3158⟩,⟨(R u79 Z769 79),Z1533,Z2358,Z3524⟩,⟨(R u27 Z956 27),Z1758,(R (R Z2566 u58 58) u178 178),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3913,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1017,(R u100 Z1849 100),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z296 u69 69),Z4074,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R u121 Z2932 121)⟩,⟨(R u79 Z551 79),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z818 78),(R u79 Z1582 79),(R u63 Z2388 63),Z3641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3998,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1050 21),(R u37 Z1878 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z392,Z4097,Z392,Z392⟩,Z1216,Z2046,(R u121 Z2975 121)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u21 Z1461 21),Z2261,Z3375⟩,⟨Z898,(R Z1654 u128 128),Z2444,Z3696⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4019,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),(R u37 Z1906 37),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R (R Z3103 u116 116) u128 128)⟩,⟨(R u78 Z719 78),Z1511,Z2329,Z3491⟩,⟨Z930,Z1732,(R u121 Z2516 121),Z3773⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,(R u21 Z1131 21),Z1957,(R u120 Z2901 120)⟩,⟨⟨(R u78 Z491 78),Z4151,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1325,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z773 79),Z1539,(R u78 Z2365 78),Z3547⟩,⟨Z972,Z1783,(R Z2588 u116 116),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3982,Z35,Z35⟩,Z1029,(R u100 Z1859 100),Z2639⟩,⟨⟨(R u79 Z334 79),Z4082,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1187,(R u101 Z1999 101),(R u121 Z2936 121)⟩,⟨(R u12 Z567 12),Z1433,Z2218,Z3319⟩,⟨(R u21 (R u1 Z836 1) 21),Z1608,(R Z2404 u15 15),Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4002,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z403,Z4114,Z403,Z403⟩,Z1220,(R u100 Z2050 100),(R u121 Z2979 121)⟩,⟨(R u79 Z656 79),(R u85 Z1478 85),Z2276,Z3390⟩,⟨Z904,(R Z1658 u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4024,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1085 21),(R u37 Z1911 37),Z2797⟩,⟨⟨(R u65 Z449 65),Z4134,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),(R u121 Z2093 121),(R u57 Z3111 57)⟩,⟨(R u78 Z723 78),(R Z1521 u14 14),Z2340,Z3500⟩,⟨Z936,(R u100 Z1750 100),Z2548,Z3800⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4044,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u21 Z1142 21),(R u37 Z1961 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u78 Z503 78),Z4158,(R u78 Z503 78),(R u78 Z503 78)⟩,Z1332,Z2161,(R Z3205 u128 128)⟩,⟨(R u12 Z794 12),(R u78 Z1543 78),Z2369,Z3598⟩,⟨Z989,(R u100 Z1796 100),Z2592,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3905,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1001,(R u100 Z1801 100),Z2601⟩,⟨⟨(R u78 Z284 78),Z4066,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1157 85),(R u37 Z1973 37),(R u57 Z2925 57)⟩,⟨(R u27 (R u12 Z515 12) 27),Z1338,Z2168,(R Z3210 u128 128)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u27 Z1554 27),(R u78 Z2374 78),Z3604⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3989,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1040 u116 116),(R (R u100 Z1868 100) u116 116),(R Z2645 u116 116)⟩,⟨⟨(R u79 Z346 79),Z4087,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1196,Z2026,(R u121 Z2941 121)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R Z1444 u76 76) u91 91),Z2250,Z3327⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u79 Z2417 79),Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4007,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R u101 Z1894 101),Z2770⟩,⟨⟨(R u1 Z411 1),Z4119,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,(R u100 Z2055 100),(R u121 Z3028 121)⟩,⟨(R u78 Z706 78),(R u85 Z1490 85),(R u37 Z2291 37),Z3446⟩,⟨Z922,(R u37 (R u1 Z1678 1) 37),(R Z2484 u128 128),Z3749⟩⟩,⟨⟨⟨Z141,Z4029,Z141,Z141⟩,(R u85 Z1108 85),(R u101 Z1934 101),(R u63 Z2826 63)⟩,⟨⟨(R u12 Z463 12),Z4141,(R u12 Z463 12),(R u12 Z463 12)⟩,Z1293,(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨(R u79 Z764 79),(R u78 Z1529 78),(R Z2353 u14 14),Z3519⟩,⟨Z946,Z1755,(R (R Z2562 u58 58) u178 178),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1014 u28 28) u148 148),Z1817,Z2613⟩,⟨⟨(R u78 Z290 78),Z4071,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u27 (R u12 Z522 12) 27),(R u27 Z1355 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u63 Z3231 63)⟩,⟨(R u79 Z812 79),(R u63 Z1562 63),Z2383,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3995,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1046 21),(R u37 Z1874 37),Z2662⟩,⟨⟨(R Z374 u136 136),Z4091,(R Z374 u136 136),(R Z374 u136 136)⟩,(R Z1206 u56 56),(R u120 (R u100 Z2043 100) 120),(R u121 Z2945 121)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u21 Z1452 21),Z2255,Z3357⟩,⟨Z894,Z1643,Z2435,Z3691⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4013,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,(R u101 Z1901 101),(R u120 Z2790 120)⟩,⟨⟨(R Z429 u137 137),Z4125,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1229,(R u57 Z2067 57),(R (R Z3100 u116 116) u128 128)⟩,⟨(R u78 Z716 78),Z1501,(R u101 Z2311 101),Z3473⟩,⟨Z926,(R u101 (R u65 Z1704 65) 101),Z2488,Z3756⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4036,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1128,(R u101 Z1939 101),(R u120 Z2842 120)⟩,⟨⟨(R u12 Z475 12),Z4146,(R u12 Z475 12),(R u12 Z475 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2126,Z3178⟩,⟨(R u79 Z770 79),(R u78 Z1536 78),(R u78 Z2359 78),Z3525⟩,⟨Z959,Z1763,(R (R Z2567 u58 58) u178 178),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1020,(R u100 Z1853 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4076,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R u121 Z2933 121)⟩,⟨(R u79 Z556 79),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2196 u59 59) u171 171),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z819 78),(R u79 Z1587 79),(R u63 Z2390 63),Z3644⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3999,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1052 21),(R u37 Z1879 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z396,Z4098,Z396,Z396⟩,(R u120 Z1217 120),(R u120 Z2047 120),(R u121 Z2976 121)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u21 Z1462 21),(R u100 Z2263 100),Z3376⟩,⟨Z899,(R Z1655 u128 128),Z2450,Z3697⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4020,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R u37 Z1907 37),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z441 65),Z4130,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R (R Z3104 u116 116) u128 128)⟩,⟨(R u78 Z720 78),Z1513,Z2330,Z3493⟩,⟨Z932,(R Z1734 u36 36),Z2537,Z3774⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4041,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1133 21),Z1958,(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u78 Z492 78),Z4152,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1326,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z774 79),(R u78 Z1540 78),Z2366,Z3548⟩,⟨Z981,Z1785,(R Z2589 u116 116),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3983,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1032,(R u100 Z1862 100),(R Z2641 u116 116)⟩,⟨⟨(R u79 Z335 79),Z4083,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1188,(R u101 Z2000 101),(R u121 Z2937 121)⟩,⟨(R u12 Z570 12),Z1435,Z2219,Z3321⟩,⟨(R u21 (R u1 Z842 1) 21),Z1609,Z2409,Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4003,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z404,Z4115,Z404,Z404⟩,(R u120 Z1221 120),(R u120 Z2051 120),(R u121 Z2980 121)⟩,⟨(R u79 Z660 79),(R u85 Z1482 85),(R u37 Z2278 37),Z3412⟩,⟨Z906,Z1659,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4025,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u37 Z1913 37),Z2804⟩,⟨⟨(R u65 Z450 65),Z4135,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),(R u121 Z2096 121),(R u57 Z3112 57)⟩,⟨(R u79 Z752 79),(R Z1524 u14 14),Z2341,Z3501⟩,⟨(R u27 Z941 27),(R u100 Z1751 100),Z2551,Z3810⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4045,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1143 21),(R u37 Z1969 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u78 Z504 78),Z4159,(R u78 Z504 78),(R u78 Z504 78)⟩,Z1334,Z2164,(R Z3206 u128 128)⟩,⟨(R u12 Z795 12),Z1544,(R u78 Z2370 78),Z3599⟩,⟨Z990,(R u100 Z1797 100),(R Z2593 u116 116),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3907,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1010 u28 28) u148 148),Z1808,Z2604⟩,⟨⟨(R u78 Z287 78),Z4068,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1158 85),(R u37 Z1974 37),(R u57 Z2926 57)⟩,⟨(R u12 Z516 12),Z1339,Z2169,(R u63 Z3225 63)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u63 Z1557 63),(R u78 Z2375 78),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1041 u116 116),(R (R u100 Z1869 100) u116 116),Z2649⟩,⟨⟨(R Z349 u69 69),Z4088,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1199,(R (R Z2032 u36 36) u56 56),(R u121 Z2942 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R Z1445 u76 76) u91 91),(R u100 Z2251 100),Z3328⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2421 79),Z3670⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4008,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1068 85),(R u101 Z1895 101),Z2771⟩,⟨⟨(R u1 Z415 1),Z4121,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 Z1226 120),(R u120 (R u100 Z2056 100) 120),(R u121 Z3039 121)⟩,⟨(R u78 Z709 78),(R u85 Z1493 85),(R Z2299 u173 173),Z3447⟩,⟨Z923,(R u101 (R u65 Z1692 65) 101),(R Z2485 u128 128),Z3752⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4031,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R Z2829 u56 56)⟩,⟨⟨Z469,Z4142,Z469,Z469⟩,Z1305,Z2117,(R u121 Z3150 121)⟩,⟨(R u79 Z767 79),Z1530,(R Z2354 u14 14),Z3521⟩,⟨(R u27 Z953 27),Z1756,(R (R Z2563 u58 58) u178 178),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1845 100),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u78 Z291 78),Z4072,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R u121 Z2930 121)⟩,⟨(R u27 Z528 27),(R u27 Z1358 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z813 79),(R u63 (R u27 Z1566 27) 63),(R u63 Z2385 63),Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3996,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1048 21),(R u37 Z1875 37),(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R Z375 u136 136),Z4092,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1213,(R u100 Z2044 100),(R u121 Z2973 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u21 Z1456 21),(R u100 Z2257 100),Z3359⟩,⟨Z896,Z1644,Z2437,Z3692⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4014,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),(R u101 (R Z1904 u69 69) 101),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,(R u57 Z2070 57),(R Z3101 u128 128)⟩,⟨(R u78 Z717 78),Z1504,(R u101 Z2317 101),Z3475⟩,⟨Z927,Z1712,(R u57 Z2490 57),Z3767⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4037,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1129,(R u101 Z1940 101),(R Z2858 u127 127)⟩,⟨⟨Z479,Z4148,Z479,Z479⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2135,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z771 79),Z1537,Z2361,Z3545⟩,⟨Z968,Z1765,Z2574,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u100 Z1855 100),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u79 Z331 79),Z4077,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1180,(R u101 Z1997 101),(R u121 Z2934 121)⟩,⟨(R (R Z562 u76 76) u91 91),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2197,Z3317⟩,⟨Z823,(R (R Z1601 u91 91) u127 127),(R u63 Z2394 63),Z3645⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4000,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1057 21),(R u37 Z1882 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z400,Z4099,Z400,Z400⟩,(R u120 Z1218 120),(R u100 Z2048 100),(R u121 Z2977 121)⟩,⟨(R u78 Z651 78),(R Z1470 u157 157),(R u100 Z2266 100),Z3384⟩,⟨Z901,(R Z1656 u128 128),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3701⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4021,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1083 21),(R u37 Z1908 37),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z443 65),Z4131,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1248 27) 57),(R u57 Z2083 57),Z3105⟩,⟨(R u78 Z721 78),Z1515,Z2332,Z3495⟩,⟨Z933,(R Z1735 u36 36),Z2541,Z3794⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4042,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1140 21),(R u37 Z1959 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z495,Z4156,Z495,Z495⟩,Z1328,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3192⟩,⟨(R u79 Z775 79),Z1541,Z2367,Z3550⟩,⟨(R Z983 u91 91),(R Z1787 u36 36),(R Z2590 u116 116),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3984,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1037 u116 116),(R (R u100 Z1865 100) u116 116),(R Z2642 u116 116)⟩,⟨⟨Z336,Z4084,Z336,Z336⟩,Z1190,Z2009,(R u121 Z2938 121)⟩,⟨(R u12 Z576 12),Z1438,Z2220,Z3322⟩,⟨(R u21 (R u1 Z847 1) 21),Z1614,(R u79 Z2412 79),Z3663⟩⟩,⟨⟨⟨Z88,Z4004,Z88,Z88⟩,(R u85 Z1062 85),(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z405,Z4116,Z405,Z405⟩,Z1222,Z2052,(R u121 Z2981 121)⟩,⟨(R u78 Z701 78),(R u85 Z1484 85),(R u37 Z2281 37),Z3415⟩,⟨Z908,(R u37 (R u1 Z1666 1) 37),Z2465,Z3742⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u37 Z1914 37),Z2806⟩,⟨⟨Z455,Z4136,Z455,Z455⟩,(R u121 Z1280 121),(R u121 Z2100 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u79 Z754 79),(R Z1525 u14 14),Z2343,Z3505⟩,⟨Z943,(R u100 Z1752 100),Z2553,Z3811⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4047,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z505,Z4165,Z505,Z505⟩,Z1335,Z2165,(R Z3207 u128 128)⟩,⟨(R u12 Z796 12),(R u78 Z1545 78),(R u78 Z2371 78),Z3601⟩,⟨Z992,(R u100 Z1798 100),Z2594,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1011 u28 28) u148 148),Z1809,Z2607⟩,⟨⟨(R u78 Z288 78),Z4069,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1159 85),(R Z1983 u167 167),(R u57 Z2927 57)⟩,⟨(R u27 (R u12 Z520 12) 27),Z1340,Z2170,(R u63 Z3226 63)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u27 Z1558 27),Z2376,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3991,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1044 21),(R (R u100 Z1870 100) u116 116),Z2651⟩,⟨⟨Z353,Z4089,Z353,Z353⟩,(R Z1204 u56 56),(R (R Z2034 u36 36) u56 56),(R u121 Z2943 121)⟩,⟨Z618,Z1447,Z2252,Z3351⟩,⟨(R u85 (R u65 Z875 65) 85),Z1633,(R u79 Z2426 79),Z3689⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4011,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1069 85),(R u101 Z1896 101),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z417 1),Z4122,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u120 Z1227 120),(R u120 Z2057 120),Z3052⟩,⟨(R u78 Z714 78),Z1496,(R u101 Z2304 101),Z3449⟩,⟨Z924,(R u101 (R u65 Z1698 65) 101),(R Z2486 u128 128),Z3753⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4032,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1111 85),(R u101 Z1937 101),(R u120 Z2838 120)⟩,⟨⟨(R u12 Z473 12),Z4143,(R u12 Z473 12),(R u12 Z473 12)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2122,(R Z3155 u127 127)⟩,⟨(R u79 Z768 79),(R u78 Z1532 78),Z2356,Z3522⟩,⟨(R u27 Z954 27),Z1757,(R (R Z2565 u58 58) u178 178),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3912,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1016,(R u100 Z1846 100),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u78 Z293 78),Z4073,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1169 85),(R u101 Z1988 101),(R u121 Z2931 121)⟩,⟨(R u27 Z532 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z817 78),(R u63 (R u27 Z1571 27) 63),Z2387,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3997,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1049 21),(R u37 Z1876 37),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨(R Z376 u136 136),Z4093,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u120 Z1215 120),(R u120 Z2045 120),(R u121 Z2974 121)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u21 Z1458 21),(R u100 Z2260 100),Z3372⟩,⟨Z897,Z1653,Z2439,Z3694⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4017,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),Z1905,(R u120 Z2792 120)⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u57 Z2074 57),(R Z3102 u116 116)⟩,⟨(R u78 Z718 78),Z1507,Z2325,Z3488⟩,⟨Z929,Z1729,Z2511,Z3769⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4039,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1130 21),(R u101 Z1941 101),(R u120 Z2888 120)⟩,⟨⟨(R Z484 u14 14),Z4149,(R Z484 u14 14),(R Z484 u14 14)⟩,Z1322,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z772 79),(R u78 Z1538 78),(R u78 Z2362 78),Z3546⟩,⟨Z969,Z1782,Z2586,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3981,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1026,(R u100 Z1857 100),Z2636⟩,⟨⟨Z332,Z4081,Z332,Z332⟩,Z1182,(R u101 Z1998 101),(R u121 Z2935 121)⟩,⟨(R u12 Z566 12),Z1431,Z2217,Z3318⟩,⟨Z830,Z1606,(R u63 Z2399 63),Z3649⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4001,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1885 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,Z1219,(R u120 (R u100 Z2049 100) 120),(R u121 Z2978 121)⟩,⟨(R u78 Z654 78),(R u85 Z1475 85),(R Z2272 u76 76),Z3385⟩,⟨Z903,(R Z1657 u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3703⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4023,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1084 21),(R u37 Z1910 37),Z2796⟩,⟨⟨(R u65 Z446 65),Z4133,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2086,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u78 Z722 78),Z1518,Z2335,Z3496⟩,⟨Z934,(R u100 Z1749 100),Z2547,Z3795⟩⟩,⟨⟨⟨Z179,Z4043,Z179,Z179⟩,(R u21 Z1141 21),(R u37 Z1960 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u78 Z502 78),Z4157,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1331,Z2154,Z3204⟩,⟨Z777,(R u78 Z1542 78),(R u78 Z2368 78),Z3551⟩,⟨(R Z988 u91 91),(R Z1788 u36 36),(R Z2591 u116 116),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3987,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1038 u116 116),(R u100 Z1866 100),(R Z2643 u116 116)⟩,⟨⟨(R u79 Z343 79),Z4085,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1193,Z2011,(R u121 Z2939 121)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R Z1441 u76 76) u91 91),Z2221,Z3323⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2413,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4005,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1064 85),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z406,Z4117,Z406,Z406⟩,(R u120 Z1223 120),(R u120 Z2053 120),(R u121 Z2982 121)⟩,⟨(R u78 Z702 78),(R u85 Z1487 85),(R u37 Z2287 37),Z3417⟩,⟨Z920,(R u37 (R u1 Z1672 1) 37),(R Z2482 u128 128),Z3746⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4027,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1106 85),(R u101 Z1932 101),(R u63 Z2823 63)⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,(R Z1282 u91 91),(R u121 Z2102 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u79 Z755 79),(R Z1526 u14 14),Z2346,Z3506⟩,⟨(R u27 Z944 27),(R u100 Z1753 100),Z2557,Z3813⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4048,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1154 u151 151),(R u37 Z1971 37),(R u57 Z2923 57)⟩,⟨(R Z509 u76 76),Z1336,Z2166,(R Z3208 u128 128)⟩,⟨Z797,(R u78 Z1546 78),Z2372,Z3602⟩,⟨Z993,(R u100 Z1799 100),Z2598,Z3903⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
