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
private def s2752633 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703092) (lf 57349) (lf 57349)) (lf 792726454291169416) (lf 5302181903) (lf 1941681)) (node (node (lf 11342520453) (lf 138553901154406) (lf 11342520453) (lf 11342520453)) (lf 97318390276241) (lf 51682885648406) (lf 68727732019261)) (node (lf 188435) (lf 68723570810925) (lf 53332690001999) (lf 3244331)) (node (lf 1466531) (lf 15503909063) (lf 495453140528414758) (lf 3309935))) (node (node (node (lf 873787397950718084) (lf 15033983072) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 1712335) (lf 2056439)) (node (lf 13892706439) (lf 33538661720085) (lf 16711885015) (lf 69827176415294)) (node (lf 2147663880) (lf 8523341883) (lf 140202699612375) (lf 3260741)) (node (lf 125906229469349) (lf 972891882010476680) (lf 66527500754985) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 123159530176596) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 5839167571) (lf 16980549845)) (node (lf 1812111379) (lf 9002839869819446395028) (lf 14967070875) (lf 3195139)) (node (lf 990895282853200020) (lf 581699) (lf 15101305041) (lf 3244369)) (node (lf 6912598055) (lf 1679555) (lf 68726792429613) (lf 14228414548))) (node (node (node (lf 11208417415) (lf 125359358771296) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 51132995510293) (lf 2056315)) (node (lf 5704425491) (lf 8254890043) (lf 14832853205) (lf 3178773)) (node (lf 1318945) (lf 14295801989) (lf 486444291670442020) (lf 3318163)) (node (lf 26940786647049) (lf 14027432133) (lf 13503516619794991923246) (lf 17046683683)))) (node (node (node (node (lf 286727) (lf 125356405981236) (lf 286727) (lf 286727)) (lf 385069) (lf 14966989007) (lf 1007715)) (node (node (lf 9731940485) (lf 16912449643) (lf 9731940485) (lf 9731940485)) (lf 797232803100295312) (lf 122610110882003) (lf 68727664902204)) (node (lf 712727) (lf 16980091067) (lf 69825364418639) (lf 3178801)) (node (lf 55528357437477) (lf 118211393151111) (lf 495452590436827174) (lf 3219847))) (node (node (node (lf 4630585349) (lf 15436636262) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 14027448465) (lf 2056419)) (node (lf 44533509398537) (lf 32988905898004) (lf 16711950553) (lf 17114833145)) (node (lf 155037179789339) (lf 139650796044462) (lf 14967038159) (lf 3211591)) (node (lf 125906229436549) (lf 118761216049288) (lf 1621361843598311464) (lf 136349106503696))) (node (node (node (lf 2617319431) (lf 15772319828) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 5839151123) (lf 16443416757)) (node (lf 3422740499) (lf 3422871575) (lf 68725987057755) (lf 3293443)) (node (lf 10805797015) (lf 1630403) (lf 106993846205060452603936802) (lf 3162451)) (node (lf 127005338443943) (lf 1925327) (lf 15906676941) (lf 15033720928))) (node (node (node (lf 1122313) (lf 136354475212896) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 50583239688212) (lf 8523833435)) (node (lf 5704687637) (lf 4501284810151336230938) (lf 15101305045) (lf 3293467)) (node (lf 6509830161) (lf 125907840311429) (lf 1099008066820260004) (lf 3211625)) (node (lf 468400752277372936) (lf 15906480325) (lf 16040911023) (lf 13087604776)))) (node (node (node (node (lf 1204357) (lf 136351522422836) (lf 1204357) (lf 1204357)) (lf 876591) (lf 13893165199) (lf 811059)) (node (node (lf 13758472325) (lf 138555109113976) (lf 13758472325) (lf 13758472325)) (lf 3557187603) (lf 9076798002144061571222) (lf 16980598973)) (node (lf 14429642887) (lf 16980091053) (lf 12913288357382577635406) (lf 3195197)) (node (lf 55528894341157) (lf 14564253893) (lf 1108016365720846534) (lf 10939924496))) (node (node (node (lf 4630814725) (lf 1925315) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 15101206733) (lf 1859763)) (node (lf 2951695242168969035784) (lf 103916265447589) (lf 6241869907) (lf 2089185)) (node (lf 14698111123) (lf 4094042145) (lf 1843297) (lf 3162443)) (node (lf 8412526040113556504708) (lf 876621) (lf 876643) (lf 11275624488))) (node (node (node (lf 2617434119) (lf 123159664394326) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 14295916691) (lf 17114783975)) (node (lf 10403094675) (lf 3355754518) (lf 68725987057741) (lf 3227913)) (node (lf 12819062935) (lf 55531042086981) (lf 59930162520133) (lf 3277149)) (node (lf 1035920284480454790) (lf 1679437) (lf 15906480301) (lf 15436374118))) (node (node (node (lf 2751537157) (lf 15301697636) (lf 2751537157) (lf 2751537157)) (lf 3288703017) (lf 8117540287063797563540) (lf 16980599003)) (node (lf 14295408787) (lf 9224227824150620029082) (lf 139103053717709) (lf 3309861)) (node (lf 15100813457) (lf 56630687948871) (lf 1099008066820014244) (lf 3195245)) (node (lf 92919941079177) (lf 15906480269) (lf 140203773452495) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 14228676692) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 53331750412305) (lf 2056437)) (node (lf 96216999387271) (lf 12148170899) (lf 123709622509781) (lf 69827243532351)) (node (lf 2214780937) (lf 8523341883) (lf 140202833862871) (lf 3350935)) (node (lf 88255274414894044026257412) (lf 14027366537) (lf 1108016365720617126) (lf 13087408144))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 15101206673) (lf 16712114405)) (node (lf 7674638256168252850312) (lf 134702322458773) (lf 4501428942933745877018) (lf 2040033)) (node (lf 10805747853) (lf 4161142816) (lf 53332622934096) (lf 3293515)) (node (lf 2751782919) (lf 745539) (lf 1925347) (lf 1597475))) (node (node (node (lf 11208302727) (lf 15772336214) (lf 11208302727) (lf 11208302727)) (lf 4058562945784431820814) (lf 1744981) (lf 16712130745)) (node (lf 12013756563) (lf 16644513972) (lf 123709890978005) (lf 3244301)) (node (lf 999903581619568790) (lf 14295867589) (lf 59930162274341) (lf 3211615)) (node (lf 22542605918217) (lf 6241755205) (lf 1957999) (lf 16643981347))) (node (node (node (lf 9731907719) (lf 139653278580836) (lf 9731907719) (lf 9731907719)) (lf 11215841098488869093392) (lf 9003002018649834291348) (lf 16846119099)) (node (lf 14295670933) (lf 68723570860085) (lf 9298167940976811344076) (lf 3309863)) (node (lf 417827) (lf 12027736546106338197510) (lf 61029808365639) (lf 3162479)) (node (lf 97318121808009) (lf 6376005711) (lf 1958125) (lf 136350717116456))))) (node (node (node (node (node (lf 155653) (lf 116560312827956) (lf 155653) (lf 155653)) (lf 828755251310133384) (lf 7449862223) (lf 15906513073)) (node (node (lf 11342585993) (lf 139653412798566) (lf 11342585993) (lf 11342585993)) (lf 11879686313) (lf 47834259308566) (lf 68727731888189)) (node (lf 5838659603) (lf 11658900734477227950124) (lf 69825498701911) (lf 3260715)) (node (lf 1859747) (lf 14430036103) (lf 4058752127208773959718) (lf 3342703))) (node (node (node (lf 1089541) (lf 15301640259) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 14027448465) (lf 2023651)) (node (lf 13892968591) (lf 32988906012708) (lf 15101272277) (lf 69826371108926)) (node (lf 2147647496) (lf 8523341871) (lf 14967070935) (lf 3293509)) (node (lf 125905424130181) (lf 114362498449544) (lf 66527500738601) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 125358553464916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 6107603027) (lf 16980549813)) (node (lf 3422724115) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 3227907)) (node (lf 990895282853200012) (lf 680003) (lf 8302034753247350751392) (lf 3260753)) (node (lf 6912532487) (lf 1794253) (lf 13429720636300764741676) (lf 14362001443))) (node (node (node (lf 13355901063) (lf 126458870415456) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 50583239802948) (lf 8523849851)) (node (lf 46732801122323) (lf 4228341811) (lf 16980353243) (lf 3195157)) (node (lf 270353) (lf 15369543813) (lf 486445941139210276) (lf 3342687)) (node (lf 216195324652584968) (lf 14832771277) (lf 13503584176538449985582) (lf 17046986878)))) (node (node (node (node (lf 548883) (lf 126455917625396) (lf 548883) (lf 548883)) (lf 483373) (lf 16040730831) (lf 1007699)) (node (node (lf 11611021453) (lf 16913358972) (lf 11611021453) (lf 11611021453)) (lf 1466419) (lf 119311441748167) (lf 68727664771132)) (node (lf 5838659603) (lf 12685058221) (lf 12913153249393756520526) (lf 3211569)) (node (lf 29139809902597) (lf 127008023044231) (lf 131407143526599) (lf 3277179))) (node (node (node (lf 1409392645) (lf 876611) (lf 1409392645) (lf 1409392645)) (lf 3288703013) (lf 15101206733) (lf 2056403)) (node (lf 1771031555610981269512) (lf 101716973740197) (lf 1117015867454570708) (lf 2089213)) (node (lf 1269907) (lf 4228358193) (lf 17114587351) (lf 3227975)) (node (lf 6641602578041397330052) (lf 647245) (lf 1925227) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 136353669906516) (lf 4764803079) (lf 4764803079)) (lf 4228259887) (lf 102157552558725185994768402) (lf 17114800375)) (node (lf 5570224147) (lf 4228177943) (lf 68725718605909) (lf 3326211)) (node (lf 10805797007) (lf 1728707) (lf 15504023779) (lf 3277139)) (node (lf 127004935774343) (lf 1794243) (lf 15906676909) (lf 15301640227))) (node (node (node (lf 1140924423) (lf 138553498501216) (lf 1140924423) (lf 1140924423)) (lf 3288719401) (lf 121510330785989) (lf 8523833403)) (node (lf 46732801122309) (lf 12819325083) (lf 139103322218701) (lf 3326235)) (node (lf 1319057) (lf 125908377182341) (lf 1062975421309026468) (lf 3228009)) (node (lf 468400752277356552) (lf 13758931085) (lf 17114718415) (lf 116559507521576)))) (node (node (node (node (lf 1335429) (lf 138550545711156) (lf 1335429) (lf 1335429)) (lf 876603) (lf 16040845519) (lf 679987)) (node (node (lf 918828891648401540) (lf 139654620758136) (lf 918828891648401540) (lf 918828891648401540)) (lf 483379) (lf 9076770979996205891734) (lf 16980353213)) (node (lf 117657878806662) (lf 1135011022429913260) (lf 123710025195735) (lf 3277117)) (node (lf 55528894275589) (lf 13356277897) (lf 1108016365720846502) (lf 92368640737296))) (node (node (node (lf 10000343173) (lf 16643981379) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 123709085556881) (lf 1728691)) (node (lf 7674566190327676371080) (lf 101716973625493) (lf 8255152219) (lf 2072825)) (node (lf 14698111123) (lf 4161241136) (lf 53332690051153) (lf 3195211)) (node (lf 1368103) (lf 647235) (lf 1007723) (lf 12080021539))) (node (node (node (lf 4764917767) (lf 125358687682646) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 14698602707) (lf 17114783959)) (node (lf 12013707411) (lf 4161060886) (lf 68725718556749) (lf 3260681)) (node (lf 14966546583) (lf 55531042021381) (lf 59930162520101) (lf 3293533)) (node (lf 1035923583015338118) (lf 5436448837) (lf 139104127590605) (lf 1925155))) (node (node (node (lf 2751602697) (lf 15772450916) (lf 2751602697) (lf 2751602697)) (lf 26941055115281) (lf 9003002018649834406036) (lf 16980598971)) (node (lf 117110136283283) (lf 1548349) (lf 14832804045) (lf 3326245)) (node (lf 1335331) (lf 47834057990151) (lf 1892455) (lf 3244397)) (node (lf 101716705222823) (lf 8707854109071898083468) (lf 140203773452463) (lf 126455112319016)))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 53331750395921) (lf 2007267)) (node (lf 11745239183) (lf 12550824083) (lf 14564384981) (lf 69826438225983)) (node (lf 17593662603272) (lf 516143) (lf 15101321431) (lf 3178821)) (node (lf 99517413531813) (lf 14564237449) (lf 9076870067985174806694) (lf 116557896908816))) (node (node (node (lf 13221601413) (lf 17046683715) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 1712273) (lf 16712114389)) (node (lf 7674638256168252833928) (lf 6936804533563976614036) (lf 14967087323) (lf 139654890193120)) (node (lf 14832607373) (lf 4026925088) (lf 53332622934048) (lf 3342667)) (node (lf 6912548903) (lf 876635) (lf 2056427) (lf 1335363))) (node (node (node (lf 13355786375) (lf 136353804124246) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 51132995625029) (lf 16712114361)) (node (lf 7748434236364146507923) (lf 16644513960) (lf 139103322218715) (lf 3211535)) (node (lf 999903581619568782) (lf 15369609413) (lf 486445941139456068) (lf 3244383)) (node (lf 57727112241189) (lf 7315497029) (lf 69826438291535) (lf 16644333688))) (node (node (node (lf 11342520455) (lf 15435915366) (lf 11342520455) (lf 11342520455)) (lf 97318524493969) (lf 1761367) (lf 9372081034554964132026)) (node (lf 117110136283269) (lf 4094074925) (lf 1826911) (lf 3326247)) (node (lf 811043) (lf 14430101703) (lf 56631493189671) (lf 3211631)) (node (lf 101716168319113) (lf 7449747535) (lf 1958097) (lf 138549740404776))))) (node (node (node (node (node (lf 286725) (lf 117659824472116) (lf 286725) (lf 286725)) (lf 828759099802173576) (lf 7449731087) (lf 1712305)) (node (node (lf 756683911430455428) (lf 16643981419) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879686289) (lf 51682885550102) (lf 68726792364093)) (node (lf 188423) (lf 12685107381) (lf 69825498701903) (lf 3309867)) (node (lf 1351717) (lf 15503777927) (lf 468430992672604198) (lf 3252619))) (node (node (node (lf 1409359877) (lf 15302418532) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 15101206735) (lf 2023635)) (node (lf 927837190414786694) (lf 32988906012692) (lf 136904298930389) (lf 17114816751)) (node (lf 155035032051730) (lf 17114325179) (lf 17114587355) (lf 3342661)) (node (lf 99517413499013) (lf 118760544960648) (lf 1621353597059760168) (lf 9664552976))) (node (node (node (lf 1105927) (lf 126458065109076) (lf 1105927) (lf 1105927)) (lf 8707709976289488437388) (lf 5704933395) (lf 16443547861)) (node (lf 5570207763) (lf 9002857885867424645268) (lf 1810525) (lf 3252619)) (node (lf 990895282450497676) (lf 811075) (lf 1859683) (lf 3293521)) (node (lf 88859811084653856798556166) (lf 1925325) (lf 13429788191944845393964) (lf 14362632278))) (node (node (node (lf 13356032135) (lf 15033262176) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 50583239802900) (lf 8389615707)) (node (lf 3556941829) (lf 4228341787) (lf 123709890928845) (lf 3277077)) (node (lf 6509830161) (lf 125908377247941) (lf 125909316706469) (lf 3309923)) (node (lf 468400752277372964) (lf 15906513101) (lf 17114718439) (lf 98967321215016)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 876589) (lf 14966972615) (lf 1007667)) (node (node (lf 13758505101) (lf 17046683755) (lf 13758505101) (lf 13758505101)) (lf 434227) (lf 9076798002144061571270) (lf 563017030879117372)) (node (lf 5838659591) (lf 139100905971885) (lf 12913288357932669026382) (lf 3309873)) (node (lf 55528894308389) (lf 8486466157489704943750) (lf 127008828350631) (lf 3342715))) (node (node (node (lf 2483200005) (lf 1925187) (lf 2483200005) (lf 2483200005)) (lf 4094042157) (lf 1712333) (lf 2056371)) (node (lf 2951623176328392572936) (lf 101716973740181) (lf 1794139) (lf 17114833121)) (node (lf 1532059) (lf 4228358177) (lf 17114587343) (lf 3293511)) (node (lf 8412490009117514285188) (lf 630851) (lf 893035) (lf 139647641436176))) (node (node (node (lf 1543626759) (lf 138552693194836) (lf 1543626759) (lf 1543626759)) (lf 7449485359) (lf 14430150867) (lf 16712130791)) (node (lf 3025491222364862709779) (lf 4161159206) (lf 53332555767885) (lf 3350935)) (node (lf 14966595739) (lf 1859779) (lf 8634112179769926238370) (lf 3342675)) (node (lf 127005338427527) (lf 1925339) (lf 16980484301) (lf 15302156388))) (node (node (node (lf 2751537159) (lf 139653010145376) (lf 2751537159) (lf 2751537159)) (lf 26941189333009) (lf 121510330671253) (lf 114248139091603012690067514)) (node (lf 10182981059645083369476) (lf 12550824091) (lf 15101305037) (lf 3178789)) (node (lf 1843361) (lf 8412670172895966150788) (lf 1099004218327990436) (lf 3342697)) (node (lf 97318121824421) (lf 15906611405) (lf 17114718383) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 139650057355316) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 67076786634802)) (node (node (lf 1216014783430647814) (lf 139654889193596) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 417811) (lf 9076798002144061472918) (lf 9335178535360133824700)) (node (lf 2214780949) (lf 1564735) (lf 15101321435) (lf 3309885)) (node (lf 88253503491431971867082756) (lf 14564253833) (lf 1071983720075411622) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 16644595832) (lf 11074084997) (lf 11074084997)) (lf 4094009357) (lf 14027432081) (lf 9224480056518695862450)) (node (lf 7674638247921714299016) (lf 103915996881045) (lf 6376087635) (lf 16980582625)) (node (lf 10805797013) (lf 4161241120) (lf 53332690051105) (lf 3244363)) (node (lf 3154452519) (lf 745551) (lf 1941739) (lf 12080930868))) (node (node (node (lf 4765048839) (lf 126458199326806) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 14430134419) (lf 16577781975)) (node (lf 10403111059) (lf 136901614280873) (lf 12839366271999406669900) (lf 3293449)) (node (lf 14966546575) (lf 11953868503918561476612) (lf 55531981545509) (lf 3342685)) (node (lf 1384489) (lf 6241787981) (lf 139104127590573) (lf 1335403))) (node (node (node (lf 9740061023700435124228) (lf 136354743648356) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288702993) (lf 9002984002601856041108) (lf 17114816731)) (node (lf 12147925125) (lf 4094124085) (lf 16980353237) (lf 3211559)) (node (lf 303139) (lf 56630687883271) (lf 61029942616135) (lf 3309933)) (node (lf 101716168335497) (lf 1695823) (lf 140203773255855) (lf 11275165736)))) (node (node (node (node (lf 1335443) (lf 14362894422) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 1513254010252525584) (lf 2007251)) (node (lf 13892722831) (lf 837768498751226002) (lf 136903762043093) (lf 69827176546398)) (node (lf 2147663892) (lf 1040447) (lf 15101321423) (lf 3195205)) (node (lf 125905692598437) (lf 14564335753) (lf 66527500755045) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 17047249022) (lf 11074183301) (lf 11074183301)) (lf 11611185293) (lf 15101206673) (lf 16712114357)) (node (lf 1204243) (lf 9002857885867424759972) (lf 16846135515) (lf 3162371)) (node (lf 846764701211852940) (lf 1597507) (lf 53332622835744) (lf 3178833)) (node (lf 56627600613383) (lf 12175328519692063703106) (lf 1941613) (lf 1597603))) (node (node (node (lf 11208351879) (lf 138552827412566) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 51132995624981) (lf 16711884985)) (node (lf 1220629) (lf 4228358203) (lf 15101305051) (lf 3244303)) (node (lf 999903581619536014) (lf 13758931077) (lf 486445941139456036) (lf 3277151)) (node (lf 26940786663433) (lf 7315628109) (lf 69826438291503) (lf 16912449571))) (node (node (node (lf 92918464454789) (lf 15772467302) (lf 92918464454789) (lf 92918464454789)) (lf 11879702697) (lf 52232641372183) (lf 2072701)) (node (lf 954862087049461892) (lf 8389107765) (lf 53332690034775) (lf 3162411)) (node (lf 1351843) (lf 15503843527) (lf 61029808136231) (lf 3244399)) (node (lf 101716705222793) (lf 6375989319) (lf 1958065) (lf 139649252048936))))) (node (node (node (node (node (lf 155655) (lf 123157382692916) (lf 155655) (lf 155655)) (lf 828759099802157192) (lf 4058707078566841466894) (lf 130857723101360)) (node (node (lf 1207006484530044932) (lf 16644923512) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11879653521) (lf 423386199232135190) (lf 68727664902236)) (node (lf 5838659591) (lf 139100906021045) (lf 69825364451415) (lf 3326251)) (node (lf 29140078370853) (lf 127008023109831) (lf 495453140528185382) (lf 3187075))) (node (node (node (lf 2483101701) (lf 15435874371) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 123709085573265) (lf 2023603)) (node (lf 1187857) (lf 29140413874196) (lf 16711885013) (lf 9408965512754617893054)) (node (lf 155037179535378) (lf 17114325167) (lf 140202699579599) (lf 3162439)) (node (lf 125906229502117) (lf 118761216065672) (lf 13282196222757368004648) (lf 15771762704))) (node (node (node (lf 1543577607) (lf 14227955796) (lf 1543577607) (lf 1543577607)) (lf 1433647) (lf 6107619411) (lf 16443547829)) (node (lf 1812127763) (lf 4228276247) (lf 53332555817045) (lf 3260675)) (node (lf 990895282853150860) (lf 1614019) (lf 6913040483) (lf 3342673)) (node (lf 96218610196615) (lf 1695939) (lf 16980484325) (lf 15033172003))) (node (node (node (lf 7305658333200028598407) (lf 15772418144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8781505959783715618958) (lf 46734747664404) (lf 8389615675)) (node (lf 5704425477) (lf 8254906427) (lf 139103322218709) (lf 3293461)) (node (lf 794657) (lf 117111747289221) (lf 1099008066820260036) (lf 3342691)) (node (lf 468396903785332744) (lf 14832738501) (lf 16040911055) (lf 11274838056)))) (node (node (node (node (lf 1106053) (lf 15772057652) (lf 1106053) (lf 1106053)) (lf 483375) (lf 16040714439) (lf 811091)) (node (node (lf 11610988677) (lf 17047576702) (lf 11610988677) (lf 11610988677)) (lf 3959857203) (lf 8191327264458147414166) (lf 68726725247036)) (node (lf 14429642899) (lf 16980091061) (lf 12913288357932668993614) (lf 3178813)) (node (lf 55528088969221) (lf 14027382981) (lf 135805189808295) (lf 9663963152))) (node (node (node (lf 4630683653) (lf 1597547) (lf 4630683653) (lf 4630683653)) (lf 7315267629) (lf 14027432081) (lf 1859795)) (node (lf 2951695242168969052168) (lf 99517816152213) (lf 6376104027) (lf 2089209)) (node (lf 1794203) (lf 4228259873) (lf 9371954918371161194702) (lf 3342663)) (node (lf 8412526037914533249156) (lf 745549) (lf 909419) (lf 11274616867))) (node (node (node (lf 2617368583) (lf 139652204838996) (lf 2617368583) (lf 2617368583)) (lf 4228243495) (lf 14698586323) (lf 16712130775)) (node (lf 10134659219) (lf 4161159190) (lf 68725987057749) (lf 3178761)) (node (lf 10805764239) (lf 1613893) (lf 1876069) (lf 3178845)) (node (lf 783718705347707014) (lf 1053962173398220994) (lf 16980484269) (lf 15435874339))) (node (node (node (lf 1140924421) (lf 126459138850916) (lf 1140924421) (lf 1140924421)) (lf 3288719377) (lf 9003002018649834406084) (lf 17114833147)) (node (lf 12147925139) (lf 16845856923) (lf 16980386013) (lf 3227941)) (node (lf 15100813457) (lf 1630279) (lf 9003074083391570215076) (lf 3178861)) (node (lf 101716168335525) (lf 14832738445) (lf 16040714415) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 14227767363) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 1712209) (lf 2023669)) (node (lf 9731956871) (lf 12550840499) (lf 9076798001593970114710) (lf 2089087)) (node (lf 1543675913) (lf 516155) (lf 123710025162959) (lf 3326269)) (node (lf 88255274378863047984037892) (lf 14564335813) (lf 1108012517094375590) (lf 9664225296))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 1843409) (lf 16980582645)) (node (lf 7674638256168252850316) (lf 134702859460773) (lf 8255168603) (lf 2072801)) (node (lf 14832607387) (lf 34088887386144) (lf 53332689952801) (lf 3260747)) (node (lf 56628003282983) (lf 876623) (lf 1958123) (lf 548899))) (node (node (node (lf 10134560903) (lf 14362173526) (lf 10134560903) (lf 10134560903)) (lf 7449600047) (lf 14698569875) (lf 2039929)) (node (lf 12013723795) (lf 12416614568) (lf 12839492372788973043788) (lf 3326217)) (node (lf 999887088542466190) (lf 11953940561512599404548) (lf 59930430971973) (lf 3162463)) (node (lf 26940786663461) (lf 7315529805) (lf 9298226494919463764140) (lf 1925283))) (node (node (node (lf 92918464454791) (lf 138553766936676) (lf 92918464454791) (lf 92918464454791)) (lf 3288670225) (lf 9003002017000365523092) (lf 17114816699)) (node (lf 14295408773) (lf 8389107771) (lf 16980353229) (lf 3227943)) (node (lf 319523) (lf 12027664488512300269574) (lf 57731273252903) (lf 3342701)) (node (lf 101716705222821) (lf 5436465223) (lf 9372022478413690945710) (lf 15771959336)))) (node (node (node (node (lf 1597587) (lf 15033172035) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 15101206735) (lf 2007219)) (node (lf 11745222791) (lf 1482805) (lf 15101272279) (lf 69827176546366)) (node (lf 1476558856) (lf 8523341871) (lf 17114603743) (lf 3227973)) (node (lf 99517145063557) (lf 118761216065732) (lf 57731273498665) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 117661971955796) (lf 13221666949) (lf 13221666949)) (lf 15906218149) (lf 1728595) (lf 16980549861)) (node (lf 1543675923) (lf 9002857885867424759956) (lf 14832853147) (lf 3187075)) (node (lf 990879889287708812) (lf 565315) (lf 53332488618016) (lf 3211601)) (node (lf 3154436103) (lf 1695949) (lf 68726792429645) (lf 14227767331))) (node (node (node (lf 13355835527) (lf 139652339056726) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 46734814781461) (lf 1121531563521802424)) (node (lf 3556941843) (lf 4094124083) (lf 139103053766869) (lf 3326223)) (node (lf 999903581216882830) (lf 15369674949) (lf 468429893160960036) (lf 3293535)) (node (lf 57727112241161) (lf 6241755149) (lf 69826438094895) (lf 16912769148))) (node (node (node (lf 9731907717) (lf 136354877866086) (lf 9731907717) (lf 9731907717)) (lf 11879702673) (lf 51682885648454) (lf 68727732019293)) (node (lf 1237015) (lf 8389107757) (lf 69825498701915) (lf 3195179)) (node (lf 1368227) (lf 13893165191) (lf 495453140528414790) (lf 3285391)) (node (lf 828759099802173604) (lf 7449731143) (lf 1941713) (lf 12080144436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a52336c5b30cd9 0x3a408e489789ea 0xaec30f82c49133 0xb1607a819f0577) (w 0x120244dc6630d41 0x182c231489d8882 0x182c350489f8d0e 0x228e1f580929143)) (q (w 0x2296323864906d9 0xa34453c0e90549 0x194c293848c9153 0x161430882d09157) (w 0x22be268853a915b 0x22c603680710019 0x15ae2b5861b0ae1 0x15c631386310b25))) (q (q (w 0xb3a459c1090239 0x184c24048b58c1a 0xfc0788020916f 0x11c245cc46f08e6) (w 0x11ca238c4790c3a 0xa3416744798c56 0x22f622084649177 0xafa45fc6530921)) (q (w 0x1252460c2c303f6 0xdec247c48f0c4a 0xd8423a48c38a2e 0x210a463c0fb118b) (w 0x197a464c84d0b8e 0x190c44848cb85aa 0x151c2bf48cd8c7a 0x20442538802919f)))) (q (q (q (w 0x234e2f6826691a3 0x1bfa46ac7890e65 0x14ac45f48d78f12 0x236e1c1806691b3) (w 0x165a46ec5c70acd 0xe0424948df8702 0x238e28d849091c3 0x11fc472c60b0d39)) (q (w 0x23a61ac846e91cf 0x194c29583830929 0x6844398226892b 0x123a475c17d0336) (w 0xc7435048ed8706 0x23c60e5806691df 0xafa479c59d10c1 0x94416648f58c4e))) (q (q (w 0xd64238425184aa 0x23de14682a684ab 0x23e6325864f10bd 0x23ee31b86411095) (w 0xef438287610e71 0x17b411348fd842a 0xa6415f48ff8b6e 0x239a481c0f31203)) (q (w 0x82200c401080a 0x1b3438344058706 0x228423f4707842a 0x2416308855e91cf) (w 0x241e27084f3079d 0x24261d283e1074d 0x20d63ed88350041 0x11c2485c3830925))))) (q (q (q (q (w 0x24361ac84f301e2 0x11da487c5030a79 0x6841af82c30c66 0xd2420249118c92) (w 0x5f40bf8202880b 0x245622084669227 0x119a48bc6690d41 0x1c1410a49198c26)) (q (w 0x246e0e582048e0b 0x4c622b81310985 0x22e248ec31d05a5 0x1abc42f48b9920e) (w 0x247e14682a4920f 0x11c2490c4bd0c69 0x84279835901ee 0x22e42278451079e))) (q (q (w 0x249627982549247 0x241a493c44f079e 0xea2494c68b0cc6 0x1a2a495c41700d2) (w 0x1abc427492d8cc6 0x24c627d88ee925f 0xb32499c31d0671 0xbf44964935863a)) (q (w 0x24e61af856c926f 0xaa249dc6790c69 0x10b41d4493d81ba 0x22e407c8926927f) (w 0x249e306868a9173 0x18ec253817f1171 0x2506281847e9173 0x250e1de88d50ef5)))) (q (q (q (w 0x6140f249458bc2 0x252630688ee928f 0x2536281894b926a 0x1c044a7c7850d85) (w 0xc341134951801a 0x253c39a4307860e 0x572186c3bd001a 0x16f4344494f82d6)) (q (w 0x36c177867a92a7 0xa8a177c2990c6a 0x1e1439a4955851a 0x2566304855c92af) (w 0x256e09784e30985 0xb324aec5d30acd 0xc44113495f851a 0x6842b443098612))) (q (q (w 0x25860c6855e8623 0x5740ab82eb0651 0x1b2e36686ca85d7 0x6842b48601040d) (w 0x37423446cd85aa 0x25962de868692c7 0x259e231860f0ab5 0x84480c0ef1201)) (q (w 0x19843504969858a 0x25b60c681e492d7 0x30623280c10249 0xb32092c31d12bd) (w 0x6cc49a496f8c1a 0x25ce0c282a692e3 0x1a2a4bac2690675 0x59c29d497785fa)))))) (q (q (q (q (q (w 0x25ee2e4856692f3 0x25e24bec0e908c9 0x19dc113497f899e 0x260e17e833a9303) (w 0x140c4c2c1090909 0x26262918490930f 0x24ca4c5c0ff0241 0x263e134898d82ce)) (q (w 0x1a1a4c8c4170a7d 0x25942b449938cc6 0x265e17e88a8932b 0x266636286c30019) (w 0x159a4cdc61308c9 0x133c4cd499d8c72 0x266e4cd82a6933f 0x4824d0c60d05a1))) (q (q (w 0x3fc16949a380e6 0x269e229893a934b 0x1b024d4c7070f05 0x1784006877b0f12) (w 0x5e408285050b5e 0xb3416988ef0d3e 0x26b61ed86869357 0x26be26789910c0d)) (q (w 0xafc16282990041 0x26ce0e482269363 0x23da4dac0e908d1 0x254410a49b781d2) (w 0x26e630682a492a3 0x25de4bb82fd01d2 0x1abc40a49bb8fca 0x26fe3808214937b)))) (q (q (q (w 0x1a9a4e0c6110599 0x183434349c3862a 0x271e304855a938b 0x89a39ac7350779) (w 0x26c44e4c30b060a 0x1abc44749b185aa 0x118c305868a9397 0x273e3598894939b)) (q (w 0x4bc26149d18d5e 0x275633a852513a7 0xa9a4ebc5c70ad1 0x5ac05d49d99232) (w 0x277611d82be93b7 0xa724efc0e9054d 0x59c29e40d981b2 0x17562ea856893c3))) (q (q (w 0xbba4f1c60d0d41 0x8422a813301a2 0x97c4d5815f0046 0x1a5c0bf824704c2) (w 0x3fc49a82950c1a 0x4ce18e81b305a6 0x32177c4cd08c5 0x25a235ec6bf0d7a)) (q (w 0x42424146bf85aa 0x26ae4e482be92d3 0xdbc4b449e581ba 0x21744f4c44113cf) (w 0x3a445e49eb8702 0x25dc40249ed899e 0x26f24f7c63d099e 0x18f44f789ed129a))))) (q (q (q (q (w 0x11044b449ef8366 0x26062dd898093e3 0x19d44f9c5250d4d 0x27de267897693eb) (w 0x27e6357893510bd 0x27e24fdc4fb0a75 0x27ac4f481b3133e 0x26c40e7499f8702)) (q (w 0x268434349b182fe 0x27e608281209343 0x1b1436188b1001a 0xbdc10a87010d87) (w 0x206c267892905fe 0x1fb40b388570f86 0x39c4d882470392 0x20144cf80dd01c2))) (q (q (w 0x27bc4f4885913ee 0x27ac1c080650692 0x1c0606e811c8d8b 0xb4a362c6b30d89) (w 0x110424148b1862a 0x178418c89a89253 0x267e34e86a104ae 0x4824d4c28d05a1)) (q (w 0x131423949b180d2 0xd241be88b893d7 0x129c32f48b980ca 0x18f432682d513df) (w 0x120c30982d093fb 0x28061b5856c93ff 0x27f40e782211171 0x14ea45cc06502fe)))) (q (q (q (w 0x272435f49fd8a06 0x1afe31e817f0392 0x6cc4a584fb0265 0x253441f8849102e) (w 0x19342b986af109e 0x73c359858d0366 0x18f442486bf02fe 0x22e4362834900ca)) (q (w 0x163631c85688267 0x48a35fc987125d 0xdbc35f48b981ca 0xbf44a946bf8d8a) (w 0x1afc1c0883e92a7 0x235c3ac46bf8d8a 0x6cc09246c5842a 0xd24253892291af))) (q (q (w 0x248e31d806502fe 0x248a501c9270549 0x4244ff49239396 0xe1c357885f1397) (w 0x1afc0d9836f1246 0x3fc46c46bf91ae 0x248e1b5847091b3 0x28163f685030ff9)) (q (w 0x2012503c3250d4d 0xdbc0d986bf1396 0xb02099c3810266 0x1acc42646bf8516) (w 0x282e06e84649413 0xcea506c4cf0d15 0x28463d68a0f84ee 0x23561de88d50eb1))))))) (q (q (q (q (q (q (w 0x19dc5034a138a22 0x28562de868e940f 0x11c250bc51b0a85 0x1ae44364a19869e) (w 0x11d250ec1331437 0x1abc50e4a1f889a 0xa9c308855c943b 0x27be31d89ee9443)) (q (w 0x288e31d849d0cbd 0x2896241860f0afd 0x165a513c09b0171 0x89a514c64d0a96) (w 0x145c2464a2b8be6 0x114c289848c945b 0x28c622a8492945f 0x1cfc38ec7890e39))) (q (q (w 0x28d60c282ba9467 0x28de2ed85dd11f9 0xea251cc60f0b09 0x18e432f4a3b886e) (w 0x120a51fc64d147b 0x4b41784a399472 0xcc01a82ba85e3 0x28d606e8a349483)) (q (w 0x290e12f8061039d 0xaf2522c05b0b2d 0xb02523c61b0c62 0x32524c61b0c62) (w 0x19442c946cb8d96 0x293632a85969497 0x25c05c4a4f8a96 0x191c0d482c094a3)))) (q (q (q (w 0x29562a3858094a7 0xb0252bc385074d 0x171c2b749dd93ba 0x296635888928adf) (w 0x161252dc039028d 0x27420a4a5d8a8e 0x298621b83a694bf 0x1a7a531c54b0b21)) (q (w 0xe145304a658cc6 0xef44ab871e94cf 0x6b2534c35712af 0x228a535c039047a) (w 0x5fc52148a38076 0x29ae0be8a6a9487 0xa720e8c17f03a1 0x16ec33d429d8302))) (q (q (w 0x17de2db85f68cf7 0x15321c6c3490719 0xd1c1b6454d869a 0x22961a388a486db) (w 0x73a461c49f1185 0x5fc0e941cf82fe 0x175e2da85d683a7 0x6aa0d6c17d0359)) (q (w 0x5f40d741ab82fa 0x6c60be81b0835f 0x288a06cc2ed01b1 0x16b42e242ed8c9e) (w 0x170e2d685c28b8b 0x112a0e2c1770389 0xcfc1ab444b8686 0xdde1a0837686af))))) (q (q (q (q (w 0x6521bcc34106f1 0x16bc2f1419582ea 0xd5619f83548bc7 0x15222f0c5af0bc1) (w 0x5d40cb45498b62 0x6660ba8198832f 0x246a24ac1110929 0x191449c491b80f6)) (q (w 0x175631f85d49273 0x1002500c6451401 0x16bc51b44018a12 0x1b3631e86cc9447) (w 0x32364c6c90019 0x1b1c00646c18d82 0x1b1e37e8214801b 0x85237ec6ff0429))) (q (q (w 0x1cc41de42158e06 0x1c0e39983bc8dff 0xef2398c7370779 0x1cec1de47338e72) (w 0x1cde3a5844a877b 0x112a39cc74d0895 0x1d9c2a4444b8e92 0x15263b285488e77)) (q (w 0x19b23a4c78b0cd9 0x1e1c393466d8f1a 0x1d2e3c387568e4f 0x1b1a3a6c7870ef1) (w 0x1e1c37f46c78f0e 0x112e3c3844a8dff 0x1c42371c7890dc5 0x1e243b847118f12)))) (q (q (q (w 0x1b063c486c08eaf 0x1c0a37ec7890df9 0x1e1436847038f12 0x1bbe3c286ee8da3) (w 0x1c7a37bc7850ded 0x1e14395471f8f0a 0x1d963c2876a8e57 0x1c82369c77f0da5)) (q (w 0x1dfc3a147218efe 0x363bf800c8e87 0x1cc210ac77f0429 0x1d8436a47318efe) (w 0x1b9e3b086e68dab 0x1c8a374c7610dd1 0x1d8439647238ec2 0x1d163b087448e5b))) (q (q (w 0x1d7a3a9c7610ea5 0x1d84364475f8ec2 0x1cce3b087328d93 0x1bca36fc7190dbd) (w 0x1c6437546f38e32 0x1bee38c86fa8dd7 0x1c5a36bc7190dad 0x20c401047178e32)) (q (w 0xf1e1e380208e33 0x821a5c34b0041 0x1ee40104347868e 0x1d9e41780208ec3) (w 0x8219ec33d0041 0xd3401043498692 0xf061e08020869b 0x821e5c3cb0041)))))) (q (q (q (q (q (w 0x2094010476b8fd2 0x1de640c80208ee3 0x823bfc8390041 0x20740104785907a) (w 0x1e2641480208f0f 0x823c5c8210041 0x1e64010478d9002 0x7e00f83ce8043)) (q (w 0xf3a3ccc7bd079d 0x6c1e74015802a 0xf3e3eb87988037 0x153238cc7d70e31) (w 0x60406c454d8306 0x5ce0b9876081b3 0xcf23b0c7d50ecd 0x60c1a6433d8f76))) (q (q (w 0x1cee0bd873a869b 0x1daa2a4c17b0a91 0x1f343b847678f62 0x1dc63e087788ed7) (w 0x1e123bcc7df0efd 0x1f143c3477f8fc6 0x1e1e3e887888f0b 0x1e323c4c7c90f15)) (q (w 0x1e44010478b8f6a 0x1e360c68a208043 0xa8a3c8c18d0ac5 0xd2a3ccc18d120a) (w 0x11cc238845106c2 0x25423dcc64109ce 0x62c3dec291051e 0xea23eac2a9054a)))) (q (q (q (w 0x20d23f4c43706be 0x221c00a801b003e 0x80c11c81b09003 0xb020d8c1cb1236) (w 0x23f240cc1a10532 0x157c2d6822f07b6 0xd3c2ad481d8aba 0x20961a784769043)) (q (w 0xaf2414c49b08e9 0x1c6c1aa482f807a 0x20e653581469063 0x20f62ae86090d0d) (w 0x241622284430619 0x2542510c9190549 0x26620dbc1b7037a 0x6ec2c04a378202))) (q (q (w 0x245e27f891694db 0x49a537c0ef0ee1 0x6ec52a40c7818e 0xbc614b82f0824f) (w 0x29c609082cb03d1 0x792539c29312a1 0x256a53ac17702ea 0x256e338852308a6)) (q (w 0x115453bc10f01b5 0x29e6077812b0532 0xb3a53dc0890ed6 0x4143654a7d822a) (w 0x48c09080e701c2 0x404070811c94ff 0x1c403686ca9503 0xb3a53fca8114fe))))) (q (q (q (q (w 0x2a160808a83852a 0x118a543c0dd08cd 0x13fc29d4a89898e 0x184c1674a8b898e) (w 0x119c51a855e951b 0xd0c19f83451046 0x2a3e0778834946b 0x2a4618182150e25)) (q (w 0x156c2ae818f06a9 0x2a5624d84729527 0x190c27a8a9781f2 0x8dc5484a99889a) (w 0x2a760dd85849537 0x3ec19e4a9f8a8e 0x3e42394aa181e6 0x22ae1bd88aa9547))) (q (q (w 0x2002552c4f111d1 0x2ea553c5290a46 0x3fc2484aa98112 0x2ab60dc82d09557) (w 0x223c00a801b0efd 0x22403f80ba955f 0x294603c8a508113 0x1f2a558c55d10f1)) (q (w 0x2ace0ba817b0aba 0x2aaa51bc105146d 0x5dc0bc82d10936 0x4444764aab889a) (w 0x2ad6267853e91db 0x16b42d986891111 0x6941f68244956f 0x89c00a80f5028e)))) (q (q (q (w 0x4bc096876b14f6 0x56404b809d0136 0x29e443987cd02ba 0x29ee2d98686834b) (w 0x2ae62268649152d 0x24b434586651425 0x242e088890a9577 0x7ac2b1807106a9)) (q (w 0x2afe1498614957b 0x1a9a560c6670d15 0x294441a4ac38ca6 0x19244634ac58112) (w 0x13842798800918f 0x113424d84731156 0x20d2563c64901f2 0x1a7a564c10f0222))) (q (q (w 0x118a565c24b049a 0x1a8a566c343067e 0x1af2567c24b049a 0x4840f3817700a2) (w 0x1cc07380e10ab2 0x110c20e846508c6 0x1dbc3ba86ff0e8a 0x14ec1eb83f90b8a)) (q (w 0x59c2d68acd0a7e 0x29fc3a34ad1845e 0x48a569c41d0e8f 0x9dc20e4ad581ba) (w 0xb6c15d47478e8e 0x48402881e695af 0x2b343a34ad980da 0x2b444b383511566)))))))) (q (q (q (q (q (q (q (w 0x59c29f853b07f2 0x1bfc3b785c495a3 0x16b411783d715b7 0x2b7e03881e695bb) (w 0x8bc56dc5ad15b5 0x9244b78aca95c3 0x178434e496f8496 0x1c22571c6090a8e)) (q (w 0xbc2b14ae58d8e 0x107437f873c95cf 0x2bae19082cc95d3 0x1c7438183451525) (w 0x1232576c41d0e7e 0x1712577c6550702 0xa4c5754af1845e 0x1dbc2af86c703ae))) (q (q (w 0x17143db833f068a 0x1c92575c5ad15b6 0xbc579c3550d96 0x63c1864af5867e) (w 0x156c2b185b1068a 0x4145758ab315ea 0x3b2186c4ff017e 0x2a4a57bc6bd0dc2)) (q (w 0x1d5c5788aed0b62 0x2bb620e873f0e3a 0x2be6226849b0921 0x158c30881d71269) (w 0xf4c1eb8afb8ab6 0xc340904afd95da 0x9cc136841b0246 0xfe427f8afd00e6)))) (q (q (q (w 0x4840ee82d084db 0xc36017812284e7 0x1b040c780710ac6 0x18441398101020a) (w 0x1d5c5788ab31526 0x2bb439f83b90e3a 0x1d642884afd883a 0x9cc08081050d82)) (q (w 0x158c5598611031e 0xebc1e983d70ab6 0x9dc1fc8afd075a 0x14ec29f8ad104da) (w 0x16c42ae426d82ce 0x16dc131830695a3 0x178434f4aff82fe 0x2c0e30885849603))) (q (q (w 0x2c16125824905a5 0x29ea583c24b0599 0x5e449a4a7b8b5a 0x19f435d4b0982ee) (w 0x1a3a585c5310d2e 0x2c3e2e08b0d845a 0x2c462df835112cd 0x2c4e38287450839)) (q (w 0xfe453d8abb05ee 0xbdc5604b15959a 0x2c5658a853e9583 0x1f3c58bc5e50c0d) (w 0x1d341bb85e30b06 0x16f420e873d0e4e 0x240bd87e11566 0x9a41358b1502ee))))) (q (q (q (q (w 0x14fc1fc8417161e 0x1a1a004c2771622 0x160e2df83d3138e 0x160c1fc8a7b1625) (w 0x1072393cac10a7e 0x157c1aa874d9466 0x1c9c002817502f6 0x160c1fc8b0f04d6)) (q (w 0x1852002c1670a7e 0x9dc00245538aa6 0x9b40b38b0b0012 0x9b60c28ad6800b) (w 0x1612002c00512f1 0x92452a4a3380a6 0x39c0914b0f849a 0x151c2ae4b1380e2))) (q (q (w 0x11a41a88904962b 0x15fa58ccacd08ca 0xc3258dc3fd0806 0x2fc365430d80e2) (w 0x7840c781230242 0x28ce0288a32963b 0x225258fc3d306a9 0xe045264b218a56)) (q (w 0x2c8e2a3855a949b 0x2b7a573c18f15cd 0x1dbc3bb86bd163a 0xed41d7841c95bf) (w 0x82c1ee8ada963b 0x158a592c81d0aba 0x135a593c3d907ba 0x26643a88b2981c2)))) (q (q (q (w 0x2a52595c7350e62 0xc3c56b4b2d889a 0x1d443908354965f 0x11842ad4b3189ae) (w 0xf745704a939526 0xc643bd8b009667 0x18242d888fd0e06 0x2c06593855d162a)) (q (w 0x24d406e82db0d7d 0x6140f081d70246 0x14145998ab31602 0x59c00281d5095e) (w 0x1afe321827104d6 0x16b457887070eed 0x16cc2d7869c9567 0x2cde26380ec966b))) (q (q (w 0xfec54986090d39 0x1b943928b3711fa 0xc6455982150e0e 0x2fc56b82f3066a) (w 0x63c090812301ba 0xa7c0c2817503c2 0xf54138826b03aa 0x2ce659a81670a7a)) (q (w 0x2acc5998319122d 0x2c54304899e9677 0x2cee59a8b3b0aba 0xc643048ab30ab9) (w 0x2cec1fd86a30d3a 0x2ce45848b3b87aa 0x59c00286bf0a7a 0x2a4a35fc27104d6)))))) (q (q (q (q (q (w 0x19ac34f85e10a8e 0x23f43bd871f0632 0x2cb259ec7030e6a 0x2cf4266884d0c92) (w 0x2c040f0812301ba 0x131425785051666 0x2224138826b02ce 0x19ac3504b3f8fba)) (q (w 0x2ce459d4b418632 0x1f7459f8b398a7a 0x9ac0b380050d7e 0x2bac2ad46bf84e2) (w 0xcfc1a283ad0772 0x9ac13886bf0766 0x1afe2578a12875b 0x156a575c46115e9))) (q (q (w 0x11845984b3b87ba 0xa54575855e9663 0x2b64139811d0c22 0xc3c1614aeb964e) (w 0x2d0e1c08590967f 0x151c5194b458bca 0x1c0c2d88a92968f 0x1c743ab8b3715e2)) (q (w 0x1b8e20e873f0dc6 0x2c92549c44d08ed 0x2c9c25786bf0b62 0xd5457885628d7f) (w 0x38439f871d0eae 0x1afc29e86e3083a 0x484038811d164e 0x2b7c3a98b288d7f)))) (q (q (q (w 0x2cc42b18af10eea 0x1c40ee86bf076a 0x2c9c56c8121023a 0x1b8e21d83a28d7f) (w 0x22323abc2f30669 0x26fc56fc8890d56 0xaec1798335062e 0x40408280dd1332)) (q (w 0x7840c781210246 0x2c96138826b030a 0x77457984610245 0x16c43828317059a) (w 0x2bc42b1855d0c22 0x9ac36586c90eee 0x14f2594cb2704e2 0x135c1da84af15fa))) (q (q (w 0x158c57887750ea6 0x4045948b13061a 0x2c9456c8b270d7e 0x140ea829f05b6) (w 0x9ac13b8167075a 0x1f7435587e08d7f 0x2bf6355883a95e3 0xeb457886bf106e)) (q (w 0x14f41fd869c875b 0x16b456846bf8a0a 0x1704116868895a3 0x2fc0828af695e3) (w 0x63c0908123164b 0xc6419a4b2983c2 0x2c0447e8685166f 0x59c35f8b2915a2))))) (q (q (q (q (w 0x132426884cf053e 0x2bc63318af11596 0x205a54bc44d152d 0x3e44124b299572) (w 0x1efc2af8649089a 0x154a3dfc17502f6 0x271c34445538cfe 0x144420e853c904b)) (q (w 0x20941718552938f 0xedc36382f7066a 0x13242688355138e 0x1d2c26284cf0f7e) (w 0x1b9422587210e86 0x48c05f80ed0dc2 0x59c13b826b0242 0xa7c11581e1031e))) (q (q (w 0x2ca43df8af10992 0x2bda171c4c5099e 0x1041a34553817e 0x1b962268aa28dc3) (w 0x77430883170599 0x1b24091855f0e0a 0x9ac568855315e6 0xcd2390c10104e2)) (q (w 0x79c2b182cb0d0a 0x2bac3908071061a 0x134414f816715b2 0x13142678b290f7e) (w 0x1600283ad05c6 0x142678ab91085 0x3cc3b542e3898a 0x124c46384730706)))) (q (q (q (w 0x2a52186c44d0936 0xeb6226811d01ba 0x1852390c0dd0585 0x6ec091854908ba) (w 0xcd416682e103ba 0x9ac38283170526 0x1b44fc445d84e2 0x1524364845c8a93)) (q (w 0x2a644218b131502 0x21dc41187cb10e2 0xb8e00282e302ce 0x79a22ecaf91085) (w 0x48c0dd87bf805a 0x1b2432a807110de 0x1f2c07f810108ba 0x1b2222ec5491046))) (q (q (w 0x9cc090829500e2 0x1f2c438870508ba 0x21da139c5491046 0xc5c19a82f71532) (w 0x9ac0b3884304e6 0x32c232427384e2 0x66456c445d81c2 0x1c144df86c90dde)) (q (w 0x1a7c2218510938f 0x6ec39d85e10c2a 0xa4c19a82cd05c2 0x271c3b18783062e) (w 0x9cc5898a8114fe 0x14ec29f84fb07f2 0xa7c0b3826b04e2 0x9ce41187cb10e2))))))) (q (q (q (q (q (q (w 0x9ca4e3c22f1619 0x1a9a002c00505c6 0x3e456b42738bca 0x63c03881ea85c7) (w 0x29fe24d846e93f3 0x2a562578b1d0a79 0xeac1ea85110a79 0x1d0c3a98a9509ae)) (q (w 0x1c3c38987150e96 0x126c47047158606 0x7641684753889a 0x2af414a81011533) (w 0x1b1c382871b0d92 0xb8a56cc9f914ea 0x2b644238ad1030a 0x134434282ff1652))) (q (q (w 0xb8e17984c503aa 0x47439f8a951661 0x2c9c55e82cb0e3a 0x62411b81e50ac6) (w 0x1cc171871513f2 0x1524538831b063a 0xcec19c82dd053e 0xb2c230811c85c7)) (q (w 0x62411b81e50ac6 0x28d400687130606 0x133c540854905b6 0xbcc16e89f905c6) (w 0xa7c19d833914ea 0x1662006c00503aa 0xdb2171c6530bca 0x9b238ac3a307d6)))) (q (q (q (w 0x9b609181eb01ba 0x113438ec0f908ed 0x360b3800c946b 0x1b8241cc83915ad) (w 0x75413646e182fa 0x3844cc874084db 0x1b40398b19083a 0xbcc55d4a81959a)) (q (w 0x2c4453d8a8104da 0x2a561fc8acd1626 0x2af61e983d712cd 0x1cfc19d87110605) (w 0x2a0420e8213041a 0xbcc19d420d80e6 0x2c4c14f820d04da 0x14ec1fc8a95157a))) (q (q (w 0x2b4a106ca750a7e 0x2af41fc8acd00e6 0x2aa388c53f0a76 0x6d4043841d012a) (w 0x266436c86dd0e82 0x7a422e818900a2 0x2b34589812103d6 0x14ec55e83f90e22)) (q (w 0x340028a750a7e 0x117616e82ce810f 0x1bf236cc5050d41 0xce456082ff0636) (w 0x1453d8a750676 0xfe42c1841d0e7e 0x1cc006853f0a76 0x1c4653883388dbb))))) (q (q (q (q (w 0x1d3236ec0050dba 0x2a6a39fcb1f07a6 0x7945688563049e 0x2a423a6c2dd14ea) (w 0x107428883b1063e 0x1c4c3a58743163a 0x1d340c483030e1e 0x1cfc16e83f914ea)) (q (w 0xce4179826d00e6 0xfe44fc829f0676 0x14136c53f0a76 0x156a006c6dd001a) (w 0x1a7a1d8c5ad0b62 0x2be440b46dd8cd6 0x36043800c8e27 0x32043c08906d9))) (q (q (w 0x10a405b400d82ce 0xe1c20a473f813a 0x14a404e84290bce 0xeb407f830c8e87) (w 0x4443b5430d8c92 0x5ac53c81a50112 0x26042fe86a6834b 0x1e840d2828504fe)) (q (w 0x105c27d871100e6 0x1f34267853f0a76 0xcec19c831505e6 0x210c0d2c65302ce) (w 0x1aac43b8653061a 0x7c1a4430d82ce 0x22ac246801b075b 0x126c27084f3118e)))) (q (q (q (w 0x1f340d28843089a 0x14ec27d865310e6 0x6960b3830d098a 0x694186c6ab10ed) (w 0x21e20d2c00d000a 0x59c19c81a5063a 0x227a002c00d000a 0x170a006c3d307ae)) (q (w 0x17820d2c7330eea 0x29443b5474b8f06 0x1daa3a6c43b0112 0x290c24b4a71802a) (w 0x18a4317852b0d4e 0x75417185e50b22 0xbfc4a84a758caa 0x29d44998878952b))) (q (q (w 0x27ee4fd848c94eb 0x1e8453c816b0e99 0x29d42d1826904ee 0x168c2d0886f0702) (w 0x1a2a002c167000a 0x208423b474d8cca 0x1b1a410c62f0a8a 0x182438d868905ee)) (q (w 0x7842b1855d06aa 0x29d6138826b00e2 0x4840918ae71649 0x179430385bd14ea) (w 0x215c40d87c3053e 0x1e7421d826908b2 0x63c2af4a7584ee 0x28cc05f855315ea)))))) (q (q (q (q (q (w 0x154e2a381210246 0x29541aa83ff12ad 0x7840ee855f14ba 0x21542a3855300e2) (w 0x206c3e1829f14ea 0x154e22c85a310ae 0x6cc4abc5e50b25 0x61458a81e510aa)) (q (w 0xbcc3428ad71042 0x132407c85530676 0x19242d181d509a2 0x2086355885c8aa7) (w 0x95c19c45538aa6 0x1cac3be85e304d6 0x49c52e83ff06ee 0x194442a85490376))) (q (q (w 0x1c9a53ac6970b46 0x14ec13b826b04e2 0x251c56b4a9b8b46 0x1cc39380f9049e) (w 0xce438882f305fe 0x2174388ca9b0676 0x29d42a9853b0d56 0x154e2d187c303aa)) (q (w 0x1c12393c2f7166d 0x23f24a3c26b04e2 0xce417f8a75863e 0x1ccc39389470676) (w 0x198c26884c90d7e 0x9ac2d18b389537 0x2cf40914ad384e2 0x168c5708b0103c2)))) (q (q (q (w 0x2cba56cc27104d6 0x2c9c0c28aeb81f2 0x12bc2828ad895e3 0x2b4e4998a9b15a6) (w 0x75454d885d15e2 0x168c42b881b0f86 0x2b6618f83389537 0x2b7457683d315f5)) (q (w 0x13fc585826d04ee 0x2a6c29d853f07f2 0x206c22c855310be 0x9b600288530b46) (w 0x20822a9c4cf1041 0x83429d80098012 0x214c2d186970aa6 0x154e002826d107e))) (q (q (w 0x206c3e184cd15a5 0xfe45744a9b90ae 0x14ec29f8abd04ee 0x217c5458a9b041a) (w 0x206c136883f0aa6 0x1442985a310ae 0x1f0c0ea871084db 0x131441085a30a76)) (q (w 0x154e002885304da 0x154c41f80090419 0x9b4262853b0d2e 0x2600288530b46) (w 0x1d1a2a9c4f510b9 0x154c41f820d157a 0xfe4004885f1616 0x9b4262853b0a7e))))) (q (q (q (q (w 0x214c2d1881b0f86 0x6c3c24005800a 0x2642c801f002a 0x212a002c1670009) (w 0x83626284cf1572 0x29e4136c16b1589 0x1ea4134843b0e23 0x208642d874784ee)) (q (w 0x2a0254dc5bf0d1d 0x18bc2c84a8180e2 0x2b161c085e5092e 0x24b2569c5bf0d0d) (w 0x2b1c4254add85e6 0x144104aed899e 0xfe45888a129043 0x39c3614af18a7e))) (q (q (w 0x26fc540812301c2 0x1b0c18d83388d87 0x2b1c4258af1075e 0xfe419d82f705fe) (w 0x20cc44287d90a7e 0x208442d889315da 0xcd2361c00510ea 0x14ea410c2f7062e)) (q (w 0x216c44986c315da 0x2b4c47e46c3800a 0x13fc19c826b04e2 0x2b0418e86630a0a) (w 0x198c10688ef1503 0x20cc44287d90d86 0x1b0e002885b10ea 0x290c569c6290d4d)))) (q (q (q (w 0x17941718ac50b22 0x14ac521c3810caa 0x1b0c2cf887f0d76 0x19f442d81d50a62) (w 0xe82361c00510ea 0x15c400842d06b2 0x22ac24684930a42 0x2bb61c1844d0ca6)) (q (w 0x2bc637f874f09ad 0x118a579cb4111f9 0x1aac4484afb8886 0x13dc27188009603) (w 0x2c3633986949617 0x13611a804d0155 0x224c18e87470671 0x1442d86c31602))) (q (q (w 0x2b24553848e800b 0x8d64a482ce8157 0x8b42ae86090d19 0x157a346c22f0456) (w 0x1e042f046c38a8e 0x25261eb86868e8f 0x161258fc98b092d 0x151c2cf812707fe)) (q (w 0x11345774b258376 0x1cbc1bb4aef8936 0x2cbe1c083a69653 0x2cc6210842d1001) (w 0x1a1a002c1670009 0x2a0444d4b378aae 0x2ce62678a81863a 0x226a59ec3f90a75))))))))) (q (q (q (q (q (q (q (q (w 0x17a42cc4b49863a 0x2d3600d86e09697 0x1cca5a7c6290b25 0x1cd25a8c50509fe) (w 0x24d25a9c50509fe 0x17643514b558c1a 0x179c1be859896af 0x2d6e262853e96b3)) (q (w 0xb32544c4431511 0x7c5574b5d8526 0x6c5384aaf911e 0x14ac4274a7190e6) (w 0x113424e847296bf 0x262e4c5849296c3 0x14ea5b1c52b1075 0x167c54f4b65899e))) (q (q (w 0x2d9e20d853e953f 0x2da60c0817d0579 0x2dae07f836f092d 0x2db624b862f0b2d) (w 0xeb61bd83830759 0x231a5b7c0f30691 0xd741d44b71889a 0x2dd6332868696e7)) (q (w 0x2dde07f8381091d 0x12325bcc6af0009 0xe9a5bdc37b0a52 0x2dfe1c18b7d80f2) (w 0x2e06484836d0749 0x11d41ac83cf068d 0x124c291810f01f2 0x11345bd8b71091a)))) (q (q (q (w 0xd2427083ce9707 0x11d45b08359170b 0x2dec5b88b8301f2 0x193c2508a79089a) (w 0xc7411a4b838c7a 0x11344858b82846b 0x1de25c1c64f0942 0x5cc19e87611672)) (q (w 0x5ce3b8876b0efe 0x2e1e21d807f074d 0x165c2c88263039d 0x1e5c3d28b389713) (w 0x1e843cd87ad0f56 0x5cc5c3878f8f1e 0x9fc4e4813c8f2f 0x2e1e0b58089025e))) (q (q (w 0x2a7c43e4b8b802a 0xfc1ae80131716 0x10ec03f83a90076 0x21cc5c38a709717) (w 0xd7401f803b1716 0x4c21d807f0752 0xe041bd81730f1e 0x1acc53c879706de)) (q (w 0x24220b9cb830942 0x21243cd801b00f2 0x1e421d83a68f1f 0x1e5c5b287aa8f2f) (w 0x13ec294878f0d66 0x444485848f08a6 0x5cc250864f0706 0x5ce0028b791706))))) (q (q (q (q (w 0x1e3e43e84e1003d 0x2e022a6c5b90a99 0xdc1cf4085810a 0xdb41cf4b87874e) (w 0x213c26789fa9717 0x13ec07f8235112a 0x213a4fdc48d0926 0x2ce44454b8d9266)) (q (w 0x2e342d587d3105a 0x114c5578a71002a 0x10b4008827713f6 0x7540428b870842) (w 0x2d9444a4085814e 0x13ec13b8b8d1266 0x2160428111091e 0x24cc43c8a9f1105))) (q (q (w 0x2141b7838104ee 0x128432786b30d5e 0x21600281731706 0x1a3a0b9c0f308e9) (w 0x20bc15f47d385e6 0x27ee4d2848e905f 0xd2a33dc4bd0cf5 0x198c34e4a7188aa)) (q (w 0x2e360b380849707 0x2e3e13f809b016d 0x224d5c0f91355 0x1144227834b06fe) (w 0x2a7c42a4b918f8a 0x1ca402c837716b2 0xfd42108703074e 0x1e140048b91008a)))) (q (q (q (w 0x1144227835906c2 0x132423984710c4a 0x215c40d84c509a2 0x18f425380f91502) (w 0x215c40d87c3000a 0x2a065c6816710a6 0x20fa54fc1671671 0x2de442f8a9f1502)) (q (w 0x217442b881b0f86 0x143598b8d10a6 0x1b9637287ea800b 0x1a34540c2ff0675) (w 0xb8c0f986068d1b 0xb0a54fc3810bca 0x175c1b68241007e 0x9061d1860707d2))) (q (q (w 0xcd408e82f30e41 0x2b1435380ff062a 0x1faa390c5e50ca6 0xb0a372c6e50936) (w 0x2c3c19c4b3981f2 0x16fc2ad4b798636 0x2e465668816971b 0x2e4e01686ef0329)) (q (w 0x281c141827d044d 0x14ac3534b958c0e 0x2e660e58200972f 0x2e5258dcb1b0a79) (w 0x18c5c24b9b8bca 0x13cc455848d0f1e 0x126c5b88aef15f2 0xe8a3c7c653089a)))))) (q (q (q (q (q (w 0x230431a83a90916 0x37435286150516 0x11945ca848b8aa2 0x15343e8884515f6) (w 0xfb41f382f3153e 0x13e455d8687078a 0x284c2568665096a 0x1a5c298878f1722)) (q (w 0x13ec20b8a7b0ca6 0xf1629f85830a76 0x11945ca834f0915 0x21f43e8884515f6) (w 0xbcc2de8a9f0a9a 0x199425a8abb0d0e 0xf1454b8b911426 0x105c53d86530d2e))) (q (q (w 0x14fc2c1853b09f6 0x1e0c2f1857e878b 0x2aac246870706de 0xdda245c44d0936) (w 0x178c2bf8a5500aa 0x1c1c397878309f3 0x199425a861502f2 0x2de42458b911426)) (q (w 0x13ec5608a7b0a8e 0x18c4390448b8d1a 0xb8c2c881ef0c52 0x1a9632983810bca) (w 0x13ec35283c510dd 0x160c24543c58a76 0x13cc27083ac8917 0x126c5b88a97091a)))) (q (q (q (w 0x1c8c3ba4721889a 0xbc3c7c5c306ae 0x1a1c23282ff153f 0x199425a8afb1576) (w 0x1c84421800d1426 0x2aae3e688731046 0x194c34b83c50916 0x14ec27d853f14f6)) (q (w 0x2cde59b8afa878b 0x21140068a130cca 0x209c43e87d10e42 0x2e1627d8a7b10de) (w 0x2a7e2328237153d 0x29ec5c2859d1555 0x1a941e28b8589f6 0x1a5c29f853b09f6))) (q (q (w 0x3d41e543c58ca6 0x9041618b3101de 0x72c0fa86311392 0x16440f781f30392) (w 0x194c1c085e505c6 0x90656388870fb6 0xb0c1d1819f0809 0x119414580dd1182)) (q (w 0x1545944b9d8c2a 0x2de42bf8a550e0e 0x17045ca85d90a8e 0x194c56086870b7a) (w 0x22143ec87db0cca 0x2e7e27d8417110e 0x2e7c50983d31719 0x151c41988850d2e))))) (q (q (q (q (w 0x2bea5c6c53f0a76 0x2cdc4254b9f8aae 0x1c42563c665158e 0x284c20d87a9050e) (w 0x221434b8417158e 0x227a388cb8d1066 0x14fa44fc5bf06a2 0x21fc388c53b0e22)) (q (w 0x1aec1e288750482 0x14fa120c2db0a62 0x2b9413c43c5967a 0xc6c0e082cc958f) (w 0x28dc0e182d095cb 0x2cde38289bf0d92 0xdda120c3c50481 0x13e25c6c57f0386))) (q (q (w 0x1ccc38187810e52 0x15fa27cc5470b3a 0x2c6c5d0c3fb07ee 0x151c5bc84f91637) (w 0x1a9427cc8450b3a 0x210c40b884716be 0x236438046a58d2e 0x1a94226849b08e6)) (q (w 0x83426784d10992 0x1aec16d8241098a 0x1b92120c1670a62 0x122a352c4c5099e) (w 0x13ec52187f3170a 0x1a5c1e2853f0a76 0x1a9400287f10ca6 0x143fc85310d76)))) (q (q (q (w 0x1b962f18a548d4b 0x209c2888b790d89 0x178a1dcc7b70772 0x279408e45118ef6) (w 0x5fc0e486310b72 0x2b14171859101fe 0x1b1632983810bca 0x2e7246cc2750675)) (q (w 0x1a1c2318551069e 0x199425a82f3108a 0x284c55d872114f2 0x122c1dc887d0fa2) (w 0x2b0453d868d0b06 0x14ec27d853f082e 0x13ec3628b851556 0xf1453d853f0a76))) (q (q (w 0x29ba1dcc6530d2e 0x18c44e482bf058a 0xb8c2c881c90396 0x1f0432983810bca) (w 0x205c42384f91092 0x13442648a971086 0x1a5c1dc84c5099e 0xafc077834c8773)) (q (w 0x72c31889c9058a 0x179417185910392 0x1c42171c6530702 0x21fc29f820d167a) (w 0x221c43a820d05c6 0x1232106c3b90fb6 0x83435242e38a42 0x83629886bb0482))))))) (q (q (q (q (q (q (w 0x832120c2330329 0x17942c8420d82ce 0x122e3298b448773 0x13e61a980e708d1) (w 0x182435385d90b01 0x164a346c68b0cc2 0x1a5c2c886a5943a 0xbf434446c58c96)) (q (w 0x1c861af81ac8e23 0x5640ab82650149 0x2796206838c814b 0x1a8254bc63b08e9) (w 0x1645224aab89f6 0x2aee2e4856a948b 0x1c8259ec4fb11d9 0x29242b6472186c2))) (q (q (w 0x1af438d8356968b 0x2e7604580ba970b 0x15a25d1c44f08ed 0x164a5d2c5cb034e) (w 0x15a2099c5910266 0x152c4ce4ba78a96 0x2eae22684929753 0x11c25d6c0ef0ecd)) (q (w 0x2ec62538baf8e42 0x2ece07d80f30ecd 0x2ed6326854b0265 0x11ba200c401080d) (w 0x128432f4407889a 0x128c1af846e976f 0x2ebe2518bae9773 0x2eb2529c0f514a5)))) (q (q (q (w 0x13f429d4bad81ea 0x271c19d4bbb8992 0x7045394bbd85fe 0x29ce16982cf150a) (w 0x2efe25784b508c9 0x2f060bb81790599 0x2f0e1a1834112d1 0xcfc1a180e908cd)) (q (w 0x2f1e2a58634978b 0x11ca5e4c31d1075 0x18ec5e5c46f007e 0x2f3e0dd82d0979b) (w 0x4725e8c4cf1599 0x2f0c40d4bd382ce 0x2f5e5e8881697ab 0x11c25ecc9691035))) (q (q (w 0x2f625edc0f706c2 0x3dc19e4bdd8936 0x2f2419a4bdf81a2 0x2f2634a82f30d56) (w 0x2f761a1834117b9 0xb0a5f0cbdf08e6 0x10dc2a14be38342 0x9ce328827297cb)) (q (w 0xd042f18589104e 0x1e0c41d83450766 0x20ac3db82750e0e 0x2f863208be08767) (w 0x17c45f3c37d0b21 0x168c2af45f18ca2 0xd0c1a0894097d3 0x2fb61708abe97d7))))) (q (q (q (q (w 0x18525f7c3450686 0xd141a18bf1851a 0x2fd6212854297e7 0x2fde2a1842b0029) (w 0x2d0a5fcc51717e9 0xd042414bfb8caa 0x19445cd4bfd8686 0x7c00a833c9737)) (q (w 0x2066323881897ff 0xd1419f818d17d1 0x300611f81aa97d3 0xcf2470c65511c1) (w 0xaec15f81a90532 0x30161af84749807 0x301e32a83811711 0x126c604cbd7103d))) (q (q (w 0xe041d24c0b893e 0x2bbc0a988e0981b 0x11342ce88270936 0x225e320889682a7) (w 0x28025c5cb871715 0x2a4c09b82c30c62 0x4de0d4864706d6 0x5b424f8bf917ed)) (q (w 0x2f44262881f0a36 0xcf409b88171722 0x2f0c40d882d0256 0x34407a833c826f) (w 0xdac4144137826e 0x11345ef812b067a 0x1ffc5e288170c8a 0x4de5e1881b026e)))) (q (q (q (w 0x7fa549c49b1035 0xb4435381b30bfa 0x2a4c45f80ff02a2 0x61441d8b630ca6) (w 0xa8c33086630fce 0x11340a986150f32 0xa3417e8bc5102e 0xcfc1a187ff05b2)) (q (w 0x2f0c40d8657068a 0x4de09781371046 0x4dc5e18b711035 0x5b45f24137906e) (w 0x131440f851b02a3 0x4dc40b8b9117a2 0x4de41b8bc31036 0x54e5e1849f1035))) (q (q (w 0x2f0c40d8c0b026d 0x4ac19e4137906e 0x152c49c4137826e 0x2f2c24c8bd89527) (w 0x2f525f2c3430682 0x139c5f28bf7889a 0xb6a273c33d0c82 0x2f9615f82c3033e)) (q (w 0x195c5e287ff061e 0xd0c54386330c3a 0x238a543c817067e 0x189c14582cf01fe) (w 0x1ab441d831d17ca 0x190c23380dd061e 0x2f145e187ff1036 0x2a1c32b833f0686)))))) (q (q (q (q (q (w 0x4dc273881702a6 0x2a42273c12b067a 0x25bc471cbef045a 0xc74543c339066a) (w 0x2f143558be59076 0x59c33e882b0f6e 0x13d45fb8be097df 0x139c40f8bef102e)) (q (w 0x3745e94137826e 0x113427a8bca89cf 0x18dc5f5881b093a 0x2f86354883b067a) (w 0x1eec2528bdf0f71 0x1ee45f0881e8f73 0x1eee5e180048f73 0xb0c16a81a90fce))) (q (q (w 0x18dc187882f01ea 0x2fae5e2881697c3 0x1ffa5f7c31d0665 0x1ee419e8be117d6) (w 0x207a3dcc1371066 0x4dc41987b90d6a 0x131427a8b908f73 0xb1404287e697c3)) (q (w 0x206c0b380f51806 0x51c0a48490810b 0x15b400a803b0a52 0xb543f380050ba6) (w 0x206c04282ab0cba 0x3d4318882d1786 0x189c31986b5103e 0x18b41878be10d2a)))) (q (q (q (w 0x4bc3dc80d90c6e 0x21619e81371066 0x366248840d0925 0x526327849d0921) (w 0x121a3dcc0e91165 0xc7419a44878212 0x216095808497c3 0x2fae23983e708e9)) (q (w 0x20cc31d8bdf1189 0x2f625efc33d026e 0xd0c1a08bdf089a 0x2f7c24e8bd897bf) (w 0x4dc41983430682 0x21441b8c090256 0x2f6613b8338810b 0x2fca5efc3811211))) (q (q (w 0x13142a14bf78cc6 0xd0c1a0848697f3 0x121c28d881a890f 0x1ae40424c0389f6) (w 0x1242042c1371066 0x6a09bc48d00c6 0x123a604c431084a 0x303e0888c0b8712)) (q (w 0x193c226849d026d 0x207c2678b909823 0x20dc60888170d72 0x2d245b14c138d66) (w 0x304e6098c1589f6 0x20da60bc2870401 0x304e0428c130d66 0x123c20484530035))))) (q (q (q (q (w 0x12841d389090926 0x165c02c80610c9e 0x306e03084929833 0x2f52362c5e50d89) (w 0x4241674c139826 0x307e1af8566983b 0x2d22610c1090241 0x1aac41b4c238a06)) (q (w 0x11344144c2597a2 0x30163228c04984f 0x11cc2628b3d0a75 0x20da614c49b089a) (w 0x185c3208137182a 0x59c226849b1852 0xcd458288e29853 0x238e41587b70672))) (q (q (w 0x20dc471831d15f9 0x30a440b8bd1178a 0x59c5e1881b010a 0x2a92471cbd301ba) (w 0x113424d8aa58c82 0x30ae59e889a9853 0x198c61582c70c29 0x14a400d8c29106e)) (q (w 0x20b424d88ed0982 0x2f92163c3450686 0x1edc5e88bc5184a 0x238a5f2c1671056) (w 0x2145e1881b058e 0x1c4a612cbe5102e 0x2f94612883b0ca6 0x2f0c40d88e301fe)))) (q (q (q (w 0x13dc4b58bc88e27 0x205c5e287ff0c86 0xc7435d85cd058e 0x2d8c294852b0036) (w 0x59c38984fb0982 0x304c042882d11c6 0xb1e5e1881b0a62 0x29fa260c4210751)) (q (w 0x13145e1881b089a 0xe0c24b47138a76 0x20ac3db8a8691c7 0x18ac09b4a7f863a) (w 0x127c4764a878c42 0x2f0c40d8b638a36 0x216163881f010a 0x150a163cbf71075))) (q (q (w 0x13a45c84be58856 0x1cc0914b91898a 0x10dc601854297ef 0x11ca0a9c15302da) (w 0x2bbc4134c0388a2 0x54e5c881529827 0x2e46416801b17fd 0x15b25ffc4511809)) (q (w 0x14742a14c258a96 0x30b61be839e9857 0x30be32a83810b31 0x30c6276816d0a85) (w 0x20da619c31d059d 0x137426142c7858e 0x30de0b387b8986b 0x2e2261cc2fd0545)))))))) (q (q (q (q (q (q (q (w 0x30661c0864f1832 0x242c5504c3b8a96 0x145eb844d180a 0xb5435987e7106e) (w 0x54c40f863d0cbe 0x2f5e250864f08f6 0x1ffc35786b3058d 0x2ea163cbd517ae)) (q (w 0x2bf25ebc435011a 0x2f4441b816714fe 0x29fe5e28153103e 0x2b1a57ecbdd16e1) (w 0x205a3dbc82b0f6e 0x29da563ca7f15fa 0x2a84563833d0532 0x29fc40b844d010a))) (q (q (w 0x2d6425d801a94ef 0x2bbc0e5847317d6 0x16744138bdd0caa 0x20b40d088230abe) (w 0xb1c4198345067e 0x2a860c2844d0c92 0x1f9c3dd8bdd1809 0x11340a9881f1542)) (q (w 0x2a8653b8a7f102e 0x1c845ee83830749 0x205c3f387bb034e 0x29dc0a9881f14fe) (w 0x209c5ee88e0958f 0x684411855f0b3a 0x48c07f8069158e 0x61455080dd17a6)))) (q (q (q (w 0xb1c4198345067e 0x11340a9881f02ce 0x130a413ca7f102e 0x2e4426284fb150e) (w 0x105c210853f0a7a 0xe0c03d8909074e 0x54c40f808517ba 0x59c53f8817089a)) (q (w 0x21653b8153103e 0x1c4c31184fb026d 0x1eec5ee835f1272 0x59c41380850fce) (w 0x11343248153103e 0x2f5453b8a7f102e 0x171c27a8bc8810b 0xeca389c6450cc2))) (q (q (w 0xece0ff87b70366 0xc6c13481850456 0xcd419d82a3062a 0xbf43318667182a) (w 0x29fc40b8713106e 0x2fcc33082d902ce 0x54c40f8bc31036 0xb1c04287ff051a)) (q (w 0x6441d947b783aa 0xc5418d8269030a 0x305419a833b0546 0xa3417e86630cce) (w 0x304a1d9c1d50cc2 0x156c5c8859d0a52 0x256c5e485bd0b9a 0xecc41b864109ea))))) (q (q (q (q (w 0xd1419f87b71046 0xb640b38a7f102e 0x2f0c40d8bf30cc2 0x2143ff8153103e) (w 0x247a1d9c2c71066 0x1eee17e87b781ba 0x1c4c24d8837180a 0xecc3f38be91046)) (q (w 0x2fcc5e1881b089a 0x205c0b380850ffe 0x20cc0a9881f14fe 0x24ac29f4085858e) (w 0xd7c1cf41538246 0xece1bd8421058f 0x2622203c35f080d 0x30042b3471388a6))) (q (q (w 0x209e30e862f0ada 0x178a495c5cb0ad5 0x13ec2a1498984a6 0x29fe262869494ef) (w 0x15a211ec23d0355 0xbf419a4a878b96 0x2e1c1f4836c9543 0x22dc1684ac7873e)) (q (w 0x5400f877095fb 0xbc25acc8490036 0x26044e482f1864a 0x2e46142827f044e) (w 0x123c248838b14e1 0x25c4784a718caa 0x2fc4a848f18716 0xb3457282d1062e)))) (q (q (q (w 0x68414b82bc9793 0x72413e820497ab 0x103c02d838c97bb 0x16425f4c39f0752) (w 0x12bc1de4bf38ca2 0x19543a94c0187ba 0x179432885988ea7 0x29d61908a749827)) (q (w 0x80a60ac0410355 0x297a61ec20704b6 0x3e41604a5f8846 0x89c1848b0c987f) (w 0x38c07586ca961b 0x310626789cc81d7 0x310e08488b7059d 0x34e06982ad0539))) (q (q (w 0x101a14ec7bd0549 0x114c17142ad8c8a 0x139447442e38ca6 0x1ef625b866c880f) (w 0xc0415182330d1d 0x85c10f831291d3 0xb4402a8482842f 0xfdc1bc4c45821a)) (q (w 0x312608482d0988f 0x30e2625c9350fc1 0x22720bac17502f2 0x5d43d94c398a06) (w 0x1ece4b5869482eb 0x2d605c81390169 0x36a09cc49b16e1 0x16f42ae496b8c3a)))))) (q (q (q (q (q (w 0x293e1c08a4e96e3 0x1104626ca7f08c5 0x23964728480989f 0x178420e87450f01) (w 0x14ec1ea869d0d7e 0x314628181670a7a 0x2272629c54b0915 0x5dc6244c558212)) (q (w 0x126c6024c4982f2 0x1dc4784c57889a 0x2d0e2a58b4291e3 0x31663558b090fc1) (w 0x5e40bb86af1895 0x316e31584969897 0x140c34e4c5d8d4e 0x140c4774c5f8cc6))) (q (q (w 0x318e0848c3898c3 0x14ac562c6531589 0xb4407f8c490f86 0x2c243f0817902ee) (w 0x1874317831098cb 0x167424b87af0f96 0x16242c0836f0b42 0x5ec0bb85d90bf2)) (q (w 0x15b2188cc4b0fb2 0x16843d781a10722 0x124424b836f0b0a 0x1864314862b041a) (w 0x1f740bd83110d4e 0x1f0c295865318b2 0xc5435887c71892 0x5dc16880ff1782)))) (q (q (q (w 0x1f6458487e102f2 0x31943e741779896 0x7245a5417782ee 0x5d60bb817482f3) (w 0x5de322835f08ed 0x5ee0e583850b2d 0x24f2106c4cf08c9 0x37450c431185e6)) (q (w 0x1f0e13d8a268f5f 0x25e226bc3d509ad 0x182c4a047c78a06 0x14f23e5c6bf07ee) (w 0x59c19d47cf882e 0x31640ba87dc8fb3 0xd161a2873a82eb 0x52239dc63b16c1))) (q (q (w 0x126c1564149889a 0x1f7625187e8855b 0x29723f0c6491469 0x167452a47e98b3a) (w 0x28662ce8b46927b 0x2eda099c64d0265 0x19145dc4a358c9a 0x2d1e2508bde9613)) (q (w 0xeca478c11111e1 0x16b460043b38936 0x2d863238bd49697 0x227a5dcc59d1629) (w 0x3c0d8489f89a6 0x2bb624d8aec8363 0x2f624d5c6491355 0x167c0934bc182c6))))) (q (q (q (q (w 0x2f562cf86c2824f 0x16562ca86230b31 0x2c420d8c07b0361 0xf5455e459989a6) (w 0x160e1ea8582957b 0x21ba006c4d30019 0x1ea2588c5a10b46 0x1e8a5efc7f90106)) (q (w 0x20d2600c7a10b3a 0x28c2624c7f900f6 0x63447b4a31819e 0xf9c1f581429897) (w 0x131c26683bc98b3 0x25862a3896098cb 0x25825a6c01f1699 0x28cc4a84c678b3a))) (q (q (w 0xa8c12582dd017e 0x257c16881e5054e 0x25460ba81bb051a 0x25440f2822d0545) (w 0xa9a4a8c1bb051a 0x2141468951004a 0x151c0dd859f03ce 0x1df42f14951831a)) (q (w 0x31ae0c982a698d3 0x31b60de806d03cd 0x1dd25c2c1751709 0x40c2414c6f8e8a) (w 0xb7c1664c718892 0x27042c04c7385ba 0x31d6126824b1383 0x2bd263bc109023d)))) (q (q (q (w 0x5d40918121017e 0x31ee081848098f3 0x143263ec5a30ff9 0x223463fc7030eb2) (w 0x3ec5b74c819076 0x11dc1c8847296df 0x114c24b4c8396de 0x132c2314c858ca6)) (q (w 0x5d43658b85077a 0x42c14a82d0990f 0x134c4d684629913 0x1a2c0178a949917) (w 0x2a560ba846508c6 0x662646c22b0331 0x42457e41998dda 0x32462f986a6991f))) (q (q (w 0x19442cd85b71455 0x156c11985c48b37 0x82515c60f0abe 0x1e9c00d8015003e) (w 0x325627786949927 0x1a2a25ac4b50e6d 0x58c46c473785fe 0x146c0878a70992f)) (q (w 0x28ba64cc01d0022 0x1a72517c6550702 0x1a7a64dc6690a0e 0x1cbc1bc4c9d916a) (w 0x141c28488fc993f 0xa3c4534ca182ea 0x186c31784769947 0x14f41ea853a88ef))))))) (q (q (q (q (q (q (w 0x259e2ce896687ab 0x288a4cfc175133d 0x5d43ea4a2382ea 0x6de0ba81b68fab) (w 0x1af240ec1751039 0x5d436046bd82ea 0x24160ba89048d83 0x2662365c1750d95)) (q (w 0x5d4364499982ea 0x1c160ba87048d93 0x26fa383c1750e0d 0x5d436349bf82ea) (w 0x1bf60ba86fc8d8f 0x2c6210ac1750429 0x5d45794b1982ea 0x23f60ba88fc95e7))) (q (q (w 0x2a424a3c175128d 0x5d45954a9182ea 0x2bde0ba8af69657 0x2aca57ac17515e9) (w 0x5d451b4ab382ea 0x2cde0ba8b36946f 0x2f22539c17514e5 0x5d453a4bc982ea)) (q (w 0xa760ba829c94eb 0x1d9a075c17501d5 0xd841d2417581e2 0x1b2437c81c4994b) (w 0x135c3988750994f 0x214c549885489af 0x32a636487048ea3 0x23f2655c9990ef9)))) (q (q (q (w 0x181a656cae904ea 0xf6c2e245f78bee 0x6342a389610aba 0x8fc11c8606995f) (w 0x1d435e86ce9963 0x65c36486f08d9f 0x192c32688829967 0x5400d87888c97)) (q (w 0xef265ac867003e 0xc5c4a34cb78d96 0x160265cc3350676 0x51a65dc2d10c22) (w 0xa9a0a6c145029a 0x16fc47e4cbd831a 0x1a2c34786670cca 0x26ce0bf89b2997f))) (q (q (w 0x1d3c26a4cc18b2a 0xb4659474f8dfe 0xa8a659c2a3054a 0x13f439a4cc38322) (w 0x9342f04cc58a02 0x33261468c1c998f 0x307a665c18d1335 0x307e2dc85b50c8a)) (q (w 0x1642666c5031135 0x16e42db859300ca 0x1cd43958378999f 0x334e0dd82cc99a3) (w 0x334a66ac1bb03d1 0x288c34f4cd3851a 0x3366074811e99af 0x336e3278639176d))))) (q (q (q (q (w 0x25b266ec1bb191d 0x1a6c1694cdf8376 0x338e1b7859499c3 0x140c42484a310cd) (w 0x339608484851252 0x2bda64fc6cb193d 0x1c1c3a54ce78892 0x33ae44b888a99d3)) (q (w 0x272a667cccf039d 0x164c2c881b306de 0x16e45fd885919db 0x30542b34cef8b6e) (w 0x16d410e8c158ad2 0xbcc1614cf18b72 0x33d635c886699e7 0x110431a86491091))) (q (q (w 0x33de2dc85bb087e 0x164a67cc38110b1 0x16dc2dc8ccf999e 0x27c44244cfb8442) (w 0x13ec0b0854309d2 0x216418e8b490672 0x9a41b78cfb0caa 0x1ac444786b71116)) (q (w 0x88410e8289087a 0x13ec0b082ea99f7 0x2d24030805d0672 0x9a42ca81cf063a) (w 0x1ac444786b71116 0xbaa67ec2210b6e 0x216202fc06300be 0xdbc447865519ca)))) (q (q (q (w 0x119c01881e285d7 0xef436580e700e2 0x40c08385090a0e 0x11044948c8b08fe) (w 0x20b42d584a31092 0x6cc67c836f0cc6 0x33f467d82eb0b26 0x1adc358888b111e)) (q (w 0x1fdc13485b90b6e 0x228418f8c5085d7 0x216428189410c16 0x15cc447838106de) (w 0xa241758867014e 0x253a053c221043a 0x73c297806100ba 0x16545f986550652))) (q (q (w 0xf2411285b70b22 0xa2417585b9079a 0xd22175c221043a 0x8d21e4c03f01a2) (w 0xbaa1e6c5030212 0x194466740a7814e 0x16e42db80a705d7 0xa1c3d340a78442)) (q (w 0x23ac2b4452f82d2 0x16d4112822110e6 0x59c19c48eb8b72 0x9a44c6888e929f) (w 0x278c166498d90ce 0x1a9c18a894e98a3 0x16ec433898d0ca2 0x1c624c6c2690b6e)))))) (q (q (q (q (q (w 0xbcc15d80f501de 0x194435383150666 0x72c13485b70b76 0x333e05381ed03e6) (w 0x164406880f50691 0xaec15e861702b2 0xbcc145816101fe 0x2fbc49a833905a6)) (q (w 0x333c4478329063a 0x6cc0e581f303da 0x89411087d70b6e 0x29e05382690b72) (w 0x424068ca8d12d1 0x223c42c831d03db 0x1654328865506de 0x16e42db80a70b26))) (q (q (w 0x164c30b8c94814f 0xbcc17e81b31116 0x16dc2dd833312be 0x7ce13485b90b6a) (w 0xc7444786510d4d 0x2a362db85bb062a 0x263405381f3101d 0xc7447340a7951a)) (q (w 0x223a0f9c651111e 0x16dc2ca48e79296 0x6cc5f988e6931b 0x13ec2dc85b7131a) (w 0x163c67748e7814e 0x7cc2c9458f91ce 0xdbc1c088590b1e 0x16dc05384fb11ce)))) (q (q (q (w 0x58c3d340a78b72 0x163e19c81f3850e 0xcea473c269063a 0x7dc16141f383e6) (w 0x42408e80dd057e 0x7cc4c6c2f3065a 0x194c42c862704d2 0x163c30b88e7111e)) (q (w 0xbf46754a8d84d2 0x32562da85bb05e6 0x1d242868535197d 0x120430a8371096e) (w 0x70c4cc84490906 0x26fc2a3882d05a2 0x16ac37e8759042a 0x4341658bc8997f))) (q (q (w 0xc5c0c88193197e 0xccc19d82a3054a 0x2b94134882d0b56 0x2f26053887d051a) (w 0x118c01780e31331 0x11042628c45117a 0x26fc44588490d2a 0xbec17e82f5192a)) (q (w 0x16ac2dd8bc905e6 0xa34572882d0b6a 0x2122071c0a710fa 0xbf464a888b189e) (w 0x6141a782a305e6 0x38c43985690ace 0x2164546880f051a 0x185c473888f0ca6))))) (q (q (q (q (w 0x38e2dc85b50b76 0x228a546c18512a9 0x131406e8147050e 0x222c18989cd1442) (w 0x191431f834f1092 0x58454685690ad6 0x16d4112821d0676 0xc4e14f82690b72)) (q (w 0x1a541a784c51369 0x222c424863f0ace 0xc4c17982fd192a 0xc4e2dc85b50b76) (w 0x2412451c6050751 0x59c08e8b1b1432 0x20b42d5849f10ce 0x29c43e85470b3a))) (q (q (w 0x2f264168ada951b 0x29c43e81671635 0x2f262218bc8989f 0x2f2462786b710cd) (w 0xa84233846907ba 0x151c2ce855f0ab6 0x222c17d80a710fa 0xa8664a884905fa)) (q (w 0x2a2c1b78a230afd 0x1e9c447839f02d2 0x20b414386ab0c0a 0x29c43e85470b3a) (w 0x23f25e4c351069e 0x2c6c23284c70636 0x3a40b38a8d0672 0xd4435b88671792)))) (q (q (q (w 0x222c42482a106a6 0xbec17e82f5192a 0x1674134882d0b56 0x21f418988730a8e) (w 0x2e5c44742a1814e 0x14643534a8d863a 0x223a28cc5b70b76 0x59c433851917de)) (q (w 0xa84199833b062a 0x223a150c0e304d2 0x222a28cc31d0d62 0x146419982fd0d6e) (w 0x14bc19c451984d2 0x14be28c886704d2 0x41c0758bc908cd 0x110444e8c650956))) (q (q (w 0x222c4248b1b0a76 0xbf417a8c95065a 0x195c41685ab05f6 0x29c43e85470b3a) (w 0x223c35384fb10ce 0x16ec2978315063a 0x21cc42c85190b6e 0x1f6415080e30626)) (w 0xa86134851910ce 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(4,981902380337037398),(6,68725181653069),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(38,151043193563002863555249766407),(47,9371945897974813687943),(66,67),(67,564564738657337358001124933777),(68,936845490254913669),(82,67102983767830900373586054),(83,15772475569),(85,74961370777932934717407352),(90,7674638250120938897544),(96,10404378035472652779547),(99,155037179535383),(104,47833453936662),(105,102266997989525),(108,9076770979996205965462),(113,135805458063529),(117,15089819494550180372486),(146,8523259942),(147,60480052568105),(152,1126021967399051411),(153,1121527164602957921),(155,9076798002144061571207),(156,118211795656837),(164,1121518367436087446),(166,1004423675800354956),(168,123709958095064),(169,7969876198701979140116),(185,73752444949314404689027219),(186,7859069662060277170216),(187,1031445275242807444),(188,1108012515215138985),(189,1108012517094137991),(202,10773132750418941878276),(203,10773348923201055662084),(204,14315123789751604518916),(210,269902968788186869195566759980),(213,810742502202318980),(214,1026915284316102788),(215,1026919682362613892),(216,8523422683936004055175),(219,2150190453584585897409895756611588),(226,10847144907794660253702),(231,95668787273862),(232,126455112851590),(233,126455515504774),(246,5839044670),(249,1058443230553014320),(262,563003285440184340),(266,1806001728584532012),(267,138551150149807),(282,8523595798),(286,810740302977540228),(288,10773389459995748507652),(296,3355828239),(298,990910679573176468),(310,9150521906049252991096),(313,1148555359436914878),(334,2150098844208105591415719610859524),(336,1058443230553514037),(342,125908847091925),(349,846777897163456660),(354,846777897163497605),(355,1031443076219535558),(369,1148538315999994054),(373,77077802709084616827191464),(374,136903627808952),(375,436895898602676292),(376,1148555356550946997),(387,9335106447525834768546),(388,1139539361270186146),(390,140203034378340),(392,103913848479780),(414,80273342496835),(418,224307217989731),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(426,1459212463857246212),(427,1459221259950268420),(438,1026937276964839556),(443,1468220762757849094),(444,1468229558850871302),(454,1035945575865442438),(470,70730204196258027511496836),(472,58830852235332),(473,125908511531215),(476,1148553160413692102),(478,15053020595190753755202),(480,923326993851793540),(482,53332488609824),(483,932334193106534532),(484,7342691439533838475398),(485,986377388634980484),(486,8523620439),(487,119860593524899),(490,53332622811168),(512,38387453479846891496267846),(514,968383332164452484),(515,9003024536647971258573),(549,14351972260597132320786),(558,33539064479766),(568,990910679573102740),(571,1022438075987951764),(572,9261364524272049627284),(579,6308945987),(581,140203236540631),(583,999917878962077846),(586,140202229817479),(602,14757823148216879308818),(608,118761148940424),(619,2515281262251981731508037960171586),(627,10000015382),(636,55531511914501),(648,1765480330611507246),(676,2751725575),(678,15436906723),(681,995413179688255574),(693,129757741613220),(695,9335151505515361108132),(696,130857387319462),(705,563007134804615245),(710,1121526064957112484),(711,1058443230553030704),(714,130857387475110),(716,563007134804648013),(717,631419243840446821342454792354),(737,1639370194458083372),(738,1639378441399271468),(746,1139536614974136484),(747,1135037413527748780),(752,1648378493358686254),(753,1648386740299874350),(760,140203236540623),(763,76775497444674020832575662),(805,136905774579814),(822,15053110685878018850874),(829,1144052860663341242),(838,42374132388109497791028127430919815206),(850,75264709141078651300274302),(862,1751936540138848260),(863,572024229395554336),(864,1769950938648330244),(865,468430992873914404),(866,140204444541154),(867,1751958533056086060),(868,1823994134176776196),(869,1842008532686258180),(870,9187509997278986576008),(871,19948751844240868136501252),(872,3252489),(873,3285257),(874,3318025),(875,3350793),(876,572024229395554366),(878,69826370846779),(879,3350799),(880,108312969494662),(881,108864805675144),(882,906210193757602915668940144678),(883,3318037),(884,3318043),(885,3350811),(887,3252517),(889,3350821),(891,3252519),(893,3350823),(894,1769972931565568044),(895,14352044320389790793794),(896,9999482902),(897,14499618272979467206722),(898,1819512527466643500),(899,1842030525603495980),(904,68727664902197),(905,1108005919353659542),(906,68916594074378699415814276),(907,3350845),(908,129202415255684),(910,9003002017000365523125),(911,3252549),(912,959375034069352613),(913,3318085),(915,69827377455136),(917,3252551),(918,3318087),(920,14794766178158820032578),(921,14942340130748496445506),(922,14610298737421724516418),(923,68727664771117),(924,15052948535398095282194),(925,1121517267924459668),(927,932341890627543180),(929,127008023109777),(930,3318097),(931,1819515279198765102),(932,14757962780698666025018),(933,1837529677708247086),(934,68725651497020),(935,262472305979671137239970709570),(936,7896165820435117408342),(937,127008023158934),(939,12684083232),(943,3318111),(944,80273342496875),(946,3252585),(947,756685010740740136),(949,1026900988382969956),(952,954843394345042004),(956,1134987379439861884),(959,1143994578694602878),(962,963850593599782998),(963,1035908187637710950),(964,1008886589873487968),(965,810728206269186100),(966,3984965149811403989012),(967,4021840609817492029444),(968,3984965149812410720297),(971,118760544542855),(972,3837377668281373466665),(983,990910679572062229),(985,626471413061253009550160412734),(987,9999712309),(988,47834460495904),(989,10000244789),(990,15053110685878018891834),(991,3837107435808439205893),(993,7674633757517434462344),(995,69825498677335),(997,4685909891720273322016),(999,114905475432480),(1001,103912238317660),(1002,2150098844208105591415721020260358),(1004,6510051376),(1006,125909182619784),(1008,990910129817288885),(1012,544992186539229222),(1024,1117012568181407864),(1036,8449437547607555735699),(1038,17282012711237326575327518455906025508),(1040,8389091360),(1042,4612172464368527114300),(1043,8449559153044570308740),(1044,9002979499002228670612),(1047,9002857885867424759941),(1048,1747442840008957956),(1050,1116972980930379896),(1052,614087176374680818892150145172),(1054,4612172464368527310884),(1099,1139548160517644476),(1100,46732801212438),(1101,69827377741886),(1102,51682885672982),(1103,68726255427661),(1104,69825297276990),(1105,118760410587272),(1106,1103494072113733764),(1107,46733271146546),(1108,5704745013),(1109,1148536666665402575),(1110,468430990793293846),(1111,563003286044123168),(1112,12818104342),(1113,5838733332),(1114,8254898198),(1115,51682885394454),(1116,29139205685253),(1117,4161183766),(1118,50583374045204),(1119,9408839395470833500310),(1120,73751411787513494880026761),(1121,123709488226454),(1122,9002984002601855647877),(1123,972894631594729605),(1124,1067469668241670228),(1125,9187586568370605433001),(1126,134702322122872),(1127,495453140528439366),(1128,977380083239649332),(1129,9408695258289840373902),(1130,12950091770787864870978),(1131,11208220725),(1132,32988368994321),(1133,7932847631706153353351),(1134,1139544861513105604),(1135,1108012517094514854),(1136,1040450275608510614),(1137,9076798001593969721479),(1138,572017632124526614),(1139,129204495917183),(1140,563000534513369133),(1141,1099007513842753636),(1142,122060287959175),(1143,8523825246),(1144,1040449722765156487),(1145,8412724170455587283040),(1146,9113790554088039424148),(1147,3557064724),(1148,136905774579798),(1149,139104663568468),(1150,262470492037476332793191841836),(1151,1148549309102653602),(1152,1098981675520925843),(1153,9002970478057333629075),(1154,262468981064678267941168398340),(1155,136903559987286),(1156,118761014739080),(1157,1108004270019068039),(1158,118761551667347),(1159,572010484829126688),(1160,69219120699700039325655188),(1161,101166412488840),(1162,47834460618772),(1163,69825498669118),(1164,46733808001044),(1165,1040432680804884615),(1166,8523137046),(1167,4026966036),(1168,74357940935342691024781490),(1169,8449599696438547349637),(1170,118761551667348),(1171,68725651243059),(1172,47834460635158),(1173,125907236135076),(1174,69827377725500),(1175,136903425769556),(1176,14966317178),(1177,8523218976),(1178,8523235366),(1179,69827377725493),(1180,125909249728676),(1181,74357940935341590908985522),(1182,544996034964398118),(1183,118761014722696),(1184,572010484829143110),(1185,13540387581146570522690),(1186,274854729019115366590001463342),(1187,1819512527466668073),(1188,563017029805285453),(1189,8523595814),(1190,69825498636326),(1191,6510067760),(1192,477438192128532521),(1193,130300517498933),(1194,4026966052),(1195,1148553160413692070),(1196,554002134774620196),(1197,16980336855),(1198,9335151505515361181892),(1199,4161183782),(1200,3837386693623106936873),(1201,81919790981188),(1202,130300517498972),(1203,36573991003988746929086532),(1204,5839142982),(1205,9039706321523815121043),(1206,3837377660034230853670),(1207,8523227183),(1208,11208220722),(1209,90713266470932),(1210,11878760480),(1211,68725651447861),(1212,6510329948),(1213,1099004218328064196),(1214,50583239802933),(1215,68725987065941),(1216,1148555905367113890),(1217,68723033899040),(1218,6308945990),(1219,69825498636358),(1220,1648386740299874343),(1221,74356907868128918664118280),(1222,604169449632441256410144563261),(1223,11879309409),(1224,114905475416096),(1225,69827377856604),(1226,73752924623181822760534108),(1227,8389304373),(1228,1787965337157812228),(1229,414377898519330836),(1230,1121526064957112516),(1231,38387896255756103330676780),(1232,563009333223538710),(1233,22542136033297),(1234,10133946406),(1235,74357940935341591244529842),(1236,3557081110),(1237,70730019589193056174588066),(1238,563017029805252677),(1239,71939793922975487207579680),(1240,9194176534),(1241,8634116660276118233255),(1242,50583239688245),(1243,5704687652),(1244,67623992074260),(1245,6641584539998488272936),(1246,136901278285876),(1247,1783483730447679532),(1248,495453140528119846),(1249,9408965512754617892927),(1250,68726725247027),(1251,68725651152941),(1252,1053946228801650850),(1253,5839044646),(1254,563000536661000252),(1255,139654687867004),(1256,16711139452),(1257,1126021967399051474),(1258,140202498285778),(1259,1139544861513105572),(1260,382843355278901268),(1261,936845489248239752),(1262,9002839869819446468756),(1263,46732801359908),(1264,6510329936),(1265,69825297104947),(1266,1035950524204638342),(1267,13355376722),(1268,13355376725),(1269,9002984002601855647837),(1270,563003285574426677),(1271,136905708183736),(1272,5839167558),(1273,9408965512754617868478),(1274,1148553160883396798),(1275,68725986992181),(1276,468429889805295621),(1277,8191327264457340993574),(1278,572010485164728352),(1279,47833453740054),(1280,1031448573777313925),(1281,563000534983155732),(1282,9371909852130196578344),(1283,1148553160883421371),(1284,136903425753172),(1285,81919790981202),(1286,563017030140862524),(1287,32988100558865),(1288,9371594577064052989984),(1289,311992929939422362203222278210),(1290,130300517253180),(1291,8302025743849005645984),(1292,544992186538844167),(1293,139654687866976),(1294,1121523314164293758),(1295,9002984003701568995476),(1296,382843355748802580),(1297,314470321470415540720478142508),(1298,4058752127208035762198),(1299,7674638264415596716168),(1300,1121523316177813670),(1301,110016824845891427021455428),(1302,74357239914028594649227462),(1303,1040455223679320279),(1304,9076770979995400183955),(1305,468430992672219143),(1306,1121530463137751224),(1307,218257487486980),(1308,3837386685926659637270),(1309,123709555245192),(1310,1121531562515169464),(1311,1121523316177961144),(1312,846777897163235461),(1313,1148544913472413864),(1314,1108012517093875847),(1315,1022420481855627428),(1316,1022418282630906004),(1317,1148548762367180966),(1318,127008761372838),(1319,127008962699430),(1320,936845490254913671),(1321,1031425481885761669),(1322,495453140528439334),(1323,1040450275138142343),(1324,136354542370936),(1325,8117414159882596286597),(1326,468430992873930790),(1327,1071978770998018193),(1328,123709555261576),(1329,1108016365720871110),(1330,69827377872958),(1331,1040455223477338247),(1332,262473514794756239832709087236),(1333,125355601207437),(1334,495453140528414761),(1335,7822234720708013883476),(1336,69823657410009289765077124),(1337,262474420603605160077153058820),(1338,314468809833471633322033012780),(1339,8302025743848535490655),(1340,14429888659),(1341,8389484636),(1342,34088216174613),(1343,9335178535360133562461),(1344,68722698330144),(1345,4160929811),(1346,507923),(1347,1099004218327802020),(1348,53332421550148),(1349,572010485097603104),(1350,75566940595984506878935103),(1351,9150400294015101599864),(1352,37480611392548597437677612),(1353,127008962683044),(1354,170161456337568176345753891790966115942406),(1355,9187451443338951557268),(1356,225202523840102409),(1357,563005484933161020),(1358,468430992672604201),(1359,269901155104287026273338302525),(1360,68723637919776),(1361,9003002018649834406069),(1362,1139529467276443853),(1363,1117015317564457080),(1364,7674638256168252801157),(1365,122604070322238),(1366,27490542338055),(1367,1144034165945630846),(1368,76775201828339497806086180),(1369,37480722140567033904218156),(1370,563003285440167968),(1371,16912310332),(1372,120960709206197),(1373,125907840303268),(1374,468429892288651341),(1375,67076786634811),(1376,8389361723),(1377,9408965508355497582782),(1378,1148544913472413846),(1379,8744783630414852522182),(1380,1117010915222388856),(1381,69827176046639),(1382,6174711875),(1383,69825296998447),(1384,58830852235300),(1385,9408947493957323702462),(1386,9999482888),(1387,9150431836806961201300),(1388,69822209974304),(1389,37480722203628425615786028),(1390,103912372674652),(1391,8456732779),(1392,37480722203628425615786033),(1393,110621398422651286210592814),(1394,6912622639),(1395,3984965149810598518789),(1396,32039854998555396720312336),(1397,9335169511114757439652),(1398,9408956488511254487160),(1399,127008492937429),(1400,307041169708493863709275947074),(1401,2576128491365168170659189658861612),(1402,3099395315889445421062),(1403,25389877416323669033009156),(1404,1108007568553975958),(1405,50583642480708),(1406,51682885287958),(1407,1139542110049312935),(1408,140204376555640),(1409,468430990793400358),(1410,3288719382),(1411,27491079413798),(1412,1031448024491663570),(1413,1139547059999326328),(1414,626471413061316077540284399778),(1415,468430992873758767),(1416,1035953266741813289),(1417,46731995906053),(1418,486445941273698340),(1419,1148547662855405744),(1420,262473817100029646078455365636),(1421,3837386691975785865248),(1422,184724061036560),(1423,74357129229057803178737672),(1424,1135029716073300092),(1425,486445941273698372),(1426,56631627472937),(1427,468429892825489444),(1428,1837515932202229766),(1429,20605184100368234123130393486312914948),(1430,1098999269787607188),(1431,1040450275608494216),(1432,136354073288824),(1433,37480722217145821701881905),(1434,8523702366),(1435,2150190453584585924434242635448324),(1436,9002970478057132277924),(1437,3837377684776262672452),(1438,118761685311583),(1439,9335151479123860553876),(1440,8523595835),(1441,1108016365720871127),(1442,73752924488084832814137492),(1443,1121523315238346888),(1444,8523849822),(1445,15053034108739421585474),(1446,8634058124478226407589),(1447,1130538762374013094),(1448,122408425186410819356295234),(1449,119688342092277903713206338),(1450,8523833382),(1451,131400163115070),(1452,981901280825409620),(1453,121502545084448),(1454,4161232934),(1455,1004420928631717972),(1456,8449455565305607004329),(1457,15101255815),(1458,563003286044188704),(1459,436899746557460497),(1460,1098981675520925859),(1461,9076798001593969074199),(1462,74357461301979076122427542),(1463,7859209291242790887558),(1464,1067410293070250020),(1465,972891882479747205),(1466,68726725247067),(1467,1040453574210543639),(1468,468430992873742368),(1469,1108004270019068111),(1470,972891882010058887),(1471,972895730971844743),(1472,8412688191692588777604),(1473,69827377872990),(1474,30225949706249592599789572),(1475,118761216065669),(1476,9076838540037124849798),(1477,8412688191693260423366),(1478,807170154911494033511581073447),(1479,936844940499099788),(1480,9408893419422357930129),(1481,14646949005897947717653),(1482,5172623587370298549439398805840034),(1484,8523188488507969568903),(1485,631420755293017883389604470946),(1486,7674638263316085088392),(1487,4021863141561068118101),(1488,468430992672694351),(1489,9003002020299101733012),(1490,1099004218327867565),(1491,1099008066954502308),(1492,1121526065091354820),(1493,9076770979996407218326),(1494,815243901531111464),(1495,68010194880076613185478804),(1496,75263749797764388233715860),(1497,7859128219301800099880),(1498,1121527164602982497),(1499,1121531563521794232),(1500,544994935452770340),(1501,563003285842878496),(1502,68725651120160),(1503,52232909922324),(1504,4161085457),(1505,712771),(1506,5704802357),(1507,75566940623003906559590578),(1509,9003002018649834406021),(1510,9187469459386929922181),(1511,56628204609558),(1512,68725986992195),(1513,6509740052),(1514,463926291520102436),(1515,923334691372802184),(1516,34087612186641),(1517,120960776315013),(1518,1040432680737775752),(1519,1116968032187777040),(1520,8523317280),(1521,73752924452054386326446228),(1522,8302034753247350726816),(1523,1108016365720846543),(1524,8818579613909079687364),(1525,9002984002601856114836),(1526,53881573187643),(1527,8523317296),(1528,67076786634805),(1529,1148548762367180998),(1530,8302034753247350743200),(1531,22542136016913),(1532,8302034751047790231645),(1533,130857387704535),(1534,5839020054),(1535,1031443076219043987),(1536,8486529173794392449040),(1537,9003002018649833898131),(1538,1031443076219551892),(1539,1040455773166305414),(1540,1053966022494265479),(1541,8191327264457945694343),(1542,1040450275608395912),(1543,999917878962151559),(1544,1121518367436087431),(1545,140203236311206),(1546,73753182891143742128226472),(1547,761199607497760904),(1548,9187532518028922773672),(1549,74356907868128918665224327),(1550,5838979122),(1551,15772459221),(1552,5838733320),(1553,69827377766487),(1554,1099005318040944804),(1555,1098996520874180756),(1556,139102651064525),(1557,8302025743848535875744),(1558,1040450275138724036),(1559,130857387614374),(1560,1013431976446263501),(1561,8523235350),(1562,9224385468831423414426),(1563,53332153114677),(1564,572010484829167638),(1565,9187532518029124100264),(1566,828758550046343304),(1567,9002970475858109022372),(1568,563003285440069692),(1569,6308945982),(1570,47834259144711),(1571,1468229559052197894),(1572,9150242661430939549736),(1573,55528894308372),(1574,626473226745202394264494555204),(1576,69825297104934),(1577,140203236565207),(1578,6308946005),(1579,125908511531156),(1580,923346238124064922),(1581,9261373532570748764310),(1582,631423777755100336306609701014),(1583,572025879535558743),(1584,69827176439895),(1585,69825498636373),(1586,123314344747336099095494722),(1587,4464575992129231691817),(1588,1783494729120989230),(1589,454892702778163205),(1590,468430988847120391),(1591,2990417),(1592,5839044627),(1593,4094124070),(1594,468430989384081446),(1595,5838635016),(1596,3099395315890183536646),(1597,51682885648403),(1598,9371702663459204046949),(1599,311992929976338370547801489474),(1600,76771438557433324471173196),(1601,604181237950603219490953248902),(1602,9408839397120100843670),(1603,170158797759864816824706172686144343425028),(1604,5838782483),(1605,563017029335531597),(1606,10773348927599706152964),(1607,6308945958),(1608,77078245480481981489201327),(1609,981897982155816976),(1611,4026900497),(1612,1040455223477985427),(1613,69826371084375),(1614,69826370846742),(1615,30830486412040401280090116),(1616,2576128491667288936085707345477676),(1617,46733271195701),(1618,972894630789054597),(1619,252559716987521837668862312452),(1620,262463237744553761983627837444),(1621,1652857348336697348),(1622,2150158271677774314969489413120046),(1623,901257829137551587253078556713),(1624,130855843766437),(1625,2028404386586195586886435954900998),(1626,1008926177124515936),(1627,262470492037476332790507159556),(1628,1819512527600820256),(1629,495453140527923222),(1630,454892702778335252),(1632,71939720383737310022566057),(1633,454896551270432813),(1634,119687567288493311217205314),(1635,1648378493358686257),(1636,5838979125),(1637,3726656680787848798228),(1638,572025878663061566),(1640,262474119257666047147430658054),(1641,56629010014249),(1642,468430989316923400),(1643,2576168108166508387948204992708652),(1644,46732801130504),(1645,136904567349432),(1646,56631157776425),(1647,3837386693622100262953),(1648,572018181947047958),(1649,130857387212871),(1651,215426957340324857445020123140),(1652,33551602663459632861003820),(1654,1108016365720846423),(1655,16510705895),(1656,1099007517064069288),(1657,9002826357370357186621),(1658,16712032352),(1659,9076856529695279865939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752633,get4 s2752633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23aa0f9c26903e5 0x3282189c8730c8e 0xc744778a650bba 0x21f441685ab0cc6) (w 0x11f41694519814e 0x1432475c7e90a5f 0x2a541b884cf0996 0x185414a82c90906)) (q (w 0x70c0e0882d0b56 0x652164c0a710fa 0x1a0c4b3855d06a6 0x1bbc3ac82c90d02) (w 0x23ac0e089bf0dfa 0x21f42ce85470b56 0x310c17b82ff014e 0x2d9443342c983aa))) (q (q (w 0xcb435384fb0a3e 0x16dc2dd82c9062a 0xbdc2cc8519111e 0x33dc445884905fe) (w 0x203c30f86430c92 0xb26053887d0b3a 0x1466134898d0b1d 0x472341c02d0329)) (q (w 0xc5c19689bf1726 0x16ac1188109059e 0x14f4433496783aa 0x223c35384fb0a3e) (w 0x16ec18a831d065a 0xa2c60e498d8b6e 0xc4c0f982c90a32 0x38c150880f10b2)))) (q (q (q (w 0xdbc223847e9727 0x1a9c1d1873309f6 0x1c1444784171742 0xc5418b831d131a) (w 0xd3c1ed82371726 0x16ec4b3855f0aba 0x151c41685ab0b6e 0xb2428c828b15ca)) (q (w 0x21f4189859d03e6 0x38c150880f014e 0x1ec38c496790b2 0xa644b381fd1482) (w 0x7cc16482f30a32 0x203c07188590626 0xc5454641f38542 0x15720fec5b70b76))) (q (q (w 0x163a150c231046e 0x7cc071826903fa 0xc74329888e81c7 0x307c43941f383fa) (w 0x1abc44341fd8b3a 0x1c1a071c0e30593 0x223a28cc2f505f6 0x12071c0e311ce)) (q (w 0xb5c35c8867079a 0x167c66f458f8fee 0x219c4a688588e33 0x239e32f86b90c9e) (w 0x239a4a6c50313c1 0x1c64407863d0b1e 0x21f40dd826910e6 0x1e5a2c7c7f7014e))))) (q (q (q (q (w 0x216422a834b0706 0x18d435c8867079a 0x239c02082ab0cb2 0x18e44ce856919e2) (w 0x1f5c2dd81bb0b1e 0x29c43e85b90b6a 0x88410e82890fee 0xa3c14881b6843b)) (q (w 0x876071821c836f 0x87425083cd10b1 0x2c0c49a421d99ea 0x1b2c39742898376) (w 0x11f41ff858f86ee 0x1a7c0238027052a 0x24d414481e505a6 0x6ec18e8b4919aa))) (q (q (w 0x1adc44585a10cc6 0x1fdc134882d10ce 0x221c053887d01c6 0x253a10ec98f043a) (w 0x28e20f9c26903e6 0xcea38cc375021a 0x26644df81670462 0x253c18b831b0e32)) (q (w 0x16ac0f988591912 0x29c43e8269105a 0x9a40f281e9004e 0x29c43e87f70b42) (w 0x87444786b110ce 0x29c43e81bb01c6 0x223c16480e30fee 0x1bbc4df40a7843a)))) (q (q (q (w 0x1a1a0f9c19501c7 0xb3210ec6650996 0x3372164c1bb1606 0x31423ebc1bb11d6) (w 0x6ec18e82890a5e 0x239e0328c1a8a5f 0x178c475c7070f05 0x26362518a6092cf)) (q (w 0x33d24c7c1850545 0x16324f0c84913ee 0x1a222c6c5b90b6a 0xc743514a398cc6) (w 0x1f3a530c5031483 0x21640b386070a06 0x16dc25282ed10ce 0x129644780a70b6a))) (q (q (w 0x16d42db8167135d 0x2124359888b014e 0x33d4357865f094a 0x21646308cf4894b) (w 0x223c33184a50c9e 0x1296359888b0d5e 0x18f431d89e1101d 0x1296359888b094a)) (q (w 0xb543fb8c610009 0x1acc4458663094a 0x223a3e7c6af111e 0x1abc3038417129a) (w 0x25362da85b7014e 0x89406989eb1259 0x26be2648a22844b 0x18d24f0c18d0545)))))) (q (q (q (q (q (w 0x253442c844d044a 0x203c17e89f71092 0x19642dd854f0f9e 0x222c252865d0cb6) (w 0x1abc359888f0b72 0x1b8459e894a844b 0x31840dd885908aa 0xb5415587f70c6a)) (q (w 0x197432d86590b76 0x1acc4458663094a 0x223c2db813310fa 0x16d42dc899d0d5e) (w 0x129611288730b1a 0x203c32dc2fd12a9 0x21cc2c68185094a 0x33d4359888b044a))) (q (q (w 0x12962818538844b 0x28822c6c44108c5 0x37c59b465d81d2 0x28dc4df47cf81ca) (w 0x27ae080811c929b 0x2a362af82410ab5 0x1a72581c28f0545 0x150a59ec5050bb6)) (q (w 0x1b225c9c51b0932 0x13a45c94b979432 0x2e8637881949727 0x1dba5e4c4cb15f5) (w 0xc545504c1b8d8e 0x194c55c86a7101e 0x9022ddc5b70b76 0x1b2c2af855b01be)))) (q (q (q (w 0x474012806b06aa 0x16ec42c81090242 0xef439a86f10e3e 0x21cc2a38b1b0e66) (w 0x13ec42481fd183e 0x131426484cf09a2 0x20b42d5853f0a7a 0x906112888702ce)) (q (w 0x90443e865119dd 0x10ec43386bb0f4e 0x7543038417086e 0x19f405385b50b6e) (w 0x1cc66a4241844a 0x181a2ddc5a104ee 0x16dc2dd87a70876 0x89444380a70b6a))) (q (q (w 0x16ec175887c8b77 0x8842db85310d76 0x1fdc112867d0b72 0xd4c2af42218482) (w 0xdd43f4418f831e 0x10dc30341bd837a 0x16d42db822110ce 0x16dc3034221814e)) (q (w 0x2caa120c0a70b6a 0x48c027802b07be 0x1cc05780b103d2 0x1e9c257850504ee) (w 0x105c21d853f0a7a 0x1fdc41685ab0482 0x219c0b386ab111e 0x13e110888b0d6e))))) (q (q (q (q (w 0x105c5fd890f10b1 0x13c2d0860710fa 0x29c2dc85b50b6e 0x59c355888f0fee) (w 0x88444586b710ce 0xc4a027c225110e 0x39c4078b2b1432 0x221c41685ab01d2)) (q (w 0x190459640af844a 0x212426680ae8163 0x48409180dd0162 0x2fec43e84c51116) (w 0x2662057c5b70b72 0x16ac5a98b2b13d6 0x90628284af105a 0x212460f8b2310e5))) (q (q (w 0x90426683d907ba 0x21f4057806f00d6 0x1414281885917f6 0x14fc29e87a7095e) (w 0x16dc30384170876 0x223c05385b90b6a 0x1adc43381670d56 0x29a423342419116)) (q (w 0x1334632890501d6 0x7f41898849101e 0x1bc035887d0b3a 0x10ec0578bfb0f4e) (w 0x221c41685b90b56 0x16dc0538607044a 0x141428188590b6a 0x105c29f853d095e)))) (q (q (q (w 0x219c0b382410c0e 0x16dc35586b7111e 0x13c44580a70b6a 0xc6436e404f8442) (w 0x2be1298706814f 0x150a0fec49f142d 0x6e44cc42218872 0x12bc3434225937e)) (q (w 0x41c36542418cca 0xbe434442eb8206 0xd3c48a43138cce 0x16ae0b38aa087bf) (w 0x424025804913fd 0x4a617281288b6b 0x1bd2172c1950ac5 0x1c122dbc1c50dfa))) (q (q (w 0x26622dcc31f0632 0x7940f4810d004e 0x110464545bb9912 0x1fde07b89228f4f) (w 0xa8a407c1b305a5 0x13f447e482d8456 0x21662688b669093 0x219e19981d712bd)) (q (w 0x160238cc1c30e31 0xa8a439c24f04ae 0xa34199895f03ae 0xe8620b83a090fb) (w 0x47a443c16917b1 0x7a2445c06d020e 0x120a447c04b00aa 0xbac365890f86ea))))))) (q (q (q (q (q (q (w 0xd5c2578afa9247 0x118a4f5c725077a 0x16024ffc3511676 0xb4418e86110bc6) (w 0x248c0dd878305a6 0x12cc30a4a178212 0x2cb61ff8b829543 0x1d259dc50908fe)) (q (w 0x25c1c64b6782c6 0x10461d180b90822 0xe941d184370955 0x307e623847e983b) (w 0xef4627c6d700e9 0x1b2c447848298c3 0x132c3a6488f85d6 0x325655e853e8e9b))) (q (q (w 0x5b418784ef1071 0x170434448398cae 0x32242d78cb6997f 0x1c0a667c1bb024e) (w 0x322439481d915a2 0x16d46678c9f06f2 0x31dc5df83d906a6 0xff45e1846508ce)) (q (w 0x42444e844112d2 0xc6c18e8c6895a3 0x6f43eb81271332 0x39c1fe8c9e837b) (w 0xcbc0f447d781c2 0x15240dc806d05a6 0x39c07081bd0fae 0x25a41fe8bc315a2)))) (q (q (q (w 0x6f6084889d0882 0xd4c0b185b518c1 0x22cc63b8bbf07b2 0xff45e1846508ce) (w 0x42444e844112d2 0x1f5e18d8a72865f 0xa4c3fd8a950e6e 0x12dc3f786151072)) (q (w 0x26641de8cc5095e 0x151c1ba892313fe 0x25a41fe8bc30a9e 0x374084889d0882) (w 0x1fd419780e101ce 0x2f0c64f4839837a 0x2274220896907fa 0xcbc07080e70212))) (q (q (w 0xcbe41c81bd0fea 0x1fbc41cc6b10ff9 0x4841698167063a 0x6f419785b500aa) (w 0xcbe220810912d2 0x31920f5c07303d5 0x14d4280811d05d6 0x79a630c44108ca)) (q (w 0x41c036848300aa 0xa5409480cc98d3 0xef437586cb150a 0x2efc1ec83530b6a) (w 0xff4232846718ee 0x42444e844112d2 0x4a60818b84819b 0x333e34a86610d39))))) (q (q (q (q (w 0x1a2266ec6b710d9 0xcfc5c24cdf8cce 0xe8a675c10319cb 0x29a443287a50872) (w 0x1a403880730a6a 0x47c08e836f07fa 0xcfc1ec81090906 0x11942338bbf069e)) (q (w 0x1e9662a832f0882 0x319423183d30a7d 0x1b2c6468c6899df 0x1852379c6f3111e) (w 0x6e464f488f8af6 0x33c618e852f05a6 0x120c1fe84af0a1a 0x2ff4379876318aa))) (q (q (w 0x1e9407380e10212 0x33d6220829f065e 0x16bc67bc31d0d3d 0x285c64f4cf98b66) (w 0x14d463285490422 0x39c07086f319ea 0x2ff414f832f0f4a 0x1104084848307fa)) (q (w 0xebc4f54a1798aa 0x33c267ac50d13d7 0x110424183fd17fa 0x14341dd89ea99e3) (w 0x315424183fd19e2 0x4245fe86f30ec6 0xcbc3d280e701c2 0xd5a4f5c441053e)))) (q (q (q (w 0x27ac0b3853f07a6 0x4245fe86f30e4a 0xcbc3d280e701c2 0x110450b8463053e) (w 0x79c64681e88e4b 0x27ae1ec8b848f4b 0x29a250bc0291709 0x120c08f83fd0052)) (q (w 0x3236014812297fb 0x119c2328c610a6a 0x4245fe4c618882 0x1f9c1978c55177e) (w 0x119423383d90fea 0x2ff2678c7250882 0x119c1ec889d177e 0x42467dc44108ca))) (q (q (w 0x134c35b87fa99fb 0x152c3288b8899ff 0xdd428387f30ffa 0x1f9c5c28a69008a) (w 0xff41b787f10fea 0x340e2be82d29a03 0x143418e8d05993a 0xff43608c9f0eb2)) (q (w 0xc7432887fc9a0f 0x1fcc169854b1712 0x341c022837500aa 0x1fc43f38d01075e) (w 0x1104241836f113a 0x33c407080e7065e 0x1432197c7250212 0x1d743658055123a)))))) (q (q (q (q (q (w 0x1fd43f38731077a 0x33fc257848307fa 0x39c3f7832f08c6 0x42444e8cf101c2) (w 0xef2197c7250882 0x12c365875d99de 0xcbc0b384fd0242 0x38407387f50fce)) (q (w 0x110424183fd19e2 0xcbe3928109113a 0x1c962d685b30e21 0x222c4068ceb17f9) (w 0xa4430a491d867e 0x33ec50b85b30b62 0x222c0944a17823e 0x222c48e8a17067e))) (q (q (w 0x119c1ec833f177e 0xcbc568844108ca 0x1ab440a412998aa 0xb4c0dc83789117) (w 0x424397831d0a5e 0x222c220896907fa 0x6f437988071026 0x110407080e90ffe)) (q (w 0x198c3d383bc8a5f 0x33d2445c5070a12 0x14bc445896907fa 0x6f43798763101a) (w 0xcbc07487ff18aa 0x4a6220812901c2 0x4a4073807118ed 0x6f61a882ee8253)))) (q (q (q (w 0x1b4177c1670241 0x33141de899905d6 0x38407384fd0a02 0x1ffc62a880d18c2) (w 0x14fa0dec441037a 0x24761e9852f82ce 0x1bcc1de8c6508c6 0x318407380e1037a)) (q (w 0x140422087ff101a 0x4a41978c5509fa 0x119429a87b8837b 0x4a462a81bd01d2) (w 0x64415441298882 0x12c5b341bd85f6 0x1fd43f380cc8de7 0x4a419787e501d2))) (q (q (w 0x3a43fa87e719fa 0xcbe19781290fca 0xe7a50bc2ff197d 0x2d5c2ca4ad1886e) (w 0x2d9e17b8cde96af 0x1efa5fec3ff199d 0x16c430a47bf804a 0xbec1544cbf8b66)) (q (w 0x25c0334cdf830e 0x17942a58bf299d7 0x15be31f856e97e7 0x33be26984cb0e69) (w 0x2c0a678c5c70ad5 0x27ac2334b0385f2 0xb9c30a49eb88ca 0x204a67fc2cd19eb))))) (q (q (q (q (w 0x2202680c8150d56 0x26643b94d099826 0xe601c823c8ee7 0x8f634783db0b85) (w 0x255e328854b12ad 0x3372685c1bb0b0d 0x1adc4034d0d8d56 0x34462dc86dc9a1f)) (q (w 0x2a0a689c6290acd 0xbc64f4a838216 0x6ec4ab88809a2b 0x6ec1bc4d178366) (w 0x32240d989569a33 0x34762a585669a37 0xc22113c04f044d 0x13c4e44309809e))) (q (q (w 0xc1e02783069393 0x6a00ac04f0029 0x13c00f401b809e 0x26ae02789aa803f) (w 0x2e525cdc04f1735 0x13c1d64b95809e 0x30660278c18875b 0x2e4261dc04f1875)) (q (w 0x13c6044b91809e 0x2c360278b0c9813 0x33025a6c04f1699 0x13c4d94cc1809e) (w 0x26ce1498cfe809f 0x218a67fca7b1111 0x199c55f4d1f92ae 0x2afe00a878a8ccf)))) (q (q (q (w 0xbfc690c31b0e09 0x348e4a38cb90672 0x54692c01f0ef1 0x3026215841f1812) (w 0x10ae215841f155d 0x5400f801b0f0d 0x4a60ea81289a4f 0x2afa4bec97d1029)) (q (w 0x2a1a55fc01f0036 0x6744954a87833a 0x1f4e3e982c2833b 0x24ae00a801f0ecd) (w 0x23d2694c327044d 0x23fc35348f58c2e 0x2c1247fc62d052e 0x2a0c19c8999021a))) (q (q (w 0x2ef43824d2b8636 0x263c2b54d2d9582 0x263e34585bd0c1a 0x1a3a695cd2b1a59) (w 0xcb445a4d2d85fa 0x120a45ac7a70d1e 0xbac09086cb0096 0xef4220816701c2)) (q (w 0xbc56684fd0a02 0x22d2566c44108c6 0x22d6220846307b6 0x2b32697c60d0545) (w 0x22f42208463123a 0x2b360428c7e923b 0x16d454a87d7193d 0x110424187371582)))))))) (q (q (q (q (q (q (q (w 0x1a460483a28faf 0xdbc084834f0242 0x20c1d14a9592d2 0x25a41b7834f1812) (w 0x21ac54a81630f56 0xd1254ac44108c6 0xc6c2a8857b0e0e 0x30c5418c890c2a)) (q (w 0x1d6c3af8d2a868b 0xbc084850d116a 0x110423183af0756 0x22d61fe89688aa3) (w 0x29cc64f4c098882 0x48419682d300aa 0x42424183450fae 0x12dc120874d0e6e))) (q (q (w 0x21448e8c0918fe 0x22f42208463005e 0x18c42b643459582 0x15441a247d78586) (w 0xd1645e8085123a 0x247456684ad1529 0x4a43fd896907fa 0x341a2a8c441068a)) (q (w 0x15b42a5888106ea 0xd4443b81a10c8e 0x25a40848551075e 0xbc1a287fb01c2) (w 0x110445e8463069e 0x1546042891d0252 0x29ce00a801b1a49 0xa8c659822b0665)))) (q (q (q (w 0xbd417d8704952b 0xd140748812959b 0xd16220855108ca 0x1a2a2a8c0e9100d) (w 0x34962ac8c099a5e 0x262646789890fd1 0x31141d2828b1181 0x3072695c36f193e)) (q (w 0x151c30a828b1182 0x1164255830f1a56 0x190c32b844108f6 0x12dc356836f065e) (w 0xd144b483fd18fe 0x38406e84f9010a 0x118c1a8834f08ca 0xd1466e891d0882))) (q (q (w 0xc3c3eb4d2b923a 0x1aac1a247d78342 0x190c3eb88789a63 0x118c06e834f1a62) (w 0xd142208d2b08ca 0x5f4160432f865e 0x1ab42a847d78302 0xcbc232897d123a)) (q (w 0x3242197c3450882 0x165a1a2c651064e 0x16d459545518c62 0x42448ec0e70242) (w 0x14d426784af010a 0x25f61978501099a 0x25f64be808518c1 0x12bc22088b518fd))))) (q (q (q (q (w 0x22d619784d3010a 0x1aac45a86b110d5 0xa1c10248b592fa 0x32460d08c2492fb) (w 0x134c63f4d2b8c8e 0xff419784af099e 0x24746304d3193e2 0x4242578535099a)) (q (w 0x48248ec9f107fa 0xa0c1134c6180d6 0x34d61008d3384fa 0x89a066c0cd19f9) (w 0x51c0a0808b025a 0x1bb40cb4cfd8612 0x22d441d8d309a6f 0x34e61ec84669a63))) (q (q (w 0x20ec197891d19b9 0xcbe45a8d31112a 0x48c29e80690741 0xcbe1978c548743) (w 0x2d1219bcb0f066d 0x4ac3c548b58342 0x2d1601889ea923b 0x24aa661c2fb1985)) (q (w 0x93c0e2492b8036 0x34ee6448a831a63 0xf5417583f70779 0x454073853d1516) (w 0x2dc269ec3410a06 0x132c4a24b71830a 0x71437d874a9a7f 0x15f412980550e97)))) (q (q (q (w 0x11042418c9d05a6 0x4a4197831d0a12 0x15f4129874a9a83 0xc743518c5107fe) (w 0x110423f80530252 0x1b2a197c32f113a 0xcea3a5c0e101ce 0x4246a04d438456)) (q (w 0x27fe2a389fe9a83 0xcca197cd41065d 0xcca6a0c69f198e 0x8c40cb4d459596) (w 0x33e41974d47854a 0x21c43238be29a93 0xec606e84610762 0x47c2da80291a0d))) (q (q (w 0xbcc26783b108ce 0xeec2d686890d0e 0x20344f881091056 0xa5414581290fea) (w 0x16c422085b30c2a 0xcbc6a48adf065e 0x11045f8412998aa 0x4a419785b10b66)) (q (w 0xcbe1468cbe8253 0x20421d8c4c515b9 0x11fa1ddc1290d72 0x20ae220889d1a7a) (w 0x165256ec4cf13f9 0x9f40ff4adf8bfa 0xade3ed82b71392 0x80c06780570225)))))) (q (q (q (q (q (w 0x31241024be38576 0x4b406a8bf19a66 0x25f269ec7db03aa 0x5041f780930106) (w 0xae4049cd3d027a 0xadc1628be30336 0x97c0ad42b782da 0x203c15b497d84c2)) (q (w 0x4a418e80ff08f6 0x35260b18120856f 0x9f4102806917be 0x352e3ed81d51392) (w 0xe8c62ccc5906d9 0x33c0898c4900c6 0x2f8c69e819b0126 0x75421b8d4b058a))) (q (q (w 0x11ec22c816d01fe 0x2722031c1290a9e 0x33c06a82bf12fa 0x18c03081130532) (w 0x1f6c0b68b4909f6 0x21a4094847b056e 0x18e09480ff1872 0x572089c5e90b25)) (q (w 0x27246a5826104be 0x4ac5f842b78fb6 0x25f63ed81d5025a 0xaec10180ef1891) (w 0x20025f1c2c503aa 0x20d41f784dd0142 0xae406d813d0282 0x307215cc16d0c3a)))) (q (q (q (w 0x312441a805f18b2 0xa5c15c82bf01de 0x55c0ac82650652 0xb140b681d512fa) (w 0x153c23d845917c6 0x2d2427d82b70d2e 0x203c094816d0212 0x21a202fc31d0212)) (q (w 0x18c094805f18c6 0x89c4c082f080bf 0xd142f98b4e80c7 0xff428641578ca2) (w 0x55e0e4815682b3 0x996094805f14b1 0x3124032834f1839 0x37407781d3122a))) (q (q (w 0x11ec22c82bb17c6 0x30f20e9c2c503aa 0x279c5c042b79362 0xadc0cf89b10573) (w 0x27242a7844108b2 0xbc60b381290fb6 0xaec10380cf1891 0xca60ea819b0506)) (q (w 0x33c133814f0125 0xadc15c8c4903e2 0x18c19385ed04fa 0x75422084590652) (w 0x3fc2a781290fb6 0x12ac0b382f1058a 0x4a4434847b08b2 0x246c547409381fe))))) (q (q (q (q (w 0x66c14182bb03a6 0x53e16287db00c6 0x3bc095896b057d 0x71c10241d38532) (w 0x20d4624814f04fa 0x42417882c503a6 0x11ec0ea84590956 0x994049812910d2)) (q (w 0x17e094805f1126 0x2242049c51d1001 0x4a4434814f8d6e 0x996292880083a7) (w 0x30e415bc6ab1125 0x22440e981090573 0x17e02f81d38252 0xb4c178c31d14b1))) (q (q (w 0x272413e81ff0366 0x16441a43298fb6 0x34cc077820703fe 0xca45b082bb058a) (w 0x21a443a81a10fb6 0x23fa194c1090252 0x27241858627064e 0x37427d82bb0582)) (q (w 0x224c0b384650a76 0x191c3ed84411872 0xca408484cf0342 0xc2e094805f10ea) (w 0x1ab41458c331125 0x21d4323830f057a 0xfbe14582bc8653 0x224443a81a10651)))) (q (q (q (w 0xae444843298252 0x4a419488690252 0xca62ea82268573 0x17c18581090571) (w 0x2d84523832880bf 0x80c103825b060e 0xc1e357886c8573 0x2252185c2870f59)) (q (w 0x1abc43c43298d5e 0x1a7c2ec85928bab 0x68448982b88be7 0x244e3a583bc8573) (w 0x25a24b5c055193d 0x42408e811f0de6 0x25f61a8855e8de7 0x197a4f3c74b077a))) (q (q (w 0x1ae402f4a8f8c9a 0x2f741ca8178969f 0xa5c0cd822696c3 0x2e064e482bf0576) (w 0x2f763268b61151d 0x1104487874b1115 0x218a445c109113a 0x3745c0888b17ba)) (q (w 0x222e3e4886b0c7a 0x72c48d838515bd 0x1bcc1a984669237 0x110467786d115bf) (w 0x227428481d508ca 0x218444581090882 0x2140848c3910d6 0x220a445cb4f00be))))))) (q (q (q (q (q (q (w 0x243c4cc4be38d5e 0x1a3a5f8c5bf198a 0x6144be4c1d899e 0xbdc17f82bb11fa) (w 0x2eec5f88c1d05e6 0x1104267853b0a02 0x2e844f3497d8a8e 0x25f4104890f0d92)) (q (w 0x39c07080dd0a8e 0x133c29d85011776 0x25f608481670882 0x2f8c5c0863d17b9) (w 0x1f5c04281d512fa 0x222c183863d01ba 0x222c2ea805f169e 0xdc424245d580be))) (q (q (w 0x222c2ea832892fb 0xc1c0b388b300be 0x175602f8b4f1116 0x2742445c1671165) (w 0x1acc2ea49e78cfa 0xe6c36645d580be 0x197c0d088b51492 0x18f416086270c7a)) (q (w 0x27241f746cd8342 0x80c0d981c705a2 0x3bc07a878900f6 0xca21f7c7c90212) (w 0xfbc0848c39041a 0x1ae40d0863d0882 0x1eb2194c6cd01ba 0xca402f43ef82ca)))) (q (q (q (w 0x3bc40c43298baa 0x20641a346cd8f12 0x1dfa40cc7d7116a 0x20640848c3901de) (w 0x1ec04086b50d9a 0x175419482b90d52 0x7a02fc05f0c7a 0xeea15cc4dd09da)) (q (w 0x1abc408432980be 0x30e440a81290777 0x42419488070bab 0x1d2c56f405f80be) (w 0x134c67783bd0da2 0xca62208109121e 0xef436b874b0de5 0xca4231835106a6))) (q (q (w 0x243c44e85070a12 0x2140a784410212 0x17c16a812903aa 0xbfc34282e48653) (w 0xb9418e8d4085cb 0x42444e850901ce 0xb9622084670cc6 0xb941a984610de5)) (q (w 0x1ccc36886ef0f02 0x142422084d319de 0x53c084889d0a0e 0x75409482d50652) (w 0xb4a172c08500be 0x42434f85e1037e 0x1d2c3c08663063a 0x11941a883bd0e66))))) (q (q (q (q (w 0x1424042844108c6 0x53c084889d0a0e 0xb54094832905ca 0xb54434887500be) (w 0x21a20a7c12900be 0xb9644981bf8d62 0x17c0a7812905aa 0x16f44c88b9a829f)) (q (w 0x8a40ca883d0fb6 0x21fc0ab89c900c6 0x33141de86ef1246 0x224c43a87db010a) (w 0x39c0708bbb1872 0x14ec28084fb041a 0x59c0848441099e 0x17c16a81d50252))) (q (q (w 0x4a443a8599029e 0x10a0abc05f05aa 0x55c580408f811e 0x4240a78c391126) (w 0x53e094805f05aa 0x330414c83050585 0xe442fc85cb106a 0x152c648856906c6)) (q (w 0x150c022890f10fe 0x1424677816d1332 0x68432381090882 0x38406e84fb098a) (w 0x296421b812901ce 0xb54434812905aa 0x2f7c60b41578252 0x22ca194c1d50f52)))) (q (q (q (w 0x6cc0d0832902c6 0x424042815705a6 0x21a4178812905aa 0x8020abc12905aa) (w 0xccc0b1826917be 0x2962178c1d5066a 0xb5443481571692 0x33cc17841578252)) (q (w 0xb4c16781b30516 0x110450581a10c8e 0xb92178c2d50212 0x55c178831d0252) (w 0x1f4a0abc12905aa 0x29a42b683db0c62 0x39c2808463069e 0x2eec106853b01ba))) (q (q (w 0x11040ab8167099e 0x684323854f010a 0xbc62fa86a682af 0xb540a7815703a5) (w 0x124653405f80be 0x204435c8806829f 0x17520abc05f0252 0x17e0ab805f0212)) (q (w 0x55e2e4835b0ad5 0x44a0e9c52d04c9 0x2afa132c227009e 0x30ca194c4db09d6) (w 0x156438844db851a 0xbf40748a210552 0x224c43a805f0cc6 0x3512275c6b10252)))))) (q (q (q (q (q (w 0x13ac4484559863e 0xdbc23f44eb8252 0x17642ca45d5874a 0x13ae35c84ea8bc3) (w 0x136c086810b1529 0x296414682fd063a 0x17c419854f03aa 0x13ac09488910252)) (q (w 0x188c2b644eb8d72 0xff44b545f58c2e 0x1104241889d05a2 0x1b364cb805e8d6b) (w 0x21ac0b387b900bd 0xb42275c4eb0d9a 0x132c47e46cd8366 0x155423346ef89a6))) (q (q (w 0x1bce60d85c28aab 0x136a3dccc1f0a71 0xdbc1d147d38212 0xcb4664481980d2) (w 0x22d608488a91132 0x32da4b5c6f71989 0x32a2505c37506e2 0xdbc2f04a958386)) (q (w 0x2b7e35b88688bc3 0x119a580c12909d6 0x2d3e15389eb0062 0xc5eec4cd14d1) (w 0x2d3e5a7846708ca 0x65a5f1c09d0171 0x2fc615282a705f6 0x65a5eec00117b9)))) (q (q (q (w 0xdbc1d040e381c6 0x3a44458b00832f 0xc6c654405f80be 0xc5c69043a1862e) (w 0x305e03788b89603 0x2d165108b450551 0x17a60dc12b0285 0x36a02fc4eb0d66)) (q (w 0x5f44eb40db8c4e 0x22f429a88b289d7 0x43448748bd98aa 0x151c0c6855c921f) (w 0x2fde0b28bf6983b 0x26da4d1c1651345 0x4244d44c1f831a 0x31662ec8132987b))) (q (q (w 0x1f0a648c5e70b29 0xcbc40647c38106 0xd8c0d4856c865f 0x33ce03085969983) (w 0x11943dc80eb0e5d 0x168c43040eb8882 0x18fc4eb47b98fde 0x31f663e887893af)) (q (w 0x348640485a30fc9 0x309268ac3ff1a29 0x21d2699c3630346 0x6ec61e4d3d8c7e) (w 0x2f1414889ea987b 0x24546468b8493d7 0x2f0c19780cc970b 0xdf4648432f8882))))) (q (q (q (q (w 0x25761ad895c9923 0x35162f285e7155d 0x2f9a6a5c27f144d 0x167c60e4be78bce) (w 0x35362628978983b 0x334a58ac59f1629 0x108455f4cd3863a 0x35460818b449a9f)) (q (w 0x8e660a82390ad1 0x354e33884e30d29 0x288a2f0c1b30bc1 0x3556350869d0632) (w 0x14f2192c3251a51 0x58c0914d298832 0x1b245664d5780e6 0x11945ee84669ab3))) (q (q (w 0x14944954b4f969e 0x356e036812097bb 0xfca6aec28f11f9 0xd6c27b842f011a) (w 0x61c15145d38ba6 0x28be24f8a2e9abf 0x2d0a642c5211909 0x167c4b04b438caa)) (q (w 0x2e4e0b68b9292c3 0x3302275c18309d5 0xd0c4824cc18c8e 0x24161178ab28687) (w 0x2db2559c5a119a9 0xd0464f4b6d8caa 0x18e4e48062993f 0x320a3ebc7d71701)))) (q (q (q (w 0xcfc5344b818c92 0x320e1a08cd094d3 0x282a47fc62711fd 0x70463a4a0b8682) (w 0x32be2cf8cae98eb 0x34ea4b6c59f12d9 0x2cd44cf4007800e 0x321e1a18c86933f)) (q (w 0x341a35acbc30d69 0xc3c4804cd18682 0x18fc2754cd58c86 0x23fe0c088fe89d7) (w 0x21b2683c27703d1 0x358640a8d3b986e 0x24a6b1c37f0745 0x18a434a40938a2a))) (q (q (w 0xd3c68986949acb 0x30e456f4d13898a 0x1aac35988930212 0x359e0c582a69873) (w 0xe8a6b4c03b06d9 0x1cc6a449b19362 0x35ae03483a29a93 0xbc6296832705e1)) (q (w 0x25a41698055193d 0x2a0c22080e70212 0x1f0e21d87c29adb 0x2c443f8859d0fe5) (w 0x245468984649623 0x16844314d138882 0x2cd44154d6f8fde 0x59c0cb482b8a06))))))))) (q (q (q (q (q (q (q (q (w 0xb6a0cbc5031282 0x220a6b8cc390cae 0x26e26b9c7fd0b42 0x1a7435180e9065a) (w 0x25041fb83ff0a7a 0x320a4dcc4410a06 0x14c07584cd098e 0x26e4075c4410902)) (q (w 0x35d622085031282 0x250462885e10d45 0x354c5574d778a06 0x305411d8be712ba) (w 0x18fc2e38ba70a96 0x333c1ff899e9af3 0x198422085031282 0x257465a4d7b8d2a))) (q (q (w 0x35f62a5863f17ce 0x18843388be7155d 0x171c31f8c4c9aff 0x18340748b4e989b) (w 0x26e42ba8c9b0d3a 0x4a422085031282 0x313468a8d129373 0x42c18786a30cc2)) (q (w 0x171c31f831d11de 0x140c240894100a6 0x107c6154b4f8882 0x1ee418e8d76883f) (w 0x30e40948b110882 0x4a43558c7d0d6e 0x1aac6bc47b99872 0x8ec3108c4c9a2b)))) (q (q (q (w 0x2e9c2208c151a2a 0x18fc2a58567069e 0x35fa68ac7b90b8e 0x1aac1878c4d12ba) (w 0x152c2b3834f1a2a 0x1ee42e3863f0882 0x34543558d729a2b 0x35f268acc390252)) (q (w 0x31346bd86210ce2 0x2e9c2b982290476 0x159c1a78463098a 0x1ee42e3863f0a96) (w 0x2ff26bbcd150882 0x12040298c83061e 0x250454484cd166a 0x118c26285730a06))) (q (q (w 0x23d46be4bfd8882 0x35c45fe830f1aa6 0x159c1a7891501ba 0x152c6bb8c151a2a) (w 0x2ff63dc85c70c7e 0xffc2ba80eb1015 0x250452083410252 0x2ff46b78503166a)) (q (w 0x30e42208d150252 0xd3c1878c4c81d7 0x2d3c2ba8a40982b 0x140c4a0834101d6) (w 0x110468a8bfd1ade 0x1adc3dc8c390252 0x1ee62848d6c81d7 0x2d3e62a810919f6))))) (q (q (q (q (w 0x1adc5fec6ab1ac1 0x21e42ce8882989b 0x20242ce880a9a2b 0x23ce47988629ac3) (w 0xcba6b6c6ab1a29 0x313418e8c430f72 0x35d4431432f8ae6 0x35845e2859d10f6)) (q (w 0x30e46268129065e 0x21c44dc88609ae3 0x35846b88bc510de 0x30e46268129065e) (w 0x11c6a8432f8d6e 0x344c091811d05e6 0x153c22080e902ce 0x2052437cbc50c7e))) (q (q (w 0xbcc5a249b98d56 0x33ec68981070206 0x18fc2a7844101d2 0x171c4378865178a) (w 0xf545c2486f865e 0x14c0b3882b0206 0x110428184811282 0x2ff42a788070ffe)) (q (w 0xcbe35b832f10de 0x1aac042888d0199 0x14042da8c9e9057 0x4244b4812110df) (w 0x384073816718aa 0x15cc4368b458882 0x3392415c6ab1056 0x12c5a283d30b3a)))) (q (q (q (w 0x4244b481210a7e 0xbc09480e102ce 0x2d16220846508c6 0x30e4094882b1ad9) (w 0x24541a781969057 0x110422c847b0956 0x219406641978cae 0x21461c882b032e)) (q (w 0xc743dc8c54832f 0x65e4158573032e 0x20ac0cb8c6311e5 0x30520cbcc390252) (w 0x6844eb8cf10c52 0xcbc0758441032e 0x1f342ce87d081d7 0x1f8c2f28a4a832f))) (q (q (w 0xd32197c17f0306 0x1ee600d801f002a 0x32ca075c6b701d5 0xa723e6c20b05ea) (w 0xa760de82a90326 0x1ccc62384b108fd 0xf4238482b8e5a 0x2e161358ad89497)) (q (w 0x157a500c1a31401 0x9bc4a74bfd8052 0x30e614782a4982b 0x32742ec8ce303d9) (w 0x311e084880f0212 0x1ab44034c4d863a 0x2054659c10917a6 0x6cc034820299c7)))))) (q (q (q (q (q (w 0x23dc0c282d118ee 0x31346718109051a 0x329a671c65705b2 0x32fc37e4cfb8892) (w 0x71465386f50892 0x9c2da823105ba 0xb4463b891f049e 0x21414688f71992)) (q (w 0x17844724d138212 0x1e2a6a8c98715fa 0x2a646894d6d81e2 0x2a66084828d11ee) (w 0x128c21c8a770469 0x32cc40384ef102a 0x42408e816117a6 0x1cc3ca80eb1006))) (q (q (w 0x338c63b8a990fca 0x3c441a4a778ae6 0x12041918cfa9533 0x4240428c4315fa) (w 0x21a4354886c9967 0xaa2671c10917a6 0x338a67dc2fb1a86 0x29de53b87d30d6e)) (q (w 0x338e28181091aa1 0x29dc35b8bd3100d 0x20c5f14a778212 0x350e02a848497c7) (w 0x188431486610be5 0x6c00f83468be7 0xd961b58365079e 0x356a1b5c1670669)))) (q (q (q (w 0x113c4e94d51820e 0x32ca6adc4f50ce2 0x32ce0848afd1a86 0x114422783cf0691) (w 0xdf41c2836106b2 0x129c1d383a908e6 0x29140bf834a9a87 0xe4c31784510b2e)) (q (w 0x350c2398471006e 0x7a6a1c64d094e 0x2b3465c4d718262 0x35de6268d0c9aeb) (w 0x120a6bcc5b5194d 0x2caa437c48110de 0x16d41774d7b87ee 0x59c6ba4d7d8212))) (q (q (w 0x93c6be86c9194e 0x4241468cc905a2 0x3946268573111a 0x2146bb8a7701be) (w 0x13c455f4a778d56 0x29dc62689b889e3 0x13c626f84f094ef 0x31ea6bac4470901)) (q (w 0x5ac67e4c7b8892 0xc8c0da895e99fb 0x2ce04b80b29afb 0x102e1f0840b0035) (w 0xaa2086c10d1559 0x1ebe0c687990f5e 0x2782556c63f174d 0xa4457a4d7f851a))))) (q (q (q (q (w 0x113c23742918552 0x360e27581969b03 0x234a6c2c59d10e1 0xa345e748d38136) (w 0x361e08489a2979f 0x10523c8c34f0f21 0x16d43644d898146 0xc5c38280df01ca)) (q (w 0x330c08e81210636 0x362e14681091992 0xd2a6c6c1bb1395 0x28420a4d8f879e) (w 0x364e12988fc9b23 0x1dec0938b250bc5 0x365e1798a0e9b2b 0x24f26ccc5471635))) (q (q (w 0x89a0ebcb1503ae 0x16f42b34d9b84fe 0x2da65b487b49b3b 0x1d143648c171639) (w 0x245c18f8167159a 0x2c7622384810206 0x6b45dc8023193d 0x2b5c1148231046e)) (q (w 0x2c743f28a9101f2 0x1fd43f3865705e6 0x59c29e87cb1682 0x25040298917063e) (w 0x1fc422384810206 0x1fcc63c8b22963b 0x3ac14e8c4d022e 0x305e0b387f50fce)))) (q (q (q (w 0x2ee463c8029193d 0x3e456b81850ac6 0x241460b87e5061e 0x2d0432b8b1d0676) (w 0x25040298917063e 0x135c22384810206 0x59c1ea853d0f96 0x1f9c3fe87c70fea)) (q (w 0x1aac502867d01d6 0x1d1a58ec7f108f6 0x14c58e859d1056 0x326c4a08481063e) (w 0x1f2c26b8447122e 0x59c3e383d50a7a 0x19f435587fd140a 0x1fd43f380eb08f6))) (q (q (w 0x29443b344d78fe2 0x2bc23a3c16b0112 0x424240482b964e 0x1e62528c4471283) (w 0xa460c689e10522 0x2caa3ccc07105d5 0xbac08e812100da 0x2c7603888b880db)) (q (w 0x14ec29c816515d1 0x223260bc48715e2 0x1b41de4c9b966a 0x14fc4d1841c80db) (w 0xef4036873d05d6 0x19f460b406d8dfe 0x1cf63558c9b01d6 0x32bc63c80290ee5))))))) (q (q (q (q (q (q (w 0xbec53b888312c2 0x3ac33e829f0522 0x1eb413b81ea8ee7 0x614535814702d6) (w 0x205418780f915ae 0x294439e41eb8ee6 0x41c08181ea8e7b 0x1f2c26283f7090a)) (q (w 0x168c32b853b0a7a 0x1cf424386ab09ae 0x59c1ea41eb82ce 0x2b8457341eb83d6) (w 0x1b403889f90246 0x2bac40a406d8b46 0x158a39ec185031a 0x20ac29f83d707a6))) (q (q (w 0x22340b3806d0e7a 0x140c28084fd1076 0x3ac33e86ab03d6 0x1b626b85a30cae) (w 0x1b435583cd10f1 0x7ae2ec860680db 0x108e21784231255 0x11f61b7847d1361)) (q (w 0x2bc426bc3f71309 0xf5429e80eb0cfa 0x2b5239ecc9b090e 0x159c1d1847700d2) (w 0x111c23f836f06be 0x190435585c70e7a 0x14f420b853b098a 0xaa4680473d80da)))) (q (q (q (w 0x225c06e80f905e6 0x159c0c2862908ee 0x171c27a835f19e2 0x1cf428186410cfa) (w 0x5da036c16700da 0xcd2157c635055e 0x1b2a39ec7331602 0x2bda3b9c0e501be)) (q (w 0x111c6bd47cb98f6 0x120429e853b07aa 0x1be2415cc9b090a 0x225e1bc86f98e5a) (w 0x2cdc566882d0675 0x1f3418d86c9194e 0x362c66480df05a2 0x4240b38085051a))) (q (q (w 0x20b61508c968f9b 0x1d24369821500ea 0x15ec48888790c2a 0x856224888d03aa) (w 0x165438183d11a89 0x85444180070dea 0x6cc127831706de 0x322414a8a8512d2)) (q (w 0x205457b830f0892 0x140427e8d5b0f9a 0x9441584f509f6 0x48406e888d0b6a) (w 0x59c0848bd3079a 0x3ac33e80850d56 0xe8a10ac06d03aa 0x12c67346d386be))))) (q (q (q (q (w 0x4742408485004a 0x2ff2243c4870242 0x159a0c9c8b90326 0x34521f2c3e507c2) (w 0x159a3a4c573079a 0x13d41af80dd08ee 0x171c320810917a6 0x1f3635582150e92)) (q (w 0xc6c1688d790241 0x344c45d80e501be 0x2144058109051a 0x1b40ea8a770f9a) (w 0x6841af8cf08f9b 0x1aac10a806d0e92 0x225c4b442158f9a 0x140457b8449000e))) (q (q (w 0x48424380250b6a 0x7540758109023a 0x21410a829f00da 0x15dc242406d8f9a) (w 0x59c036421595fa 0x14ec1ea8af080db 0x11dc1888694890f 0x614188c6290c82)) (q (w 0xc7c2ee869e8e93 0x20ae22789d48f9b 0x7b244bc06d1a19 0x2616084831d1a0a) (w 0x26c6210842d0029 0x121244bc985112d 0x8824c2c10706ea 0x1a6c242422182e2)))) (q (q (q (w 0x275608481ed144a 0x225c03686b710c5 0x29461508a90912f 0x1b644b806d1aed) (w 0x5ee317862502f5 0x80244bc1610a85 0x89c522857104ba 0xa6414b8347009e)) (q (w 0x1b1c384404f8c4e 0x29da2b8c27904bb 0xc743fe4ae1853e 0x2bae1798ab695cf) (w 0xbcc578c169141d 0x305e2f38a6297fb 0x89264dc61d0919 0x1ae44354225836a))) (q (q (w 0x145426c8542995f 0x21343ee887699cf 0x28dc16847dd90d6 0x37c07282251a03) (w 0x70452a4d05851a 0x164403281ce94ab 0x185c2484d5b8b26 0x35e602381229aef)) (q (w 0x35ee0c081830c69 0x362e40180eb1009 0x1f1403680eb0ee1 0x367e00e80130032) (w 0x145c24f837b0919 0xd1c1d68ad09b43 0x127c00d801f002a 0x240758b589b47)))))) (q (q (q (q (q (w 0x369e317848c9b4b 0x326a6d4c431157d 0x13844154c9b8c2e 0x484012811c9057) (w 0x70c1ba89ca9b57 0x2a061388a809397 0x310c28088590779 0xbfc17b826f0e0e)) (q (w 0x310e5dd83350672 0x36b65de8ac1137d 0x36be21d82850175 0x47409180471631) (w 0x19345314db189f2 0x2fcc032895694c7 0x19541be8c1680cb 0x357e1808d5e9b67))) (q (q (w 0x792555caab0921 0x13241de4db58462 0x11c01483429b6f 0x474091846908ca) (w 0x12402585849b73 0x2ba26ddca190242 0x2c1419c4dbd84de 0xa4c0248ca89b7f)) (q (w 0xb3c1698dab0242 0x12326e0ca851b7e 0x1dc26e1c6270c66 0x1f8626284cf0fc2) (w 0x317a6e2cb170d75 0x58c5074dc78bb2 0x18344a9856a941f 0xbf415482a5030a)))) (q (q (q (w 0xefc1f085f692a7 0x3ac036884087c3 0x372600287ec8bef 0x372e0bf81830b2d) (w 0x37363e286550702 0x362e402806d1b15 0x1bf26e7c4dd079d 0xddc1a187291366)) (q (w 0x2c5411781e49367 0xa4c37e41898312 0x178c519877b05a2 0x163a4d9c1291366) (w 0xb4c166804b0192 0x6ec63a88731566 0x171c55640c99366 0x11343208d7a8b1f))) (q (q (w 0x2ab62768dce9467 0x28ca58ac3dd0e9d 0x2354285466f8cde 0x28ce18e8c9c91ab) (w 0x19ba6e7c4c50d1d 0x149c1e7466f8ca6 0x5f42b745278a42 0x13b45f2456f8306)) (q (w 0x3746222846497cb 0x374e0c1817d1271 0x30fe0be8181187d 0x1ed259ccb390f69) (w 0x60406e80e9167e 0x2e342c04b3f82fa 0x2cfc32187b48b03 0x13245ba4b3f81d2))))) (q (q (q (q (w 0xbcc17e8b3896eb 0x7f259cc17d0302 0x39c3644b8d8872 0x191423a4dd581c2) (w 0x127454b4dd78932 0x376e324846e9bb3 0x1c726eec08b0279 0x2e2238ec649098a)) (q (w 0x129c2374ddf8c9a 0x378e30584829bc3 0xe8a5d1c6491745 0x2c0419c4de5885e) (w 0x17ec31781329bcf 0x18ec2538d4308e6 0x37ae06f86c09bd3 0xcde2a38873066d))) (q (q (w 0x2145418cc915ed 0x78411581f290e7 0xcec19a82e7103a 0x151c001800b066e) (w 0x6540ec86e48017 0x1b1c33187830dda 0xb840018a910e0e 0xc340855c8007)) (q (w 0xb841508b791522 0x185465f84b70016 0x48408e80df0186 0x1e405940038a8e) (w 0x30e49389e08017 0x7ce2138433155d 0xcde003896b18f5 0x3ac213c4cf1129)))) (q (q (q (w 0x18b434882be8867 0x140439e46818c86 0x16fc0b38109042a 0x59c5dd85610b82) (w 0x225436186b910da 0x11d41798693069e 0x189447c88f508e6 0x151c41d888d0cbe)) (q (w 0x18ec16a8a8f1106 0x6840c280f910f2 0x46e06e811a8d23 0x205442784a70d21) (w 0x308400246919126 0x11d4312865e8dcb 0xac415a87210c76 0xac644984a70476))) (q (q (w 0x29e42948c110efd 0x159431a84bd06ca 0x1cec22681a908ea 0x18ec42f88f9000a) (w 0xdbc6c645658ffa 0x6c44180a1082a 0x17fc2fc85c90266 0x14ec4ce877f09f6)) (q (w 0x11d43178451089e 0x1ff431d84c50e42 0x15940d381a91762 0x20765ea88828e7b) (w 0x614238834f1bd2 0x32c247cc8790ffa 0x249e5a68d450842 0x10ec658858b074d)))))))) (q (q (q (q (q (q (q (w 0x308403480730f5a 0x86c33d86350a9a 0x1ff4020846b035a 0xea421d87ac8437) (w 0x86c090806900e6 0x1ff431d873d11f2 0xaac15985650212 0x205425389e70cb2)) (q (w 0x23d432f421b909e 0x213c08487010c76 0x217a155c8151126 0x86c25382ab05da) (w 0x224c40a86910562 0x30aa10dc167109e 0x29ac097836503e6 0x3e423881470282))) (q (q (w 0x5840b187ad09d2 0x224c10d8a1a8283 0x86e17e8c0883e7 0x1eb2155c0411495) (w 0x26c41d442b1941e 0x162e2708aae8acb 0x1dfa32cc44d1bb1 0x273a348c10f0222)) (q (w 0x7cc0c2895505fa 0x37447b41f39126 0x1c0407c88148e03 0x213c62b8701830a) (w 0x23e614686cc8e7b 0x524b5ccf31711 0x28b24f0c4f309c2 0x524f3c655070e)))) (q (q (q (w 0x283e15584e509b2 0x283c23a86171b41 0x12643488041007a 0x131410d4a2d889a) (w 0x292c27a88949497 0x12525c185102a 0x126c1554b4d88f6 0x21b43fe8b4d1496)) (q (w 0x140d74a4b945a 0x28b44368a4b169b 0x2d32516c7fd08f6 0x292e39e87fd08f6) (w 0x12ec20684f3155d 0x11d430b84930922 0xf4020844d0556 0x1cf45168a4b0936))) (q (q (w 0x145c6bb42ab909e 0x113401e8a0f08ea 0x145c605440d8932 0x13640798aaf0efe) (w 0x19246ed847509ca 0x1264226840d035e 0x1f8c538881c881b 0x1ff443c81850a36)) (q (w 0x1034020834f0932 0x1cf451682ab10da 0x345436142ab909e 0x614470840d9106) (w 0x1a441a78879089a 0x21e2020c49b0082 0x1cf4020440d881a 0x11da020c84f03e6))))) (q (q (q (q (w 0x1dfc46f84bb019e 0xd402b81f1155e 0xe7c1d28421085a 0x19543a9838115de) (w 0x5ca40ecd150936 0x1c0442741738c92 0x233c12989668e03 0xe1c44185470b0a)) (q (w 0x237e1fa888d06de 0x2abc46f85291935 0x302417c84f309c2 0x192441e88150b82) (w 0x1c042388475098a 0x10440e844d030a 0x7cc39e88790556 0x13d423742ab909e))) (q (q (w 0xaac44a86410e03 0x126c4278041089a 0x8bc19d4041909e 0x11440b942ab846e) (w 0x1cf617c822482e7 0x25546af80df01ca 0x207614682d111ee 0x61441d888d102a)) (q (w 0x1ff4084806d112a 0xe1403c83a291bf 0x1c465585e292cf 0x7940f38cbb160a) (w 0x36340dd83711912 0x10ec4b34a0f8212 0x28b62518ad092cf 0x259c3d689a310da)))) (q (q (q (w 0xff46414a4b870a 0x2c16240848314e3 0x183c2df84ad021a 0x157c2b189270c22) (w 0x6141a7872106b2 0x157c43c45638ae6 0x183c23a8c05069e 0x23d42a84927887e)) (q (w 0x6cc4e489ab06de 0x11246448d4b0906 0x20743f18af702d6 0x61403688950212) (w 0x217c46f888d1076 0x75416d884f0082 0x220c06e81f30cae 0x36ac0348a0f0876))) (q (q (w 0x59c3d681210a92 0x10442f81091346 0x21e22a8c83b030a 0x220c568835f0ac6) (w 0x61441d888d141e 0x754084806d112a 0x120c634836f0946 0x154443684a3124e)) (q (w 0x19240c2810901ba 0x10442f81d511be 0x5022a8c84f03e6 0x13a42518baf0476) (w 0x2f4c08e886d01f2 0x75446f81090aa2 0x213c0f9804110be 0x5dc1798dce8283)))))) (q (q (q (q (q (w 0x1dfc22880f31206 0xd7c68e8a4b0b7a 0x5046b98c7d0352 0xb6c084806d112a) (w 0x75446f86490cae 0x213c0f9804110be 0x9e418b825c8283 0x18240d08ab08477)) (q (w 0x6144aa8689102a 0x12046228a7084bb 0xf6430584b31bc6 0x12ce2ab868f0d12) (w 0x154634486090ac1 0x16d463b800701d9 0x1b9c37a8d310002 0xc5c1688b010dfa))) (q (q (w 0x608482cf0636 0xbfc2e084b30aa1 0x167432d81090002 0x12ce0b38dbe81db) (w 0x1ccc3a788fd1602 0x158412083d905fe 0x20ec44689c50d12 0x196c40a81a110f2)) (q (w 0x18340a087fd030a 0x120c1fe82930c22 0x225408488b70c26 0x10442f884f00da) (w 0x59c4c8424183e6 0x7dc4c6886d1b8a 0x1a1407c88c1057e 0x2054324889505e6)))) (q (q (q (w 0xc6c25941f78b7a 0x2d2c257870718fe 0x17042df81f70d16 0x120c1b783fd0482) (w 0x18343098293116e 0x223468a80ed0516 0x21e408486571076 0x225432d88150342)) (q (w 0x10442f884f00da 0x5043fe818503e6 0x157c2df8af481db 0x21e430882950482) (w 0x16d45e988150342 0x5043fe81670242 0x3b408481850cb6 0x217c427806d112a))) (q (q (w 0x329a0fbc1f30082 0x20f45dc8b27066e 0x46cc88fc8483 0xc6c12085c10b7e) (w 0x7dc16782d1062e 0x2eec0908dab0b6a 0x42441d888d02ce 0x196c40a81a110f2)) (q (w 0x217c427806d112a 0x1ff40c281f30082 0x181a0fbc0ed0282 0xd3c51d8be903f2) (w 0x421b8573081a 0x21e444685bd0b82 0x225432d88150342 0x7cc020885f00da))))) (q (q (q (q (w 0x128c0a087fd030a 0x7e642781f710da 0x9745dc82ff0001 0x68443c888d03f2) (w 0x1b444a865b102a 0x7cc020885f109e 0x3b40a087fd030a 0xd3c1b78ad08003)) (q (w 0x1844309855f0906 0x7dc43684a30002 0x20540d0887901da 0x4240a087fd0cb6) (w 0x213c0368895030a 0x60f9804110be 0x1c2c0838c6104f1 0x92c38286fd0d92))) (q (q (w 0x1072020c33b066a 0x3b629f853b07f2 0x30920a0c4a30a85 0x148c1b241f38c72) (w 0x7e61c08ad083ef 0x11ca120c5ff0751 0x13a40a0425d89c2 0x114407984728283)) (q (w 0x18dc69e43378c92 0x192c3528a62881b 0x3429f44b38a96 0xdec00a4551899e) (w 0xf8c55f43ad875a 0x2afa2afc4bb0812 0x18ec6c0456389b2 0x192e35988128c6f)))) (q (q (q (w 0x2afc0468435171d 0x2f82352c16b0bde 0x10946d446e785e6 0x1bd61168334884b) (w 0x8923a7c35b12f5 0x167c52e48b78526 0x18e464d880906de 0xdbc4fd48c18376)) (q (w 0x4cc30d865e91bf 0x140c10a41338c9a 0x249e29588149207 0x7e45178359157d) (w 0x158a4bdc44d13ce 0x191415683b3080e 0x1264226897b1ac2 0x158e2e48d1c880f))) (q (q (w 0x2bbc1c0855f073d 0x10b42708abe8abf 0x48a4bdc2ad0766 0x20c3ca898d82ca) (w 0x3744bd83a900d2 0x16843f2835f18ae 0xd7c156855f1016 0x1e540b281208abf)) (q (w 0x3fc59780690106 0x2afa4bdc44d11c2 0x25ec21684090a46 0x157c6b08d2115de) (w 0x101c403455f8936 0x43c3c544078abe 0x25ee1cc84708abf 0x264640384c51321))))))) (q (q (q (w 0x26440b2843b0f29 0x13742124991900e 0x59c62144259322 0x279e0b38ab49323) (w 0x1bc056802b0245 0x1274226848c8057 0x172c68e40ad8c9e 0x20444ad8d8a93f7)) (q (w 0x274a507c67d0c96 0xc2251dc53d09f6 0xe04690865502f2 0x192c4088d8b1ac2) (w 0x28ea0bcc7b50cfa 0x108455f84530ce2 0x362c20b8425085a 0x109633e864b1022))) (q (q (w 0x28cc18e8cc7129d 0x20446c5849701fe 0x1a5251dc67d0c96 0x2fec3158a4b8bf2) (w 0x28ec30e8a5d8c5e 0x13ec2828b510f02 0x14fc29e84c5099a 0x20242ce880d0ffe)) (w 0x101c40183810caa 0x1aac40a81671b16 0x19f432588111ac2 0x14e3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139649050722388),(1,2109625644956748708408587375001619),(2,1026920227353051177),(3,1324114371378741267),(4,981902380337037398),(5,936836693155217543),(6,68725181653069),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(21,360305563516649477),(28,98967322140813),(32,17614035677211874224287235610173915140),(38,151043193563002863555249766407),(39,38386042690662957084099721668462919812),(47,761166618121920597),(49,1148517422460141730),(50,140203236565127),(54,139102516093015),(66,67),(67,564564738657337358001124933777),(68,936845490254913669),(71,7231902889799566033029),(73,1117016417612955768),(82,67102983767830900373586054),(83,8523726907),(85,74961370777932934717407352),(86,1121518367436087494),(87,15089936610131060293671),(88,1139531666433941652),(89,7674566190327542120583),(90,7674638250120938897544),(96,10404378035472652779547),(97,4612140932571314167849),(99,155037179535383),(100,51839470470605192897086062602573089942289376640546958022766018564),(102,477429394961874964),(104,47833453936662),(105,102266997989525),(108,9076770979996205965462),(109,9113637413006729183379),(113,262473513614020486333089488900),(117,16979255381),(118,12396648917279309037584),(134,47832111587335),(137,1108012517094187174),(141,81915763933192),(146,8523259942),(147,60480052568105),(148,66527433515093),(152,1126021967399051411),(153,9187550532426760912993),(155,9076798002144061571207),(156,118211795656837),(160,1013431976244936864),(164,1121518367436087446),(166,1004423675800354956),(167,252559716987521837668862337028),(168,123709958095064),(169,7969876198701979140116),(171,15369609380),(172,12913288357932669026375),(185,972894630655205523),(186,7859069662060277170216),(187,1031445275242807444),(188,9335079425928002871348),(189,127007754363015),(196,3837386693621563334694),(199,3837377684775725506565),(201,3837377684773577949189),(202,10773132750418941878276),(203,1035953269560516713),(204,14315123789751604518916),(206,125907236135081),(210,269902968788186869195566759980),(213,810742502202318980),(214,1026915284316102788),(215,1026919682362613892),(216,8523422683936004055175),(219,2150190453584401461496005454520324),(222,55528894341140),(223,140204376522848),(226,10847144907794660253702),(231,95668787273862),(232,126455112851590),(233,1148554259388268664),(235,36574064813484140019458089),(245,129756332163183),(246,5839044670),(249,1121523316177797284),(251,8449613206687674122437),(252,1040455223477985476),(254,1013430876867526816),(262,563003285440184340),(266,472934592031678486),(267,138551150149807),(269,68725651185700),(270,68726725238869),(272,1013431976714764433),(274,262463237744544753136515039236),(275,102266259734690),(282,8523595798),(284,73753182891143742128267432),(285,32038858730242633994928144),(286,110016861721360227189096492),(288,130306625011848),(296,3355828239),(298,990910679573176468),(302,9002997515050207035540),(306,74357461319977529968500898),(310,9150521906049252991096),(313,1148555359436914878),(324,572014334193483817),(328,257522056647699677509469937670),(334,262473816140686350512724017158),(336,468429893160902701),(341,7315234848),(342,125908847091925),(343,41543364945225077852526003675423219877),(344,1143993478645514281),(347,139104864944248),(348,123709890871443),(349,846777897163456660),(354,846777897163497605),(355,1031443076219535558),(356,468430990793490473),(369,1148538315999994054),(370,136347898544224),(373,1842020080779714564),(374,136903627808952),(375,6509740040),(376,1148555360443424943),(387,136904231075936),(388,139100905914530),(389,1144011623473594384),(390,140203034378340),(392,626468994877572400713564594212),(393,68726724976693),(402,140200551743650),(404,9335065932723052249140),(407,15503483006),(411,990910679572979859),(414,80273342496835),(417,32039670540121858879045636),(418,1148555359436914863),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(426,1459212463857246212),(427,1459221259950268420),(434,1031444175731146949),(437,6510067772),(438,1026937276964839556),(443,1468220762757849094),(444,1468229558850871302),(454,1035945575865442438),(464,32038969473756369778688004),(470,981902929958592674),(472,121508719485053),(473,125908511531215),(476,1148553160413692102),(477,140199813120052),(478,15053020595190753755202),(480,923326993851793540),(482,53332488609824),(483,932334193106534532),(484,7342691439533838475398),(485,986377388634980484),(486,8523620439),(487,119860593524899),(490,53332622811168),(495,108307734503444),(496,76775497444672370961154222),(498,1099004218328096973),(503,1143993478645817377),(512,38387453479846891496267846),(514,968383332164452484),(515,7933059317379904643124),(517,1076480171736342663),(518,139104663568484),(520,569517103277352646072343863432),(527,1013430876934627488),(529,981899629007347752),(530,9334993852581710037024),(531,9372080965826292457557),(533,1144038015041675390),(537,9371513496330056687701),(549,14351972260597132320786),(558,33539064479766),(568,990910679573102740),(571,1022438075987951764),(572,9261364524272049627284),(574,7674728292422779461664),(579,2515281263461055152098503842873376),(581,140203236540631),(583,999917878962077846),(586,140202229817479),(594,572010485164728400),(601,9187550532427632853094),(602,14757823148216879308818),(608,118761148940424),(619,51682885640271),(621,8523259926),(627,10000015382),(629,16980418723),(632,9335047913926496256052),(636,55531511914501),(648,1765480330611507246),(652,1842030525804879918),(659,1148540514956050595),(663,6510313552),(676,2751725575),(678,15436906723),(680,563003285440143392),(681,995413179688255574),(682,3726688205987186515988),(684,69827176136751),(687,7932910682650155450420),(689,1099005318041018564),(690,981903479177019525),(693,129757741613220),(695,139103590449315),(696,32038674262801896899411984),(704,98531513050719486512644174),(705,563007134804615245),(709,9371941402073915555966),(710,50583374045252),(711,139103724937380),(714,130857387475110),(716,563007134804648013),(717,631419243840446821342454792354),(725,68725986803765),(730,5838544903),(731,262474118076930293647676858374),(732,1819524075560099884),(733,982955826473932651420346269719),(737,1639370194458083372),(738,1639378441399271468),(745,139103590523025),(746,7969876220142590550098),(747,1135037413527748780),(752,127001042673703),(753,1648386740299874350),(760,140203236540623),(761,1130530511204114494),(762,135805055565988),(763,1139533859148005463),(795,9187469461036398715076),(805,136901278269492),(812,1121514519011033236),(813,8389042212),(814,46733808074805),(819,68726054076475),(822,15053110685878018850874),(823,1148557007630540963),(829,1144052860663341242),(832,1139548706783535252),(833,10773132750418941878293),(838,42374132388109497791028127430919815206),(840,1144032512986611838),(850,8818525550919724179508),(858,30830818516475327010717700),(862,1751936540138848260),(863,572024229395554336),(864,1769950938648330244),(865,468430992873914404),(866,140204444541154),(867,1751958533056086060),(868,1823994134176776196),(869,1842008532686258180),(870,11207589910),(871,19948751844240868136501252),(872,3252489),(873,1031441426616467592),(874,3318025),(875,3350793),(876,572024229395554366),(878,69826370846779),(879,3350799),(880,108312969494662),(881,108864805675144),(882,8412530502473175269384),(883,12684615712),(884,3318043),(885,3350811),(887,2535563671855448907461402672087084),(889,32947139744644019507281964),(890,34088149164064),(891,3252519),(892,2679079),(893,3350823),(894,1769972931565568044),(895,14352044320389790793794),(896,9335151498367663227076),(897,14499618272979467206722),(898,1819512527466643500),(899,1842030525603495980),(904,68727664902197),(905,1108005919353659542),(906,68916594074378699415814276),(907,3350845),(908,57181517570055),(910,959382182505652317),(911,3252549),(912,959375034069352613),(913,3318085),(914,8389484597),(915,69827377455136),(917,3252551),(918,3318087),(920,14794766178158820032578),(921,14942340130748496445506),(922,14610298737421724516418),(923,68727664771117),(924,15052948535398095282194),(925,1121517267924459668),(926,20771337532983820851159295846537904132),(927,932341890627543180),(929,127008023109777),(930,3318097),(931,7674638260566366494760),(932,626468994877572400713565511733),(933,1842018981268070406),(934,68725584339004),(935,134155788370125),(936,7896165820435117408342),(937,127008023158934),(939,12684083232),(942,8275485590897981956027835883208736),(943,3318111),(944,80273342496875),(946,3252585),(947,756685010740740136),(949,1026900988382969956),(952,954843394345042004),(953,1842008535035191302),(956,1134987379439861884),(959,1143994578694602878),(962,963850593599782998),(963,1035908187637710950),(964,1008886589873487968),(965,810728206269186100),(966,3984965149811403989012),(967,4021840609817492029444),(968,7268503610982702424105),(971,118760544542855),(972,15089828501748629823497),(978,722988418703555085364703068164),(979,563017029469773901),(983,544758907138607916221928480809),(985,626471413061253009550160412734),(987,9999712309),(988,124809201172684),(989,10000244789),(990,15053110685878018891834),(991,468396903785209861),(993,96218610139281),(995,69825498677335),(997,232759024621578380412907995140),(998,69827176489007),(999,2150190453584585937947240675246101),(1001,8523538485),(1002,2150098844208105591415721020260358),(1003,9002839869819178000532),(1004,6510051376),(1006,9297771570875368996948),(1008,4361203391989789400602839052197981),(1012,544992186539229222),(1019,1031445275444158597),(1024,1117012568181407864),(1031,11207688214),(1036,114362363207689),(1038,37782842869967503350857750),(1040,8389091360),(1042,4612172464368527114300),(1043,8449559153044570308740),(1044,9002979499002228670612),(1045,17114554581),(1046,468429893160771601),(1047,9002857885867424759941),(1048,1747442840008957956),(1050,1116972980930379896),(1052,123706333446184),(1054,4612172464368527310884),(1060,17614238573116594006839822205619388460),(1068,563003284902903825),(1075,279256165802909733),(1079,252569087675446006927650267140),(1081,3210111805280430899204),(1086,34088887427113),(1091,53330475032593),(1093,6510272532),(1095,4501469469831491633191),(1099,8302034753247350751265),(1100,46732801212438),(1101,69827377741886),(1102,51682885672982),(1103,68726255427661),(1104,69825297276990),(1105,118760410587272),(1106,1103494072113733764),(1107,46733271146546),(1108,5704745013),(1109,1148536666665402575),(1110,468430990793293846),(1111,563003286044123168),(1112,12818104342),(1113,5838733332),(1114,5839167541),(1115,262463237486290336104581316612),(1116,29139205685253),(1117,4161183766),(1118,53332153114644),(1119,9408839395470833500310),(1120,5050926649031868722322210707374121),(1121,123709488226454),(1122,9002984002601855647877),(1123,972894631594729605),(1124,1067469668241670228),(1125,9187586568370605433001),(1126,134702322122872),(1127,495453140528439366),(1128,977380083239649332),(1129,9408695258289840373905),(1130,262472306053458114634320543810),(1131,11208220725),(1132,32988368994321),(1133,7932847631706153353351),(1134,1139544861513105604),(1135,8191327264448818167846),(1136,1040450275608510614),(1137,9076798001593969721479),(1138,572017632124526614),(1139,9076770979996205637767),(1140,563000534513369133),(1141,1652879341253935148),(1142,122060287959175),(1143,8523825246),(1144,1040449722765156487),(1145,8486529217774857560160),(1146,1112492474403037332),(1147,3557064724),(1148,11207614486),(1149,139104663568468),(1150,262470492037476332793191841836),(1151,9408839381174900383916),(1152,1098981675520925843),(1153,4685945929314459115542),(1154,4575283464424686755886),(1155,136903559987286),(1156,118761014739080),(1157,1108004270019068039),(1158,118761551667347),(1159,56630687973383),(1160,69219120699700039325655188),(1161,262470492295739762522475110406),(1162,47834460618772),(1163,69825498669118),(1164,46733808001044),(1165,127005942423687),(1166,810733154071511092),(1167,4026966036),(1168,74357940935342691024781490),(1169,123616465476733269268643844),(1170,118761551667348),(1171,1004420926484234292),(1172,47834460635158),(1173,981897982156013608),(1174,69827377725500),(1175,136903425769556),(1176,14966317178),(1177,8523218976),(1178,8523235366),(1179,69827377725493),(1180,125909249728676),(1181,74357940935341590908985522),(1182,544996034964398118),(1183,118761014722696),(1184,6308946002),(1185,13540387581146570522690),(1186,274854729019115366590001463342),(1187,1819512527466668073),(1188,563017029805285453),(1189,8523595814),(1190,32038969451239472898433028),(1191,6510067760),(1192,477438192128532521),(1193,1031432075196407828),(1194,4026966052),(1195,140203236565158),(1196,554002134774620196),(1197,16980336855),(1198,1139544861513105613),(1199,4161183782),(1200,463926291520200745),(1201,81919790981188),(1202,130300517498972),(1203,127006747533447),(1204,5839142982),(1205,9076838540037124849815),(1206,3800484171886811750438),(1207,8523227183),(1208,11208220722),(1209,90713266470932),(1210,11878760480),(1211,68725651447861),(1212,6510329948),(1213,8117540287063730061449),(1214,463922444504784918),(1215,68725987065941),(1216,1148555905367113890),(1217,68723033899040),(1218,56631157776391),(1219,69825498636358),(1220,906210194384796718875747663942),(1221,74356907868128918664118280),(1222,53327656263688),(1223,69218234859624297375694901),(1224,37782843009597785174949905),(1225,69827377856604),(1226,73752924623181822760534108),(1227,8389304373),(1228,1787965337157812228),(1229,414377898519330836),(1230,1121526064957112516),(1231,4686022489958167199788),(1232,563009333223538710),(1233,53329065590801),(1234,10133946406),(1235,74357940935341591244529842),(1236,3557081110),(1237,7859141737249454276770),(1238,563017029805252677),(1239,21104030009139818081447655068085469228),(1240,14631444613),(1241,772468305686193598763437011873823321774538820354471936004),(1242,50583239688245),(1243,5704687652),(1244,139100301541428),(1245,6641584539998488272936),(1246,136901278285876),(1247,1783483730447679532),(1248,495453140528119846),(1249,9408965512754617892927),(1250,68726725247027),(1251,68725651152941),(1252,103915996954786),(1253,6912925703),(1254,563000536661000252),(1255,139654687867004),(1256,16711139452),(1257,1126021967399051474),(1258,572014334193623110),(1259,139103590695076),(1260,382843355278901268),(1261,936845489248239752),(1262,9002839869819446468756),(1263,46732801359908),(1264,121510330744965),(1265,69825297104947),(1266,1035950524204638342),(1267,68725986992208),(1268,13355376725),(1269,247613700556247612757293187076),(1270,563003285574426677),(1271,136905708183736),(1272,5839167558),(1273,9408965512754617868478),(1274,1148553160883396798),(1275,68725986992181),(1276,468429889805295621),(1277,1099005318040944813),(1278,572010485164728352),(1279,3837386693624248025165),(1280,1031448573777354885),(1281,563000534983155732),(1282,9371909852130196578344),(1283,1148553160883421371),(1284,136903425753172),(1285,262474421489161483201370275844),(1286,563017030140862524),(1287,139102919229492),(1288,9371594577064052989984),(1289,311992929939422362203222278210),(1290,130300517253180),(1291,68727664844845),(1292,544992186538844167),(1293,139654687866976),(1294,1121523314164293758),(1295,9002984003701568995476),(1296,382843355748802580),(1297,314470321470415540720478142508),(1298,4058752127208035762198),(1299,7674638264415596716168),(1300,1121523316177813670),(1301,110016824845891427021455428),(1302,123709353935044),(1303,127008694296791),(1304,9076770979995400183955),(1305,8523726870),(1306,1121530463137751224),(1307,218257487486980),(1308,69827377856572),(1309,4081380777964692109938900110954073869928480820),(1310,1121531562515169464),(1311,1121523316177961144),(1312,8523726942),(1313,1148544913472413864),(1314,1108012517093875847),(1315,1022420481855627428),(1316,1022418282630906004),(1317,9335178535360335151292),(1318,127008761372838),(1319,127008962699430),(1320,2515281265576933626857288125284398),(1321,1031425481885761669),(1322,495453140528439343),(1323,1040450275138142343),(1324,136354542370936),(1325,8117414159882596286597),(1326,76473561142185740193128636),(1327,1071978770998018193),(1328,69826371133527),(1329,1121527164602982598),(1330,69827377872958),(1331,1040455223477338247),(1332,32040223973969267557703684),(1333,125355601207437),(1334,495453140528414761),(1335,7822234720708013883476),(1336,626466575586906930340503879732),(1337,1135026966690889852),(1338,314468809833471633322033012780),(1339,139103724535895),(1340,14429888659),(1341,8389484636),(1342,34088216174613),(1343,9335178535360133562461),(1344,68722496970784),(1345,5838979091),(1346,507923),(1347,1099004218327802025),(1348,53332421550148),(1349,572010485097603104),(1350,722988418740655753939327975428),(1351,1121530463137759416),(1352,37480611392548597437677612),(1353,127008962683044),(1354,2150190453584585906418744278794244),(1355,9187451443338951557268),(1356,9150544409203177455736),(1357,563005484933161020),(1358,468430992672604201),(1359,269901155104287026273338302525),(1360,441403896880578610),(1361,9003002018649834406069),(1362,1139529467276443853),(1363,1117015317564457080),(1364,7674638256168252801157),(1365,609131789255712075314554159166),(1366,123709890871459),(1367,1144034165945630846),(1369,544992182982221832),(1370,563003285440167968),(1371,16912310332),(1372,120960709206197),(1373,125907840303268),(1374,468429892288651341),(1375,981897982156111924),(1376,8389361723),(1377,9408965508355497582782),(1378,1148544913472413846),(1379,8744783630414852522182),(1380,1117010915222388856),(1381,69827176046639),(1382,1819512527668027438),(1383,69825296998447),(1384,123709555261636),(1385,9408947493957323702462),(1386,9999482888),(1387,9150431836806961201300),(1388,69822209974304),(1389,37480722203628425615786028),(1390,4686035998007800537120),(1391,139104864895072),(1392,139103723774005),(1393,110621398422651286210592814),(1394,6912622639),(1395,139649251532840),(1396,32039854998555396720312336),(1397,16912982123),(1398,9408956488511254487160),(1399,127008492937429),(1400,53330340814865),(1401,2576128491365168170659189658861612),(1402,3099395315889445421062),(1403,25389877416323669033009156),(1404,1108007568553975958),(1405,50583642480708),(1406,51682885287958),(1407,1139542110049312935),(1408,222108462866476),(1409,68723436593188),(1410,262474119257706582842947059718),(1411,27491079413798),(1412,1031448024491663570),(1413,1139547059999326328),(1414,76473561164703735578198178),(1415,468430992873758767),(1416,1035953269896061033),(1417,46731995906053),(1418,269902968640626434002379194434),(1419,1148547662855405744),(1420,262473817100029646078455365636),(1421,3837386691975785865248),(1422,29139809861637),(1423,74357129229057803178737672),(1424,1135029716073300092),(1425,486445941273698372),(1426,56631627472937),(1428,1837515932202229766),(1429,20605184100368234123130393486312914948),(1430,572025878461669447),(1432,136354073288824),(1433,37480722217145821701881905),(1434,8523702366),(1435,2150190453584585924434242635448324),(1436,1098995418006528061),(1437,572025877991931983),(1438,572024229798355023),(1439,139099160354837),(1440,8523595835),(1441,130857387729111),(1442,544988887400505429),(1443,1121523315238346888),(1444,8523849822),(1447,314468810276292576331453448254),(1448,122408425186410819356295234),(1449,119688342092277903713206338),(1450,8523833382),(1451,8523287566048020906046),(1452,981901280825409620),(1453,121502545084448),(1454,4161232934),(1455,1004420928631717972),(1456,9076838535088383058089),(1457,15101255815),(1458,563003286044188704),(1459,8389492795),(1460,1098981675520778292),(1461,9076798001593969074199),(1462,8523395679381877997718),(1463,7859209291242790887558),(1464,1067443828376248418),(1465,972891882479747205),(1466,68726725288027),(1467,1040453574210543639),(1468,468430992873742368),(1469,1108004270019068111),(1470,972891882010058887),(1471,972895730971844743),(1472,66498779337645340180627590),(1473,69827377872990),(1474,69822142816288),(1475,118761216065669),(1476,9076838540037124849798),(1477,8412688191693260423366),(1478,1013430876867133585),(1479,936844940499099788),(1480,1148517422661386385),(1481,123709488275664),(1482,631423777755163390550354501794),(1483,1002768005627685544232784904196),(1484,8523188488507969568903),(1485,77077728904088974469177506),(1486,7674638263316085088392),(1487,4021863141561068118101),(1488,14905203422929881440260),(1489,8117553797861740028052),(1490,1099004218327867565),(1491,1099008066954502308),(1492,1121526065091354820),(1493,9076770979996407218326),(1494,815243901531111464),(1497,7859128219301800099880),(1498,1121527164602982497),(1499,1121531563521794232),(1500,544994935452770340),(1501,563003285842878496),(1502,68725651120160),(1503,52232909922324),(1504,4161085457),(1505,712771),(1506,5704802357),(1507,75566940623003906559590578),(1508,68725584339012),(1509,9003002018649834406021),(1510,9187469459386929922181),(1511,56628405936150),(1512,68725986992195),(1513,6509740052),(1515,923334691372802184),(1516,34087612186641),(1517,120960776315013),(1518,9408843893572164190248),(1519,1116968032187777040),(1520,8523317280),(1521,7674777876554405118097),(1522,1013431976446238880),(1523,135255434215631),(1525,9002984002601856114836),(1526,53881573187643),(1527,8523317296),(1528,88255274419400942389723140),(1529,140203236565190),(1530,8302034753247350743200),(1531,53329065574417),(1532,8302034751047790231645),(1533,130857387704535),(1534,103910358720529),(1535,1031443076219043987),(1536,8486529173794392449040),(1537,9003002018649833898131),(1538,1031443076219551892),(1539,1040455773166305414),(1540,563000534983155748),(1542,1040450275608395912),(1543,999917878962151559),(1544,1121518367436087431),(1545,140203236311206),(1546,53330475081745),(1547,1108012517295775942),(1548,1121523315976626344),(1549,990895282853142668),(1550,486445391383273513),(1551,55531041890345),(1553,69827377766487),(1555,1098996520874180756),(1556,139102651064525),(1558,1040450275138724036),(1559,130857387614374),(1560,1013431976446263501),(1561,8523235350),(1562,9224385468831423414426),(1563,53332153114677),(1564,32989308690452),(1565,1121523316177952936),(1566,56630687735849),(1567,1098995419416273059),(1568,563003285440069692),(1570,47834259144711),(1571,127002116546622),(1572,9150242661430939549736),(1573,55528894308372),(1574,15503188055),(1575,15089616805076205092868),(1576,69825297104934),(1577,140203236565207),(1578,6308946005),(1579,125908511531156),(1580,1121523315975774305),(1581,9261373532570748764310),(1582,631423777755100336306609701014),(1583,572025879535558743),(1584,17593662578695),(1585,69825498636373),(1586,123314344747336099095494722),(1587,4464575992129231691817),(1588,3837314625581896466439),(1589,454892702778163205),(1590,468430988847120391),(1591,2990417),(1592,5839044627),(1593,4094124070),(1594,57181517258799),(1595,5838635016),(1596,3099395315890183536646),(1597,6308945939),(1600,76771438557433324471173196),(1602,1148538315932745878),(1603,20771337617170997999964174930765987844),(1604,5838782483),(1605,563017029335531597),(1606,37935298805765),(1607,6308945958),(1608,15503843494),(1609,981897982155816976),(1610,31435797989182994966487072),(1611,4026900497),(1612,1040455223477985427),(1613,1103503968993730758),(1614,69826370846742),(1615,3763487110841554223108),(1616,2576128491667288936085707345477676),(1617,46733271195701),(1618,972894630789054597),(1619,252559716987521837668862312452),(1620,262463237744553761983627837444),(1622,2150158271677774314969489413120046),(1623,138555176222816),(1624,130855843766437),(1625,4685932413567103205380),(1626,1008926177124515936),(1627,262470492037476332790507159556),(1628,1819512527600820256),(1629,495453140527923222),(1630,454892702778335252),(1631,7181320242),(1632,125909249466501),(1633,55528894382125),(1634,119687567288493311217205314),(1635,1648378493358686257),(1636,5838979125),(1637,3726656680787848798228),(1638,572025878663061566),(1639,626471413061253009550160543838),(1640,237713202851742561160629633028),(1641,69825901010985),(1642,139100570427539),(1643,2576168108166508387948204992708652),(1644,46732801130504),(1645,136904567349432),(1646,139654956302432),(1647,29140078370836),(1648,572018181947047958),(1649,127002116628567),(1650,3689691126247949647876),(1651,8302021240249244057760),(1652,33551602663459632861003820),(1653,7305658333200229924999),(1654,1108016365720846423),(1655,119688268305299409180672066),(1656,139103590449316),(1658,441397847687389234),(1659,8523825262),(1660,1040491),(1661,29140078297108),(1662,9335043388883439091857),(1663,16912310364),(1664,1787965339305558020),(1665,499956188252192790),(1666,982956430162043181591093911573),(1667,468396903785177096),(1668,9408974493560760926310),(1669,495453140528185385),(1670,16979574880),(1671,139100301295668),(1672,14905541229190247309356),(1673,459414994304696340),(1675,9408974510600371904551),(1676,12027628455864977121286),(1677,1148544913941127187),(1678,1099008066954502340),(1679,9408870925062982385760),(1680,8412526037911579992116),(1681,14905532219788747939872),(1682,37782953708079374922121269),(1683,1035947774888738918),(1684,436900846203306001),(1685,1040457421158785193),(1686,68726725247029),(1687,67623992074276),(1688,10847144917140509089798),(1689,1099005318040723589),(1690,6862949995027451101320),(1691,14315123785353289572356),(1692,418881500093194260),(1693,9371954865036054929461),(1695,20771439044079435217917081348699865134),(1696,110621398517228526578942012),(1697,75264635322571110884180116),(1698,1076487319165960318),(1699,722987208043732520057752944644),(1700,2751643665),(1701,936844940499099784),(1702,14831853662),(1703,981899631423553588),(1704,47831507533831),(1705,1139544861982810300),(1706,314473646016437503046470615084),(1707,2751627281),(1708,262463237855265752722788368388),(1709,9076870067985174610088),(1710,2150158270771006118239079124811820),(1711,562979093835259945),(1712,8486529193585601749044),(1713,936862535100989575),(1714,9335151509363719110844),(1715,238718270792957957),(1716,1026937276964839565),(1717,114362498449417),(1718,7859123705255805616180),(1719,8486511172590022500448),(1720,9224371956932157210771),(1722,51683154124822),(1724,17593729712135),(1725,1126035163149123747),(1726,69822545518633),(1727,55529364168745),(1729,1139537160501665897),(1730,1026887242675462247),(1731,53332152754193),(1732,8781650092566125265071),(1733,1139528365549494324),(1734,56630687875113),(1735,65894242622850078675615876),(1736,8781650092566125265031),(1737,2251609936497372893390938084573223),(1738,14462814863972964352041),(1739,103906600550417),(1741,837766849014022289),(1742,1099004218327990381),(1743,139102583545977),(1744,1108009217821393103),(1745,8302016736099391078562),(1746,9335034403677772824780),(1747,9076820523440800456902),(1749,2147663877),(1750,14610384314611676856352),(1751,779210706197250184),(1752,32040260876468462656159764),(1753,127008962699471),(1754,3837197513300155637798),(1755,1010196854899879905402200621122),(1756,32039928803546090067722260),(1757,36573843430036157654892551),(1758,262470492148165809932798926895),(1759,34088014839830),(1760,3911007015289644908566),(1761,999917878962077875),(1763,1076430138319315031),(1764,8412679167448890220630),(1765,135255433986211),(1766,15503482966),(1768,50583239294995),(1769,15369674915),(1770,1824004582758588422),(1771,69219305176161721517637780),(1773,8117540287063797563573),(1774,6936754982421592703121),(1775,9187519004479382159494),(1776,9187577547977010069700),(1777,67625804152854),(1778,923346788416626824),(1779,1819512526795538464),(1781,14499438108649581494276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x292c04083e70745 0x2f9c5fd878b157e 0x18bc22a845302f6 0x1954690862b0c3a) (w 0x20446c58d610702 0xb4a0bdc67d0c96 0x1df44cc831d0092 0x3fc51d80e10242)) (q (w 0x13ec28284971b62 0x20343ff853b09f2 0x19f432588111b16 0x6cc4a5404982ce) (w 0x1652558c5970efb 0x186c3be86291496 0x12426285331562 0x59c2128a7102f6))) (q (q (w 0xe0432a88090b3a 0x362c203880302f2 0x20446b086ab102a 0x126687867d0c96) (w 0x2afa0bcc95b157d 0x10b4210817b941e 0x25bc1168a90884b 0xc74053894f066a)) (q (w 0x176440681670cfa 0x20542e384250c0e 0x12435b88070d56 0x148c2948abe884b) (w 0x16842a5880a8efb 0xce2507c7e50472 0xc744dc4a7182d2 0x343c538ca711563)))) (q (q (q (w 0x9a450782870f2a 0x12431f85c7084a 0x12633e864b1022 0x362c15683b309e1) (w 0xab633e864b1022 0xca21d9cab1129d 0x362c1d988071b42 0x8e4317862304d2)) (q (w 0x192c40885c70c7e 0xbcc3ec43298cfa 0xca435b8695100e 0x171c31f82390c52) (w 0x9a4538423984d2 0x8e468782870f2a 0x1adc1d988068473 0xece0b388068653))) (q (q (w 0x174c0bc44258d6e 0x32b41fa84190f2a 0x2d041ea853d159e 0xca46c5880d0ffe) (w 0x109435588151516 0xab440186b7100e 0x5e633e864b1022 0x29a2278c60b19ed)) (q (w 0x11941e98a0f805e 0x17642788a7188c6 0x203420b85330c0e 0x32345344ab18a0a) (w 0x1a9467e4acf88c2 0x20446c5895b0f6a 0x23f2352c67d0c96 0x2c9e13a826f1a22))))) (q (q (q (q (w 0x1e5421d86a50c0d 0x13c423380dd164e 0x353a278c80d0ffe 0x13c42ec8607085a) (w 0x13345a8895b159e 0x1ffc5588b5b0a7e 0x20445458d8b101a 0x5e4282867d0c96)) (q (w 0x109419486ab102a 0x200c11c86b7100e 0x5e62a785c7055a 0x8e61ae809107e5) (w 0x2bcc65682a10675 0x14f440a84c71682 0x29427d852b0a76 0x233c58d858504a6))) (q (q (w 0x1ffc0fe880702d2 0xdec1b78049101a 0x20241c0880b0a8e 0x200c1e8879502f2) (w 0x1e2c095810f1852 0x10b42e684f70472 0xe0c3da895b075a 0x19f432588111b16)) (q (w 0x1c0c5798510814b 0x2c8a156c53b098e 0x2d4c56d899906a6 0xab435588151516) (w 0x233c58d8b79105a 0x5840b688071b76 0x8e43c580bd014a 0x173461484f71006)))) (q (q (q (w 0x256c1d683d1085a 0x1243da880d0ffe 0x202c2a3838306de 0x192c4088d8b0702) (w 0x1e540bc88090cfa 0x205414487e4814b 0x202c024836f0d56 0x192c4088d8b0702)) (q (w 0x2dc410042ad8cfa 0xab414380830c0e 0x233c2c285d90366 0x202c2a3836f0092) (w 0x192c4088d8b0702 0x10ec0bc88090cfa 0xc7444340a5814a 0x2c48e8142855b))) (q (q (w 0xab43ca808d02d6 0xc2460d432985e6 0x5ac0058b8f0f16 0xca45788795011a) (w 0x10b43da84f70472 0x26e43f28d0f0b9a 0x123c476855e8653 0xd3c515846689e3)) (q (w 0x11403d874b0746 0x188437386948a23 0x115408784970c2e 0xef40b385110f16) (w 0x2d4427f85050eea 0x362c40687ff09f6 0x12468780a51012 0x19f4325881102f2)))))) (q (q (q (q (q (w 0x82457182a08a23 0x9bc65642098606 0x1c3c3bd82090676 0x2d0437f870315d2) (w 0x2344ed42098a7a 0x10643ca82870106 0x59c545853d0412 0x10b41e8880d0ffe)) (q (w 0xca427b82390a22 0x10b42e68c291006 0x20240248d8b07a2 0x19f4325881102f2) (w 0x13c2194c9b91a1e 0xca40bd451189f6 0xca65c3851082f7 0x2ba44cc8a3718c1))) (q (q (w 0x36c455e80e116a6 0x1a9627c84ff0a7e 0x176440585470b01 0xfd423d8a5f0e86) (w 0x25401589988dcf 0x36ec34d85dd150a 0x1c3e39585470b02 0x1c3c40586551475)) (q (w 0x1e0439586e70f2a 0x133436f8b5116a6 0x1094352853318ca 0x1ffc194849b1006) (w 0x20246c5847b101a 0x5ec21083f5014a 0x20440bc8d0f0092 0x1aac40a867d0c96)))) (q (q (q (w 0x82433488ee8653 0xfd4404880d0ffe 0x5e402483d502f6 0x1e540b28d0f0cfa) (w 0x1aac40a80a514be 0x2902104cd0f02f6 0x1aac40a82090bb2 0x362c29483290413)) (q (w 0x5ec33e864b1022 0x1b6c38787948653 0x1cac38185330dce 0x10945a984ff0d4a) (w 0x122435588150412 0x20343ff89ff1716 0x5e4404804908f6 0x10841fa83bf014a))) (q (q (w 0x362c2268803087e 0x18bc5f3880b1a1e 0x2044194862502f6 0x2aa2024c67d0c96) (w 0xd0c231407d80fa 0x59c5f040a581ce 0x1ec1bf86d282f3 0xd64279846e82f7)) (q (w 0x124c24786170efa 0x444226849b0706 0xca607b8d6c8413 0x30440a480cf0691) (w 0x13cc3be40cf815a 0xefe088855e8687 0xd0e1a182550ef9 0xeb424884bf01b5))))) (q (q (q (q (w 0xd843c584f1077e 0xd0c22687b50412 0x12441b083be81b7 0x113406d84730c2e) (w 0xa4c6c940db8686 0x29d453282cf05a6 0x1414212cb4909fe 0x3fc11b85bf1692)) (q (w 0x204c404892d1326 0x190432284c50922 0x36c23a84710c2e 0x113440687ff100e) (w 0xf2a06dc4e90686 0xeb41b084c301aa 0x124409b80d5889a 0x11c430b86191936))) (q (q (w 0x11343da80db08e6 0xd9c1df40db8686 0xd0c30b849108e2 0x13cc22680db17d6) (w 0x82419440db81b6 0x12440940db81b6 0xd9e51b87348687 0xf2623783c90985)) (q (w 0x5e4244c22d0671 0x124e0b3831d1b82 0x36a04bc097016d 0xd6406a40db8936) (w 0xca423984710c32 0x126c57c8209091a 0x2054329844d0f6a 0x8b46e040d581b6)))) (q (q (q (w 0xca61b5894f0413 0x249a25fc63b1bc1 0x33c39d44c381b6 0x33e226849d179a) (w 0x35626284c301a9 0x151c5878dbb1951 0x165c1c981f28987 0x19342a581f503f6)) (q (w 0x13c60728dea83f7 0x22e4072802711ed 0x2e217800a8abf 0x205a352c02906a9) (w 0x248236dc83700da 0x152c5d246e788ae 0x115c49d470f8c8e 0x22e63238ba48eeb))) (q (q (w 0x166a021c0f50085 0x3ac3f6459b8cee 0xd942b346778fd6 0x2044094880486cb) (w 0x19141b2491d9006 0x212c075885a86cb 0xe601c83f29243 0x93420184af1289)) (q (w 0x2adc19986a10d3e 0x198c38883dd0cfa 0x27ea1f9c2fd125a 0xe92493c64506be) (w 0x23f249dc349068e 0xcd4347824b07ae 0x276e5de8ac10676 0xde61bc86f91a61))))))) (q (q (q (q (q (q (w 0x1a246a083dd1285 0x1a2c2578663125a 0x299444d84030cc6 0xbf432487b48df3) (w 0x15443949fb9672 0x7b445982d31b56 0x15dc16948738212 0x2f1a4ffc10903da)) (q (w 0x45419a4a2b8c8a 0x29605284689477 0x2906663896f11d5 0x94c554c10905a5) (w 0x1be417b82ff19d2 0x100c18e87ff101a 0x204c402866311de 0x8bc3444ab19b16))) (q (q (w 0x73a55bc2ff0666 0x165420a805d04c2 0x2af63248c3e84c3 0x2572259c5730965) (w 0x19342c8495d8c7e 0x5be0b78b8c959f 0x7e2163c4a7058d 0x11346eb41f9893e)) (q (w 0x2c3e31d8d4295c7 0xde22cdc6290b35 0x16bc674437980aa 0x2cbe2d08d0a964f) (w 0xf8259cc3cf1b45 0x167c0c443e187d2 0xfa618d8dbe8313 0xaba5a5c2111b79)))) (q (q (q (w 0x60402742af8c8e 0x2d2e5a58cac809f 0x36ea5a6ca7b1b59 0x29ec4ed4b5b8b3a) (w 0x130e2ce84c293b7 0x2dc6440859d10ed 0xb4447b81db1a25 0x42409480e9051a)) (q (w 0x11844c78d2c83b7 0xb0a4c7c2fd069e 0x3ac48a80dd15d6 0x33bc626889495d7) (w 0xdbc1b98bf308c6 0x21422080eb1252 0x2e36358889486e7 0x39c3a582eb06e5))) (q (q (w 0x7542d287650eda 0x2bac04285730a9e 0x152c66088b9009e 0x684695834f0252) (w 0x34ac1a789150c8e 0xdce2848702809f 0xdca0edc1db1029 0x198c62a87a70a0e)) (q (w 0x2140758813101a 0x15cc35881da86e7 0x3a468941db809e 0x1da402781db06e6) (w 0x4a42a781d50b4a 0xe40ab404f8ae6 0x29ec50740398b92 0x9820edc46308ca))))) (q (q (q (q (w 0x10dc2f3851d06fa 0x158e1ad856286e7 0x1d3410e8a9f15f5 0x169622083af0996) (w 0x6c00a834917e5 0x13c1b98aaf003e 0x356a1b9cc4d065e 0x164e303859304b6)) (q (w 0x158c32384ed0071 0x13c21b837306b6 0x1834622874a8073 0x134c645876308ca) (w 0x24a41fe8c810a1a 0x20ec220853118aa 0x13e08480eb112a 0x313401c84ad0d62))) (q (q (w 0x220418e89fe8073 0xe601c80eb0252 0x33dc4ff85af169d 0x2e321b9c129063a) (w 0x13a01cc0eb0072 0xe42a786b10b4a 0x1db61438be28ed3 0xdca4ffc2ff192d)) (q (w 0xe4331854f010a 0xd3c6b540398ed2 0x24a41b78915023e 0x58c0418c0086e7) (w 0xdbc588847d0746 0xe6c44b81208ed3 0xf846b4439b80d2 0x1ac414387c30176)))) (q (q (q (w 0x10dc0b081631802 0x36141de48979622 0x484025874b193e 0x132c269839b112e) (w 0x1da41a78463098a 0x13ec1b980e701c2 0x24a444e834107fa 0x2dc421b844108b2)) (q (w 0xe609480eb0072 0x132c10e8b9f0b49 0x42401c43418252 0x21dc2d187fa8073) (w 0xe6626803886e7 0x1ac444a8341009d 0x255201cc0eb0072 0x13e1808a390466))) (q (q (w 0x36cc517835b1671 0x18f45db41f983f2 0x1a2a1cdc64f05aa 0x210a2d2c665095e) (w 0x4143a5466581d6 0x15723b4c1230242 0x2c1c0f248978456 0xb7e16f845c941f)) (q (w 0x300a005c08d0015 0xe3c2c9445d81e2 0x152c32a85910342 0x164e3238d1d174e) (w 0x1ad254fc1091609 0xb5454746b58aee 0x22cc6ea8d2295d7 0x39c08f4b059aa2)))))) (q (q (q (q (q (w 0x1b44224b0780e2 0xff45964b3981d6 0xfec1fc8b82965b 0x1fec03687ea969f) (w 0x93c12b8586971b 0x2e960fa83a6973f 0x2e2a5d3c531195d 0x2aa25d7c39f07ce)) (q (w 0x2f1e18e8bb18376 0x22b25eac4e917b5 0x2a12456c5a10376 0x1af414980c519ea) (w 0x8cc54686ed0d8e 0x151c3618b23005a 0x2f8e5f283ac818b 0x2c225f4c12f1869))) (q (q (w 0x1a9a26cc44f09b2 0x5943d54b098bf2 0x300e2be88e49803 0x302e4a7822d06d5) (w 0x34d2194c1670651 0x6ec43b87fb0342 0x32240d987df1772 0x22042cd82729837)) (q (w 0x6cc27d836f1836 0x322463d821f0906 0x204c57b80630892 0x8a417d8231046e) (w 0x42409487df106e 0x1b2406f8a90843f 0x20dc444821f0e0a 0x87e18b831b062a)))) (q (q (q (w 0x13f40e2866d111d 0x31ec14a848303ba 0x1b2437b84491912 0xc6c38289bf0e0e) (w 0x16d410f833b062e 0x22546d5812100d2 0x424194811d0926 0x7760b38889106e)) (q (w 0x204c031816b0f85 0x2bda2cdc7df01be 0x1fec3d5859b12aa 0x8a4138822b192e) (w 0x16d410f833b03ba 0x22540908dab00d2 0x59c2498329023a 0x42409488371112))) (q (q (w 0x87e17387bc83bb 0x84c10583171b81 0xca60458dae8427 0x166e5d380391121) (w 0x13344cc8cc50ba9 0x40c08380690052 0xd3c08e812308ca 0x110441b8889122a)) (q (w 0x21ac23d84590956 0x131c59541078b36 0x227429d805307ee 0x222423f83d50a7a) (w 0x166c4358441106e 0x21bc09043f781ce 0x1d7422082eb1246 0x3841fb850109fa))))) (q (q (q (q (w 0x20dc444810701ce 0x59c2cd886b0882 0xde2083c59b10d6 0x322454189290aee) (w 0x41a085c1290216 0x22521fbc69713a2 0x166c43583f718c6 0x484070886e87ef)) (q (w 0x4242208b0717a6 0xd6c6f2447f82ce 0x2fcc67188948aef 0x128c1ca885d10d6) (w 0x6ac0798bff18ae 0x249c549807f0ef2 0x22041b9835f12ce 0x22521cac7fb0b42))) (q (q (w 0xa645158651130e 0x2dbc5d18779097a 0xd7c2a587df1982 0x5da25ec44f06de) (w 0x6ac01e859b89c2 0x29cc22784bd897a 0xe8c24d837d10ba 0x259c1ca83a90fba)) (q (w 0x2a4c1af89270ac6 0x168c1b984590c8a 0x1fec21d85a11102 0x148c4b58496872b) (w 0x29cc2eac4530caa 0x152c6d983810aee 0x15dc03c8b888aef 0x41c42e83810caa)))) (q (q (q (w 0x152c32b8395109a 0xdcc3fd85a11102 0x10dc6c3886a820f 0xe563fd81070f56) (w 0x1fec0838d870f55 0x128c6168a72820f 0xe54083886b09b2 0x2134322835f0ac6)) (q (w 0x1684440837307ee 0x10b41d141078ff6 0x1642ea8a7306b6 0x293c1c083959712) (w 0x21742a586551b66 0x16844408373020e 0x152c2ea41078ff6 0x36cc32a839486e7))) (q (q (w 0x2bf21cac54b149e 0x179c13081b309f6 0x21aa130cc910842 0x98453984d919c6) (w 0x213432285630212 0x22541ca885d07ee 0x12f4435426197e6 0x158c53984d9089e)) (q (w 0x21343228a93124e 0xdf41c2885d07ee 0x9e2130c2610702 0x157c6ac439580de) (w 0x1e0c66344bd810a 0x29c36c81c50df6 0x71654882e118e6 0x290226cc4d10d0d)))))))) (q (q (q (q (q (q (q (w 0x198c53282f70db2 0x8b40e2822d063a 0x2142498105097a 0xc74542893312de) (w 0x2c8a0e2c16702f2 0x1e6409144bd8b3a 0x2de44754577823a 0x37462b88091312)) (q (w 0x202c07f836f023a 0xfe457788bf091a 0x2ef4560853b09f6 0xeec32984070a5e) (w 0x113406d849b102a 0x200c0b3880d01aa 0x1e540b5876c8777 0x101e1e88859157e))) (q (q (w 0x2d2c3998b01129d 0x13f420b882b080e 0x2b0429d853f07f2 0x59c3ff880d177a) (w 0xeec40287e51006 0x1db40468abe880f 0x20c21d816b0176 0xcec13482750f2a)) (q (w 0x20344398b0105fe 0x1ccc41580491026 0x1ffc40685350a02 0x204c26884c90fca) (w 0x200c06a88050092 0x90c1f885d684eb 0x17041508a388487 0x2be057878287e3)))) (q (q (q (w 0x2df22eac6ff1061 0x354401466d870a 0x198c67b46fb899e 0x192c61189bc8ebb) (w 0x1e0e1428d9a8edb 0xea23cccdd50e09 0x2dca3dec3630102 0xefc55547c38102)) (q (w 0x192c40a8663063a 0xe0c3c584550c9e 0x14ac1df84908fbb 0xe0c3c584550fba) (w 0x144447743bf8c9e 0xefc35788150cc6 0x1df424643bf8c96 0x2e1c48489b108a6))) (q (q (w 0x7042c445118c9e 0x1e5420d8a2311fa 0x151c097813d02d6 0x20241d6803b007e) (w 0x105c3de87c30752 0xbcc17f850513ce 0x24b4560853b122e 0xc743ff880d0f6a)) (q (w 0x192c06d8803099e 0x202c1b786b9100e 0xefc04085110702 0x26f435c880702ce) (w 0x201c37d864a8077 0x1ae440389790d72 0x230432f403f89f6 0xfc3f2864f05ae))))) (q (q (q (q (w 0xefe1c0880b0076 0xefc64d82d70cbd 0xee01f803b0c9e 0x18bc41380351271) (w 0xec3b68804807f 0x163201dc6b9100e 0x31c457b43bf899e 0xef42e1821c8a23)) (q (w 0x2b744de45898eee 0x2344250880502ce 0x195c35c88070076 0xaac51c403b8c96) (w 0x187e30f86948b1b 0x2f52325c16d0281 0x276c29f46fb8946 0x92412685868edb))) (q (q (w 0x282a126cb9f0672 0x252429c45879b56 0x20c369477d89a2 0x1c1c2c446d38876) (w 0x1cd451b84248f17 0x20344bc84ff0ffe 0x13fc3ff81a509f2 0x133c40689790a0a)) (q (w 0xc7453e44259006 0x322c1ed861308d2 0x109433184cf0aa2 0x198c3458687046e) (w 0x2fca212c803099e 0x308c405881513d2 0x24741fb85a11a42 0x204440188051b16)))) (q (q (q (w 0x202a39ac03b0fca 0x20442d08d2118a6 0x1b1a3dec7e50076 0xd5c029871b049a) (w 0x59c2a88bbd19ca 0x133c560880d017e 0x1cdc4d940539006 0xffc2bc860d1916)) (q (w 0xb4c45682d10636 0x118c3df80531976 0xec408880d08ca 0x14e0dd8803099e) (w 0x183c1688b6b0b09 0x322126c613087e 0x2c943f485470312 0x14c3df8351024e))) (q (q (w 0x6ec126846508c6 0x1ffc4068a431016 0x14ac32984cf08f6 0xec40888030fca) (w 0x14e39a88150f7a 0x14a064c31b0d8d 0x14e4038343084a 0xdbc212cc131015)) (q (w 0x322463881b30376 0x42408e8dab15ee 0x59c1dd8549100a 0x14c22c87ff102a) (w 0x20121ddc7e5100e 0x201c1dd80db1846 0x36c4dc43bb80a6 0x15e601d88111b16)))))) (q (q (q (q (q (w 0x14c2bc83bb1025 0x1a5c02486ba80a7 0x172430343bb8076 0xdbc1b884248af3) (w 0x42464784850366 0x201c1dd88150a02 0x16d46d58c4e884b 0x101a39ac1090242)) (q (w 0x203439a83bd001a 0x205402981d50ffe 0x201c5dd84250776 0x204423d8d8b1026) (w 0x1d2c20347358076 0x16d439a841b077a 0x20345dd8121023a 0x205402981d50ffe))) (q (q (w 0x201c08484250776 0x204423d8d8b1026 0x14bc40381670076 0x9d463d4425900e) (w 0x4746d585b515ee 0x109426783b30242 0x14c0ea87ff0212 0x362c40983bb102a)) (q (w 0x201c01d881108f6 0x59c5b2834284eb 0x200c06a853a8767 0x201440381670766) (w 0xeec4dc43b384ea 0x10942038812884b 0x14c0ea880301aa 0x9d440283bb102a)))) (q (q (q (w 0x18445ad40d5900e 0x1c1c59b89990b12 0x39c5de8ac1169a 0x321a203cdb901c2) (w 0x20345ca85d9127a 0x194c01d88110ffe 0x2e6c4058275100a 0xeec40a80530f6a)) (q (w 0xfa408283b309f6 0x2e6c40584070382 0x39c070821d0b7a 0x105c1fc8db91426) (w 0x1ed4267855113ce 0x205402987ff101a 0xecc27d82750776 0x204440380d502ce))) (q (q (w 0x293a029c3430076 0x6ec55840d58366 0x4244098a6505a6 0xc7406d88051b16) (w 0x356a13ac03b1022 0xa22123cb27048e 0xc740dd85a111be 0xe046d38bfa8767)) (q (w 0x17641d9880b0caa 0x127c4098a650a36 0x200c01c88050092 0x2044029831d04ea) (w 0x205213ac7e50076 0x14c13a83b38d62 0xeee358805284eb 0x176c4c98b670ddd))))) (q (q (q (q (w 0x29942de8ab70bba 0x58c3ca44078cc6 0x9d413482871266 0x204c203860684eb) (w 0x200c13a8049086e 0x14c3ff880d01b6 0xeec40a831d1016 0x101e68181ec84eb)) (q (w 0x362c084881314ca 0xee01d8811100a 0x9d42ec8a650685 0xeec40a831d0076) (w 0x134c69f403b9016 0x2dda107c20f1582 0x2c9c12982d3093e 0x146c44d8403041e))) (q (q (w 0x36c4018a65156e 0x204c3318c47100a 0x1ffc406831d0092 0xecc01d857300a6) (w 0x147c325403b80a6 0x14e24f8be28093 0x36e0848ce1191d 0x15fa0dac1b5141d)) (q (w 0xf644d6420f87fa 0x6ec5aa869e84eb 0x40459b4343863a 0xeee6448af68767) (w 0x2202212c02f0ba9 0x6cc0dd85d90b2a 0x261c64788e506de 0xc84174451f8212)))) (q (q (q (w 0x87a174c66b0526 0x87e17386990e0e 0x1d5a173c06d0cc9 0xa5445b464b82ce) (w 0x1a6639683768ccb 0x1cb642e83f71099 0x1cd626784f91631 0x258239bc0f71189)) (q (w 0x34044df4757869e 0x1ed630d8c188f2b 0x9623dec51517d1 0x9442ee81c118ea) (w 0x157c51b47c38646 0x7044b782588fbb 0x94619182510bba 0x19d429081310809))) (q (q (w 0x9660c6881c8263 0x11c23f2c3db0f1d 0x1e4626286850f22 0x2a523ffc04519c9) (w 0xa3445d82d1049e 0x94459e88fc9007 0x956272825484a3 0x36c2272c37f073d)) (q (w 0x331469443c5878a 0x9d43c74805877a 0x266c2348cbd0316 0x184c30588e90d0e) (w 0x1192403c20d099e 0xfb42eb48098dde 0x202e1c08b8687db 0x203642f8039109d))))))) (q (q (q (q (q (q (w 0x211212ac4a304a9 0x2e0a408c8550072 0x201a409c5050bbe 0x31bc2e1480781d2) (w 0x5da20ec3d7083a 0xeb424b4815898a 0x223e59c88549063 0x214a45bc5f710a1)) (q (w 0xf6c35242e785ce 0x26ba352cbb90d86 0xbd465148c189a2 0x2346250872c918b) (w 0x30323bac775003d 0xda400a48df8942 0x23a6306871086d3 0x1e42475c0eb10a1))) (q (q (w 0x63441e878d01ba 0x1ed63da8a348f23 0xa9241ec2ff0e0d 0x131406148e991d2) (w 0x272415f47af8f5e 0xe1c294849691df 0x2456002803a870f 0x2382477c0dd11dd)) (q (w 0x58c4c1491d8c5e 0x13b426e80149247 0x24f60ea82d6924f 0xb5a4a4c2fd0f5d) (w 0x165202dc05b16de 0x1ec0e583a70bf6 0x2d624b3c38505ae 0x24524cdc4e309ee)))) (q (q (q (w 0x3d453749ad93ee 0x3745b087d6935f 0x10cc220864d08ca 0x30dc01d84a910da) (w 0x18f416a84a910da 0x12a44368c370076 0x22d401d443390be 0x18f446547d790be)) (q (w 0x10ce32684330fae 0x1643ebc5fb074d 0x232e2a58a291bbe 0x15cc35c847f10d9) (w 0x10ce42f84330ffa 0x274223fc63d15d5 0x11fc4dcc03b13ee 0x1dfa4dec4330942))) (q (q (w 0x2e1c1d3807b1932 0x26f44368a2f0856 0x10ae21983810942 0x21b43fe80051371) (w 0x10cc23d842b0d72 0x1f5e0fd87d68857 0x10ac2598a3d1876 0x193421984a10702)) (q (w 0x237c1b086908857 0x10ce215884f0ea6 0x11cc5f584bb155d 0x1dfc2ca8a310826) (w 0x10cc03d808103ea 0x18ec577844d0702 0x213c253864d13de 0x138422e44138856))))) (q (q (q (q (w 0xe7a259c63b0867 0x11746a2835907c6 0x7d431d85950966 0x129c040807b0efe) (w 0x1934215884f13de 0xe4c08d8a969373 0x1eb422881631372 0x1ec04080830efe)) (q (w 0x104c42f810900d2 0xe4e215884f094e 0x80413489230615 0x225401d8001143a) (w 0x11fc209885f14ee 0x10ac4278393094e 0x10842598aae8617 0x129c1858909074e))) (q (q (w 0xc2e1c9842b109e 0xd8449d86051731 0x228a209c3a7074a 0x287449d820106c2) (w 0x1f8c1858413070a 0x10ac42784a70002 0xcdc16b430b8726 0x59c21d8a108727)) (q (w 0x162a209c54110da 0xbcc20983a706fa 0xa6407982c317d6 0xe4c228863b05ae) (w 0x129c000830b0ffa 0x10ac427864d13de 0x21b40b386e48827 0x1ff420980690d72)))) (q (q (q (w 0x213c0008a930616 0x324455744138856 0x85c0e784e109e6 0xe4c00b86930826) (w 0x19344f784a70616 0xb0a10bc42b109e 0x27ba1c9c29901e6 0xe4c185864d05ae)) (q (w 0x213c000863b042e 0x1e43bf42178856 0x3ec16b441380fe 0x24ec4f080fb88e2) (w 0x1f8c1d2838506fa 0x1506210858a8967 0x24ec1c283a706b2 0x27bc18584b306c2))) (q (q (w 0x129c3f182170c9a 0xb5a2c5c42b109e 0x2abc227847301f2 0xe9c1ac863b0842) (w 0x12cc1b0893b070a 0x85c32689ef0616 0x10ac42784a70fc6 0x29141a544b38b16)) (q (w 0x27bc25f80fb0c5e 0x15022c5c4a70c9a 0x1f8c1cc858b07c6 0x85c259842b109e) (w 0x365c16143998616 0x18cc16b81630a83 0x1f8c1cf805b152e 0x19344f7863b0002)))))) (q (q (q (q (q (w 0x1ff4215884f094e 0x12cc20987ad0616 0x150202dc399042e 0x1ff431d800108da) (w 0x18c44f7830b05ae 0x1eb40b1864d148a 0x16c1b0877f0826 0x12cc10b842b109e)) (q (w 0xc2c08d8b0e8617 0x1d4c0b1885f0212 0x16c1b0877f00ae 0x1a420987ad0732) (w 0x10ac42782170966 0x46e17e891e80b7 0x11ba10bc4fd1ae9 0xc2e31d844d093a))) (q (q (w 0xe9a1ccc6af00b5 0xe942ca84138816 0x3fc0d98b6c8857 0x2102236c4db024a) (w 0x199416944b391d6 0x91a2a0c085059e 0x21f2123c5730bb2 0xc0439e458b85fa)) (q (w 0x972302c2a3010a 0xc742c5425d889e 0x19965228a568b17 0x21443e810d0741) (w 0x2564388410d851a 0x24b426787ea8743 0x128448e8c188d27 0xab6156879a8dcb)))) (q (q (q (w 0x26e04d832702b5 0x26c03189c91bb9 0x18a0adc0ef0256 0xc9e04d813d0116) (w 0x89a39ecce30731 0x1c3c2b185e90eea 0x1e146ef8299081e 0x33043e2863d0c9a)) (q (w 0xe14465440f8a96 0x1fb40028bb5081e 0x103e01d847f0e7a 0x21423e2c8cb14c5) (w 0xae41a448a38d72 0x1f145d748cb924e 0x24763e28b8a91d7 0x5ac09580ef027d))) (q (q (w 0x23ac48e878907d6 0x27c41b78b87073e 0x35243cf843b0cda 0x11fc35c88410fde) (w 0xec20788a30212 0x1e244d8880a827f 0x1234088810f0a46 0x19341c08c190c5e)) (q (w 0x25fc3f5440f8dca 0x1acc00287fb0cdb 0x123427d8c3b08f6 0xe0423f8c190c5e) (w 0x1ae4207480b8c9a 0xec23f813f1016 0xe1452283a4827f 0x202e00a8d8e881f))))) (q (q (q (q (w 0x103c6ef837d09e6 0x18bc227845108d6 0xcba235c64d08fe 0x23ae3c48785130e) (w 0xdbc23a817316de 0xdbc4758348923b 0x23ac270801e91d7 0xe041c2891d06b2)) (q (w 0x11ac463863d06fa 0xe4c6588720923b 0x24b417984210bce 0x32bc23f863d0732) (w 0x7c26284f502e6 0x179e0b9835909c2 0x143f6810f0dc9 0x1c860b9835f08fe))) (q (q (w 0x13140b389fd0731 0x237a2f3c5e70e42 0x15c25d85950826 0x1d9c3728aef11ce) (w 0x11fc3e280050fda 0x11ac39e864d118e 0x4fc35c85e7123a 0x108400d44138076)) (q (w 0x6a39ec3e30e43 0xd6402c87c59922 0x138439e839f074e 0x24742f384130f12) (w 0x4fc01d846b118e 0xc745e044138d72 0x1e5c3cf86af00b6 0x231c1a383850fde)))) (q (q (q (w 0x1f2419b844f0c6e 0x184215446b88fe 0xd643e2406180ae 0x19342cb862f1bb6) (w 0x2424390442b88d6 0x11ac2158059074e 0x1e2431788c68857 0xcdc23f842b1bbe)) (q (w 0x3ee1b080fa8857 0xcdc3c483850855 0x193431e865f01f6 0x102c2c8442b88fe) (w 0x11cc238862f089e 0x102e326863d01f2 0x1fb4235ca610731 0x179c23580048bcf))) (q (q (w 0x1b942ca85d908fe 0xb1c1d3805700b2 0x16215847f0816 0xcdc002834d1bbd) (w 0x193431e865f01f6 0xe14475400588fe 0xcdc07d80050702 0x197c09f86b90826)) (q (w 0xec23f863d0c9a 0x15e20188d4800b 0x1764362875d00b5 0x4fe250800481f7) (w 0x2a142a48b131951 0xc740428727170a 0x17644078594858f 0x27c467b836f063a))))))))) (q (q (q (q (q (q (q (q (w 0xfdc357805b0cc6 0x4fc25988510212 0x102e0d98c12827f 0x4fe09f84a90009) (w 0x4fc00284a91081 0x104e4e4803a827f 0x4fe00284a7027d 0xe62215c01b1015)) (q (w 0x20fc09f846b9846 0x129c50480050942 0x3ec5da447f800a 0x116435988d10a96) (w 0x3ee002813f08fe 0xb14480891b0f09 0x1abc02d892d05e6 0x18f407d8dc905aa))) (q (q (w 0x1acc46884cf0076 0x128409f847f08b2 0x318c1cc4005800a 0x16002813f08fe) (w 0x20fa07dc4a10fd9 0x234209fc4a70942 0x177c35142c5894e 0x30ec3eb8b4288ff)) (q (w 0x2ea22efca3f0702 0xa7c16b81fb0482 0x298a120ca3f000a 0x1dd22f3c38f0bf6) (w 0x74132829b8536 0x179c33283a711d6 0x7ec6998a870482 0x177c2b18be705ae)))) (q (q (q (w 0x193431c854b147e 0xdb20fdc005053e 0x7c00881fb0866 0x11d406986e68023) (w 0x115c326865f097e 0x210445a885081a7 0x27dc530883e8483 0x14359872d00b6)) (q (w 0x16c34b839880b7 0x29340fa88de80b7 0x90462c805a84cb 0xa7c16b826508af) (w 0xa6c00880d3000a 0x46326865f003e 0x34e56785fb1715 0x7ec069838108ad))) (q (q (w 0x113c39b40d3800a 0xe041c288eb002a 0x24ea132c0d30022 0x165c0e581f5194a) (w 0xb5c06982651b96 0x197c002829f0022 0x463268be70c9a 0x16a132c4570009)) (q (w 0x27dc41f405b8bb2 0x4431d80d28537 0x34e14d88508023 0xa6e359872d000a) (w 0x90222bc29f1279 0x1acc396800508d6 0x148c65a429b8536 0x177e2918b5888eb))))) (q (q (q (q (w 0x14e4267852314e5 0x105c20484750bbe 0xe042468b8b09f6 0x7ec359864d0536) (w 0x197a204c0110c5e 0x1414f864d12ce 0xd1a29cc0110c36 0x13842378bcb0866)) (q (w 0x18bc0c187b90a72 0x60e00884090c36 0xdf464884211749 0x197c002829f05ae) (w 0x60c008864d0c36 0xd6427984be8023 0x43c1e041838022 0x23845a3817f0102))) (q (q (w 0x186c30e8265149a 0x193454789ef0362 0x440fd8005053e 0x29340fa8b468363) (w 0x186c31d826503f7 0x2faa204c1b10022 0x165c475845101e2 0x103c20481f50102)) (q (w 0x6c40fd826506b2 0xd6449f864d0022 0x6c400881fb04ca 0x1ec087834c8363) (w 0xa6c5a388e10102 0x6c4008862f0306 0x1ed44f782408023 0x1414f864d05ae)))) (q (q (q (w 0x16c09941838022 0x60c16b87b513de 0x1414f864d0022 0x196c16240118d72) (w 0x44002818d0d66 0xff41bc82ce80b7 0xa342b984830902 0x16e02d8109000a)) (q (w 0x128425384a901a5 0x143598011058a 0x42402d82d081a7 0x16e002828d01a6) (w 0x34c220846b1081 0xb1425384a900b6 0xe6202dc6b30022 0x21044218bb51b8e))) (q (q (w 0x4416284a70952 0x17a099c05b0d66 0xbe44df87650b4e 0xb4412788a90602) (w 0x27b443287ef1992 0x15cc32b81090266 0x4416284a9051a 0x34c02d80050d66)) (q (w 0x21841ef81f280bf 0x3a44db89ed030a 0x4416284a9000a 0x4ce069805b0d66) (w 0x60e1c886cd1451 0x34c0848005051a 0x4425381331086 0x25cc0f941b180b6)))))) (q (q (q (q (q (w 0x210c002828d0362 0x16c00884a70266 0xa3430282d08363 0x17c35982c5030a) (w 0x4cc42380d30212 0x39406f8011094e 0x7ca02fc0050362 0x4cc421805f0306)) (q (w 0x1414680d30212 0x1602d8011094e 0x4653a8a371175 0x59c02dc2fd17c1) (w 0x34e06f811c80bf 0x357c48f8d05137d 0xea099c28d010a 0x146c429418385aa))) (q (q (w 0x7ce274845c8363 0x7d622a810f0921 0x2f6a064c3170191 0xf2423941fb89ea) (w 0x90633884df0c82 0x76a132c71d0075 0x11043d386870aae 0x183435a82d08537)) (q (w 0x42c494802f0536 0x133c09483bf117a 0xa6e2968bdc8217 0x1e62162c82f0075) (w 0x1da20e1c1c10386 0x43c3b342d580d6 0x126c09c88ed091e 0xde6476876685af)))) (q (q (q (w 0x28da1ccca751135 0x15544ef43c980de 0xf7e07486110c1e 0x36e2204c58d0b71) (w 0x3dc0ba440f81d2 0xbf469787108867 0xe3c0f588ce88d7 0x3e401d41eb86de)) (q (w 0x1fea1c7c2fd01f3 0x11345f580dd0236 0xbf4349849d0c76 0x12a63fd86af0ffa) (w 0x4e448581730ecd 0x33da25fc44d06b2 0xbfc17b85399446 0x1fac267892d122e))) (q (q (w 0xf443f38ae7097e 0x198c00287f30c9e 0x12fe01d86af0ffa 0x24b417f82f719ad) (w 0x13fc57384cf0cc6 0x12743f584cf0a76 0x1ff42548167097e 0x1fcc3fd87e70d5e)) (q (w 0x2492254c3d1000a 0x155607c84bf894e 0x1bc3c984230e8d 0x2ca211c7e71332) (w 0x2a43c9808d02d6 0x108c662853d082e 0xf443fa87e704d2 0x1a408180450786))))) (q (q (q (q (w 0x48c17e81670676 0x3dc0788767023a 0x15540b384bf01ba 0x2ce25487ed0ff6) (w 0x39c0708a0b0905 0x59c08484651776 0x143f983d10fea 0x1fac3fd84cf0882)) (q (w 0x2ce25487ed0166 0x280a081c8bd0fd9 0x148c49543c385fa 0x4445d640d981b2) (w 0x123c1c48bac8953 0x12a4389892b0a52 0x2cc3fd89f70076 0x3640a443898c9e))) (q (q (w 0xea06cc44d0c9e 0x3640888bb300b6 0x280c01d405b82ce 0x33c60884c51766) (w 0xe3c06e87b10a56 0x1fac059805b0ffa 0x57202dc7fb0712 0x317a06cc15f026a)) (q (w 0x27f418c8cfb1182 0x1abc3fe80f90b56 0x1f9c3f681030fd6 0x59c06e80050fe6) (w 0x16c23d80fa8207 0x1ff202dc7fb0206 0x279c1eb86af1326 0x14e207dc7fb099e)))) (q (q (q (w 0x198c48b892d05fe 0x208435787fd15ce 0x59c00287f30fce 0x1fec3f580fb099e) (w 0x40e294892a81f7 0x35c37341358976 0x30440568767075a 0x18ec32787b10292)) (q (w 0x315c1b0854d026a 0x1407d86590e76 0xea056c05b0166 0x13ec6a640d78532) (w 0xf3429687fc81f7 0x18ec239844f1256 0x35741524135894e 0xcd419d824b19f6))) (q (q (w 0x576264853a8293 0x16c05980fb0269 0x25e207dc0ad0fda 0x3ec3f584cf09f6) (w 0x371c20a40fb8ff6 0xdfc35784210ffa 0x11743b3892b0142 0x2cc2538bdb04ba)) (q (w 0x16c05687ed01f6 0x133c3f5863b098a 0x1abc3fe405b8ff6 0x14ec3578a048167) (w 0x16e056805b02ce 0x13a449382b901f9 0x22240368846815b 0x4d635b88b681f7))))))) (q (q (q (q (q (q (w 0x28cc0afc57d01b5 0x3ac422810913aa 0x1adc48184b28533 0x3ac23d88450532) (w 0x338c09a42998212 0x34ba14cc47b0532 0xaac19d87110456 0x66c01d42ab85f6)) (q (w 0xae615e803a8337 0xea15ec2c10075 0xb0c01d42bf857e 0xaee15d803a8583) (w 0xea07ec29f01f9 0x3d401d42c3914a 0x3be077803a81eb 0xea079c0f30075))) (q (q (w 0x18f401d42b38566 0xe26321803a8633 0xea1c7c6490075 0x67c01d44a98c8e) (w 0xa5e14b803a833f 0xea182c3050075 0x69c01d41a18342 0x6a60d4803a834f)) (q (w 0x6aa16cc29f05b1 0xa7c0d741ab853e 0xad615a803a835f 0xea187c30f0075) (w 0x244401d44bb919a 0x14e614f89ba897f 0xea2a6c9dd0075 0x292401d4555948e)))) (q (q (q (w 0x169e53c803a8b1b 0xea2efcad70075 0x26ac01d45e795fe 0x181655c803a8bf7) (w 0xea31bcbad0075 0xa7c413463d94a6 0x4e609c803a8c87 0xea323cb910075)) (q (w 0x23fc01d46499702 0x18e031803a8c9b 0xea32cc8f50075 0x335401d46659202) (w 0x1ad6660803a8d27 0xea157c2af0075 0x2af401d46c58fc2 0xcde19b803a8d9b))) (q (q (w 0xea340c6810075 0x2e8c01d417382e6 0x10e021803a8dcb 0xea373c8b90075) (w 0x164c01d439b8736 0xfe14f803e8b27 0xea1c9c3930075 0x23bc01d471d935e)) (q (w 0x1c3e387803a8e43 0xea0adc15b0075 0x2a8c01d4327864e 0xee16b803a8e7b) (w 0x31aa056c29f0159 0x276214fc3531232 0x211216bc029004e 0x226a1a9c84b000a))))) (q (q (q (q (w 0x15e331869f00ae 0x23523aeca37023d 0x35f44a64775977e 0x359a3cbc28d05a2) (w 0xc843cb479981ca 0x61e0c5818712be 0xc861a980eb10a9 0xb022c1c58311f9)) (q (w 0x15b23cbc297060a 0xbdc41e458d8b1a 0xc9c04d84128f4f 0x70401380e28137) (w 0x38e14682d1054e 0x1cdc4f0837b1935 0xc9e226849b17b6 0x22aa3dacbdb1531))) (q (q (w 0xf023e2c44d0936 0x2e4a3ebcbdb01e2 0x2f8c5c347e1886e 0x169c0fe877109ba) (w 0x5b43e0849f16c6 0x20fc0af81ec9017 0x10dc44d84fb1016 0x1dc20afc31d14ca)) (q (w 0x2f8c247810f170e 0x1f040b6854309ba 0x2d8c24f84370a36 0x28e42d28b149017) (w 0x15f44224827925a 0x2bf4671848511ca 0x20be41f85030212 0x36e0dd80db1975)))) (q (q (q (w 0x57a41ecc4d107d 0x210441e88450fa6 0x20fc14c884d105e 0x20be3088a9c8533) (w 0x1aea41ec22f112d 0x19f434b865702be 0x1e9c0828b2882bf 0x21042ee81790926)) (q (w 0x202c44d8a6507fa 0x205c42385a10512 0x5e618e829908f6 0x100c17f82f7048d) (w 0x152c44d8a650df2 0x211432a8817108e 0x24544058840848f 0x1fac0bc858b048e))) (q (q (w 0x5e618e829908f6 0xa1c478807d0ee1 0xce40b1879b087a 0x2adc4228b2712de) (w 0x169c420816d0cc6 0x209c17b83f30532 0x7540e28a650806 0x211c40b831d1136)) (q (w 0x16ac0af407d82f2 0xc7414c880b1082 0xddc417407d80fa 0x57e0dd8549059a) (w 0x2fe20bcc0eb07ed 0x106c015424782da 0x6aa015c279012a 0xbf42a94095847e)))))) (q (q (q (q (q (w 0xfde1ee85c287e7 0x10f617e868b0e22 0x35522a9c6bf11f9 0x6842b545c391aa) (w 0xebc3c7821c9017 0x209e0648d368f1f 0xf0c17e898f1881 0x6341fb482f899e)) (q (w 0x82e1058b030626 0x204019803f1809 0x130400d403386be 0x190c1a5874f00f6) (w 0x1fdc22e862f089e 0xd7c3228dd308de 0xd2c210817a807f 0x374c228842b0c86))) (q (q (w 0x1084272417b86be 0x5940a943f78036 0x1e241cf843b0042 0x301406e80f10692) (w 0x13a42628dd302f6 0xfc27984e107ee 0xcc2b2415386be 0xd7c01f84e102a6)) (q (w 0xfdc35a83c68067 0x301412e862f0856 0x19146e980f9124a 0xce1af803302e6) (w 0x324c41584a50f59 0x166a01fc1650f3a 0xfc29f415381f2 0x3e4372403f8936)))) (q (q (q (w 0x1e7428187ac82e7 0x14f44158a0517ee 0x1314227817701ba 0x108421d803f02ce) (w 0xcc24d8417085a 0x24e404a856687ef 0x19141fb89b10f72 0x256210842d06be)) (q (w 0x6c00f834b04c9 0x5cc210842d1362 0x374c01f84c5012a 0x10ec20b803306be) (w 0x3e201fc421085a 0x13140bb803d0356 0x37440a403d8a7e 0xbf44a980959812))) (q (q (w 0xfde0c2817386be 0xaa2252c03f0342 0x3e40bb4095812a 0x264c1f7853e8983) (w 0x13962ff856a87df 0x1e72252c35f094a 0x1596600806d02ca 0x33c440587490acd)) (q (w 0x190e1af86450b8e 0x29cc281882b1129 0x14f4262864310ba 0x108421684170a7e) (w 0x10ec2528565007e 0x10aa01fc0330936 0x166a252c451089e 0xbe4071456581ba))))) (q (q (q (q (w 0x247c47b8c770462 0x153c2b281091a26 0x21ac0ea8cb510ca 0x129401f8851116e) (w 0x128c24d842d0842 0x3344288459b8066 0x22cc0908dab0b6a 0x6cc6448c8f0212)) (q (w 0x202c30181630402 0xd7c22c859b0342 0x10ec3cf881f073a 0x126c65a84ad10a2) (w 0x10b421084a5007e 0x31da1cec0330946 0x32d43f780730aca 0x126c428843b0f3e))) (q (q (w 0x10b421084a5007e 0xfe1ce80330946 0x22dc435856512a5 0xcc251835f0936) (w 0xbc435d415382a6 0x374c07c8797044e 0x126c45b84a70c8a 0x17d40ce80330946)) (q (w 0x68449c862906be 0x159603d8d62873b 0xe7465a459b878e 0xcc25181a102ae) (w 0x3c41e3439d82a6 0xfc2b28dd301ee 0x1314696456586be 0x32d42de856502ee)))) (q (q (q (w 0x21ac1af81570ad6 0xe740a9849b116e 0x21aa0a9c0330946 0xe7424d88b702e6) (w 0x54c0c280330946 0x28040bd81a082a7 0x18bc22789390e9e 0x218a0a9c64502a6)) (q (w 0x10ac5f38173987a 0x18bc228844f0e9e 0x126c42886450c4a 0xcc25181530fde) (w 0x22dc1fb886a873b 0xe7401984a30936 0xfde2fc89f2873b 0x21441ce8a9302e5))) (q (q (w 0x128c0a987ef0936 0x28c11341738066 0x17ac2968415140e 0x19d43a78cb4873b) (w 0x22b4431442b8c52 0x374c1ce836f06fa 0x4240a987ef007e 0xcc251849b10a2)) (q (w 0x13ec4e182d28acb 0x6ec65d8c8f0bb2 0x4243f788631ade 0xd2406b86348c07) (w 0x1945f986b5094a 0x10ac301854b0ac6 0x21443228dd30aca 0x54c01984a30936)))))))) (q (q (q (q (q (q (w 0x69c2b5442b82e6 0x20640f345658b96 0x35bc08481bb115a 0x17d4328818510c6) (w 0x126c428803f0856 0xcc25181530fde 0x10ae1af81730aca 0x16f44c984c50981)) (q (w 0x191431186250ace 0x10ac436817306be 0x128c24d88b710d6 0x35bc06d44c18066) (w 0x180e08487ef10c6 0x89c3c481cd0225 0xabc0bb867901e6 0x32d42528993098a))) (q (q (w 0x34745f386b50b7a 0x180c2a58a930ac6 0x1594215886d0982 0x22dc435815302e6) (w 0xd7c3228dd310a2 0x54e01984a30936 0x2394596857d1289 0x13246478987166a)) (q (w 0x33344c9832309a2 0x5ce0848503010a 0x16f40b9851f0ff5 0x36d20e6c5030b8e) (w 0x2140dd8a23045a 0x7360e68152855f 0x5dc06e88f701f1 0x25140c283f5094a)))) (q (q (q (w 0x215c042854f0ea2 0xaba215c0330936 0x226c191842b0b42 0x57a157cb411706) (w 0x15241bb8b2f0d36 0x18945f384a482bf 0x21543a8854b007a 0x172c2e481530a9e)) (q (w 0x57a01ec0330936 0x14d4395803d0b42 0xabc299850516a6 0x131426884c91472) (w 0x215c42e87ed1326 0x214019849b039a 0x171c2e485bd02a6 0x13c1898250807b))) (q (q (w 0x13443318085051a 0x12fa0afc9930992 0x157c00841cd81f2 0x2142828b530a6a) (w 0x2e0c409842a8023 0x13c0af80110732 0x132451c82f3039a 0x21744c984c509a2)) (q (w 0x214019849b10ae 0x171c2e485bd02a6 0x16f40b9403d807a 0x2202027c153007a) (w 0x323c4c388e50afa 0x140c027810919c6 0xf60a985c7007a 0x323c4c38c031965))))) (q (q (q (q (w 0xfcc07285030212 0x3740bb82a303aa 0x126c405828d11ee 0x159c31781530066) (w 0xf42b581850c8a 0x20642c2404f86be 0x16840afc1bb03ce 0x36a0b9c7ed10aa)) (q (w 0x5ca06dc1090b42 0x15140c2804f079a 0xf42b38d1d0ad6 0xcc24d835f0c8a) (w 0x21ba01ec153007e 0x322416880710c26 0x892027c10903ce 0x1a2c34382df046e))) (q (q (w 0x378c4cc8cc509a2 0xe8c1b7848518e2 0x424042806900e2 0x13c0dcc2ef0372) (w 0xd7c0af887b1102 0x4240368153007e 0x31ec23e8c70809f 0x36ac4e5865b15ee)) (q (w 0x59c3f987fb023a 0x2140a98459009e 0xd7c01f810900da 0x16d423e8510809f) (w 0x36ac09082150cb6 0x11640b387f3023a 0x4240368107010a 0x4840ef83ba82bf)))) (q (q (q (w 0x59c5e98d511b56 0x21ec40e8109010a 0x13c083815f0b42 0xfc1af84590212) (w 0x13e036808502a6 0x15ec54f84d91101 0x4244b482d1042e 0x16c430786090c22)) (q (w 0x151462285670b7a 0x191402786110c1e 0x13e036815306be 0x27144b4853508f9) (w 0x42464782d10c26 0xa6c1928b0882bf 0x57c08481b90ffa 0x6ec3fa41b98b7a))) (q (q (w 0x16f40af81b910f6 0x6e408381dc8373 0x24e42b586290b96 0x13c0c285f502ae) (w 0x54c01f835f1ba6 0x57a027c06d007a 0x42de89570366 0x13c5498d1d04c2)) (q (w 0xfc1af864508b2 0x13e036803d02a6 0x15ac2a2818502e5 0xd7c32285671a3a) (w 0xcc24d804f007e 0x57e3118ad2820f 0x31d413880710f29 0x5cc0f281e70c22)))))) (q (q (q (q (w 0x14b40af8939030a 0x168441580090bd6 0x1fb41af88550376 0xc942de8b670b92) (w 0x1aac42e81070b96 0xf442f8857007e 0x13c019849b010a 0x27d400441739ba6)) (q (w 0x152c2f886510bca 0x17242e5832502e6 0x374c027885f020e 0x13e01e80330936) (w 0x41e0c2865b0341 0x5ce2f5852d02bd 0x15ac31483f70012 0x41c2fa81571272))) (q (q (w 0x217c355885d064a 0xf4019849b1ba6 0x261af804f033a 0x13c0ce8dd30649) (w 0x1ee20b9c17306be 0x55c2b5817307ee 0x67419286290c46 0x5ce6e9835f009e)) (q (w 0x41c44082fb1005 0x22ec1518cff05ba 0x21447b80df01ca 0x68414681850a96) (w 0x37423b84c50212 0x5cc0c281a111ee 0x24036804f06be 0x14dc36983ee82e7)))) (q (q (q (w 0x378c240836f08fa 0x54c01f86870c16 0x42b585bd0212 0xf444a835f08b2) (w 0xfe027800900da 0x247c189830101c5 0x11dc06e80f9023e 0x4242de803f098a)) (q (w 0x225444688830ad6 0x153c2a581730002 0x75401e835f08b2 0xfe004806d009e) (w 0x2cda071c44f02f5 0x33fc083888105f6 0x6cc4ab8177098a 0x26a4151824f05ba))) (q (w 0x37406f80e51992 0x614036808511ee 0xa3422c803d0002 0x280449c81a101c6) (w 0x191401f874f009e 0x15aa004c0090212 0x3d942a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139649050722388),(1,2109625644956748708408587375001619),(2,2040039),(3,1324114371378741267),(4,15369674873),(5,112710680453255),(6,68725181653069),(8,2576128492272047070372590298505260),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(21,3390080791251400998552736499807782449195302917),(25,15369699541),(28,123703179010133),(29,67103316047939197859168296),(30,8449491581454282096700),(32,17614035677211874224287235610173915140),(33,7231862344207974834228),(36,140202833780944),(38,151043193563002863555249766407),(41,68010268689594547740885152),(43,2576175536713659888931101622157374),(45,1135044006570106920),(47,69827377766453),(48,8523377665533124206727),(49,1148513574035144756),(50,140203236565127),(54,139102516093015),(62,954832948380508244),(66,67),(67,564564738657337358001124933777),(68,936845490254913669),(71,7231902889799566033029),(73,1117016417612955768),(74,69218862431737565772423204),(75,7674638256168252833927),(77,631416521395998292612352188468),(82,32039928803546090068017158),(83,8523726907),(85,74961370777932934717407352),(86,1013431426018877493),(87,13540410107939457957927),(88,1139531666433941652),(89,136900472979496),(90,7674638250120938897544),(96,10404378035472652779547),(97,4612140932571314167849),(98,144297005627761386033050421403847577739270),(99,155037179535383),(100,213862125658156),(102,477429394961874964),(103,9187478468785342161058),(104,47833453936662),(105,29139205799955),(106,127008962699303),(107,12013690932),(108,999903580948439182),(109,572023680042459177),(117,16979255381),(118,12396648917279309037584),(119,10000425012),(121,117107988783156),(122,10000310324),(124,14295408692),(125,558512881428783188),(126,954845044417790005),(129,8228229759804418359336),(133,2535600811265737796467859264962582),(134,262469584678925240280568446980),(137,1108012517094187174),(141,8389042196),(146,8523259942),(147,60480052568105),(148,66527433515093),(152,77077138554231571340345476),(153,37782842842948655171092521),(154,139102583201888),(155,9076798002144061571207),(156,118211795263540),(159,136903760986196),(160,1013431976244936864),(164,2150158270771006118242927549612052),(166,1004423675800354956),(167,252559716987521837668862337028),(168,123709958095064),(171,15369609380),(172,12913288357932669026375),(173,77077212084472447358869556),(174,563003286044237856),(175,1148548762098712766),(183,123709823836305),(186,7859069662060277170216),(187,1031445275242807444),(188,8322211925),(193,136901614182452),(195,38387305779774817938227237),(196,463926289976598566),(199,3837377684775725506565),(201,3837377684773577949189),(202,10773132750418941878276),(203,1035953269560516713),(204,14315123789751604518916),(205,95119098552372),(207,92919806599220),(208,125905424130100),(210,269902968788186869195566759980),(211,125905692565556),(212,125905155432500),(213,774711505958502453),(214,1026915284316102788),(215,1026913085091250229),(216,1026944425064693846),(218,468401852191678500),(219,2150190453584401461496005454520324),(222,55528894341140),(223,140204376522848),(225,262474421304599456974683562005),(226,572015433638223912),(231,95668787273862),(232,126455112851590),(233,1148554259388268664),(235,36574064813484140019458089),(237,309515236361441714717917298764),(245,71333966048710348304605285),(246,5839044670),(249,1099002018633785491),(250,1108007568621101203),(251,8449613206687674122437),(252,127008962781399),(253,139102718173317),(254,1013430876867526816),(260,32038969469262118080741398),(261,13429792686745225437225),(262,563003285440184340),(263,4058752127208774164559),(265,36287843401750),(267,53332421566486),(269,68725651185700),(270,68726725238869),(271,37481238784529428497416236),(272,1013431976714764433),(274,262463237744544753136515039236),(275,102266259734690),(282,8523595798),(284,1062970472298815621),(285,32038858730242633994928144),(286,110016861721360227189096492),(288,5131999341297973902823682334802054),(289,138554371768461),(291,1013431976446263389),(294,74357129228999522687541286),(298,123709353992340),(300,37782843027600637939752982),(302,1098998720098902164),(306,959382182504931380),(310,9150521906049252991096),(313,1148555359436914878),(314,68727664648261),(324,572014334193483817),(328,257522056647699677509469937670),(331,12550823988),(332,963886877013647444),(334,262473816140686350512724017158),(335,454910295165534213),(336,468429893160902701),(341,68723033874464),(342,7822068075424689848361),(344,1143993478645514281),(345,101715899752500),(346,103914923008052),(347,139104864944248),(348,9002857885867223318580),(349,846777896022474804),(350,9002839868169239298100),(351,9002857885867223187508),(352,9002857882567748780084),(353,1103494072113332276),(354,9002857885867223064628),(355,38388006936211196383404064),(356,468430990793490473),(362,15089819494548771053575),(363,382835106726879237),(364,16644513845),(369,1148538315999994054),(370,136347898544224),(371,1139536064412590180),(372,69823015378970),(373,1842020080779714564),(374,136903627808952),(376,1148555360443424943),(386,12685107252),(387,136904231075936),(388,139100905914530),(389,1121517267924459716),(390,140203034378340),(391,16980090932),(392,626468994877572400713564594212),(393,68726724976693),(396,16712114228),(400,9335088446873300566118),(402,140200551743650),(403,122060220833925),(404,95118494408840),(407,15503483006),(411,990910679572701236),(414,80273342496835),(416,563016479982411861),(417,69826371182633),(418,1148555359436914863),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(425,116556286443604),(426,1459212463857246212),(427,1459221259950268420),(434,8707894651365021622478),(435,32039854985043497655132164),(436,1031444175261311109),(437,6510067772),(438,1026937276964839556),(441,8523427206779433959592),(444,67103352950418050382856232),(451,9076838533990616522902),(452,16980549684),(454,1035945575865442438),(455,16443416628),(457,9002970478055991173172),(458,91880170278820815613009925),(461,136903627448372),(462,77078097735379410222416034),(464,4612172464368526991396),(470,981902929958592674),(472,121508719485053),(473,2150190453584585924434242635489284),(476,1148553160413692102),(478,15053020595190753755202),(479,563003285574426692),(480,923326993851793540),(481,68725651185684),(482,32040260898990309553471508),(483,932334193106534532),(484,1787965337493446665),(485,986377388634980484),(486,8523620439),(487,119860593524899),(490,53332622811168),(495,55531981676597),(496,9371981930071911170222),(498,1099004218328096973),(500,3154378774),(502,1135037413527888044),(504,4686036001857030864941),(507,9408965512754550759614),(512,38387453479846891496267846),(514,968383332164452484),(515,499956189325934614),(516,122106193817080500637368352),(517,140203236311079),(518,139104663568484),(519,32039928803546090067894304),(520,569517103277352646072343863432),(521,103915527094324),(526,4021840612566875078672),(527,1013430876934627488),(529,8052656407705776410706901911805958),(530,262470492258846274375257702421),(531,9372080965826292457557),(537,959359089606967336),(542,13429792702690895503404),(549,14351972260597132320786),(555,12415574057),(558,1098999269854716051),(565,68726724927524),(566,8523395679381877678133),(568,990910679573102740),(570,8265145765950108827744),(571,1022438075987951764),(572,9261364524272049627284),(575,572008835024666671),(579,2515281263461055152098503842873376),(580,34088954470432),(581,140203236540631),(583,999917878962077846),(585,572015433302425622),(586,140202229817479),(594,117112150016204),(596,16443547700),(601,1139533865390080096),(602,14757823148216879308818),(605,134698496884788),(606,544994935452770372),(609,164714279950016639465063052577125869699076),(619,51682885640271),(621,8523259926),(626,125908108738724),(627,10000015382),(629,16980418723),(632,1769950940997263366),(636,55531511914501),(652,1842030525804879918),(659,1148540514956050595),(663,6510313552),(668,6198669009303070220328),(672,3910988990995329368068),(676,2751725575),(678,9002839868169843277876),(680,563003285440143392),(681,172883715272948064964789656042571206852640),(682,1022420481855488052),(684,69827176136751),(687,3557031941),(689,134155922612429),(690,125907236134964),(693,129757741613220),(695,139103590449315),(696,32038674262801896899411984),(699,15089828501748629897236),(700,1071982619355881648),(704,98531513050719486512644174),(705,170158797841034071738532315251632666689580),(707,2150190460839210870385626239385618),(708,8275532635339926829490472726577196),(709,69827377405993),(710,73752924488084831673155636),(711,139103724937380),(713,8781713155606768705588),(714,130857387475110),(716,563007134804648013),(717,62871780454805679409086596),(722,68725852823612),(723,14429610036),(725,68725986803765),(730,5838544903),(731,262474118076930293647676858374),(732,1819524075560099884),(733,982955826473932651420346269719),(737,172883715272962922059166408944867302981676),(738,1639378441399271468),(745,139103590523025),(746,262470492258846274375257702404),(747,1135037413527748780),(751,9150431829659867054132),(752,127001042673703),(753,1648386740299874350),(755,1139542110049198132),(760,140203236540623),(761,1130530511204114494),(762,135805055565988),(763,1139533859148005463),(765,7859141735599918301236),(770,120960709206068),(783,9335178530961013309619),(795,756686660007526440),(798,1031425481684066356),(803,1148515222631358516),(804,66498779337645338905329716),(805,12684369982),(806,9408839381174766108724),(812,1112492474402766900),(813,8389042212),(814,46733808074805),(818,1098981675520647220),(819,68726054076475),(822,7822176160716235194408),(823,1148557007630540963),(827,1139528367697362984),(829,1144052860663341242),(832,1139548706783264820),(833,10773132750418941878293),(838,42374132388109497791028127430919815206),(840,1144032512986611838),(841,139100570148916),(844,1824005133320118278),(850,802221719300356454291347898377),(858,125909249073204),(862,1751936540138848260),(863,572024229395554336),(864,1769950938648330244),(865,468430992873914404),(866,4361203381411245748106015319760948),(867,1751958533056086060),(868,1823994134176776196),(869,1842008532686258180),(870,117110337724468),(871,19948751844240868136501252),(872,3252489),(874,3318025),(875,3350793),(876,572024229395554366),(877,558512880086581315),(878,69826370846779),(879,3350799),(880,108312969494662),(881,108864805675144),(883,125909249400884),(884,3318043),(885,3350811),(887,2535563671855448907461402672087084),(889,32947139744644019507281964),(890,34088149164064),(891,3252519),(892,38388006936220543708807228),(893,15101239429),(894,1769972931565568044),(895,14352044320389790793794),(896,9335151498367663227076),(897,14499618272979467206722),(898,1819512527466643500),(899,1842030525603495980),(903,127008962355252),(904,68727664902197),(905,1108005919353659542),(906,68916594074378699415814276),(907,3350845),(908,57181517570055),(910,954845043612090420),(911,3252549),(912,73751264200047906827698197),(913,3318085),(914,8389484597),(915,69827377455136),(917,3252551),(918,138552828133500),(920,14794766178158820032578),(921,14942340130748496445506),(922,309517050082244055185573969926),(923,1098997070630109317),(924,15052948535398095282194),(925,1121517267924459668),(926,9003002018649834405940),(927,932341890627543180),(929,127008023109777),(930,3318097),(931,7674638260566366494760),(933,1842018981268070406),(934,68725584339004),(935,134155788370125),(936,7896165820435117408342),(937,127008023158934),(939,887265758219247657),(942,1787965337292046340),(943,3318111),(944,80273342496875),(946,3252585),(947,756685010740740136),(948,1842018981268160520),(949,1026900988382969956),(950,309514329667076999896671682592),(952,954843394345042004),(953,1842008535035191302),(954,2150173131189781296628164591108116),(956,1134987379439861884),(958,563017030140936269),(959,1143994578694602878),(961,102266460979345),(962,963850593599782998),(963,1035908187637710950),(964,1008886589873487968),(965,20771337617170997999964174933450670124),(966,3984965149811403989012),(967,37782621621646203585658884),(968,4381527874628413211676686955225129),(971,1098981124422664244),(972,29140413915141),(978,722988418703555085364703068164),(979,1842040974185308206),(983,534854476883333206077973372969),(985,626471413061253009550160412734),(986,74961518356394068535197816),(987,9999712309),(988,124809201172684),(989,10000244789),(990,137454054760658),(991,468396903785209861),(993,572014334193319983),(994,140202162692303),(995,69825498677335),(997,232759024621578380412907995140),(998,69827176489007),(999,2150190453584585937947240675246101),(1001,8523538485),(1002,2150098844208105591415721020260358),(1003,66498890031623878579757190),(1004,6510051376),(1006,1787965339506835479),(1008,15101255893),(1010,490947339595644932),(1012,544992186539229222),(1023,4981071301650388500484),(1024,1117012568181407864),(1025,2150190453584585937943940529537028),(1026,67798659881706363680014104443079622673),(1027,563003285439946793),(1028,20771337580031890126993015319470374932),(1030,9371959417022582866041),(1031,11207688214),(1032,8486515701484524347494),(1040,8389091360),(1042,4612172464368527114300),(1043,32040223852353383504846852),(1044,9002979499002228670612),(1045,17114554581),(1046,468429893160771601),(1047,1031393040654835765),(1048,609133602755144512689226924182),(1050,1116972980930379896),(1052,123706333446184),(1054,468429893160804397),(1060,17614238573116594006839822205619388460),(1068,563003284902903825),(1075,279256165802909733),(1081,47834393460768),(1086,34088887427113),(1091,53330475032593),(1093,6510272532),(1095,1139537163924217958),(1100,46732801212438),(1101,69827377741886),(1102,51682885672982),(1103,68726255427661),(1104,69825297276990),(1105,136903559741526),(1107,46733271146546),(1108,5704745013),(1109,1148536666665402575),(1111,563003286044123168),(1112,12818104342),(1113,5838733332),(1114,5839167541),(1115,1139533865389334624),(1117,4161183766),(1119,9408839395470833500310),(1121,123709488226454),(1122,5704736821),(1124,1067469668241670228),(1125,8302030241950000758918),(1127,495453140528439366),(1129,9408695258289840373905),(1130,262472306053458114634320543810),(1131,11208220725),(1132,32988368994321),(1133,7932847631706153353351),(1134,1139544861513105604),(1137,9076798001593969721479),(1140,563009331076177940),(1142,122060287959175),(1145,8486529217774857560160),(1147,3557064724),(1148,11207614486),(1149,139104663568468),(1150,262470492037476332793191841836),(1154,4575283464424686755886),(1155,136903559987286),(1157,1108004270019068039),(1158,118761551667347),(1159,56630687973383),(1161,262470492295739762522475110406),(1162,1026874047126208553),(1163,69825498669118),(1167,4026966036),(1168,1139547059529613432),(1170,118761551667348),(1171,123709890871429),(1173,981897982156013608),(1174,69827377725500),(1175,136903425769556),(1176,14966317178),(1177,8523218976),(1178,8523235366),(1179,69827377725493),(1180,125909249728676),(1181,7969723103255637049476),(1184,6308946002),(1185,13540387581146570522690),(1187,1819512527466668073),(1188,65289853135172510507507753),(1189,8523595814),(1190,32038969451239472898433028),(1191,6510067760),(1192,477438192128532521),(1194,4026966052),(1195,140203236565158),(1197,16980336855),(1198,139103590695117),(1199,4161183782),(1200,463926291520200745),(1201,81919790981188),(1202,130300517498972),(1204,5839142982),(1205,9076838540037124849815),(1206,3800484171886811750438),(1207,8523227183),(1208,11208220722),(1210,11878760480),(1211,68725651447861),(1212,6510329948),(1213,8117540287063730061449),(1214,463922444504784918),(1215,68725987065941),(1216,1148555905367113890),(1217,68723033899040),(1218,56631157776391),(1220,906210194384796718875747663942),(1221,74356907868128918664118280),(1222,53327656263688),(1224,37782843009597785174949905),(1225,69827377856604),(1226,73752924623181822760534108),(1227,8389304373),(1228,1787965337157812228),(1229,1139532215988371540),(1230,1121526064957112516),(1231,4686022489958167199788),(1232,563009333223538710),(1233,53329065590801),(1234,10133946406),(1235,74357940935341591244529842),(1236,3557081110),(1238,8412278300897062854697),(1240,14631444613),(1241,772468305686193598763437011873823321774538820354471936004),(1242,50583239688245),(1243,5704687652),(1247,1783483730447679532),(1248,495453140528119846),(1250,68726725247027),(1251,68725651152941),(1253,6912925703),(1254,563000536661000252),(1255,139654687867004),(1256,16711139452),(1257,1126021967399051474),(1259,139103590695076),(1263,46732801359908),(1264,121510330744965),(1265,69825297104947),(1266,1035950524204638342),(1267,68725986992208),(1269,247613700556247612757293187076),(1271,136905708183736),(1272,5839167558),(1274,1148553160883396798),(1275,68725986992181),(1276,468429889805295621),(1277,117108928127037),(1279,8388976657),(1283,1148553160883421371),(1284,136903425753172),(1286,563017030140862524),(1289,311992929939422362203222278210),(1291,68727664844845),(1292,544992186538844167),(1293,139654687866976),(1295,9002984003701568995476),(1296,382843355748802580),(1297,314470321470415540720478142508),(1298,4058752127208035762198),(1299,7674638264415596716168),(1302,123709353935044),(1305,8523726870),(1307,218257487486980),(1309,34088887181333),(1313,1148544913472413864),(1317,9335178535360335151292),(1319,127008962699430),(1320,2515281265576933626857288125284398),(1322,495453140528439343),(1324,136354542370936),(1325,8117414159882596286597),(1326,76473561142185740193128636),(1327,1071978770998018193),(1330,69827377872958),(1331,1040455223477338247),(1332,32040223973969267557703684),(1333,125355601207437),(1334,495453140528414761),(1336,262473514868597264271750602830),(1341,8389484636),(1343,9335178535360133562461),(1344,68722496970784),(1346,507923),(1348,53332421550148),(1349,572010485097603104),(1350,722988418740655753939327975428),(1352,37480611392548597437677612),(1353,127008962683044),(1357,563005484933161020),(1360,441403896880578610),(1362,1139529467276443853),(1363,1117015317564457080),(1364,5838979110),(1366,123709890871459),(1369,544992182982221832),(1370,563003285440167968),(1371,68727664525357),(1373,125907840303268),(1376,8389361723),(1377,9408965508355497582782),(1378,1148544913472413846),(1379,8744783630414852522182),(1380,1117010915222388856),(1381,69827176046639),(1382,1819512527668027438),(1384,123709555261636),(1386,9999482888),(1388,69822209974304),(1389,37480722203628425615786028),(1391,139104864895072),(1392,139103723774005),(1393,8449622213886928781460),(1394,6912622639),(1395,139649251532840),(1396,32039854998555396720312336),(1398,9408956488511254487160),(1399,127008492937429),(1400,53330340814865),(1401,2576128491365168170659189658861612),(1402,3099395315889445421062),(1403,25389877416323669033009156),(1404,1108007568553975958),(1405,50583642480708),(1408,222108462866476),(1410,309517049565681167479475609632),(1413,1139547059999326328),(1414,76473561164703735578198178),(1416,1035953269896061033),(1417,46731995906053),(1419,1148547662855405744),(1421,3837386691975785865248),(1422,29139809861637),(1423,74357129229057803178737672),(1424,1135029716073300092),(1425,486445941273698372),(1426,56631627472937),(1427,4095636594410358423596),(1428,1837515932202229766),(1429,20605184100368234123130393486312914948),(1430,69827377619015),(1432,136354073288824),(1433,37480722217145821701881905),(1435,2150190453584585924434242635448324),(1437,572025877991931983),(1438,572024229798355023),(1439,139099160354837),(1440,8523595835),(1441,130857387729111),(1442,544988887400505429),(1444,8523849822),(1445,262470492148165809932799000625),(1446,1783494178089844768),(1447,69827377635407),(1448,122408425186410819356295234),(1449,119688342092277903713206338),(1451,8523287566048020906046),(1453,4464575992131244785671),(1454,4161232934),(1455,1004420928631717972),(1457,15101255815),(1458,563003286044188704),(1459,8389492795),(1460,1098981675520778292),(1462,8523395679381877997718),(1464,9298194966416557285481),(1465,972891882479747205),(1466,68726725288027),(1468,468430992873742368),(1469,1108004270019068111),(1471,972895730971844743),(1473,69827377872990),(1475,118761216065669),(1477,8412688191693260423366),(1478,6198664521646495924264),(1479,936844940499099788),(1483,1002768005627685544232784904196),(1486,7674638263316085088392),(1488,14905203422929881440260),(1493,9076770979996407218326),(1496,56630687809577),(1499,1121531563521794232),(1501,563003285842878496),(1502,68725651120160),(1503,52232909922324),(1504,4161085457),(1505,712771),(1506,5704802357),(1507,69825901289513),(1508,68725584339012),(1509,9003002018649834406021),(1510,9187469459386929922181),(1511,56628405936150),(1512,68725986992195),(1513,6509740052),(1515,923334691372802184),(1516,34087612186641),(1517,120960776315013),(1519,1116968032187777040),(1522,1013431976446238880),(1523,135255434215631),(1526,53881573187643),(1527,8523317296),(1528,88255274419400942389723140),(1529,140203236565190),(1530,8302034753247350743200),(1533,130857387704535),(1534,103910358720529),(1538,1031443076219551892),(1539,1040455773166305414),(1541,6510067757),(1543,999917878962151559),(1545,140203236311206),(1546,53330475081745),(1547,1108012517295775942),(1550,486445391383273513),(1551,55531041890345),(1553,69827377766487),(1555,1098996520874180756),(1556,139102651064525),(1559,130857387614374),(1560,1013431976446263501),(1561,8523235350),(1564,32989308690452),(1568,563003285440069692),(1572,9150242661430939549736),(1573,55528894308372),(1574,15503188055),(1576,69825297104934),(1577,140203236565207),(1578,6308946005),(1579,125908511531156),(1581,9261373532570748764310),(1582,631423777755100336306609701014),(1584,17593662578695),(1585,69825498636373),(1586,123314344747336099095494722),(1587,4464575992129231691817),(1588,3837314625581896466439),(1589,454892702778163205),(1590,468430988847120391),(1592,5839044627),(1593,4094124070),(1594,57181517258799),(1595,5838635016),(1596,3099395315890183536646),(1597,6308945939),(1602,1148538315932745878),(1604,5838782483),(1605,563017029335531597),(1607,6308945958),(1608,15503843494),(1610,31435797989182994966487072),(1611,4026900497),(1613,1103503968993730758),(1614,69826370846742),(1616,2576128491667288936085707345477676),(1619,252559716987521837668862312452),(1623,138555176222816),(1626,1008926177124515936),(1627,262470492037476332790507159556),(1628,1819512527600820256),(1631,7181320242),(1633,55528894382125),(1634,119687567288493311217205314),(1635,1648378493358686257),(1636,5838979125),(1637,3726656680787848798228),(1639,626471413061253009550160543838),(1641,69825901010985),(1644,46732801130504),(1645,136904567349432),(1646,139654956302432),(1647,29140078370836),(1651,8302021240249244057760),(1653,7305658333200229924999),(1654,1108016365720846423),(1656,139103590449316),(1659,8523825262),(1660,1040491),(1661,29140078297108),(1663,16912310364),(1665,499956188252192790),(1667,468396903785177096),(1668,9408974493560760926310),(1670,16979574880),(1673,459414994304696340),(1675,9408974510600371904551),(1676,12027628455864977121286),(1677,1148544913941127187),(1679,9408870925062982385760),(1682,37782953708079374922121269),(1683,1035947774888738918),(1684,436900846203306001),(1686,68726725247029),(1692,418881500093194260),(1693,9371954865036054929461),(1698,1076487319165960318),(1699,722987208043732520057752944644),(1700,2751643665),(1701,936844940499099784),(1704,47831507533831),(1705,1139544861982810300),(1707,2751627281),(1708,262463237855265752722788368388),(1711,562979093835259945),(1714,9335151509363719110844),(1720,9224371956932157210771),(1724,17593729712135),(1725,1126035163149123747),(1726,69822545518633),(1727,55529364168745),(1729,1139537160501665897),(1731,53332152754193),(1732,8781650092566125265071),(1734,56630687875113),(1736,8781650092566125265031),(1738,14462814863972964352041),(1742,1099004218327990381),(1743,139102583545977),(1746,9335034403677772824780),(1749,2147663877),(1753,127008962699471),(1754,3837197513300155637798),(1755,1010196854899879905402200621122),(1756,32039928803546090067722260),(1760,3911007015289644908566),(1761,999917878962077875),(1766,15503482966),(1768,50583239294995),(1769,15369674915),(1770,1824004582758588422),(1777,67625804152854),(1779,1819512526795538464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752633 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc27082f10f71 0x57a01fc62900c6 0x13e1c689e50bd6 0x224a071c98d0041) (w 0x374c083cc23064a 0xd7c2b284a310d2 0x2424d84a710b6 0x139c2c641538066)) (q (w 0xfdc00d41738c8a 0x224c0b982db0b36 0x3c08481531846 0x128c4348dd3002e) (w 0x126c253800910b6 0x15ac0ab85f50066 0x3e49c862906be 0x13c1fb839d1001))) (q (q (w 0x216c61181071126 0x159424d8dd30c52 0x15ac0ab8a930bea 0x129c0048869001e) (w 0x24e41af80330946 0x742007c35f09ca 0x1804133841506fe 0x74c40085f10146)) (q (w 0x41c32285670e9e 0x374c03185ed1056 0xd7c2b2800f0342 0x126c42d8c231126) (w 0xcc25384a310d2 0xfc23b40178012 0x374c07c80170c46 0x308c449835f0aca)))) (q (q (q (w 0x128c434849b10b6 0x5e0048033094e 0x5c21d89a30f51 0x42400781a10ff2) (w 0x129c434849b10b6 0x3e01980090946 0x19140bb82b50d29 0x159c314862f09ea)) (q (w 0x3c44885c719e2 0x129c004835f0c8a 0x17bc303400f8066 0x15ac2de8d2c802f) (w 0x13d444884c506be 0x3c01984a70012 0xfc0c2821a807f 0x2426284f51122))) (q (q (w 0xfe0078033094e 0x18343178d9d0d11 0xd7c32282a3012a 0x13e00782fd001e) (w 0x22442e383110acd 0x241af8645009e 0xfc0078033094e 0xbf4474400f830a)) (q (w 0x126c459885a809f 0x37401984a70012 0xd7c007893908ee 0x244348167007e) (w 0x3e01984a70946 0xce2bb8d510ee5 0xfe0ec81b7054d 0x2e3204ac4a30441))))) (q (q (q (q (w 0x101c67b40a382f2 0x41e3318109063a 0x5b40a9c4370281 0x5de204833482e7) (w 0x13a428e816d17e9 0x10c44988c3082f7 0x28c331817b1256 0x54a0bdc7e10fda)) (q (w 0x20e40b6817b0a2a 0x135c29e41538946 0x54c3f781670a02 0x48402586ca82f7) (w 0xef408484851b56 0x31ec29d83d50992 0x59c05187e70fea 0x12e0bd81530fde))) (q (q (w 0x23f436a885900e9 0x1d20cec1671602 0x2ef42688cc50da2 0xfa4439819d13fe) (w 0x36ac09085b50426 0x28c22c87e70fea 0x12c27e817b02ce 0x12e08481530fde)) (q (w 0x9e2051c7a711b1 0x130c3f8417b8832 0x1d9c6d58c05017a 0x4dc3f980ff0866) (w 0x1fd4577832715f2 0x1fb424d844d0fce 0x5ec5a540bd8096 0x13ec0ae853d07aa)))) (q (q (q (w 0xc5c3638709017a 0x16ac19d824b0556 0x1ff432982fd02ce 0x54c3f787e70fea) (w 0x154a05ec04b0fda 0x1344264822f0e4e 0x1c440b385590676 0x5ee33182fd125a)) (q (w 0x2f20cec4ff02b9 0x1f9c0a987ef02f6 0x148c08140bd8fea 0x1fb427986048207) (w 0xeb401d41538096 0x1fb43d881530206 0x181201dc0bd0096 0x12c3f6803b09c2))) (q (q (w 0x13d43fd403b817a 0x23b40ba40bd8076 0x2f40588bcb0206 0x1fec320849b154a) (w 0x12c3f6844d0076 0xec35987f88077 0x16c35c87ee8097 0xec3fc804b017b)) (q (w 0x12e17a8c388077 0xc3a081cb490ff5 0x333c30682f3114e 0x1bd44a741538d3a) (w 0xf540a98a23063a 0x18fc3f381671516 0x1fac0818b410b8e 0x1adc3f741758076)))))) (q (q (q (q (q (w 0x40e0818175036f 0x1ff4355897f0ff5 0x5d601d87eb0206 0xbcc18780e90291) (w 0x1fbc08188388373 0xec336410382ea 0x736115895482eb 0x5e401c81750fdd)) (q (w 0x1fac00287f90fda 0x354c49541d18076 0x1ec41848db30bf2 0x7445278b4304c6) (w 0x1fcc2a5895d0c7e 0x1fbc0ba87fb0206 0x40c3f981d103f2 0x5d61c083728207))) (q (q (w 0x152c4ae8db31255 0x1c84106417582ea 0xb6c24b8633087e 0x133c29c84a912d6) (w 0x98c3f781750ff6 0x2d0c527838103f2 0x152c08184fb0f62 0xec3f580050caa)) (q (w 0x7461fc858882eb 0x5420e9c4890669 0x1fac26787ef09f6 0x133c3f7849f0076) (w 0x54601d87eb0206 0xf5c3ac89e70a15 0x1bcc37e83ab075e 0x1fac560847b0fea)))) (q (q (q (w 0x264c11b87cd0076 0x153c33181510d16 0x5460ba87f30206 0x1d3c41880ff0925) (w 0x1884314862b0ce2 0x171c35b86950fde 0x13ec3f387b10fea 0x5443fd863f0206)) (q (w 0x1824394858082eb 0x76636e869f0dfa 0xcd20bac2f302e9 0x1adc3f7816715ce) (w 0x5443fd869702ea 0x5d6370856882a3 0xe941d483e50759 0x18bc30e856d006a))) (q (q (w 0x7763d8836308a6 0x11540ee88ed0695 0x77608184fb0f62 0x12a40d486370b19) (w 0x13ec0ee813706c6 0x5443fe86530206 0x1fac3fd899703bf 0x43c3b382db0076)) (q (w 0x77445f8653026e 0x54408184fb0ffa 0x22640ef41e78cae 0x79c35687ef02ce) (w 0x1fac32b80ff05b6 0x22fc08787670076 0x40c27d81dd026e 0x4de0a887fd0ca6))))) (q (q (q (q (w 0x54409b80b30ff1 0x4de35587fa8167 0x1fac3fe81dd93ce 0x127c3f781510076) (w 0x1e3c5e441df8166 0x1fec2a88bbd1426 0x153c3f387f50d56 0x79e01d87eb0ffa)) (q (w 0x8c0ef83f90a66 0x1fbc0a8816708f6 0x8e08180b3093e 0x38407387ff0ecd) (w 0x284c6dc85a715f6 0x1fac3f387f5081e 0x4da0efc47b0076 0x153c29981df001a))) (q (q (w 0x59c01d87eb0ffa 0x2cc24f87ef02a2 0x133450941df8206 0x1fd40ef853f098e) (w 0x59c23d81030fce 0x1fac0a8849f0fde 0x8e01180b30076 0x1fac3fe83f903b9)) (q (w 0x127c3f781510076 0x8e01181030166 0x153c0ed800d13cd 0xe43f784cf0882) (w 0x1fb401d87eb02f2 0xe43f7850109fa 0x1fac01187ed0206 0x2f43fc40b38076)))) (q (q (q (w 0x8c01d86770166 0x2ce0d482c08047 0x22ea05ec5dd14c9 0x19a081c95f00a2) (w 0xf4c6dc40678142 0x106c3c940a188d2 0x9a40288747014a 0x2b9c4998935059e)) (q (w 0x284074845f0b4e 0x105c2828a710c26 0x14fc545853b0fda 0x13142a787f50f8e) (w 0x1fac0b386970046 0x1acc02d40518076 0x13140f3853a814b 0xec3f580e70046))) (q (q (w 0x2d1429d83f90142 0x8c26287f502ce 0x14bc01d87eb00a2 0xb020a8c023098a) (w 0x1aa402d41db92c6 0x1443fe81510ff2 0xe435c87f880a3 0x1fbc0a8c03b0fd6)) (q (w 0x1ae416d41dd80a2 0x24aa0efc0510fde 0x1fbc01184ed09ba 0x43c1bc41e780a2) (w 0x1fbc0ee87ed093e 0x145c6e1863d00a2 0x13740f383ad1186 0x8c3d881df09da))))))) (q (q (q (q (q (q (w 0x1fbc0ee87ed093e 0x14e43fd41dd80a2 0x131401d87eb09de 0x77402887ef0046) (w 0x34b46928c408047 0x1602028c4cf05fa 0x776394877b0bc6 0x26643558b4d0ff5)) (q (w 0x13e41e28b5b01c2 0x1fcc588854716f2 0x1f9c3fa852b1486 0x1fac0b380230fe2) (w 0x77e05287f90076 0x79e2dc8b4b129d 0x227c5de8ac116a2 0x14ec2828a8b0a7e))) (q (q (w 0xd41d141f982ce 0x266402287670dc2 0x105c3f387f516a6 0x118c3078560806b) (w 0x61401a835107ae 0x13dc18783ad0bbe 0x169c0fc87fb09c6 0x14fc06e80e901c2)) (q (w 0x1ff427c83c50a76 0x1ec43fa84c503be 0x59c01187f10fce 0x116052803b0fd6) (w 0x1ac3f98a190241 0x2d4c01a89990702 0x51c0b587930836 0xc3c2d385df14d6)))) (q (q (q (w 0x1fec06e80e901c2 0x13e41e2853b0a7e 0x1fc43f387f503f2 0x1fe402281670046) (w 0xd601d87eb014a 0x1f64090804d0605 0x31945a5806b0e2e 0x5ac3c984191656)) (q (w 0x39c2ef8a6b028e 0x8c3f387f501ba 0x1fec18784cd02ce 0x13601d87eb099e) (w 0x13343f387f506cd 0x54a0fcc03b0fd6 0xfd41fd892b0b9a 0x7e20a9c03b0fd6))) (q (q (w 0x48c0a98ae900de 0x1fd41c4804d023a 0x13340b38a8b0fce 0x14cc5a084cf0ff6) (w 0x79a026c03b0fd6 0x1b542dc41538e66 0xfec20c86a300ea 0x6f414f804702a6)) (q (w 0x13407488990246 0x1f9c3fa85331682 0x59c54580230fe2 0x13601d87eb099a) (w 0x1d42dc8c150a31 0x6f414f8149008e 0x2a2c07488990246 0x2a14211414982ce))))) (q (q (q (q (w 0x1fd42dc894f04d2 0x54c5738c0a82a7 0x1a5c08e8123008e 0x2d4c36881490b4e) (w 0x14f42828b5118ca 0x133c3fd895b009a 0xd42668167008a 0x1fac01187f1014a)) (q (w 0x54e3fa87e70076 0x51c0b582d50f25 0x39c59585df14d6 0x1b440a4815301ba) (w 0x2d445a98c650372 0x256c026853d0a0a 0xd426784cd0ff6 0x1fc43f387f51516))) (q (q (w 0xec3f581670046 0x4da011c045014a 0x8c3fe81df099e 0x6dc011c03b0fd6) (w 0xbcc16d82be806b 0x370c4bb892d0c6e 0x131426e80531936 0x2d8c0b681fd0d72)) (q (w 0x1fac3d887fd0a36 0x1fbc21b849f0076 0x1ac401a87fb0046 0x2e82011c0230fde) (w 0x1fb201ac0e71baa 0x42a022c02302a2 0x5e4084889d0a02 0x16c3fc8341009b)))) (q (q (q (w 0x19dc0bc80450fde 0xec3f580230fda 0x20040028d268047 0x176c28484008077) (w 0x1d5426a4045969e 0x40408286bc80b7 0x213c075885e814b 0x541b48aba8217)) (q (w 0x52618e864a826f 0x2b620a8c6ab10bd 0xef40bb87a71596 0x5a442c819d0e66) (w 0x81c01141538cc6 0x6de645878a82ef 0x5e20d0c1a10045 0x2e7403141b9877e))) (q (q (w 0x8a0efcd4b0c8e 0xc5c4a641e78406 0xdbc20541f98636 0xc540f682d30407) (w 0x17940848ced02be 0x6341d042078ca2 0x8562f48c2e8427 0xeb210dc52908e9)) (q (w 0xe0c2268c290482 0x93e2018b268483 0x94630689e319ee 0x15a130c00510a9) (w 0x7ca133c4cb09a6 0x59c3cf41f38946 0x16fc13a84bc8537 0xa16142824484eb)))))) (q (q (q (q (q (w 0x142a14fc34f1791 0x13d44cd42af977e 0xb5631f88dc856b 0x4141ed80e915e9) (w 0x2f3c63388f70202 0xb7e48a818d183a 0xb7c177c6b70f11 0x1e1c23d86b3106a)) (q (w 0xd3460380230ed6 0x171c0ba82d485bf 0x5d61a682df0c7e 0xb7e2898517079d) (w 0x1f6a178c9611229 0x2cb446743038d72 0x198c39385c31446 0x150c35881610efe))) (q (q (w 0x1adc3bc8bc90a36 0x1d84361855b0466 0x127c298834f067a 0xf443b58547086e) (w 0x1dc43c3836d07ce 0x11ec6e681970fc2 0xc461a38303068e 0x25dc2de82c30ad1)) (q (w 0x1ac43bf82471326 0x13ac1ad877905be 0x127c21b87710622 0xd1c370834d0fc2) (w 0x339c20f83ce848f 0x24b4262816d0946 0xd641a389fb086e 0xb0c35b87de8587)))) (q (q (q (w 0xb0e1a386b10efe 0xb0c3b880390605 0x91e1a382470f0a 0x1e144d6839b0045) (w 0x133c4fb853b0a06 0x1acc35787790efe 0x1dc4123878902ce 0x2b6c01a87348587)) (q (w 0x151c0b38b1b16b6 0x2c6c56d40358466 0x11a40a384cf02c2 0x197407e80e905e6) (w 0x2c8c11982f1006a 0x65c2a38a890d86 0xcf43b08dcd0f0e 0xf443b58347069e))) (q (q (w 0x20d41b683eb07ce 0x1dc412387890586 0x1e241a781b8806b 0xd601a8771048e) (w 0x1dbc27f8b410d8d 0x14fa07ec5c515b6 0x2c6c07e83d707ba 0xcf43b0816716f2)) (q (w 0x12f436182330a8e 0x1dfc3b5834f0f0e 0xd433782470f12 0x37341a387df0f0a) (w 0x37346c140fd868e 0x3f61a387df01fa 0xd1a0dccdcd032d 0x16940ae42c39b9a))))) (q (q (q (q (w 0x9e4385870305bf 0x59c5bc89fb0676 0x194c293848c8607 0x9a40a981eb0fc6) (w 0x27ec58d833b0606 0x16fc1ac849b02ce 0xbc459182330b7a 0xb0c3c385470d86)) (q (w 0xcf43b080fd0372 0x91c3c48347069e 0xd43c2844d0ed6 0xbf43db847281fb) (w 0xbb435781830cf6 0x18ec6bd849d0446 0x19f41a3864f089a 0x88c17880228447))) (q (q (w 0x1dac1238789069e 0x1f6c01a80050f0e 0x88e1a3878501fa 0x1f6c11186b30fbd) (w 0x2bca07ec34701fa 0x198c28186bf033a 0x14b42f58a5e833b 0x20ac3c383cf03d6)) (q (w 0x840ce87e3065e 0x9a4117824b0b7e 0x1f644128af1066a 0x1b43bc85d713f6) (w 0x8641a7833d0ec2 0xd41ac80fd0ed6 0xd1c123878902ce 0x1abc1e6877e833b)))) (q (q (q (w 0xd1c0ce87db03d7 0x67607e82470f12 0x42409080690401 0x59c4fd87d904d2) (w 0x5fc370806d0ef2 0x91c3c48035068e 0xd60ce802301fa 0x3f412383cd0f11)) (q (w 0x3f435787e281fb 0xd61a380350fb6 0xcbc0cb86af0fb5 0xd1c01a80fd0fc6) (w 0x11a407484a8806b 0x310417981da81fb 0x133c4da8197899e 0x13ac3ef41818302))) (q (q (w 0x6020cec347006a 0x1dc40ce84cf01fa 0x91c3c486e1069e 0xd1c6e98347006a) (w 0x1acc3ed4035806a 0x3f63bc81751b3e 0xa8416e806f1299 0xa1c19d894f0042)) (q (w 0x48c034820104d2 0x59c19e8761023a 0x1f043208c268303 0x6020cec0dd167e) (w 0xbbc2a3816716f2 0x1e1c41a81b9033a 0x5fc0be8dcd0d66 0x11ec01a856f0ed6)))))))) (q (q (q (q (q (q (q (w 0x1e2207ec0fd0ef2 0x1dfc1e681818d72 0x1e146cf87db0d52 0x200207ec77901fa) (w 0xf1c1e5806d0d66 0x6763bc80fd0782 0x1c0210cc6ab0efd 0x19040ce87850936)) (q (w 0x3f41a58779006a 0x1d840b383c4833b 0xd3401a82d50ed6 0x1de40ce877101d2) (w 0x10dc07187888447 0x24ec1cf80690106 0x1dc407480350692 0xf2c0ce8da502ea))) (q (q (w 0x1de407e83c70782 0x165c46b8d4481c7 0xd241a686550b22 0x1de41e5819d1b4a) (w 0x5d607e83c70782 0x2cdc51181011465 0x133426380111682 0x1aac3bf87c30446)) (q (w 0x167463588f70322 0x127c3c481750f0e 0xcf43b0828d01c6 0xd3401a82d50ed6) (w 0x1acc41a877101d2 0xf041e5819d1b4a 0x463bc80fd078e 0x1b6a071c6b30ef1)))) (q (q (q (w 0x5e407d417582f2 0x3f600e80fc81f7 0x1c72111c38f0725 0x14a4607422f81f2) (w 0xa864478320848f 0xa6a10dc51b0435 0x5ac005429b82c6 0x87e2d9821e8017)) (q (w 0x232a161c38f0e79 0x13a404a42dd955a 0xbb62d686f2812b 0xfda178c4a90b19) (w 0xd436243038cea 0xc862ee8a548623 0x692191c34102f1 0xcfc2ea41a58b5a))) (q (q (w 0xcfe19f8424864f 0x26220adc01d02b5 0x198c2ac43418b3a 0x26e0b5809a868f) (w 0xb5a022c3710089 0x151c5ad42d781ce 0xd9e3c887ae86bf 0x8a140c2810045)) (q (w 0x66c01142838506 0xa1e14380228337 0x8a13ec27d0045 0x20c011427b84f6) (w 0x1de03b80228107 0x8a03dc07b0045 0x71c011419f833e 0x7260e48022838f))))) (q (q (q (q (w 0x8a0e5c1cb0045 0x20401141a38346 0x7be0f780228103 0x8a0f8c1f10045) (w 0x7fc01141838306 0x816102802283ff 0x73a011c2010045 0x7540d641cf83aa)) (q (w 0x6ae0ea81aa835b 0xb6a0d7c1d5035d 0x40406941d583aa 0x12f4599846881a7) (w 0x36e2100c59d018a 0x80422f845b06a2 0x19543c3854717da 0x2d0436c84fb092e))) (q (q (w 0x2a4407f81050cd6 0x2a2c605896f1b82 0x59c18e8933066a 0xf2c6d2834b0692) (w 0x1dac07e83c1078e 0x443bc80eb122a 0x6743b88761067a 0x1de410c80e3106a)) (q (w 0xcd2008c77905de 0x42071c3390412 0x1de401a834d05aa 0x6764c9877e8023) (w 0x2b8c24c80ad08dd 0x98c0e740ad8c8a 0x82632a85970b22 0xbb210cc349069a)))) (q (q (q (w 0x283412b8687046e 0x226c3be8b41099e 0x198c27d821b1706 0x98e5a4801084af) (w 0x159c64586170499 0x1a1c11b85bd034a 0x133c5068b3d09fe 0x2b420d2c6630a9e)) (q (w 0x6941314237893e 0xd3419e81bb04ae 0x8643c3854f0022 0xd41a48237196a) (w 0x1dc41e083c70796 0x16f44e241a5801e 0x6ec25482d10ace 0x14ac24b80ff179e))) (q (q (w 0x133c0d2877f0ca6 0x3c3b88237196a 0xd41a682190f0e 0xf2c1e0834b0692) (w 0x15b20d2c011078e 0x20bc10cc4a90342 0x936008834d006a 0x15b42de818508d5)) (q (w 0x9343b8864506ca 0x86400883c70796 0x1dc2126c34d006a 0x1e240568257932e) (w 0xd340d28219049a 0xf1c1a58011006a 0xd411b8788815b 0x3c3b841a58692)))))) (q (q (q (q (q (w 0x69612681a484c7 0x6942d082090f0d 0x2b61a4834d015a 0x1abc3bf89930021) (w 0x8fc0d281ab0622 0x26742b68cb50b7a 0x2b441a86390d72 0xf040088035069a)) (q (w 0x287a056c3c70796 0x185c4c541a595aa 0xd455a8771034a 0x696008834b0692) (w 0x6ae1a4834b163d 0x41454589130e69 0x6ac32981210efe 0x106420d8b6509f6))) (q (q (w 0x20c24d80210ee2 0x105c1d1839f00d2 0x1dac19e87610a7e 0x8dc65a8011015a) (w 0xd241e083c70796 0x20c37141ab806a 0x1a420b81a48413 0x1dc424d83a5073e)) (q (w 0x840b281ab099e 0xd411b8cb50412 0xf2c1e083490022 0x19142b641a5878e) (w 0x8de32883b88357 0x1e1c2ce8b790b05 0x13f4004876b046e 0x2ef429d853f0a02)))) (q (q (q (w 0x1d8419e81671582 0xd2c1328349069a 0x20d43c480350022 0x8fe0b58d4a8013) (w 0x93600881850cb5 0x9962d1800f0ed5 0x67212fc25f039d 0xbf4008419d97e6)) (q (w 0x69216ac0e9123e 0x16420dcc47b0372 0xd342f2832f0692 0x24dc3bf42db8efe) (w 0xc2c26280110d5e 0xbbe16a8771006a 0x1c7c039874101d9 0x319c636835518f2))) (q (q (w 0x14ec27d8aef0f0e 0xd9c0c685bf0d0a 0x3c24d876b0f5e 0xb543b88265163a) (w 0x1ce17788350022 0x32da132c65505b5 0xa743b680df09a2 0x151c1af8b1b0326)) (q (w 0x92c16f82db0f0e 0x1dac0dc833b06d6 0x1dfc329824d0356 0x59c17e807302f6) (w 0xd3401a8761067a 0x20d416a87710022 0x1f843c4407385de 0x1ce16a877100e6))))) (q (q (q (q (w 0xbb414e8985133d 0x1dfc1a38b3b1942 0xf74309828f0d62 0xa9415482330cfe) (w 0x11c406e83c3009e 0x1d8419e82fd09d2 0x1cc3c28011006a 0x184c634404f8946)) (q (w 0x1dfa0c9c2a30522 0x13c3c48c230d5e 0xa4603987850022 0x26644a3820b1699) (w 0x1ddc3ea80df0d92 0xbf40198d51163a 0x9e426888048067 0x2664365870b169a))) (q (q (w 0xa7407280df09e2 0x92c0b382fd05be 0x194416d420b8b56 0x82c1af8787053b) (w 0x92c01981ab0ed6 0x1dfc12685ab0556 0xa4441a817b1306 0x443b0833d02ce)) (q (w 0x13c3c4834d006a 0x4412b80730f0a 0x59c4108b04809f 0x1ae40f5878880e7) (w 0x60c5db417b906a 0x1e14327804f0632 0x15b20d5c83502f6 0xd3401a80ad02fa)))) (q (q (q (w 0x1e1402788350632 0x24540c041eb82f6 0x20d40bd81ab03d6 0x5b40fe417b809e) (w 0x127c1cf837b05ba 0x15c20c0c035086e 0x94c12841ab9596 0x7ae16782d30526)) (q (w 0xe3c01a822f1051 0x82e0278771089a 0x14fc1fc85a50ed9 0x5ec32b81d48497) (w 0x2dd44c98a12849b 0x95e4cc8b4c84a3 0x992148c35f16f2 0x3841488787038a))) (q (q (w 0x6e427c8167078a 0xcf412682190ed6 0xc441a680350ec2 0x6043c4820b009e) (w 0xa42126c01102f6 0x840b283c501c2 0x5fc0f387870106 0x13e40d28dcd02fa)) (q (w 0xcf43b589150372 0x13c188847b0ec2 0x5ec0c087890416 0x14ea0bfc24d0022) (w 0x2da417981670496 0x9340bf84a9015a 0xcf40c087890622 0x672056c011009e))))))) (q (q (q (q (q (q (w 0x5f42de87870692 0x8642b685670b42 0x13c1a680350952 0xe43c484cf0252) (w 0x44056878502f6 0x5fe14e877e82fb 0x1dac2ce878718c6 0x4a401c878902fa)) (q (w 0x5f6056878502f6 0x5fc0568c4d0f09 0x5ec2ce8787033b 0x79e1938a8c8373) (w 0x13c341802718ed 0x31da105c0ad0f0a 0x82c36186a5067e 0x1bfc378871b03ce))) (q (q (w 0x13c3b0833d0e66 0x9d42a383f102fa 0x6743c380450cc6 0x2b43c280110372) (w 0x141c4a0404582f6 0x2b43c28045088e 0xdbc5168788808b 0x111c0848969042e)) (q (w 0x1dc40568785006a 0x9d42c341e782fa 0x84516878902ca 0xa544b4836f0412) (w 0xd43b0860d0c26 0x1e1c0f3817d0ee2 0x4240bd8011033a 0x312105c0ad0f0a)))) (q (q (q (w 0x5944598859067e 0x82451680210f12 0x1d8419e836f06e2 0x5f43b8804f006a) (w 0xb440e0871903ce 0x6743c381090416 0x2b43c280110372 0x9d44a183408043)) (q (w 0x28946f184850806 0x1d8419e81090042 0x6743c3804503ce 0x2b43c280110372) (w 0x1b34004402182f6 0x195c02786b103aa 0x1dc4056878502f6 0x7aa004c02102fa))) (q (q (w 0x198c18e8cf7142e 0x243bf80db008b 0x1e1400880210212 0x263b5817b015a) (w 0x26004817d04c5 0x39408f8027054d 0x8630989ea8023 0x13e23383d906ad)) (q (w 0x1b22056c38f0581 0x1242062cdd51ba2 0x2a9c06dc4970722 0x15ac2b4835b0c46) (w 0x2a9c30b80da823f 0xd6c1b18ac9023e 0xa0c0bb411f8ad6 0xa0c13e8226833b))))) (q (q (q (q (w 0x7062678d2c8373 0x11ec570806d0541 0x7ae4f08bda83cf 0x7ac17184e10261) (w 0x168c4a441318f8a 0x3a462b88408413 0xc54139420b81ba 0x168c5f988608497)) (q (w 0x1652126c00510d2 0x1e22131c3850396 0x996476848f021e 0x55c2f889f51969) (w 0x2184431854b0bca 0x78c2d185a1030a 0xff424041e383d2 0x2c045ae42758906))) (q (q (w 0x347a14ec271128e 0x1a22150c1b30376 0xc7c05e42a38c12 0x17040c8855c817b) (w 0xa9e00788f28323 0x3f6009801901f9 0x98a167c9b116e5 0x66c0bb42d58bca)) (q (w 0x1660e38059044e 0x2702089c1c90225 0x6842b542db8376 0x233c057834085c7) (w 0x1640ff40af8fd2 0x6c00a800880b3 0x33ec1d94015803e 0x39c14887e48037)))) (q (q (q (w 0x7e5e4821d01c2 0x18a419285f91585 0x14ac10c82e30aca 0xb3420e89c48623) (w 0xc6c19c826f0492 0x14fc1fc85890e0e 0x2f4429d8551177a 0x59c2678a7b1582)) (q (w 0xc9e2588aa08493 0x200a197c6ab10d5 0xc5c5808827172e 0x196c17e82ab066a) (w 0x4540e182d2867b 0xcfe04e80148387 0x7400980190301 0x16bc2c0887a8303))) (q (q (w 0xf7c19c8b01076e 0x1b245f882690e5e 0x40437681770d96 0x2940c28069008e) (w 0x26dc091811d19f6 0x11ec0b380e90abe 0x195c16c8085051a 0xce443d8b008683)) (q (w 0x5dc5f882690b3a 0x40403486ed0d92 0x48c0528185020a 0x157c4db889919f6) (w 0xa341a0816701d2 0xd0632b82d9010a 0xd1e04287dd0239 0xd061a08997065d)))))) (q (q (q (q (q (w 0xd020fec43703f9 0x1aac42643418d62 0x37c19e434985fa 0xd2435582a5109a) (w 0x211c0b3828d0abe 0x211419ec841102e 0x1cb21a0c6b10682 0x22a417e83498d56)) (q (w 0x16fc69643418682 0x1ac419e434b89a2 0x12f219ec341108a 0x284a1a0cb3308b6) (w 0x345de80a1003e 0x95a006cb6507f2 0x2de41af84f901c2 0x66e0cd819c803f))) (q (q (w 0x1ad40be811101b5 0x18c431980d70432 0x866373839c833b 0x32141cb862f002a) (w 0x95e0888495092e 0x169c1b18405034a 0x6840ab8b210622 0x194c34b86ab10ee)) (q (w 0x1a6405740fd81fa 0xdac64b83171602 0x80422f83c4869b 0x2fb44a784430682) (w 0x2de40428a51062e 0x151c0b38b1b06be 0xd3441e823a8403 0x80411dc33b06d6)))) (q (q (q (w 0x59c5bc835f1636 0x1aac44088890a8e 0x3f6094869701fa 0xa6c21d808303bd) (w 0xbc3c7420182c2 0xfe450980a11792 0x279c5b28551177a 0x4a434b8167005f)) (q (w 0x19f42678cff010a 0x67c04880428683 0xd361d18405075a 0xd3403d808102f9) (w 0xa441a787d10b4e 0x284c07084ad1792 0x13e41e2841707f2 0x227c0b389e716ca))) (q (q (w 0x19f42678cff0682 0x214094869701fa 0x18bc10c8cb481fb 0x4441cb8497190a) (w 0x169c20281a504ca 0x55c295831106c6 0x8663e486530342 0x48c08e83c904f1)) (q (w 0x26fc3638dd50e12 0xcec18b883d0e0a 0x1b0a132c085066a 0x47451b8029004e) (w 0x1c144df8dd50246 0xd7c13282ff05ee 0x8042a3808516f2 0x1aac435821910c2))))) (q (q (q (q (w 0x3f443287c910c6 0xd3c0cb4029867a 0x6842548311033a 0x344f340fd8ca6) (w 0x21440b38349099e 0xa442a88571036 0x14a006c1290d2e 0x8840b883a709ba)) (q (w 0x127c0c084390106 0xd3c31881da8053 0x14e254856b0ad2 0x13140b741718b7a) (w 0x36358800c82df 0xd8c0be840504ad 0x55c59085a70622 0x194c34b8b710342))) (q (q (w 0x14ac07e82188303 0x59c267802e81fb 0x1a5c07e88f310e2 0x155c5e440fd88f6) (w 0x279c1fc8a1304a2 0x21ec0b384cf0a76 0x153c2ce889f11e6 0x1a5c042818101fa)) (q (w 0xcf400686ab08f6 0x4c00c817c81fb 0x1ac407e817d803a 0x21542678b4481fb) (w 0xd3c01e418190c6 0x1674429403d939a 0x136191804c832f 0x23cc026819710a9)))) (q (q (q (w 0x1d2c3b1850c832f 0x334191837506e2 0x21944288c5513e2 0x65c2a781810492) (w 0x1aac3968697010a 0x3635880fd001a 0xe5c00a85eb1b21 0x101424a8111190a)) (q (w 0xc440ab8363006a 0x2de411d40358342 0x59c2a38b1b06be 0x1e9c59480ae819b) (w 0x2c6c06682ff05ee 0x210c2a38b7906be 0x1a5c5af85a7006a 0x59c23d88470f82))) (q (q (w 0xcf4355884d108a 0x169c01a40af801a 0xcf43e0869716be 0x2114057859d1086) (w 0x1ac40068841001a 0x11240018c7a806b 0x4244598dab15ee 0x6cc011400386be)) (q (w 0x2bdc0dc80af9912 0x1a42da80250f2e 0x12a408e812101ba 0x42440b87c10342) (w 0x2c6c001402582ce 0x94421859d0a8e 0x2102001c81702ce 0xd441f80030d62))))))))) (q (q (q (q (q (q (q (q (w 0xe19e800d108a 0x1f02006c2f302e1 0xd1c4df402582fa 0x33614b82b8806b) (w 0x3f603d808102fd 0x1da458080a90671 0x21420c83bd0e66 0xa0405d40a982ce)) (q (w 0x2a2045c16b0116 0x18a41a240a98836 0x92a05dc6510226 0xa0c13e894f1302) (w 0x8742de860704d2 0x105c27d83f91426 0x59c4f3853b0aa2 0x33fc2f280850d2e))) (q (q (w 0x3fc4584113899e 0x6cc2958ac502be 0x8120b8cc2f0916 0x5c20bec27d0392) (w 0xd240b8c0030bca 0x19f4026811282ff 0x44e0bf8003004a 0x214462a84fb040d)) (q (w 0x44e00181710226 0x72c03b811119d5 0x1ac408940778716 0x1bdc00389988223) (w 0x7fc51b88f8800f 0xc6c18b8269137e 0x59c2d587d90556 0x46c0c2802d05b2)))) (q (q (q (w 0x1aac42682fd0cb6 0x210440b88470cae 0x1f2a016c6b10222 0x36ac10385b509f6) (w 0x59c08488b30242 0x5c441f88171082 0x1ac40888003005a 0xb62a5895c8007)) (q (w 0x44607a8a5b0581 0x1852089c297134d 0x1e920b8c295088a 0x1efc05281170dda) (w 0x1494097809a814b 0x45e16585ba8137 0x4be00185a30619 0x168c4318c5310c1))) (q (q (w 0xf942bc417f8b42 0x65e35588808303 0xd20cec6ab1111 0xc074816719be) (w 0x76e0ce831b062e 0x16840978c53032d 0x36d454842018006 0x1aac48a87d91a2e)) (q (w 0xc0ce820103b6 0x67623d831b062e 0x31046af83db05d9 0xbf414680510382) (w 0x666064819880a3 0x706267823d1881 0x154429d81d10a7d 0x1c1c3b781c1065a))))) (q (q (q (q (w 0xc6c18b80850192 0x74633e84cf19fe 0x1fa40c4818f1365 0x6ec0938b250a8e) (w 0x153c17f81d0824f 0x14423d89150fb2 0xc18b831b033a 0x74417f87d88313)) (q (w 0x36540cc419d8b46 0x76e18d83170dfa 0x2452100c1890691 0xc6c02881d10a9e) (w 0x234a0e8c129062e 0x191c0f280630366 0x2bc4347879d0466 0x4a40e8822905fe))) (q (q (w 0x133c0c48315004a 0xc5c18d820100a2 0xc100819d0006 0xa5405f82d080a3) (w 0x17645368862817f 0x198430486a704e6 0x1a2426982ec8313 0x9c0cc419d8d16)) (q (w 0x10f415081e303ca 0x1dbc001831510c2 0x122a013c8650192 0x57e43185e502be) (w 0x14ac0c48027164a 0x14418a832f0ca6 0x30425c41998006 0x143c37788fd0886)))) (q (q (q (w 0xc5c04286970332 0x2c043af86e90636 0x624013859910ca 0xcbc42886530a56) (w 0x5fc001831500a2 0x9e028800310a2 0x31544f8832302b1 0x1a5c580875f004e)) (q (w 0x792013c05110ca 0x1a2443082330542 0x194c2958189142e 0xbfc001812910a2) (w 0x27c442840c1865e 0x21841268c5306de 0xc2d085a310c6 0x564060802682b3))) (q (q (w 0xae2013c31500a2 0x1ac40134051834e 0x3172060c94f004f 0xb4c2ec836f01fe) (w 0x194c0dd82db0592 0xc060815f02ff 0x97a0afc52b004e 0xb4a0ccc95700ca)) (q (w 0x74655981bb0232 0x8942a0811903d1 0x6644308a8513f2 0x2140af81d110c6) (w 0xcbc17b88650672 0x30401380030666 0x4644a788508233 0xcba08cc129004e)))))) (q (q (q (q (q (w 0x9c19982ff129e 0xa346af40278232 0x9e35880268233 0xbb2097cc53025d) (w 0x5620afc9c51916 0x2452013c0270182 0x1ac401340c198a6 0xcc42a880ec804f)) (q (w 0x1b1c3a2876f0382 0x3b62678ac10e0a 0x706076854f1359 0x1b246ea810117a5) (w 0x222414e41d1810a 0x152458981d11a2e 0xc01386ab02ce 0x21c40eb887a83c7))) (q (q (w 0x21da0ebc5ad0b5e 0x75c355888112a2 0x78c48a8003004e 0x75e19781290006) (w 0x4a413b826b0381 0x133c4e3867d19fe 0x78e00180270383 0x1834309829302bd)) (q (w 0x674295818882bf 0x194c18a83170656 0x1bbc0af418984e2 0xb2416683ff0526) (w 0x2194042818905b6 0x57e1388c750376 0x31d40af889f024d 0x78c432886310a2)))) (q (q (q (w 0x9c34b812903ae 0x9ac07641278006 0x3b626789c704ee 0x16842d1887b032e) (w 0x49c0ac8003004e 0x5430c8180824f 0x1aac59089f504e6 0x1a5c2a581991b66)) (q (w 0x194401382690006 0x24520afc1270bca 0x57c3558877183e 0xcbc1a480030252) (w 0xc01381c102bf 0x307c0c488668303 0x9ac0af865b05fa 0xc0948851004e))) (q (q (w 0x148413941898302 0x164c2e480150cea 0x65e2f28db30332 0x784230875d137d) (w 0x16f42ae855b16ce 0x10ec2a28607031e 0x207c2f282690916 0x1e7c138826b10ca)) (q (w 0x65c430802704ee 0x57c09488510312 0x6760c08003024e 0x63c2de8a371341) (w 0x10ec0d985450c0e 0x2b044df8c2f0916 0x6240cb8861033a 0x9dc13582710f3e))))) (q (q (q (q (w 0x60440f886510a2 0x9a4001812902be 0x57e09385e5004e 0x57c093812f0691) (w 0x133c67f80ec824f 0x57c2d181270cfa 0x57c0ac8003004e 0xa8c58d40278d62)) (q (w 0x4ca076c8fd05da 0x49e18d831705fa 0x2acc0f2807103b5 0x134434640718376) (w 0x1c419582df01da 0xc6c09389150a9e 0x211c34b8315062e 0x2a040dd8027102e))) (q (q (w 0x142038c00302ce 0xc94179828b0952 0x5fc1b582cd122a 0x21340ea80710b56) (w 0x9c01286570d56 0xc0dd865308f6 0x2104013869716be 0xca028c027108a)) (q (w 0x59c3ec8a8104d6 0x6ec3df88b28067 0x3b614e8de680e3 0x2a0407680710d91) (w 0x6ec6448817108e 0x59c01380030e32 0x210442286ab109a 0x1460138051107e)))) (q (q (q (w 0x10f2038c18d0325 0x324139876f0cc2 0x4640c68867062a 0x2134295865b05fa) (w 0x14401388470d56 0x346c08640c98006 0x4640c6818b1086 0x1aac426865b05fa)) (q (w 0x9c42380c9107e 0x20fa064c00300a2 0x210406480510182 0x34a2060c0270006) (w 0x45c10b87330a02 0xbdc18d8b01137e 0x9dc578888710b2 0x4f2076c1691502))) (q (q (w 0x2dc209822f02aa 0x10d40468b8f012e 0x81c292852d002a 0x3b43cd816b0c8e) (w 0x32406086ab109a 0xc40b8847004a 0x1ac402880271082 0x542168578804b)) (q (w 0x6640e7825b13ea 0x1944ab85e50ca2 0x168c4218bf306fa 0xc01285a1108a) (w 0x6c5e94003804e 0xbd40b3828d15ca 0x6e0b3855f123e 0x22012c1a10045))))))) (q (q (q (q (q (q (w 0x4e00e80130032 0x6604081a302ed 0x4c4202890d0759 0x4c3e2849b03d6) (w 0x1134329849b091a 0x25ea00ec52b0006 0xe7c03083e30fae 0x126c1c08753074a)) (q (w 0x6aa013c01306b2 0x2e2028c72702a6 0x1860b58bd7067e 0x10a400a4065850e) (w 0xa1c5eb8061012f 0x2e66b289d6816f 0xc7443e81031ab1 0xc453440c19afa))) (q (q (w 0x2de0b580b68193 0x1eca076c50508fd 0x31ac206410d8b9a 0xfd4400810d022f) (w 0x2b3447e8b510d92 0xc741468833110a 0x2a9a086c2fb05e6 0x195424b8875005a)) (q (w 0x21fc1c08a5d18d6 0x131463286cb15ca 0xb61468833110a 0x1b2a076c31d01d9) (w 0x3b4632802d022e 0x414179895b021a 0x229c02580ff0202 0x221407481671132)))) (q (q (q (w 0x131c26686b31066 0x1acc15b828d098a 0x14142ed86a2805b 0x436316861e81db) (w 0x288415481bd0191 0x2f7c03087a88193 0x23f428c80c8822f 0x12c26684c718ca)) (q (w 0x9a413781168193 0x30ba08bc94f1662 0x3b406441198bb2 0x2f7c03287a88193) (w 0x2b9406440659662 0x2cc42ff8d528193 0x101448f83a705e6 0x7ec22e80dd1892))) (q (q (w 0x1314009849b0162 0x1acc016884b11f6 0x2a9c12080aa805b 0x3b624d8c291796) (w 0x4c43da89251001 0x113424d8aed1156 0x131444981278026 0xb444884cf1096)) (q (w 0x4be016889100be 0x131449787bb0e75 0x4ce02f812f099e 0x10145d580ff0469) (w 0x2f3427d89d101e2 0x193c22680cf0e76 0x32209ec0130942 0x3a44e8828d063a))))) (q (q (q (q (w 0x20dc262813d109a 0x4cc00288811112 0x21d2016c02d025e 0xbf4425800f1afe) (w 0x4be29180148193 0x33c185835916f6 0x4c250864f089a 0x1abc02f884e8267)) (q (w 0xb426780c90266 0x14a40fb40c9898a 0x2c340d782848267 0x37462541538612) (w 0x131400780b110ea 0x5560648891005a 0x23411c8b8f02a5 0x5ac3a188010b9a))) (q (q (w 0x2cc42a78d570f52 0x520a9c01312b6 0x54c43a8563182e 0x3a41c0865512b6) (w 0x50c095817a82a7 0x1734046800b0472 0x10ec4ad816b1002 0x355c18487a90017)) (q (w 0x186c5fd8be70bd2 0x4c32a80e902a6 0x22440aa884b10fe 0x236262802d0192) (w 0x2343558cd31125 0x23601680c91122 0x1406486b31101 0xfc4b6412b811a)))) (q (q (q (w 0x1e3201fcb130246 0xbd401f826b120a 0x6340b382a905f6 0x1d5c185403f8b3e) (w 0x23426286b3109a 0x50e095802d0192 0x21dc06781330615 0x1acc00984c5109a)) (q (w 0x4ce0a180c9011a 0x1acc43b845719b5 0x2224074803e8287 0x13340a186b3106e) (w 0x324046812b0266 0x1ae4420402d805a 0x1ae45a4886c807f 0x4c06786af09f6))) (q (q (w 0x13143598caf007e 0x265c657403f805a 0xfe016803f0d66 0x21a4262816d03f9) (w 0x277a016c03f005a 0xfe14681bb030e 0x3b2046c427109d 0x3260098641089a)) (q (w 0x9045988b870155 0x30a40648aa709be 0x138400a40ab8026 0xc044df40c989e6) (w 0x52067ca3705f2 0x49c3e2813109e6 0x2242076c0130936 0x126c01689370156)))))) (q (q (q (q (q (w 0x26fa055c0ed1126 0x48c0378a37022e 0x12c17d895b00ca 0x221418e891f1132) (w 0x224407481671066 0x2244355889313ee 0x21a4055884b13ee 0x2e585800a80df)) (q (w 0x10fc4ef8185023d 0x3a401684650c26 0x3a466588750b8e 0x212c01689f71122) (w 0x1be03788690156 0x104a055c013044d 0x4c1e340ed8026 0x49e00985fa822f))) (q (q (w 0x191a095c0130759 0x4c58641318026 0x50e00986488267 0xc92031c01300c5) (w 0x4c3c141538026 0x566009883082ab 0x77a0afc0130809 0x4c120417b8026)) (q (w 0x60600981b882ff 0xc4202cc01300b1 0x4c0d241898026 0x4e009809a831f) (w 0xb4358892d1125 0x26e44882fd00de 0x1be04d86b700dd 0xa3454288c5166d)))) (q (q (q (w 0x45e12381168137 0x1ae44368937195d 0x32409e41938d66 0x11342508b7b0786) (w 0x32439d413d8c9e 0x193c5bd813d01ba 0xb3a09ec44d0942 0x48c177812b00d2)) (q (w 0x1c4c47681f5091e 0x47429d80ff09f6 0x1284327884d01d2 0x213a0cbc6b302ce) (w 0x4f40cb89f7126e 0x1abc037802d0326 0x5cc434402d80de 0x11e2037c4fb0a06))) (q (q (w 0x10dc024413d8c32 0x5960b28c6082e7 0x2244490806f056d 0x1f4c42d406f90b6) (w 0x222c42d4193805a 0x134454d4197805a 0xbac0cec3bd0333 0xbf444288330242)) (q (w 0x216c28084fd02ce 0x27dc425800f10ea 0x65c072802d00de 0x1ac3b9819c8347) (w 0x1ea44ba806080d7 0x65c0d1806900d6 0x3c41588751662 0x13f428089f71096))))) (q (q (q (q (w 0x216c442883302ce 0x224c016806f05fa 0x64c44981bf0326 0x10ec143826c80df) (w 0xb41e6885a8327 0x22440cb8ade833b 0x224c0378b488347 0x315442541a38346)) (q (w 0xb421b885b0092 0x68c0cb886900de 0x19e1bf80668093 0x5020cbc19d1125) (w 0x10dc12a816d0126 0x212c06e819710d2 0x1aac049c04901d2 0x11dc11b887e8283))) (q (q (w 0x12141ac836f06e2 0x4820cbc3f51002 0x14ec262819700d6 0x57406e88851066) (w 0xb442d816700de 0x224417e800f10ea 0x212c41580650282 0x1ae049804901d2)) (q (w 0x20041fa88af0779 0xef20cbc8851066 0xbac0cb83d11a52 0x2214419806500d6) (w 0x59c037815d01ca 0x504448802d10b6 0x124074884b1056 0x3c43a8d7f0126)))) (q (q (q (w 0xbf402480e91096 0x24c0df81411122 0x196359885c8093 0x1ae040807b0011) (w 0x1be1468cc311f9 0x19203dcd3b109d 0x228c016804900be 0xb4483802d0092)) (q (w 0x24e3e9802d8092 0x1be1a583f500dd 0x520a0c8b50059 0x249412e887900de) (w 0x374253800f0636 0x2f4c5dd8821066a 0xbf431d810902ce 0x2744427886d111a))) (q (q (w 0x1abc04281410126 0xb601680490d72 0xa92024c1030b6d 0x223c440406f9476) (w 0x136c08080c08127 0x220c00e88548183 0x225400e885c8203 0x214400e886c8283)) (q (w 0x220c0b9881082bb 0xa343e74197805a 0x40c6ac806e833b 0xa343e1831d1866) (w 0xeca081c0df01ca 0x22320d1c28d15ca 0x20ea0d2c857003a 0x21aa0d5c81b003a)))))))) (q (q (q (q (q (w 0x8c447b41af8bee 0x7345f741b9923e 0x35e408e41bd85f6 0x70627a80b0837f) (w 0x1aa0e6c85f109e 0x146c24683a708aa 0xe0432a849f086e 0xc740248124839f)) (q (w 0xd6025803483af 0xd4196804912bd 0x214a01ac04b123e 0x2da024c879003a) (w 0x1314058404b8106 0x13ec08e853b01ba 0x2c63a98aef01fe 0xa1c3d586b70f3d))) (q (q (w 0x45447b818503fe 0x75c4b7833902c6 0xb6403781b305ea 0xa3418e812509b6) (w 0x1be0e2802d0cae 0x34c18d8c150d9d 0x3a40918035037e 0x59c2af80b1109e)) (q (w 0xb4080802d003a 0x1bc0a08d0d02a2 0x440a74035805a 0x3fc0b889a919b2) (w 0x13ec5778497108e 0x195430a843f0d3a 0x215c0d2828d0702 0x8442d785b110f6)))) (q (q (q (w 0xd601680350b66 0x14a429180270029 0x13ec5ab402795de 0xc74092846d0366) (w 0xa6c4ad804a80df 0xd604280348163 0x7cc004806b14cd 0x2540d740d38df6)) (q (w 0x58c0b384fb0f56 0x16d402a8121090a 0x37c4d4831b194e 0x344c0848cc901ca) (w 0xb423d872d02ea 0xb401a81e700ab 0x3a40e08844806b 0x22040dc809581ba))) (q (q (w 0x3a403781cc824b 0x7423d81b901ba 0xd40928381005a 0x3a4013884c829f) (w 0xd4092814f0372 0x25540c28750824b 0x3a441f82fb1986 0x24c57080350372)) (q (w 0xd6016828d024a 0x49401a805510b9 0x23dc0c580c0806b 0x11ec43d8101012a) (w 0x30202ac085005a 0x256042828d0f32 0xd402a838100dd 0x190439b869080df))))) (q (q (q (q (w 0x30622687530936 0x312c0c2858f0091 0x30442780e9136e 0x11ec01a805500de) (w 0x73202ac02d003a 0x25a037c0dd01d2 0x35443b4097885e 0x3a44db8c4b030e)) (q (w 0x222441b8027109a 0x2204016847b0282 0xd202ac03500aa 0x24c5708857012a) (w 0x54204ac02d00aa 0x154049809515c2 0x1f4c42e4095805a 0x35602a80950183))) (q (q (w 0x35fc0c28a9310ed 0xbec112412592aa 0x4944d4831701be 0x20dc0848cc917a6) (w 0xd40b38b1d1112 0x25442e872d0126 0x6ba01ac02d00aa 0x35444a803502e6)) (q (w 0x15404a885d0e5a 0x256c0304035805a 0xcd417a81a280ab 0x33e418e84db037a) (w 0x1bc00d4095810a 0x157c0428095034a 0xb400e847b02ce 0xbd40ce406f806a)))) (q (q (q (w 0xa34572808505f6 0x8ac18b819c812b 0x25419d833512aa 0x2b9404281670036) (w 0x3ec42b401b851a 0x35613d8a26812b 0x25601680950035 0x252085c0030215)) (q (w 0x63a037c03500de 0x23b4247810f03f6 0x30a424d821b02fe 0x846a389de812b) (w 0x32c027402181d2 0x1bc435e8723018a 0x8607480210dda 0x7643518609041d))) (q (q (w 0x13e18e8cf919ee 0x2102065c20b10c1 0x25603786b7012a 0x1604285872b0eb5) (w 0x1824334857f07fa 0x177418f869f0d46 0x110c28588a0821f 0xc42ed875f08ce)) (q (w 0x26dc04d804f0e0a 0x43c67c831d037a 0x254018c8c501d2 0x25601a806f08f6) (w 0x1bc04a81350059 0x12b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,139649050722388),(1,17114497145),(2,2040039),(3,119989651124392436487471108),(4,9798992004),(5,76473708644073037437739128),(6,69217054195936639607873588),(7,1876181),(8,29140413759493),(9,1148538311436017716),(10,14631420108),(11,1062963875161702575),(12,1031425481549848616),(13,58281029279797),(14,17114521721),(15,20771641863224014104114137603273654293),(16,247613699965951796351474909188),(17,792724804889280552),(18,8449401510561984184360),(19,15503909077),(20,1013431976378638376),(21,3390080791251400998552736499807782449195302917),(22,983093),(23,20937876497286396510111667363884056608),(24,314468205850258242216019902517),(25,309517049934625056153055698985),(26,8322334773),(28,123703179010133),(29,981897982155620454),(30,8449347444823514849340),(31,38387305946425598014824489),(32,17614035677211874224287235610173915140),(33,7231862344207974834228),(34,572025878998720534),(36,1026889992394014806),(37,14630920232),(38,544988887064944680),(39,38387453524891684265377836),(40,172884214057987323003069829895270974160928),(41,71335072812815776356147252),(42,9335020889577939411080),(43,2576175536713659888931101622157374),(44,56221839806623085169639464),(45,15052975560844552863820),(47,69827377766453),(48,981899079788404872),(49,140199410892852),(50,136903559970902),(51,932336392398241927),(53,9799016488),(54,139102516093015),(55,139096543207477),(56,257522056758416179545309093929),(57,37782843009597786450051113),(59,1040449721154461736),(61,9371954912317672185909),(62,954832948380508244),(64,9195003944),(65,9731907624),(66,67),(67,564564738657337358001124933777),(68,936845490254913669),(69,936843839980765224),(70,9372081013107238641757),(71,7231902889799566033029),(73,1035945570361876582),(74,76469244122123550354481192),(75,14631444625),(80,32039928803547739469381652),(81,123617277219021112790482961),(82,257521753752053890361208266773),(83,8523726907),(84,32040113293508673926430737),(85,12483674284),(86,7859159749997756579892),(87,6493992579057280417811),(88,1139533865455779873),(89,73752924452052735045443636),(90,7674638250120938897544),(91,119856499327016),(92,76473561164708686467661988),(93,1148544913472086056),(94,69827377815599),(95,2550308883),(96,1135024762365378613),(97,4612140932571314167849),(98,14942277077604128309252),(99,155037179535383),(100,14832804046),(101,8265109673923788054549),(102,9002857887516893413428),(103,309517048790809822844986515460),(104,47833453936662),(105,9003051563193739157544),(106,7674633752568625430568),(107,12013690932),(108,999903580948439182),(109,9076798001593970106518),(113,477417848546000918),(117,16979255381),(118,12685000756),(119,10000425012),(121,117107988783156),(122,10000310324),(124,14295408692),(125,68177841971287),(126,1040411787466358824),(128,1035897191648772182),(129,38387305950939093246844949),(131,69827377815639),(133,1139528367697019001),(134,1139540462862303411),(136,73752592410659409078820916),(137,74357940935341591244529716),(139,972895730904744068),(140,127008022773871),(141,8389042196),(143,74962108710752326002180216),(147,959367887646474292),(148,66527433515093),(149,119861197504711),(151,122609976590540),(152,140199611998260),(153,9335151509363248971948),(154,139102583201888),(155,1031444175261040773),(156,118211795263540),(158,1130524467246309524),(159,136903760986196),(160,1134976383652405334),(161,8117526774614909304884),(164,12684615777),(166,1004423675800354956),(168,139102583242838),(169,17114325164),(170,12483698833),(171,15369609380),(172,74357129242571351646634134),(173,9408839364679943987252),(174,1008875593884500054),(175,118210855846020),(178,53327790481415),(183,123709487718493),(185,17114603733),(186,68177841807427),(187,828759099466383400),(188,8322211925),(189,9408776314285026508852),(190,1040432680737505320),(192,12483698728),(193,136901613223976),(196,9408870920117192917032),(200,4612154448320548741165),(201,1116972981668479016),(202,10773132750418941878276),(203,8486515701478752829493),(204,563005485268705340),(205,828757448319205416),(207,90718635196456),(208,125905154768936),(210,69277353599062),(211,125905692565556),(212,125905155432500),(213,69277353427011),(214,1026915284114505769),(215,1008874494372872279),(216,1026944425064693846),(218,468401852191678500),(219,170161456337587983386382511922958882422828),(224,139102651064468),(225,2150190459327278769558703166464021),(226,572015433638223912),(227,96218475716648),(228,127005338427432),(229,127004801294376),(231,127008694263848),(232,1824011181103300612),(233,4161118240),(234,16644513833),(238,970583075800442688314964295726),(246,5839044670),(247,101716034101288),(248,91820295004200),(252,3911007015839400648708),(254,123709823836320),(255,828759099600830504),(257,140203235270695),(258,828759099600601128),(259,140203236507735),(260,65289853135181856356343849),(262,563003285440184340),(265,4612172464368526991401),(266,127008022847654),(267,53332421566486),(271,4575346525265165926444),(273,959370085729984564),(279,81922609545268),(282,8523595798),(287,114360954527880),(289,138554371768461),(291,118761685901447),(295,4095636603756207259692),(298,123709353992340),(300,37782843027600637939752982),(302,1098998720098902164),(304,136903559790678),(305,130857386958888),(307,2576175536713659902441901108248638),(310,9150521906049252991096),(314,47834259382294),(317,97318524297256),(318,11879702568),(323,11879456808),(324,572014334193483817),(328,20771641863224014104114127155631374340),(331,12550823988),(332,963886877013647444),(333,15033565217),(334,1819512526862622758),(335,108310284689493),(339,8486511197329034125408),(341,68723033874464),(342,7822068075424689848361),(343,105784551419031454325784596),(344,1143993478645514281),(345,101715899752500),(346,139103053660244),(347,139104864944248),(348,9002857885867223318580),(349,846777896022474804),(350,9002839868169239298100),(351,9002857885867223187508),(352,9002857882567748780084),(353,990910679573217332),(354,9002857885867223064628),(355,38388006936211196383404064),(362,140203235794984),(363,46732801024005),(364,16644513845),(366,1013431426019287174),(369,1062975419294580776),(370,136347898544224),(371,1139536064412590180),(372,69823015378970),(376,8449491592452016078900),(385,1148553160816287934),(386,12685107252),(387,136904231075936),(391,16980090932),(393,68726724976693),(396,16712114228),(400,572014334193737775),(403,53882311630898),(404,95118494408840),(411,990910679572701236),(417,69826371182633),(425,116556286443604),(431,544992186538917895),(438,1026937276964839556),(451,9076838533990616522902),(452,16980549684),(455,16443416628),(458,91880170278820815613009925),(472,121508719485053),(478,15053020595190753755202),(481,68725651185684),(482,32040260898990309553471508),(486,8523620439),(496,9371981930071911170222),(500,3154378774),(502,1135037413527888044),(520,569517103277352646072343863432),(527,1013430876934627488),(549,14351972260597132320786),(579,2515281263461055152098503842873376),(581,140203236540631),(594,117112150016204),(596,16443547700),(601,1139533865390080096),(602,14757823148216879308818),(605,134698496884788),(609,164714279950016639465063052577125869699076),(636,55531511914501),(672,3910988990995329368068),(676,2751725575),(678,9002839868169843277876),(682,1022420481855488052),(687,3557031941),(689,134155922612429),(709,69827377405993),(714,130857387475110),(716,563007134804648013),(723,14429610036),(725,68725986803765),(730,5838544903),(731,262474118076930293647676858374),(745,139103590523025),(752,127001042673703),(755,1139542110049198132),(761,1130530511204114494),(770,120960709206068),(798,1031425481684066356),(805,12684369982),(806,9408839381174766108724),(812,1112492474402766900),(813,8389042212),(818,1098981675520647220),(819,68726054076475),(832,1139548706783264820),(840,1144032512986611838),(841,139100570148916),(850,802221719300356454291347898377),(858,125909249073204),(863,572024229395554336),(864,1769950938648330244),(865,468430992873914404),(867,1751958533056086060),(869,1842008532686258180),(872,3252489),(875,3350793),(876,572024229395554366),(879,3350799),(880,108312969494662),(885,3350811),(887,2535563671855448907461402672087084),(892,38388006936220543708807228),(894,1769972931565568044),(897,14499618272979467206722),(898,1819512527466643500),(903,127008962355252),(905,1108005919353659542),(906,68916594074378699415814276),(913,3318085),(914,8389484597),(917,3252551),(918,138552828133500),(920,14794766178158820032578),(921,14942340130748496445506),(924,15052948535398095282194),(927,932341890627543180),(934,68725584339004),(935,134155788370125),(937,127008023158934),(943,3318111),(946,3252585),(948,1842018981268160520),(953,1842008535035191302),(954,2150173131189781296628164591108116),(971,1098981124422664244),(972,29140413915141),(990,137454054760658),(994,140202162692303),(1001,8523538485),(1004,6510051376),(1008,15101255893),(1027,563003285439946793),(1028,20771337580031890126993015319470374932),(1030,9371959417022582866041),(1031,11207688214),(1032,8486515701484524347494),(1040,8389091360),(1045,17114554581),(1046,468429893160771601),(1060,17614238573116594006839822205619388460),(1068,563003284902903825),(1081,47834393460768),(1101,69827377741886),(1103,68726255427661),(1115,1139533865389334624),(1124,1067469668241670228),(1130,262472306053458114634320543810),(1133,7932847631706153353351),(1137,9076798001593969721479),(1142,122060287959175),(1145,8486529217774857560160),(1150,262470492037476332793191841836),(1157,1108004270019068039),(1159,56630687973383),(1162,1026874047126208553),(1163,69825498669118),(1168,1139547059529613432),(1170,118761551667348),(1171,123709890871429),(1174,69827377725500),(1175,136903425769556),(1177,8523218976),(1178,8523235366),(1187,1819512527466668073),(1189,8523595814),(1191,6510067760),(1197,16980336855),(1202,130300517498972),(1207,8523227183),(1208,11208220722),(1212,6510329948),(1214,463922444504784918),(1224,37782843009597785174949905),(1225,69827377856604),(1226,73752924623181822760534108),(1228,1787965337157812228),(1234,10133946406),(1240,14631444613),(1247,1783483730447679532),(1253,6912925703),(1255,139654687867004),(1257,1126021967399051474),(1259,139103590695076),(1267,68725986992208),(1271,136905708183736),(1272,5839167558),(1279,8388976657),(1283,1148553160883421371),(1284,136903425753172),(1289,311992929939422362203222278210),(1291,68727664844845),(1293,139654687866976),(1297,314470321470415540720478142508),(1305,8523726870),(1307,218257487486980),(1317,9335178535360335151292),(1324,136354542370936),(1327,1071978770998018193),(1330,69827377872958),(1331,1040455223477338247),(1341,8389484636),(1343,9335178535360133562461),(1344,68722496970784),(1346,507923),(1349,572010485097603104),(1352,37480611392548597437677612),(1357,563005484933161020),(1363,1117015317564457080),(1364,5838979110),(1370,563003285440167968),(1371,68727664525357),(1379,8744783630414852522182),(1380,1117010915222388856),(1403,25389877416323669033009156),(1408,222108462866476),(1417,46731995906053),(1419,1148547662855405744),(1421,3837386691975785865248),(1427,4095636594410358423596),(1430,69827377619015),(1432,136354073288824),(1440,8523595835),(1441,130857387729111),(1442,544988887400505429),(1444,8523849822),(1445,262470492148165809932799000625),(1446,1783494178089844768),(1448,122408425186410819356295234),(1449,119688342092277903713206338),(1457,15101255815),(1458,563003286044188704),(1462,8523395679381877997718),(1468,468430992873742368),(1469,1108004270019068111),(1471,972895730971844743),(1475,118761216065669),(1477,8412688191693260423366),(1496,56630687809577),(1499,1121531563521794232),(1501,563003285842878496),(1502,68725651120160),(1504,4161085457),(1505,712771),(1506,5704802357),(1507,69825901289513),(1513,6509740052),(1515,923334691372802184),(1516,34087612186641),(1519,1116968032187777040),(1522,1013431976446238880),(1526,53881573187643),(1533,130857387704535),(1534,103910358720529),(1545,140203236311206),(1546,53330475081745),(1553,69827377766487),(1556,139102651064525),(1559,130857387614374),(1560,1013431976446263501),(1561,8523235350),(1574,15503188055),(1576,69825297104934),(1581,9261373532570748764310),(1585,69825498636373),(1586,123314344747336099095494722),(1592,5839044627),(1593,4094124070),(1604,5838782483),(1605,563017029335531597),(1607,6308945958),(1608,15503843494),(1610,31435797989182994966487072),(1614,69826370846742),(1623,138555176222816),(1627,262470492037476332790507159556),(1628,1819512527600820256),(1631,7181320242),(1633,55528894382125),(1635,1648378493358686257),(1636,5838979125),(1641,69825901010985),(1645,136904567349432),(1646,139654956302432),(1659,8523825262),(1660,1040491),(1665,499956188252192790),(1667,468396903785177096),(1668,9408974493560760926310),(1673,459414994304696340),(1676,12027628455864977121286),(1692,418881500093194260),(1700,2751643665),(1701,936844940499099784),(1704,47831507533831),(1705,1139544861982810300),(1707,2751627281),(1720,9224371956932157210771),(1727,55529364168745),(1731,53332152754193),(1732,8781650092566125265071),(1734,56630687875113),(1749,2147663877),(1753,127008962699471),(1755,1010196854899879905402200621122),(1770,1824004582758588422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752633 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x15cc35b82a71081 0xd4016809500de 0xb5c02380208137 0x86074811d0246) (w 0x26c01086b70161 0xd401680950b3a 0x11e037802d026a 0x207c40d87e1102d)) (q (w 0x2560168175178a 0x1bc04a8cd3008d 0x1f844274047806a 0x217a04ac01d10da) (w 0x42c45b806d0d5a 0x337204dc02d012a 0x11c04d84590006 0x6a023c02d00de))) (q (q (w 0x1be02380351112 0x30204dc0890011 0x1bc426886b0fc2 0x146c01440c1808e) (w 0x167401081630f56 0x5e443588370062 0xfc01684590e5a 0x20dc01a806f0182)) (q (w 0x21aa010c0471112 0x2254001806f02e6 0x8601680470042 0x82014c529025d) (w 0x7e4090403180be 0x5dc03485ab0abe 0x1f640c282690456 0xb432b865b05b2)))) (q (q (q (w 0x6940b3802105fa 0xc6018802d010a 0x10201ac003109d 0x2f0c2af831701be) (w 0x1c942d582fd1a26 0x8401881670556 0x6e392801a8063 0xc201fc4d11b6d)) (q (w 0x210200dc0210036 0x9e4318851004e 0x4f425287bd0029 0x13a42518255083e) (w 0x11e06e803182da 0x1ac0048a67032d 0x128c01880f701e2 0xb423d8039006a))) (q (q (w 0x104025829a80bf 0x20ac0088cc301be 0x3324084811b062e 0xc0078861051a) (w 0x1f4c02f881f10da 0x6c016872505fa 0x11c01a40118042 0x46c016803900bf)) (q (w 0xc9c1ee805a80df 0xd7c14783130ee6 0x12c14d80410522 0xbf407280df1056) (w 0x64422c8725103e 0xa9c00788610a8e 0x1bc2b9886d0006 0x8400d80110fa6))))) (q (q (q (q (w 0x46010811b005a 0x254020c6b110bd 0xb4023807c80b7 0xb402d802101d2) (w 0x11e07480110036 0x32c013859d0205 0x219440f885102ba 0x6c01680e9008e)) (q (w 0x46c01040118022 0x33c6bf40118022 0x6e146879904b2 0x9e010858b0021) (w 0xf0a020c7e10081 0xc40687ad02de 0x11e0168d570082 0xb401380e900bd))) (q (q (w 0x9c0088021008e 0xa340da801a808f 0x3c024818d0b46 0x6e01681ab034a) (w 0x6c0018807109d 0xb4023815d005a 0x6e01380110042 0xe401a84a30411)) (q (w 0x5cc43c4047805a 0xe401a8047001e 0xf740384047805a 0x6a02dc2130186) (w 0x840088027008e 0xb42d1805a808f 0x208c019405b85fa 0x16c00782fd10c2)))) (q (q (q (w 0x11c00d80110042 0x46010872508b2 0x44016800300f5 0x46013801b008e) (w 0x44a00dc2dd1ae1 0xe1a010c0ab0022 0x3cc15e40278caa 0x1444a7402d81ae)) (q (w 0xc740b38ab70db2 0xb2019c663010a 0x3e4018402d8022 0x31c413a8d18808f) (w 0x1cac4cc84491912 0x218a028c109010a 0x322023c011008e 0x113416185a7022e))) (q (q (w 0x27fc47e405b8022 0x12a453f805280bf 0x18a4325806f8022 0x264a038c5c713ae) (w 0x36008803d001a 0x213a01ec1cb0011 0x36a03dc0030292 0x14ec27d811d01fe)) (q (w 0xb0434a80dd098a 0x18a4318862f00f6 0x23244eb82e30c46 0x20fc427807d109a) (w 0x3c00184a90a9e 0x1ee00881a102ce 0x14c418e80710d75 0x3c03d81a10006)))))) (q (q (q (q (q (w 0x18a403740718022 0x6842e389d7061e 0x234017406f8022 0x1c4446806f112a) (w 0x3c001854f00f6 0x213a017c08502ce 0x232038c003079a 0x1c40758b4518c6)) (q (w 0x1e405a40718006 0x27c21d815500f7 0x69c5e081330f36 0x19cc34082b9045e) (w 0x12a41878695021a 0x213418e8011001e 0x213c2a7807d1192 0xab204ac00f0006))) (q (q (w 0xa242ec836f14be 0x36cc42285a10686 0x254262853b09f6 0x1c401781d5107e) (w 0x3c001884f02ce 0x17a40108014816b 0xad2010cb430ac6 0x1f44268095016a)) (q (w 0xbc0ea8003109e 0x331a04ac00f00e2 0xb8405381bb0d7e 0x24cc19a8947053a) (w 0x1e040b3831d19f2 0x1a421d823e816b 0x355c09181330f5a 0x1a0415c80dd034e)))) (q (q (q (w 0x2342e38695021a 0x3c00184a9098a 0x22046c01102ce 0x6a4319869111c6) (w 0x37415d8659057e 0x14fc27d83f90142 0xbcc2d3808d0a76 0x2d442f888d1972)) (q (w 0x2542a48b1303a2 0x7540b380030952 0x440078071005e 0x1c341ca8768805f) (w 0x2d4c5a88c651332 0x2a441708b410d7e 0x4411684cf099a 0x3754386827880e3))) (q (q (w 0x14fc28280a10152 0x8b408280710a76 0x38c19a8a8512de 0xc7467c89331516) (w 0x2cc004407182ce 0x171c18780b8811b 0x12a426284cf1122 0x440d0800f1096)) (q (w 0x444b28052812b 0x198c0d0892d05e6 0x15544ca40538022 0x3c029884a8143) (w 0x17ac20a40a9812a 0x57c00a806700ba 0x1ac2568ac90012 0x6242d38a1306c6))))) (q (q (q (q (w 0x13ec449888508f6 0x17600881a102ae 0x264439989ff1601 0x216402e885b09fa) (w 0x279c1fc8417110a 0x3c0b3853b1096 0x5ea02ec0a9012a 0x2f7c04ac01102d6)) (q (w 0x2a4449805d0f52 0x3c42589e7082e 0x275c317811e80bb 0x5e4448885b0b8e) (w 0x3c42581a100ba 0x2cc403d405d8022 0x4cc3d4827f0132 0x18f40d380091782))) (q (q (w 0x43418e86810572 0x1a4c4498d530d2a 0x224435585c7061e 0x212c25484c5099e) (w 0xb1a03dc011001e 0x2660b3892d05fe 0x28600884a90141 0x193404f80d9057d)) (q (w 0x18c0a980091592 0x12dc05081a70352 0x224c442847b1426 0x44254866509f6) (w 0x2866c3885a813f 0x21640508bfd013d 0x59c29d83f9010a 0x212c4f381d500f6)))) (q (q (q (w 0x9b204fc00f005e 0x1ea4098816b02b6 0x14ec20b84fb013e 0x264449816713ce) (w 0x212c44281d500f6 0xbc042805d001e 0x17f420a409f8022 0x2c136812b013a)) (q (w 0x13ec5e087a90ba6 0x1aac449831d0a76 0x171c6a98b3102ce 0x1a4c008830f0952) (w 0x27c0bc889110b6 0x3c42581d500f6 0x44017808500ba 0x23b4123812e8017))) (q (q (w 0x12a43a786b50012 0x3c504402f8022 0x4dc29189d280bb 0x242c5bd80090352) (w 0x169c01786290c5e 0x1c4a03dc011098a 0x240d48137134a 0xbc317890b16f6)) (q (w 0xc742d3809d8022 0x60c44a88810376 0x336c35984a10d5e 0x1740bc80650c9e) (w 0x1760058011000a 0x27e00883050199 0x2407a803705e1 0x27c0c0805902ee))))))) (q (q (q (q (q (q (w 0x440d084a90b4e 0x242c117808c806f 0xbc17986310c5e 0x193c03d85a7125a) (w 0x12a4611883f027e 0x3c4978011001e 0x14e267805280f7 0x6402c80d70011)) (q (w 0x27c06e8181057a 0x14c42f844108ca 0x6840c186af19b6 0x4403d84cf0952) (w 0x133c53d80988033 0xbcc03f82b080a7 0x3d41b182c10752 0xbc00486310352))) (q (q (w 0x4447684a90b4e 0x217c20b84fb0942 0x223403989e716ca 0x1ec00c805302ce) (w 0x17400580850d5e 0x660bc80648017 0xbe03c807f0011 0x14e2678a7b00e5)) (q (w 0xafa02cc0110579 0x44160405d8022 0x1ee00880f880f3 0xaca03fc01101e5) (w 0x4406b408d8022 0x28600881948133 0xe22054c0110631 0x441c740b38022)))) (q (q (q (w 0x2e600884a8816b 0x6a2060c011052d 0x4418740c38022 0x33600884ba8197) (w 0x1532067c01101d9 0x442d340d78022 0x36e0088a9081b3 0x179a06fc01115ed)) (q (w 0x4448a40e58022 0x3ae008812681d3 0x1812076c0110589 0x4409c40f18022) (w 0x3de008813081e7 0x18a07cc0110285 0x4432c40638022 0x43e00886648207))) (q (q (w 0x10a089c011066d 0x4411140438022 0x46e008870e822f 0x3ba08fc0110585) (w 0x440ad40ef8022 0x3d600880f48247 0x60a092c0110f2d 0x440d041278022)) (q (w 0x4c6008819e825f 0x2b209ac0110335 0x4408840ad8022 0x29600880a48223) (w 0x92009c0110025 0xa4c0db40118022 0x2f45968ab70c26 0x6ec144831d126a))))) (q (q (q (q (w 0x93a012c5a10cc6 0x226c53282f705fe 0x1bc42041378df2 0x34e4232406f801e) (w 0xff430980a50eea 0xa2449a8c5105a6 0xc7403781bb0b42 0x21b443280850a9e)) (q (w 0x3c00588410006 0x134c26588d480df 0x33dc0978403001a 0x2142a780251692) (w 0x21ac331884110ca 0xc436847b00de 0x2022012c00b001e 0xb4c3098293014a))) (q (q (w 0x15d467b406f859a 0x1cb409489f10cc6 0x21b401284b310a2 0x3c00588410006) (w 0x152c05c8020804b 0x218c32a8db30236 0x2142010c00b004a 0x944318021189a)) (q (w 0x2c007800310da 0x9609380368043 0x6ec25080d90139 0xc740028863004a) (w 0x84434800b0c9e 0x8443483070016 0x203c0ff40258016 0x27c4368181063a)))) (q (q (q (w 0x2e409781270d5e 0x2f1c18340378212 0x2c0028863006e 0x84434802510a2) (w 0x12bc35040218016 0x99c00640258cd2 0x3c03e8a650b5e 0x3618e800b010a)) (q (w 0x2201bc1250155 0x4ac5c3409d81ea 0x7f45f2800909ba 0x146c21b849f16c6) (w 0x84052c16d01b2 0x168405e806e8237 0x198c55b85af0376 0xc745328b490806))) (q (q (w 0xe1400d800880df 0x6e2ca85f31922 0x184c08a8c8b0ee9 0x6cc05ec93505a6) (w 0x1bc40885630036 0x34061812f058e 0xe400580b90a9e 0x2142d785d90532)) (q (w 0x100c27d8663156e 0x1adc3968a651692 0x3c001880d063a 0x42005c11b0042) (w 0x37403481250302 0x2e40d9811d0242 0x42006c109025e 0x58c3d48bdf050e)))))) (q (q (q (q (q (w 0xc7455481b3001a 0x46c00586b910b6 0x2ec441f400d8042 0x1ef2008c31d06a6) (w 0x165c01d86210c4a 0x152c2b1880f1922 0x27c41b78bb110fe 0xc7405c885b0212)) (q (w 0x2c007800d0022 0x8435c80210236 0x3435c8a58801b 0x15a005c0210016) (w 0x30ca006ca650b5e 0xbdc17486eb018e 0x3e47e83bd0526 0x4605580c100f1))) (q (q (w 0x4200dc0c10155 0x2242008c0e50392 0x644904021995e 0x98442d403b8e5a) (w 0xd601a884a80af 0x217a037c15d10d1 0x21b205cc85b0006 0x15201cc0030072)) (q (w 0x15621d80d9005e 0xee396810b0075 0x3cc24d88ed0011 0x3cc24d805a8187) (w 0x1fc01480c280b7 0x1cc2014c1c11852 0x1c2436f86cb0056 0x3a42258739096a)))) (q (q (q (w 0x712015c00b02ce 0x1afc0158bed0a8e 0x8b406d866b1682 0x2a144b78917020a) (w 0xae4a780e3066a 0x211c425831d00fa 0x3a4042805b1086 0xaa03ec00b02ce)) (q (w 0x214c42b831d0066 0x214074816700fa 0x16c420402b8016 0x6b2015c02b10a2) (w 0x133464a403381da 0x1c6074807080fb 0x1b0a03fc00b010a 0x8c46a818506a2))) (q (q (w 0x2d045f681b30886 0x13e2061c54718e6 0x30c06d84c30dde 0x33e4542804f0bb6) (w 0x9a418e81d3066a 0x462027c93312de 0x29e63980a70366 0x13c431813701b6)) (q (w 0x74c4b780d900d6 0x218467c8933066a 0x1aea027c00b063a 0x21434b804f0162) (w 0x21aa027c02b00fe 0x9dc163879f00aa 0xc7449981d304d2 0x304019809e80ab))))) (q (q (q (q (w 0x4542a040338016 0x227c201877501ce 0x198c5a48a1714ca 0x33c01980b310d6) (w 0x10ec1948d4b0156 0x58414d80d9005e 0x21402781d500aa 0x33e403f831d10c2)) (q (w 0xaba019c00b0056 0x1d7c6ea8a650806 0x16dc38280db1296 0x25bc1168105014e) (w 0xc74499833501c6 0x1dc04d404f99f2 0xa6c06c82870876 0x16742d1804f02c2))) (q (q (w 0x2184042803311e6 0xce005802b00fe 0x13e005815f0e29 0x18cc02acaa702b1) (w 0x13c08880910c4e 0xf8203bc0d9028e 0x52c0c088db038e 0xe8c0a2836d025a)) (q (w 0x1ac0af8009009e 0x15203fc00b01b2 0x189c319810d0b9a 0x1fc0a68b6c80ab) (w 0x7bc098815f009e 0x364035807700f2 0x71c09940779662 0x19cc0c08023048a)))) (q (q (q (w 0xe8c1b685cd0d2a 0x3d40af8009009e 0x2c03580cb011a 0x32c02a8076809f) (w 0x3644ad8b31009e 0x9f40e38204809f 0xe8c1b685cd0266 0x3b409a815f0012)) (q (w 0x8d407f8055009e 0x3644ad806b1662 0x33426284590d2e 0x2c26788910196) (w 0x1a543108c5a80ef 0x57c1d1836d0b9a 0x32c02a804f01da 0x256c59880d900d6))) (q (q (w 0x3624055404f8016 0x17342e7812b002a 0x1e4316810d1496 0x2b2409880f5024a) (w 0x13ec4ad8b31009e 0x224406680cb00ee 0x116434b84c5099e 0x106c5a5833880ab)) (q (w 0x224449682f713ce 0x141418e8167122e 0x3640c987a912f2 0x21a4042888500aa) (w 0xe8c27b836c80ef 0x1ac564815f009e 0x256c59880b301b2 0x25c4011404f8016)))))))) (q (q (q (q (q (q (q (w 0x49403c81810516 0x32c027813101ea 0x25e427d80770166 0x116402a80d900d6) (w 0x16a2011c69710d2 0x2d4c3b2869f1446 0xbfc17b89e70836 0xc7448b8663125a)) (q (w 0x3a4011404f92f2 0x2c015803310d2 0x214440d80708047 0x8e00580230056) (w 0x272015c1c90429 0x2c074403381de 0xc842cc88fc80ab 0x2a43278bb680e3))) (q (q (w 0x1fe0118077824e 0x189408183b1023d 0x129c03d80a90cbe 0x21a046c065024e) (w 0xa1c21d841117ae 0x13c3ce808782d6 0xbfc087807100d6 0x24b428282f305ee)) (q (w 0x20fc26789171136 0x2a4002831d011a 0x19442b881b024e 0x8c32b805710a6) (w 0x2142027c07f0016 0x13e027802300ee 0x196005805781d2 0x1c63cf829b17b1)))) (q (q (q (w 0xca401986e1006d 0xbc5bf8d4b0752 0x36405484a10876 0x19418e807102d6) (w 0x2142011c04f0046 0x8e005802300ae 0x5f409a801b01d5 0xde1e680228037)) (q (w 0x3241f68421002d 0x3ac08f80d704fa 0x1894313800b00f6 0x49c05484a713de) (w 0x35c0d640178cfa 0x21d41738876809f 0x1acc43440578016 0xdc4358023035e))) (q (q (w 0x344681804480cb 0x116084831d1466 0x2c011803710c2 0x36ac028402380ca) (w 0x21da01bc1090a92 0x14600580230d6e 0x249a032c7e10045 0x7f40048b8b06f6)) (q (w 0x127c0b680d91862 0x1c60058b63086e 0x214c03280230362 0x2f419c40658016) (w 0x8c298896f04a6 0x33dc5a48403063a 0xa4c593407f8cc6 0x30cc28482530afa))))) (q (q (q (q (w 0x7b467b8ab705a6 0x198c18e81091692 0xc2028c05100ca 0x294011406580f6) (w 0x199c0e18290811b 0x110c012854701ce 0x227c00781370eea 0x100c011853100fe)) (q (w 0x21453285af1136 0x1445428663156e 0xbdc593400f863a 0x2adc00683b50e9a) (w 0x29942d7889f00fe 0xc7402880230a62 0x1c2006c663010a 0x1adc01140258a36))) (q (q (w 0x20fa038c08d10ba 0x3e011800f00ca 0x20fc05a84a301a5 0x16742d18855001a) (w 0x1c40288023001e 0x1ae442d400d811a 0x36011808d001a 0x7b42be8c4d0125)) (q (w 0x42418e8c9d05a6 0x114006400f88f6 0x3e006800f00a2 0x34416985e114c9) (w 0x41c006404590fe 0x11618e8109008a 0x8c29886b70041 0x36006800f008a)))) (q (q (q (w 0x3e005804f00b1 0x3601186b90019 0x8636386ed0141 0x1e8413a885900bd) (w 0x37c41580b70892 0x20846d580690b6a 0x2eec5e983e90242 0x21e4001845902ce)) (q (w 0x2c02488710212 0x1ac44304023801a 0x3400588790046 0x21d443c801d00ae) (w 0x8e006800b010a 0x504006802902a1 0x20b410f4029801a 0xa5422487ab0c2a))) (q (q (w 0x20ac24380df0096 0x340b3889508b2 0x4240b38dab17a6 0x85c5bc8b1b01c6) (w 0x3ec036854702ce 0x116084859d1396 0x225402286b1035d 0x214014800d00da)) (q (w 0x340ee40298046 0x13e407086c0808b 0x11438184c7078a 0x1f45bc835f1636) (w 0x151c042806f02ce 0x3444680230b3a 0x225401a81790d6e 0xa600680290006)))))) (q (q (q (q (q (w 0x126045827b00c5 0x3401482b71121 0x1bf44ff879c8053 0x20ac0d280450096) (w 0x2de4006805b10be 0x16742a381671636 0x133c00f83c4808b 0xd200fc1670b3a)) (q (w 0x59c410801f008a 0x8c0d28029010a 0x34020401f801a 0x10401280b88083) (w 0x7e006801f02ba 0x216c3e280c901e1 0x3052012c00d1126 0x28dc0b240418636))) (q (q (w 0x1c1426784f9018a 0x59c4108041137e 0x3640c987a913fe 0xd442d8885010a) (w 0x8c014801f004a 0x1241364025801a 0x94358806e8083 0x7e006801f1126)) (q (w 0x132401f80a311f9 0x14ec5de8848804b 0x2de458d8859004a 0x5a42ce85471042) (w 0x1b4401f8b4c804b 0x32fc01280750dae 0x36ac06f82950892 0x2c6c5e98b790242)))) (q (q (q (w 0x424094854702ce 0x1a92012c59d1396 0x36ac58080210e46 0x20844398b790242) (w 0x12c3cf829b13fe 0xc443688651056 0x94094807b0212 0xd4006859d010a)) (q (w 0x8c014859d0252 0x243a010c00d003e 0x216447e40258882 0xc618d816705fe) (w 0x17a01fc50112f9 0xfc18d80310332 0x18a01fc1091322 0x5ac04b808b01aa))) (q (q (w 0x20ac01f87a917be 0x21a40b38bbb1042 0xa401180850d62 0x7c0108893110a) (w 0x2a6c65b403f801a 0x2eec4c88031004a 0x83407080e71042 0x133c4bc850102ce)) (q (w 0x25c02040258882 0x2f7c0b580130246 0x37427d80250f52 0x214267820d12f2) (w 0xd42208893110a 0x8c014801f007e 0x296200fc00d0042 0x8400f8869001a))))) (q (q (q (q (w 0x5427b8a4a803f 0x98c2cb80670c52 0x364004806b0396 0x19541c080cb12b6) (w 0x3442f86910166 0x86006801f1106 0xd7407f80270029 0x440d9808f05a2)) (q (w 0x18c43198bfb0b2e 0x256c07a80790516 0x195404083810196 0x220c01081310166) (w 0x46006885f003e 0x220c07986910ea5 0x86006885f003e 0x13ec06c803d16d9))) (q (q (w 0xe04037816716ca 0x220c348800d039e 0x8401a885f003e 0xa7c5094023801a) (w 0x2ad420b83f90746 0xe04037816716ca 0x220c4468081039e 0x8c006885f003e)) (q (w 0x22540108035113e 0x2c00688790022 0x13401c4011810a 0x37a010c00d08b2) (w 0x1a42da8181015e 0x59c5e981211b56 0x1ec032812510da 0x42405a80210002)))) (q (q (q (w 0x27fc4df4023801a 0x840118034804f 0x4600680850022 0x304c64880c901f1) (w 0x72406780ac8043 0x264228802103de 0x2c5a011c2d500f6 0x49402181810486)) (q (w 0x2409883611362 0x2d416a802300d6 0x82004c00b00f6 0x3f4228802d03e2) (w 0x3405a801b05aa 0x2641586ab0012 0x3400f81010006 0x9c3d1401b8022))) (q (q (w 0x36ac02585b5000e 0x59c090882107d2 0x24c43d80471056 0x1e0018109003a) (w 0x13ec64782030909 0x2140038109040e 0x1e008801b003e 0xcc02e81ef00f1)) (q (w 0x30bc30d8631019e 0x1794245802b05aa 0x224c42d801f10fe 0x21fa008c00d000e) (w 0x1c449801f0012 0xc544c84009801a 0x5400983030f52 0x181c2e88ac706fa))))))) (q (q (q (q (q (w 0x19444428ab5082e 0x83406e85310956 0x59c220847b0076 0x224c43f85e506a6) (w 0x18c0c0800d0016 0x19442f280bb140e 0x133c4bc84fb1126 0x241a9847b0076)) (q (w 0x1c43f80850022 0x1c172800d003e 0x344e78007801a 0x1c42780170013) (w 0x4600386af001a 0x2600386af0011 0x943d68083010d 0x1164042807710be))) (q (q (w 0x21e444680090022 0x2c00380051106 0x2600386af001a 0x24357800d1435) (w 0x2640074007800e 0x5ac04a8089005e 0x45a004c0f70876 0xbc39f81130276)) (q (w 0x9744928061002a 0x4940aa816b0876 0x26fa007c0b500f6 0x20841f480371502) (w 0x1c074810902ce 0x1b444a80118016 0x1c00680e9111a 0x341c3d640138016)))) (q (q (q (w 0x10841d3800f00d2 0x6ec6c6801506de 0x220c12e89250b3e 0x4c4498005094e) (w 0x443c80b500f6 0x2c006800701d2 0x4032886c8003 0x446844001801a)) (q (w 0x32fc1b781b30376 0xa542248c71017e 0x2f4c6a88dab01be 0x1c074810902ce) (w 0x3a403680850016 0x16000800b000e 0x1e7a007cd49000d 0x195c0ea800f0012))) (q (q (w 0x1c00e88510212 0x400280b500f6 0x2602a8006800b 0x4843d480690129) (w 0x2cc400381091b0e 0x2435781671056 0x21a2004c0050002 0x400280090d5e)) (q (w 0x140b98000800b 0x449780348003 0x11ec0744001801a 0x34074806e800b) (w 0x2004c0070016 0x4a4004400f88b2 0x444988790b46 0x2940058007001a))))) (q (q (w 0x21e42d181290172 0x1c000800d1126 0x5e2008c00f0016 0x20cc442800900e6) (w 0x4008800310d2 0x44358800f000e 0x2c00280068007 0x16001800d1436)) (q (w 0x1600286af0005 0xc41d80530031 0x1c006800510be 0x1abc006886d0002) (w 0x1ae400140018006 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h15 h27 h28 h32 h44 h58 h59 h64 h76 h78 h79 h91 h100 h116 h120 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have good : Claims4 f s2752633 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4037,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1038 u116 116),(R u37 Z1971 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u100 Z183 100),Z4152,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1220,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3167⟩,⟨(R u27 (R u12 Z515 12) 27),Z1518,Z2387,Z3521⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1799 100),(R (R Z2616 u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4086,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2935 121)⟩,⟨(R u79 Z344 79),Z1305,(R u100 Z2257 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u27 Z1566 27),Z2420,Z3637⟩,⟨Z924,(R u100 Z1866 100),Z2656,Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),(R u57 Z2067 57),(R u121 Z2978 121)⟩,⟨(R u1 Z411 1),Z1338,(R u101 Z2317 101),Z3319⟩,⟨(R u78 Z720 78),(R u37 (R u1 Z1672 1) 37),(R u128 Z2475 128),Z3691⟩,⟨(R u27 Z954 27),(R u101 Z1890 101),Z2771,Z3996⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4133,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),Z2135,Z3105⟩,⟨(R u12 Z463 12),(R u21 Z1456 21),(R u78 Z2362 78),Z3412⟩,⟨Z777,(R u100 Z1753 100),(R (R Z2566 u58 58) u178 178),Z3756⟩,⟨Z1001,(R u101 Z1932 101),(R Z2829 u56 56),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4042,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1044 21),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨(R u78 Z284 78),Z4158,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1229 u96 96),Z2197,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u12 Z522 12) 27),(R u78 Z1536 78),Z2399,Z3545⟩,⟨Z896,Z1809,(R (R Z2620 u59 59) u179 179),Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4090,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u120 Z2047 120),(R u121 Z2939 121)⟩,⟨Z372,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2266 100),(R u128 Z3291 128)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1601 u91 91) u96 96),(R u79 Z2426 79),Z3644⟩,⟨Z929,(R (R u100 Z1870 100) u116 116),(R (R Z2672 u36 36) u56 56),Z3915⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4119,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),(R u57 Z2080 57),(R u121 Z2982 121)⟩,⟨(R u1 Z420 1),(R u27 Z1355 27),Z2332,Z3325⟩,⟨(R u79 Z751 79),(R u101 (R u65 Z1698 65) 101),Z2511,Z3697⟩,⟨Z969,(R u101 Z1896 101),(R u120 Z2791 120),Z4000⟩⟩,⟨⟨⟨Z141,Z4138,Z141,Z141⟩,Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨(R u12 Z475 12),(R Z1470 u157 157),(R u78 Z2368 78),Z3447⟩,⟨(R u32 Z797 32),Z1757,(R Z2589 u116 116),Z3794⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1937 101),(R u120 Z2839 120),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1052 21),(R u101 Z1997 101),(R u57 Z2927 57)⟩,⟨⟨(R u78 Z291 78),Z4165,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u57 Z1245 57),Z2219,(R u128 Z3188 128)⟩,⟨(R u79 Z556 79),(R u78 Z1546 78),(R Z2408 u15 15),Z3599⟩,⟨Z901,(R u100 Z1846 100),(R Z2641 u116 116),Z3899⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u120 Z2051 120),(R u121 Z2943 121)⟩,⟨(R Z379 u136 136),Z1325,(R u37 Z2281 37),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u78 Z651 78),(R u32 Z1620 32),Z2435,Z3661⟩,⟨Z934,(R u37 Z1876 37),(R u37 (R u21 Z2719 21) 37),Z3982⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4124,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),(R u121 Z2100 121),(R u121 Z3036 121)⟩,⟨(R u65 Z437 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2343,Z3353⟩,⟨(R u79 Z762 79),Z1729,Z2547,Z3746⟩,⟨(R Z986 u91 91),Z1905,(R u120 Z2795 120),Z4004⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4142,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u32 Z1193 32),Z2165,(R u121 Z3137 121)⟩,⟨(R u78 Z492 78),Z1496,Z2372,Z3495⟩,⟨(R u78 Z818 78),Z1782,(R Z2593 u116 116),Z3811⟩,⟨Z1018,(R u101 Z1941 101),Z2849,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),Z2020,(R u121 Z2931 121)⟩,⟨Z332,(R u121 Z1271 121),Z2250,Z3227⟩,⟨(R u12 Z570 12),(R u32 Z1557 32),Z2414,Z3613⟩,⟨Z908,(R u100 Z1857 100),(R Z2645 u116 116),Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),(R u100 Z2055 100),(R u121 Z2974 121)⟩,⟨Z404,Z1334,(R Z2299 u173 173),(R u128 (R u120 Z3307 120) 128)⟩,⟨(R u78 Z708 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u27 Z944 27),(R u37 Z1882 37),(R u101 (R u85 Z2745 85) 101),Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1154 u151 151),Z2117,(R u128 Z3085 128)⟩,⟨(R u65 Z449 65),(R (R (R Z1443 u76 76) u91 91) u96 96),Z2356,Z3375⟩,⟨(R u79 Z773 79),(R u100 Z1749 100),Z2560,Z3752⟩,⟨Z992,(R u37 Z1910 37),Z2806,Z4011⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4147,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1205 u56 56),Z2169,(R u121 Z3150 121)⟩,⟨(R u78 Z504 78),Z1507,Z2376,Z3505⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1788 u36 36),Z2606,Z3818⟩,⟨Z1027,(R u37 Z1960 37),(R u128 (R u120 Z2887 120) 128),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4039,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1039 u116 116),(R u37 Z1972 37),(R u120 Z2901 120)⟩,⟨⟨(R u100 Z186 100),Z4153,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u120 Z1221 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3168⟩,⟨(R u12 Z516 12),(R Z1525 u14 14),Z2388,Z3522⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1800 100),(R Z2617 u179 179),Z3825⟩⟩,⟨⟨⟨Z35,Z4087,Z35,Z35⟩,(R u85 Z1069 85),(R u100 Z2044 100),(R u121 Z2936 121)⟩,⟨(R u79 Z346 79),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2260 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u27 Z1571 27),(R u79 Z2421 79),Z3639⟩,⟨Z925,(R (R u100 Z1867 100) u116 116),Z2662,Z3911⟩⟩,⟨⟨⟨Z87,Z4116,Z87,Z87⟩,(R u85 Z1112 85),(R u57 Z2070 57),(R u121 Z2979 121)⟩,⟨(R u1 Z414 1),Z1339,Z2325,Z3321⟩,⟨(R u78 Z721 78),(R u37 (R u1 Z1677 1) 37),Z2483,Z3692⟩,⟨(R u27 Z956 27),(R u101 Z1891 101),(R Z2776 u56 56),Z3997⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4134,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨Z469,(R u21 Z1458 21),(R u78 Z2365 78),Z3413⟩,⟨(R u32 (R u12 Z794 12) 32),(R u100 Z1754 100),(R (R Z2567 u58 58) u178 178),Z3757⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1933 101),(R Z2830 u56 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4043,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1046 21),(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z287 78),Z4159,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1235,Z2198,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z528 27),(R u78 Z1543 78),(R Z2404 u15 15),Z3546⟩,⟨Z897,Z1811,Z2632,Z3870⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4091,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1077 21),(R u100 Z2048 100),(R u121 Z2940 121)⟩,⟨(R Z374 u136 136),Z1316,(R Z2272 u76 76),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u32 Z1608 32),(R u79 Z2427 79),Z3645⟩,⟨Z930,(R u37 Z1873 37),Z2700,Z3916⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4121,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1131 21),Z2086,(R u121 Z3026 121)⟩,⟨(R u1 Z421 1),(R u27 Z1358 27),Z2335,Z3327⟩,⟨(R u79 Z752 79),(R u101 (R u65 Z1703 65) 101),(R u121 Z2516 121),Z3703⟩,⟨Z972,(R u101 Z1898 101),(R u120 Z2792 120),Z4001⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4139,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u32 Z1187 32),Z2148,(R u57 Z3118 57)⟩,⟨Z479,(R u85 Z1487 85),Z2369,Z3449⟩,⟨(R u79 (R u78 Z805 78) 79),Z1758,(R Z2590 u116 116),Z3795⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1938 101),(R u120 Z2840 120),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1057 21),(R u101 Z1998 101),(R u57 Z2928 57)⟩,⟨⟨(R Z296 u69 69),Z4166,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1248 27) 57),Z2220,(R u128 Z3200 128)⟩,⟨(R (R Z562 u76 76) u91 91),(R Z1548 u96 96),Z2409,Z3602⟩,⟨Z903,(R u100 Z1848 100),(R Z2642 u116 116),Z3900⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4097,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),Z2052,(R u121 Z2944 121)⟩,⟨Z401,Z1328,(R u37 Z2284 37),(R u128 (R u120 Z3301 120) 128)⟩,⟨(R u79 Z657 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2437,Z3663⟩,⟨Z936,(R u37 Z1878 37),(R u37 (R u21 Z2720 21) 37),Z3983⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨(R u65 Z440 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2346,Z3355⟩,⟨(R u79 Z763 79),Z1732,Z2548,Z3747⟩,⟨(R Z988 u91 91),(R u37 Z1906 37),Z2796,Z4006⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4143,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1194,Z2166,(R u121 Z3138 121)⟩,⟨Z495,Z1500,(R u78 Z2373 78),Z3496⟩,⟨Z830,Z1783,Z2594,Z3813⟩,⟨Z1020,Z1957,Z2850,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4083,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),Z2026,(R u121 Z2932 121)⟩,⟨(R u79 Z334 79),(R u121 Z1280 121),(R u100 Z2251 100),Z3231⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u32 (R u27 Z1558 27) 32),(R u79 Z2415 79),Z3632⟩,⟨Z920,(R u100 Z1859 100),Z2646,Z3907⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4101,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u120 (R u100 Z2056 100) 120),(R u121 Z2975 121)⟩,⟨Z405,Z1335,(R u101 Z2304 101),(R u128 (R Z3313 u96 96) 128)⟩,⟨(R u78 Z717 78),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u27 Z945 27),(R u37 Z1885 37),(R u101 (R u85 Z2746 85) 101),Z3991⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4130,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),Z2122,(R u128 Z3091 128)⟩,⟨Z455,(R (R (R Z1445 u76 76) u91 91) u96 96),Z2358,Z3384⟩,⟨(R u79 Z774 79),(R u100 Z1750 100),(R (R Z2562 u58 58) u178 178),Z3753⟩,⟨Z993,(R u37 Z1911 37),Z2823,Z4012⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4148,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1214,Z2170,Z3155⟩,⟨Z505,(R u32 Z1511 32),Z2382,Z3506⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1796 100),Z2610,Z3820⟩,⟨Z1029,(R u37 Z1961 37),(R u128 (R u120 Z2893 120) 128),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4040,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1040 u116 116),(R u37 Z1974 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R Z188 u76 76),Z4156,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u120 Z1224 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3178⟩,⟨(R u27 (R u12 Z520 12) 27),(R u78 Z1532 78),Z2390,Z3524⟩,⟨Z883,(R u100 Z1801 100),(R (R Z2618 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4088,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R u120 Z2045 120),(R u121 Z2937 121)⟩,⟨(R Z349 u69 69),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2261,(R u128 Z3239 128)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u79 Z1595 79),(R u79 Z2424 79),Z3641⟩,⟨Z926,(R (R u100 Z1868 100) u116 116),(R (R Z2670 u36 36) u56 56),Z3912⟩⟩,⟨⟨⟨Z88,Z4117,Z88,Z88⟩,Z1128,(R u57 Z2074 57),(R u121 Z2980 121)⟩,⟨(R u1 Z415 1),Z1340,Z2329,Z3322⟩,⟨(R u78 Z722 78),(R u37 (R u1 Z1678 1) 37),Z2488,Z3694⟩,⟨Z959,(R u101 Z1892 101),(R Z2777 u56 56),Z3998⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4135,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u12 Z473 12),(R u21 Z1461 21),Z2366,Z3417⟩,⟨(R u12 Z795 12),Z1755,Z2577,Z3773⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1934 101),(R u120 Z2837 120),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4044,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1048 21),(R u101 Z1995 101),(R u57 Z2925 57)⟩,⟨⟨(R u78 Z288 78),Z4160,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 (R u27 Z1239 27) 57),Z2217,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u27 Z532 27),Z1544,(R Z2406 u15 15),Z3550⟩,⟨Z898,Z1817,Z2636,Z3872⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1078 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z2941 121)⟩,⟨(R Z375 u136 136),Z1317,Z2276,(R u128 Z3293 128)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u32 Z1609 32),(R u79 Z2428 79),Z3649⟩,⟨Z932,(R u37 Z1874 37),(R u37 (R u21 Z2710 21) 37),Z3917⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4122,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1133 21),(R u121 Z2093 121),(R u121 Z3027 121)⟩,⟨(R Z429 u137 137),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2340,Z3328⟩,⟨(R u79 Z754 79),(R u101 (R u65 Z1704 65) 101),Z2537,Z3706⟩,⟨Z981,(R u101 Z1901 101),(R u120 Z2793 120),Z4002⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4140,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1188,Z2161,Z3129⟩,⟨(R Z484 u14 14),(R u85 Z1490 85),(R u78 Z2370 78),Z3488⟩,⟨(R u79 (R u78 Z807 78) 79),Z1763,(R Z2591 u116 116),Z3800⟩,⟨Z1016,(R u101 Z1939 101),(R u120 Z2841 120),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4049,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2009,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4167,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u57 (R u27 Z1251 27) 57),Z2221,Z3209⟩,⟨(R u12 Z566 12),Z1553,(R u79 Z2412 79),Z3603⟩,⟨Z904,(R u100 Z1853 100),(R Z2643 u116 116),Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4098,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1084 21),(R u120 Z2053 120),(R u121 Z2945 121)⟩,⟨Z402,Z1331,(R u37 Z2287 37),(R u128 Z3302 128)⟩,⟨(R u78 Z698 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2439,Z3665⟩,⟨(R u27 Z941 27),(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101),Z3984⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨(R u65 Z443 65),Z1435,(R Z2351 u14 14),Z3357⟩,⟨(R u79 Z765 79),(R Z1734 u36 36),Z2551,Z3749⟩,⟨Z989,(R u37 Z1907 37),Z2797,Z4007⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4145,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u32 Z1196 32),Z2167,(R u121 Z3143 121)⟩,⟨(R u78 Z502 78),(R u32 Z1501 32),(R u78 Z2374 78),Z3500⟩,⟨(R u21 (R u1 Z836 1) 21),Z1785,Z2600,Z3816⟩,⟨Z1023,Z1958,Z2852,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2933 121)⟩,⟨(R u79 Z335 79),(R Z1282 u91 91),Z2252,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u32 (R u27 Z1560 27) 32),(R u79 Z2417 79),Z3633⟩,⟨Z922,(R u100 Z1862 100),Z2649,Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4102,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1108 85),(R u120 Z2057 120),(R u121 Z2976 121)⟩,⟨Z406,Z1336,(R u101 Z2310 101),Z3317⟩,⟨(R u78 Z718 78),Z1659,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3689⟩,⟨Z946,(R u37 (R Z1888 u5 5) 37),Z2753,Z3992⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4131,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),Z2124,(R u128 Z3097 128)⟩,⟨Z459,(R u21 Z1449 21),(R u78 Z2359 78),Z3385⟩,⟨(R u79 Z775 79),(R u100 Z1751 100),(R (R Z2563 u58 58) u178 178),Z3754⟩,⟨Z995,(R u37 Z1913 37),Z2824,Z4013⟩⟩,⟨⟨⟨Z179,Z4149,Z179,Z179⟩,(R u120 Z1215 120),Z2188,Z3158⟩,⟨(R Z509 u76 76),(R u32 Z1513 32),Z2383,Z3517⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1797 100),Z2613,Z3821⟩,⟨Z1032,(R u37 Z1969 37),(R u128 (R u120 Z2894 120) 128),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4041,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1041 u116 116),(R Z1983 u167 167),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4157,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u120 Z1227 120),(R (R Z2196 u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z521 12),Z1533,Z2394,Z3525⟩,⟨Z894,Z1808,(R (R Z2619 u59 59) u179 179),Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4089,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2046,(R u121 Z2938 121)⟩,⟨Z353,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2263 100),Z3263⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1599 79),Z2425,Z3642⟩,⟨Z927,(R (R u100 Z1869 100) u116 116),(R Z2671 u36 36),Z3913⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4118,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1129,(R u57 Z2076 57),(R u121 Z2981 121)⟩,⟨(R u1 Z417 1),(R u27 Z1353 27),Z2330,Z3323⟩,⟨(R u78 Z723 78),(R u101 (R u65 Z1692 65) 101),(R u57 Z2490 57),Z3696⟩,⟨Z968,(R u101 Z1894 101),(R u120 Z2790 120),Z3999⟩⟩,⟨⟨⟨Z139,Z4136,Z139,Z139⟩,Z1180,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R u12 Z474 12),(R u21 Z1462 21),Z2367,Z3418⟩,⟨(R u32 (R u12 Z796 12) 32),Z1756,(R Z2588 u116 116),Z3774⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1936 101),(R u120 Z2838 120),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4045,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R u101 Z1996 101),(R u57 Z2926 57)⟩,⟨⟨(R u78 Z290 78),Z4161,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u57 Z1242 57),Z2218,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),(R u78 Z1545 78),(R Z2407 u15 15),Z3598⟩,⟨Z899,(R u100 Z1845 100),Z2640,Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4093,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1080 21),(R u100 Z2050 100),(R u121 Z2942 121)⟩,⟨(R Z378 u136 136),Z1322,(R u37 Z2278 37),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u32 Z1614 32),Z2429,Z3651⟩,⟨Z933,(R u37 Z1875 37),(R u37 (R u21 Z2716 21) 37),Z3981⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4123,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1140 21),(R u121 Z2096 121),(R u121 Z3028 121)⟩,⟨(R u65 Z434 65),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2341,Z3351⟩,⟨(R u79 Z755 79),Z1712,Z2541,Z3742⟩,⟨(R Z983 u91 91),(R u101 (R Z1904 u69 69) 101),(R u120 Z2794 120),Z4003⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4141,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u32 Z1190 32),Z2164,(R u121 Z3132 121)⟩,⟨(R u78 Z491 78),(R u85 Z1493 85),(R u78 Z2371 78),Z3491⟩,⟨(R u79 Z812 79),Z1765,Z2592,Z3810⟩,⟨Z1017,(R u101 Z1940 101),(R u120 Z2842 120),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),Z2011,(R u121 Z2930 121)⟩,⟨(R u79 Z331 79),(R u121 Z1268 121),Z2222,Z3211⟩,⟨(R u12 Z567 12),(R u32 (R u27 Z1554 27) 32),Z2413,Z3604⟩,⟨Z906,(R u100 Z1855 100),(R Z2644 u116 116),Z3904⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u120 (R u100 Z2054 100) 120),(R u121 Z2973 121)⟩,⟨Z403,Z1332,(R u37 Z2290 37),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R u78 Z707 78),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2444,Z3666⟩,⟨Z943,(R u37 Z1880 37),(R u101 (R u85 Z2742 85) 101),Z3989⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4127,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1144 21),(R u121 Z2109 121),Z3052⟩,⟨(R u65 Z446 65),(R (R (R Z1441 u76 76) u91 91) u96 96),(R Z2354 u14 14),Z3359⟩,⟨(R u79 Z772 79),(R Z1735 u36 36),Z2553,Z3750⟩,⟨Z990,(R u37 Z1908 37),Z2804,Z4008⟩⟩,⟨⟨⟨Z173,Z4146,Z173,Z173⟩,(R u32 Z1199 32),Z2168,(R u121 Z3144 121)⟩,⟨(R u78 Z503 78),(R u32 Z1504 32),(R u78 Z2375 78),Z3501⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1787 u36 36),Z2604,Z3817⟩,⟨Z1026,(R u37 Z1959 37),Z2858,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4085,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u100 Z2042 100),(R u121 Z2934 121)⟩,⟨(R u79 Z343 79),Z1288,(R u100 Z2254 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u32 Z1562 32),(R u79 Z2418 79),Z3635⟩,⟨Z923,(R (R u100 Z1865 100) u116 116),Z2651,Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1109 85),Z2064,(R u121 Z2977 121)⟩,⟨(R u1 Z408 1),Z1337,(R u101 Z2311 101),Z3318⟩,⟨(R u78 Z719 78),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u27 Z953 27),(R u101 Z1889 101),Z2770,Z3995⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4132,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),Z2126,(R Z3102 u116 116)⟩,⟨(R u12 Z462 12),(R u21 Z1452 21),Z2361,Z3390⟩,⟨(R u79 Z776 79),(R u100 Z1752 100),(R (R Z2565 u58 58) u178 178),Z3755⟩,⟨Z999,(R u37 Z1914 37),Z2826,Z4014⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4151,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u120 Z1218 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3166⟩,⟨Z512,(R u32 Z1515 32),Z2385,Z3519⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1798 100),(R (R Z2615 u59 59) u179 179),Z3823⟩,⟨(R Z1037 u116 116),(R u37 Z1970 37),(R u128 (R u120 Z2899 120) 128),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
