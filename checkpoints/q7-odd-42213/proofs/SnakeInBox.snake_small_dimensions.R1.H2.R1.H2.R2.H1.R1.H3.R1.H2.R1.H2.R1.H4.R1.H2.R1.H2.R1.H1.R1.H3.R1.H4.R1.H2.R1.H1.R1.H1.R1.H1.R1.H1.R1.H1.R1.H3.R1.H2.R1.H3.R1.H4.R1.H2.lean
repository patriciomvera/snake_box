import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s2693871 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 43985163288584) (lf 3277077) (lf 141838207991812)) (node (lf 29138736029715) (lf 1761367) (lf 138549740404776) (lf 29138736029715)) (node (lf 125906229502117) (lf 827428) (lf 125906229502117) (lf 125906229502117)) (node (lf 12148170899) (lf 2023651) (lf 12148170899) (lf 12148170899))) (node (node (lf 1543626759) (lf 16040730831) (lf 3326271) (lf 1543626759)) (node (lf 30238247673875) (lf 136904298930391) (lf 1490998) (lf 30238247673875)) (node (lf 819750800968704134) (lf 9076870068535266394310) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1499317) (lf 16980549813) (lf 1499317) (lf 1499317))) (node (node (lf 22541666230281) (lf 132505178579089) (lf 92368640737296) (lf 22541666230281)) (node (lf 7896026202252887867526) (lf 123709890978005) (lf 131955757547606) (lf 7896026202252887867526)) (node (lf 11611185293) (lf 139104396091621) (lf 11611185293) (lf 11611185293)) (node (lf 16980091067) (lf 2072701) (lf 16980091067) (lf 16980091067))) (node (node (lf 13892968591) (lf 1744981) (lf 123155503644696) (lf 13892968591)) (node (lf 120958896783500) (lf 794711) (lf 138553901154406) (lf 120958896783500)) (node (lf 132503030849705) (lf 925744) (lf 132503030849705) (lf 132503030849705)) (node (lf 125908377247941) (lf 17249050865) (lf 125908377247941) (lf 125908377247941)))) (node (node (node (lf 9798992004) (lf 1695949) (lf 3178789) (lf 9798992004)) (node (lf 46730922074117) (lf 119311441649815) (lf 123157382692916) (lf 46730922074117)) (node (lf 1368103) (lf 130307497435301) (lf 1368103) (lf 1368103)) (node (lf 33538661720085) (lf 2056403) (lf 33538661720085) (lf 33538661720085))) (node (node (lf 11208302727) (lf 16040714383) (lf 3195229) (lf 11208302727)) (node (lf 47832447000599) (lf 1008925627905638552) (lf 117661971955796) (lf 47832447000599)) (node (lf 22542538801160) (lf 9076870068535266164902) (lf 22542538801160) (lf 22542538801160)) (node (lf 1482921) (lf 16712130791) (lf 1482921) (lf 1482921))) (node (node (lf 92918464454789) (lf 1080987069898653840) (lf 117657408552976) (lf 92918464454789)) (node (lf 13745371906056) (lf 14832853205) (lf 126458870415456) (lf 13745371906056)) (node (lf 11879702695) (lf 139104127590605) (lf 11879702695) (lf 11879702695)) (node (lf 1548461) (lf 139105067180253) (lf 1548461) (lf 1548461))) (node (node (lf 936845489248256140) (lf 46734747664404) (lf 131951596797976) (lf 936845489248256140)) (node (lf 1228942) (lf 6510321697) (lf 136355548954736) (lf 1228942)) (node (lf 132503030833321) (lf 132507057856721) (lf 132503030833321) (lf 132503030833321)) (node (lf 1630279) (lf 17249018081) (lf 1630279) (lf 1630279)))) (node (node (node (lf 13221568645) (lf 14027432133) (lf 3211559) (lf 13221568645)) (node (lf 14295408787) (lf 972895731106496662) (lf 131953475846196) (lf 14295408787)) (node (lf 1324114368224616454) (lf 9003074083391570215076) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 32988905898004) (lf 1728691) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 11208417415) (lf 6510223377) (lf 3277151) (lf 11208417415)) (node (lf 14429659287) (lf 16846135515) (lf 1736788) (lf 14429659287)) (node (lf 11879653543) (lf 128108608659625) (lf 11879653543) (lf 11879653543)) (node (lf 2039977) (lf 16577650871) (lf 2039977) (lf 2039977))) (node (node (lf 11611021453) (lf 5839151123) (lf 1179664) (lf 11611021453)) (node (lf 2310171) (lf 15101305045) (lf 138553498501216) (lf 2310171)) (node (lf 16040452263) (lf 1135037413527748780) (lf 16040452263) (lf 16040452263)) (node (lf 16980091053) (lf 9445872513900345000124) (lf 16980091053) (lf 16980091053))) (node (node (lf 3025491222364862709779) (lf 121510599237829) (lf 100066832859176) (lf 3025491222364862709779)) (node (lf 1351717) (lf 123709823844560) (lf 1351717) (lf 1351717)) (node (lf 16174686377) (lf 9445818463007429755056) (lf 16174686377) (lf 16174686377)) (node (lf 127008023109831) (lf 3187075) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 13221666949) (lf 15906480325) (lf 3277107) (lf 13221666949)) (node (lf 12147925125) (lf 1108003719927611542) (lf 117659958689846) (lf 12147925125)) (node (lf 127004935774343) (lf 6912786470) (lf 127004935774343) (lf 127004935774343)) (node (lf 3691405335) (lf 16712114389) (lf 3691405335) (lf 3691405335))) (node (node (lf 22541666164743) (lf 123709085573265) (lf 3252619) (lf 22541666164743)) (node (lf 118209782145171) (lf 1810525) (lf 123159664394326) (lf 118209782145171)) (node (lf 12483674284) (lf 136905372803301) (lf 12483674284) (lf 12483674284)) (node (lf 16845856923) (lf 16980599003) (lf 16845856923) (lf 16845856923))) (node (node (lf 11745239183) (lf 14295916691) (lf 98966247473176) (lf 11745239183)) (node (lf 14698111123) (lf 139103053717709) (lf 138553766936676) (lf 14698111123)) (node (lf 62125695639569) (lf 131407143362735) (lf 62125695639569) (lf 62125695639569)) (node (lf 17181409456) (lf 141304224751857) (lf 17181409456) (lf 17181409456))) (node (node (lf 12013756563) (lf 9003002018649834406036) (lf 125355600674856) (lf 12013756563)) (node (lf 1315106069458231300) (lf 1153045214430691536) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 3691405331) (lf 2007267) (lf 3691405331) (lf 3691405331)) (node (lf 126457663250566) (lf 3293443) (lf 126457663250566) (lf 126457663250566))))) (node (node (node (node (lf 1106053) (lf 4698177544) (lf 3195163) (lf 1106053)) (node (lf 46730922074131) (lf 5839052823) (lf 100067638165556) (lf 46730922074131)) (node (lf 125906229436549) (lf 6778552356) (lf 125906229436549) (lf 125906229436549)) (node (lf 12550824083) (lf 2023635) (lf 12550824083) (lf 12550824083))) (node (node (lf 2617434119) (lf 14027448463) (lf 3350935) (lf 2617434119)) (node (lf 47830433718291) (lf 123709622509721) (lf 131953610063926) (lf 47830433718291)) (node (lf 1384489) (lf 9076870068535266394278) (lf 1384489) (lf 1384489)) (node (lf 1499305) (lf 16443547861) (lf 1499305) (lf 1499305))) (node (node (lf 1677860873) (lf 1080987069898670284) (lf 98965710602256) (lf 1677860873)) (node (lf 1253401) (lf 139103322218715) (lf 136353804124246) (lf 1253401)) (node (lf 15906218149) (lf 132507057823917) (lf 15906218149) (lf 15906218149)) (node (lf 16980091067) (lf 1024092) (lf 16980091067) (lf 16980091067))) (node (node (lf 927837190414786694) (lf 46734814781461) (lf 125354526933016) (lf 927837190414786694)) (node (lf 120958896734348) (lf 23488888918) (lf 1966192) (lf 120958896734348)) (node (lf 11879702673) (lf 7583957040) (lf 11879702673) (lf 11879702673)) (node (lf 125908377182341) (lf 17249050849) (lf 125908377182341) (lf 125908377182341)))) (node (node (node (lf 1409359877) (lf 1794253) (lf 3309861) (lf 1409359877)) (node (lf 46732801155093) (lf 135804250415255) (lf 125356405981236) (lf 46732801155093)) (node (lf 30239321546759) (lf 9003074085041039229124) (lf 30239321546759) (lf 30239321546759)) (node (lf 32988906012708) (lf 2056371) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 13355786375) (lf 1071971074416623758) (lf 3244381) (lf 13355786375)) (node (lf 47832446984211) (lf 1117012018962530456) (lf 123159530176596) (lf 47832446984211)) (node (lf 26391030841352) (lf 9076870067985174806694) (lf 26391030841352) (lf 26391030841352)) (node (lf 1482905) (lf 16712130775) (lf 1482905) (lf 1482905))) (node (node (lf 756688309476966532) (lf 1728595) (lf 123154966773776) (lf 756688309476966532)) (node (lf 17593863946248) (lf 16980353243) (lf 1835104) (lf 17593863946248)) (node (lf 11879702671) (lf 139104127590573) (lf 11879702671) (lf 11879702671)) (node (lf 16980091053) (lf 139105067180221) (lf 16980091053) (lf 16980091053))) (node (node (lf 936845489248256136) (lf 50583239688212) (lf 136349643374616) (lf 936845489248256136)) (node (lf 10335993998) (lf 6510223393) (lf 138554572243056) (lf 10335993998)) (node (lf 11879686289) (lf 132507057660081) (lf 11879686289) (lf 11879686289)) (node (lf 6912925767) (lf 17248952545) (lf 6912925767) (lf 6912925767)))) (node (node (node (lf 11074117765) (lf 14832771277) (lf 3227943) (lf 11074117765)) (node (lf 117110136283283) (lf 1108004270019068054) (lf 136351522422836) (lf 117110136283283)) (node (lf 1324114369164140550) (lf 1892455) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12685058213) (lf 9224480056518695862450) (lf 12685058213) (lf 12685058213))) (node (node (lf 13355901063) (lf 7583965201) (lf 3318163) (lf 13355901063)) (node (lf 118207768879239) (lf 14698569883) (lf 131955623329876) (lf 118207768879239)) (node (lf 8560081976655523119240) (lf 136905372803303) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 2039961) (lf 2039929) (lf 2039961) (lf 2039961))) (node (node (lf 13758505101) (lf 1522263958689046546) (lf 136349106503696) (lf 13758505101)) (node (lf 1269907) (lf 139103322218701) (lf 1867876) (lf 1269907)) (node (lf 16040452239) (lf 132507192058063) (lf 16040452239) (lf 16040452239)) (node (lf 2605110) (lf 9445872513899808129212) (lf 2605110) (lf 2605110))) (node (node (lf 10134659219) (lf 121510330671253) (lf 116559507521576) (lf 10134659219)) (node (lf 29139809902597) (lf 140752589652184) (lf 29139809902597) (lf 29139809902597)) (node (lf 16174686353) (lf 679987) (lf 16174686353) (lf 16174686353)) (node (lf 118211393151111) (lf 3227907) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 13221798021) (lf 13758931085) (lf 3195197) (lf 13221798021)) (node (lf 14295408773) (lf 123709622509781) (lf 123157516910646) (lf 14295408773)) (node (lf 127005875364007) (lf 128108608413863) (lf 127005875364007) (lf 127005875364007)) (node (lf 3691307031) (lf 16712114357) (lf 3691307031) (lf 3691307031))) (node (node (lf 1677795335) (lf 132505178595473) (lf 3187075) (lf 1677795335)) (node (lf 12282159239) (lf 68725987057749) (lf 125358687682646) (lf 12282159239)) (node (lf 11879686309) (lf 132506789388457) (lf 11879686309) (lf 11879686309)) (node (lf 1548349) (lf 16980598971) (lf 1548349) (lf 1548349))) (node (node (lf 13892722831) (lf 14698602707) (lf 100065759117336) (lf 13892722831)) (node (lf 14698373275) (lf 14832804045) (lf 1884262) (lf 14698373275)) (node (lf 167129056083984) (lf 131957436039342) (lf 167129056083984) (lf 167129056083984)) (node (lf 1613893) (lf 141304224751841) (lf 1613893) (lf 1613893))) (node (node (lf 14161240211) (lf 9002984002601856041108) (lf 126455112319016) (lf 14161240211)) (node (lf 1315106070263537668) (lf 15504023779) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1378131176279400466) (lf 2007251) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5436399685) (lf 3326211) (lf 5436399685) (lf 5436399685))))) (node (node (node (node (lf 1204357) (lf 5369282568) (lf 3211553) (lf 1204357)) (node (lf 46732801122323) (lf 47834259308566) (lf 116560312827956) (lf 46732801122323)) (node (lf 810742502202318980) (lf 130307766132933) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 837769598330101906) (lf 2023603) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 4765048839) (lf 16040714439) (lf 3342675) (lf 4765048839)) (node (lf 30238247673863) (lf 136904298930389) (lf 136351656640566) (lf 30238247673863)) (node (lf 22542605918217) (lf 8781695141208057757862) (lf 22542605918217) (lf 22542605918217)) (node (lf 1499289) (lf 16443547829) (lf 1499289) (lf 1499289))) (node (node (lf 2751602697) (lf 1080978823360118928) (lf 100065222246416) (lf 2751602697)) (node (lf 13745439023113) (lf 15101305051) (lf 138552827412566) (lf 13745439023113)) (node (lf 15906349229) (lf 139104396091597) (lf 15906349229) (lf 15906349229)) (node (lf 1548469) (lf 1024060) (lf 1548469) (lf 1548469))) (node (node (lf 2951623176328392572936) (lf 50583239802948) (lf 126454038577176) (lf 2951623176328392572936)) (node (lf 1261718) (lf 1843297) (lf 2031736) (lf 1261718)) (node (lf 16174686383) (lf 7583957040) (lf 16174686383) (lf 16174686383)) (node (lf 116561924366468) (lf 141303956250849) (lf 116561924366468) (lf 116561924366468)))) (node (node (node (lf 2483200005) (lf 1794255) (lf 3326245) (lf 2483200005)) (node (lf 10182981059645083369476) (lf 118211661586583) (lf 126455917625396) (lf 10182981059645083369476)) (node (lf 56628540153895) (lf 9003074085041039229092) (lf 56628540153895) (lf 56628540153895)) (node (lf 32988906012692) (lf 1859795) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 11208351879) (lf 1712209) (lf 3342685) (lf 11208351879)) (node (lf 47832446984199) (lf 1117015867454570648) (lf 125358553464916) (lf 47832446984199)) (node (lf 26391030824968) (lf 132506789404901) (lf 26391030824968) (lf 26391030824968)) (node (lf 2039989) (lf 16577781975) (lf 2039989) (lf 2039989))) (node (node (lf 17985282052) (lf 5839167571) (lf 125353990062096) (lf 17985282052)) (node (lf 17593863929864) (lf 123709890928845) (lf 131956428636256) (lf 17593863929864)) (node (lf 16040468655) (lf 1080994217999302828) (lf 16040468655) (lf 16040468655)) (node (lf 2072765) (lf 9445872513900345131228) (lf 2072765) (lf 2072765))) (node (node (lf 936845489248239752) (lf 119311307530437) (lf 138548666662936) (lf 936845489248239752)) (node (lf 53328528744465) (lf 53332488618016) (lf 138555109113976) (lf 53328528744465)) (node (lf 16174686381) (lf 9445818464107210014896) (lf 16174686381) (lf 16174686381)) (node (lf 5839052807) (lf 1157563659344281824) (lf 5839052807) (lf 5839052807)))) (node (node (node (lf 13221601413) (lf 15906513101) (lf 3309863) (lf 13221601413)) (node (lf 10268876933) (lf 9076770979996205891734) (lf 138550545711156) (lf 10268876933)) (node (lf 127005338443943) (lf 843846) (lf 127005338443943) (lf 127005338443943)) (node (lf 9002857884217955877012) (lf 16980582645) (lf 9002857884217955877012) (lf 9002857884217955877012))) (node (node (lf 13356032135) (lf 62128917192721) (lf 3342687) (lf 13356032135)) (node (lf 12282159251) (lf 16846119067) (lf 136353669906516) (lf 12282159251)) (node (lf 1433773) (lf 132506789404841) (lf 1433773) (lf 1433773)) (node (lf 1116992775226982552) (lf 16712016089) (lf 1116992775226982552) (lf 1116992775226982552))) (node (node (lf 918828891648401540) (lf 14430150867) (lf 138548129792016) (lf 918828891648401540)) (node (lf 1532059) (lf 15101305037) (lf 131956697071716) (lf 1532059)) (node (lf 1071953480082833550) (lf 132507192058031) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1548465) (lf 9335178535360133824700) (lf 1548465) (lf 1548465))) (node (node (lf 10403111059) (lf 9003002018649834406084) (lf 117659019165736) (lf 10403111059)) (node (lf 55528894308389) (lf 140752589652176) (lf 55528894308389) (lf 55528894308389)) (node (lf 1466419) (lf 671794) (lf 1466419) (lf 1466419)) (node (lf 127008023044231) (lf 3252619) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 1105927) (lf 15906480269) (lf 3309885) (lf 1105927)) (node (lf 14295670933) (lf 136903762043093) (lf 125356540198966) (lf 14295670933)) (node (lf 127005338427527) (lf 127008828350631) (lf 127005338427527) (lf 127005338427527)) (node (lf 30239925518358) (lf 16980549861) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 22541666164741) (lf 132506252353741) (lf 3219847) (lf 22541666164741)) (node (lf 14429642887) (lf 191321466445908) (lf 126458199326806) (lf 14429642887)) (node (lf 15906250925) (lf 1080992019110461608) (lf 15906250925) (lf 15906250925)) (node (lf 21206900788) (lf 16846119099) (lf 21206900788) (lf 21206900788))) (node (node (lf 11745222791) (lf 14430134419) (lf 116558433779736) (lf 11745222791)) (node (lf 103364428988556) (lf 16980353237) (lf 131956831289446) (lf 103364428988556)) (node (lf 167133284016144) (lf 1974385) (lf 167133284016144) (lf 167133284016144)) (node (lf 6778691653) (lf 17249050873) (lf 6778691653) (lf 6778691653))) (node (node (lf 7748434236364146507923) (lf 9003002017000365523092) (lf 1376296) (lf 7748434236364146507923)) (node (lf 125905692598437) (lf 1876069) (lf 125905692598437) (lf 125905692598437)) (node (lf 12282405043) (lf 2007219) (lf 12282405043) (lf 12282405043)) (node (lf 4765294601) (lf 3350935) (lf 4765294601) (lf 4765294601))))) (node (node (node (node (lf 1204359) (lf 5369266184) (lf 3293473) (lf 1204359)) (node (lf 29138736029701) (lf 119311441748167) (lf 117659824472116) (lf 29138736029701)) (node (lf 1026915284316102788) (lf 128108474179749) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1482805) (lf 2056419) (lf 1482805) (lf 1482805))) (node (node (lf 10134560903) (lf 13893165199) (lf 3178845) (lf 10134560903)) (node (lf 47830433718279) (lf 123709622493337) (lf 138550679928886) (lf 47830433718279)) (node (lf 26940786647049) (lf 9076843046387410583718) (lf 26940786647049) (lf 26940786647049)) (node (lf 2039991) (lf 16443416757) (lf 2039991) (lf 2039991))) (node (node (lf 2751668233) (lf 1080987069898670224) (lf 116557896908816) (lf 2751668233)) (node (lf 17593863946260) (lf 139103053766869) (lf 125359358771296) (lf 17593863946260)) (node (lf 15906218125) (lf 139104396091565) (lf 15906218125) (lf 15906218125)) (node (lf 16980091061) (lf 8389361724) (lf 16980091061) (lf 16980091061))) (node (node (lf 792713258540826760) (lf 50583239802900) (lf 1245208) (lf 792713258540826760)) (node (lf 1261710) (lf 6510321745) (lf 2064508) (lf 1261710)) (node (lf 11879686313) (lf 132507192107185) (lf 11879686313) (lf 11879686313)) (node (lf 125358017388676) (lf 17249018097) (lf 125358017388676) (lf 125358017388676)))) (node (node (node (lf 9463472261) (lf 14631420108) (lf 3162407) (lf 9463472261)) (node (lf 12147925139) (lf 1108004270019068102) (lf 1474612) (lf 12147925139)) (node (lf 56628540137479) (lf 9003056068993060733092) (lf 56628540137479) (lf 56628540137479)) (node (lf 29140413874196) (lf 1859763) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 13355835527) (lf 7584096337) (lf 3211615) (lf 13355835527)) (node (lf 118207768879251) (lf 1117015867454554264) (lf 126458065109076) (lf 118207768879251)) (node (lf 11342766245) (lf 136904835916005) (lf 11342766245) (lf 11342766245)) (node (lf 1384601) (lf 16577781943) (lf 1384601) (lf 1384601))) (node (node (lf 9731940485) (lf 5704933395) (lf 126453501706256) (lf 9731940485)) (node (lf 972861642219094152) (lf 139103322218709) (lf 136354475212896) (lf 972861642219094152)) (node (lf 11745419407) (lf 1135039063399170220) (lf 11745419407) (lf 11745419407)) (node (lf 16980091061) (lf 9445872513900345131196) (lf 16980091061) (lf 16980091061))) (node (node (lf 1543675923) (lf 117112149942421) (lf 98967321215016) (lf 1543675923)) (node (lf 158336117121040) (lf 1153045214430691536) (lf 158336117121040) (lf 158336117121040)) (node (lf 11879653521) (lf 9445818464106941382832) (lf 11879653521) (lf 11879653521)) (node (lf 6912794631) (lf 3162371) (lf 6912794631) (lf 6912794631)))) (node (node (node (lf 11074183301) (lf 14832738501) (lf 3260721) (lf 11074183301)) (node (lf 14295441557) (lf 1108004270018969750) (lf 116560447045686) (lf 14295441557)) (node (lf 127005875314855) (lf 843814) (lf 127005875314855) (lf 127005875314855)) (node (lf 1499191) (lf 16712114405) (lf 1499191) (lf 1499191))) (node (node (lf 7305658333200028598407) (lf 132506252353743) (lf 3285391) (lf 7305658333200028598407)) (node (lf 14429642899) (lf 1126020867820241050) (lf 138552693194836) (lf 14429642899)) (node (lf 1532079) (lf 136904835915945) (lf 1532079) (lf 1532079)) (node (lf 12550824091) (lf 9445854497302812360920) (lf 12550824091) (lf 12550824091))) (node (node (lf 9731956871) (lf 14698586323) (lf 92369177608216) (lf 9731956871)) (node (lf 1794203) (lf 16980386013) (lf 136354743648356) (lf 1794203)) (node (lf 1450033) (lf 132507191861423) (lf 1450033) (lf 1450033)) (node (lf 2105533) (lf 9445872510601273245884) (lf 2105533) (lf 2105533))) (node (node (lf 12013723795) (lf 8117540287063797563540) (lf 123156577386536) (lf 12013723795)) (node (lf 55528088969221) (lf 140752589619408) (lf 55528088969221) (lf 55528088969221)) (node (lf 3691421747) (lf 2056437) (lf 3691421747) (lf 3691421747)) (node (lf 117661570228358) (lf 3260675) (lf 117661570228358) (lf 117661570228358)))) (node (node (node (lf 2617319431) (lf 14027448519) (lf 3162431) (lf 2617319431)) (node (lf 1237015) (lf 119311441764505) (lf 126456051843126) (lf 1237015)) (node (lf 127005875298439) (lf 131407143297191) (lf 127005875298439) (lf 127005875298439)) (node (lf 1107986125593821334) (lf 16980549845) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 1677795333) (lf 123709085556881) (lf 83572547584016) (lf 1677795333)) (node (lf 14429905047) (lf 191323345518685) (lf 1753174) (lf 14429905047)) (node (lf 12684992677) (lf 1117024664621465768) (lf 12684992677) (lf 12684992677)) (node (lf 1548475) (lf 138555311210682) (lf 1548475) (lf 1548475))) (node (node (lf 13892706439) (lf 981902380739747986) (lf 117657945423896) (lf 13892706439)) (node (lf 120958896783508) (lf 16980353229) (lf 136354877866086) (lf 120958896783508)) (node (lf 11879702697) (lf 925776) (lf 11879702697) (lf 11879702697)) (node (lf 5704818693) (lf 141304224686305) (lf 5704818693) (lf 5704818693))) (node (node (lf 1220629) (lf 9003002018649834291348) (lf 136350717116456) (lf 1220629)) (node (lf 125905424130181) (lf 827460) (lf 125905424130181) (lf 125905424130181)) (node (lf 12550840499) (lf 2056439) (lf 12550840499) (lf 12550840499)) (node (lf 5369282628) (lf 3260685) (lf 5369282628) (lf 5369282628))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc0a277c2dd07a9 0x86c02a430383ba 0xf5c1bb83d289e3 0x5dc045818c87a7) (w 0x13ce04580c687af 0xc8a27ac15300c5 0x221c7c385071e 0x9e400c84f78122)) (q (w 0xdec13b44f984ea 0xe2413c427784fe 0xdee1cf83cd04ff 0xa461488383052d) (w 0x12cc25b83410959 0xf741f484d0852f 0x6cc0d7847e89f7 0x11cc153847689fb))) (q (q (w 0x14061cc83b689ff 0x13f422b81b108d5 0x100e21e840289fb 0x63a0b3c1670271) (w 0xe5424a450382ee 0xd041e945058736 0xdf41c583ce8a0f 0xe541cf84b48a13)) (q (w 0xe841cf84848a17 0x143e0e383d08a1b 0x95413c45118742 0x14561dd81388a27) (w 0x145e16e839f04f1 0xb2428cc2db041d 0xb7c1a283d28a37 0x147e1dc82b68a3b)))) (q (q (q (w 0x9a2177c2d305dd 0xdf41e6452186e6 0x48409b818486fb 0x13e2291c1b1035a) (w 0x149612a84f98a36 0x117a1dec3bd0725 0x7da293c1f105c2 0xe6429380350a4a)) (q (w 0x67404f80e88a4b 0x69c22c845b02ee 0x10fa293c109035a 0x50c1a74529808a) (w 0x149a295c30b061e 0x149414e81f7044e 0xb2c15b4525806a 0x14b606b82b68a4f))) (q (q (w 0x4e2293c0d70a4d 0xfea0e8c1c303a2 0xad41df43fb87fa 0xa3429182b58726) (w 0xd407380e900ea 0x4dc0a7811b00eb 0xf7422f831d0752 0x69c090428d85c2)) (q (w 0xa360d88035051a 0x118c181c0f50605 0xe6c1cb8459077f 0x11740d88457051a) (w 0xee41c9428d8a4a 0x148e15483b687fb 0x6c4090814f01d1 0xedc1448035032e))))) (q (q (q (q (w 0xc6c1d482e108be 0x69c22d428d851a 0xf0a146c28d0a5f 0xe5423685318576) (w 0xa36292845d051a 0xbb2292c1bb03b1 0xa741db42ed845e 0x4c409045338732)) (q (w 0x6c409041318292 0x81229bc1a70a6b 0x14ee0238539845e 0x4541b784750982) (w 0x7dc10f85370292 0xc6c18f803503d2 0x14f602382048a6f 0x14da29fc1e90a75))) (q (q (w 0x53c03a453785c2 0x69c03ac121026e 0xd41d485370362 0x62a29bc3c1063a) (w 0x5240bb81d90376 0x3d40d38121092e 0x121425681b108e6 0x14dc1cd8399072e)) (q (w 0x9aa0c5c28d006a 0x14de045839b83ba 0xfce1fa83f30001 0x7621fac3970615) (w 0x69c09081498292 0xaec01a83c70376 0xd420c5c18b0362 0xd461b6836f042a)))) (q (q (q (w 0x3922a0c0470405 0xb94154454381aa 0xef612d83bc8a8b 0x12722a3c1dd0915) (w 0x45409c454983ba 0x38606a80e08a97 0x7fa2a6c08b0a05 0xe2c0ca41ff845e)) (q (w 0x6122a8c5110a9f 0x10c220407980f2 0x5222a9c0470883 0x69c0908555839a) (w 0x155e0d8803507ba 0x22acc34b0619 0x4a21f7c3f107de 0x22c06643f1808e))) (q (q (w 0x14d22adc0470a0a 0x11540b98351026a 0x120229ac3e701da 0x14d42ad855d8362) (w 0x6c403a4535872e 0xd41d481a70a6a 0x13ac18e831f0636 0x6c429d848080eb)) (q (w 0x14c42ab807503d2 0x11c0664075851a 0x14d60d384a6863b 0x129c2abc0a90509) (w 0x131412681e9034e 0x156e298828d00ea 0x156a2afc0a50195 0x156c1ca852307ba)))))) (q (q (q (q (q (w 0xb941d4826100ea 0x87c0fb40758636 0x148e17084c106de 0x6722adc53b08e9) (w 0xb842ad456182ee 0xedc0f4829d0a46 0x3d40944523872a 0x12cc1b682970ac7)) (q (w 0x11cc24280470a76 0x6b40d381310a46 0x4241d481e90362 0xa3418f831b006a) (w 0x80214bc3c100ea 0xa5a100c27d03b6 0x78c187429787ba 0x148e0d38496863f))) (q (q (w 0xa3429f83e70965 0x1d414b84b70316 0x159e0d884728acb 0x13e203ac0750aca) (w 0x95414e8399006a 0x131227cc07503e2 0x34c06f456585c2 0x13040d8855a8ad3)) (q (w 0xa3427c82e107ce 0x144034428d83d2 0x156e023856289f3 0x15922b5c2e108e9) (w 0xa5c0f8828d0316 0xa3429981f68317 0xd418d80750316 0x37a03ac1b30752)))) (q (q (q (w 0x6dc1c9418b81ae 0x53c03141b98372 0x6fc0e4813880c7 0xa3610c830c837f) (w 0x4aa14bc25504f5 0x7c4154431b808e 0xcbc17d83268acb 0x96c147456d8752)) (q (w 0x15c6112835a8adf 0xbca2b9c23705ed 0x8cc1034575858a 0xb5c1e84045808a) (w 0x15e606a80de8aef 0xc9a2bdc341079d 0x76c103402b8056 0x15fe10a82f88afb))) (q (q (w 0xc9a1fdc3fb0001 0x160617d832d075a 0xd8a2c1c1eb0631 0x4c07143638466) (w 0x10fc0ac84688b0b 0x111c0ac84b28b0f 0x13540ac844c8b13 0x163617d83208b17)) (q (w 0x163e1e683870621 0x4e0098141020d 0x13c227ac22909e9 0xb403144f1802a) (w 0x18e1d58532805b 0x156203cc1b700f1 0xe8c18f41b7873a 0x14ce1ce858e863f))))) (q (q (q (q (w 0x21fcc3f90001 0x10640bd400187ee 0x94e212825282f7 0x103a1fbc43b083d) (w 0x10f420d440f8876 0x106e21e84288833 0xffa209c4390825 0x10dc20b43ff886e)) (q (w 0x621b8000882f 0xfe2203c433080d 0x108c21043f98866 0x1036211840c883f) (w 0xc9a210c0f50601 0xf42211c117075e 0x632212c34d028a 0x10941e6442982ee))) (q (q (w 0x564020812c884b 0x10de11782068867 0x14840c64439808e 0xf4409e85148877) (w 0x58c09c443d87a6 0x43418b416b82d6 0x4ac0cd80c88a2b 0xd341c583d48a43)) (q (w 0x4c0288053032a 0x4aa028c3a101c6 0x149a2acc0cb0336 0x1f2293c3b904b6) (w 0x34c0c0825d016e 0x5ac229407d811e 0x163e0b58444811f 0x9f4028814709e1)))) (q (q (q (w 0xb7404e83d501c6 0x48c2c8c38b0742 0x6522c9c25506ba 0xb7404e80e30026) (w 0x48c2c985958742 0xb7404e80508b27 0x1652028c5930892 0x420045918b22)) (q (w 0x164612a85908b27 0x8640ca801b03cd 0xf441e9827d0716 0x9541d082dd013a) (w 0x165e175835e8b2b 0x10e2085c10b0339 0xdd221cc1a10a92 0x32c066819904c6))) (q (q (w 0x134c18082ff024e 0x165c25883610872 0xd7409180508333 0x73c0cc836102b2) (w 0x6660ab81d880a3 0x98e172835d07da 0x98a1f6c3c509cd 0x1461b08051038a)) (q (w 0x98e10d801503cd 0x274071843984fa 0x166612a8597874e 0x166e05b80bd0011) (w 0x12ca2cec1dd05fd 0xf840ec45918b22 0x48c2cfc1c70b22 0x167402884e702ae))))))) (q (q (q (q (q (q (w 0x164e2c9808c8b43 0x128a2d1c3c30b41 0xf422d2c4a707c2 0x71c2a845a78716) (w 0xe842a845a98742 0x16ae1d384b68aa3 0x1922d6c25504f9 0x105c026815d05ce)) (q (w 0x234010840107fe 0x32c066806f0b26 0xaec09380f705d2 0x164a010c1870602) (w 0x842d0404d80de 0x4a2010c0510b46 0x84269400d801a 0x3dc01e812c8043))) (q (q (w 0x196092819c807b 0x32c06680230099 0xe842d540238256 0x1be078812c809b) (w 0x61c01e80470045 0x154425340238042 0x1bc0e281a10b4a 0xae402380cd00fe)) (q (w 0x8c15d802100a2 0xf40238558807b 0x27413e403d8042 0xba401e406f84aa) (w 0x23604f8290807b 0x8a07bc1e90521 0x166425b40238b3a 0x3b42c7859e824b)))) (q (q (q (w 0x6841e883bb0a42 0x16441f085a900fe 0x3c40e281250246 0x11c1e1804d025a) (w 0x144010803d0046 0x16942ca404d8b3a 0x8aa092c4a7092e 0x16c11d835303e2)) (q (w 0xb6c16e84e1041e 0xb7422a41278592 0xffe2c884ea82bb 0x49e076812702b9) (w 0x111c25b81730b3d 0x49408683ff024e 0x167409583c30342 0x8c07681c5008e))) (q (q (w 0x144091803d009a 0xc8a010c4d30042 0x12fa011c3550236 0xb2c10740218042) (w 0xeec1ea403d85be 0x1460b281d8809b 0x4e2092c17303b1 0xeec193832102a2)) (q (w 0xf4c1e88347070e 0x5760278068824f 0x9e413d821703cd 0x10061dd83ce87ff) (w 0x115612a829d04f1 0x5b60b681650271 0x27c290c1e90531 0x860d680208ab3))))) (q (q (q (q (w 0x48206ec0d701b9 0x163e193832102a2 0x38a2c8c25d0011 0x9cc0ca459380a6) (w 0x1656110835a84e7 0x79a2ccc1e9051d 0xe6413d459f8432 0x16861a083cc84f7)) (q (w 0xa4a2d1c3050849 0xa401545a58162 0xae2b584768053 0xc3211ac23506c9) (w 0xc8a080c3430202 0xc321a1c32100ea 0xbec1fa45ab85f6 0x2ec00445af865e))) (q (q (w 0x95414a40b5816a 0xcbc17d83428177 0xa6c28945b18752 0x16ce16783d28a27) (w 0xe5c2dac2fb0725 0x16e61f482f28b6f 0x16ee13a801904f1 0x8b417845bd8732)) (q (w 0xbdc11180e88b7f 0xa561d682948b83 0xf4a2e1c1430209 0xc2413e45c5839a) (w 0x13be1cf84ee8b8f 0x254071800f019d 0x25611c82f6801f 0x33e1d5829d0525)))) (q (q (q (w 0xeda2e4c3a9076d 0x17222e5c3a90666 0xcc14945cd865e 0xb5417945cf851e) (w 0x95414e85ce8ba3 0x2f414c45d38756 0xa841f283b68bab 0x64c18645d78756)) (q (w 0xd041a281e68327 0x7ce0f982988bb3 0x3a22d0c39d0b41 0xf8c179405f80be) (w 0x96612c82788bb7 0xd3a200c3410801 0xf8c28745dd828e 0x15ee1ce857a8a1f))) (q (q (w 0xf322efc5cf0011 0x84410a82750712 0xb1415b45e1873e 0x904029806c8bc7) (w 0x1b60e7850680a7 0x9061b8822106d9 0xa4a1abc35706d9 0xf7c28345e584b6)) (q (w 0x17a61d8819e8bcf 0x17ae167839f04e9 0xa4414981f50b21 0x5341ad4591875a) (w 0x59e0af81668bdb 0xc8c19283ad03ed 0x140615285008bdf 0x4fc2f8c01b0209)))))) (q (q (q (q (q (w 0xf341c3830d07ea 0x17ce1ec83410a0e 0xf4a211c2fb0845 0x1322fac1cd07c2) (w 0x147a026c13903a2 0x108a28fc2c304b6 0x7341e744238662 0xa122fbc379070e)) (q (w 0x17e6056819d004a 0xdd22fdc21903c9 0x27c14c45fd849a 0xc9410f85ee8bff) (w 0xc8c11281f68c03 0x8740a3834c8c07 0x181e16e83d08c0b 0xb7c304c01b03c9))) (q (q (w 0xe741e9830d0616 0xc82305c57b070e 0xdc2306c1f106b2 0x1472307c345047a) (w 0xe8c131451d839a 0x98e13c80e304ee 0xad60dc80790569 0x115210ec21d0bb9)) (q (w 0x95406744558732 0x14761f0851c819f 0xd0a037c3a700dd 0x84c2f043438752) (w 0x10061ce84008427 0x143a2dbc3a90b6d 0xe5c2f943a18742 0x92410482468a1f)))) (q (q (q (w 0xc941c08328848f 0xc9619c850e8493 0x171a036c2d700d9 0xf441e985510712) (w 0x2740e782dd0653 0x9f400d859e8703 0x14442a883d30712 0xe7c16e809d039e)) (q (w 0x14a602385288a1f 0xf4c2a8c60501c5 0x1776086819c8b8f 0x17861ec83410c15) (w 0x18222f9c21907a5 0xaac1794605842e 0x18460f583148c17 0xbd2309c0a90191))) (q (q (w 0x17aa30ac23d05aa 0x8e410746178536 0x44211fc23f0c33 0x102a20ac3f9082a) (w 0xa4a205c0f907f2 0x2e612e83b10172 0x63a10bc2170be5 0xe2c1be418f81ea)) (q (w 0x51c0a280e286fb 0x51409e81d8828f 0x4640fa8326827b 0x18241864119875a) (w 0x17ce16882f2828b 0xf12096c0f50259 0x7d42ea43c5837a 0x18260fb832a8bab))))) (q (q (q (q (w 0x158230dc08b0191 0x434095461d821a 0x160e08685828c3f 0x15f2310c15706c5) (w 0xdcc2ab4623808e 0x17c41854557833a 0xc409045f1861a 0x189e15081f68c4b)) (q (w 0x16ea30bc2550c2d 0x18a6167839f04aa 0x642315c09f033d 0x6ec1e3419181e2) (w 0x18be01781f88c5b 0x412318c1dd04d1 0x77421d4017802e 0xa6c17841dd8116))) (q (q (w 0x10ee045843a8c67 0x81a1f8c10d07e1 0x7342774207808e 0xf8c16b85c48c6b) (w 0xe405380c88c6f 0x40bd83748c73 0x5ee12686308003 0x4a2089c1130251)) (q (w 0x29c01c8285004a 0x18c61e184e68073 0x18ee1f182d70c15 0x2036c3df00d9) (w 0x1282000c0a30152 0x138a31ec0a90342 0x11c064463f86be 0x231ec63d0c83)))) (q (q (q (w 0x2240538187049a 0x3ec01c40018c7a 0xafa01cc40d07f6 0xfe420e842d078a) (w 0x20c01c828503da 0xe612681870112 0xd7c273806d09c5 0x7ec26984cb0786)) (q (w 0x934142803904ca 0x1b617884ca8073 0xe2053c0fb0251 0x167431e800105c2) (w 0xa140fe80c88003 0x11f201cc24d04d2 0x7340ec40018002 0x8b403640fb87c6))) (q (q (w 0xa04141853d0556 0xae413080390186 0x1b61d9824d04ce 0x4036808b091d) (w 0x5240cf400185c2 0xf440ec837f087a 0x11f2036c39d07c6 0x2c00641fb8002)) (q (w 0x1b41ce85a68017 0xde02b8036801b 0x141c0dd81910a65 0xd042fa40578682) (w 0x109c1fb81d280db 0x1c605580708323 0xdd2055c10d0631 0x69425041fd82ee)))))))) (q (q (q (q (q (q (q (w 0x7f40fd846704cb 0x6ac23341fb849a 0xcb41854269891e 0xafe1a581048507) (w 0x9a2141c2fb0505 0x6091800103f6 0x7b605681ed0509 0x17e20fdc1a10935)) (q (w 0x22c22d42f182ee 0x19e02c8066878b 0x5860b081690271 0xbd20b4c13f07a5) (w 0x7621fbc3df046e 0x6a423e440d82da 0x136a299c48f0002 0x45e0848117062e))) (q (q (w 0x108c2d3c59d09a5 0x423e861109b6 0xebc31582848847 0x184421184db03d2) (w 0x5dc250811702ea 0x11f4299824d06ea 0x180c19340018002 0xf6c2bb4117866e)) (q (w 0x3f607e81b6850b 0x83a211c3550645 0xbcc30a8237058a 0x85417a453385ee) (w 0x180e1ef85a08bf3 0xf32315c34b0271 0x17ea2bfc4250afe 0x66187830d0032)))) (q (q (q (w 0x83a2fdc029022d 0x152162c2c505aa 0x794295463d8472 0x190e16b82f28a57) (w 0xeec09c854b0845 0xb4c1074645870e 0xec06446478586 0x5ee045817a8c93)) (q (w 0x45a325c23d05f1 0xb8426741178752 0xd5a327c3e30c9b 0x70e0e181d102c2) (w 0x70c20081610481 0xc8a0e1c33b0682 0xbd2120c3590292 0x6cc297433b843e))) (q (q (w 0x14be054864086af 0xe5414246518116 0x69c2414285839a 0x1282329c1ad0907) (w 0x123c12681a703fa 0x7342bb424d835a 0xc2c15f830e8aef 0xc419342bf873a)) (q (w 0x19560e881d88063 0x936000824d09c9 0x74207cc0f90a99 0x5b21b6c36d06aa) (w 0x27c07544018802 0x196616583d08caf 0xeec1a183550271 0x4e232dc347070e))))) (q (q (q (q (w 0xc0824347868e 0x17c409d830c8cbb 0xee416583d48277 0x178619c85e08597) (w 0x18aa2d5c32d0b55 0xb7c1e6462b8776 0xe1c2f8465f8692 0x8542124661879a)) (q (w 0xf4431583d2884b 0x10941e6462b83a2 0x198e08d819e884b 0xc332c1e5057d) (w 0xd2c0b481b68ccf 0x4fe09f831082d3 0x198a334c2d70c55 0xacc12f4663875e))) (q (q (w 0xe2c331407b80f6 0x1740a9860884bf 0xa6c314405d80c2 0xe2e1cb85cc8567) (w 0x183a1c0c3a50701 0xebc01145cd87be 0x18261ce865e8047 0x196a038c17900e1)) (q (w 0xe7431541798666 0x18a61ce86688c1f 0x143a02ec14f00b9 0x944038414f8702) (w 0xf4c1dd834680e3 0x83a128c1d107a2 0x18f417a43478772 0xf642e5438181c6)))) (q (q (q (w 0x18ae16182f28a1f 0xde61c3837907a1 0xbca31ec3db0a01 0x108424e465b859e) (w 0x126a32fc483034e 0x148c2808663834e 0x19a61e084fb0752 0x83a238c1a708e1)) (q (w 0xd641dc866b8692 0xb7430783d107a6 0x19a42d883dd039a 0x11c432f832f0a46) (w 0x1712238c24d0a16 0xc7423f45c585ba 0xeec047465f88d6 0xb740e683d103b2))) (q (q (w 0x12d4285865f01da 0x11c4327846b049a 0x197e21084d6811f 0x19a60ec81630879) (w 0x87c107466d839a 0xee417a832b0cdf 0xf441a4811b029a 0x73431b860f03b2)) (q (w 0xf8c16783af0a16 0xbec12684b5099e 0x11fc04784a50cbe 0x942047c4710926) (w 0x11c60e6805180a2 0x67a23fc24d0961 0x7440c6811b02ea 0x44a0bac3af0376)))))) (q (q (q (q (q (w 0x26c07140f381e6 0x16c0744113809e 0x108400684ac831b 0x121404f82d7039a) (w 0x19041f1824d08e6 0x197e12684730956 0x7641e8825f0879 0x10f617084ca84bf)) (q (w 0x5d604f817504bd 0xe7c04f81cd04bd 0x97e32083e3059e 0xb3c1cf86690881) (w 0x5d406481cd07c6 0xb3c1cf825f08de 0xb8432f843d07c6 0x23e04783b3036a))) (q (q (w 0x46c1ac833b0655 0xd2c1a48139041e 0xeec1dc842108c6 0x11642d9837907a2) (w 0xe7c1f183af08ae 0x93422e8461059e 0xb84047845b039a 0x5d60bc83d0811f)) (q (w 0x5e617d80ff063d 0xda047c1a3011d 0x23c25040298052 0x104420180d0806f) (w 0xfc20a811100e2 0x5dc0ce86130076 0xf8c33640718152 0xb84244408f859e)))) (q (q (q (w 0x10c221808f01a3 0x1c428684850c26 0x93418980370246 0x140c0328070811f) (w 0x11ba032c0a902ee 0x23c30980650a5e 0x15a201bc0370626 0xdc23340658122)) (q (w 0x23e152865a806f 0xb84230425f87b6 0x10460b486608807 0x1732220c11504a1) (w 0xc8c1a9820f02c2 0xdfc1c383bb0772 0x8941074161866a 0x152c0f083270646))) (q (q (w 0xe241dd83b904fa 0xcc417d839f06fe 0x186402a4443859e 0x16cc1a582f501c6) (w 0xda41c74055859e 0x784107436986fa 0xe3e156851686fb 0xf442e3834b0885)) (q (w 0x78c02a44438c6e 0x145c10b82ad0b8e 0xf441c483b904fa 0xe7c14081cd05ba) (w 0x58202ac03700fe 0xab20b0c3d10882 0xd1c1c4851707ee 0x73416e851d07a2))))) (q (q (q (q (w 0x1fc02a839f0502 0xb842554055806e 0x93414080550c76 0x51c33484f080ab) (w 0xe2413e81cd01c6 0x47c014414787a2 0x2d422581e9060a 0x11410181e70012)) (q (w 0x76c10d801509de 0x145c13b8389071a 0xb741d782ad008e 0x734266806501c6) (w 0x126c0d1847705ba 0x1fc12682810956 0x1541f083e3006e 0x51c31b402985c2))) (q (q (w 0x1fc16e81cd07c6 0xee412b852c808b 0xe7c100405585ba 0xb5c17a822d0c76) (w 0xe3c25540b587c6 0x9412582e1016a 0x48c20a82f1003e 0x2a40ce824d0502)) (q (w 0x1fc0da802582ee 0x2d60408087032e 0xb740e683e30885 0xa418980b4823f) (w 0x1fc08f40b5806e 0x344126850d090a 0xf840e6816081a3 0x3441708489059e)))) (q (q (q (w 0x6d4126850d090a 0xdc0148197016a 0xb740ba85f48053 0x51c2e240b5839a) (w 0x1fc1e084fb039a 0xdc01482dd072a 0x87c1a340d185c2 0x5941e8812706de)) (q (w 0x9441aa851d039a 0xf641ca80b4823f 0xd24120820e816b 0xde41dc832f0c52) (w 0x73414286370b8e 0x1fc25583db05ae 0x93401b80290752 0x47a0a3c2e101a2))) (q (q (w 0xccc2a284ab05ae 0x3440a3850f07b2 0xea41ca824d0502 0xe7c02240298052) (w 0x118401b824d08ba 0x176a01bc2e10052 0x3461538045859e 0x2b4085411f806e)) (q (w 0x42e08f84ca815b 0x14208fc23d041d 0x79c2f5405185ba 0x5861ce85aa828f) (w 0x1420bac10b08fd 0xc42028c1cd073e 0x73430341e784e6 0xee42d04201873e))))))) (q (q (q (q (q (q (w 0x16bc1a9827106fa 0xe7c28783410b62 0x9061c48274847b 0x5e188801704f9) (w 0xb3c1cf85bb028d 0x7ac0548556828f 0x108426a4273821a 0x8061dc820085e3)) (q (w 0x64a188c2a705e5 0x16842838325070e 0x51a0c9c3390682 0xf441a283138712) (w 0xb3c1cf81cd0b66 0x51c10982f8864b 0xe7c192857f0712 0xe242f54147859e))) (q (q (w 0x10941098312864b 0x18f2109c2cf073e 0xc14192431386fe 0xb3c1cf85b307a2) (w 0xe24304820e864b 0xc4a1a2c37d0bd6 0xb3c1cf83d1064a 0x8240f24313854a)) (q (w 0x544001835b057e 0xea42b683210b1e 0x15aa15fc2fb065e 0xd32192c4770502) (w 0x8bc2be413d827a 0xe7c12083d0868f 0xca61cf83288483 0xb84266819906c1)))) (q (q (q (w 0x10e20ccc1cd00a2 0x154407184ef0712 0x73416e839f012e 0x4c2a784ee812f) (w 0xe7c04e80e30aa2 0xd92009c1cd05ba 0x2041fd436582b2 0xf84028438f810e)) (q (w 0x21c040802487f7 0x844185402580fe 0x171220ac243042a 0xf7c0a7442587c2) (w 0x4fe09f80168873 0x110617086110991 0x1242221c61108f5 0x19b422742f185e2))) (q (q (w 0x137417a822d06ca 0xfec30882cf073e 0x11041f184430882 0xb8406884c88883) (w 0x1c2068c61108ca 0x30c09183b3004a 0x940d1849e804b 0x940d4848c804b)) (q (w 0x9606886110882 0xf84170809708c1 0x4c01440d18332 0x6641f080d10186) (w 0x6ac08540d1804a 0x42e170802508c2 0x42c06181a90051 0x92068c02501a2))))) (q (q (q (q (w 0x342012c2e102ea 0x9f2085c0250872 0x50c1c4834d042e 0x71c2d483a107a6) (w 0x94167839f07c6 0x9404e810b01a2 0x42e184819481a3 0x9dc1c4839107aa)) (q (w 0xe7c0d582ad04f2 0xecc14082dd038e 0x9404e802501a2 0x73c1f183288333) (w 0x3440cc8025059e 0x4ca012c025013a 0xf7432740d1829a 0x940d9864c8333))) (q (q (w 0x9f61398402838f 0xb740e685510b89 0x14bc028807f0653 0x71c192827d08ca) (w 0x133a0ccc0250332 0x66401282e10cc6 0x71e0d3849e8333 0x137c1ed82a5028d)) (q (w 0x6660cc80250c22 0x53c04bc097006d 0x25a028c19900a2 0x1441f081990026) (w 0x138c117863e8027 0x25e1a9858c80a3 0x10d213ec1a709c9 0xb9417181d3083e)))) (q (q (q (w 0xe7c16e85ac83a7 0x18c403f808b0962 0xbac17381db063a 0x80e023853d0406) (w 0xa4414c8255055d 0x68c23e820303d2 0x119c1d883b3017e 0x74c0d0848f0996)) (q (w 0x74e25084bf04ca 0x9f2101c3d90479 0x4820e9c4a103a6 0x8f61918321006a) (w 0x812132c39d0699 0x182a13ec0cb0ab2 0x15416183b30a4e 0x160c0d2849680ab))) (q (q (w 0x6bc27f8175095e 0xa9c15184a905ca 0x1541dc82c30a22 0xbfc24541758c56) (w 0xd40cf42eb8a8e 0x1640b58654833f 0x13d41b485e880b3 0x7e402c8245005a)) (q (w 0x2fc0748299005e 0xec4105820d01b6 0xf8c17a851f04b6 0x934243402d8586) (w 0x9342854059890a 0x69402a40db8986 0xa140e683d101b6 0xf8c1dc82c3005a)))))) (q (q (q (q (q (w 0x14442108058805b 0x156012828107c6 0x121424180250925 0x82e0d384b481b7) (w 0x12b410582d700a9 0x68401b819908e6 0xe742bb40558346 0xcfa02ac3e300aa)) (q (w 0x10440d3837d07ee 0xb40e583cb002e 0x6841c383770346 0x5e1c482cf07c6) (w 0x19a40ec862108a5 0x5c18985e709d2 0xdc1bb8025059e 0x111a00bc3e30342))) (q (q (w 0x5ac0e5c4b306c6 0x7340ec81570802 0x1541dd83e3002e 0x15621084ac802f) (w 0x68406d81a308e6 0xdc0cc8197002e 0x5e0d180170342 0x36e1f1829b028d)) (q (w 0x121c23a84210975 0x15424240db81b6 0x5c0d080db08e6 0x8e41b2844681b7) (w 0xfdc17a84b3045a 0xd2431b414788e6 0xf8c16b8147041e 0x177a0a3c0db005a)))) (q (q (q (w 0x95414d82b30172 0xd9422440b98762 0xbd4260822d0472 0x2e423a82cf07ee) (w 0xe2409f40b987c6 0xd241e685b3070e 0xb3c05c837d041e 0x68406d839d028e)) (q (w 0x68c00b802d07c6 0x22c0d08486802f 0x10406440b9849a 0x19a40068449013e) (w 0x12ec1ce82d7039a 0x68424384750842 0x68c126845f0172 0x11e2020c3e3002e))) (q (q (w 0x162c1b140b98b3a 0xbd41788239089a 0x83a06dc3e307ee 0x18dc01680db0bf2) (w 0x68c16b81a10172 0xbaa016c3e3002e 0x5c05c802d0842 0x3200bc1a30342)) (q (w 0xf8c0e68041017e 0x360d282d7002e 0xeb4147838d0655 0xf8c15182f2802f) (w 0x44099402d85ae 0xc82008c0ff061e 0x1061d482fb065e 0x144a05cc3350c89))))) (q (q (q (q (w 0x125a06dc3a7013a 0xd92099c499049a 0xcbc18741478466 0x151c103846e8333) (w 0x170c1fa4207890a 0x82e19c8397061e 0xc620b0c34102c1 0x99a087c10f03de)) (q (w 0xf5a042c085049e 0x8bc1af41ef8376 0xb3c10982f8848b 0x36e16880da8427) (w 0xa3a127c33b03ed 0xa42142c3ab0542 0xfe2178c2a30162 0xd6a041c0830112))) (q (q (w 0x226193832102a2 0xd0a0a8c0470c35 0x168c1db430f871a 0xdec1c183890432) (w 0x8661cf827904ee 0xa4204bc1f1012d 0x11c13e4313844a 0xc6018858e84fb)) (q (w 0xc661d681f1051d 0x157a166c2cd0c95 0x18041b7403b8076 0xe5c17d8198864b) (w 0xb06160820e8333 0x1212195c59b0b21 0x73405a85e105d6 0x167c2e240b5892a)))) (q (q (q (w 0x95416e82750b76 0x81c175c3dd053a 0x141424a81b308b2 0x8bc0d882e1090e) (w 0x14e2103c0b50922 0x18c0d382bf03d2 0x2d42488207065e 0xf740d98459008e)) (q (w 0xb8424381b108de 0x187c32940b5892a 0x2d424681d902ae 0x6cc22c8047039a) (w 0x6c4237849507ba 0x47e11b811e816b 0x12541ed808f00b1 0x190a02cc0b50912))) (q (q (w 0x12241ed80590542 0x18ba02cc495016a 0xb34160408f844e 0x2d614d82f30ae6) (w 0x6fc0ec420787d6 0x7241aa8350844f 0xd412741c9837e 0xcbc17d80410646)) (q (w 0xd409840418752 0x100201ac3210646 0xa4a0e8c16503a2 0x1dc1c9423780e6) (w 0x8dc13c82b10b22 0xbec1d683a304aa 0x25e1d6809680ef 0xa6211bc66f0521))))))))) (q (q (q (q (q (q (q (q (w 0xa3a127c0bf0762 0x9e61d5829d04aa 0xc520e8c3e103a1 0xa3e125828f03d2) (w 0x46204bc32d012d 0xa5208cc2fb0662 0x26c27b429583ea 0x33c03980088563)) (q (w 0x6fc07040738ba6 0x16b2067c16302d6 0x1152070c3a303c6 0x95414e85bd00e6) (w 0xbec19880fc80e7 0x5410d81e481fb 0x58e2a980c8802b 0xff2080c3a50201))) (q (q (w 0x4dc1ad421b84b6 0x1174126845e857f 0x11cc12684748583 0xe8c1be830a859b) (w 0x12d412684c28617 0xa0c30281608677 0xdcc0f6433f8682 0xd0e1d185b483db)) (q (w 0x39a088c1110339 0xe5428740d581aa 0x5e6198817881cf 0x64a1a8c25b0b9d) (w 0xdfc05c4193872e 0xbae1cc82ea8173 0x11c20f3c3a503cd 0xe8c09f436387c2)))) (q (q (q (w 0x12ec12684ac827f 0xda61ef85b286cb 0x175a12cc09104b1 0x94257436f8672) (w 0x174411b4373849a 0x67404f85e505ee 0xa840d6849502ee 0x11b413984c50756)) (q (w 0x43417284fb0366 0x6b402c42378aba 0xc0c2f984b680b3 0x13ec1c5805909b2) (w 0x157411b84e105ca 0x12dc3288058846f 0x8dc15082a5098a 0x14d40d9846d0aba))) (q (q (w 0x35e06b85e280b3 0x8de02c800109d9 0x163c10480030a55 0x163a1bdc2fb0112) (w 0xb8426841f783ee 0xbc0aa4237846e 0xe0e196811d0492 0xf0a1d0c2dd00dd)) (q (w 0x92c14943cb8572 0xe5c1b743cd813e 0x1ec03c839286df 0x1ee1f0840c80f3) (w 0xd7a1c9c0a50c91 0xcb408043df845a 0x7b4056410185f6 0x6fc0678066815b))))) (q (q (q (q (w 0x33e164818a80cf 0x5aa0c5c0f10a99 0x71424740d581aa 0x131411b84b683db) (w 0x7260ea81c8846f 0x17820eac3670275 0x18c23a42c9839a 0x1774257436788e6)) (q (w 0x12a40bb80290152 0x4ce0c3813308e6 0x16b20d0c1a1091d 0x6fc2bc43f98746) (w 0x12f20b2c16502da 0xf9c1ad437386e6 0xc340f0834e87fb 0xcbc17d83970332))) (q (q (w 0x8a427c434f820a 0x100609a859506b6 0x7d60fa80310529 0x4d411ec35b0479) (w 0x103609a81048807 0x168210dc1850435 0x2e607e80b9067e 0xd6a0c9c33f0325)) (q (w 0x82410883fd06e2 0x17c400d813503ca 0x6e1cb83f50276 0x90a09dc3970325) (w 0xa8431541938442 0x164268421187b6 0x44c032800880b3 0x12742a482fe80cb)))) (q (q (q (w 0xa5605e82948487 0xb3425d83030951 0x11c2cc8204859b 0x86010848e840b) (w 0x12a426283dd0651 0x69c25042ff80fe 0x35c30a820e8653 0x6b60d6848e81af)) (q (w 0x9221b8c51b0b75 0x14aa1fac35303e2 0x86a105c1e50416 0x824333421b800a) (w 0xbec2b8835b0b1e 0xe541ed85c88823 0x6040498194883f 0x6061f385ca8127))) (q (q (w 0xe6412a829d04e9 0xeec0c185b684eb 0x4e406883228307 0x2cc00440d18a96) (w 0xbec0ea80348167 0x2ce0598590806b 0x2be05980af0b21 0x9e2059c1b308cd)) (q (w 0xd64208427983e2 0xcbc19481970752 0x4d609a834e8647 0x108a1a7c355044d) (w 0x49c128837900ea 0xccc1d48395039a 0xa340cc407587ce 0x94606980ea824f)))))) (q (q (q (q (q (w 0x17b41ad815300d1 0xe44137810a80d3 0x7c401883128217 0xcbc17d81268063) (w 0x86e10d8664824f 0x9be0bb86570339 0xf040bb82ff031d 0xaa413083290976)) (q (w 0xa40d8847505ca 0x2cc06181ad030e 0x30c17282a907f6 0x6c4166428d8166) (w 0xa414684b9054a 0x6b405980c3030e 0xcc01780ea851b 0x180c03c80890c4e))) (q (q (w 0xca40cb820f0772 0xaa419782fb072a 0x30c0d68187051a 0xf42017c3a90166) (w 0xe5419480eb83de 0x6b40c380290952 0x1020f7c0b30186 0x7bc1dd813906b2)) (q (w 0xbec1ed8169005e 0x30c14682a9065e 0x6c42f8402f8166 0xe540b4802f0692) (w 0x6b40c3832f05f6 0x2cc06182a907b6 0x5142d7402f851a 0xca2020c32f05f6)))) (q (q (q (w 0x61c01484a90316 0x51605980c3035a 0x1400180c101c9 0x1e40a2819903ca) (w 0xbc16980410792 0xca40cb83a90552 0x30c0d68187072a 0x1614682fb0166)) (q (w 0x15b4097865d0241 0xd2c017c22506b2 0xb642d78199041e 0xca40cb8271058e) (w 0x1415284b90b62 0x30c0d681870052 0xba020c28d0166 0x6b40c38329032e))) (q (q (w 0xc0bc81f6805f 0xee41a1407985f6 0x19ac18540c184ae 0xd6c09b81850182) (w 0x4140978117000e 0xea40b4802f00f2 0x6b40c38329032e 0x16c41ee832f05f6)) (q (w 0xa3415284b90406 0x6b40c38029000a 0xbe02080b30186 0x4e408481b904dd) (w 0x89411483590ada 0x16c41ca83290752 0x61c01482a50972 0x6dc05980c3035a))))) (q (q (q (q (w 0x66413682fb065e 0x1e6002828d005e 0x6141ee81c107a1 0x65c1d481f7000e) (w 0x6b40c383950652 0x342003c32f05f6 0x1c15f854b0bf6 0x1e410783b90182)) (q (w 0x1040178127036e 0xa9425c85b10406 0xa3417d832f000a 0x61c01483950752) (w 0x1605980c3035a 0xe541ec80b90275 0x22003c005053a 0x54c008828904a2))) (q (q (w 0x4e42f785ed0112 0xea407e81190a96 0x1c19782fb072a 0x86c1074011800a) (w 0xd2420185f0805f 0x65c1d48011005e 0xe540d681870652 0xcbc17d8005053a)) (q (w 0xea411e4011800e 0xcbc17d8329032e 0xf415b402f826e 0xe541d4825b0372) (w 0x1400883bb05f6 0x2412e81828083 0x104107812701fe 0xe54008802f0232)))) (q (q (q (w 0xc8a008c007000a 0xa842b283210362 0xbec1d480b30186 0x61c14e8007065e) (w 0x1e0028011035a 0x7342e382b905d9 0x11c25980cd00fe 0x10041a685f68023)) (q (w 0x16c124832701aa 0x19a401e82df0aca 0x3b422381cd076a 0xe541d481090022) (w 0x12ac00380b30186 0xf74002829d0542 0x6c423980470ac6 0x1c25680b3035a))) (q (q (w 0xd9a017c005053a 0x1c256855b0362 0x2cc06181870052 0xa74017833307b2) (w 0x1d2020c1ad000a 0x10408483f5007a 0xa84255802f0666 0xa62017c005053a)) (q (w 0xd4c18785550c4a 0x149c107856507ea 0xca40cb83a90a3a 0xa7415080b30186) (w 0x6c41ec8333000a 0x1d607680cc8083 0x1e6263830308ed 0xa840d681b10082))))))) (q (q (q (q (q (q (w 0x1060178007000a 0x7341ee816b03b1 0xf3c16f813c8113 0x73404483bb07a2) (w 0xf741ca80ed089a 0xbc00383030082 0x11c06680b3035a 0xbc0d8808b08fa)) (q (w 0x11da020c0b3035a 0x10426383030362 0x1415081ad005e 0xf740084005800e) (w 0xbf400280e70166 0x64c0ae40078ace 0x16c195801701aa 0x4601e82df03e2))) (q (q (w 0x442e3807f031d 0x734239855b0212 0x3b422381b107ba 0xbf41948177000e) (w 0x61c01484a905ca 0x39c05980c3035a 0x26c2cf4007800a 0x73410c85c50482)) (q (w 0xb7400280e707ba 0x1e17e80070023 0x25411f864705f1 0x5c2198446802f) (w 0xf6c19b847301ea 0x12cc2558211083e 0x6b40c380290952 0x1407380b30186)))) (q (q (q (w 0xbf40084007800e 0xe2c0084007800e 0xe2a008c00507ba 0x44256801787ba) (w 0x5a003c005000e 0xc0c2694005800a 0x1c0d681b108fa 0x27c0b14005800a)) (q (w 0x83c0f880950522 0xe6414e8180800f 0xe6413c83708023 0x2200bc255053a) (w 0xe641ff8091052a 0xbe00b8255053a 0xc641ad81b10269 0x5c01785b10022))) (q (q (w 0x6b40c3829d04aa 0x10340934011800a 0x6b40c3820b07fa 0xcbc17d8397000a) (w 0x16c418c81b1007b 0xc401e40418716 0x10412e80090232 0xbec19481970752)) (q (w 0xc61c585b1065e 0x6040f4853b09d5 0x65c1d484810b1e 0xe5c05980050652) (w 0x6c4001832f05f6 0xc0c2ae40318062 0x12dc018803d89b2 0x12da018c1ad000a))))) (q (q (q (q (w 0x440d68005007a 0xa2415a80e4807b 0x6c417d837b050e 0x61c19481970752) (w 0xcbc1cb8005035a 0xf4008803106ba 0x6fc0ea81d88063 0x13ac1f383550362)) (q (w 0x140d681870062 0x16c419782fb072e 0x10540344031807a 0x10615d8536807b) (w 0x1a603b851904b1 0x134c0d680410165 0x10600880310962 0x6b40c3801b0619))) (q (q (w 0x6e19782fb072e 0xf9c1aa81bf0249 0x8740f8803c80ef 0x65c1d4807706f6) (w 0xbec1cb80050652 0x12ca00dc01b065e 0xd41a7403d86be 0x111c118803d07ce)) (q (w 0xca40cb83a90036 0xe5c17281ad030e 0x4409185b1065e 0x6e01885310082) (w 0x442b385310061 0x174410740118036 0x15d42e880068037 0xa8405981ad0116)))) (q (q (q (w 0x6c40d6807907d2 0x7c406e820e800f 0x5410580030b1e 0x6ec00c8199024e) (w 0xea42a683d701e2 0x140c38329032e 0xe5c0d680b304c2 0x6c4003832f05f6)) (q (w 0xa841f4838a8007 0xc640348008800f 0x95400b81b103ea 0xcbc00384ab053a) (w 0x65c1d4839705f6 0x12aa003c0030652 0xe0038003005e 0xa841f483cb05e5))) (q (q (w 0x4400280590006 0xfa42804003897e 0x1e19783a9000b 0x132c00386510961) (w 0x2cc19484d3048a 0xa008c1ad0006 0x6c423c401585c2 0x22c01c40178022)) (q (w 0x1c23b40198152 0x6b400c81b108e6 0x5c05980030652 0x11ca003c011002a) (w 0x2cc1d4817b000a 0x6c40038003035a 0xc14081b10056 0x1419b847c800b)))))) (q (q (q (q (q (w 0x4615e83c2800b 0x6b400384210009 0x14042fe84b0800b 0x138c265833307ca) (w 0x1419481770752 0xe00a8003035a 0x1612e80b70525 0xf42003c3ab0add)) (q (w 0x123a00ac3d304ca 0x5e0dd81c507ae 0x123a00cc09d091d 0x94258402b81b6) (w 0xba018c4e7005f 0x6ac247402f8002 0xe60ca848e806b 0x123a01ec099091d))) (q (q (w 0xe942474041874e 0x1a60d4848e80b3 0x123a03bc17d091d 0x40c247407982fe) (w 0x2460c381b48113 0x123a04cc1cf091d 0x1f4247409d8a22 0x1be037848e80fb)) (q (w 0x123a059c597091d 0x53c24740b98b52 0x3460fd848e8183 0x123a014c1870051) (w 0x61c09f40d583ce 0xde0c3803681b7 0x123a06ec3a1091d 0x40424740938126)))) (q (q (q (w 0x3d6085848e81cf 0x3f625a8003095d 0x40607e824d0979 0x12a2081c1b30969) (w 0x185a082c0fd005e 0x42e1b482b30bb2 0x108a019c033033d 0x56411a4117823a)) (q (w 0x48600c8276823b 0x164a047c08f01d1 0x75c007412785b6 0x3e05880af05e6) (w 0xa84003835103f1 0x1e001820d0756 0x2be0e681d103b1 0x12fa097c24d097d))) (q (q (w 0x4d6022829b004a 0x130c014861109bd 0xf8c1678311026a 0xa602282a50536) (w 0x9422f829b0be5 0xc44014825f08d6 0x11f2014c3e3059e 0x2ac23e4045835e)) (q (w 0x12fc08281eb035e 0xa4016812f0157 0x65c1d98091026b 0xbd41ef8468826f) (w 0x167423182d70386 0xa422e813707c6 0x161c0954135826a 0xc232810d06de))))) (q (q (q (q (w 0xf8c15080950a52 0x117423584fd077e 0x4ae09a80290582 0x4ac01681b30675) (w 0x11f2095c029026a 0xcec25f81b104e6 0x170209ac12b0052 0x162418d4137813e)) (q (w 0x92c133413b821a 0x16e410f82b9050a 0x4fe04582a105ee 0x11f415080950276) (w 0xa41f1836f0362 0x57c0aa40958256 0x8840e6860f0292 0xf8c16b82f50446))) (q (q (w 0x4ac061813b8122 0x25609a8095032e 0xd94256813f09ad 0x4ac01483e3012a) (w 0xc09f84bc812b 0x4d6126812b07c6 0x4ac06181970121 0xd640988654827f)) (q (w 0x4641988321064e 0xbec1d681f1027e 0x4d419d84d709be 0xf8c0cb809501fa) (w 0x6c423e40958052 0x4da098c3030233 0x11f4099861d0542 0x3f40d880c3032e)))) (q (q (q (w 0xf8c04a84e50262 0x72a04ac12b0052 0x3ec0ab817102de 0x30c0cb80910052) (w 0xa609580950766 0xecc06181970275 0xa42d380950256 0x40c13982c08053)) (q (w 0x36a04ac24d01fa 0xe1c1c483b906fa 0x4c1a085e70c06 0x12fc23e8647012a) (w 0xfec19d40958052 0x24204ac0950362 0xb40cb80fb02e2 0x73408540db812a))) (q (q (w 0xbbc014820e81f7 0x36c1508211023e 0x83a04ac3e3012a 0xb0c10740db82ea) (w 0xbd41b581d881fb 0xf5c0dd80fd07a6 0x118a07ec02907c6 0xee42d081038b3a)) (q (w 0xf8c07e820f0586 0xf8c28e80db0052 0x12fa07ec0950052 0x25407e802d005e) (w 0x2560b381d8805f 0x7341e883bb0122 0xb3c1f181970766 0x25400940fd873e)))))))) (q (q (q (q (q (q (q (w 0xeec12082a50986 0x16cc1e882170692 0xf8c16780fd073e 0x8041074013839a) (w 0x4e01483e30026 0xa6c31583450425 0xbc01483e30026 0xa84108801a8027)) (q (w 0x3aa04ac3e30037 0x191c1dc84b5073a 0x83c1f18013012a 0x6ec0ee40eb8052) (w 0x3ac26b813d07a6 0x4c25a83e30c8e 0x256014802f012a 0xbd404a82150c6d))) (q (q (w 0x25601483e30c8e 0xf8c04a801b08d5 0xd24081401b8052 0x7341f182d307a6) (w 0x40a04ac01308ba 0xee41e980150696 0x73404a820f0586 0xbc01483e308ba)) (q (w 0xd2c09e40958026 0xb0c1dc83d3002a 0xbc01483e3041e 0x5604a83d70376) (w 0x3ae16985f907a5 0xf5c0dd83e3002a 0x7340754015812a 0xf8c00d801501b6)))) (q (q (q (w 0x1844082401b8052 0x4c00d80150952 0x2ac15385da8027 0x4c016812f0c8e) (w 0x5601a80138052 0x30200dc06908f9 0xa6258801307c6 0xb62348147087d)) (q (w 0x169a034c01300d1 0x2741dc820f0692 0x7341f182d707a6 0xd3204ac0290026) (w 0x2ae0a1820907ee 0x50c05580890701 0x7341e9807f0172 0x8241f1801305ae))) (q (q (w 0x17fc0b140ab812a 0xbd411c821f005a 0x2741c4837f002a 0x11f41f1801305ae) (w 0xfdc055809500d2 0xa409782d7012a 0x28405283ee8027 0x186c00f8110802b)) (q (w 0x102420780150ac2 0x126200fc17701f2 0x1092014c013001a 0x934018402d8682) (w 0x1a602080928063 0xcfa049c3730201 0xd541c14095873a 0x28602080f4813b))))) (q (q (q (q (w 0x11f2052c1d70391 0xcc423e40ab82e2 0x30619a847c8173 0x11f206dc1a308f9) (w 0x45423e40498092 0x3d607f847c81d7 0xcf207cc123020d 0x48c02540fd8246)) (q (w 0x24609180908097 0xe2057c3e1015d 0x73432c40ff8082 0x6cc23241018772) (w 0x425841038006 0xdc0128092820b 0x3422d40378502 0xbec07a831e8127))) (q (q (w 0x78c14b40b98172 0x41e147837481eb 0x102a047c08f0521 0x254283410b83be) (w 0x744196834106da 0x4c0068496812b 0x6ec0ed843a8223 0x90c045850700ae)) (q (w 0xc0c26a405788b6 0x3ac04e8324822b 0x27617d80c106aa 0x1841c3838d01ad) (w 0xd5408d815500ba 0x129c05a83af044e 0x2ac04e822680bb 0x27602d820e80c3)))) (q (q (q (w 0xe2049c09308d9 0xef201cc03d0b0a 0x3dc29d403d80f2 0x31420480a680f3) (w 0x7ca005c00b002a 0x26c0704015817a 0x29e1d180f48137 0x119a062c37d07f1)) (q (w 0x36c25340d7808a 0x1ae04e806a81d7 0xc540e9859d003d 0x27c140829103d2) (w 0x22c066803f09e6 0xfe029806a803f 0x30c157801f0961 0x7e17283b301ae))) (q (q (w 0x42a029c28103a5 0x1ae042826b0736 0x14c2a6839305d2 0x12c406b808b003e) (w 0x14e181844c803f 0x1442d3806d09cd 0x18c2042c2b90576 0x21402885a7015e)) (q (w 0x7342a1807a810b 0xae41ca836280f7 0x2be15d84e6813b 0x274066c4b10996) (w 0xbaa04ec2b900e6 0xf742e28063060a 0x81206bc2b904ea 0x7341e88389045e)))))) (q (q (q (q (q (w 0xeac1ee83950572 0xa2411540f589c6 0x52c0a6824701d2 0xd240ec8669041e) (w 0x734080860f07a6 0x3d41ee83950572 0x14a07ac119013a 0x73408a811d0cd2)) (q (w 0xf741ca82b900aa 0x27406b80f50232 0x1ca029c4cb08ce 0x14e02980cd0572) (w 0x2200ac0150011 0x139202ac2b101c2 0x34c072405380a6 0x2940ec4073816e))) (q (q (w 0x13c0248066813b 0xeb42ea40498226 0x4c00684a4809f 0x139415085b880cf) (w 0x83a029c0530572 0xb2c02683870c1a 0x3a026c3ad07aa 0x6cc272400f8546)) (q (w 0x2dc14c405380a6 0x33605581d8814b 0x23a03dc0bf00f5 0x7c416240b18162) (w 0x1392007c2f1001e 0x91425940bf8232 0x14415084ca81a7 0x39602884ca81af)))) (q (q (q (w 0x2ea06bc0d709c9 0x1e205dc3ab0a7e 0x5dc086819d013e 0x5441e6826680f3) (w 0x69c26d8079092e 0x34c04583ab0006 0x1fc311827a80f3 0x11c05d809f0192)) (q (w 0x138c117807904aa 0x2ee04f861c80f3 0x14c05f807908cd 0x29a03cc0d709ca) (w 0x174c00280090562 0x1627280d70756 0x3f41db83c309f5 0x35c1d58053000a))) (q (q (w 0xe6400180bf00f2 0x5dc083400589ca 0x19bc0468150814f 0x125c17982d505ee) (w 0xfa40d384db014e 0x132c00383ab0006 0x139405f807901ae 0x2ec0474005800a)) (q (w 0xc23281a708b6 0x139405f80d7000a 0x134a002c4e50366 0x139419c80078842) (w 0x127203cc0bf000a 0xc0c291408d834e 0x494227408d811a 0xc741e380ed0376))))) (q (q (q (q (w 0x12bc04582c909c2 0x18c28a83e70006 0x22c258408f87ce 0x1c0478466814f) (w 0x4943168534811f 0xc7407684450592 0x69c22d8497078a 0x18c047808d07ce)) (q (w 0xf9c05f805300f2 0x132a029c4e5000a 0x1394029800706de 0x13940d980bf000a) (w 0x1e1bb827e800b 0x14e113854302d9 0x18e16883eb0621 0x12fa03cc1b308b9))) (q (q (w 0x12fa046c005087a 0xb442dc408f800a 0x236272808d054a 0x12fc1ab85830205) (w 0x12bc13985228177 0x12a403c80bf0006 0x1e604684e5000a 0xe0018651038d)) (q (w 0xc05f82730941 0x139403c80bf011e 0x1405d84e5034e 0x1d2001c0bf09ca) (w 0xecc04840058086 0xdcc27040438006 0xa601484c480eb 0x1e60e9801309cd)))) (q (q (q (w 0x10c420b809102b5 0xd840cb823305c6 0xb941d981d306be 0x12da046c00301ca) (w 0x3cc1f9408f8222 0xc404640918826 0x36c25040bb8006 0x10ac008407180e2)) (q (w 0x18e406480a30122 0xb9403880470a5e 0x2ec30880030002 0xfba038c08d01ca) (w 0x109c2288065003a 0x4411982b90376 0xd7c25883c307da 0xf0404080870002))) (q (q (w 0x2ec07282e50006 0x2200ec08d00e2 0x74271404f809e 0x24c009846c803b) (w 0x7600e84668027 0xc255801f0951 0xfac05a84be80cb 0x132c1fd801e80e3)) (q (w 0x12fc2738079003f 0x182043c003003a 0xa04001807507d6 0x272030c2e109a2) (w 0xb8426883eb0156 0xc14080750182 0x21c00e803700c2 0x21425740618006))))))) (q (q (q (q (q (q (w 0x4240f48580810f 0x3c40ed81290a82 0xe741a081610506 0x10c030408d808e) (w 0x24403d801c8123 0x14a03dc4e7097e 0x59402e4053813e 0xb4402980c900fe)) (q (w 0x134411b804707d6 0xa0403a819705c2 0xbec19680230006 0x18401b801d0086) (w 0xc03d828100ea 0x55c1f5805c8047 0x65c01184d9025a 0x7417084d10086))) (q (q (w 0x8dc03a8061008e 0x1ec1408003006e 0x175403980088047 0x134c1d682550172) (w 0x1242284037897e 0x175403980050012 0x92c1d682b90312 0x12fc1e183ed0602)) (q (w 0x1601b83c103fa 0x153415d839300d5 0x136c00280650116 0x160e980230996) (w 0xba4173824b04f9 0x12fc1e18375075a 0x21424b403782ee 0x136c01b81d28093)))) (q (q (q (w 0x1626580050046 0x33201bc19703a5 0x81c258801707d6 0x74c002801d097e) (w 0x10f4002c0370086 0xfac0558524802f 0x7400b83c107da 0x10b400840178046)) (q (w 0x4056852f071e 0x64400840378006 0x421e82e5006e 0x140018023002e) (w 0x12fc00f84e6800b 0xf5a00bc003003a 0xbc03884b70a4a 0x15a00fc0ab07d6))) (q (q (w 0x3407d808f05ae 0x7c075801d07d6 0x3600b84bf003a 0x2041c7853104a5) (w 0xc5c174819b018e 0x132c1e181fd021e 0x36006800503a6 0x2d405385250851)) (q (w 0x12fc0e983eb0156 0x14308801d001a 0x1428a81d2801b 0x119c0028611001a) (w 0x3601484b8800b 0x9541be80e10029 0x5e01884be802b 0x1200ec0790995))))) (q (q (q (q (w 0x2c4002401f808a 0xa604384c88047 0xa2017c0850961 0x1454002829f0546) (w 0x126a00fc01f0046 0x8c151829f0092 0x169200fc005003e 0xeb4002829f04aa)) (q (w 0x3c265802f003e 0x140d28005003e 0x5e0018017001f 0x49c01f823b041d) (w 0x3c25f401f819e 0x138a011c2e1001f 0x1401184cb00c6 0xd7c15c85be8053))) (q (q (w 0x132c15380290786 0x1600b80050046 0xc0028105001d 0x33c093820e8007) (w 0x3e0018034800b 0x6a00bc0030079 0x5940ec401b8006 0x8e00182d103da)) (q (w 0x37407f83850029 0x1a429382dd0032 0x78c02740298006 0x2f40c6402f84aa) (w 0x6403e8055000a 0x22018c00305ba 0x78c127803300fa 0xc03b83b104aa)))) (q (q (q (w 0x1192019c00301ba 0x29401740358a2a 0x9540ed81ff03d2 0x11a401a80dd075a) (w 0x116a01ac00307f6 0x6c27380350066 0x4c2304033801e 0x139a009c00f0066)) (q (w 0x3c4014402d805a 0x372019c1cd07e2 0xc26e843703b6 0x504184804c806b) (w 0x38c01481e1060e 0x16416e801901ba 0x73401980350006 0xd1c2514029808e))) (q (q (w 0xa400181a101ba 0x4c273802d008e 0xe1c06a40298036 0x7342bd850907a6) (w 0xd041f880f107c2 0x23426480d10006 0x6c009802901f6 0x112a009c00309ce)) (q (w 0x26426681470062 0x1482018c0030056 0x76c0178541016e 0x139a017c3ad04aa) (w 0x4c014801b0062 0x76c16e81208027 0xecc1568047086e 0x6c01684c105ca)))))) (q (q (q (q (w 0x139c012801308be 0x4c0068003001e 0x682006c4e7004a 0x28413b40258006) (w 0x6404c85170c6a 0x64003800305ba 0x19c156800305ba 0x4c006800f09da)) (q (w 0x3600181ac800f 0xa2c02f4007800e 0x5413180c50012 0xf0c15c806f0136) (w 0x33c03e8255000e 0x8a007c0030032 0x4e00183eb0032 0x1600181ed0009))) (q (q (w 0xc7a00ac00304d1 0x2a011c0030112 0x2e18e80cb0336 0x14540f6800f0979) (w 0xbf4005400f8006 0x22005c003008e 0x5c06c8139022e 0x7b428d80c501be)) (q (w 0x8c07380590032 0xeb404b82fb065a 0x9c07440098006 0x1400f805b0096) (w 0x112400c81ed02e6 0x8c06180ed0012 0x1600182fb065a 0x1400480130971)))) (q (q (q (w 0x1372002c00f0016 0xf2c03740098a2a 0x240018007005e 0x132a002c0050982) (w 0x1412280030056 0x1600a801b097e 0x132a004c2e50879 0x2600484e30026)) (q (w 0x3bc202841b0021 0x11c0a380cb048a 0x2a400d82610012 0x12840038015000a) (w 0x1e2588005804a 0x1c15c806d015d 0x145426d40098c62 0x6c00483e1012a))) (q (q (w 0x2602884a1000a 0x62005c00303d9 0xc0de400f8006 0x4e00180408023) (w 0x8200bc0030165 0xc07f40198006 0xe0018038803f 0x72010c0090995)) (w 0x10ba00ec2810012 0xfb417180110832 0x24140801d0782 0x47))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(1,1098999267975381125),(2,1876181),(3,1876052),(4,15369420897),(5,189),(6,249),(7,1745045),(8,2588733),(9,2007253),(10,24),(11,1026941675615436988),(12,1026874047126118425),(13,40),(14,125908511277180),(15,959370086669648020),(16,15369765046),(17,15369691318),(18,183),(29,30238717452295),(60,15100510294),(65,1824004580007124998),(124,1026915284114505769),(130,14228070487),(163,7583637521),(259,132506252402901),(398,22542136057876),(502,2064444),(515,3318049),(665,140753663434968),(723,1867861),(793,1013430876867567824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2693871,get4 s2693871 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2693871 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0xfac06182ab0a65 0x84011800d000a 0x20a010c4e3002a 0x101c077831d0076) (w 0x8c20e80108047 0x1c0a3801507da 0x741e0801b0012 0x1392003c4bf0042)) (q (w 0x340028007020a 0x52002c0250942 0x132c00d80050032 0x12c2003c4cb05c2) (w 0x169a004c007040e 0x138c25f8009000a 0x7c0a080f88013 0x38c00b83910006))) (q (q (w 0x4c168800f0016 0x42588007000a 0x139400d80090003 0x1e40034003801a) (w 0x18cc2d384b08013 0xf0c15c835f045a 0x140018009000e 0x400d4003897e)) (w 0x684e50006 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h33 h36 h44 h52 h53 h58 h59 h63 h64 h78 h80 h92 h96 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u22 := (R u53 (R u21 Z1048 21) 53)
  have u23 := (R u53 (R u21 Z1052 21) 53)
  have u29 := (R u53 (R u21 Z1057 21) 53)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u53 (R u37 Z1876 37) 53)
  have u39 := (R u53 (R u37 Z1880 37) 53)
  have u45 := (R u53 (R u37 Z1885 37) 53)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u53 (R u37 (R u21 Z2710 21) 37) 53)
  have u55 := (R u53 (R u37 (R u21 Z2716 21) 37) 53)
  have u49 := (R u53 (R u37 (R u21 Z2719 21) 37) 53)
  have u61 := (R u53 (R u37 (R u21 Z2720 21) 37) 53)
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
  have u79 := (R u53 (R Z3975 u15 15) 53)
  have u17 := (R u53 Z4005 53)
  have u81 := (R u53 Z4007 53)
  have u97 := (R u53 Z4093 53)
  have u47 := (R (R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64) u191 191)
  have u31 := (R (R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64) u191 191)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u95 := (R u31 Z1553 31)
  have u111 := (R u47 Z2382 47)
  have good : Claims4 f s2693871 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R u36 Z1840 36) u44 44) u164 164),Z3417,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z462,Z2170,Z4032,Z462⟩,⟨Z927,(R (R (R (R (R Z2563 u49 49) u52 52) u54 54) u58 58) u178 178),Z927,Z927⟩,⟨(R u121 Z1271 121),(R u121 Z2936 121),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z99 1),(R u101 Z1987 101),Z3612,(R u1 Z99 1)⟩,⟨Z515,Z2255,(R u53 Z4059 53),Z515⟩,⟨(R Z983 u81 81),Z2641,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R u121 Z2979 121),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩⟩,⟨⟨Z158,Z2053,Z3900,Z158⟩,⟨Z562,Z2356,Z4129,Z562⟩,⟨(R u85 Z1108 85),Z2790,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u96 Z1530 96),Z3158,(R u96 Z1530 96),(R u96 Z1530 96)⟩⟩,⟨⟨(R u79 Z346 79),Z2117,Z3931,(R u79 Z346 79)⟩,⟨(R (R u78 Z721 78) u80 80),(R u63 (R u47 Z2388 47) 63),Z4152,(R (R u78 Z721 78) u80 80)⟩,⟨Z1215,(R (R (R (R (R Z2881 u52 52) u54 54) u55 55) u64 64) u184 184),Z1215,Z1215⟩,⟨Z1755,(R u96 Z3305 96),Z1755,Z1755⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u101 Z1889 101),Z3488,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z474,Z2205,Z4041,Z474⟩,⟨Z936,Z2586,Z936,Z936⟩,⟨Z1305,(R u121 Z2940 121),Z1305,Z1305⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z2000 101),Z3743,(R u65 Z117 65)⟩,⟨Z522,(R Z2271 u100 100),Z4114,Z522⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2645,(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R u121 Z3027 121),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩⟩,⟨⟨Z179,(R Z2063 u100 100),Z3908,Z179⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z2362 78),Z4134,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1156 85),Z2796,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z3192,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩⟩,⟨⟨(R Z403 u80 80),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3936,(R Z403 u80 80)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u47 Z2439 47),Z4162,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1221,Z2897,Z1221,Z1221⟩,⟨Z1765,(R u96 Z3309 96),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 Z1932 101),Z3500,(R u65 Z65 65)⟩,⟨(R u78 Z492 78),(R Z2218 u111 111),Z4046,(R u78 Z492 78)⟩,⟨(R (R Z959 u17 17) u23 23),Z2592,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2944 121),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z128 65),(R u36 Z2029 36),Z3754,(R u65 Z128 65)⟩,⟨(R u79 Z545 79),(R u101 Z2310 101),(R u53 Z4118 53),(R u79 Z545 79)⟩,⟨(R u92 Z1020 92),Z2677,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R u121 Z3041 121),(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z2080 57),(R u53 Z3912 53),(R u78 Z287 78)⟩,⟨(R (R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29) u45 45),(R u78 Z2368 78),Z4139,(R (R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29) u45 45)⟩,⟨(R u85 Z1168 85),(R Z2804 u117 117),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R u78 Z1546 78),Z3207,(R u78 Z1546 78),(R u78 Z1546 78)⟩⟩,⟨⟨(R Z429 u137 137),Z2154,Z4018,(R Z429 u137 137)⟩,⟨Z883,(R (R Z2483 u80 80) u111 111),Z883,Z883⟩,⟨(R u96 Z1226 96),Z2911,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z1808,Z3318,Z1808,Z1808⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u101 Z1937 101),Z3559,(R u65 Z70 65)⟩,⟨(R u78 Z502 78),(R Z2222 u111 111),Z4055,(R u78 Z502 78)⟩,⟨Z972,(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z972,Z972⟩,⟨(R u31 Z1353 31),(R u121 Z2975 121),(R u31 Z1353 31),(R u31 Z1353 31)⟩⟩,⟨⟨Z149,Z2046,Z3854,Z149⟩,⟨Z554,Z2329,Z4124,Z554⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2684,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u85 Z1493 85),(R u121 Z3137 121),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨(R u79 Z334 79),(R u121 Z2100 121),Z3923,(R u79 Z334 79)⟩,⟨(R u78 Z651 78),Z2372,Z4146,(R u78 Z651 78)⟩,⟨Z1201,Z2851,Z1201,Z1201⟩,⟨(R u96 (R (R Z1656 u80 80) u95 95) 96),Z3301,(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u96 (R (R Z1656 u80 80) u95 95) 96)⟩⟩,⟨⟨(R u65 Z449 65),Z2166,Z4026,(R u65 Z449 65)⟩,⟨(R (R Z906 u17 17) u22 22),(R Z2487 u80 80),(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,⟨(R u57 Z1251 57),(R u121 Z2932 121),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z1814 u97 97) u100 100),Z3325,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3443,(R u65 Z19 65)⟩,⟨Z463,(R u47 Z2188 47),Z4034,Z463⟩,⟨Z929,(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178),Z929,Z929⟩,⟨(R u121 Z1280 121),(R u121 Z2937 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z102 1),(R u101 Z1988 101),Z3613,(R u1 Z102 1)⟩,⟨Z516,Z2256,Z4061,Z516⟩,⟨Z989,Z2642,Z989,Z989⟩,⟨(R u96 (R u92 Z1425 92) 96),(R u121 Z2980 121),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩⟩,⟨⟨(R u36 Z159 36),(R Z2058 u100 100),Z3901,(R u36 Z159 36)⟩,⟨Z565,Z2358,Z4130,Z565⟩,⟨(R u85 Z1109 85),Z2792,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u78 Z1536 78),(R (R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64) u190 190),(R u78 Z1536 78),(R u78 Z1536 78)⟩⟩,⟨⟨(R Z349 u69 69),Z2126,Z3932,(R Z349 u69 69)⟩,⟨(R (R u78 Z723 78) u80 80),(R u47 (R (R (R Z2404 u15 15) u39 39) u45 45) 47),(R u53 Z4154 53),(R (R u78 Z723 78) u80 80)⟩,⟨(R u96 Z1216 96),(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z1758,(R u96 Z3306 96),Z1758,Z1758⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1891 101),Z3495,(R u1 Z37 1)⟩,⟨Z475,Z2206,Z4042,Z475⟩,⟨Z944,Z2588,Z944,Z944⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2941 121),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z118 65),(R Z2009 u111 111),Z3745,(R u65 Z118 65)⟩,⟨Z528,(R Z2273 u100 100),Z4115,Z528⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2646,(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u96 (R u92 Z1432 92) 96),(R u121 Z3028 121),(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩⟩,⟨⟨(R Z191 u100 100),Z2064,Z3909,(R Z191 u100 100)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z2365 78),(R u53 Z4135 53),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1158 85),Z2797,(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨(R u96 Z1541 96),Z3193,(R u96 Z1541 96),(R u96 Z1541 96)⟩⟩,⟨⟨(R Z404 u80 80),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3937,(R Z404 u80 80)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u47 Z2444 47),Z4163,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u96 Z1222 96),Z2901,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u36 Z1773 36),(R u96 Z3310 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u101 Z1933 101),Z3501,(R u65 Z67 65)⟩,⟨Z495,(R Z2219 u111 111),Z4047,Z495⟩,⟨(R (R Z962 u17 17) u23 23),Z2594,(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,⟨(R u92 Z1325 92),(R u121 Z2945 121),(R u92 Z1325 92),(R u92 Z1325 92)⟩⟩,⟨⟨(R u65 Z129 65),(R u36 Z2030 36),Z3756,(R u65 Z129 65)⟩,⟨Z547,(R u101 Z2320 101),Z4120,Z547⟩,⟨Z1038,Z2678,Z1038,Z1038⟩,⟨(R u96 (R u92 Z1439 92) 96),Z3052,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z2086 u33 33) u45 45),Z3915,(R u78 Z288 78)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2369,(R u53 Z4142 53),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1171 85),Z2838,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨(R (R u31 (R (R (R Z1574 u15 15) u23 23) u29 29) 31) u32 32),Z3208,(R (R u31 (R (R (R Z1574 u15 15) u23 23) u29 29) 31) u32 32),(R (R u31 (R (R (R Z1574 u15 15) u23 23) u29 29) 31) u32 32)⟩⟩,⟨⟨(R u65 Z434 65),Z2161,Z4023,(R u65 Z434 65)⟩,⟨Z897,(R (R Z2484 u80 80) u111 111),Z897,Z897⟩,⟨(R u96 Z1228 96),(R u57 Z2928 57),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z1809,Z3321,Z1809,Z1809⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u101 Z1938 101),Z3599,(R u65 Z71 65)⟩,⟨(R u78 Z503 78),Z2250,Z4056,(R u78 Z503 78)⟩,⟨Z980,Z2630,Z980,Z980⟩,⟨(R u31 Z1358 31),(R u121 Z2976 121),(R u31 Z1358 31),(R u31 Z1358 31)⟩⟩,⟨⟨(R u36 Z150 36),Z2047,Z3866,(R u36 Z150 36)⟩,⟨(R u79 Z555 79),Z2341,Z4125,(R u79 Z555 79)⟩,⟨(R u85 Z1103 85),Z2686,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1500,(R u121 Z3138 121),Z1500,Z1500⟩⟩,⟨⟨(R u79 Z335 79),(R u121 Z2102 121),Z3924,(R u79 Z335 79)⟩,⟨(R u79 Z660 79),(R u78 Z2373 78),(R u53 Z4148 53),(R u79 Z660 79)⟩,⟨(R (R (R Z1203 u22 22) u23 23) u32 32),(R (R Z2856 u117 117) u127 127),(R (R (R Z1203 u22 22) u23 23) u32 32),(R (R (R Z1203 u22 22) u23 23) u32 32)⟩,⟨Z1712,Z3302,Z1712,Z1712⟩⟩,⟨⟨(R u65 Z450 65),Z2167,Z4027,(R u65 Z450 65)⟩,⟨(R (R Z908 u17 17) u22 22),(R u121 Z2516 121),(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,⟨(R (R Z1256 u17 17) u29 29),(R u121 Z2933 121),(R (R Z1256 u17 17) u29 29),(R (R Z1256 u17 17) u29 29)⟩,⟨(R u36 Z1819 36),Z3327,(R u36 Z1819 36),(R u36 Z1819 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3470,(R u65 Z21 65)⟩,⟨Z469,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4039,Z469⟩,⟨(R Z930 u81 81),Z2579,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1282 u81 81),(R u121 Z2938 121),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 Z1996 101),Z3706,(R u1 Z104 1)⟩,⟨Z520,Z2261,Z4062,Z520⟩,⟨Z992,Z2643,Z992,Z992⟩,⟨(R u96 (R u92 Z1426 92) 96),(R u121 Z2981 121),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩⟩,⟨⟨(R u36 Z160 36),(R Z2060 u100 100),Z3902,(R u36 Z160 36)⟩,⟨Z567,(R u78 Z2359 78),Z4131,Z567⟩,⟨(R u85 Z1111 85),Z2793,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64) u190 190),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩⟩,⟨⟨(R Z375 u136 136),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3933,(R Z375 u136 136)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2435,(R u53 Z4156 53),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1217 96),(R (R (R (R Z2885 u52 52) u54 54) u64 64) u184 184),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z1760 u97 97) u100 100),Z3307,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z1895 101),Z3496,(R u1 Z43 1)⟩,⟨(R Z484 u14 14),Z2211,Z4043,(R Z484 u14 14)⟩,⟨Z945,Z2589,Z945,Z945⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2942 121),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z126 65),Z2011,Z3749,(R u65 Z126 65)⟩,⟨Z532,(R Z2274 u100 100),Z4116,Z532⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2674,(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R u121 Z3039 121),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩⟩,⟨⟨(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),(R u57 Z2067 57),Z3910,(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2366,Z4137,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1159 85),(R Z2802 u117 117),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z3205,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩⟩,⟨⟨(R Z405 u80 80),Z2145,Z3938,(R Z405 u80 80)⟩,⟨Z795,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4165,Z795⟩,⟨(R u96 Z1223 96),Z2907,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u36 Z1774 36),(R Z3311 u127 127),(R u36 Z1774 36),(R u36 Z1774 36)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u101 Z1934 101),Z3505,(R u65 Z68 65)⟩,⟨(R u78 Z496 78),Z2220,Z4048,(R u78 Z496 78)⟩,⟨Z969,(R (R (R (R (R Z2615 u49 49) u52 52) u55 55) u59 59) u179 179),Z969,Z969⟩,⟨Z1339,(R u121 Z2973 121),Z1339,Z1339⟩⟩,⟨⟨(R u65 Z130 65),Z2031,Z3757,(R u65 Z130 65)⟩,⟨(R u79 Z550 79),(R u101 Z2322 101),Z4121,(R u79 Z550 79)⟩,⟨(R u85 Z1060 85),Z2680,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u92 Z1444 92),(R u92 Z3098 92),(R u92 Z1444 92),(R u92 Z1444 92)⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z2093 121),Z3916,(R Z296 u69 69)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z2370 78),Z4144,(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1180 u95 95),Z2839,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u96 (R u92 Z1643 92) 96),Z3209,(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩⟩,⟨⟨(R u65 Z443 65),Z2164,Z4024,(R u65 Z443 65)⟩,⟨Z898,(R (R Z2485 u80 80) u111 111),Z898,Z898⟩,⟨Z1235,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185),Z1235,Z1235⟩,⟨Z1811,Z3322,Z1811,Z1811⟩⟩⟩,⟨⟨⟨Z88,(R u101 Z1941 101),Z3603,Z88⟩,⟨(R u78 Z504 78),Z2252,Z4057,(R u78 Z504 78)⟩,⟨Z981,Z2636,Z981,Z981⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2977 121),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z155,Z2051,Z3868,Z155⟩,⟨(R u79 Z556 79),(R (R (R Z2351 u14 14) u38 38) u45 45),Z4126,(R u79 Z556 79)⟩,⟨(R u85 Z1106 85),(R Z2696 u100 100),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R (R (R (R Z1521 u14 14) u22 22) u29 29) u32 32),(R u121 Z3150 121),(R (R (R (R Z1521 u14 14) u22 22) u29 29) u32 32),(R (R (R (R Z1521 u14 14) u22 22) u29 29) u32 32)⟩⟩,⟨⟨(R u79 Z343 79),(R u121 Z2106 121),Z3929,(R u79 Z343 79)⟩,⟨(R (R u78 Z718 78) u80 80),(R u78 Z2374 78),Z4150,(R (R u78 Z718 78) u80 80)⟩,⟨(R (R (R Z1206 u22 22) u23 23) u32 32),Z2859,(R (R (R Z1206 u22 22) u23 23) u32 32),(R (R (R Z1206 u22 22) u23 23) u32 32)⟩,⟨(R u36 Z1726 36),(R u96 Z3303 96),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨Z455,Z2168,(R u53 Z4028 53),Z455⟩,⟨Z922,Z2541,Z922,Z922⟩,⟨(R u121 Z1265 121),(R u121 Z2934 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z1822 36),Z3328,(R u36 Z1822 36),(R u36 Z1822 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3473,(R u65 Z25 65)⟩,⟨Z473,Z2198,Z4040,Z473⟩,⟨(R Z932 u81 81),Z2583,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1288,(R u121 Z2939 121),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z116 65),(R u101 Z1997 101),Z3742,(R u65 Z116 65)⟩,⟨Z521,Z2262,Z4063,Z521⟩,⟨Z1001,Z2644,Z1001,Z1001⟩,⟨(R u96 (R u92 Z1427 92) 96),(R u121 Z2982 121),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩⟩,⟨⟨(R u36 Z161 36),(R Z2062 u100 100),Z3907,(R u36 Z161 36)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z2361,Z4133,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1112 85),Z2794,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u96 Z1539 96),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u96 Z1539 96),(R u96 Z1539 96)⟩⟩,⟨⟨(R Z400 u80 80),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u53 Z3934 53),(R Z400 u80 80)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u47 Z2437 47),(R u53 Z4158 53),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u96 Z1219 96),Z2889,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R (R Z1761 u97 97) u100 100),(R u96 Z3308 96),(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3498,(R u65 Z62 65)⟩,⟨(R u78 Z491 78),(R Z2217 u111 111),(R u53 Z4044 53),(R u78 Z491 78)⟩,⟨Z956,Z2591,Z956,Z956⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2943 121),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z127 65),(R u36 Z2028 36),Z3752,(R u65 Z127 65)⟩,⟨Z542,(R Z2275 u100 100),Z4117,Z542⟩,⟨(R u92 Z1017 92),Z2675,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u96 (R u92 Z1437 92) 96),(R u121 Z3040 121),(R u96 (R u92 Z1437 92) 96),(R u96 (R u92 Z1437 92) 96)⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z2074 57),Z3911,(R u78 Z284 78)⟩,⟨(R Z613 u80 80),Z2367,Z4138,(R Z613 u80 80)⟩,⟨(R u85 Z1167 85),(R Z2803 u117 117),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨(R u78 Z1545 78),Z3206,(R u78 Z1545 78),(R u78 Z1545 78)⟩⟩,⟨⟨(R u1 Z408 1),Z2152,Z4017,(R u1 Z408 1)⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R Z2482 u111 111),(R (R (R Z801 u14 14) u15 15) u32 32),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1225 96),Z2910,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u36 Z1775 36),Z3317,(R u36 Z1775 36),(R u36 Z1775 36)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u101 Z1936 101),Z3548,(R u65 Z69 65)⟩,⟨(R u78 Z498 78),(R Z2221 u111 111),Z4054,(R u78 Z498 78)⟩,⟨Z971,(R (R (R (R (R Z2616 u49 49) u52 52) u55 55) u59 59) u179 179),Z971,Z971⟩,⟨Z1341,(R u121 Z2974 121),Z1341,Z1341⟩⟩,⟨⟨Z139,Z2045,Z3823,Z139⟩,⟨(R u79 Z551 79),(R Z2325 u111 111),Z4122,(R u79 Z551 79)⟩,⟨(R u85 Z1066 85),Z2682,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u85 Z1490 85),Z3099,(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u121 Z2096 121),Z3922,(R u79 Z331 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z2371 78),Z4145,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1182,Z2842,Z1182,Z1182⟩,⟨(R u96 (R u92 Z1645 92) 96),Z3210,(R u96 (R u92 Z1645 92) 96),(R u96 (R u92 Z1645 92) 96)⟩⟩,⟨⟨(R u65 Z446 65),Z2165,Z4025,(R u65 Z446 65)⟩,⟨Z899,(R (R Z2486 u80 80) u111 111),Z899,Z899⟩,⟨(R u57 Z1239 57),(R u121 Z2931 121),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z1813 u97 97) u100 100),Z3323,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u101 Z1985 101),Z3606,(R u1 Z91 1)⟩,⟨Z512,Z2253,Z4058,Z512⟩,⟨Z982,Z2639,Z982,Z982⟩,⟨(R Z1393 u95 95),(R u121 Z2978 121),(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩,⟨⟨(R u36 Z156 36),Z2052,Z3895,(R u36 Z156 36)⟩,⟨(R u79 Z557 79),(R (R (R Z2353 u14 14) u38 38) u45 45),(R u53 Z4127 53),(R u79 Z557 79)⟩,⟨(R u85 Z1107 85),(R Z2698 u100 100),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R (R Z3155 u117 117) u127 127),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩⟩,⟨⟨(R u79 Z344 79),(R Z2112 u97 97),Z3930,(R u79 Z344 79)⟩,⟨(R (R u78 Z720 78) u80 80),(R u78 Z2375 78),Z4151,(R (R u78 Z720 78) u80 80)⟩,⟨(R u96 Z1213 96),(R (R (R (R (R Z2880 u52 52) u54 54) u55 55) u64 64) u184 184),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u36 Z1727 36),Z3304,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨Z459,Z2169,Z4031,Z459⟩,⟨Z925,(R (R (R (R (R Z2562 u49 49) u52 52) u54 54) u58 58) u178 178),Z925,Z925⟩,⟨(R u121 Z1268 121),(R u121 Z2935 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z3376,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
