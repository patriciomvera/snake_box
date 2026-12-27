import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s2693847 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 106115288703145) (lf 136905372803303) (lf 3457383)) (node (lf 29138736029715) (lf 56630687948871) (lf 141303419347121) (lf 15302115428)) (node (lf 29139809902597) (lf 16174948497) (lf 141304224686305) (lf 1925187)) (node (lf 7449485359) (lf 16980353243) (lf 3408183) (lf 7449485359))) (node (node (lf 4630683653) (lf 1564859) (lf 893035) (lf 3391859)) (node (lf 18143619751945) (lf 1044949476048404616) (lf 2007251) (lf 1335403)) (node (lf 56628003282983) (lf 1531274456545771540) (lf 3326211) (lf 123159664394326)) (node (lf 35737416605737) (lf 123710025195679) (lf 3260741) (lf 35737416605737))) (node (node (lf 22541666164741) (lf 4362592315) (lf 110016824881924623630434348) (lf 3441023)) (node (lf 990879889287708812) (lf 7315497029) (lf 16443547861) (lf 138549740404776)) (node (lf 1333088032240467976) (lf 1843413) (lf 3424537) (lf 15301697636)) (node (lf 106114751766697) (lf 1876069) (lf 3473749) (lf 106114751766697))) (node (node (lf 113810124972175) (lf 581699) (lf 7449927727) (lf 105563317338136)) (node (lf 106113677910161) (lf 1712209) (lf 1711436586065690716) (lf 117660629778496)) (node (lf 1532079) (lf 14698569883) (lf 3457321) (lf 138554572243056)) (node (lf 837768498751226002) (lf 1892455) (lf 3473761) (lf 837768498751226002)))) (node (node (node (lf 1597573) (lf 136901614280857) (lf 136904835915945) (lf 3244397)) (node (lf 46730922074117) (lf 15503843527) (lf 9445818464107209818288) (lf 12080930868)) (node (lf 55528894275589) (lf 5704933395) (lf 141303956119745) (lf 2031811)) (node (lf 11879702695) (lf 139103053717709) (lf 3522871) (lf 11879702695))) (node (node (lf 11074183301) (lf 1532085) (lf 1941739) (lf 3187075)) (node (lf 153933775577096) (lf 1925325) (lf 2023603) (lf 2031779)) (node (lf 3154436103) (lf 9003002017000365523092) (lf 3457285) (lf 15772336214)) (node (lf 62126769446957) (lf 53332690051105) (lf 3293511) (lf 62126769446957))) (node (node (lf 9731907719) (lf 516155) (lf 139104127590605) (lf 10939924496)) (node (lf 8191210140627843072142) (lf 15906611405) (lf 16577781975) (lf 116560312827956)) (node (lf 101716705222823) (lf 16711852185) (lf 3195163) (lf 138553766936676)) (node (lf 106114751733905) (lf 1603340847750594628) (lf 3408215) (lf 106114751733905))) (node (node (lf 7674566190327676371080) (lf 1630403) (lf 132507191861423) (lf 117657945423896)) (node (lf 15101075617) (lf 53331750395921) (lf 208915598770268) (lf 131954281152576)) (node (lf 7315267629) (lf 68725987057755) (lf 3244331) (lf 7315267629)) (node (lf 169328347856916) (lf 1612345298024710182) (lf 3228003) (lf 169328347856916)))) (node (node (node (lf 1597587) (lf 136901614182553) (lf 132506789388457) (lf 3375473)) (node (lf 12147925139) (lf 1630405) (lf 1007699) (lf 14227767331)) (node (lf 125905424130181) (lf 14698586323) (lf 1157563658807279808) (lf 123159530176596)) (node (lf 16040452263) (lf 1826911) (lf 3408193) (lf 16040452263))) (node (node (lf 4764803079) (lf 16980123829) (lf 1941613) (lf 3416479)) (node (lf 10671579283) (lf 1794243) (lf 1859763) (lf 13087604776)) (node (lf 96218610196615) (lf 188022327492678) (lf 3178761) (lf 125359358771296)) (node (lf 62126769446929) (lf 1585320401457348640) (lf 3244363) (lf 62126769446929))) (node (node (lf 10268844169) (lf 1581121) (lf 9298226494919463764140) (lf 125353990062096)) (node (lf 53330676293657) (lf 6376005711) (lf 8389615707) (lf 12080472116)) (node (lf 8560118009301034123400) (lf 2039961) (lf 3293473) (lf 16644882534)) (node (lf 8855301943827497320592) (lf 1603340847750348836) (lf 3539287) (lf 8855301943827497320592))) (node (node (lf 7674638256168252833928) (lf 55531042086981) (lf 62129856946257) (lf 10201423896)) (node (lf 811043) (lf 16174948559) (lf 7449862207) (lf 14228676692)) (node (lf 15906250925) (lf 68725987057741) (lf 3309873) (lf 15906250925)) (node (lf 12148056213) (lf 9076870068535266394310) (lf 3391845) (lf 12148056213)))) (node (node (node (lf 2483101701) (lf 1531963) (lf 16712081641) (lf 3482023)) (node (lf 14295670933) (lf 1613961) (lf 679987) (lf 15033172003)) (node (lf 6641602578041397330052) (lf 8043744303020015894674) (lf 3227907) (lf 15772319828)) (node (lf 1450033) (lf 6510338135) (lf 3522881) (lf 1450033))) (node (node (lf 1122313) (lf 1482925) (lf 68727060930605) (lf 3539325)) (node (lf 1810593) (lf 6241787981) (lf 16712114389) (lf 126455112319016)) (node (lf 26940786663461) (lf 16711950551) (lf 3358995) (lf 131956428636256)) (node (lf 132503030849705) (lf 1859683) (lf 3211601) (lf 132503030849705))) (node (node (lf 11611021453) (lf 175926222913568) (lf 62129856897071) (lf 10604445720)) (node (lf 10805829785) (lf 16040730831) (lf 8255135803) (lf 138550545711156)) (node (lf 1417379) (lf 6376087635) (lf 3309863) (lf 2031851)) (node (lf 3557187603) (lf 8707908163813707907236) (lf 3318163) (lf 3557187603))) (node (node (lf 12013756563) (lf 15369609413) (lf 13577312605488510795824) (lf 138548666662936)) (node (lf 1859747) (lf 14027432081) (lf 210014103650366) (lf 15033983072)) (node (lf 15906218125) (lf 12839492372788973043788) (lf 3473717) (lf 15906218125)) (node (lf 20804255794) (lf 9076870068535266164902) (lf 3539301) (lf 20804255794))))) (node (node (node (node (lf 1106053) (lf 136902151184565) (lf 16175145191) (lf 3506535)) (node (lf 46730922074131) (lf 56630687883271) (lf 9445818464107210014928) (lf 2031774)) (node (lf 55528894308389) (lf 1728595) (lf 141304224686273) (lf 1597547)) (node (lf 4228243495) (lf 15101305045) (lf 3424567) (lf 4228243495))) (node (node (lf 4630814725) (lf 12550824091) (lf 909419) (lf 3539315)) (node (lf 1261025489527668744) (lf 745549) (lf 2056439) (lf 1925283)) (node (lf 2751782919) (lf 1531270608053633044) (lf 3350935) (lf 125358687682646)) (node (lf 26941055115281) (lf 123710025097375) (lf 3293509) (lf 26941055115281))) (node (node (lf 22541666230281) (lf 4362592303) (lf 139104396091621) (lf 3506559)) (node (lf 88521357582479) (lf 7315628109) (lf 16443547829) (lf 105565196386356)) (node (lf 1333091880732508168) (lf 16711950549) (lf 3473689) (lf 15772450916)) (node (lf 132503030833321) (lf 59930162520101) (lf 3490133) (lf 132503030833321))) (node (node (lf 1187857) (lf 680003) (lf 110620845065368920025317422) (lf 10201096216)) (node (lf 123708011454623) (lf 62128917192783) (lf 208915598884972) (lf 123158187999296)) (node (lf 1925295) (lf 9224371956933029675162) (lf 3522857) (lf 16913465468)) (node (lf 1482805) (lf 61029808136231) (lf 3490145) (lf 1482805)))) (node (node (node (lf 1335431) (lf 106115288604825) (lf 15638257833) (lf 3211631)) (node (lf 46732801155093) (lf 13893165191) (lf 9445818464106941382832) (lf 12886237248)) (node (lf 88253503491431971867082756) (lf 6107619411) (lf 141303419248833) (lf 16912449603)) (node (lf 12819243183) (lf 14832804045) (lf 3391803) (lf 12819243183))) (node (node (lf 13221798021) (lf 2072763) (lf 1958123) (lf 3219847)) (node (lf 1261025489527668744) (lf 1695939) (lf 2056419) (lf 16912769148)) (node (lf 6912598055) (lf 1761367) (lf 3514795) (lf 131955757547606)) (node (lf 35737416572945) (lf 53332689952801) (lf 3342663) (lf 35737416572945))) (node (node (lf 11342520455) (lf 516143) (lf 139104127590573) (lf 13087408144)) (node (lf 1318945) (lf 15906480269) (lf 9445854497302812360888) (lf 117659824472116)) (node (lf 8560118009301034123428) (lf 2040033) (lf 3277083) (lf 15435915366)) (node (lf 132504104607913) (lf 1603340847750594596) (lf 3424599) (lf 132504104607913))) (node (node (lf 7674638247921714299016) (lf 1728707) (lf 1080995317913600174) (lf 123155503644696)) (node (lf 303139) (lf 62128917192721) (lf 16980484317) (lf 16644571200)) (node (lf 7315234853) (lf 68725718605909) (lf 3309867) (lf 7315234853)) (node (lf 1387137825643986964) (lf 128108608413863) (lf 3309923) (lf 1387137825643986964)))) (node (node (node (lf 873787397950718084) (lf 864792845361676440) (lf 16712016101) (lf 3408241)) (node (lf 14295408787) (lf 1712327) (lf 1007667) (lf 14228414548)) (node (lf 125906229502117) (lf 14295916691) (lf 3162371) (lf 125358553464916)) (node (lf 16040583343) (lf 53332690034775) (lf 3440961) (lf 16040583343))) (node (node (lf 4765048839) (lf 1581229) (lf 68727060930661) (lf 3441021)) (node (lf 14698143899) (lf 1925339) (lf 9224480056518695862450) (lf 116559507521576)) (node (lf 127005338443943) (lf 188022797295686) (lf 3227913) (lf 126458870415456)) (node (lf 91882494582086001678942224) (lf 1585320401457250336) (lf 3260747) (lf 91882494582086001678942224))) (node (node (lf 11342585993) (lf 175926223028272) (lf 1957999) (lf 15771762704)) (node (lf 53330676293649) (lf 7449747535) (lf 8389615675) (lf 15772057652)) (node (lf 8560118009301034107016) (lf 1117015867253227672) (lf 3178789) (lf 138553901154406)) (node (lf 1466419) (lf 130307497681061) (lf 3490139) (lf 1466419))) (node (node (lf 1204243) (lf 55531042021381) (lf 62129856946225) (lf 15771828248)) (node (lf 1351843) (lf 14027448465) (lf 210014909087838) (lf 14362001475)) (node (lf 1417381) (lf 68725718556749) (lf 3375413) (lf 1417381)) (node (lf 9002839869819446395028) (lf 9076870068535266394278) (lf 3424613) (lf 9002839869819446395028)))) (node (node (node (lf 4630585349) (lf 4228341787) (lf 136905372803241) (lf 3506545)) (node (lf 118208171532435) (lf 1908945) (lf 1666398938913718322) (lf 15033720928)) (node (lf 8412490009117514285188) (lf 1744981) (lf 3252619) (lf 131955623329876)) (node (lf 35737416622121) (lf 6510338127) (lf 3547567) (lf 35737416622121))) (node (node (lf 13745036271623) (lf 2072757) (lf 68726792429645) (lf 3359103)) (node (lf 1220749) (lf 7315529805) (lf 16712114357) (lf 15771959336)) (node (lf 22542605918217) (lf 2040023) (lf 3277077) (lf 16644833376)) (node (lf 106114751783057) (lf 6913040483) (lf 3375445) (lf 106114751783057))) (node (node (lf 13758505101) (lf 17248559289) (lf 7584211023) (lf 10939990040)) (node (lf 10805829777) (lf 16040714439) (lf 16980599003) (lf 12885450816)) (node (lf 1532077) (lf 104576584825608357357961242) (lf 3375401) (lf 16912449643)) (node (lf 483379) (lf 9003056068993060733092) (lf 3375457) (lf 483379))) (node (node (lf 14161240211) (lf 15369674949) (lf 1657386792661942320) (lf 14228373588)) (node (lf 1351717) (lf 132505178579089) (lf 141304224751857) (lf 15301640259)) (node (lf 1433647) (lf 15101305051) (lf 3506485) (lf 1433647)) (node (lf 20804157478) (lf 132506789404901) (lf 3359079) (lf 20804157478))))) (node (node (node (node (lf 1204357) (lf 101716973658265) (lf 132506789404841) (lf 3539303)) (node (lf 46732801122323) (lf 12027664488512300269574) (lf 9445818464107210014896) (lf 16912728188)) (node (lf 55528088969221) (lf 5839167571) (lf 141304224555201) (lf 16107724912)) (node (lf 7449468967) (lf 15101305037) (lf 3473719) (lf 7449468967))) (node (node (lf 78582687194285503361908741) (lf 12953542837) (lf 876643) (lf 3252619)) (node (lf 153933775577108) (lf 12175328519692063703106) (lf 2023651) (lf 16107462768)) (node (lf 6912548903) (lf 12544200348022960848916) (lf 3416479) (lf 126458199326806)) (node (lf 62125695672361) (lf 1843297) (lf 3211591) (lf 62125695672361))) (node (node (lf 9739988966106397196292) (lf 532543) (lf 132507057823949) (lf 3539327)) (node (lf 7010483411371519295630) (lf 15906513101) (lf 16712130791) (lf 12080144436)) (node (lf 1333091880732491784) (lf 2040021) (lf 3490073) (lf 131956697071716)) (node (lf 106114751766673) (lf 55531981545509) (lf 3539285) (lf 106114751766673))) (node (node (lf 82209907429036952849055752) (lf 811075) (lf 132507192058063) (lf 13087473688)) (node (lf 12953329809) (lf 53331750412305) (lf 208915598884956) (lf 126456722931776)) (node (lf 1053944579064430754) (lf 1810525) (lf 3162411) (lf 1053944579064430754)) (node (lf 29140480991253) (lf 1612349146651181126) (lf 3514795) (lf 29140480991253)))) (node (node (node (lf 1597575) (lf 136902151184553) (lf 136905372803301) (lf 3285391)) (node (lf 46732801122309) (lf 15503909063) (lf 9445818463007429755056) (lf 1335363)) (node (lf 88255274414894044026257412) (lf 5839151123) (lf 1157563659344281792) (lf 16913031292)) (node (lf 12819226791) (lf 16980353237) (lf 3350935) (lf 12819226791))) (node (node (lf 1105927) (lf 12953493677) (lf 1925347) (lf 3375485)) (node (lf 155037179535378) (lf 1794255) (lf 2056371) (lf 98967321215016)) (node (lf 6912532487) (lf 1540282755446358086) (lf 3547567) (lf 16644751446)) (node (lf 62126769446953) (lf 53332555735073) (lf 3162443) (lf 62126769446953))) (node (node (lf 9731907717) (lf 106115691405471) (lf 8855504637150434525356) (lf 117657408552976)) (node (lf 35736342700049) (lf 1695823) (lf 2056315) (lf 123157382692916)) (node (lf 8560081976655523119240) (lf 1843353) (lf 3211553) (lf 15772467302)) (node (lf 132503030800529) (lf 1603336999258325028) (lf 3473751) (lf 132503030800529))) (node (node (lf 7674638256168252850316) (lf 1859779) (lf 1076488969238724782) (lf 125354526933016)) (node (lf 319523) (lf 12396644407632502292496) (lf 9445872513900345131228) (lf 138551351017536)) (node (lf 11879686309) (lf 53332555767885) (lf 3326251) (lf 11879686309)) (node (lf 169328347742228) (lf 127008828350631) (lf 3342691) (lf 169328347742228)))) (node (node (node (lf 1089541) (lf 1116994424494424216) (lf 136904835899561) (lf 3441009)) (node (lf 12147925125) (lf 1630345) (lf 811091) (lf 14362001443)) (node (lf 125905692565637) (lf 14430134419) (lf 3187075) (lf 126458065109076)) (node (lf 16040452239) (lf 6510338139) (lf 3473729) (lf 16040452239))) (node (node (lf 11208417415) (lf 16980123821) (lf 62129722662957) (lf 3473789)) (node (lf 14698111123) (lf 1053962173398220994) (lf 16980582645) (lf 117659019165736)) (node (lf 783718705347707014) (lf 1761493) (lf 3326217) (lf 15033262176)) (node (lf 106114751783081) (lf 1585320401323032608) (lf 3293515) (lf 106114751783081))) (node (node (lf 11342651529) (lf 175926223028256) (lf 7584211047) (lf 16644177936)) (node (lf 1297071879269580816) (lf 6375989319) (lf 1007707) (lf 131953475846196)) (node (lf 483375) (lf 1794139) (lf 3326245) (lf 16108052592)) (node (lf 434227) (lf 9003074085041039229124) (lf 3178845) (lf 434227))) (node (node (lf 10109185075051814354963) (lf 11953868503918561476612) (lf 1657386792662171728) (lf 131951596797976)) (node (lf 1368227) (lf 15101206733) (lf 210014909087806) (lf 14362894422)) (node (lf 15906218149) (lf 12839366271999406669900) (lf 3391797) (lf 15906218149)) (node (lf 4228276263) (lf 8781695141208057757862) (lf 3457381) (lf 4228276263)))) (node (node (node (lf 1409392645) (lf 8254906427) (lf 16175145129) (lf 3539313)) (node (lf 963853893275631750) (lf 1712265) (lf 2056437) (lf 15302156388)) (node (lf 1368103) (lf 51132995510293) (lf 3260675) (lf 16644735060)) (node (lf 26941189333009) (lf 6376087639) (lf 3178821) (lf 26941189333009))) (node (node (lf 22541666164743) (lf 2072749) (lf 68726792429613) (lf 3383707)) (node (lf 1810581) (lf 5436448781) (lf 16980549861) (lf 131952670539816)) (node (lf 26940786663433) (lf 1761433) (lf 3375385) (lf 138553498501216)) (node (lf 132504104607919) (lf 106993846205060452603936802) (lf 3391829) (lf 132504104607919))) (node (node (lf 87420906365063) (lf 9445602264933327044768) (lf 7584210991) (lf 92369177608216)) (node (lf 12953329823) (lf 16040845519) (lf 2072701) (lf 13087801408)) (node (lf 1925293) (lf 14967087323) (lf 3408169) (lf 16913358972)) (node (lf 417811) (lf 9003074083391570215076) (lf 3408225) (lf 417811))) (node (node (lf 7748434236364146507923) (lf 125908377182341) (lf 1657386792527724592) (lf 14362591318)) (node (lf 29140078370853) (lf 16175079633) (lf 141304224751841) (lf 15302418532)) (node (lf 3288719399) (lf 139103053766869) (lf 3522869) (lf 3288719399)) (node (lf 20804255782) (lf 136904835916005) (lf 3408231) (lf 20804255782))))) (node (node (node (node (lf 1335429) (lf 136901614280873) (lf 16712016103) (lf 3178861)) (node (lf 29138736029701) (lf 12027736546106338197510) (lf 8892402629997261095088) (lf 11275624488)) (node (lf 55528894341157) (lf 6107603027) (lf 141303956250817) (lf 2031683)) (node (lf 7449600047) (lf 16980386013) (lf 3506487) (lf 7449600047))) (node (node (lf 11074084997) (lf 1581243) (lf 1007723) (lf 3449251)) (node (lf 153933305774088) (lf 1679555) (lf 2023635) (lf 2031651)) (node (lf 56627600613383) (lf 1531274456545656852) (lf 3449251) (lf 14362173526)) (node (lf 35737416605713) (lf 53332690051153) (lf 3227975) (lf 35737416605713))) (node (node (lf 9740061023700435124228) (lf 4362592303) (lf 132507057823917) (lf 83572547584016)) (node (lf 8191210140627843104910) (lf 15906480325) (lf 16712130775) (lf 13087703092)) (node (lf 101716168335525) (lf 1745049) (lf 3522841) (lf 16644866148)) (node (lf 132503030833297) (lf 59930162274341) (lf 3359063) (lf 132503030833297))) (node (node (lf 6493974569610265067656) (lf 1614019) (lf 132507192058031) (lf 116558433779736)) (node (lf 15100813457) (lf 62128917192781) (lf 1711436586065690716) (lf 15772155968)) (node (lf 3288703013) (lf 53332555817045) (lf 3195179) (lf 3288703013)) (node (lf 169328347856932) (lf 1612349146651181094) (lf 3539297) (lf 169328347856932)))) (node (node (node (lf 1335443) (lf 136902151184537) (lf 16175145189) (lf 3309935)) (node (lf 10182981059645083369476) (lf 15503777927) (lf 1007715) (lf 1597603)) (node (lf 125906229469349) (lf 6107586579) (lf 1157563659344150720) (lf 117661971955796)) (node (lf 11745419407) (lf 16980353229) (lf 3375425) (lf 11745419407))) (node (node (lf 2617319431) (lf 1581237) (lf 2056427) (lf 3391869)) (node (lf 155037179789339) (lf 1925327) (lf 1859795) (lf 105564391079976)) (node (lf 88859811084653856798556166) (lf 188022797295698) (lf 3383707) (lf 138552827412566)) (node (lf 62125695639569) (lf 1585320401457348688) (lf 3195211) (lf 62125695639569))) (node (node (lf 11342520453) (lf 106115691307167) (lf 9298240007368015970476) (lf 123154966773776)) (node (lf 53328528744465) (lf 5436465223) (lf 1024123) (lf 125356405981236)) (node (lf 8560118005452542083208) (lf 16711950489) (lf 3244321) (lf 131956831289446)) (node (lf 132504104607889) (lf 13134568224772871192612) (lf 3490135) (lf 132504104607889))) (node (node (lf 7674638256168252850312) (lf 1613893) (lf 1974385) (lf 126454038577176)) (node (lf 417827) (lf 15101206735) (lf 8255168575) (lf 14227767363)) (node (lf 1450157) (lf 68725987057749) (lf 3211569) (lf 1450157)) (node (lf 12416622757) (lf 131407143297191) (lf 3375461) (lf 12416622757)))) (node (node (node (lf 1409359877) (lf 1116998273120665752) (lf 15638241449) (lf 3457393)) (node (lf 14295408773) (lf 1712325) (lf 811059) (lf 14362632278)) (node (lf 125906229436549) (lf 14698569875) (lf 3195139) (lf 14227955796)) (node (lf 8781505959783715618958) (lf 53332690001999) (lf 3506497) (lf 8781505959783715618958))) (node (node (lf 13356032135) (lf 2072769) (lf 68727060930637) (lf 3506557)) (node (lf 1269901) (lf 5436448837) (lf 16712114405) (lf 123156577386536)) (node (lf 1384489) (lf 1843415) (lf 3522833) (lf 15772418144)) (node (lf 97318524493969) (lf 9445746397716005126304) (lf 3342667) (lf 97318524493969))) (node (node (lf 9731940485) (lf 1441187619047604256) (lf 62129856897103) (lf 138548129792016)) (node (lf 1297089473536073744) (lf 7449731143) (lf 1007675) (lf 16644472884)) (node (lf 10994736881380318609442) (lf 6376104027) (lf 3211559) (lf 2031723)) (node (lf 3959857203) (lf 9003074085041039229092) (lf 3277149) (lf 3959857203))) (node (node (lf 10403111059) (lf 11953940561512599404548) (lf 1657386792662171696) (lf 16644243480)) (node (lf 1466531) (lf 16174948557) (lf 210014908956734) (lf 15033172035)) (node (lf 1941677) (lf 12839492374438441861196) (lf 3424565) (lf 1941677)) (node (lf 170428463464486) (lf 9076843046387410583718) (lf 3506533) (lf 170428463464486)))) (node (node (node (lf 2483200005) (lf 11585104751532957909018) (lf 16712016041) (lf 3359091)) (node (lf 1253401) (lf 1908873) (lf 2007267) (lf 15436374118)) (node (lf 3154452519) (lf 1531274456545771588) (lf 3293443) (lf 138552693194836)) (node (lf 62125695688745) (lf 6376054863) (lf 3227973) (lf 62125695688745))) (node (node (lf 13745036271621) (lf 4362592315) (lf 110016382146554406048989228) (lf 3408255)) (node (lf 1810573) (lf 6241755205) (lf 16980549813) (lf 16644374568)) (node (lf 1333091880732508196) (lf 16711868569) (lf 3408153) (lf 126459138850916)) (node (lf 132503030849681) (lf 15504023779) (lf 3424597) (lf 132503030849681))) (node (node (lf 96217938927759) (lf 565315) (lf 7449927759) (lf 98966247473176)) (node (lf 15100813471) (lf 8781650092566125265038) (lf 68727732019293) (lf 116561118134336)) (node (lf 1433763) (lf 14967070931) (lf 3424553) (lf 16644964464)) (node (lf 12148170899) (lf 9003074085041038983332) (lf 3440993) (lf 12148170899))) (node (node (lf 1220629) (lf 1630279) (lf 141303419363565) (lf 15033679968)) (node (lf 55528357437477) (lf 15101206673) (lf 141304224751809) (lf 15436636262)) (node (lf 4228259887) (lf 14832853205) (lf 3359031) (lf 4228259887)) (node (lf 170428463464486) (lf 15638257893) (lf 3424615) (lf 170428463464486))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9614083970659 0x13da2efc6270bbd 0xc141974767899e 0x1dae24884f68ed3) (w 0x184c3b6c6310be1 0x75404581e88edf 0x1dce31e85c68ee3 0x14f43bac63d0afd)) (q (w 0x75405281f90eef 0x18c431747798116 0x13843bec5dd0ef7 0xf7a3c0c3b10eff) (w 0x13d21ecc3d9093e 0x1dcc29e43df88aa 0x13dc24981f88f07 0x14ac32085870f0b))) (q (q (w 0x1e1e2e585cf0a4e 0x7e23c4c499065d 0xc14190478b83aa 0x1e3e31e863a8f1b) (w 0x1dec30947918c5a 0x1aba3c9c47509c2 0x1b8a3cac6eb0422 0x1bb23cbc4ff09fa)) (q (w 0x1e5e3cb873d0a12 0x936126824f02c9 0x1b5c3ccc3450d91 0x1bac1a286de8f37) (w 0xd441a3871c8f3b 0x1e861a286668f3f 0x1cea3d1c79f0cee 0x1e9e1a887a5869a)))) (q (q (q (w 0x1e9c33b834b0cd5 0x171c31e85ba8f53 0x1a0c07186ea8f57 0x18c42c840e38e76) (w 0x1ebe10787948f5b 0x1afa3d8c62b0b5d 0x82e3ca87af0416 0x18ec3cac63d0bb5)) (q (w 0x14bc30f849a8f5f 0x81410486be8c3f 0x1ece3138576840b 0x1ed630086190b99) (w 0x16f23dbc7750ae5 0x1eee2ee87b98c62 0xcb43cac7950b8d 0x178e2f285e28f7b))) (q (q (w 0x1eb42ba47bf8b2e 0x14942ba81ea8f83 0x198410686768f87 0x13ca105c20b0cba) (w 0x18dc27247c5899e 0x1f2631385be8f8f 0x170c295857b03d5 0x1f3624884f28f97)) (q (w 0x13d23e7c52b0c85 0x84436b47d1899e 0x13da102c2050d5a 0x1f5626787d3848a) (w 0x95a2a4c62b0a91 0x1f5e31d852f0b1e 0x5923ecc7750b1d 0x91412b41c18382))))) (q (q (q (q (w 0x1f762bf81f68fb7 0x18423efc1d503d5 0x1f8e2fd87e18c7a 0x16d23f2c6310c25) (w 0x55c152856b0bb2 0x12fc25a86d68fcf 0x55c291856c897f 0x1fa63b5832c8adb)) (q (w 0x15d23f5c4970799 0x1c2400947ed8c62 0x17942bd47098d52 0x1f2c19147ef8b86) (w 0xcf41a8872c8f97 0x17d430c85c08fe3 0x1fd61e683230fe7 0x13e23fbc4330cd9))) (q (q (w 0x11543c947d78fae 0x170a3fcc4cf0866 0x81c26547fb8bca 0x1ffe0e581528ffb) (w 0x13da2fdc63d0bf5 0x1264191480189aa 0x15ae2b581569007 0x13d431dc7e10c75)) (q (w 0xc5c05a83628fc3 0xc5e3b5832e816b 0x10740a981750909 0x10740e581508ed7) (w 0x201e12281fc900b 0x18ca404c7d904a9 0x189c31947b38f66 0x20363d984e49017)))) (q (q (q (w 0x1442407c24504a9 0x133c2724811890e 0x7dc3ba862c9027 0x2056267824509ca) (w 0x7da40bc24503ed 0x18ba40cc2451012 0xb1c22747ad8f5a 0x207613d83da9037)) (q (w 0x182a40fc3990659 0x182e23182a50f62 0x14ac32085cf0fd1 0x7dc2c185870a4e) (w 0x172a3d8c2450732 0xcb432087e98c4e 0x124c24c87d31043 0x160a3d8c3990f62))) (q (q (w 0x7dc2c1c6410c4e 0x189428c482389ee 0x209e0008569104b 0x113a3fbc3d50fed) (w 0x20a61ea83db02ea 0x16c2415c6270abd 0x20961528001104a 0x13923bfc77f075d)) (q (w 0x7540f3482d8efa 0x20c631285b0905f 0xf523eec52f0fb9 0x125c0fb44498892) (w 0x7de0ea81f69067 0x8ae115823d02c9 0x206a290c5230a41 0x54c1ed81710902)))))) (q (q (q (q (q (w 0x5c6103810f07ae 0x17c418f84950791 0x1442291c5250b7a 0x178c1d745f184a2) (w 0x18b241ac6431037 0x11c427948378ee6 0x18b432083af09c2 0x172c29785270bb6)) (q (w 0x133c1b7832d0b8e 0xc1427f86790732 0x1fde21887f68b97 0x161c41cc5e50b9d) (w 0x20f613f87b09077 0x198241fc103027d 0x47433a85cb107a 0xd14333828d0cd2))) (q (q (w 0x18b427245cb84fe 0x21062e3852f107b 0x133c1b78843865a 0x172c27d86790732) (w 0x9fc1468669060a 0x210a2e5c3450cce 0x210e1b784cf060a 0x1382422c28d0cd1)) (q (w 0x37432c4847899e 0x4cc11b82129093 0x78c33980f50456 0x1fdc24186749097) (w 0xdbc26784e10862 0xa44149884b0cf2 0xfbc1f584c50996 0x14bc31685cb07da)))) (q (q (q (w 0x9fc1cc832d0b8e 0xfb61a28667060a 0x19e43fbc36f1025 0x14bc31683ed096a) (w 0x9fc1cc832d0b8e 0xfb61a28667060a 0x132c10187b10cc1 0x9fc1f6865f0976)) (q (w 0x172c1f5811d098a 0x172e08183d087db 0x211232fc77d0769 0x1efc12a43ed87da) (w 0x1ef41d8477d8762 0x1efe3e082548f7b 0x95a3e0c82d0761 0x52409a4845835a))) (q (q (w 0x1eb427141498312 0xd14387484b84b2 0x213e41d81fa909b 0xe64428c1d50666) (w 0x138a42ac27f10a7 0x214436148578872 0x151e296854690a3 0x37412e82330499)) (q (w 0x216e146870e90b3 0x1f6a42ec2eb0765 0x12ec3fe485f81a2 0x21863e486328ffb) (w 0x218e297857f03f5 0x170c27284910641 0x15ec293852b0c66 0x12640fd45778aee))))) (q (q (q (q (w 0x146c28c80008b87 0x149c2df83208a33 0x13940f486330932 0x12dc1ea451b8aee) (w 0x122c16284508a4f 0x210440f45bf890a 0x91442286b490cb 0x2a2422c0d10f62)) (q (w 0x22c28d48678086 0x21ae16084e090d3 0x158a2afc5df0abd 0x14b42c445638a5a) (w 0x177e09981648b13 0x15f23efc08b0fbd 0x209c0ab452d8a5a 0x124c2bb81e8904f))) (q (q (w 0x21a6434808b0aef 0xc822b4c56902ad 0xa92436c4e110c2 0x8940b245b18b62) (w 0x8e4114816490df 0xc7c24884e490e3 0x21ce29285bd0c5e 0x178430bc6190c2d)) (q (w 0x15d4318853e90eb 0x21e60d6883e90ef 0x78243dc08b03d5 0x124c3e9407980f2) (w 0x21f62c982568fa7 0x1dde0fe87770151 0x243fc7b90a7d 0xc82289c5150a26)))) (q (q (q (w 0x145629f85250b7a 0x1bb22dec22f0dd9 0x161c0fe822f048a 0x9fc19885cf0a56) (w 0xa343978305023a 0x22063b985728a57 0xcc22b0c6190ac1 0x220e18280a50f06)) (q (w 0x13ca429c11d10a5 0x207a3e7c5cf0f9e 0x214c36c4885860a 0xa34397827f0a56) (w 0x214e42783308a57 0x292421c3991085 0x2226190888790fe 0xdbc13f84cf10c9))) (q (q (w 0xdbc4344865860a 0x19f2446c3ed1117 0x18bc409488f81ba 0x203c2c885251123) (w 0x1b8444ac0d11127 0xdbc4484897845e 0x14942c8880e9123 0x2246068880f9122)) (q (w 0x219444688970d95 0x14ac1b7828d07da 0x214611d88508a57 0xa343708399023a) (w 0x219613f852b09fe 0x344446c2450ef1 0x226629e80a4912f 0x1b2a2a0c6270a81))))))) (q (q (q (q (q (q (w 0x226e08e827f0f62 0x7f23dec3990f79 0x226a44ec52f0afe 0x14ac43288970476) (w 0x522432c3ed051a 0x474403414981ea 0x81c36548078afe 0x1ec4395888d108a)) (q (w 0x163c0a4848b01a2 0x47413f88070a5e 0x132c1f683ef006e 0x14ac25a88650526) (w 0xde14683eb098a 0x8dc370839910a1 0x9fc146852b006e 0x1ec442d4037823a))) (q (q (w 0x2a20a4c11d04fe 0x170c19842938072 0xfb613e83da87d7 0x5221f7c4990661) (w 0x1b7a0a4c345006e 0xdc1a28149045e 0x14ae25b83d68293 0x2152297c0870155)) (q (w 0xdc0a486c9023a 0x170e06e867a8293 0xde01b814910b5 0x7a40a4c49309c9) (w 0x149629285750c5e 0x15d619987950765 0xde1a88345006d 0x15fc3d8c63d0ab5)))) (q (q (q (w 0x1efc0f3457f90f2 0x201e21984e08f7f 0x7fc41dc83b0661 0x211631b880683ff) (w 0x592428c22d10dd 0x11da119c2270466 0x7a242ac4f30c76 0xb1c1eb47b78f6e)) (q (w 0xf2a42dc3db058f 0x21be0f58865892e 0x166c313857d0be6 0x11da2bec6390c66) (w 0x12541f247e18fc2 0x9740dd88509137 0x228602f806e913f 0x1902451c45509e5))) (q (q (w 0xefc1fb48a58c4e 0x17ca453c4c507fa 0x123c270480b9016 0x171e3d885c69153) (w 0x1ec63b487ab0641 0x22ae118875d10a1 0x1f9a051c5150145 0xfa228ac45f08c2)) (q (w 0x189c30a48ad892a 0x10cc1f385ff08ee 0x11da30ac3bb08aa 0x180c1f448af8ede) (w 0x173e2e784970bca 0x7fa301c45507c9 0x139a0ffc3310b9e 0x9c421d832510c2))))) (q (q (q (q (w 0x173e31385f2864b 0xf222f9c4190ea9 0x22942ff47f38fe6 0x180630c860090c3) (w 0x17d2452c43309c5 0x62412e45f58c32 0x22c61168851049a 0x9340dd805f032d)) (q (w 0x65e11688511162 0xcc2116c3030661 0x12c40f9424d915a 0x148400044b1893e) (w 0x22b602e806e8a43 0x11da458c3bb07cd 0x1662317c62f0fca 0x18416f45998b36))) (q (q (w 0x1f9643084f885bf 0x1ec22ffc6270bfd 0x20c42cf4627860a 0x7823d8c277054a) (w 0x10ac23641e181ee 0xc66135831888db 0x11aa09ac0f50269 0x10a4226446b8856)) (q (w 0x113e214844e889b 0x46a228c42908a1 0x3cc08c411b81e6 0x1e611180788233) (w 0x10fa111c4210881 0x3b4097443f8842 0x9de12f8276825f 0xa1a142c2610509)))) (q (q (q (w 0x3ac085428784c2 0x9d612f82748217 0xef2220c42308c5 0x3ac08643bd884a) (w 0x118e260881c821b 0x1daa1f6c4c107d9 0xdcc192476b8386 0x14562118514864b)) (q (w 0x5c20cbc0e1032d 0x147c00041718976 0x145e28b80008a3f 0x92000c51d0001) (w 0x14e403a40258a52 0x14762b2815680eb 0x87a0abc56702ad 0x16b4152421f8b16))) (q (q (w 0x14e62d782a48a53 0xa922b2c5b30549 0x16dc15245678b6a 0xd6e2e9835a854b) (w 0xef22c5c5e90779 0x17ac1de45ad8bda 0x16be310849a877b 0x1d224dc6230935)) (q (w 0x18c410f40758c7a 0x16be31885ae843f 0x1512012c6190049 0x17941ad45458bca) (w 0x14de2cd853686b7 0x14a228ec6290a39 0x18ac28b45298c52 0x55e31581568a2f)))))) (q (q (q (q (q (w 0x14ca29cc62b0a71 0x18942cf45338c4a 0x167e31285a68b37 0x16822c5c6250b15) (w 0x183400045a18c1a 0x159630685648003 0x168a2a8c5d90aa1 0x17642d445a38bb2)) (q (w 0x147e2ec851e8b4f 0x15522b3c5d90acd 0x163429a45558b1a 0xaae15580128a6b) (w 0x4a135c26b0025 0x1c0c009426784ce 0x9a613480128b1b 0x4a136c26d0025))) (q (q (w 0xac400942a7854e 0x16a635880128563 0x4a2d9c6fd0025 0x1b7400945b58de2) (w 0x174e38680128b6f 0x4a2ecc7050025 0x1bfc00945e58dea 0x17ae33280128bd3)) (q (w 0x4a2f6c6f90025 0x192c009460d8d8e 0x4600882b48027 0xad230cc68f0569) (w 0x3415a40098012 0xad63518618801b 0x163203cc0f700f1 0x3e413640f78d42)))) (q (q (q (w 0x163607885ac84db 0x162a1dec0f10779 0x1a1c2d440f181e2 0x16a634e85b28b17) (w 0x16da2d6c6930b69 0x1aac2e945b38d16 0x16de35285d88b6b 0x17a22e9c6970bc9)) (q (w 0x196c2f545d98d3e 0x17a634d85ec8bcb 0x4a2f5c6890c19 0x10540b840138c92) (w 0x17b6081886e82e3 0x183608187eb03cd 0x18660ec81d7104d 0x18860f681e90202))) (q (q (w 0x18363f6876d0c19 0x2400680110e11 0x21940f346238eb2 0x18e4319852d0b9e) (w 0x1896081843309c6 0x1914314c58903f1 0x11360bb844c8c57 0x10840b482c10fcd)) (q (w 0x13b2318c3cb079a 0x1e1c3b4444d889a 0x15e42fa83ca8c7b 0x18940f38649891e) (w 0x189424984330206 0x74e0e981f88c4b 0x414325c59d04e9 0xb8c1e583c90a52))))) (q (q (q (q (w 0x123c268836f06e2 0x185c45284e908fa 0x16442ca876d0ef6 0x16560d6843304b2) (w 0x138431c85990fb5 0x22a41e54665899e 0x1a3e3b6877b0d17 0x1a8e18483071049)) (q (w 0x1fb43dc880303d1 0x146e2bb851a8d63 0x15de0908127104d 0x7160e281bb02c9) (w 0xeec22a812507cd 0x1b761ca88008d8f 0x1bc617182e70549 0x1bd6053813d03f9))) (q (q (w 0x209a37cc1251161 0x1a8c19046fd83b6 0x2841d682e305ce 0x4fa050c041007a) (w 0x209a075c0ed01d6 0x3fc08281230106 0x1bfe0a28143014e 0x77c18a809b00f9)) (q (w 0x195203ec0910162 0x26e3548759038a 0xd6a0efc5470151 0x1bfc378821b043a) (w 0x48c08f86a30a42 0x29c0a180890106 0xeac17182e70142 0xeac3c240a1875a)))) (q (q (q (w 0x8760ed81f88437 0x20c05243158ada 0x10401e852086b7 0x1bfe1ad80a90757) (w 0xecc1b6839b0549 0xec2381c6f1076a 0xe5436e87058f5e 0x47c18a46dd86ce)) (q (w 0x3fe0a2814301fe 0x3fa18ac1dd03f1 0xc7a07fc3150756 0xe541d843ab86ce) (w 0x12640fc470d86ce 0x1c0e38687028f0b 0x14ea386c06100d9 0x17541bc40018002))) (q (q (w 0xcd439643798a52 0x180e1dd86028a77 0x1bf23edc12303f5 0x7f40fc80890246) (w 0x1c237ac3150dea 0x22b237ec057009a 0xbcc03847eb8092 0x200602b804d0012)) (q (w 0xed202cc05900cd 0x67c37a480385ce 0x10cc1e441a5834a 0x207626788a48deb) (w 0x28607580a10435 0x1382075c6ff0e05 0x134c272421b884e 0x11d427881a48e07)))))))) (q (q (q (q (q (q (q (w 0x16243838757075e 0x18d430b86390a8e 0x1a9c27486370bc6 0x1d8c3a3836f0866) (w 0x1fac38441a58476 0xb840d248258dfa 0x6bc32a8199104a 0x1cb4341807d0196)) (q (w 0x1a0c03e8824834b 0x6641da82e101ca 0x6b437581af0caa 0x13a2072c76306de) (w 0x69407285dd0ef6 0x1d1c219872d06de 0x1c72072c23b0ec6 0x1cb407281a5866a))) (q (q (w 0x209e219884681cb 0x1f2430b80a108f9 0x16242a385630f1e 0x18b431986350c6e) (w 0x1c1c3ab88270c72 0x209c3b140a18866 0x1d5c35380ea9063 0x18dc2a385e30e0e)) (q (w 0x1d8c05088310c72 0x8ec3a3872d034a 0xdbc0d240a181ca 0x1cb43b180a101cb) (w 0x60427a40a18476 0x97c18f40eb82fe 0xf4054483184c6 0x14a4303822290cb)))) (q (q (q (w 0x3ec0a0486f8842 0x22b601083d09153 0x7f2111c1690445 0x86a459c17f02fa) (w 0x9c4291421b8842 0x404748b58876 0x6040be88b08003 0x10404480aa811f)) (q (w 0x22b608288ac916f 0x22e6213842309e5 0xa8245dc2c30791 0x90412a48bd8602) (w 0x137c1e1861e917f 0x7e00f814089bf 0x24008800d0b51 0x230e0b484e89183))) (q (q (w 0x22aa462c5450149 0x148a455c2310d56 0x13d2291c2b70576 0x10c424648c789ae) (w 0x342e948c989c2 0x232e39480110012 0x1f4466c0db1049 0x22fa468c683119f)) (q (w 0x923d6c7030f5a 0xaf40828041115a 0x21941da8519056e 0x151c2e785e3062a) (w 0x18cc31a86370b12 0x1f9c21d84e10c72 0x960cd81a10ad2 0x138407f843b0549))))) (q (q (q (q (w 0x164c3ba877b1056 0x9412b858f0b22 0x914267839b072a 0x164c12a40258f5a) (w 0xc04468419b8a82 0x6860cc81ab0caa 0x195415ec301119d 0x95c456c1990356)) (q (w 0xa9437f85410b26 0x1c1c3ab86a706da 0xed429182a4919f 0x165c2a085e30dfe) (w 0x22b412b85910b26 0x1a0c19a871d119e 0x1d5c353839b072a 0x148e37582450e0e))) (q (q (w 0xa920d0c1a10ebd 0x178c37f83b305a6 0x1f5c2c985970a82 0x1a9c1b681a104ae) (w 0x1c7436e87070eae 0x148c3be8245066a 0x2843af8747048a 0x1be20d0c6eb0e5a)) (q (w 0x1f4c0fc42d38fca 0x95c2c787750f1e 0x5a40b3868a8a47 0x15b2345c77b0eda) (w 0x3fc21e82490496 0x1dec3ba856109c2 0x133c29f853d0a86 0x138440583c881ff)))) (q (q (q (w 0x73c15e47d3856e 0x1f5e3af80430caa 0x1c7215ec2bd0ebd 0x10ec19a82a50dfe) (w 0x17742a3877b09c2 0x1c1c3ab86a70bce 0x15ac124821c8dff 0x3fc3ba868b1166)) (q (w 0x159c054853f0a7a 0x1c1c3ab86a7054a 0x19540e782bc81ff 0x1bfc1da80ff05d2) (w 0x3fe07284cf0ebe 0x1cb210ec43b0fa5 0x77c2f340ff81fe 0xaf6118876283bf))) (q (q (w 0x1a0c1ca839b01fe 0x1cb43a386830fae 0xfa207fc1a10142 0x4941dd86f905ae) (w 0x924125856a8d17 0x138427b851f087a 0x1c4061806a89ef 0x30e072876280d7)) (q (w 0x13da37fc0e50761 0x1e3c432835b116e 0x17742ed85470ef6 0x133c07286ff0bce) (w 0xaf438387570d4e 0x1d1c39683350e3a 0x188a072c0ff0342 0x209207fc2f105ee)))))) (q (q (q (q (q (w 0x195403e81cf0602 0x34406786eb0d06 0x1cb43af80e50196 0x1c143b3407d8142) (w 0x961b78245004a 0x2a2050c46707f1 0x133c3e040e58336 0xe6c1ca85b08343)) (q (w 0xd6e18383aa857b 0x21421cac7dd0ab5 0x3840cb889f0326 0x65e17483b481c3) (w 0x7e21d5c4ad03e5 0x1992256c58f0eea 0x64409a44f78872 0x21f2332c3f707e2))) (q (q (w 0x91429146ff8a82 0xec43dd83208a47 0x1f06092813e8e0b 0x11da3e9c33b00f9) (w 0x185c1e588b10272 0x1ebe3d784f28faf 0x1f7626784550762 0x923f2c58903a5)) (q (w 0x1a5403e884d01a2 0x1cbc37087270de6 0x8bc11d87d30e46 0x1f60198284804b) (w 0xa162fb87fb063d 0x15ac28f812d03f5 0x69e0d382588bef 0x1f4e029811d02a1)))) (q (q (q (w 0x202e1398089064d 0x2152412c5af0c7d 0x1f82428c455099e 0x13b23f0c433099e) (w 0x10ec27348558886 0x21f6222848c89cf 0x227e2ed8773065d 0xec2456c491065d)) (q (w 0x17c062489f913e 0x233e25883da818b 0x2346289859d04ed 0xf5a32fc65f09d1) (w 0x132a469c4470226 0xdc1f948d5898a 0xefc1eb403787e2 0xff41df852691af))) (q (q (w 0x122246dc43111b3 0x2162244c43105c2 0xda0e2c227038a 0x89e26283fd077e) (w 0x1bd246ec08b0641 0x1ed41f446f58776 0x18ee31d84748f6b 0x123246fc4551146)) (q (w 0x218427a48e185fa 0x23963f9832291c7 0x227a473c3bb0795 0x23a61b483930616) (w 0xc82461c8c304b1 0x12ca1acc35706b2 0x7a2475c4b7077e 0x9140fc48ed83aa))))) (q (q (q (q (w 0x2316462857a91df 0x23c62c084cf0b5d 0x23ce2c2860107d1 0x292418c36f1061) (w 0x9143c348f581a2 0x98419848f78732 0x8c436248f984c6 0x1fbe3f781e88d8b)) (q (w 0x17e20bac1750231 0x15cc0f448fb8a5a 0x16bc2c048fd8c3e 0x2406256825491ff) (w 0x532481c1d50b5d 0x1dbc23a4905839a 0x22c19143c98792 0xf5a3b7c25f04c6))) (q (q (w 0x162440b41ef83de 0xe643ea46058c0a 0x215625e8854920f 0xf6a484c2fd076d) (w 0x1fbc191490b877e 0x243612282528fdf 0x113a487c1d511dd 0xdec1b1491182ee)) (q (w 0x244e1a5870686c7 0x1b12331c3510cc5 0x21b2362c6ef0ede 0x11e23b7c08b099e) (w 0x1eac47c44798c2e 0x1bdc1a286ef1062 0x1eae19d86f31226 0x244c37b88f711f1)))) (q (q (q (w 0x1b12418c33b0de6 0x1ee43d5870b068a 0xcec37988f90b92 0x198e33188310db6) (w 0x1c617d805b00e1 0x132a17dc87f014d 0x1c1a362c4bb0406 0xa3c1f846638cc6)) (q (w 0xf6c0ba83d48f57 0x132a0bac4a1095e 0x128620084b509f6 0x7ea418c08b0149) (w 0x442d6487f8f12 0x23e638c800d0012 0x244e1c2805b0181 0x206440a83a91045))) (q (q (w 0x22121d4c245099e 0x6d40e048158502 0x4cc0dc81508383 0xb0c1ab82a49033) (w 0x92412587e6910b 0x245e11d86c2922b 0x1e061b784cf0f01 0xb7a015c02b0231)) (q (w 0x23429042df85e6 0xdbc4394919810a 0x3400885e49237 0x7e248ec6730012) (w 0x247e3b987750f12 0x13a230cc61903d1 0x1dec3f681e702d6 0x248e16782869243))))))) (q (q (q (q (q (q (w 0x24961228399062d 0x20e4493c3990ed1 0x1a4434a81fb0b0e 0x1a562c782528d23) (w 0x292494c27f0665 0x1f34197419b8336 0x24ae02180aa8f9b 0xcba496c34b0d4d)) (q (w 0x24be1cc884f909e 0x3b419d83450d21 0x1a9c496869901de 0x3be2c184f481db) (w 0xe644514691848a 0xe642794699899e 0xdbc3c646a7899e 0x28609980a0925b))) (q (q (w 0x24c6260827b0651 0xeba401c36d1005 0xae423e49338732 0x218445142c38586) (w 0x39c17f86fc90c3 0xef613283bc926b 0x1632078c26501e1 0x131401b426584ca)) (q (w 0x163626288ea806f 0x244a40cc4051031 0x108444240e781ce 0x28620280a0910b) (w 0x87245ac3731169 0x6a427b421d8572 0xfd425283f889ef 0x1afc029865487eb)))) (q (q (q (w 0x1afc025870887f3 0x7542c481fa91d7 0xe5409f4913824a 0x1be4092808f030e) (w 0x754431855a830f 0xc2424d4395824a 0x88c28f827509a2 0x18c400d82c108e6)) (q (w 0x244c2fc83cd0796 0xe540a0813f0062 0x15ac28e85a30c0e 0x4941f4868b0cc6) (w 0x40c0ea81870776 0x61e07686f90846 0x88e26c830f0935 0x134c13a86a30935))) (q (q (w 0xb042d8886f0b36 0xc1c325430f81da 0x1364111849b0a26 0x11cc0b48187061e) (w 0x17e41e683cb0582 0x108c34586631226 0x504018813f0df2 0x3b41dd812507d2)) (q (w 0x88e132861e830f 0x502132c10903d5 0x2342093c127007a 0xe64313430f81da) (w 0x1dd43b9887e872b 0x7ac47d83cc87d3 0x2943c187688847 0x136641983e688e7))))) (q (q (q (q (w 0xc7a2cdc7431181 0x148418782a506d6 0x7740fd45a381da 0xdcc435831e8c63) (w 0x432345c77b0f72 0x7541d4410d82ce 0x2400880128753 0x1da2329c653001a)) (q (w 0x1be61b783af0f2a 0x69a3cac76d0bd9 0x12b412941a7819a 0x13ca256c24503aa) (w 0xa1a419c4d5073a 0xe7c3f3486f8b56 0x94a460c0ed073a 0xca2468c6390b32))) (q (q (w 0xec247dc49f095e 0x1452489c3b30572 0x3b4310451581da 0x15de07685768c43) (w 0x145a289c0ed0a25 0x3b4351451781da 0x148607685208d47 0x147a28cc0ed0a31)) (q (w 0x3b42b5451f81da 0x15b6076856c8ad7 0x14722b4c0ed0ad1 0x3b40ab451d81da) (w 0x1f9e07687e682af 0x17da000c0ed0001 0x3b448a45f781da 0x18660768618922b)))) (q (q (q (w 0x4ba076c0ed1231 0x1ad248cc51f0ab2 0x121a49bc7230206 0x144c298446d88da) (w 0xe4c1b387048a63 0x2400685e88e0b 0x1da249cc7370022 0xe6435386410fd2)) (q (w 0x24f629082a49277 0x118412580ef03ed 0x40c0f540ef8256 0xfd407a85de927f) (w 0x14a42ea83748bbf 0xe5c1c985b086eb 0x25060c084408bab 0x13d409f882b0c81))) (q (q (w 0x20ae2678455024a 0x24e24a1c41307ad 0x1b124a2c91d004a 0x101c01b4947880e) (w 0x1cda4a4c42d0856 0x25264a4894b8696 0x1eaa4a6c3450e31 0xa1a4a7c42d0856)) (q (w 0x7da4a8c5b10b3e 0x145427a41f7824a 0xf7e26783de8a2b 0x10a413d84c107a9) (w 0x11543f04953885a 0x120c14b85268fc3 0x10a42158507081a 0x103c1ea4955885a)))))) (q (q (q (q (q (w 0x25564aa875892af 0x1d724acc33b1195 0x24ec394495b846e 0x254c49d871892bb) (w 0x10e43f3495f8826 0xaa44af895892c3 0x11543ac82b3055e 0x252c3a189550eaa)) (q (w 0x206c30d49558eb2 0x206e4aa895a8c37 0x40c2ae87ed105d 0x1f0440d86bb12ab) (w 0x1aec40d81990206 0xcfc19c89448f83 0xabc15988cb0782 0x1f0436943398552))) (q (q (w 0x1d6440d86bb0672 0x1f060b188aa8673 0xfa40fe84f11161 0x50c2ad87750bf6) (w 0x19ca278c1250086 0x73c32984f106a2 0x4943e086150eaa 0xacc15782a90332)) (q (w 0x1d6419c881b0d76 0x4944aa813e8673 0x66419c86d30206 0x1c6219cc6bb1036) (w 0xd1419d893912ba 0xacc15782a90696 0x72c3aa875908aa 0x1d32154c95b0672)))) (q (q (q (w 0x21ba154c2a91292 0x253c09a42af8a42 0xaa615487588567 0x10a421784b509d9) (w 0xf5c01583d48673 0x10b4214815d0057 0x13c618685ae82bb 0x148a159c2b307e5)) (q (w 0xcca291c39901a2 0x1ca22adc39911ee 0xd2c3ac46538732 0x206e19d87288f83) (w 0x6641a886730a46 0x1f0415486e70e6e 0xce43ae42a98eb2 0x11629880448673))) (q (q (w 0xce2126c2830499 0x95a19cc36506de 0xdac270452381a2 0x10a4295453189a2) (w 0x12dc0ae452b885a 0xace26282b282bb 0xe1c3a680370e6d 0x82435d86d303ee)) (q (w 0x826216842b0422 0x115427c83991035 0x1d5421680370e9a 0x10a421582a9090a) (w 0x21be1c387368f83 0x9542c7878f0f82 0x12d4217842909da 0x1d744ad86e7048a))))) (q (q (q (q (w 0x1dd40d686948f83 0x1b9c10882090d76 0x19cc068886e8413 0x1b9c12287c10412) (w 0x1d7425a84ed12b6 0xaa42428755085e 0xaca104c4290856 0x58e21681630856)) (q (w 0x1aec0ae86250e85 0x576101820d0da6 0x91406888090f15 0x81c36982110ce6) (w 0x1d54104815d0dce 0x10a421582a9090a 0x1dc41a187188567 0xacc39b82070da6))) (q (q (w 0x1e2a159c2110ce6 0xacc34ac5730eea 0x1b9c12282070da6 0x12143aa820902ba) (w 0xace214842b0552 0x20ac3a180fb0a55 0x6b43a681250c2a 0x91415986bb02c6)) (q (w 0x1d54104815d0dce 0x10a421582a9090a 0x1fa43b4894c82c7 0x11541cc86a70c82) (w 0x146a104c4c70e52 0x12e438c808b0672 0x82436284cb0da6 0x1d5421680370e9a)))) (q (q (q (w 0x10a421582a9090a 0xd44339895b02c6 0x194c3be42b39296 0x13b42658365098e) (w 0x58c214842f096a 0x9141a8867301a2 0x1c62159c2b30dce 0x12ec25c86d31116)) (q (w 0xacc3ae82090996 0x1d5421680370e9a 0x10a421582a9090a 0x252c1a8867302c6) (w 0x3ec21988e682c7 0x1aec4a9814b0e86 0x1e240fd811d024a 0x1db432285890552))) (q (q (w 0x1a9c32087e90c7e 0xe6427f875d08aa 0x10b421580370e9a 0x142439b85070eaa) (w 0x1da438c420982c6 0x1a9c32087e90412 0x115427f875d0732 0x142439b80370e9a)) (q (w 0x141c3aa842d0856 0x1d52104c81b02c6 0x13fc3ae850702ba 0x13e20aec20902c6) (w 0x91447b87890c56 0x1d3422a82098732 0x1d54216842b006e 0x1cdc0ae86e709f6))))))))) (q (q (q (q (q (q (q (q (w 0xace40d816309fa 0xebc2ed878f0fa9 0x1b9c1a4871906de 0x144424382e10eba) (w 0x5740b183a50566 0xe64214842b0552 0xea219cc33f0e52 0xd3c39b433f824a)) (q (w 0x1b7428a43398672 0x22d43c788c3048a 0x17742ed85990ef6 0x121c17083b50bce) (w 0xdbc288874d0f5a 0x10ac1d2803701a2 0xaa4380842d0852 0x19cc0ae86e702c6))) (q (q (w 0xacc3ae84cf0672 0xce64a583450e32 0x149c1a582971021 0x10a421583390e86) (w 0x5740b182a9085a 0xf8c411415d8566 0xe6447b855b0f12 0x5720b1c2450412)) (q (w 0x4e435d42098be6 0x17fc47383e7083e 0x214431f86410eda 0x82421984551146) (w 0xeec0ae84cf0732 0x1d3411b875d1036 0x4e41f342a99292 0x4e63b685ff11ce)))) (q (q (q (w 0x18d42fd85cf0fad 0xace1dd862d0c66 0x252a19cc41f0d75 0x104c3a142a98552) (w 0x2292154c15d0552 0xd2626785fd0ef6 0x5721d4c24509f1 0x91416943398672)) (q (w 0x1b9c19c84550732 0x101c3a682090552 0x1ca40ae84130e86 0x1e24315415d8676) (w 0x9143ea82098f0e 0x5760ae894a8553 0x180a169c8211145 0x40c0f343398692))) (q (q (w 0x10ae46888a48853 0x13ca216c3990665 0x181a217c39b08be 0x9cc1e644858a3a) (w 0xe7c1524105820a 0x131e1b984e08973 0xb46168845b08f5 0x13e62b481230a31)) (q (w 0x1bc2284c249118d 0x146e1d883b306d2 0x1f9c28ec4d309c5 0x156e26788a28a57) (w 0x9522f9c1a904a5 0x175c1bb45fd81a2 0xb5415f86078aca 0xc401783ea8c2b))))) (q (q (q (q (w 0x18ae17f83b687d7 0x15aa0aec15d0eb1 0x1a2a120c2470482 0x123c1f34653860a) (w 0x1aee22a88a30ce7 0x9320cbc371032d 0x23428c424d825a 0x1b760ea892e8da7)) (q (w 0xcc2373c03d014d 0xc7a380c5210506 0x11a38cc2711176 0xbf41a94729819a) (w 0xe405343538542 0x27c195827f06a6 0xa9429a80468e6f 0x1d0e21e84e2808f))) (q (q (w 0xaba3a6c271063d 0x10c0a247558cc6 0xc3e12f830e8eb3 0x1d7606e80e90cfd) (w 0x50a3bec24509e9 0x1ec2086c141021a 0xcc405382d50036 0xc8c15f876906b2)) (q (w 0xa920a1c3050642 0xe741cf84cf0ca6 0x41e08381ec8f0f 0x7a394c0310e51) (w 0xb5c23a4017802e 0x6742b4401f859e 0xb3e07e81ec833b 0xddc2eb85a104ed)))) (q (q (q (w 0xd343364277857e 0xdcc1b585b086ef 0x6760d1819c8b43 0x68e221840f07b1) (w 0x6740be80450281 0x4fc33185190ad2 0x242209fc6630aee 0xb0c303419d81be)) (q (w 0x88a161c2d106ae 0x7ec0fc812509de 0x8433187b08447 0x13be25583d485a3) (w 0x4622b4c3fb07a9 0xefc2b4444b8896 0x5960ae81648ad3 0x5c22bbc15d10b1))) (q (q (w 0x5742df417182ba 0x8ae0ae822a8b7f 0x20a22ebc15d10e1 0x57411947ad82ba) (w 0x260ae80088467 0x42006c15d0019 0x574400401182ba 0x3860ae80e08f83)) (q (w 0x7020e2c15d0389 0x5742ef41c182ba 0x134c0ed861e82bb 0x4400685d88bbf) (w 0x10c427447d78012 0xc4198480187b2 0x204624981e69013 0x1b3240dc417119d)))))) (q (q (q (q (q (w 0x1392410c66b0116 0x22c36a48119022 0x22c33646d58cea 0x10cc1e846cf8d9e) (w 0x20a602f806687a3 0x1d92415c03b0151 0x43c40d48598ee6 0x21be16282a09037)) (q (w 0x11ea438c2731279 0x60c09748ab88b2 0x105c0e08152825f 0x14820c1c10f044a) (w 0x13d20e0c0830112 0x43c485422588ba 0x228c26a86069177 0x5ac0f348cf8502))) (q (q (w 0x13d44a0825291a3 0x24be07582529217 0x104422184bd09dd 0x7c15744ef90aa) (w 0x24f60da8232803f 0x139243ac87508f5 0x190c35d494186de 0x17362e688390c02)) (q (w 0x23024a2c40911a9 0x6a445a85af03b6 0x1f8431f88b102fa 0xeec1a483df08aa) (w 0x1074205875f0ea2 0x5f612284cf060a 0x22d60c7818d018d 0x1fda4a4c22f0dd5)))) (q (q (q (w 0xe643b485c90ef6 0xfe406680e48fef 0x175c0dc81510072 0x19dc072c6a9026e) (w 0xfe40a8494b869a 0x10ac09b81990362 0x133c4a5894d8ebe 0x22d42eb494b848a)) (q (w 0x252c01a809d00ee 0x37c154839102fa 0xcac34186a9069a 0x1fdc39d89490cc6) (w 0x1de1bd8622806b 0x32204ec0e51299 0x175c04e818f031a 0xaa41c8817d0d52))) (q (q (w 0x198c06f834d0cee 0x2761228683099e 0xd404e87f70e75 0x221c19140359292) (w 0x1ed4198409d860a 0x6e409881508193 0x5f611d876281cb 0x227a0c7c2710c0d)) (q (w 0x23dc3b4437b8732 0xd40be46078732 0x1ddc06683f8806b 0x52c08e82450072) (w 0x4dc2eb81b902a6 0x10441a686770d52 0x113c1ec47b5821e 0xedc17a829b052e))))) (q (q (q (q (w 0xaa4341839101be 0xa6e12884dd0a1a 0x1cec08788878472 0x151441c8142916b) (w 0x252e2c085870f72 0x1d1c1b287b51169 0x1f940f948b58e76 0x91440980bd0c72)) (q (w 0x43c11c84c30536 0x1cec3a388b50f6a 0x5f44a480350fee 0x2f63c887d4806b) (w 0x187214dc3510069 0xa141e647b58b32 0x22c40fa83de850b 0x1f562fd878f0c3e))) (q (q (w 0xaba314c4970c51 0x1dcc0fe83310066 0x1f962fc85ef0b12 0x1a3c45ac58103f1) (w 0xf441e5831d092e 0xc1404180890fca 0x29c394833087a3 0x1a3e2a28839014a)) (q (w 0xa942d082710509 0x20c04481c10a32 0x1ca60b38476850b 0x7fe141812d03fd) (w 0x135c0ed8825118d 0x1f961a5803489af 0xa6c33587f70cf1 0x282412c23b0fca)))) (q (q (q (w 0x2862628819052a 0x1e1c0f9858103a5 0x7fc14281c101f6 0xe741cf83050776) (w 0x14420e9c07f0c7a 0x74c39989450142 0x1a6c39e84bb0bae 0x14c18088a08143)) (q (w 0x6e406580cd0c9e 0x161c18a41d38336 0x175a142c5210d1e 0x91433f869b03a6) (w 0x6a42b541d38c0e 0x1f842b384d7011e 0xdcc1dd834908aa 0x10cc4a2886d0e66))) (q (q (w 0x2840e987390a22 0x1cc41cf839d099e 0x914303863d0e7a 0x23e25d830504a2) (w 0x286047822f0dc5 0x23c05087f70b79 0x20943f280350cc6 0xb8c1408574811f)) (q (w 0xdbc44440a1872e 0xe6406884728353 0x23e11d808e83a7 0x206c258829902e1) (w 0x107c3fe84bb021e 0xa5621b896082e3 0x12ec0f984a902e1 0x4c42eb4171821e))))))) (q (q (q (q (q (q (w 0x2542f4804b029e 0x195a098c69b0122 0x181c09841f380a6 0x5c41a5810f083e) (w 0x13c04885e48263 0x196c33081830096 0x2442f4434982e2 0x1b8c0c1804b009e)) (q (w 0xdbc2de44a98d36 0x60c06781f28aeb 0xe6435586ed113e 0x12a42ba83050fee) (w 0xd2c0b881310692 0x8ec04780350536 0x23e3f9831e806b 0x23c3fd848f1089))) (q (q (w 0x95a098c433063e 0x3340d8847d0f6a 0x60e1a586d682e3 0x1fdc36641f3806a) (w 0x95e01a86d903e6 0xa6e11b86070d85 0xd412b81f30d9a 0xc8c00c82fa806b)) (q (w 0x70414282730fea 0xdcc2d082a50a66 0x7ce18281ff0776 0x10ec3c785df0a29) (w 0xc7c04785bb087a 0xa12047c4cf0776 0x9cc15285350382 0xe7c0f9808f04e2)))) (q (q (q (w 0x9140ff863d073a 0x5f4047c3050cee 0x81410086eb0cc6 0x7ce01a8207026e) (w 0x11042c781291139 0x4a612284f51216 0x1fa40fe80330661 0x95e32286410b12)) (q (w 0xe7c18281c10252 0xa1626782450c7a 0x29c19883eb050d 0x16ec2c485470ee6) (w 0xc1414283230b8a 0xa16122863d073e 0x7f427a81850881 0xc7434785870c86))) (q (q (w 0x167c307828504e6 0x168415285670a66 0xe7c18284cf06e6 0x5f4122863d073a) (w 0x1bac0f9846f0cee 0x4dc10282070402 0x1f1a0c2c663006a 0xbee26782858ff6)) (q (w 0x95c267846f0251 0xa942b381c10c1e 0xbec18f832104e2 0xe741cf8663060a) (w 0x80437582450c7a 0x81c09b82050cee 0x7cc0c2817d006a 0x1952094c035040e))))) (q (q (q (q (w 0xedc17082ff02e2 0x1374219850d01be 0x5f43af86770dd6 0x18f41c8868306ca) (w 0x81410086eb048a 0x1d1c39d8129026e 0x42a0b8c035040e 0xa942cc85550be6)) (q (w 0x202c138863907a2 0x10cc09888070642 0xc14267808f05f6 0x91431e839d073e) (w 0x1d7c0b8817d0cee 0x80437586630252 0x81c3a38137040a 0x8043758607006a))) (q (q (w 0x572047c035040e 0xa4423f84470452 0x1d441df88bb07ae 0x37c28c890903fe) (w 0xc141cf86830b42 0xe441b2810f0986 0x104433b80890106 0x1bac0878887040e)) (q (w 0xd94103873b0402 0x19541fc89048217 0x3340cd4129826e 0x19dc08784110252) (w 0xd9444386ea8253 0x252c0fe811d0252 0x43c1e086630216 0x1cec33b82010dd6)))) (q (q (q (w 0x8043758245040e 0xfe40a6410b840e 0x95412980cd0332 0x16640fe811d026e) (w 0x42c15441298b12 0x42e10382010dd6 0x2002098c6ff0151 0x171431c831f04de)) (q (w 0xc1420b810f0252 0x19dc10086eb0253 0x1bac0858245040e 0x4a2085c2070402) (w 0x17dc157412986de 0xcc40a488c307d6 0x151c3b986370152 0x16ec3fd85990b12))) (q (q (w 0xb0432f41498b8a 0x52418f87b1056e 0xe5c094823f0486 0x6a444f80830112) (w 0x42c068836f11d2 0x8043758663060a 0x5f41e082070cee 0xd41028207011e)) (q (w 0xe44154408f826e 0x4a60c186cc8217 0xd2c3664149811e 0x1b0c303814882bb) (w 0xd404786d7041a 0x1de1c28076806b 0x23e222827907b1 0x16bc19181e50799)))))) (q (q (q (q (q (w 0x22120a4c7b90eda 0x1da40ec839f0e02 0x17242dd810909be 0x52419187f511ca) (w 0x22c1dd84cf060a 0xd4c02788ea8293 0xcc4380827f00e6 0x13e38381370656)) (q (w 0x5c60f683c709c5 0x17442e4852d0ef6 0x1da402784b88307 0x52413782730306) (w 0x22c434832506d6 0x1c1c182831b0cee 0xe943d384cf006a 0x5261d287a6809f))) (q (q (w 0xcc41cf803112a1 0x14fc2e480a70ed2 0x5c43584183860a 0xdac0c187ed0ef6) (w 0x19dc0458869064a 0x133c38383050292 0x10743a38035009e 0x5c6123892e809f)) (q (w 0x7b408381090c32 0x164431f85c50a5a 0x7a0c2c3230d62 0xeec0198085011a) (w 0x185c0fd81e90662 0x162429687730c3e 0x229431c862d0c6a 0x7e0ea8433060a)))) (q (q (q (w 0x9443b1804f0a19 0x91434a8770809f 0x6a622983f48337 0x1e2a027c34b009d) (w 0x79612281c19296 0x7a41de824d01d9 0x194c30088390ace 0xe743f687870b5e)) (q (w 0x16042c28587073e 0x133c12281f90c7a 0xf040f9c1d5060a 0x1d8c01a870703ff) (w 0x1fec0a14201809e 0x15cc2bd87730a8a 0x29a102c7710287 0x198c0ff424d8a7e))) (q (q (w 0x7920ffc04f006a 0x1c2c1a786790116 0xf0401a820103fe 0xf1c274404f809e) (w 0x1fb43bd891b03ce 0x143a0f2c1d506de 0x1da20ffc04f04a2 0xf0c2714201906e)) (q (w 0x1fb43bd85af03ce 0x47402a815084af 0x160412988170332 0x133c12282570b22) (w 0x156182873103aa 0xdbc1cc80bd1025 0x144420d8055017b 0x8440278251006a))))) (q (q (q (q (w 0x238c458405583fe 0x13c0cd866a82a3 0x241a108c055006a 0x19b401a81e50c7e) (w 0xd402a82111116 0x7961a881fe80ab 0x90c3f681070fcd 0xafc16a8107847e)) (q (w 0x11cc3bc88890a7e 0x1c2c418809d1106 0xc1404587050e92 0x79433c80d1006a) (w 0x15602780550e7a 0x2084335814303d1 0x13c0f181d50f4e 0x198c01a80550782))) (q (q (w 0x15608e81fa809f 0x50a027c607009d 0x7e0458771003e 0x142c3af81e5899e) (w 0xd438386eb0cee 0x1f9a0ffc7a7009e 0x7fa108c37306d6 0x79439c41ff8696)) (q (w 0x1bdc371866b0a0e 0x13c01a81ff0e76 0xf1419141ff8f4e 0x1e5c3b1423f8fbe) (w 0x1da20ffc04f03fe 0xb061cc82439082 0x1fdc3b142fb899e 0x121421f42ff83fe)))) (q (q (q (w 0xd261a88660864b 0xe641a4808b0c4d 0x1bb41b782ff006a 0x21b21a7c1ff009e) (w 0xc1426786a708e2 0x1e3c2ee83af06de 0xd4e19085bb0f72 0x15aa1c2c3510ce9)) (q (w 0xbac49080d50aa2 0x1be412582490b92 0xef631e8769113e 0xd4e1b7830506a5) (w 0xef21e1c26f11b5 0x7541cc836f060a 0x13c1dec035070a 0xbfc1a7850703fe))) (q (q (w 0x19e41a882fe809f 0xd4433c404f809e 0x22c1b78394878b 0xd4e1cc8352878f) (w 0x7ec20f81c90fa5 0x174406785890cae 0xe640ea876908e6 0x834027808b078e)) (q (w 0xbfc0ff8035069e 0x7e412b8580809f 0x754267830503e6 0x1e9433b41f3848a) (w 0x1d8c37580bd03ff 0x37c0858908817b 0xd4341886906ca 0x42c00f875e8217)))))))) (q (q (q (q (q (q (q (w 0x1cec01a8707099e 0x1bac05e8763009e 0x1d8c01a80bd1116 0x1aa42bb8682803f) (w 0x2f612881370416 0x1eec1d7410b8396 0xbac37c420b8642 0xe6405e81c90caa)) (q (w 0x13c085875f03fe 0x122205ec01f0ec6 0x1a9c27083af08a6 0x1fec31b84cf0732) (w 0x16ec3c787b90bba 0xdbc182808b0642 0x8fc3a3410b8e76 0x111429687b90b5e))) (q (q (w 0x1da431185d10b92 0xc141c883a10746 0x21b211fc1d50116 0x22c11f890906ca) (w 0xc1421884cf01d2 0x10740e588e10d06 0x13c0e587630216 0x7e01a80bd003e)) (q (w 0x1d8c01a870703c9 0x7e00f875f017a 0x22c10240bd8696 0x198c0f9803481d3) (w 0x42c1a4801e8217 0x7cc045839483e7 0xd408586e306de 0xf1400f410b817a)))) (q (q (q (w 0x41a102c10b03e7 0x14fc13882d50726 0x27444184730ef2 0xd4045870b1062) (w 0x1cf4376820501a2 0x81407480bd0216 0x41e01a810b0e16 0xdc085c4531275)) (q (w 0xd443378945093e 0x24ea102c20d083e 0xa743b5423f88aa 0x72c085848b0b7e) (w 0x8343d4841f0782 0x42e00f804f020e 0xd44085823f0ce9 0x41c02787a9040a))) (q (q (w 0x3d40a5410b803e 0xe443b4420581e6 0x8142bb867e84af 0x8341a5841b0396) (w 0xbfe00f8107009e 0xd2c39c86f703c9 0xd4085801f05fe 0x42e01a810b078e)) (q (w 0x19620f2c3510cd9 0x106c10283510aee 0x41c02781cb041a 0x9441de42ff803e) (w 0x1ea417f801f020e 0x42c33180e885ff 0x7cc085c03505fe 0x195c0e2868483e7))))) (q (q (q (q (w 0x22c3558473019e 0x7cc05e873d0732 0x41c106804f006a 0x13e085801f803e) (w 0x1cea05ec27f0351 0x42e0a481078c0e 0x5263758237009d 0x1ba085c6770216)) (q (w 0x6a43a841c580c2 0xc8c0c783208353 0x9c4438418f8f72 0xc84011827683e7) (w 0x1fb43dc81eb0646 0x75418281f90b02 0xbfe30387a884ef 0x1bac28283990e75))) (q (q (w 0x9c413980468693 0x29405380cd0fde 0x11e045818f0a7e 0x7640f984930309) (w 0x137409b8305008e 0x11e01a808b009e 0x14fc2e48809014d 0x13741828047031e)) (q (w 0x42c1a4808b0e0e 0x13c1ce839f006a 0x42c38380e8808f 0x11e1cc8047006a) (w 0x3a62e8852d0ee1 0x11c08581858ed2 0x63c45a4047806a 0xc141cf839d048a)))) (q (q (q (w 0xa0c429418f83aa 0x8dc37541f3825a 0xe7412282768693 0x74e04581d284ef) (w 0x220c44483550c29 0xbbc0668623013a 0x18ac1db865505ea 0x1c1c26e83050722)) (q (w 0x1cec1c3873b01be 0x2760c286830116 0x23d429f87ed0ee1 0x22c023804f013a) (w 0x524023c0350216 0x42e0c78276813b 0x6c443a80d310b9 0x22c3d4414985d6))) (q (q (w 0x6120c7c607006a 0x137401a87a90216 0x13e0278663031e 0x13a0c7c3510cdd) (w 0x8dc330404f8c0e 0x3a419742ef86a2 0x1b8a074c3050732 0x3a411b82f58696)) (q (w 0x19721a7c03505de 0x17ec0c3438786a2 0x108c2b982730747 0x40c1dd895503d6) (w 0x158c1d1427383aa 0x40c1e585f90bde 0x219a1d1c1d50776 0x33c49543b7819e)))))) (q (q (q (q (q (w 0x60c1388322877b 0x1f7c2bd87ed0ff6 0x40c3ef41838206 0xf162c0894b0fda) (w 0x60a1e8c08b0f16 0x29a0c1c08b060a 0x17443ef85470276 0x7543b48143109e)) (q (w 0x229a1f5c08b060a 0x14f2211c27f023a 0x4ec2b680a70446 0x92c0fd87df01fa) (w 0xf444a581430492 0x50e045830503aa 0xfaa111c34b0d6d 0x9cc0c141438286))) (q (q (w 0x17d42f641838116 0xfae2e285c10a5a 0xf160ea83c503f5 0x50c31383670305) (w 0x1b6c357808b0732 0x60e1a782ef046e 0xda177c3eb0641 0x60c17a403788a6)) (q (w 0x60e11b8917046e 0x22e217ac08b0789 0xe643b488390c86 0xd2c39a434f8306) (w 0xfd20c1c183069e 0x21dc053434f88ca 0x11060b98118878b 0xf6a223c123109d)))) (q (q (q (w 0x112e25e83d50896 0x61a232c5dd075d 0x1db42b08601020a 0x40c1dd85810b0a) (w 0x191435d410583aa 0x4dc0f1821488e7 0xbd609282f4842b 0x7b223fc9030da1)) (q (w 0xa241a7448590ee 0x112613c8448869f 0x23520c1c1830691 0x60a244c3510426) (w 0x944244448f85fe 0x12243a3449f8306 0x127e201849e8913 0x1cdc19683910339))) (q (q (w 0x9bc1b281d30e76 0x1fec19183210d06 0x15cc2bd87730a8a 0xc1418d808b03da) (w 0x67608181830806 0xc04254c1bf1141 0x1efc069865500a2 0x8ac06c81d5048a)) (q (w 0x67433b81ff0d06 0x127c35486d70206 0x60c12884890306 0x91431e40518806) (w 0x41e280810681b3 0x14602884fb0306 0x1d5c12283d105fd 0x12d425f81830e0e))))) (q (q (q (q (w 0xd44109405180a2 0x91408281f6833b 0x60a0fbc66f020b 0x67426541ff8c0e) (w 0x57614d815c833b 0x7da109c4690905 0x74e0c181d306a2 0x1cfc3a082f503c9)) (q (w 0x7da0e9c66303a6 0x1ccc12283d1069a 0x41433181830e96 0xbd41bb41f78306) (w 0x7dc39f87410e62 0x574028866303a6 0x1d1c082875083a7 0x60c02881d30dae))) (q (q (w 0xa5c0b6848c80a3 0xf5a0b6c02b07ae 0x12f4252802b02e6 0x149a0e9c40d0886) (w 0x6720b6c40d02da 0x13ec0e9818304a2 0x74e028840d097a 0xe0407f82130c45)) (q (w 0xac2558855071e 0x110c25e823d0456 0x74c028840f0d52 0x2f608e80bc80a3) (w 0x60c0e9810700a1 0x60c44b838680a3 0xd2c35b86ad020f 0x1882028c0510d7e)))) (q (q (q (w 0x235a0e9c52d059e 0xc1417741f787f6 0x8f61a8891c8427 0x11214bc3510d9d) (w 0x158c43c8145005e 0xcb43de85d101a6 0x6b41cc81030cc6 0x20fc2e3832e808b)) (q (w 0x6b402282af0066 0x2082022c3990cc6 0xe14022829b86a2 0x21411e82cd052e) (w 0x60c182808b011a 0x217c336423d87c2 0x1d143988351035a 0x166429681ed0206))) (q (q (w 0xc1411e83210b8a 0x414399423d8306 0x1cc2082c1830c0e 0x8f40c181050c0e) (w 0x1441b28381071e 0x944203819c847b 0x6760c184c5096a 0x7b42b98773124d)) (q (w 0xb0c46742af8206 0x1cd439981ad0c06 0xc8c13882af0e72 0x185c3fd86630642) (w 0x15e42bd85fb0f1e 0xc1408181ed0ae6 0x1ec2157c18309ba 0x1dcc0a28023102a))))))) (q (q (q (q (q (q (w 0x184401c85630d62 0x11dc034861d0c26 0x113421882cb058a 0x6b437d874109da) (w 0x60c22a81490ca2 0x74a0a2c7450732 0x13cc16986450506 0xdb41b38145099a)) (q (w 0x8ac0bd805f072a 0x524340865101b6 0x1cc439f839908aa 0x1d0434e86fb0e8a) (w 0x144182819d055e 0x17e11e8183096a 0xb8c22d861b08f5 0x1161cc81ad008a))) (q (q (w 0xc7430685911219 0xe140d6829b008a 0x60c18283e1052e 0x116042808d0116) (w 0x17c0228105052d 0x239a022c34b00a2 0x41c111405f915e 0x16441294045808a)) (q (w 0x9140f587ed020b 0x41e0d6810303aa 0x60c0ff87390e62 0x516022805109fa) (w 0x15cc0a4c7730ed1 0x75408181e7033b 0x88e1a886d483a7 0x412115c39903a5)))) (q (q (q (w 0x3b415282710c1a 0x15fc48741058cc6 0x6b412281050246 0x1cd40e9839f073a) (w 0x13f40c182230456 0x1140288145052e 0x4140ff86b6820b 0x123a022c04509fa)) (q (w 0x3640c141058116 0x60c26e81ff04ee 0x5242c740d98782 0x60c0d6839904a6) (w 0x88c1c38183048a 0x22c3d480d90116 0x574028804501b2 0x3660eb87e6808b))) (q (q (w 0x1afa0a2c0fd03cd 0x1b5c028875f020e 0x19da028c0450306 0x14438387570286) (w 0x1e9c02286d70d7e 0x11436b810503fe 0x1ec1b0831880a3 0x23e207808e80f7)) (q (w 0x1a8a082c403069d 0x9844a8410784c6 0x52621082948287 0x61a0aec24909ad) (w 0x12dc0b641878206 0x74e08385a282db 0x7ba0ffc4c50941 0x8ec02241ef8886))))) (q (q (q (q (w 0xbc4234848a808b 0x8ae36880348447 0x126a027c671009d 0x42c2c48427084a) (w 0xc140ea81850f16 0x8ac3038663048a 0x13a085c18309ba 0x114085818306a2)) (q (w 0x78c39a80348217 0x42c1a581830c0e 0x11c0284045808a 0x11e02287570306) (w 0x11402384dd02f9 0x11e431853c808b 0x326064849710a5 0x42e02180cd0261))) (q (q (w 0x1420bec58303f9 0xe943d440518476 0x8ae1158050830b 0x114115808b009d) (w 0x8ec1a8818300a2 0x1d5c04e8050808b 0xe7c3aa4045808a 0x76446281ea809f)) (q (w 0x60e3f6879480a3 0x1c42115c24104a9 0x98638e823d8696 0xefc27d844302d9) (w 0x9861a2826082db 0x118a131c3410e75 0xcb2138c3bf07fe 0xe2431142778f9e)))) (q (q (q (w 0x62c0b2429586fa 0x83427f89448317 0x5ce0b98164852f 0x7a214dc01b0799) (w 0xc3448c42af83ae 0xfa405e87cc8587 0x92c16142c5885a 0x1dcc48f83e9065e)) (q (w 0x59c12c42c38cc6 0xd0438e42cf83da 0x1dcc3c782c485df 0xd1438842c58732) (w 0x71602981c485eb 0x1c7217fc0330665 0x2494022831984c6 0x161c2c488390c8a))) (q (q (w 0x8dc36b86eb121e 0xfa417f82c2863b 0x11413042c38ee6 0x160c18b4261863a) (w 0xe64122890f11ee 0xc5e1a2831c85ff 0x98417f82370dbd 0x1e62130c045062e)) (q (w 0x986130831d008a 0x8b205ac0b50021 0xc2c197422d84fe 0xc5e186832e85ff) (w 0x7da034c05d00d1 0x754214431d897a 0x29443b88ec8647 0x14b400b893e869f)))))) (q (q (q (q (q (w 0xe8c47385f90ac6 0x5e09281d50206 0x22621b0c4850155 0x1254479436787d2) (w 0xfda1b6c85303f6 0x12641b6405580aa 0x1e2a064c1250192 0xad4135436d8f6e)) (q (w 0x8d4118802a856b 0xae22188550956 0x20ca11ac1bf02c9 0x9fc02a437788aa) (w 0x21c040852080ab 0xe062d3855886fb 0xe1620b827b0541 0xa6e29781090535))) (q (q (w 0xcca1c3c41708c5 0x13c19743338506 0x6bc3ac404f8662 0x58c47b88ac835f) (w 0x91409841638732 0x76c0a484e28263 0xe3e08f84f88713 0x546125812b02a1)) (q (w 0xe5636480450d95 0xe8e465804511f1 0x13141df83fd07e1 0x18fc09c864087a3) (w 0xeec2ad845510a2 0x133c21541398866 0xff41ed4421848a 0xdb60ea836c8857)))) (q (q (q (w 0x1ad220dc41b0ffd 0x3e41fb444d804a 0x1a5c264828d01ea 0x75404588fc851b) (w 0x11de26783050776 0x11dc23dc22f0d11 0x81223bc0450d56 0xd4435444838396)) (q (w 0x110c18e44858cb6 0x122604286d2863b 0x3e4079840f08c5 0x125e1188688891f) (w 0x113c07c80f310b5 0x3e4079815907ae 0x126e1258148889f 0x127e045823b0d11))) (q (q (w 0x1f61f3807d07c9 0x2c003800f0e11 0x2ac00e806487cb 0x11f430e85470a6e) (w 0x66400982eb019e 0x53c102803900a6 0x1c007820d083e 0xf9407a80f30016)) (q (w 0x196043847a803b 0x2ae20984b7089d 0x932227c33b0ba5 0x137405585a90306) (w 0x1c2c5846f07ca 0x19423d800f0016 0x3c00e858b0082 0x165200ec00b000e))))) (q (q (q (q (w 0x2ac2d486a10d1a 0x1c007846f09ba 0x1961f280d10016 0x53c102805303a1) (w 0x60e343841f040e 0x3cc0ac846f00ca 0x16cc1f2815f01ea 0x1960058007001e)) (q (w 0x15f40f6864909c5 0x1942f580870212 0x137405585a9003a 0x2c003800f08de) (w 0x3c227401d87ca 0x16b2032c00b000e 0x3c0038045068a 0x19603283e50016))) (q (q (w 0x761f2801d0d56 0x250a084c1e3092d 0x4c207cc0f901e6 0x16cc0688041035a) (w 0x2c003800f0212 0x56423781090306 0xf940af80f501e6 0x42421986aa8213)) (q (w 0x3c25d80f90b52 0x10c41f2800b000e 0x10cc2d44109803a 0x3c23786ab0156) (w 0x4c61f2800b000e 0x9942bd854511e9 0x1c00785b303aa 0x1a4a0acc0870016)))) (q (q (q (w 0xd142ec869708ee 0x3c0ac82970676 0x56625a800b000e 0x21c0ea83c504c9) (w 0x16a40ac858b0082 0x17ac09884b501f2 0x3c00e84310212 0x761f2800b000e)) (q (w 0x1a4c1b7808b0425 0x1a7c203828d068a 0x33c0514017802e 0x4c1b7808b060a) (w 0xe402986930d2e 0x8340a783450676 0x3c00b8687083e 0x3d4079800b000e))) (w 0x4c42d4822f0bd6 0x11bc03286ab0156 0xf940058007001e 0x2f))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389877416323669033009156),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,657604719426961424),(11,869284345864265753),(14,734148868178124805),(15,9297920189663474802773),(18,8412530502476195242009),(21,5192923329948073403046525343899816),(26,761166616981053492),(27,9187523510829667180641),(34,16979255381),(35,18858000422),(39,103366921104700079951888388),(40,1955517018993661739027),(42,93700827863180148449271858),(44,6494033124651959435400),(47,34156213174254881670037540),(52,62870046294216368882516103),(53,62870636590030026458628232),(56,8892253978219376681096),(58,15237379927543069704211),(59,136354543149262),(60,12081062043),(61,117661972979867),(62,108210888628097960200814670),(71,132506520756388),(77,1116998822943662096),(78,1116985623434682453),(80,4169428084752130891808),(85,1135044011403026595),(90,9224371956932157210771),(94,1044962114592628775),(97,1135043459968409693),(98,57430433512784046031290513),(100,56630687875113),(108,2150158270771006118239079124811820),(112,77378373727310567179542673),(113,136350247157824),(114,72846340749790159054110855),(115,1013422626436186257),(116,436896998315434009),(117,210014908588079),(118,15089819494550180372486),(119,67077121941551),(120,218259904036963),(123,80273342496875),(127,136355616866513),(130,132506654990502),(131,32039670540121858879045636),(133,2398355979150169415697),(134,732948758531360015135107252228),(140,810742502202318980),(141,1026915284316102788),(147,10920936384940078211079),(148,12080382004),(151,10847144917140509089798),(152,138549404770413),(154,95668787273862),(156,4612194981816908365865),(159,402911936794567094396327479338964495679492),(161,32040297760945562395926534),(162,1387137825644060713),(164,309519165997544756919495245870),(168,549499634591768623),(171,1769972931565568044),(174,60479716868155),(177,56631359103041),(178,102266259734690),(182,76473745654668521815572648),(184,1720550987703787567),(185,102266259677346),(186,70126147096801536703266948),(190,25703202854),(194,1843224),(195,886454532439467931273647169540),(197,860289795288826018),(199,136904633532440),(203,12987070831176427241489),(205,46733606690841),(206,169880855437397),(208,563003286044246048),(209,1139543212245418148),(210,16644759636),(211,1441187617906565137),(212,9150630004536279687270),(215,10920981420936351916049),(224,2150183032292206961375767458684948),(226,62871780364733686727565457),(233,462804790350093481308189430282135533568004),(239,194065949990920),(240,102266662445202),(242,136904499298328),(247,626471413245774516029417267381),(249,463918595878305799),(251,9003096605238333579428),(255,1139547611097522360),(256,209463274037333),(260,210562785665086),(261,29319919527918515348176916),(264,2535563671855448907461402672087084),(266,1116994422614433833),(269,208915598762076),(270,4612235513113841639501),(271,15385134030717125541914),(273,9445818460806728515759),(274,1720442135448633391),(275,1121527164602982497),(277,14906410421716554973216),(278,188030649950295),(281,12953436322),(282,8892168410377017901201),(286,136903425523796),(287,4612194981816639873109),(288,1819512527936544812),(289,4612235509265148338261),(294,228700096462856),(299,188031454339157),(304,16980017239),(305,16644743264),(307,887298196832829572),(308,896305396087570564),(309,950348591616016516),(310,124804368744580),(312,127008962683044),(313,3800484189479333339156),(314,1459212463857246212),(315,4501501001627026997318),(322,187475122143324),(323,1468229558850871302),(329,153940822065177),(330,1139547059999383758),(331,9335174031760170688681),(333,881497936505247464562423439365),(338,15053020595190753755202),(339,923326993851793540),(340,68725785681985),(341,932334193106534532),(343,169328750534676),(344,986377388634980484),(345,115154353777909426801123369),(346,65894242622850078675615876),(350,14610298741271156064322),(352,4612235510914415779925),(353,15237470023728966729732),(354,1860114204955779159),(355,73753035317191154129739940),(359,96725429056282854917668884),(360,32040223973969267557703701),(361,36876406926329292692013126),(367,8781650092015765151889),(375,16644841556),(378,136904230830164),(381,563003285909987413),(383,188022797328471),(391,3689691126247949647876),(394,20804255763),(395,188022797295635),(396,16643784788),(398,1139543212379906212),(401,169331569106985),(402,277331515939669825596911108140),(409,1540287703718486023),(412,563012082741321798),(415,4612149942519683522601),(420,16980574272),(423,29139205824532),(425,4612194978517433884692),(428,1531276106215890964),(429,1531277205727518788),(432,1955517018993661739016),(433,9224385468831423414426),(435,3468379719917845553172),(438,4161183764),(442,262472305979671137239970709570),(443,1720437186975457367),(444,307041169708493863709275947074),(445,436899747228958752),(446,15089733919008555704326),(448,2679079),(450,8449568166842102784136),(451,1031448573777354916),(452,7707625171273862973942380303376430),(455,262463237744544753136515039236),(458,1139528367697461300),(465,9335034403677772824780),(468,210014103650369),(469,9261364504478491115668),(475,1261061224729354257),(478,10330613552982870097937),(481,1121523316177084485),(482,169876224376840),(483,4612122915425703338009),(484,34156213174253781957345348),(488,1121527164602982598),(492,1062977070777794724),(495,1720443784716410942),(498,2031779),(500,227055460081702),(501,12581165902558564524052),(502,8560320698775009263749),(503,188022327394355),(506,1071984270166769830),(508,136348636086288),(525,75264524470950088624341128),(528,563012082606809136),(529,1121523316176773159),(532,1387164214124494889),(533,75264635322576059558822052),(534,188022998622278),(535,1720442134777831503),(543,13429734148748914294828),(544,98967322140804),(547,3468379744108309454855),(548,9335151507164830122189),(549,626467786025566774630070681732),(550,68916667739741308687400985),(551,1121476580557750358),(552,1135037413527748780),(561,1044961022799683748),(562,1873550777609060432),(565,131957436039342),(566,596758434119235748101247860910),(569,15939599230480971186214),(572,15680241429891399680048),(575,15385395272484083482706),(577,8892375584756775329955),(578,1335320),(580,14647097636781151133702),(583,132506520821923),(589,309519165997544756919495286842),(591,1139500321626857493),(596,72845455265533977341075592),(598,4362510384),(600,1022418282630906004),(611,14020088513050138288205),(620,13209264933140576059430),(627,14020088513049668583501),(631,77380587593330983257538729),(632,15385134050510213890067),(635,4612194975767178092576),(644,25636487227),(649,1751936540138848260),(651,1769950938648330244),(652,1787965337157812228),(653,8276094665860639745236720700375072),(654,208915598770235),(655,1823994134176776196),(656,1842008532686258180),(657,11806353092076257017881),(658,1878069770264682516),(660,14352044320389790793794),(661,63140865368411048762361011645593272364),(662,3547445),(664,1711436585126027349),(668,14499618272979467206722),(669,16644743254),(672,3449113),(674,3514649),(675,3547417),(676,3219739),(685,1720443784716410974),(687,2892073),(688,3481897),(690,14794766178158820032578),(691,14942340130748496445506),(692,9003096605238333579460),(693,1819512527466643500),(694,1842030525603495980),(699,9445602261634255175839),(705,3137847),(708,3547447),(709,756685010740740136),(710,9224493560170953719986),(714,2535581006945598197911548173033504),(716,3547457),(717,1026940575633997924),(719,3252551),(720,119688268305299409180672066),(724,1026900988382969956),(726,954843394345042004),(727,1878068121400131634),(728,14610298737421724516418),(729,864771401797632064),(730,1134987379439861884),(731,1080944183911415920),(734,138550612820032),(737,116561185874004),(741,13134568224770857803817),(742,1544796801508032550),(743,3449189),(746,119687567288493311217205314),(747,12148129954),(748,1035908187637710950),(753,3514721),(754,684627416702812184),(756,1008886589873487968),(760,1157563658807279681),(762,3481957),(763,51509735027119074660946957828498800644),(765,3383655),(766,1441205211435089945),(767,3449191),(768,3481959),(769,1612350795918647366),(770,197366699671590),(771,53332153114689),(773,2271904730338006202848682145497134),(779,3481969),(785,136354073264332),(786,563012082606710825),(787,423388948346871828),(788,29058949182),(789,9445746397716004733073),(791,1715933587817988144),(792,20804059155),(797,1724940787072729168),(805,1747442840008957956),(809,15385147574503235821645),(817,67),(818,74357498236005667501834374),(825,1612356293946564646),(837,15385147574503101579341),(840,170982246301761),(844,14093875484396838723671),(851,1720443784515035223),(866,9445854497302006735029),(867,1612350795918647337),(878,436896998114107430),(883,1261030437329993735),(888,123314603042287727034376258),(890,13134644792563942072388),(894,936845490254913669),(896,1012738319093439253098075930628),(897,208915598639163),(900,136349240836228),(902,62871780364728738858016908),(908,107606942186589563183054925),(916,13577312605488510509093),(929,1711436586065633325),(934,12544240884268099321933),(938,3763487110841554223108),(942,12953329760),(946,12618036870511105556559),(947,210015110283326),(948,188022797295701),(950,3416421),(951,37782916774054983438344217),(952,169330495365145),(953,3383639),(954,3383607),(955,279244069765586952),(957,3416445),(958,210014909087809),(959,37783433354953239219109968),(960,4612172460519766794272),(961,2810137),(962,20804427838),(964,188022797295667),(965,20804255797),(966,1531274456680013844),(967,3383679),(968,3137917),(969,37783433377478385121067088),(973,12080283700),(974,12885590080),(975,1253460),(976,136899398893592),(977,688152),(980,786456),(981,9076870068535266394247),(982,623995533130310267332200071364),(983,194071990485086),(985,3121461),(988,3416405),(992,8043699247229109936261),(993,1878030185027371028),(994,210015110414430),(996,3449173),(997,25692699239112873404039188),(998,1720563081526624343),(1000,210015110414398),(1002,8376944688194368188018378387767378),(1003,1035947774888738918),(1004,2629943),(1005,170427658084359),(1006,37783101291041914310328352),(1007,1387155418031357977),(1008,4612194981816908103728),(1009,3023207),(1011,262470492037476332793191841836),(1012,3449175),(1013,7674638256169192398983),(1014,3416373),(1016,1253462),(1020,4612194981816908349520),(1021,3514709),(1022,9445854497302006636713),(1025,12987016787981436035104),(1026,8892199939422498898056),(1027,14020088513050473963612),(1030,169882936098908),(1031,563003285440045088),(1032,14020912673430140526628),(1033,25502392412),(1038,208915598811237),(1039,1540284404713799750),(1040,8264952076524132671509),(1041,549490835746865190),(1043,1711436585461653596),(1044,53199193144132843315757192),(1045,1261025489527644167),(1046,194072191909980),(1047,20669964324),(1048,1261054628464951321),(1049,210014103625815),(1050,1724931989905834064),(1052,3514711),(1053,170979897262150),(1054,226507784929372),(1057,563003285574426694),(1059,208915598770268),(1060,106113677852696),(1061,4612235516959917473824),(1062,136903559659604),(1063,423386199231971366),(1066,9445872513900143747292),(1067,1711436586065731629),(1068,15237474528977861886031),(1072,1616859344019447902),(1073,27716370470),(1074,1261030437799796743),(1076,563000536660877337),(1077,14020088513049064480837),(1078,37783433354950489835978772),(1079,8744801638765108428936),(1081,1878069770264944708),(1083,2531609),(1085,11363577184513824161817),(1086,77380144830940816776732848),(1087,1540401503171960870),(1088,2810165),(1090,15053034108739421585474),(1093,563003285439946777),(1094,382841706011426841),(1095,117660697501782),(1096,563003285440045081),(1097,68725651284000),(1098,563003285909807129),(1099,436895897461628953),(1101,1612349146651058246),(1103,3579091739247999860768),(1105,1720442135448969310),(1106,1711436586065731685),(1107,1121523316177813670),(1108,1333156202162733064),(1109,13577312601638340788271),(1113,20804149295),(1115,10330559509787811454981),(1118,8892375587506359509128),(1119,175926223003680),(1120,262472003526792244406432153644),(1124,7707949547534089733677800754200668),(1125,981902380337037398),(1126,9150521906050125414545),(1128,1387168612171005997),(1129,73753367372096930460377261),(1132,1121526065091354820),(1134,12544200348022960726041),(1135,4501514520123564343376),(1139,1603340847884836900),(1141,1116972981131706408),(1142,20669964308),(1143,20804280370),(1144,1400688210166300722),(1146,1261061226339966996),(1147,188572754436161),(1149,1022438075987951764),(1150,4501446951832146821140),(1151,1400686560898859058),(1152,35738289061920),(1156,9445818456959444811936),(1159,20804280373),(1160,138554573168844),(1161,1585320401457225760),(1162,32039854985043497655459884),(1169,1468229559052197894),(1170,1720563080654151745),(1172,188029843783767),(1174,12544348973408069525524),(1176,1031445275242807444),(1177,1585320401323090000),(1178,123706870472837),(1179,8412679160296561352741),(1180,1008926177124515936),(1182,106114751733922),(1183,11363649242107862130708),(1184,1711436586065600597),(1187,9445854497301939626165),(1189,770030744659466993303550107668),(1194,163284255154217),(1195,9003096605238199337156)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693847,get4 s2693847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6642a382930299 0x3cc271884b0c72 0x14c009406581ea 0x3c0cc81b1029a) (w 0x3d4079800b000e 0x107c26780648027 0x1a8434685950d0e 0x2ac2d481310d56)) (q (w 0x16cc068846f07ca 0x3c0058007002e 0x7e43ec852280cb 0x1a1c20f80128147) (w 0x2009c3e5035a 0x127c051831503aa 0x7f447a80a9005e 0x163c2c987750a82))) (q (q (w 0x4c068868d0a46 0x16cc032801d048a 0x2c003800f002e 0x22041984001890a) (w 0x41a5869a8027 0x6c406682588003 0x3c0008708802f 0x11aa000c00b000e)) (q (w 0x761fb83f10322 0x16142c4860108e5 0x19619d8708805f 0x1eb2051c4070cc9) (w 0x188a055c413096e 0xac415382ab0696 0x10cc1f540f38002 0x2ac1b785a90642)))) (q (q (q (w 0x1794182808b0b6a 0xd141a885ad0746 0x232c133826d08de 0xaac079893900ca) (w 0x1c2400082b1054e 0x3d61a2870881e7 0x11bc2cd80ab0139 0x162c13380f704da)) (q (w 0xe8c46585ad01e6 0xa9c158806501ea 0x27207cc0010556 0x1942d688cb01ee) (w 0x415582a70562 0x17941b7876e813b 0x2741a583511272 0x3cc2c580f90866))) (q (q (w 0x16d42d688cb060a 0xac403280f50746 0x27600082ab054e 0x3dc1a280350b59) (w 0xaac15880651196 0x1c2404e8001054e 0x176426280a2813b 0x201c31685fb0d8e)) (q (w 0x2742c58269099e 0x137431180ab0b52 0x99c15382ab0562 0x276237826d0002) (w 0x16b41b7834b1271 0xac415382ab068a 0x276384809d0002 0x16d41d183450c45))))) (q (q (q (q (w 0xaac1588065013a 0x145a032c001054e 0x124034409d8102 0xc14009877080d3) (w 0x1fb43bd88108027 0x20408180508147 0x3ce1b883b48157 0x3d641788770151)) (q (w 0x50a07bc93d0aed 0xefc21540f985aa 0x59c0f64109896e 0x5661cc81a08263) (w 0x8420afc1ad0841 0xc3447f416788b6 0x5920c1c1dd0c62 0x135445141918326))) (q (q (w 0x16942cf8539057a 0xc6c19d83948333 0x21fa0d0c79b0db2 0xbe09285cd005e) (w 0x7462c485ff09b1 0x123424581770321 0x20b41d741918442 0x76c1c7420586de)) (q (w 0x19140e886408427 0x66403e41d189ea 0x6662fd878f00fb 0x8ca104c2090ecd) (w 0x1b2a132c577037a 0x1e6c19d836f0582 0x68636b81a1099e 0x80627083990401)))) (q (q (q (w 0x4a2134c3990411 0xbdc43e41298342 0x9b622285688343 0xaa2146c0930651) (w 0x1d943f342938732 0x1d60578074854f 0x2be025828b0709 0x130413d83130519)) (q (w 0xaae3f18474851b 0x11aa0ddc1bb0465 0x21c04e41938326 0x8840b7818a813b) (w 0x1a617c80688317 0xf5a00dc01b04e9 0x44e261811302ee 0x5de000848f0d49))) (q (q (w 0x99a158c4c311a5 0x16da133c3db07da 0x99c08b82bd80ca 0x435241178986) (w 0x24404a82bc8003 0x199c0228668812b 0x1c74022872c84cf 0xa1c1c0812e8583)) (q (w 0xbe6432851885ef 0x4be0fc812f03f5 0xca6129816909c5 0xe06182883b03f9) (w 0x214bc4b5052d 0x12f422443958906 0xf5e106841a8747 0x6420d0c40f0341)))))) (q (q (q (q (q (w 0xcc17b418b8316 0x61e0ea81868323 0x7ba015c5030055 0x6ac08541ef897a) (w 0x14604080508217 0x6ae213842508fd 0xbde33c808b0db1 0xf960ea894b03f5)) (q (w 0xc7c190821b05a1 0x9b613c826c8437 0xaf20e2c1cd0389 0x16c03442d18012) (w 0x1a6127823280b7 0xdcc1b5812501f1 0x1f6c0fd8331065e 0x1ee43ba87730642))) (q (q (w 0x754182853f0a7a 0x3e4197424f8116 0x22412640f98662 0x50c3aa86530082) (w 0x194c19487e6849b 0x17442e485990ef6 0x494091824d0662 0x7f41cf839d023e)) (q (w 0x47e18282450552 0x9360208089014d 0x124c0fa8329071d 0x7e40fe81dd03b6) (w 0xf6a0fac663048a 0x1304088827d11f6 0x104300818684fb 0x25540fd81410b0a)))) (q (q (q (w 0x2cc1b141418206 0x61e1f187cc8167 0xf921b1c34b0ec5 0x38432b438f824a) (w 0x181c37640e1876e 0xf961b1873d076f 0x24fa1f5c3510ec5 0xc1422380ed033a)) (q (w 0x4ec3ef40ed83aa 0x17442a3852d014e 0xbdc09dc769109e 0xc141cc83eb0cf2) (w 0x75436083630e7a 0x22c09d419d8db2 0xeda09dc1d5060a 0x1d8c1b1873d0a0e))) (q (q (w 0xbdc36283b685ef 0x6741b1873d0802 0xede3b18753098a 0x1bb21f2c25107c9) (w 0x13140ce83e5128e 0x6721f2c7630ea6 0xedc1b185f10b7a 0xe6401743b787ca)) (q (w 0xd8c39e8761005f 0x3821f2c3b70d82 0x1bb4342853d0406 0xbdc1cc860707d2) (w 0xd8c39e86ab07ca 0x1b04092819d0ec6 0xfac33c40e1876e 0x7e3ad801f01c2))))) (q (q (q (q (w 0x38613c886f07a9 0x3ca0cec49d0755 0xe5c1c982a50de2 0xb2c22840f38a36) (w 0x14a4325417982f2 0x116409083e68597 0x1dcc1f781f88243 0x71c11a42f78eea)) (q (w 0x6be2af81ae838f 0x8d61b78305063d 0x1e603d80790965 0xdc41d782bb09c1) (w 0x73c18087ea80f7 0x86010830e863f 0x1c0c1b9836b0c15 0xafc435415582aa))) (q (q (w 0xefc1fd82b086c7 0x8cc0dd88288563 0xe643c489008757 0x8ca1dbc0d111ee) (w 0x2de06d80b7018a 0x21b43dc847108c9 0x84a062c36f0642 0x8bc09441dd83ba)) (q (w 0x1cbc00f871e8427 0xf9e1f1842c87cb 0xd1439580e90e35 0xfae39c86750676) (w 0xfaa1f6c36f0641 0xfae10983510696 0x5ca1f7c33b0e55 0xa7440283d7031a)))) (q (q (q (w 0xe5412e82210316 0x1064283820d0396 0x73c18088c882e7 0xef4190864d0922) (w 0x14b42a287fb0c72 0xf1c35a87710af6 0x5cc20c850706de 0x8dc1f2418b8116)) (q (w 0x1c520c5c18b031b 0xe641f482c5024a 0x51421483248443 0x15cc2ed84e300f6) (w 0x82412482210c5a 0x8cc1f2817b099e 0x7543498717046e 0x50203dc70f0732))) (q (q (w 0x1ec3594141824a 0xd140b984190316 0x1ee19d821307d6 0x189a0a2c80d0289) (w 0xc14223836f0912 0xaec21f418b83aa 0x8261b7820b10da 0x10fc32982bb08c9)) (q (w 0x1f240e9420b86de 0x35431982e505d2 0x82c3c084e10efe 0x18241048085011a) (w 0x514223818b0a9e 0xc1433184cf0732 0x99c1f2836f03aa 0x94418d833b0cd2))))))) (q (q (q (q (q (q (w 0x5cc109865d0ce2 0x1e8c1f5835100f6 0x92409f40d580f6 0x25544118183011a) (w 0x40c09283bb04e6 0x1ebc499413f83aa 0x210c143892305ae 0x51422385ab027e)) (q (w 0xc1433181d501da 0xf941cc84cf06de 0xc6c19d866904ce 0x5cc32e80d50f46) (w 0x84c1a8807b0ce2 0x22c1c7407b87d6 0x17a4039851681ab 0xc0418f86fd0a9a))) (q (q (w 0x10c32780d7039e 0x93441886e7014e 0x11433f873d049e 0xd1439087110116) (w 0xd2c39a86b70676 0x1ea412881730cc6 0x10e10983eb00f6 0x223c2e183c70eb9)) (q (w 0x10c0c6833b068a 0xdea03dc33b068a 0x212206bc36f060a 0x1ee1a8804300f6) (w 0xf9406580d70eb9 0xd142e1832b068a 0xd9a076c1290462 0x1ec076413f824a)))) (q (q (q (w 0xcec447407b8086 0x502021c04300f6 0xe84059407b83aa 0x3b6021875e8167) (w 0xeaa0a0c5890f09 0x13c202bc04d00ae 0x244c1bc414583b2 0x60e3c786a682e7)) (q (w 0x19a20c5c33b07c9 0x28c2ee418d8676 0x1d84445871a8413 0x22c496420b8cea) (w 0x8c624984e28443 0x1c82127c34b0e79 0x114390425d8696 0x8c611881e884e7))) (q (q (w 0x3ca076c0ed0dd1 0x4a2143c5210bc6 0x32c4184025804a 0x16ec0628182853b) (w 0xe6418282210116 0x222c01240c5899e 0x8861c982fe804b 0x802018c03101f1)) (q (w 0x133c1a2866706de 0xaee1a886668403 0x229a16bc8570a55 0x11c40c142e59252) (w 0x80427282050c5a 0x60e26783990086 0x211a100c2730e21 0x8163bd88730786))))) (q (q (q (q (w 0x198c0fc81dd03f9 0x13fc362826083bb 0xee401b4273898a 0x1984139818c806f) (w 0x1982139c351080e 0x9cc33c836f0306 0xd440c687a906a2 0x181c3d041838f46)) (q (w 0xd4433481830f52 0x63616381088307 0x25020c1c33b0305 0xa4c16286df0c5a) (w 0x8941c44273899e 0x1dd43c7877b03f2 0x198c129858f0b22 0x7d2112c245099e))) (q (q (w 0x18b429e8589049a 0xcc417b85d10b1e 0x7720fac305048a 0x2415a41dd849a) (w 0x8960d68224849b 0xad6008800d05a1 0x1fa40fe84230661 0x1df432286410b12)) (q (w 0x50432242c7848a 0x506122877d058e 0x6361fe83bf0319 0xe020a0c4cf0281) (w 0xf441f9827f023a 0x7c122814108a6 0x1c4437187210402 0xff41df84c50696)))) (q (q (q (w 0xc5408f41418676 0x1df40ae86450b12 0x91426783050cc6 0xb40bd8134823f) (w 0x55419481431182 0x1dd43bd86530b1e 0xfd408e81fd0b02 0x133c33183e108a6)) (q (w 0x9fc1ce839f048a 0x47c3148644826b 0xaa40fa81350efa 0x1adc0af84cf048a) (w 0x7c39884070e6a 0x80401a81830e42 0x50439a86e30e42 0xd611e834b0676))) (q (q (w 0xd208fc5d70251 0x1c8201ac213068a 0x3412641358676 0x55612283b68283) (w 0x60c01a833b0e1e 0x57e1a280430f3a 0x4a40c1833b0899 0xefc0f7417b806a)) (q (w 0x10040ff820702f6 0x57c094804507de 0x62c448818283df 0xd40af831b03de) (w 0x7bc139818a847b 0x100401a815f0636 0x8f419d86e10dd2 0x84c139415f8086)))))) (q (q (q (q (q (w 0x7be01a8407068a 0xd41d282130a21 0x102426281290ffa 0x8f60af846f09ba) (w 0x190c270849b09e9 0x93626786630c6e 0x41a139c33b0e4d 0x150410d8865116e)) (q (w 0x148c2c885930ef6 0x34433185670482 0x10dc23c85e0820f 0x93210dc80305ce) (w 0x16ec3c787fb0a12 0x5ec113845302be 0x9360f7823d006a 0x6b427b821b020d))) (q (q (w 0x8bc370410781a2 0xcec35a824d020e 0xf040c1815f0252 0x8f40bd822708a6) (w 0x41e0f78273006a 0x63210dc33b0d69 0x199416d82b51152 0x1314016803d0246)) (q (w 0xefc23781290976 0x86c0bd822707fa 0x41c1aa81ef047a 0xd40af81830aba) (w 0x20c04481d2831b 0x63414283ed0107 0x5ec1e081830cc6 0x7bc11e8273006a)))) (q (q (q (w 0x41c26883070546 0xd6c1e18530831b 0x41c0c687b90ef6 0x7bc11e817b006a) (w 0x63614888a6820f 0x7bc11e820502f5 0x17741cd83ae82f7 0x57c08382e302f6)) (q (w 0xcec3874107806a 0xdbc083415f868a 0xd601a81ef02be 0x62a083c23b0251) (w 0xd4083817b868a 0x78c130825c806b 0xea4370418b806a 0x112c2b982970f1e))) (q (q (w 0x78407d80050fbe 0x11ac14881610212 0x114c0af84c5003a 0xd7c26d858d0722) (w 0x62c11382dd1196 0x101c1df83a304c2 0xd40f181830676 0x1427d8854800b)) (q (w 0xb7446584db06ba 0xe8c0c5822704c2 0x78c19d8407077e 0x51c0c64005806a) (w 0x5b4221831d11b2 0x51e01a81e303fe 0x151433e829d018d 0x42407d87df0af6))))) (q (q (q (q (w 0x11ac0c98291032a 0x232c26d8079003a 0x57c1a284b5098a 0xe8c0c5822704c2) (w 0x51c0028407077e 0xd40f181830676 0x7544318572800b 0x229c08e8771003b)) (q (w 0x9840af80050512 0x1601a81e30306 0x24dc14b88f50dc1 0x161c3f6854510f6) (w 0x98404581d50b02 0x1e60c1803503c6 0x1e448782370dc1 0x57c19d818b000a))) (q (q (w 0x1601a81e304c2 0x1c3a03cc3c5127d 0x4c38840c79116 0x1a4448741098e42) (w 0x1dd402a4147899e 0x75400987710ae6 0xc8415f80f88027 0x1f6c1ac87350f96)) (q (w 0x75409d83c7060a 0x15cc3b987750116 0x1563ef857b0ff6 0xf8402a80250e41) (w 0x5ec19d834b0306 0xd408183c1000a 0xf2c21d801a804b 0x17d4289859d079a)))) (q (q (q (w 0x1e42bc803d0082 0x40c0ea8663127e 0x1561b884e68037 0x9040b0c0430f39) (w 0x9d41e7843d0866 0x147c289859d00aa 0x17d431c878b0fb6 0x15cc2bc852d0eea)) (q (w 0x1c4408181d50cc6 0x12441a287170696 0x1254186801b010e 0x140bd802502be) (w 0x7540f38183006a 0xd200dc0350206 0xd2c1a287110dba 0x15600d802502be))) (q (q (w 0xc8c2b98773009d 0x10403c404f8246 0xadc23e416d810e 0x88407c84330b96) (w 0x10c3b985f50c2e 0x1e742b98579027a 0x204068893f00f2 0x48c0b6804f0156)) (q (w 0x1c4438b801b00aa 0x7541f0802502be 0x5ec1a2834b0306 0x7e200dc035000a) (w 0xfdc0c883b911e2 0xcc4197827f05aa 0x101c0ea84c507c2 0x47401a800502f6)))))))) (q (q (q (q (q (q (q (w 0x155c04e88ec804b 0x17442c4852d025e 0x75433183e1004a 0x6e0c1801b006a) (w 0x133c35380370b5d 0xcc42e488390c86 0x101c0c181d50212 0x5ec19d83450696)) (q (w 0x6a012c035000a 0x1c8200dc0250066 0xd2c0c18033818e 0x140bd833b068a) (w 0xdcc0184037806a 0xc841ac81ab014e 0xc63dc81e30116 0x20e401883990e21))) (q (q (w 0x213c2c085870a8a 0xdc012801b03f6 0x60c01a81d507c2 0x140bd83450696) (w 0x18b445280428037 0x1c4414982c50f3a 0x6c2488037060a 0x5ec1a2834b080e)) (q (w 0x474172401b800a 0x19042c487e903f6 0x114c1cc86a70c8a 0x7543888713044e) (w 0x5ec1a2834b006a 0x4a012c01b000a 0x941e38731077e 0xd2c2038183098a)))) (q (q (q (w 0x6c01a800502f6 0x141c1324005806e 0x138c3d988ec8027 0xd9431688268037) (w 0xc646884e2804b 0x207201ac2070251 0x66201bc55b0f22 0x201c3c9862d05ce)) (q (w 0x133c1dd84550866 0xe9c155807c809f 0x156c217804f06e2 0x115421984cf0776) (w 0x1561018128809f 0x1aca03cc46f0085 0x1ae410d8345047e 0x20d42ad407d800a))) (q (q (w 0xd2c03e86b6813b 0x1aca03ec0790d7a 0x1b0410d8345008a 0x1e44413407d80fa) (w 0x1ca41e5404f809e 0xd2c35f40ab886a 0x26604c812881f3 0x12640eb817f054d)) (q (w 0xb3c1b485fd04b2 0x14943b9859703d2 0x14fc29e85450fda 0xdc4292410981a2) (w 0x1aba084c53f0212 0x1435c807d02c6 0xb3c06c81e880fb 0x36612a825902fe))))) (q (q (q (q (w 0x1f619d807d0d69 0x4a2091c2390251 0x130c09440918122 0x4f61148128825f) (w 0x462087c10f0251 0x7c4094411983c6 0x5ee258812882db 0x20820bac1e302e9)) (q (w 0x78c130417f83c6 0x62e0f184408307 0x4a208bc1170251 0x25409441138226) (w 0x6360ce8128812b 0x1c52094c2b10251 0x6ea0c8c71d000a 0xd8a000c1cf0002))) (q (q (w 0xc9c184830f0922 0xe2c15a41938642 0x23ec1ee419586fe 0x49400e80548333) (w 0x14392820d0d6a 0x15143738192803b 0x16042c387b90ef6 0xd2c390836f03f6)) (q (w 0x1c3c04587df0202 0x143928125068a 0x1cbc00e820d0d6a 0xf0402a81d5046e) (w 0x1543ef884c8203 0x40449b401d803a 0x7602a820d003a 0x15634b80f70cf9)))) (q (q (q (w 0x3de0c880450e49 0x8c2080c17b07b5 0x7a0bdc7ed0ef6 0x26c02c401f808a) (w 0x255a022c15b0caa 0x19a202cc279088a 0xf6200ec01d041e 0x19ca04dc417021e)) (q (w 0x7420adc4930c0a 0x11540c9c125048a 0x13e1b7804e833b 0x2ba0d5c19f1155) (w 0x5040ba826b05e2 0x103c13d81770626 0xc4c1888140815f 0x10b40c382c28283))) (q (q (w 0x1e3c3b9839907d2 0x2be18880ae82eb 0xc6c3ce82930e59 0xd041a2873b066a) (w 0x84c37541878426 0xe340b6893083a3 0x110c0d183d5095e 0x9ec26081870ec6)) (q (w 0x121a0b6c345081e 0x61e11981bd08d2 0x7863ce80d102b1 0xe2c07f8623030e) (w 0x103c0bb83d306fe 0xd0439d831b0f46 0x1d8c1b283350e5a 0x1e8a0c3c345071a)))))) (q (q (q (q (q (w 0x1a0a0f1c76303c2 0x56406786550e1a 0x3fc3118233037a 0xd941bf80b9017e) (w 0x61c02c81e30173 0xc6c3d184c102ee 0xcd439683410e76 0xd141c6876306ca)) (q (w 0x1d8c05c873a830f 0x5dc0c3808f03c2 0xd0439d831b0f46 0x1d8c1b283350e5a) (w 0x462047c345071a 0x1a0c0e281cf0f82 0x3fc06580cf0caa 0x5660ac80b98c46))) (q (q (w 0x24c447d80590281 0x61e047827b0982 0x14641d981970ba9 0x15ec01d803f0bc6) (w 0x61c03f81ed06c2 0xb8418082f10caa 0x34402887570e0e 0x1cec18d87a30f3a)) (q (w 0xcd41a2872d0682 0x1dcc116403b82da 0xe42b989310542 0xd3c07a882f00fe) (w 0xcd4396840f04f6 0x1cec3d180d1011e 0x1e740b68341068a 0x1d8a01dc03b0636)))) (q (q (q (w 0x1cb401d803f8306 0x3ec0b68335068a 0xac28184ee8077 0x1a0c05d83aa8057) (w 0x32c06780390caa 0x15ec2a2834f014e 0x2bc498807f03da 0xc6c3d181770342)) (q (w 0x23c07d83410e76 0x72c088816d068a 0x39411940af8076 0xa3438488eb04b6) (w 0x5dc09b8111015e 0xd14207808f0076 0x3960b6818b015f 0x16c42a3805105f1))) (q (q (w 0xda41b885d10172 0xa8413f8159103e 0xc4402c82cd05e2 0x24c447d81870606) (w 0x540148115004e 0x1d8c05786bf01ca 0x130407d803b0056 0xc6c3d1840f04f6)) (q (w 0xd0439d87570e0e 0x5b419a83450e5a 0xa344664027811e 0x19543418301039e) (w 0x1cec18d87a3019e 0xa60478341068a 0x1d443968399027d 0x1e8c01486bf00fe))))) (q (q (q (q (w 0xcd41a0873b0636 0x9c23188fb04e2 0xd14047827b081e 0xee08480a48057) (w 0x1e8c015879d01a2 0x1cec3ab87070636 0x5b419a872d0682 0x68c3b182710ea2)) (q (w 0x118c47d807f068a 0x23c13d840f004e 0x1e8c01d879c8057 0x1cec3ab87070636) (w 0x5b419a872d0682 0x68c3b182710ea2 0x118c47d807f068a 0x23c13d840f004e))) (q (q (w 0x29408e80468077 0xa3404b88eb029a 0x1e8c01d81cb03aa 0x1fc1a2816d0636) (w 0x103c013846311f6 0xac09b808f04f6 0x34401486ea804f 0xd043d1873b004e)) (q (w 0x98a013c31b068a 0xd1c33b86eb01a2 0xae01787508053 0xe141ff803b8d7e) (w 0x9c43a840478542 0x1d7c35f8119005e 0xcd43968263004e 0x1dcc3c787cc80b3)))) (q (q (q (w 0x72405d8066811f 0x114498809900b2 0x17402d80490282 0x195401480cb0006) (w 0x19dc1318683019e 0x15c15e4003868e 0xbcc1458046808b 0x5dc02280490006)) (q (w 0x32c013875f04f6 0x1a0c06786550052 0x1cb41a3867704c6 0x6ec4664003866a) (w 0x5dc001819505e6 0x33c32a8029004e 0xd1c33b82630d06 0x405f806c8007))) (q (q (w 0xa340ca82f300c2 0x33c32a86830006 0x9c065802904c6 0xaa000c3470cee) (w 0x1cb439d87ad077e 0xe0c1c5838d053e 0xfe415e828d066a 0x1304031804d0092)) (q (w 0xe013875f04f6 0xe6417581df0765 0xe400080270ebe 0x19dc19a872d0caa) (w 0xc1a0873b068e 0x13ac16489108007 0xa6013827b0136 0xb2401384eb1221))))))) (q (q (q (q (q (q (w 0x11613f80c88057 0xbcc1da81af0ca9 0xa5402282a105c2 0x11e3af873b06ca) (w 0xed42ed878f0d31 0x1cec3a8836505c2 0xa82024c7630ebe 0x1cb40238049008a)) (q (w 0xefc07d8751066a 0x130401583d507b2 0xd1c33b802704f6 0x1afc1a080030002) (w 0xe643ee402b8052 0x9c017875e808b 0xa435f83410e76 0x14ec01583ff0ea2))) (q (q (w 0xcd401d872c8053 0x502015c0270ebe 0x1eac15080e105b2 0x5dc1ff8117051e) (w 0x129c013827b0982 0x43c1c3403b8626 0x24c447d803b0056 0xa4001827b0132)) (q (w 0x21941be402984c6 0x11429d402b814a 0x1eb41df803b8ea2 0x43af827b0982) (w 0x9c1b2876304c6 0xffc01d40478716 0x4013875f008e 0xee1b2876304c6)))) (q (q (q (w 0x151c2ed802b01e5 0xc0c40f85d10ee6 0x25c13e89310d7e 0x9fc147828d057a) (w 0xefc1ff87ad01c2 0x1d5c383827b0982 0x9c3af80030002 0xcd439680290ec6)) (q (w 0xd1c33b82630076 0xac3c187008007 0xa9442c85da808f 0x24c4181804701e6) (w 0x1c1c1b88369012e 0x1d7c3b180010eae 0xec19a872d004e 0xc3a8867704c6))) (q (q (w 0x5401483470d7e 0x12610480f2808f 0x14842a18561024d 0x5402380490056) (w 0x1d7c35f87570e0e 0x1440018751004e 0x1d8c1a3867704c6 0x401483350e5a)) (q (w 0x41b48044802b 0xcd439682630ec6 0xc3a880270ebe 0x1260158048808f) (w 0x1c1c02480a30a7d 0x1cb43b180010eae 0xd1c33b8263066a 0x9c3af86bf0052))))) (q (q (q (q (w 0x21c3f681ec8093 0x14401585210a7e 0x17ec44d832c809b 0xe5c22b82810ee6) (w 0x3cc15285db00af 0xa3415e802d009a 0x54023804906e2 0x1d8c00087570e0e)) (q (w 0xcd4396867704c6 0x1afc01483470076 0xc3a880270ebe 0xdc421b8846802b) (w 0x1344272402d854a 0xac02b802d06d2 0x17742ed85470ef6 0x1143a8402d8bce))) (q (q (w 0x1fc0cc40458ebe 0x75c28e81e90862 0xe9c19740478982 0x12609081ab092a) (w 0x11402480470ad9 0x1dec3b985fb0c2e 0x14fc29e85430fda 0x3f401680f30056)) (q (w 0x9ec35f801501f6 0xa400087570e0e 0x98c013875f0ec6 0xc3a883470cee) (w 0x5601d83350e5a 0x19dc0148001069d 0x9ec47d807f068e 0x5407d83870076)))) (q (q (q (w 0x15ec0438286802b 0xae028882f069e 0x24c42c0807f0f85 0x7cc096830303f6) (w 0x1d7c00a81d50056 0x43ab8707004e 0x19dc13180290ec6 0x1cb40018751068e)) (q (w 0x1f32000c03b066a 0x1dcc3c7839908aa 0x1dcc1cc87cc8007 0x60c39640158f1e) (w 0xa60008029066a 0x244c321883306f1 0xcbc44f85db1072 0x2841cc8455011e))) (q (q (w 0xb631c88568057 0x1ada01dc07d0d7d 0x1f5a01dc03b01f2 0x180a022c623000a) (w 0x56c0c9404790c2 0x14392872b08aa 0xd1444b870e8093 0x1c843f88669009b)) (q (w 0x223408340518696 0x19a406883450e1e 0x15e1a587210fe2 0x11bc02b80430dc1) (w 0x1b84092804880af 0x14392803b046e 0x18ec27a404980ae 0x13fc02a804880af)))))) (q (q (q (q (q (w 0x1443704049803a 0xea024c1070092 0x43c01d405182a6 0x16611a801e80ab) (w 0x1c9202dc14f0075 0x344327405d800a 0x34c33540638c8e 0x4e43a34067819a)) (q (w 0x1b63af87630ea2 0x18a03ec41d0075 0x210c00f406380ce 0x1fe329801e80cf) (w 0x402047c0c5003d 0x11840a84097825e 0x26e12f82ca8133 0x7a034c069016d))) (q (q (w 0x133c0b840a381ae 0x2de04581c0815f 0xea05cc1c30075 0x72c01d40bb836a) (w 0x31620a803a817f 0xea064c4110075 0x101401d40cb882e 0x35e205803a81a7)) (q (w 0xea070c20d0075 0x6e401d40e5839a 0x3d60db803a81e7 0xea029c0530075) (w 0x4cc01d404b8096 0xd601a803a81f3 0xea07dc14b0075 0x4dc08d403b829a)))) (q (q (q (w 0x40609b821681fb 0xf6a015c01f0055 0x22f2084c12f00aa 0x422087c07d00a6) (w 0x69c11541098192 0x58c2d94111819a 0x1941a585e90086 0x113c38480050bb2)) (q (w 0x640f540658e12 0x63a00cc087014e 0x3cc0b24115800a 0xd4439d40b98172) (w 0xcc416a832e81e7 0x91c23087d0822f 0x46e1e281ec8233 0x44006800900c9))) (q (q (w 0x87a006c0610013 0x55c05684d303b6 0x460d9856f0a92 0x3c003800b00c9) (w 0x2e079866a800f 0x3e02a80c90075 0x36c038800d00dd 0xcf433b400d81ca)) (q (w 0x1fb42cb80d880c3 0x19da032c53f0a8a 0xcac44b806f8fe2 0x3432a40718676) (w 0x692006c0ff07f2 0xcac0af40ad80e2 0x1cea038c0ad00e2 0x1c619d8071066e))))) (q (q (q (q (w 0x1b7c371836f0dd9 0x15e22a8056815b 0x10e442b81310c5d 0xcec03883488193) (w 0x1c619d873b0186 0x24c05880690181 0x1c2034c00701ba 0x11740b34071866e)) (q (w 0x30640688ec8127 0x261c5837f0011 0x1d8c03884cf0181 0x22c0d24071846e) (w 0x1c72038c67700e2 0x1bac33b8335112e 0x1c619b873b00e2 0x15da060c00702c9))) (q (q (w 0x1c08f40c3800e 0x36e003823281b3 0x992079c007038d 0x1c00940ff800e) (w 0x1e00380b88027 0x1c619d833d00e1 0x6c31680870585 0x2e621984cf103a)) (q (w 0xfe038803f0e59 0x1db40a2829b0a41 0xa0c1d686f10a8e 0xeec46f86450c7e) (w 0x1c1c3a888a3008e 0xda41cc84cf0eae 0x47e21980710e5a 0x1d1c08f83e10171)))) (q (q (q (w 0x23c1cc871d0052 0x2e63af80710e5a 0x23b448a852d0059 0xb604584cf016e) (w 0x14b415780c90fcd 0xb205bc2d70c72 0x438e837306d6 0x1c439683c109ba)) (q (w 0xb4a016c7070eae 0xb4064c281073e 0x1cb4000871d060a 0xb626784dd00e2) (w 0x47e15f82b90791 0xdd40458099016d 0x47c26787570e0e 0x2de22a84330776))) (q (q (w 0x133c140839f008d 0x2dc1ce8036808f 0x1cb40168747008e 0x75447e402d80e2) (w 0x3c4182808b099e 0xde3ab87070b62 0x1374000871d0782 0x45a05bc0710e5a)) (q (w 0xe7c3e286410fd2 0xc141b980b708b6 0x1c439680010e3a 0x6a05bc75f09ba) (w 0x10cc18c808b099e 0xb405b875f0e8e 0x19dc3af803f0172 0x6c1b582ee8037))))))))) (q (q (q (q (q (q (q (w 0xfc33b80b90e76 0x406a871c8037 0x1cb43ab87070782 0xb5a016c4dd00e2) (w 0xacc08f805f033e 0xeec023810306ae 0xb43a3806d0866 0x1d5c383875108aa)) (q (w 0x1d7c26e80710e5a 0xf8401b402d899e 0xdcc038872d0782 0x1374000871d06d6) (w 0xdc1cf813a806f 0x1c439680010e3a 0x18943a3403789ba 0xfc00d802d006e))) (q (q (w 0x98a00dc75f0cee 0x22c3c6402d8732 0xb1413140378e3a 0x201c31680710e5a) (w 0x133c26e80010e8e 0x43a3862501ae 0xa14190405f89ba 0x17c38e808b060a)) (q (w 0x6c038872d0cee 0x1d4401f84cf0ebe 0x1b646e871c80bf 0x239c10e80230135) (w 0x10cc1dd87f90dea 0x1d5c18d80010e8e 0xe7c01b84cf09ba 0x1e3c3e485cf0ab6)))) (q (q (q (w 0x1c4396862d0c66 0x17c267867709ca 0xde3af801b007e 0x209c3a3800100d9) (w 0xddc31f87b90ef6 0x19dc02f80370616 0x137400d80710e5a 0x3fa000c75f007e)) (q (w 0x33c1a7401b842a 0x19dc00082ad001a 0xc0403488cc801b 0x241a780cf0caa) (w 0x19dc00080bf001a 0x161c41c83328013 0xc42b585f70a3e 0x2040ba862d0ae6))) (q (q (w 0xe6426781d5010e 0xde13482490496 0x1ac254817908d9 0x33c32a83f90602) (w 0xdc006834f0012 0x1c439687570e0e 0x2fc03e87510cee 0x8dc3b180dd004e)) (q (w 0x1d1a004c6eb0002 0x1c74013800900f6 0x1cb433b800101d2 0x95a004c75100e2) (w 0x1dc2b989090ee6 0x142c06d82230ee2 0x1f41a0871d017e 0x19dc038872d0002))))) (q (q (q (q (w 0x1cec071850b0036 0x2637580010012 0x36a006c0cf1055 0x19541fc83010952) (w 0x23b4040851f001a 0x15cc00c80310ad6 0x924162862d0a7a 0x1c1c26782690496)) (q (w 0x420181d50eae 0x19dc0c1876301ba 0x10a2006c0710e5a 0x1d1c00682c50ae6) (w 0x754074871d004e 0x1cb400084030cee 0x119c06d400d80e2 0x3fc10a80bf0916))) (q (q (w 0x3439d82fd0a16 0x1bac00080090806 0x5a42b640098d06 0x46445f8259110a) (w 0x1e3c2cb881309c6 0x14fc29e85450ef6 0xc4008400d899e 0x6043f6877b0102)) (q (w 0x12b40a3858106da 0x133c0ea890f048a 0x5ac057856c8023 0x1e3c2cb82af110a) (w 0x15143f6852502f6 0x29c08d853f0a7a 0x1d8c01682c08033 0x194052401b8e5a)))) (q (q (q (w 0x9e43483730116 0x9c066846f0021 0xd0438e839f073a 0x6c39683990e76) (w 0x19dc00480710002 0x1d2008c7070eae 0x7a407985730432 0x146403981d9119a)) (q (w 0x64008803d0082 0x152c01380cd0caa 0x21a41b985a10aca 0xd0438e808b060a) (w 0xe7c39d868305fa 0x1d5c3838399073a 0x400d86770e5a 0x1cb2000c00900e2))) (q (q (w 0xfc00080710552 0x2ec06d40018012 0xdbc12140098186 0x41cc84cf0f3e) (w 0x4601f80710e5a 0x4439d834d0001 0x461a886708003 0x52200cc7f10cd1)) (q (w 0xddc28484e3073e 0x14b43c786390ab6 0x75407781e90ae6 0x200dc4cf08aa) (w 0x12439740278696 0xc61a28000805b 0x13fc07080090cf5 0x7c018871f0dbe)))))) (q (q (q (q (q (w 0x260388001005a 0x1c44002802f01ed 0x7c00480310e3e 0x3b40388001005a) (w 0xc2c0b983b08013 0xe64001802b0bb6 0x3dc37787170142 0xb400f871f000a)) (q (w 0x2406880710002 0xb400f80310e22 0x99a001c0710002 0xb400f871f0f3e) (w 0xc4001800100e2 0x140b1874e8007 0x1c401680090e72 0xe01380010006))) (q (q (w 0x31a004c08f0e29 0x1c8403880030062 0x14004402b80e2 0x24377801a8013) (w 0x1bbc38b8009006e 0xc0188001011e 0xbc38a40098056 0x4004808f000a)) (q (w 0xb4a004c02b0062 0xdcc10888c10502 0x6a017c4cf060a 0x1ccc04f817f0dee) (w 0xac0048711000a 0x2601880030002 0x1ee43bd882703a5 0xb4c31f82e70506)))) (q (q (q (w 0x1a9c042808d013a 0x11541a983990192 0x4541b78305099e 0x6401882bb0022) (w 0x4001866300e2 0x2004c0090016 0x1ce4105801186a2 0x24018800309ba)) (q (w 0x4c33e4003804e 0xc03886e1003a 0x13400040098002 0x1c82004c0710012) (w 0x1c3c00080090686 0xd2c019400980e2 0xc6c0388001005a 0xf9c1f440098012))) (q (q (w 0x4e1cc8773002a 0x4001846f02c1 0x403c8002802b 0x7c44586e28037) (w 0x9c00a801b0012 0x191449282f4802b 0x243c2c385891072 0x9c00480150002)) (q (w 0x240cd80148013 0x117c14082768013 0x243d14015873e 0x19bc19f86608037) (w 0x760048001000a 0x43c3e4826f00b1 0x204c13f80630c66 0x2c1b780670146))))) (q (q (q (q (w 0xc23780430cc2 0x6400d801f0002 0x41a580710012 0x6400d801f003a) (w 0xc237804300e2 0x9c00580090002 0x1df2000c0110012 0x4083400387c6)) (q (w 0x2e0b187528013 0x84a008c1630059 0xd14014401b8002 0x674092815a803b) (w 0x5bc028402788aa 0x1c72014c00100aa 0x744037801d0c0e 0x41c3b1402b8002))) (q (q (w 0x400e871d06de 0x1d8a015c02b112a 0xae01580318012 0xac019c00103a1) (w 0xc61b780308057 0xaea01bc8930ec5 0x181c330403f803a 0xac19d801906a2)) (q (w 0x106015803f0086 0x64436f833b0021 0xb2008c043003a 0xac008801f0676) (w 0x126000813c8023 0x7436f829302bd 0x17e0218891009b 0xdbc19d82fb0dc1)))) (q (q (q (w 0x133c009883c80cb 0x13402f80648027 0x4401580410086 0xfe01f802a8023) (w 0x12c14c8095012d 0x82020c00100aa 0x1fa41418059062e 0x190416987b90d16)) (q (w 0x1a641cc83530c7e 0x6400f8305099e 0xfc08a83c10676 0x1c3a00cc0110056) (w 0xac19d801d02c6 0x181c407802c8043 0x624060403f81a2 0x104028802900b6))) (q (q (w 0xa600080550092 0x6419d803f0041 0x7c01640198056 0x1c5430387248043) (w 0x1400e833b0032 0x6c36f40198056 0x6c370403f803a 0x10619d8021047e)) (q (w 0x1402082130dc9 0xac0088019007e 0x409140118002 0xae000812e8033) (w 0x43201fc00101b1 0x408940418002 0x136000818c8097 0x24202cc0010251))))))) (q (q (q (q (q (q (w 0x401a405b8002 0x1560008054806b 0x3a02fc0010211 0x443d440018002) (w 0x4419d873a801f 0x1ddc029806280cb 0x14407d8039023a 0xd40248007048a)) (q (w 0x146206809f00aa 0x252c3dc868b0105 0x7f400a82830b02 0xc1412284cf03ea) (w 0x198c1e08051024a 0x1c4400287330e6a 0x1b8a028c01d0022 0x8439080510086))) (q (q (w 0x1c4439c873b00ca 0x1460078011003a 0x241f24053866e 0xe7c0064063803a) (w 0x1240038000801b 0x47400680a90072 0x1fc04140078552 0xa0c2c0894b0f72)) (q (w 0x2006c38103fa 0x33432a83f901ca 0xf04006811d000e 0xe7c3ab84cf048a) (w 0x1e00e871d0552 0x403b84811211 0xac0fb834b020a 0x124060400180aa)))) (q (q (q (w 0xa64000403981f2 0xefc02c805f0072 0xe4406f80070ea2 0xd2c39682a90d06) (w 0x14402980630cc6 0xd2c38e4001801e 0x126092800c800f 0x11425184a70165)) (q (w 0x102022c10507ee 0x14a40a18553007a 0x252c03f85610112 0x4740fe85810b0a) (w 0x1d441df826d008a 0x9fc1ce839f0092 0x1cb40fa86830552 0x198c01583c10eae))) (q (q (w 0x103c00384cf048a 0x14c031801d0002 0x1441a5800f00a2 0x6c1a586ea8003) (w 0x1d7a000c0510002 0x602880010696 0x314000846f0051 0xa6008873b006a)) (q (w 0x1ccc0ce801b0dc5 0x133c014873b000a 0x74032820107ca 0xcdc008c0010022) (w 0xae12787628053 0xb02003c01d000d 0x6a2010c3e50042 0x133c122877d07be))))) (q (q (q (q (w 0x9143c782f704fe 0xec07a803e806b 0x163c00b83f90caa 0x1bac0658055006a) (w 0x1cb400e80210036 0xefc0258038806b 0xd408e800d0ea2 0x1bac12282a9073e)) (q (w 0x1cb43ab80cb0036 0x133c00786630782 0x1c00e80290042 0x441a580010022) (w 0x3e02e872c801b 0xaa41ce839f0449 0x84267819d001e 0xa40068007003a))) (q (q (w 0xd2c01980010022 0x69439640018022 0xc40688036800f 0x1c03080090e76) (w 0x1e00d872d0dd6 0x203c387400d8676 0x1fc433480d1068a 0x343708007005a)) (q (w 0x3c027884c8023 0x1c8c393802d0de6 0x4409a400f8002 0x3c0038043000e) (w 0x1e003800d0e42 0x3600381630dd5 0x642007c31b0f3d 0x1c00786eb0c0e)))) (q (q (q (w 0x1baa006c00d0cee 0x36003800d02aa 0x1c004800b0dd9 0x32005c00d000a) (w 0x2b4009400f868a 0x137400382930dca 0x2c0068005001e 0xc0fe400b8036)) (q (w 0x1c3ba878f05ee 0xd1439d4003848a 0x1d34460400d8016 0x7c39a86f70422) (w 0x343888007060a 0x3e000800b0e62 0x133c18288ff11dd 0x2c0068711003e))) (q (q (w 0x4ac0be4011800e 0x440ed800f0232 0x163c31685bb0652 0xc1548245002a) (w 0x1ccc1dd80430dc6 0x1cc4182873b000a 0x34388801f099e 0xe00080070016)) (q (w 0x7c26783050fa9 0x1439984550776 0x1c00687110e76 0x4001800b0e62) (w 0x209c055802e801f 0x3c31685ef0c22 0x1cd437b815d0132 0xeec00f84cf060a)))))) (q (q (q (q (q (w 0x1cec002873308aa 0x1cc4003800d0e22 0xe00080030016 0x40f24007866e) (w 0x361a580028017 0x772007c0010e8e 0x16242a3877b0652 0x46322863f0b32)) (q (w 0x1cb2009c43b098d 0x1e00180070696 0x19dc00ac34d0005 0x761a080028037) (w 0xbdc0fe80bd0fa1 0x1f42010c7750f1e 0x1e3c17b81fd07c6 0x4440d940298eea))) (q (q (w 0x1c642b382530ae2 0x18b42dd85ef0e86 0xeec04c80290b1e 0xc142678245001e) (w 0x1c154839d073e 0xe94004802a8053 0x160c459402d8006 0x94c08881b301d6)) (q (w 0x159c2b88245099e 0x163c31680130e86 0xa43a880d30042 0x914154839f073a) (w 0x133c3838757001e 0x1c00e871d005a 0xa007c0330036 0x13405a4013830a)))) (q (q (q (w 0x2c400c80e701fa 0x1dc49a88cd00b6 0x6fc01f40198002 0xe4422982df0032) (w 0xaa413f877d0caa 0x7d417e80110216 0x133c34183410e3a 0x91408080090ec6)) (q (w 0x1d5c007800304a2 0xcc0038013013e 0x343af80030696 0x1cfc007c0270013) (w 0x147404940118002 0x1dec3e88857104e 0x133c2c785910f1e 0x642009c0090866))) (q (q (w 0x14008400f801e 0x145a008c0010e8e 0x1bd41e585b90046 0x16243b682ed062a) (w 0x191431f81b1043a 0x9143be87e100ae 0x10cc2678003074a 0xa0c1dd8455008e)) (q (w 0x6600380090672 0x1c00f82bb0e39 0x5400c866e8047 0x198c00280230016) (w 0x18aa002c01b003a 0xe4432a8021004a 0xaa400b80d701be 0x6400987510d06))))) (q (q (w 0x143438e802b048a 0xe9416087570e8e 0x1c195846f0006 0x7400482510cc6) (w 0x60068001000a 0x440078421003d 0x2400e8001035a 0xc1a58033000e)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h14 h15 h27 h28 h44 h52 h58 h59 h63 h64 h78 h91 h94 h100 h108 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693847 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1431,Z2678,Z3789⟩,⟨Z462,Z1782,Z2900,(R Z3973 u15 15)⟩,⟨Z897,(R u100 Z2056 100),Z3304,Z4092⟩,⟨(R u21 Z1133 21),(R u78 Z2365 78),Z3574,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z44 1),(R u94 (R u85 Z1475 85) 94),(R u37 (R u21 Z2710 21) 37),Z3835⟩,⟨Z576,(R u100 Z1867 100),(R u121 Z2933 121),Z4007⟩,⟨Z943,(R (R Z2140 u44 44) u58 58),Z3327,Z4124⟩,⟨Z1193,Z2412,Z3637,Z1193⟩⟩,⟨⟨Z155,(R u63 Z1557 63),Z2777,Z3883⟩,⟨(R u78 Z719 78),(R u37 Z1911 37),(R u121 Z2980 121),Z4032⟩,⟨(R (R Z1013 u28 28) u52 52),(R u108 (R u100 Z2260 100) 108),Z3434,Z4142⟩,⟨Z1219,Z2541,Z3712,Z1219⟩⟩,⟨⟨Z335,(R u37 (R u1 Z1672 1) 37),(R u63 Z2824 63),Z3925⟩,⟨Z811,Z2011,(R (R Z3179 u58 58) u64 64),Z4069⟩,⟨(R u85 Z1066 85),(R u101 Z2320 101),Z3512,Z4163⟩,⟨(R Z1282 u91 91),Z2594,Z3761,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1436,Z2682,Z3813⟩,⟨Z474,(R u100 Z1797 100),Z2909,Z3984⟩,⟨Z903,(R u57 Z2074 57),Z3309,(R Z4098 u60 60)⟩,⟨(R u85 Z1156 85),Z2372,Z3579,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u94 (R u78 Z1532 78) 94),(R u101 (R u85 Z2736 85) 101),Z3866⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),(R u101 Z1892 101),(R u121 Z2938 121),(R Z4012 u60 60)⟩,⟨(R u27 Z953 27),Z2168,Z3334,Z4128⟩,⟨Z1197,Z2439,Z3649,Z1197⟩⟩,⟨⟨(R u100 Z174 100),(R u63 (R u27 Z1566 27) 63),Z2796,Z3899⟩,⟨Z775,(R u101 Z1939 101),(R u121 Z3039 121),Z4039⟩,⟨Z1020,(R u108 Z2265 108),Z3443,Z4146⟩,⟨Z1225,(R (R Z2562 u52 52) u58 58),Z3718,Z1225⟩⟩,⟨⟨Z401,(R u101 (R u65 Z1698 65) 101),Z2842,Z3930⟩,⟨(R u78 Z819 78),Z2026,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4075⟩,⟨(R u21 Z1080 21),Z2332,Z3521,(R u21 Z1080 21)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2618 u52 52) u59 59),Z3769,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1440,Z2686,Z3826⟩,⟨(R u78 Z491 78),(R u108 (R u100 Z1846 100) 108),(R u57 Z2924 57),Z3995⟩,⟨Z925,(R u121 Z2096 121),(R Z3314 u127 127),Z4115⟩,⟨(R u85 Z1168 85),Z2382,Z3615,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u94 Z1539 94),Z2753,Z3875⟩,⟨(R u78 Z645 78),(R u101 Z1898 101),(R u121 Z2943 121),Z4021⟩,⟨Z968,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3351,Z4133⟩,⟨Z1202,(R (R Z2458 u44 44) u64 64),Z3665,Z1202⟩⟩,⟨⟨(R u100 Z185 100),Z1606,Z2804,Z3910⟩,⟨Z796,(R u37 Z1960 37),(R u57 Z3111 57),Z4044⟩,⟨Z1040,(R u108 (R u100 Z2269 100) 108),Z3473,(R Z4151 u60 60)⟩,⟨Z1232,(R (R Z2567 u52 52) u58 58),Z3724,Z1232⟩⟩,⟨⟨Z405,Z1729,Z2862,Z3934⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z2043 100),(R u63 Z3231 63),Z4082⟩,⟨(R u85 Z1106 85),Z2343,Z3550,(R u85 Z1106 85)⟩,⟨(R u94 Z1331 94),Z2641,Z3776,(R u94 Z1331 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1447,(R u100 Z2690 100),Z3830⟩,⟨(R u78 Z504 78),(R u108 (R u100 Z1859 100) 108),(R u57 Z2928 57),Z3999⟩,⟨Z930,Z2112,Z3321,Z4119⟩,⟨Z1182,(R u63 Z2388 63),Z3619,Z1182⟩⟩,⟨⟨Z141,(R u94 (R u78 Z1543 78) 94),Z2768,Z3879⟩,⟨(R u94 (R u78 Z713 78) 94),(R u37 Z1907 37),(R u121 Z2975 121),Z4027⟩,⟨Z990,(R u108 Z2255 108),Z3401,Z4137⟩,⟨Z1215,Z2488,Z3690,Z1215⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2813,(R Z3919 u15 15)⟩,⟨(R u78 Z804 78),(R u101 Z1987 101),(R u57 Z3124 57),Z4048⟩,⟨(R u85 Z1061 85),(R u37 Z2287 37),Z3505,(R Z4157 u60 60)⟩,⟨(R u57 Z1245 57),Z2590,Z3756,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z449 65),(R u100 Z1750 100),(R Z2883 u64 64),Z3938⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z2050 100),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4086⟩,⟨(R u85 Z1112 85),(R Z2354 u14 14),Z3568,(R u85 Z1112 85)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2645,Z3783,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1433,(R u100 Z2679 100),Z3791⟩,⟨Z463,Z1785,Z2906,(R (R Z3978 u15 15) u60 60)⟩,⟨Z898,Z2064,Z3305,Z4093⟩,⟨(R u21 Z1140 21),(R u78 Z2368 78),Z3575,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1490 85),(R u37 (R u21 Z2716 21) 37),Z3841⟩,⟨(R (R Z587 u11 11) u44 44),(R u37 Z1875 37),(R u121 Z2935 121),Z4008⟩,⟨(R u27 Z944 27),(R (R Z2141 u44 44) u58 58),Z3328,Z4125⟩,⟨Z1194,Z2417,Z3639,Z1194⟩⟩,⟨⟨Z158,(R u27 Z1558 27),Z2790,Z3885⟩,⟨Z755,(R u37 Z1913 37),(R u121 Z2981 121),Z4035⟩,⟨(R (R Z1014 u28 28) u52 52),(R u108 Z2261 108),Z3436,Z4143⟩,⟨Z1221,Z2548,Z3713,Z1221⟩⟩,⟨⟨Z353,(R u37 (R u1 Z1677 1) 37),Z2829,Z3926⟩,⟨Z813,Z2019,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4070⟩,⟨(R u85 Z1068 85),Z2325,Z3515,(R Z4165 u60 60)⟩,⟨Z1288,Z2613,Z3762,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1437,(R u100 Z2683 100),Z3820⟩,⟨Z475,(R u100 Z1798 100),Z2910,Z3988⟩,⟨Z904,(R u57 Z2076 57),Z3310,Z4099⟩,⟨(R u85 Z1157 85),(R u78 Z2373 78),Z3591,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u94 (R u78 Z1536 78) 94),(R u101 (R u85 Z2742 85) 101),Z3868⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1894 101),(R u121 Z2939 121),Z4014⟩,⟨(R u27 Z954 27),Z2170,Z3337,Z4129⟩,⟨Z1199,Z2444,Z3651,Z1199⟩⟩,⟨⟨(R u100 Z177 100),(R u63 (R u27 Z1571 27) 63),Z2797,Z3905⟩,⟨Z777,(R u101 Z1941 101),Z3100,Z4040⟩,⟨Z1037,(R u108 (R u100 Z2266 100) 108),Z3446,Z4148⟩,⟨Z1226,(R (R Z2563 u52 52) u58 58),Z3719,Z1226⟩⟩,⟨⟨Z402,(R u101 (R u65 Z1703 65) 101),(R Z2856 u127 127),Z3931⟩,⟨(R u21 (R u1 Z836 1) 21),Z2031,(R u94 Z3204 94),(R Z4076 u60 60)⟩,⟨(R u21 Z1083 21),Z2335,Z3524,(R u21 Z1083 21)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2630,Z3773,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1441 u91 91),(R u100 Z2687 100),Z3827⟩,⟨(R u78 Z492 78),(R u108 (R u100 Z1849 100) 108),(R u57 Z2925 57),Z3996⟩,⟨Z927,(R u121 Z2100 121),Z3317,Z4116⟩,⟨(R u85 Z1170 85),Z2383,Z3616,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u94 (R u78 Z1540 78) 94),Z2764,Z3876⟩,⟨(R u78 Z648 78),(R u101 Z1901 101),(R u121 Z2945 121),Z4023⟩,⟨Z969,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3353,Z4134⟩,⟨Z1205,(R (R Z2460 u44 44) u64 64),Z3666,Z1205⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2806,Z3913⟩,⟨Z797,(R u37 Z1961 37),(R u57 Z3112 57),Z4045⟩,⟨Z1041,(R u108 Z2272 108),Z3488,Z4152⟩,⟨Z1235,Z2574,Z3739,Z1235⟩⟩,⟨⟨Z406,Z1732,Z2863,Z3935⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z2044 100),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4083⟩,⟨(R u94 (R u85 Z1107 85) 94),Z2346,Z3563,(R u94 (R u85 Z1107 85) 94)⟩,⟨Z1338,Z2642,Z3778,Z1338⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1461 21),Z2691,Z3831⟩,⟨Z551,(R u108 (R u100 Z1861 100) 108),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4000⟩,⟨Z932,Z2117,Z3322,Z4120⟩,⟨Z1187,(R u63 Z2390 63),Z3620,Z1187⟩⟩,⟨⟨Z146,(R u94 (R u78 Z1545 78) 94),Z2770,Z3880⟩,⟨(R u94 (R u78 Z714 78) 94),(R u37 Z1908 37),(R u121 Z2976 121),Z4029⟩,⟨Z992,(R u108 (R u100 Z2257 100) 108),Z3417,(R Z4138 u60 60)⟩,⟨Z1216,(R u57 Z2490 57),Z3707,Z1216⟩⟩,⟨⟨(R u78 Z288 78),(R u94 Z1645 94),(R u63 Z2814 63),Z3921⟩,⟨(R u78 Z805 78),(R u101 Z1996 101),(R u121 Z3137 121),Z4065⟩,⟨(R u85 Z1062 85),Z2299,Z3508,Z4158⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2591,Z3758,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z450 65),(R u100 Z1752 100),(R (R Z2884 u52 52) u64 64),(R Z3970 u15 15)⟩,⟨Z883,Z2053,Z3301,Z4087⟩,⟨Z1129,(R u78 Z2359 78),Z3569,Z1129⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2674,Z3784,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1434,Z2680,Z3792⟩,⟨Z469,(R Z1787 u36 36),Z2907,(R Z3979 u15 15)⟩,⟨Z899,(R u57 Z2067 57),Z3306,Z4096⟩,⟨(R u21 Z1142 21),(R u78 Z2370 78),Z3577,(R u21 Z1142 21)⟩⟩,⟨⟨Z61,(R u94 Z1527 94),(R u37 (R u21 Z2719 21) 37),Z3854⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),Z4010⟩,⟨(R u27 Z945 27),(R Z2142 u58 58),Z3331,Z4126⟩,⟨Z1195,Z2435,Z3644,Z1195⟩⟩,⟨⟨(R Z163 u36 36),(R u63 (R u27 Z1560 27) 63),Z2791,Z3886⟩,⟨Z771,(R u101 Z1934 101),(R u121 Z3027 121),Z4036⟩,⟨(R (R Z1015 u28 28) u52 52),(R u108 (R u100 Z2263 100) 108),Z3437,Z4144⟩,⟨Z1222,Z2551,Z3715,Z1222⟩⟩,⟨⟨Z379,(R u37 (R u1 Z1678 1) 37),Z2838,Z3927⟩,⟨(R u78 Z817 78),Z2020,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4072⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2329,Z3517,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1296,(R (R Z2615 u52 52) u59 59),Z3763,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1438,Z2684,Z3823⟩,⟨Z479,(R u100 Z1799 100),Z2911,Z3991⟩,⟨Z908,(R u57 Z2080 57),(R Z3312 u127 127),Z4100⟩,⟨(R u85 Z1166 85),(R u78 Z2374 78),Z3613,(R u85 Z1166 85)⟩⟩,⟨⟨Z88,(R u94 Z1537 94),(R u101 (R u85 Z2745 85) 101),Z3873⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u101 Z1895 101),(R u121 Z2941 121),Z4017⟩,⟨(R u27 Z956 27),(R (R Z2191 u44 44) u59 59),Z3339,(R Z4130 u60 60)⟩,⟨Z1200,Z2450,Z3661,Z1200⟩⟩,⟨⟨(R u100 Z180 100),Z1582,Z2802,Z3908⟩,⟨Z794,Z1958,Z3105,Z4041⟩,⟨Z1038,(R u108 (R u100 Z2267 100) 108),Z3470,Z4149⟩,⟨Z1227,(R (R Z2565 u52 52) u58 58),Z3721,Z1227⟩⟩,⟨⟨Z403,(R u101 (R u65 Z1704 65) 101),(R Z2858 u127 127),Z3932⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2033 u36 36),Z3205,Z4077⟩,⟨(R u85 Z1103 85),Z2340,Z3525,(R u85 Z1103 85)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2636,Z3774,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨Z35,(R Z1444 u91 91),Z2688,Z3828⟩,⟨(R u78 Z502 78),(R u108 (R u100 Z1853 100) 108),(R u57 Z2926 57),Z3997⟩,⟨Z928,(R u121 Z2106 121),Z3318,Z4117⟩,⟨(R u85 Z1171 85),(R u63 Z2385 63),Z3617,(R u85 Z1171 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u94 Z1541 94),Z2766,Z3877⟩,⟨(R u78 Z651 78),(R u101 (R Z1904 u69 69) 101),(R u121 Z2973 121),Z4024⟩,⟨(R Z983 u91 91),(R u108 (R u100 Z2251 100) 108),Z3359,Z4135⟩,⟨Z1213,(R (R Z2461 u44 44) u64 64),Z3668,Z1213⟩⟩,⟨⟨(R u100 Z187 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u63 Z2811 63),(R Z3915 u60 60)⟩,⟨(R (R Z798 u14 14) u15 15),(R u37 Z1969 37),(R u63 (R u57 Z3117 57) 63),Z4046⟩,⟨(R u21 Z1050 21),Z2276,Z3496,Z4155⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2588,Z3742,(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R Z429 u11 11),(R Z1734 u36 36),(R (R Z2880 u52 52) u64 64),Z3936⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z2048 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4084⟩,⟨(R u85 Z1109 85),(R Z2351 u14 14),Z3564,(R u85 Z1109 85)⟩,⟨(R u27 Z1352 27),Z2643,Z3780,(R u27 Z1352 27)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u21 Z1462 21),(R u100 Z2692 100),Z3832⟩,⟨(R Z562 u91 91),(R u108 (R u100 Z1862 100) 108),(R u121 Z2931 121),Z4002⟩,⟨Z936,Z2135,Z3323,(R Z4121 u60 60)⟩,⟨Z1188,(R u63 Z2394 63),Z3632,Z1188⟩⟩,⟨⟨Z149,(R u94 (R u78 Z1546 78) 94),Z2771,Z3881⟩,⟨(R u94 (R u78 Z716 78) 94),(R u37 Z1909 37),(R u121 Z2977 121),Z4030⟩,⟨Z995,(R u108 (R u100 Z2258 100) 108),Z3432,Z4139⟩,⟨Z1217,Z2511,Z3708,Z1217⟩⟩,⟨⟨Z331,Z1657,(R u63 Z2815 63),Z3922⟩,⟨(R u78 Z806 78),(R u101 Z1998 101),Z3158,Z4066⟩,⟨(R u85 Z1064 85),(R u101 Z2304 101),Z3509,Z4159⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2592,Z3759,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z455,Z1758,(R (R Z2885 u52 52) u64 64),(R Z3971 u15 15)⟩,⟨Z894,(R u100 Z2054 100),Z3302,Z4088⟩,⟨(R u21 Z1130 21),Z2361,Z3570,(R u21 Z1130 21)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2675,Z3786,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1435,(R u100 Z2681 100),Z3810⟩,⟨Z473,(R Z1788 u36 36),Z2908,Z3982⟩,⟨Z901,(R u57 Z2070 57),Z3308,(R Z4097 u60 60)⟩,⟨(R u21 Z1144 21),(R u78 Z2371 78),Z3578,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z64 65),(R u94 (R u78 Z1529 78) 94),(R u37 (R u21 Z2720 21) 37),Z3861⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R u101 Z1890 101),(R u121 Z2937 121),(R Z4011 u60 60)⟩,⟨Z946,(R (R Z2143 u44 44) u58 58),Z3333,Z4127⟩,⟨Z1196,Z2437,Z3645,Z1196⟩⟩,⟨⟨(R Z164 u36 36),(R u63 Z1562 63),Z2792,Z3895⟩,⟨Z774,(R u101 Z1937 101),(R u121 Z3028 121),Z4037⟩,⟨Z1017,(R u108 (R u100 Z2264 100) 108),Z3439,(R Z4145 u60 60)⟩,⟨Z1224,Z2560,Z3716,Z1224⟩⟩,⟨⟨Z400,(R u101 (R u65 Z1692 65) 101),Z2839,Z3929⟩,⟨(R u78 Z818 78),Z2025,(R (R Z3183 u30 30) u58 58),Z4074⟩,⟨(R u21 Z1077 21),Z2330,Z3519,(R u21 Z1077 21)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2616 u52 52) u59 59),Z3764,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1439,(R u100 Z2685 100),Z3824⟩,⟨(R Z484 u14 14),(R u100 Z1801 100),(R u57 Z2923 57),Z3992⟩,⟨Z924,(R u57 Z2083 57),(R Z3313 u127 127),Z4114⟩,⟨(R u85 Z1167 85),(R u78 Z2375 78),Z3614,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u94 (R u78 Z1538 78) 94),(R u101 (R u85 Z2746 85) 101),Z3874⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1896 101),(R u121 Z2942 121),Z4019⟩,⟨Z959,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3341,Z4131⟩,⟨Z1201,(R (R Z2456 u44 44) u64 64),Z3663,Z1201⟩⟩,⟨⟨(R u100 Z183 100),Z1587,Z2803,Z3909⟩,⟨Z795,(R u37 Z1959 37),(R u63 (R u57 Z3106 57) 63),Z4042⟩,⟨Z1039,(R u108 Z2268 108),Z3471,Z4150⟩,⟨Z1228,(R Z2566 u58 58),Z3722,Z1228⟩⟩,⟨⟨Z404,Z1712,Z2859,Z3933⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z2042 100),(R u63 Z3227 63),Z4081⟩,⟨(R u94 (R u85 Z1104 85) 94),Z2341,Z3546,(R u94 (R u85 Z1104 85) 94)⟩,⟨(R u94 Z1325 94),Z2639,Z3775,(R u94 Z1325 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1445 u91 91),(R u100 Z2689 100),Z3829⟩,⟨(R u78 Z503 78),(R u108 (R u100 Z1855 100) 108),(R u57 Z2927 57),Z3998⟩,⟨Z929,(R u121 Z2109 121),Z3319,Z4118⟩,⟨Z1180,Z2387,Z3618,Z1180⟩⟩,⟨⟨(R u65 Z130 65),(R u94 (R u78 Z1542 78) 94),Z2767,Z3878⟩,⟨(R u94 (R u78 Z705 78) 94),(R u37 Z1906 37),(R u121 Z2974 121),Z4025⟩,⟨Z989,(R u108 (R u100 Z2254 100) 108),Z3399,Z4136⟩,⟨Z1214,Z2485,Z3670,Z1214⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z1631 u28 28) u64 64),Z2812,Z3916⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 Z1970 37),(R u63 (R u57 Z3118 57) 63),(R Z4047 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2278 37),Z3500,(R Z4156 u60 60)⟩,⟨(R u57 Z1242 57),Z2589,Z3746,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z443 65),(R Z1735 u36 36),(R (R Z2881 u52 52) u64 64),(R Z3937 u60 60)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z2049 100),(R (R u63 (R Z3234 u59 59) 63) u64 64),Z4085⟩,⟨(R u94 (R u85 Z1111 85) 94),(R Z2353 u14 14),Z3566,(R u94 (R u85 Z1111 85) 94)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2644,Z3782,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1470 u30 30),(R u100 Z2693 100),Z3833⟩,⟨Z565,(R u108 (R u100 Z1864 100) 108),(R u121 Z2932 121),Z4004⟩,⟨(R u27 Z941 27),(R (R Z2138 u44 44) u58 58),Z3325,Z4122⟩,⟨Z1189,(R u63 Z2399 63),Z3635,Z1189⟩⟩,⟨⟨Z152,(R u27 Z1554 27),Z2776,Z3882⟩,⟨(R u94 (R u78 Z717 78) 94),(R u37 Z1910 37),(R u121 Z2979 121),(R Z4031 u60 60)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u108 Z2259 108),Z3433,Z4141⟩,⟨Z1218,(R u121 Z2516 121),Z3710,Z1218⟩⟩,⟨⟨Z334,(R u37 (R u1 Z1666 1) 37),(R u63 Z2823 63),Z3923⟩,⟨(R u78 Z807 78),Z2009,Z3166,Z4068⟩,⟨(R u85 Z1065 85),(R u101 Z2313 101),Z3510,(R Z4162 u60 60)⟩,⟨(R u121 Z1271 121),Z2593,Z3760,(R u121 Z1271 121)⟩⟩,⟨⟨Z459,Z1765,Z2887,(R Z3972 u15 15)⟩,⟨Z896,(R u100 Z2055 100),Z3303,Z4090⟩,⟨(R u21 Z1131 21),(R u78 Z2362 78),Z3572,(R u21 Z1131 21)⟩,⟨(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u100 Z2676 100),Z3787,(R (R u27 (R Z1367 u11 11) 27) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
