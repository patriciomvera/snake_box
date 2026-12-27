import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s2689477 : Store4 := (node (node (node (node (node (lf 548871) (lf 1387141674136125460) (lf 1585320401457250336) (lf 3309867)) (node (lf 12013756563) (lf 175926222913568) (lf 1007723) (lf 3440993)) (node (lf 99517413499013) (lf 647235) (lf 811091) (lf 15771762704)) (node (lf 11879686309) (lf 14698602707) (lf 9445872513900345000124) (lf 14362001475))) (node (node (lf 4630683653) (lf 20804157478) (lf 1603340847750348836) (lf 3522871)) (node (lf 153933775536136) (lf 5167980613) (lf 139104396091621) (lf 3539303)) (node (lf 127005338443943) (lf 7315497029) (lf 9224480056518695862450) (lf 15301640227)) (node (lf 12819243183) (lf 14967038151) (lf 17248952513) (lf 125357748158536))) (node (node (lf 10134560903) (lf 1548349) (lf 128108608413863) (lf 3342663)) (node (lf 4362346513) (lf 56630687899719) (lf 7584210991) (lf 3359091)) (node (lf 101716168335525) (lf 6375989319) (lf 2105577) (lf 123156577386536)) (node (lf 62126769446929) (lf 6510321741) (lf 3482023) (lf 15772418144))) (node (node (lf 4899282953) (lf 106115557138605) (lf 128108608430249) (lf 3375445)) (node (lf 1351717) (lf 40136939708425) (lf 1657386792662171696) (lf 3408255)) (node (lf 1417379) (lf 53331750395921) (lf 2072701) (lf 15772057652)) (node (lf 132504104607889) (lf 6510338127) (lf 3408159) (lf 138554572243056)))) (node (node (node (lf 1335429) (lf 101716973740197) (lf 15101206689) (lf 3211569)) (node (lf 3556941843) (lf 9445602264933595480224) (lf 2056427) (lf 3539297)) (node (lf 8412526040113757855906) (lf 1794253) (lf 2023669) (lf 11275624488)) (node (lf 11611185293) (lf 6241689621) (lf 210014909087838) (lf 15301640259))) (node (node (lf 11074084997) (lf 12416622761) (lf 8707908163813707907236) (lf 3350935)) (node (lf 10805797013) (lf 55530236715013) (lf 139104396091565) (lf 3342701)) (node (lf 1035923583015338118) (lf 14832771277) (lf 16980549861) (lf 876579)) (node (lf 16040452263) (lf 1761481) (lf 3162371) (lf 131954818023496))) (node (node (lf 11208417415) (lf 35738221977645) (lf 9076870068535266394278) (lf 3457353)) (node (lf 12953329809) (lf 98530627489893313900199942) (lf 132507192058063) (lf 3449251)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 1153056760913526968) (lf 15771959336)) (node (lf 97318524493969) (lf 12839492374438441861196) (lf 3358983) (lf 15301697636))) (node (node (lf 110512261177481) (lf 139101174472877) (lf 15638241481) (lf 3490133)) (node (lf 55528894308389) (lf 1477220814650114056) (lf 141303419363565) (lf 3539327)) (node (lf 1532079) (lf 62128917192721) (lf 1711436586065559612) (lf 13087801408)) (node (lf 1466419) (lf 778331) (lf 3309861) (lf 1466419)))) (node (node (node (lf 1597575) (lf 6936804533563976614036) (lf 6913040483) (lf 3473717)) (node (lf 12147925139) (lf 581699) (lf 62129722662957) (lf 3457381)) (node (lf 3154452519) (lf 1794243) (lf 2056439) (lf 12886237248)) (node (lf 8707709976289488437388) (lf 186923151294484) (lf 210014909087838) (lf 876611))) (node (node (lf 11074183301) (lf 8254890043) (lf 1892455) (lf 3473729)) (node (lf 990895282853150860) (lf 125907840344261) (lf 8855504637150434525356) (lf 3342703)) (node (lf 26940786663433) (lf 13758931085) (lf 2023639) (lf 16912449571)) (node (lf 35737416622121) (lf 6376104027) (lf 3252619) (lf 126458199326806))) (node (node (lf 4899020807) (lf 11658630518499585720364) (lf 9076870067985174806694) (lf 3195211)) (node (lf 303139) (lf 127008023060679) (lf 1080995317913600174) (lf 3391869)) (node (lf 8560118009301034123400) (lf 16040845519) (lf 8389615675) (lf 12080144436)) (node (lf 132503030849681) (lf 15101305037) (lf 3375385) (lf 15435915366))) (node (node (lf 1171471) (lf 16980091061) (lf 16175145129) (lf 3424599)) (node (lf 88253503491431971867082756) (lf 14027399367) (lf 9445818464107210014896) (lf 105562780467216)) (node (lf 1053944579064430754) (lf 132506252353743) (lf 141304224768189) (lf 125357211287616)) (node (lf 417811) (lf 123160269373646) (lf 3408169) (lf 417811)))) (node (node (node (lf 1409359877) (lf 9002857884217955877012) (lf 59930162274341) (lf 3408183)) (node (lf 2214764553) (lf 1630403) (lf 68726792429613) (lf 3408231)) (node (lf 6912598055) (lf 6241787981) (lf 2056403) (lf 14362001443)) (node (lf 3154436111) (lf 188022327492678) (lf 141304224686305) (lf 16912449603))) (node (node (lf 4764803079) (lf 12685107355) (lf 1612345298024710182) (lf 3178821)) (node (lf 270353) (lf 1026930679425286276) (lf 7584211047) (lf 3457393)) (node (lf 10920688686960707141640) (lf 5436465223) (lf 2023609) (lf 11274838056)) (node (lf 62126769446957) (lf 9224371956933029675162) (lf 3350935) (lf 138552827412566))) (node (node (lf 40134925950981) (lf 12953559227) (lf 16175145191) (lf 3342667)) (node (lf 1351843) (lf 127008023044231) (lf 62129856946225) (lf 3506557)) (node (lf 483375) (lf 62128917192783) (lf 16980599003) (lf 123157382692916)) (node (lf 132504104607917) (lf 6510338139) (lf 3490073) (lf 16107044971))) (node (node (lf 7674566190327676371080) (lf 12819316910) (lf 1925227) (lf 3277149)) (node (lf 125905692598437) (lf 14027399305) (lf 9445818463007429755056) (lf 117657408552976)) (node (lf 7315267629) (lf 1728595) (lf 141304224653501) (lf 131954281152576)) (node (lf 837768498751226002) (lf 1585320401457348688) (lf 3522857) (lf 837768498751226002))))) (node (node (node (node (lf 9518817198302440767492) (lf 1387137825643986964) (lf 1585320401323032608) (lf 3326251)) (node (lf 7748434236364146507923) (lf 1441187618913386528) (lf 1941739) (lf 3473761)) (node (lf 125906229502117) (lf 12175328519692063703106) (lf 811059) (lf 131951059927056)) (node (lf 12685025453) (lf 14430134419) (lf 9445872513899808129212) (lf 14362894422))) (node (node (lf 4630814725) (lf 2539558) (lf 130307766132901) (lf 3359035)) (node (lf 1269787) (lf 55530505183301) (lf 132507057823949) (lf 3178861)) (node (lf 127004935774343) (lf 7315628109) (lf 2072821) (lf 15302156388)) (node (lf 16040468655) (lf 14430036119) (lf 17248821441) (lf 126457259802696))) (node (node (lf 11208302727) (lf 35738222026805) (lf 127008828350631) (lf 3375433)) (node (lf 6509830161) (lf 56629748359175) (lf 7449927759) (lf 3506547)) (node (lf 101716705222823) (lf 7449731143) (lf 17248886969) (lf 125355600674856)) (node (lf 91880723694654925561987088) (lf 8389402717) (lf 3514795) (lf 131956428636256))) (node (node (lf 92918464454791) (lf 12953559221) (lf 16175145189) (lf 3391829)) (node (lf 29140078370853) (lf 44535120437257) (lf 13577312605488510795824) (lf 3441023)) (node (lf 1532077) (lf 62128917192777) (lf 68726792364093) (lf 131953475846196)) (node (lf 7084346957107568115856) (lf 6510338127) (lf 3522847) (lf 7084346957107568115856)))) (node (node (node (lf 1597573) (lf 99517816152213) (lf 17248821409) (lf 3375413)) (node (lf 172037) (lf 9445602264933327044768) (lf 1941613) (lf 3375461)) (node (lf 8412490009117514285188) (lf 1925325) (lf 2056437) (lf 12080021539)) (node (lf 15906218149) (lf 186923151409220) (lf 25636585582) (lf 15302418532))) (node (node (lf 13221568645) (lf 12953526441) (lf 9003056068993060733092) (lf 3375425)) (node (lf 14832378005) (lf 6778626117) (lf 139104127590605) (lf 3211631)) (node (lf 1384489) (lf 15906513101) (lf 16980549813) (lf 1925283)) (node (lf 12819226767) (lf 1843401) (lf 3187075) (lf 138551887888456))) (node (node (lf 13356032135) (lf 68723839311925) (lf 8781695141208057757862) (lf 3490121)) (node (lf 15100813457) (lf 98531217821735768159698950) (lf 132507192058031) (lf 3187075)) (node (lf 8560118009301034123428) (lf 16040730831) (lf 2056315) (lf 131952670539816)) (node (lf 132503030849705) (lf 139103322218715) (lf 3383707) (lf 15772450916))) (node (node (lf 1207006484530069517) (lf 16980123837) (lf 15638241449) (lf 3539285)) (node (lf 55528088969221) (lf 1477224663142154248) (lf 141303419363505) (lf 10939924496)) (node (lf 1925295) (lf 101553901283135817486237712) (lf 14020088513050138345532) (lf 109964048269376)) (node (lf 434227) (lf 6376054863) (lf 3227943) (lf 434227)))) (node (node (node (lf 1335443) (lf 9002857885867424759972) (lf 15504023779) (lf 3506485)) (node (lf 12147925125) (lf 680003) (lf 68727060930637) (lf 3506533)) (node (lf 2751782919) (lf 1925339) (lf 2023651) (lf 548899)) (node (lf 1433647) (lf 1761367) (lf 17249050865) (lf 1925187))) (node (node (lf 13221666949) (lf 11585104750433446281242) (lf 61029808136231) (lf 3506497)) (node (lf 157236471267354) (lf 125907571875973) (lf 9298240007368015970476) (lf 3375473)) (node (lf 26940786647049) (lf 15906611405) (lf 16577781975) (lf 16912769148)) (node (lf 62125695688745) (lf 6376087635) (lf 3293443) (lf 14362173526))) (node (node (lf 40134925950983) (lf 11658900736126696767532) (lf 132506789404901) (lf 3244363)) (node (lf 319523) (lf 127007083520135) (lf 1076488969238724782) (lf 3416479)) (node (lf 8560118009301034107016) (lf 1712209) (lf 1007707) (lf 13087703092)) (node (lf 97318390276241) (lf 16980386013) (lf 3408153) (lf 15772467302))) (node (node (lf 9961593105863934074886) (lf 16980091053) (lf 132506789159081) (lf 3473751)) (node (lf 88255274378863047984037892) (lf 13490512009) (lf 8892402629997261095088) (lf 9664225296)) (node (lf 3288703013) (lf 132505178579145) (lf 139105067180253) (lf 126456722931776)) (node (lf 12550840499) (lf 1843297) (lf 3424553) (lf 12550840499)))) (node (node (node (lf 2483101701) (lf 9002857885867424645268) (lf 1603340847750594628) (lf 3424567)) (node (lf 18790744084) (lf 1728707) (lf 110016382146554406048989228) (lf 3424615)) (node (lf 6912532487) (lf 7315529805) (lf 2056371) (lf 14362632278)) (node (lf 7449468967) (lf 188022797295686) (lf 141304224686273) (lf 16913031292))) (node (node (lf 2617368583) (lf 12550824091) (lf 1612349146650951718) (lf 3227973)) (node (lf 532513) (lf 1026932878448541828) (lf 62129856897103) (lf 3482023)) (node (lf 1333088032240467976) (lf 6376005711) (lf 2105589) (lf 13087604776)) (node (lf 35737416572945) (lf 1810525) (lf 3416479) (lf 125359358771296))) (node (node (lf 2751602697) (lf 139101174472891) (lf 132506789404841) (lf 3391821)) (node (lf 1368227) (lf 7896134315035445444742) (lf 62129856716849) (lf 3539325)) (node (lf 483363) (lf 53331750395977) (lf 16980598971) (lf 125356405981236)) (node (lf 106114751733905) (lf 6510338139) (lf 3522841) (lf 16108052592))) (node (node (lf 7674638247921714299016) (lf 1581121) (lf 893035) (lf 3318163)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 1007715) (lf 123154966773776)) (node (lf 4094009381) (lf 712787) (lf 139104127525053) (lf 138551351017536)) (node (lf 1482805) (lf 12986944728738600452128) (lf 3162411) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 1387141674136010772) (lf 15101305041) (lf 3457327)) (node (lf 1220629) (lf 7121298999747529801888) (lf 1958123) (lf 3490145)) (node (lf 125906229436549) (lf 1695949) (lf 679987) (lf 138548129792016)) (node (lf 15906250925) (lf 981902380672499858) (lf 9335178535360133824700) (lf 15033172035))) (node (node (lf 78582687194285503361908741) (lf 106115288703145) (lf 9003074085041039229124) (lf 3178813)) (node (lf 1270064576834265106) (lf 6778593349) (lf 132507057823917) (lf 3244397)) (node (lf 127005338427527) (lf 100344827939109294114897932) (lf 2007269) (lf 15435874339)) (node (lf 12819226791) (lf 9076798001593970114710) (lf 141303419248833) (lf 13422649416))) (node (node (lf 13355786375) (lf 68723839311931) (lf 131407143297191) (lf 3408201)) (node (lf 6510092321) (lf 56630687948871) (lf 7449927727) (lf 3539315)) (node (lf 101716705222821) (lf 7449862223) (lf 2105529) (lf 126455112319016)) (node (lf 91882494582086001678942224) (lf 68725987057741) (lf 3522821) (lf 138553498501216))) (node (node (lf 110512261111943) (lf 139101174472885) (lf 132506789388489) (lf 3424597)) (node (lf 55528357437477) (lf 1477224663142154308) (lf 1657386792661942320) (lf 3473791)) (node (lf 1925293) (lf 53331750363153) (lf 1711436586065690716) (lf 138550545711156)) (node (lf 8855301943827497320616) (lf 794719) (lf 3178789) (lf 8855301943827497320616)))) (node (node (node (lf 1204359) (lf 103916265447589) (lf 9445746397716005126304) (lf 3391797)) (node (lf 434197) (lf 9445602263833815416992) (lf 68727060930661) (lf 3391845)) (node (lf 8412526040113556504708) (lf 1695939) (lf 2007267) (lf 12080930868)) (node (lf 15906349229) (lf 186923151409172) (lf 25636585566) (lf 15435874371))) (node (node (lf 11074117765) (lf 105565532881064) (lf 9003074083391570215076) (lf 3408193)) (node (lf 990879889287708812) (lf 6778560517) (lf 139104127590573) (lf 3285391)) (node (lf 26940786663461) (lf 14832738501) (lf 16443547829) (lf 16107044899)) (node (lf 16040583343) (lf 15034138824) (lf 3195139) (lf 123159664394326))) (node (node (lf 1122313) (lf 68723839311917) (lf 9076843046387410583718) (lf 3539273)) (node (lf 15101075617) (lf 127007486189767) (lf 132507191861423) (lf 3219847)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 1024123) (lf 138549740404776)) (node (lf 106114751783057) (lf 16980353243) (lf 3326221) (lf 131956697071716))) (node (node (lf 9731940485) (lf 12685058221) (lf 128108474212521) (lf 3359063)) (node (lf 55528894341157) (lf 1477224663142137864) (lf 141303419347121) (lf 92368640737296)) (node (lf 1532067) (lf 101553901350691461298487312) (lf 1711436585126035516) (lf 117660629778496)) (node (lf 3959857203) (lf 778327) (lf 3309863) (lf 3959857203)))) (node (node (node (lf 1597587) (lf 9002857885867424759956) (lf 8634112179769926238370) (lf 3522869)) (node (lf 98966046916740) (lf 811075) (lf 68727060930605) (lf 3539301)) (node (lf 6912548903) (lf 1053962173398220994) (lf 2023603) (lf 13422362659)) (node (lf 3288719399) (lf 1540282755446358086) (lf 17249050849) (lf 16107044931))) (node (node (lf 13221798021) (lf 12819341499) (lf 1612349146651181126) (lf 3522881)) (node (lf 157236471267342) (lf 125907840311429) (lf 9298226494919463764140) (lf 3408241)) (node (lf 10920688686960707141640) (lf 15906480269) (lf 17249001657) (lf 98967321215016)) (node (lf 62126769446959) (lf 6376087579) (lf 3318163) (lf 15772336214))) (node (node (lf 2751537157) (lf 11658900734477227950124) (lf 15638257893) (lf 3260747)) (node (lf 417827) (lf 127008023109831) (lf 1974385) (lf 3441021)) (node (lf 368675) (lf 53331750412361) (lf 1007675) (lf 109963242962996)) (node (lf 132503030833321) (lf 16980353229) (lf 3424537) (lf 131956831289446))) (node (node (lf 113261375774854) (lf 12886466746) (lf 15638012073) (lf 3490135)) (node (lf 88255274414894044026257412) (lf 14027399365) (lf 9445818464107209818288) (lf 13087408144)) (node (lf 4094042157) (lf 132505178546321) (lf 139105067180221) (lf 12885778496)) (node (lf 12148170899) (lf 53332690051153) (lf 3457321) (lf 12148170899)))) (node (node (node (lf 4630585349) (lf 20804157478) (lf 1603340847750594596) (lf 3473719)) (node (lf 18790645768) (lf 1859779) (lf 110016824881924623630434348) (lf 3457383)) (node (lf 88859811084653856798556166) (lf 5436448781) (lf 1859795) (lf 15033172003)) (node (lf 11142328842871013425166) (lf 1540282755446358086) (lf 141304224555201) (lf 117661166649416))) (node (node (lf 4765048839) (lf 16845856923) (lf 13208364209366475784230) (lf 3211591)) (node (lf 794657) (lf 1630279) (lf 62129856897071) (lf 3506545)) (node (lf 1333091880732508168) (lf 7449747535) (lf 17248985273) (lf 109962437656616)) (node (lf 62126769446953) (lf 6510321755) (lf 3449251) (lf 126458870415456))) (node (node (lf 4899086345) (lf 12685107381) (lf 15638257865) (lf 3178833)) (node (lf 1466531) (lf 1646665) (lf 62129722499121) (lf 3359103)) (node (lf 10994736881380318609442) (lf 62127843418185) (lf 16846119099) (lf 126455917625396)) (node (lf 132504104607913) (lf 6510338135) (lf 3326235) (lf 16912449643))) (node (node (lf 7674638256168252850316) (lf 175926223011888) (lf 909419) (lf 3375457)) (node (lf 125906229469349) (lf 647245) (lf 1007699) (lf 125353990062096)) (node (lf 7315234853) (lf 745555) (lf 9445872513900345131228) (lf 13422362691)) (node (lf 33538661720085) (lf 1585320401457348640) (lf 3195179) (lf 33538661720085))))) (node (node (node (node (lf 1204357) (lf 103916265447603) (lf 17248821469) (lf 3178801)) (node (lf 172051) (lf 9445602264933595545760) (lf 1925347) (lf 3514795)) (node (lf 6641602578041397330052) (lf 1679555) (lf 1666398938913718322) (lf 11274616867)) (node (lf 12684992677) (lf 6241804309) (lf 9445872510601273245884) (lf 15033983072))) (node (node (lf 10000343173) (lf 12953526453) (lf 9003074085041039229092) (lf 3309885)) (node (lf 119859250946194) (lf 4899512325) (lf 139104396091597) (lf 3309933)) (node (lf 783718705347707014) (lf 14027432133) (lf 2007221) (lf 15436374118)) (node (lf 11745419407) (lf 1843415) (lf 1157563658807279808) (lf 15772221512))) (node (node (lf 11208351879) (lf 68723570860085) (lf 9076870068535266394310) (lf 3424585)) (node (lf 53330676293649) (lf 56630687883271) (lf 110620845065368920025317422) (lf 3252619)) (node (lf 101716168319113) (lf 6375989263) (lf 1908921) (lf 11275165736)) (node (lf 106114751783081) (lf 8389369933) (lf 3547567) (lf 126459138850916))) (node (node (lf 92918464454789) (lf 12953559213) (lf 132506789388457) (lf 3473749)) (node (lf 29139809902597) (lf 12101424440460528091144) (lf 1657386792527724592) (lf 3506559)) (node (lf 1433763) (lf 62127843385361) (lf 1711436586065690684) (lf 12885450816)) (node (lf 8855234388183685070992) (lf 6376087639) (lf 3227941) (lf 8855234388183685070992)))) (node (node (node (lf 1335431) (lf 101716973625493) (lf 1859683) (lf 3424565)) (node (lf 3556941829) (lf 565315) (lf 62129722662989) (lf 3424613)) (node (lf 1368103) (lf 1925327) (lf 2007219) (lf 12885426211)) (node (lf 15906218125) (lf 186922480205844) (lf 25636487262) (lf 15436636262))) (node (node (lf 13221601413) (lf 4094124083) (lf 9003074085041038983332) (lf 3440961)) (node (lf 990895282450497676) (lf 97926681079912863791333380) (lf 139104127393965) (lf 3309935)) (node (lf 22542605918217) (lf 15906480325) (lf 2023655) (lf 16107462768)) (node (lf 1450033) (lf 1794139) (lf 3227907) (lf 125358687682646))) (node (node (lf 2751537159) (lf 68723570810925) (lf 9076870068535266164902) (lf 3162443)) (node (lf 123708011454609) (lf 113812943986823) (lf 131407143362735) (lf 3375485)) (node (lf 8560118005452542083208) (lf 16040714439) (lf 8389615707) (lf 105565196386356)) (node (lf 132504104607919) (lf 139103322218701) (lf 3293455) (lf 138553766936676))) (node (node (lf 11611021453) (lf 139100905971885) (lf 16175145161) (lf 3408215)) (node (lf 55528894275589) (lf 13490512069) (lf 9445818464107210014928) (lf 98965710602256)) (node (lf 1925307) (lf 132505178595529) (lf 141304224768237) (lf 123158187999296)) (node (lf 483379) (lf 778319) (lf 3375401) (lf 483379)))) (node (node (node (lf 873787397950718084) (lf 9002839869819446395028) (lf 1876069) (lf 3359031)) (node (lf 10134634630) (lf 1614019) (lf 68726792429645) (lf 3359079)) (node (lf 56627600613383) (lf 5436448837) (lf 2056419) (lf 13423108168)) (node (lf 7449485359) (lf 188022797295698) (lf 17249050817) (lf 16107724912))) (node (node (lf 1105927) (lf 12685107379) (lf 1612349146651181094) (lf 3547567)) (node (lf 1318945) (lf 918844288368394372) (lf 1957999) (lf 3441009)) (node (lf 1333091880732508196) (lf 1695823) (lf 2023657) (lf 105564391079976)) (node (lf 35737416605737) (lf 16846119067) (lf 3326211) (lf 131955757547606))) (node (node (lf 4899020805) (lf 106115557187765) (lf 128108608659625) (lf 3293515)) (node (lf 811043) (lf 127007486173319) (lf 62129856946257) (lf 3473789)) (node (lf 483373) (lf 62127843434569) (lf 8255135803) (lf 117659824472116)) (node (lf 106114751766673) (lf 1826911) (lf 3473689) (lf 138553901154406))) (node (node (lf 44533509398537) (lf 12886466734) (lf 8855486620552901755048) (lf 3539287)) (node (lf 99517413531813) (lf 13490495625) (lf 9445818464106941382832) (lf 109960827043856)) (node (lf 3288702989) (lf 132506252353681) (lf 141304224653533) (lf 15772155968)) (node (lf 12550824083) (lf 53332690051105) (lf 3506473) (lf 12550824083)))) (node (node (node (lf 2483200005) (lf 2539570) (lf 1603336999258325028) (lf 3506487)) (node (lf 18790744072) (lf 1613893) (lf 110016824868412175078228012) (lf 3506535)) (node (lf 96218610196615) (lf 6241755205) (lf 1859763) (lf 15033720928)) (node (lf 11879702695) (lf 14430134471) (lf 17248952545) (lf 123158724870216))) (node (node (lf 9666409167489381498887) (lf 9224227824150620029082) (lf 131407277777063) (lf 3227975)) (node (lf 6510092321) (lf 56630151028807) (lf 7584211023) (lf 3539313)) (node (lf 1333091880732491784) (lf 5436465167) (lf 2007273) (lf 117659019165736)) (node (lf 62125695639569) (lf 8389369947) (lf 3457285) (lf 15033262176))) (node (node (lf 40134926016521) (lf 16980091067) (lf 15638257833) (lf 3211601)) (node (lf 1859747) (lf 44535120453701) (lf 1657386792662171728) (lf 3383707)) (node (lf 1433773) (lf 62128917192781) (lf 1135045110511911098) (lf 12080472116)) (node (lf 132503030800529) (lf 6510338135) (lf 3359007) (lf 16913358972))) (node (node (lf 7674638256168252850312) (lf 175926223011872) (lf 876643) (lf 3408225)) (node (lf 125905424130181) (lf 745549) (lf 1007667) (lf 126453501706256)) (node (lf 7315365933) (lf 679955) (lf 9445872513900345131196) (lf 13423370312)) (node (lf 1387141674136125476) (lf 12986944728738600452128) (lf 3244331) (lf 1387141674136125476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a023f1c2c10729 0x1f9e2ea87e58d92 0x846108850f0435 0x406049810104da) (w 0x1fa604980fb0421 0xe5a3f5c54d0b19 0x13f41c547ed86f6 0x1b5433387ef8aca)) (q (w 0x1a3c34885bd0b82 0x1fc624682a50842 0x1a323f9c4fd0b19 0x1fde35a87f58da6) (w 0xe6a3fcc4e70842 0x27c2e885cb0cda 0x160a3fec3df0ff7 0xe6a2c1c5870a16))) (q (q (w 0x23410043df87be 0x19b23ffc1eb0b0f 0x140c11048018dbe 0x201636f86169007) (w 0x26c10f88078ba2 0x202e04681eb1013 0x1b42406c3e50fd5 0x204633f880f8da6)) (q (w 0xf14409c3fd0aca 0x1540014815892e 0x14342174817809e 0x44410e44298852) (w 0x17942ff80f302ba 0x16a42d785ab0b62 0x12e42c5442f8006 0x2c411c80a69033)))) (q (q (q (w 0x20042e840ad815a 0x163427f821e8473 0x170c371861f1037 0x207633886750b7a) (w 0x87a40fc505072d 0x1b7c36e482183d6 0x852412c6cf1047 0xe5a0a3c219028e)) (q (w 0x209e1bd83ed103a 0x137c2b2880f0d69 0x172c36e858e9053 0x1d94250875a9057) (w 0x16543b7482d8ec6 0x168c3bd482f8b2e 0x15f2418c82f0f8a 0x104421a48338a22))) (q (q (w 0x20de36f8660906b 0x1b4c31648398cda 0x20f636686509077 0x1b7441fc6df0cf9) (w 0x141a421c4011083 0x1632360c5cb0d82 0x211631585cb0dba 0xffa423c6c90c1d)) (q (w 0x19ca1ffc5bb0cfe 0x182a424c69d0d76 0x140420f484b900a 0x213e3698662909b) (w 0x128421248518cfe 0x20fe41f866c90a7 0x1a1242ac82b0cf9 0x216631988578d0e))))) (q (q (q (q (w 0x20ec306485b8802 0x16ec306820290bb 0xffe1ff866290bf 0x15a2430c54d0b11) (w 0x1b2433248638db2 0x170c309820290cb 0x170c37348678cd2 0x16ec33f840290d3)) (q (w 0x210c2c6486b8cc6 0x21be2a6858a90db 0x3dc07e87cb02e1 0x1b7c315487181b2) (w 0x172c315828090e7 0x1b7c36748758dba 0x21e6402862a90ef 0x21f6140887b843a))) (q (q (w 0x87243fc5150429 0x77414641998332 0x220e30b821c9103 0x1aca442c1eb0405) (w 0x222634b88878dbe 0x222e29385230ec9 0x160a446c4ff0b15 0x774278488f8942)) (q (w 0x180433d86569123 0x1d52449c15d0606 0x7d410a48958a4e 0x22661328580912f) (w 0x16e4301489b8a56 0x1fcc1ca460382ba 0x227e281841e913b 0x2286138852b0b01)))) (q (q (q (w 0x1002451c55b02e1 0xa02342c5c30d0a 0x18b4140485b90b6 0x229e42087ea914b) (w 0x5c2454c4b90b1d 0x1b4c30648ab8302 0xf542538582915b 0x19a43438612915f)) (q (w 0x219e433838e9163 0x1aec33348b383d6 0x107c1c788b58d22 0x22e61388214916f) (w 0x163a439c8730db9 0x21ac1c8487590ea 0x22ee343866890d7 0x54a45ec2290a91))) (q (q (w 0x36c0a748bf83ba 0x122c2c148c181b2 0x231636f86969187 0x154c2c648c78d16) (w 0x232e25084ee9193 0xc52466c4ff0b19 0x14141c748cf879a 0x234e300815c91a3)) (q (w 0x1394443c8870db9 0x235e443858a91ab 0x118446cc12302a1 0x237625b858e91b7) (w 0x12e42e586970869 0x1fcc1cb48df8822 0x238e2dd861891c3 0x11ce23981dd02a1)))))) (q (q (q (q (q (w 0x7e2472c26b0519 0x89c09388e782d2 0x9fa474c0db0456 0x211c36a48eb90f2) (w 0x23b636486d4908f 0x16ec477c62d04fd 0x23ce10088f18c1a 0x15a247ac4f30b4d)) (q (w 0x23c40ff48f78a9a 0x23ee40286ce91f3 0x23f62e586dd1019 0x15342b488fb0439) (w 0x172c36e87ea91f7 0x220e2e5888291ff 0xf0c2b449018c16 0x6940cf82849207))) (q (q (w 0x23ae475821c920b 0x17c241dc83b0da1 0x18ba483c60d0da6 0x12ca484c5f30d92) (w 0x1574290490b865e 0x24361ee83948abb 0x802487c5cb0cda 0x5a42af49118a0a)) (q (w 0x20f43554913824e 0x227241ec4c70606 0x16f42e186e30cea 0x227610e861b0c3e) (w 0x1b24338491587ba 0xe5448cc6e3122f 0x13fc282858d1237 0xa0248ac3dd122a)))) (q (q (q (w 0x1b24323491d817e 0xbac490c681123f 0x1b2430d49238802 0x874492c6e30c37) (w 0x1b1c2d749278b1a 0x10ac0c584b29253 0x62c0a9492b884a 0x17ca496c4b3030a)) (q (w 0x24c635b892f8d92 0xc0c00189290ca5 0x24ce40885689253 0x1b1c32949358806) (w 0x243e4878660926f 0x24e633186d30c89 0x109a49dc8830c85 0x156c290493d8956))) (q (q (w 0x5c44a0c1f7127f 0x109c15a80f9002e 0x8524a1c4ab084a 0x200c20f49458482) (w 0x25260f5821c928f 0x5c24a5c3e50801 0x233a139c25f04e6 0x3a420f48cf87aa)) (q (w 0x253e420858c929b 0x16da436c3e510d9 0x7d404145b78b72 0x2546120821a8b73) (w 0x10ac0c284ed1215 0x8a407e842702a6 0x242e282821c89db 0x185c33189538716))))) (q (q (q (q (w 0x19144aac5cb0b76 0x140420d49578c86 0x198c346838b12b3 0x23f4367495b8b76) (w 0x122c4afc56512bb 0x258e06d812692c3 0x215c1fc49658096 0x259e40683e50dce)) (q (w 0xf942dd867f07f9 0x25ae343867492d3 0x824116496d8c3e 0x225e048889692df) (w 0x1faa4b8c7e9002e 0xe5433885bd0dc6 0xf5c3f5497387ba 0x25de2a6856492eb))) (q (q (w 0x5c24bcc5590a41 0x15642ad8315095e 0x233c13985830b02 0x25f6087894892f7) (w 0x25fe2a683e5124d 0x100a4c0c3630801 0x9fa408c5651022 0x26161fe898390b2)) (q (w 0x261e3b882a50ed5 0x2dc061807f0de1 0x19b42e5867d07fa 0xf0c3b6837b072a) (w 0x31412588f29313 0x1dc44c5c08d03d6 0x185c4a4498d8eb6 0x100a4c7c6cf0b96)))) (q (q (q (w 0x3143aa899186c6 0x263c3ab874f05a2 0x263e36885bb0cfe 0x122c24684271319) (w 0x26361e1898f0aca 0x13ba499c93307f9 0xff24c7c4f7030a 0x20fe05e83df107e)) (q (w 0x49a4c9c1bd0501 0x159a4cac19f0286 0x25b411049979076 0x22760f5889c9333) (w 0x192a3fec0bd0ff9 0xbac2fb899b8d0e 0x26760de8363027a 0x176a44ec89d0e9d))) (q (q (w 0x7ac4bf45db8b8e 0x13c24d0c10f133f 0xbaa4d1c1af0916 0x22443b149a580c2) (w 0xb9a448c48b091a 0x1bbc44a805d054a 0x13bc0ef835305e2 0x1594245848d0ec6)) (q (w 0x15341e182bd12ba 0x12342788762934f 0x269c4af89a98916 0x149c1e184450882) (w 0xa941c5495f8a9a 0x257e323895e934f 0x26a43a781af1239 0x18bc36a85651122))))))) (q (q (q (q (q (q (w 0x16f44af48918a9a 0x111422085271122 0xd4c20148918786 0x1d8c2dd84f70cfe) (w 0x257e2b2898d0da2 0x26a42a680c5122a 0x8ac0a081430e9e 0xaf444885490452)) (q (w 0x1114220810f0a5e 0x257a448c3c30886 0x109c06289150916 0x8ac0a081430e9e) (w 0x1d6c2a685250a92 0x1104087852f057a 0x22441e18443088a 0x224629388bc8287))) (q (q (w 0xe44432c8650da9 0x10ac245829f0aca 0x13f41c648bd884e 0x170c36a86690ad2) (w 0x183e30786130b7a 0x19a62d885af0005 0x14bc44889a10285 0x149445e41438882)) (q (w 0x16f4332838c92bf 0x15a410086d50a0a 0x1494212498d8c1e 0x122c24687af1357) (w 0xdec487838c935b 0x26be282838c921f 0xa260d2819f0511 0x20a4d8c35309dd)))) (q (q (q (w 0x148400b855f076e 0x5a4104820f020a 0xd4c4b343b782d6 0x157c184892b09ee) (w 0x1c01a88e90a42 0x67c1db822d020e 0x49c0af816902d6 0x14942a4856101b6)) (q (w 0x13dc19584b49367 0x1844ce44b589e2 0x1d0c3b887cd136b 0x57c0cf84b4936f) (w 0x1f2c1138127136e 0x26e608780db0eb6 0x1d2c1b1848d1021 0x57c0cf80c5096a))) (q (q (w 0x89c2a681270e6e 0x158406d87490e6a 0x1844ab82e89023 0x43c4dc82a51022) (w 0x109a408c3c30ac2 0x15342b2848b1366 0x26ce1e186d112af 0x88a4dcc3e507f9)) (q (w 0xe8c4d985bb0c32 0x14bc14c83ad073e 0xb74221810f07e6 0x11140a189a11022) (w 0x149415e804b0882 0x110402582bd1022 0x20464d08143088a 0x15944d481af0279))))) (q (q (q (q (w 0x16ec2e186d10bee 0xa9417486450c96 0x1cd43ad80610a9a 0x20442a485270a4a) (w 0x1104087852f057a 0x26840a183c3088a 0x26420c813a9023 0x1b3c1c583fd0aca)) (q (w 0x172c2f786610cfa 0xf74487890d0cda 0xb442a6875706f6 0x149444a87350eb6) (w 0xf0c08782bd0a4e 0x26a61208568912b 0xb443ab83dd107d 0x20fe1e182bd0eaa))) (q (q (w 0x24544ddc9ad0f6d 0xfcc15e83ad05de 0x1e8424687a8937b 0x43c4de82d1137f) (w 0x5ac0cf84b50886 0x50c408812702be 0x11142b0804b01b6 0x3144c949bd8882)) (q (w 0x1cf43b587a91383 0x24544c9873e9387 0xf744c449c5818a 0x27143db49898eda) (w 0x262406283fd07ba 0x270c16882f305e2 0x1b442dd862d0cfe 0x67c25a89bd0aca)))) (q (q (q (w 0x49c0af816b034e 0xaf42a6883f044e 0x1114025810f01b6 0x22542a483c30ac2) (w 0x14bc0a189a11022 0x13fc11049bd8882 0x25a64b486d0938f 0x122c4c48565018a)) (q (w 0xbbc17982f1084a 0xf0c1f982bd075a 0x19944a949898a9a 0x10ac2de8619053e) (w 0x26cc1db86d50b76 0x26241d1839f12ae 0x89c09381a7033e 0x22542a489bd107e))) (q (q (w 0xf0c0a189a11022 0x43c06d852f0532 0x110c22284410096 0xe042ae41438ac2) (w 0x157603082e8876f 0x20463aa82a50eb5 0x20fe046824b1319 0x15941a9848b09e5)) (q (w 0x19fc36a88958806 0x198c33285bb0b7a 0x1b3c44a49538786 0x159244ac3c30cfa) (w 0x2144a249578642 0x26260878222928b 0x18ac44a81af0501 0x262630b8988912b)))))) (q (q (q (q (q (w 0x169c06288950b96 0x15341f9856104f6 0x1d0a4d9c4450882 0x15924dec73d054a) (w 0x2141c8496992d2 0x100c3f285f29393 0x17e62e385f88be7 0x8743f2c5c70c41)) (q (w 0x16ec0d788a49397 0x1fa40fa8016914b 0x4840b849cd842a 0x26ce4d98142939f) (w 0x1d3c24685a10ec5 0x12343a549d18eb6 0x274e39b87430b42 0x17dc09e84d90b15))) (q (q (w 0x192c2e585c30dba 0x1841b182eb0c86 0x17de2a6848d0f42 0x17dc3e682a50f51) (w 0xbae1b182ea8bef 0x234442464b80c2 0x15344b089aa910b 0xd8c4b349d58786)) (q (w 0x1d543a785a10ec6 0x171c30a49d78786 0x276633588850c2b 0x2344af839101c2) (w 0xa7c1e1854d13ae 0xa9c3d0495f93aa 0x191417249d5855a 0x1d8c36883630b76)))) (q (q (q (w 0x274440885a10aca 0x257c4d087550e9e 0x15342218441057a 0x50c4d983c305a2) (w 0x2746245856492bf 0x10ac015832f056d 0x149c07e84ed084e 0xc24489852093af)) (q (w 0x5c15b838303ea 0xa644d58427006a 0x244e292804b01b6 0x25862a683c312c1) (w 0x3f415b830b1225 0x25844d58427006a 0x1104297829912be 0x14942b082d10886))) (q (q (w 0x258649084029227 0x6ec1b285f30269 0x314030899d0e06 0x1d3c4ce8762826b) (w 0xa7c21545f380c2 0x13fc3078200933b 0x20fc125808d13b7 0x27761b182e4907f)) (q (w 0xe324efc5ff02b9 0x15924f0c56510ca 0x1984367838d09fa 0x13fc28289e093c7) (w 0x279627d841a93c3 0x261c1c888fd0cc1 0x23f61e182d10b42 0x157417582a50f99))))) (q (q (q (q (w 0x15944e989bf00c2 0x16ec2de86450daa 0x19961e186630cca 0x16ec36885f70ac9) (w 0xa943e682eb0c8a 0x17de2a683c300c2 0x49c48280b70141 0xc0a4e9c26301b6)) (q (w 0x12fc2d889e78ca6 0x4cc40b84e10b5e 0x1ad4347841d13a6 0x1b542dd85bd0ba6) (w 0x26fc15585650da2 0x1e9438a87a10f52 0x169c113810f0bee 0xe4414783f30ac2))) (q (q (w 0xe341bf837d0a02 0x26f41e1854d0cca 0x15341e186650722 0x17de13189708267) (w 0x4ca12bc25702e1 0x23f42d382270bee 0xa644d9895f0a4e 0x12c06d83f3057a)) (q (w 0x244c0a1856105a2 0x8540f4897e8267 0x169c11382630ccb 0x149c2b0810f07e6) (w 0x3842a2821091fb 0x240c2808241083e 0x198c34686d10716 0x18417486450b76)))) (q (q (q (w 0x2141e182bd0e6e 0x16843b589870ee2 0x9b412e81709207 0x26f611489cd04db) (w 0x16843bb89030242 0x26cc4af852711fa 0x12c06d82990a9a 0x214489814305a2)) (q (w 0x13f42b441338266 0x16ec33186d10716 0x1ae635d86b891fb 0x100c27389038d06) (w 0x257e15282e49227 0x26ce06d899509ed 0x22844e9c51b0431 0x1d324f5c27113d3))) (q (q (w 0x23403087650452 0x27324f6c09b013e 0xe0c4a049ef8452 0x3fc07c801702e2) (w 0x8340c381069283 0xd415b832d0b06 0x5044b749f19356 0xca403d813492df)) (q (w 0x4d62c184f10776 0x10844f9c7f50c89 0x1f3415289f58aba 0xb409a848b094e) (w 0x26d4070810b0052 0x27de25589f0826b 0x1d2c0e083690ff1 0xa9403d81350dda)))))))) (q (q (q (q (q (q (q (w 0x26dc0d3819f0052 0xcd419581710216 0x122c25784a70aea 0x9ec070810f01b6) (w 0x233a09ac55b0912 0x61c08445758532 0x15d42c187f9841a 0x122418a89f7026a)) (q (w 0x9ec4b785210ab2 0x50406d82bd0532 0x49a09ac5230a92 0x36c113810902be) (w 0x122446741098282 0x27c43fc857f0b06 0x15d60a0852301b6 0x1dc44c389f50e6d))) (q (q (w 0x27d60a080e10212 0x25bc083800711d1 0x156429088e98412 0x62c4fa84ab062a) (w 0x4d42ba84830916 0x12c06d82bd0532 0x4d629185490282 0x15d60a080db11d1)) (q (w 0x6f409b89091385 0x129c08487a90ed6 0x14842ac831513ee 0x43c06d818b0aea) (w 0x50439e87a701c2 0x426291852f0a92 0x27c43fc88cf0b05 0x50409a87a70212)))) (q (q (q (w 0x14bc14c8549073e 0x1114220804b01b6 0x148c16a82d10886 0x19342fc813a8213) (w 0xbaa2bac55d026b 0x1cdc3bc8061026a 0x234410141358ed6 0x16ec306c60d0cc6)) (q (w 0x17cc04680a10ba6 0x151408447f980c2 0x25be3fa85f091d3 0x7a44f8c87b1385) (w 0x43c2b7852113eb 0x27d608789f493ef 0x42c4fcc29f1355 0x8540428031071e))) (q (q (w 0x7ac2dd87550cc6 0x27c40af862d0a0a 0x14842b881271386 0x36c29789f713ea) (w 0x164c2cb8523021e 0x14842a5886c93e3 0x19f44a5486d8a46 0x7a410e86170b96)) (q (w 0x4d4062810f10da 0x165c070810f057a 0xe7c4f883630b26 0xb4408488e90a5e) (w 0x4d602584410886 0x1844db82a50ae9 0x49c47385208aeb 0xd44d581050ade))))) (q (q (q (q (w 0x148c06d852f000e 0x1fe40c589f890db 0x1fe60708575020e 0x14842b880910429) (w 0x21b400b87f903ea 0x1de43a580c50aea 0xaf414c81350f52 0x110c025810f01b6)) (q (w 0x164c2cb80e105a2 0x14bc474839f0212 0x5c209ac5230882 0x15d607b81f5127e) (w 0x2344a488e30c19 0xa942ba87630c1b 0x1ea43ed89410f9a 0x484070810f01b6))) (q (q (w 0x185c34689468ff3 0x190c32285cb0b76 0x18343ad468d92be 0x2404442460d8d1a) (w 0x1834408868d83d6 0x1d52306c363021e 0xadc4d5486d8d1a 0x148c4a0830b0906)) (q (w 0x43c306886c91c7 0x15d424485208c1b 0x1fe4471860d03ea 0x14bc15e8299002e) (w 0x110c220804b01b6 0x484070852305a2 0x183434687628aeb 0x4d42ba80fb01fe)))) (q (q (q (w 0x3840848593073e 0x426168810f057a 0x25ea09ac08d0405 0x1ddc3bc85758b26) (w 0x183629180db0532 0x100c1dd85450b01 0x162a346c51b0a46 0x202a3fcc38f09fa)) (q (w 0x484306886d818a 0x15d43b1460d85aa 0x36c14c860d0ec2 0x15d6090852305aa) (w 0x148c2cb822b0a91 0x7a412082128c1b 0x185c317821d04fe 0x17442ea85cb0b7a))) (q (q (w 0x21413889cc91c7 0x156c0f9852091cf 0x54c38181d302e2 0x239c050804d00ba) (w 0x1f6c1cf80c511c6 0x8a42c987a90ef2 0x36c14c85751122 0xb44221804b021e)) (q (w 0x183409081090a46 0x14822bac52f0882 0x23aa2b8c2130ae2 0x23a608788e78482) (w 0x74c37849018fd2 0x1dac3bb805d02e2 0x36c02681531202 0xb9c4ce8770927f)))))) (q (q (q (q (q (w 0x25063b5836312be 0x175c2e086491202 0x170615e893f0142 0x4063bb810102e1) (w 0x23a42e080851399 0x12c06d82990202 0x170406281008b83 0x7a40fa81f3002e)) (q (w 0x12c06d82990ae2 0x170635d86488203 0x2844a086498bae 0x2406405874e91d3) (w 0x24ea040c08103f1 0x24fe4af893b83d6 0x1bdc37e86ef06c6 0x9cc03781908dfb))) (q (q (w 0x6bc43e406f83a6 0x8dc46785848323 0x1bc0b8855b0a42 0x64403d406f8532) (w 0x5c19a832b00ce 0x36c0b181f70962 0x6460f484d5021e 0x20425783b90629)) (q (w 0x15bc290819102e2 0x36c14c806f0aee 0x12c09080750886 0x148411d817080df) (w 0x15dc2b784ad0772 0x1d64a18427062a 0x43c03a806f0df9 0xa6402580bd1202)))) (q (q (q (w 0x110422181210202 0x1d82037c2bd01b6 0x40405e806f1016 0x1be22084430242) (w 0x6463b081eb10f9 0x1d6c2de864712bd 0xa040f5862f0eaa 0xda40c8807510fa)) (q (w 0x2f4480806f0382 0xa641d0839f0202 0x12c08780db057a 0x148c16a82d10886) (w 0x14bc220860d0242 0x1b74466821c80df 0x100433e85cb0c2e 0x2f44054075818a))) (q (q (w 0xd8c1b486f68203 0x4242a2806e8323 0x7ac473406f8aea 0x12243bb87610afe) (w 0x224405e897b0906 0xa64090860d00de 0x110408780db0a5e 0x1d2037c52305aa)) (q (w 0x74e1b1807587ca 0x214108868d0431 0x9c405e852311d2 0x25242f94237857a) (w 0x16f430b8681046e 0xbac32186470b96 0xaf40e9873700c2 0xa020e9c36309aa))))) (q (q (q (q (w 0x43c0e942378c5e 0x42416884430882 0x2f44a541d380de 0x191c2de86810657) (w 0xd8c39a806105d6 0x18402e86ec895f 0x2dc13582888adf 0x49c25782899016)) (q (w 0x74c2cb8549044e 0x12c06d852f057a 0x74e03785230882 0x152411381010ea9) (w 0x109a257c5230b2e 0x185c1114575895a 0x17ce31585778b96 0x3140de86fd8502))) (q (q (w 0x74c39e84af0ed6 0xb44220810f0a5e 0x171c34441d380de 0x87412086210d1a) (w 0x1d52257c1e911d6 0x12bc3b582271016 0x129c18a85590a42 0x49c0cf80bd09e2)) (q (w 0x26cc1a9810f01b6 0x1e9c29185930a92 0x14bc14c87a9073e 0x110c22284410096) (w 0x282257c2d505a2 0x171e0468949100e 0x7a4042895111d5 0x1d8c47185710142)))) (q (q (q (w 0x1d2c06280610b8e 0x15242cb85930ef2 0x15c6291810f0a5e 0x188604288cf13d5) (w 0x188405085770ba1 0x1841168779018a 0x4043b146218e96 0x18862918621044e)) (q (w 0x89c04088cf0771 0x49c0b581690532 0x2062ac804b01b6 0x8b410388cf0b01) (w 0xc542ac85210102 0x151431084f1094e 0x43c29782990742 0x5ac29182d5088a))) (q (q (w 0x12c06d8127033e 0x1bc0e984af0ae2 0x1be22084430212 0x2061118807013d) (w 0x174a037c39f00dd 0xf041c54109909e 0x16ac2d4800283a7 0x2144f68214840f)) (q (w 0x222c3b281e90482 0x275c3e744af83d6 0xe3c03082a50e9a 0x7ac3b284af0142) (w 0x12be3ef87ab0a0a 0x275c3a680610275 0x10ac07081350eca 0xa7c15287cf0a4a))))))) (q (q (q (q (q (q (w 0x1d322b8c7df0f56 0xa64042855d13de 0x1eac02580db057a 0x8a44b845a98a4e) (w 0x284030874d0b57 0x36c14c85270b52 0x16a606287ab0096 0x3843a6854502a5)) (q (w 0x171c09a804d00c2 0xa642b885a90eca 0x12bc06287ab021e 0xa0413f81af0482) (w 0x182c31586430cc2 0x26242e585d10bde 0xb4422184410532 0xd4c03a44af818a))) (q (q (w 0x18ac14081af09ee 0x43c2578577018a 0x1d63f084450882 0x1d92257c1011115) (w 0x152411385718202 0x1684220852f095e 0x1d63f080750ef6 0x36c2b882990bed)) (q (w 0x15dc32144af8096 0x12bc3a6806105d6 0xb443d5810f057a 0x24ec17544af80ea) (w 0x89c3a6876500c2 0x43c15e84af0456 0x12be03a82d10f56 0x1d34114880b0ec9)))) (q (q (q (w 0x169c06289b50a92 0x14bc15e84af0ef6 0x1eac220810f07e6 0x12be03a84d505a2) (w 0x1494445893f0f9d 0xd8c08782bd095e 0x1bc16887ab00ea 0x187c111406f8266)) (q (w 0x1d61cc86750b86 0x4ce1bd810f057a 0x182a168c06f0f72 0x1aec2fa44af9002) (w 0xe622d4c5d70ae3 0x8e61bd809b0472 0x171e33a88690b11 0x1d5a2fac9990731))) (q (q (w 0x2454293810f133e 0x26a310c10f057a 0x25ca346c38d0212 0x17da434c37b057a) (w 0x22522fbc22901b6 0xfcc2d3821d100a 0x22563b680c50eda 0x26ec33188a509e5)) (q (w 0x14144f0838d0916 0x1db4062854d112a 0xeb417782f10bee 0x12c08783f30532) (w 0xf0c22184450882 0x21a44d087570c42 0x17de03782d10286 0x16ec3db862d1325))))) (q (q (q (q (w 0x14141c6866312a6 0x229606283c309fe 0x1db4452854d1129 0x26b44f0897e912b) (w 0x16843db83ad05de 0x49c39f819f112a 0x43c06d83f30bee 0x110c22284410096)) (q (w 0xb440a188690786 0x26f4093414380de 0x43c33245f781b6 0x225636888f68ccb) (w 0x229613f862d0b76 0x904131876d018a 0xa7c1c546658cca 0x13cc18189bb06fa))) (q (q (w 0x1ecc3c0848b0636 0x271c2b248cf86a6 0xff42018347119e 0x172430b8681007e) (w 0x17442ea85cb0b7a 0x195c40b8003013e 0x18042d885b50b5e 0x934122815d0bfe)) (q (w 0xf0c33186d1112a 0x3143d987190f02 0x16bc40b809e807f 0x9140ae85ff0b62) (w 0x174c316827f049a 0x1db4062803f0b76 0x48439f8665044e 0x22c2fb8193033e)))) (q (q (q (w 0x1d5c0a18085010e 0x1c643d987b51342 0xa6431088690f02 0x1104025810f057a) (w 0xf0c0378443088a 0x2142fb403f85a2 0x19b42e58661071a 0xaf414c87770732)) (q (w 0x50e293837b0096 0x48426d813d0e6d 0xff40a183f90132 0x172c33e85ef121e) (w 0x13fc2c4889d0cda 0x170c30f810f0442 0x16f437183dd0cea 0xaf41bd890d0ce2))) (q (q (w 0x205c05e809e8133 0x16ac2d887370b5e 0xef418182710ca6 0x162425f80990782) (w 0x227411084ff03e2 0x12c08780db0532 0x1dd43b3870f0a46 0x17441ee85930ef2)) (q (w 0x16f4371866d0b96 0x19d42e1861f0ce2 0x1bc3b6837b121a 0x50e15e803f0b2e) (w 0x18bc168c6c90ba9 0x110e140809b068f 0x43c15e89150ead 0x16ac2f989c48b5f)))))) (q (q (q (q (q (w 0x16bc09987b704e2 0xa642c9814310da 0x12c08780db057a 0x4ce037803f0a46) (w 0x1d5a0a1c0db1329 0x1edc40589c50452 0x50c27b80c5122a 0xaf44c485cb0c56)) (q (w 0x1524222804b021e 0x148c09983ad05e2 0x1bc220852f007e 0xf7440e45ab87e6) (w 0x202a2d8c3df0b5f 0xa243ab45b5816e 0x183411381270b62 0xa26291854901b6))) (q (q (w 0x106c06183890135 0xcd43b8807b0de2 0x160c18a848b0956 0x228413885030ab2) (w 0x187c0938221034e 0x22441dd85d10d16 0x227404c85cb0b86 0xf7c1ee866d0cea)) (q (w 0xa243b687770ef2 0xb342d5814309ee 0x15241d682f105e6 0x1bc01f85230266) (w 0xfcc29782bd0532 0x1104025810f01b6 0xd1c04f403f888a 0x27a03dc28300df)))) (q (q (q (w 0xf741fe409980c2 0x172c2e8809e824f 0x149421341339312 0xa262a6856a834f) (w 0x190a178c8590805 0x1b7c2f742f38dbe 0x11062c984f687bf 0x1592222c8270ed9)) (q (w 0x8ec290456b891a 0x93c2b3423b847a 0x6ec141423d892a 0x16ee36c856a8b57) (w 0x5c212bc26104ad 0x138212cc25904ce 0x109a133c589110e 0x170e21585bd865e))) (q (q (w 0x10722e4c3ed0b19 0x175610185cb8a06 0xb3616a82cd0759 0x13822f9c0610279) (w 0xfb41cd45f791ae 0x10d22ffc2c10737 0x18361cc86018a02 0x15fc28d81810425)) (q (w 0x12e42c44617830a 0x194e46a85888c43 0x1522331c6c90dc5 0x199629784590b3e) (w 0x14bc22a84130899 0x19c649c82ec8cdb 0x4e233ac8ed0d1d 0x21341c741398bf2))))) (q (q (q (q (w 0x10fc27c46d1854a 0x20e41c6443f89ea 0x1f7c12b48178fda 0x261c1c7483984ca) (w 0x159c43b869690b3 0x21a6208848d086e 0x58c0f9810b0425 0x21de066828c82c7)) (q (w 0x134244ac0e10421 0x27cc174489d869e 0x130c2628892919f 0x238e36486b691ab) (w 0x162a473c69b09c2 0x23a634d86c90dc6 0x12e42a681150876 0x1234473843691d7))) (q (q (w 0x153425c886891cf 0x104425c88e690d3 0x23b61f687ea91cf 0x10d2480c7f709c1) (w 0x13ec21a490f8972 0x1a3e364868e9277 0x24fe3d3846f0fb5 0x106a4a0c6870d25)) (q (w 0x198c34d48b5916a 0x1b7641b86dc8cc7 0x1a72329c54d0ca5 0xf7c34b469d8d76) (w 0x20de246856687bf 0x1a424a1c2bd08a1 0x238c32346918d76 0xd9c17684e70c8f)))) (q (q (q (w 0x24643f648e380be 0x9c0148210928f 0x252e25b8446804f 0x15fa44ac0851129) (w 0x12e421b49518942 0x25c6042821092a7 0x23b2455c1a11155 0x25ee1f68973928e)) (q (w 0x22aa4bfc0450899 0xa3410a821b03e6 0x143428f82128437 0x264e1b382ec9313) (w 0x2656286851f042d 0x11322dbc5b70005 0x266620984530a66 0x10da4cec05f05d9))) (q (q (w 0x6ec381499f8822 0x12344cb49a1837a 0x18d631b8634935b 0x26d616084110871) (w 0x26de245854b0afd 0xfb42e48919072d 0x25042ec45c98a9a 0x1a5c17982e89233)) (q (w 0x1a5e331858e85e7 0x5c234dc6c90d35 0x111a12dc26904b6 0xdec40b42698826) (w 0x178e31b85e28d93 0xabc18189370c75 0x9840ec828c8c77 0x24de28b842c902f))))))))) (q (q (q (q (q (q (q (q (w 0x86c28d84830afd 0x86e1328287042a 0x25063d582a50f9d 0x36401681890215) (w 0x7e606e81f88313 0x134a2afc4890abd 0xa7420a44d3890a 0xb6e14c82da882b)) (q (w 0xaea1c2c29b0709 0xa5c15b42bb852e 0xae614b82b8856f 0x1342094c0db0251) (w 0x120c25844d1890a 0x12ce24184b28963 0x41a085c0d90215 0x364086410781b2))) (q (q (w 0x22ae06c88aa821b 0x127a44ec4851139 0x11ec24e449f88f6 0x126e23d849a893b) (w 0xaba08ec0d30239 0xa4416442af851e 0xb2e14882ca8593 0x131a078c0d101e1)) (q (w 0x34407944c788fa 0x3d606880f481e7 0x24f246dc06511b5 0x14a42ba493d8a52) (w 0x185e13786168aeb 0x58a496c4831259 0x2ec040416382da 0x238e0df88e29377)))) (q (q (q (w 0x13b246ac47d11a9 0x34421744ed8a4e 0x16ce2d98002885f 0x92001c5ad0005) (w 0x171401245ad8b7e 0x16fe2fd815c804b 0x6720aec5fd02b9 0x188c119419d8c0a)) (q (w 0x171632783028467 0xc0a2fdc6510605 0x195c18145fd8caa 0xc0e32c83028c0b) (w 0x141a192c65b0649 0x1b0c28346238d8a 0x177e36f85de8a0f 0xc92119c6df0465))) (q (q (w 0x1aec2d643258da6 0x67635d819c8b5b 0x922ecc6870bb1 0x1b2c2df40258c6e) (w 0x171636585c48b7f 0x572001c6cd0005 0x1b342fd415d8d9a 0x179e36385e68bf7)) (q (w 0x18fa2f5c6c70bd5 0x1ab42fe46378d8e 0x173e33d85ce8bfb 0x18122d9c67b0b65) (w 0x18a42ee46058cf6 0x173631485cc8bbb 0x5a186c30d002d 0xa5c00b429b8536))))) (q (q (q (q (w 0xa6614c8016852f 0x5a14ec29d002d 0xc4400b4307860e 0x18a639d80168623) (w 0x5a31fc78b002d 0x1da400b464f8efe 0x19563cd80168ca3 0x5a32bc797002d)) (q (w 0x1e3c00b46598f06 0x19ee3c380168cb7 0x5a343c753002d 0x5418a40178dea) (w 0x2e0058314802b 0x1052008c0110629 0x37c14e431581be 0x10563848628853b))) (q (q (w 0x193a314c7230c7d 0x1c44328463f8e2e 0x194639986548c9f 0x196232ac72f0cad) (w 0x1c9c32d46578e36 0x196e38f867a8cb3 0x5a33dc70d0d0d 0x14ac30b40178dd6)) (q (w 0x13b623584ec8c2f 0x7fa2eac0e90ba9 0x42a343c0e9113e 0x1fd434346ad8052) (w 0x172c0ff4687915a 0x1b6c36a86150d1e 0x172e074848d0ace 0x1ba435dc7e5043d)))) (q (q (q (w 0x5e419088928d87 0x1b1620e841f08f6 0x1b1e3b184b90eb9 0xda409f893109cd) (w 0x1072365c1bf00b6 0x7fc27d86110d22 0x13fc24680e90b96 0x12dc2c545cb8b96)) (q (w 0x1b4e0f4821e8d9b 0x84a36fc0c51321 0x58c0f986eb8062 0x185c0d0817102c7) (w 0x86e10d828d050e 0x185e10881890161 0x1bd61bf837d1251 0x184391c36305d9))) (q (q (w 0xe42393c9410f56 0x1cee05081098212 0x107a3a9c96105d9 0x1404108876981c2) (w 0x1dfe1c8838b010a 0x1dfa3c1c18b0961 0x1e0a3bfc84f0fea 0x15fc2c082130666)) (q (w 0x802199c5110a2a 0x1e0e456884f11a2 0x160c2c081851145 0x1e2e4ed898c8f0f) (w 0x86e132852b0435 0x854018818b0215 0x160c2c0851b0426 0x7cc0b182148f1f)))))) (q (q (q (q (q (w 0x75c0e6817082c7 0x12e408a843683af 0xf6446447978822 0xd641af83028f37) (w 0x228e24784de913f 0x267a098c1310445 0xf6c1fe48c9822a 0x137c4db858a87b7)) (q (w 0x16fc312825491a3 0x11ec23e84e09253 0x25062ed86be9263 0x1b4e04286d30431) (w 0x258630286a7093d 0x16da4c6c0870135 0x27c4dec055009e 0xf8418149c5931a))) (q (q (w 0x100c20083c1139b 0x276e4e289d7913e 0x1e6c4f0c84107f9 0xc0a4f5c3bd07b2) (w 0x139c272848f097e 0x227c34186b913db 0x87a4edc9c513b6 0x394088860303de)) (q (w 0x87a4f7c13f027a 0x26f44f749f183e2 0x176c04f49bd93e2 0x27d61de838a93df) (w 0xe321edc3bd07b5 0x19f442788230fe6 0x87a3f9c3fd0cfe 0x213c402838d0a0a)))) (q (q (q (w 0x27de04d85d30ba2 0x27ac31782d113b5 0x27e62ad858093b7 0x27b24ebc3db13ad) (w 0x227e4de879b113e 0x163a4f6c1150871 0x26f418149fb87ca 0x1f942fc89bc93fb)) (q (w 0x2806208890e93ff 0x2c00880150c9d 0x4fc20c84e69407 0x1066030836305da) (w 0x34c502c0d50441 0xbb2504c7e5140f 0x137a505c061054a 0xd7c2014a0d8916))) (q (q (w 0x2846027809e941f 0x34406b841d0e41 0x285641185d09427 0x285e37485e30165) (w 0x1f9440dc8231035 0x106a50cc6890cfa 0x1e243cc8a1b891a 0x100a50ec28f052a)) (q (w 0x153441b4a1f8786 0x288e31282509443 0x15924ebc9c513ad 0x15442b44a258902) (w 0x28a62468976944f 0x65c2c54a2b92ba 0xa4c147838a945b 0x28c64e28302945f))))) (q (q (q (q (w 0x12724dcc0bd1371 0xc6c519c5c50d46 0x28ca51ac47b02f2 0x28de0bc8a3388f6) (w 0x28b251cc0e10275 0x108251dc195138e 0x171432e4a3d8042 0x12721b5c36b0b8b)) (q (w 0x7bc10e465d82f2 0xa44147855c947f 0x290e263858a9483 0x2892522c1950445) (w 0x34409d4a2588f6 0x5d42b64a4781a6 0x125c155895a8adb 0x289e1228a269493))) (q (q (w 0x292e0cb8195133d 0x293602a808b0141 0x293e1a083450869 0x28f2528c4110835) (w 0x21c3344a3d81d6 0x1f941114a5393ce 0x28de1918a3694ab 0x84252bc5550b19)) (q (w 0xc8c20d4a5984c6 0xef41e0830294b7 0x27a629589e894bb 0xf84200833d0b11) (w 0x27964f2856694bf 0xa5a530c33f0801 0x91413f4a63806a 0x299e1b282ec94cb)))) (q (q (q (w 0x4ea534c3f10749 0x12a40854a6b822a 0x29be00f813a94db 0x2c00a80110c51) (w 0x15b60bc856c94e3 0x29ce0758055027d 0x4fa53ac5d90135 0x20e253bc0a10b52)) (q (w 0x298a41cc2650e66 0x1ddc5014a6381b2 0x29e61f0858c9407 0x126a53dc5550b15) (w 0x131a53ec6050d4e 0x122c27c46b18d62 0x6dc4694a7f8aca 0x4432b4a818362))) (q (q (w 0x2a0e3da80150016 0x2486200892105d9 0x2a16513883b14c9 0x242614089090279) (w 0x2422543c63504fd 0x1bc13f4a898222 0x15451e85ac80df 0x19a418b831d01d6)) (q (w 0x215c4f88a110806 0x1b643f285db0d1e 0x159436d86d50dae 0x6dc4ef8893092e) (w 0x125c181431d8362 0x203c4978565137a 0x18ac316862f100a 0xf841ec831d0502))))))) (q (q (q (q (q (q (w 0x163218eca850a9a 0xf0c18e85ad93c2 0x45c21c431d8a9a 0x2116422827e822f) (w 0xe2a4deca571125 0x18bc13f49e186fa 0x176c4e24a3d85a2 0x6c44de83030dd2)) (q (w 0x24bc4fe49bd836e 0x1a5c46449fd900a 0x206e402881a9517 0x4f2546c2810c56) (w 0x25bc09d4a8f87be 0x2a462088115083e 0xf0c453c8a707f9 0x2a564f786889527))) (q (q (w 0x16442e786af098d 0x45408884ff00e6 0x2d4111821f0076 0x17442ef88051046) (w 0x19d420d403b813e 0x1ce24b83170aca 0x104446483430871 0x295435045cf822a)) (q (w 0x2a5e3bf867e8ceb 0x113422381a902e1 0x160425485170ab6 0x4540404a998b06) (w 0x2a76492880c9537 0x1b403e4a9f8446 0x1f62ad857e80db 0x18d43f281310501)))) (q (q (q (w 0xf0419e836a8263 0x1ba41fe840113f6 0xf944f581310d12 0x1df43d2805b09aa) (w 0x201c4f84aa180c2 0xc0c33489c51547 0x2a843b54aa593ce 0x132c2274aa180c2)) (q (w 0x14c422c83a3154f 0x263452686689553 0xa7c1744aab9422 0xf942a68932955b) (w 0x2abe0088a629267 0x874558c7e50d41 0x265e4cb827e9567 0x2ad61f083d90c09))) (q (q (w 0x279a544c1b11511 0x27a55bc3e107b2 0x2a02551c6691546 0x190c4ff882314f6) (w 0x131c165855d0c9a 0x2adc18186af0c6e 0x27fe1ec83e1156a 0xaae15682ab1549)) (q (w 0x177c3408a610169 0x298604f85d105a2 0xec16881bb046d 0xf9401dca61013e) (w 0xdf44fa4a6189aa 0x2ae644185ee93eb 0x107a55dc27113d1 0x34406b8a4712de))))) (q (q (q (q (w 0x24841aa89bc957b 0xa9455e83c113fe 0xd6c0458aa4937b 0x27ac3a9873b06aa) (w 0x18bc1aa89fc957f 0x27fc14089210c56 0x27ac55f83c1137a 0x4ea4dec2a5157a)) (q (w 0xd0c42a49fd9572 0x2adc1aa89230802 0x27541508aa3154a 0xb5450149d593d6) (w 0x22844578a990ab2 0xf0c3bd859304e2 0x1c4429885270776 0x1dcc55f84590eee))) (q (q (w 0x261c04081150226 0x1c3c3b387750ed6 0x163a4ffcaa114c2 0x9c44574a618dd2) (w 0x2a3c21c48af8b26 0x27a547c411022a 0x270a2d4c13d0b52 0x1e9438a812b13b6)) (q (w 0x1ea43b581bd0efa 0x276e03089c38f42 0x2024deca9b1379 0x26f654489bd0226) (w 0x2a863e687d90f2a 0x24bc48f86b90831 0x1066140862f0c62 0x28417683890dbd)))) (q (q (q (w 0x18cc168891f10ae 0x6f414083630c5e 0x27bc3264aa19542 0x1de44c3836305da) (w 0x27fc4e189db1542 0x17644e286409387 0x173c21c861f0592 0x13c08a86750446)) (q (w 0x1e8c208877d0e2a 0x89c2d0854908b2 0x1e8c54d85310a4e 0x16842a484590f42) (w 0x14c429389c3044e 0x7640e781708ceb 0x37406c821283b3 0x3844b8873a93b7))) (q (q (w 0xd9437f49718786 0x175c2e080c91416 0xa34040809f022a 0x1f7a37fc06103b2) (w 0x1f4c2bf8a9112e2 0xa9437f84890906 0x1f1a37fc9db00c2 0x4ac0b186ff1536)) (q (w 0x116433a826300c2 0x270c11385a10a92 0xa3233ac5310a4e 0x174c04f46ff8192) (w 0x25a24b8c2a50efe 0x1eac2a689bf0786 0x2843f3840092d3 0xe9428e844c8fcf)))))) (q (q (q (q (q (w 0xf842ed8a308a3b 0xd8c39389210c9a 0xf043ee87990fc2 0x25c455e83bd0786) (w 0x2752393c061054a 0x100c34485db1422 0x1f3c1b183c30ea6 0x1f2439087890f9a)) (q (w 0x1c9e4b480610e4e 0x270c2cb822704c6 0x38436547538cea 0x122c06482130dee) (w 0xeec2c085830a36 0xaac25f88d0937f 0x1dfc41186b91422 0x19fc33e86830bb6))) (q (q (w 0xaae4f584030d12 0xaac1b480c90ded 0x25a4138821b137e 0x1e9438b87a70efa) (w 0x4ac3d087a90e2a 0x100a10dc527044e 0x25c43e68363152a 0x4ac393878f0776)) (q (w 0x1d4c10d826300c2 0x19d44e182270a4e 0xaae246895a8437 0x78414646758786) (w 0x1d4e13189da8e4f 0x87a10dc0bd0435 0x25a631588d1900a 0xec1fe81310d11)))) (q (q (q (w 0x20ec141403b87ca 0x111c0d489628263 0xb4411b483b889a 0x25c64288390846f) (w 0xc524dfc115153d 0xf9443a4315890e 0x275608a86fc9387 0x27fe1fe88510719)) (q (w 0x4da375c6eb0429 0x4544734a31822a 0xff44208588952b 0x176c42b89d69543) (w 0x2a8e350869f13af 0xc7210dc3a90435 0x3143d987810e32 0x1ecc3c089bc863b))) (q (q (w 0x1ebc3ce8061018a 0x26f626a821b0eda 0x26f43db81bd0831 0x1db406287af0f3a) (w 0x1a6c31744198436 0x1ee418e876c937b 0x2a5218ec21b0f5e 0x6bc11b4a95837a)) (q (w 0x13341818441138a 0x2a0c0b8833706de 0x160c2ad85590952 0xef445782711142) (w 0x1c6c3da83bb0782 0x3143d987810e32 0x106418e803b0b26 0x86c3b680c509aa))))) (q (q (q (q (w 0x24bc35c889e8077 0x18bc31888051046 0x1edc0de82810c56 0x1ecc3c087190076) (w 0x86c3b680c50f5e 0x1e5c4de82808077 0x11743db87b1037a 0x31420c803b08de)) (q (w 0xee10d87af0eda 0x14bc18ec9bf0f61 0x89c10d85270a92 0x116418e44198076) (w 0x86c01d85a10832 0x1bac5368212863b 0x106628885150afe 0x10642a4846f0759))) (q (q (w 0x168418e87b904ca 0x86c293812b07e6 0x1b6218ec03b044e 0xf0c2b286db13ae) (w 0x12343d987810e32 0x1ebc18e87b70a9a 0xd2c26844198436 0x106605e84188883)) (q (w 0xeb244fc6410595 0x2a8c3cb49bd87e6 0x15244de845d0f62 0x165c1328333017a) (w 0xc743db84190f72 0x1ecc3d7803b044e 0x149c10d87190f02 0x271602e8a668833)))) (q (q (q (w 0x106a4ebca4b0501 0x472533c2a3092e 0xb2a2f5c9df0bd6 0x29b617682e500a2) (w 0xb22527ca4f0801 0x46410e42c9807a 0x16cc08d82209547 0xce421a4aa591a6)) (q (w 0x293e5278abd867a 0x1df24a2c1e91289 0x2afe148828f05ca 0x3c21f1c3e30801) (w 0x12dc21b40f182fa 0x2b0e12585669583 0x2b1625c854d1051 0x99e25c854d04cd))) (q (q (w 0x9d613a816904ed 0x9de246854d0bed 0x163a2fbc4a10af9 0x10c4bf4ac78dce) (w 0x248e160892292ff 0x106a564c4fd072d 0xafc21a4acb8916 0xf944544acd8976)) (q (w 0x100a568c823159f 0xaba569c4e51206 0x109a157c2070c72 0x1522252c4a50206) (w 0x11642a446398a5e 0xfc2244ad58a5e 0x25ac563403f888e 0x109a3f1c7e30972)))))))) (q (q (q (q (q (q (q (w 0x118c2a44ac78826 0x115420989aa95af 0x1cf256dc48b15b3 0x164c56b4add8752) (w 0x1154209803e95af 0x11542a44adf8a5e 0x20cc56b4ae18a5e 0xa32419c5250942)) (q (w 0x286a571c0c903ae 0x212421c4a1b8822 0x221e44384de9093 0x1912572c4b90c42) (w 0x12344144ae78efe 0x2bae02e899295d3 0x183640088c50c19 0xe42576c959071d))) (q (q (w 0x104420e4aef854a 0x9342b6828295e3 0xec41d9838c8adb 0x220611288808767) (w 0x2bce29284130a41 0x184a57ac1eb0401 0x290253ac20114ea 0x1a7421c4a418b82)) (q (w 0x42404d4af78c3a 0x20341f28a168213 0x2be62ed809a942f 0x26a517c3c3145d) (w 0x20741ce4afb818a 0xe76149829107da 0xa4414985af0731 0x2bf63338a2e903b)))) (q (q (q (w 0xe6257fc4b715bd 0x2262580c2930522 0x22c410048998b2e 0x243648687809163) (w 0x2c0e147829113b9 0x2532582c41f0f11 0x41a583c295051e 0xa444f64b098316)) (q (w 0x89410849ed852a 0x41401d4b0b81fa 0x8a410c8739103a 0x148c13886eb0126) (w 0xa4c2a586c08077 0x150c0a4481d852a 0x4bc0d78739029a 0x16044a48281021e))) (q (q (w 0x1ffc0268241103a 0x1f942ed86150142 0x19ac33080e10c6a 0x314046838f1166) (w 0x7ac291828f0526 0x150e1f2885a8293 0x1a5240ec2270dd5 0x22ce101885b8c2a)) (q (w 0xff2586c08d0471 0x1e02587c0c51432 0x852588c39d074e 0x1f944104b13844e) (w 0x1e344f68738962b 0x285e05e8a16962f 0x9fa58cc24b1149 0x4544a4496992d2))))) (q (q (q (q (w 0x206433184349637 0x198e14a82910972 0x2c7634f899b0ab9 0x18d458fc0bb0501) (w 0xa4c0f585069643 0x22ca283c54d052a 0x1e12459cb0701d2 0x86e1c983a70436)) (q (w 0x1d440f5808d1165 0x1ce410dc7890436 0x2c1e046838e9167 0xa3c14988910ea2) (w 0x92c3ff4b238a62 0x8ac3a88767164b 0x2c12593c5491122 0x84c582c0e101fa))) (q (q (w 0x15a43a881e90482 0x15142a685070d82 0xa541478293164e 0x1a4433586150786) (w 0x1ce445d86d90cce 0x28bc33088c513da 0xe3c45d8506964f 0x141e1478293011a)) (q (w 0x1d443cc85931121 0x3844ca87509653 0x107c2a28085011a 0x213c3fa8b23071e) (w 0x86c58187390c8a 0xa3c14983a90efa 0x109a591c789052a 0x1fdc26f4b2b8942)))) (q (q (q (w 0xa4c58347f78836 0x1a4450e4b07851e 0xb944f98a1c965b 0x243a597c28f0522) (w 0x19cc34e82950522 0x834213490f9602 0x2c4e2938b129663 0x198c21e84ff1565)) (q (w 0x45414a82910972 0x198e08a8914887b 0x9fa2fbc5290bed 0x69414549158176) (w 0x128403e4b338296 0x2cd6209842a80fb 0xe3a4a8c52912a1 0x22c614782931162))) (q (q (w 0x1c4c0dc81bd0bd5 0x1e32000c0010f22 0x2cde22c85eb93da 0x190a59cc18d0965) (w 0x149459748df91be 0x1a7c4cd8abe9677 0x18ba59fc435167b 0x2c0c3c24b41923e)) (q (w 0x2c5a581c5c11622 0x2c0c3be847508ba 0x10f43c64b038d3a 0x10f623a845d0e72) (w 0xa4c148821b1219 0x2c443c28b030ce6 0x1e3459e89ec921b 0x1df41b1890d08aa)))))) (q (q (q (q (q (w 0x24365888785087a 0xd8c14888df157d 0x2c443c2843d0efa 0x117c3c6846b0f12) (w 0x2c3221ec90d0e72 0x8ac3a88767018a 0x1e1414885491122 0x243c3c647899622)) (q (w 0x1e2621e87890a5e 0x1d4411389c10ecd 0x237e5888785160e 0x237c2a4852f0bd5) (w 0x19cc31a884f0d3a 0x10f458086770cde 0x13922f5c7890e72 0x1d9c25b8789837a))) (q (q (w 0x1d443c6822715be 0x231435e8b0713da 0x1914321899b109e 0xd8c148864b0436) (w 0x2c443c283a90efa 0xeec0a487988437 0x314458886b0496 0x1d443b381eb011a)) (q (w 0x86c39c88910456 0x15241d4877d06c6 0x10f42f587810a62 0x5265888785051e) (w 0x52429185251659 0x1e14291879915fa 0x138a0a4c1491622 0x115458b421b8d72)))) (q (q (q (w 0x1fd44628a1d08d6 0x10f655f86450c86 0x104c02684ed0e71 0x1e343a882e70c96) (w 0x199c59385070b82 0x10f459d8a2f165e 0xa3c3c982910efa 0x14c40a48b110f0a)) (q (w 0x10f62b0839d0f02 0x138e1ce83a90f01 0x138c3be443d887a 0x2c443c2843d06c6) (w 0x17ae3f28a60887b 0xa5414884b9167d 0x6d4000821c9163 0x162c53d84e509fe))) (q (q (w 0x117c591803e8003 0x12dc56f87810a62 0x208c4cd86bd0002 0x2afc32687e50c86) (w 0x1e341ce85970ece 0x138c3be83631162 0x1e140a4843d0f32 0x12dc56f88b31622)) (q (w 0x208c4cd86bd0002 0x2afc32687e50c86 0x1df41b188b10f1a 0x1d9c2718b110f0a) (w 0x52421e87990b2e 0x842000c39d0f02 0x24f415b85790066 0x8a407e842b084e))))) (q (q (q (q (w 0x210c2c741498a46 0x145429c8214887b 0x149c11385488a73 0x2c1c52086668af3) (w 0x237e138888e9167 0x24361dd83c30f32 0x90413888a50f31 0x208c3668ade921f)) (q (w 0x153459386610f1a 0x14c45888785145e 0xada4e0c39d0f02 0x145c28d84250076) (w 0x1e6425088af12a2 0x314486890f1382 0x149c18e85790ece 0x43ca88b30ea2))) (q (q (w 0x1e141ce87810a62 0xee271877d1622 0x164c3cc85070ea1 0x1e32283c0010f2a) (w 0x1ba44f6858b15fe 0x164c3cc854d0d42 0x1e1401d8507063a 0x43ca839d1622)) (q (w 0x1aac4f68a42863b 0x19840ae88c51046 0xa04517824d0362 0xc7431a8a6504fe) (w 0x1d9c3cc80c50a9a 0xc0401d85a10b26 0x43ca87910e26 0x2cda01dcb110f0a)))) (q (q (q (w 0xa44030803b05e6 0x1df40008795051e 0x2c1c594403b89c6 0xa320aec471145e) (w 0x3143b385a10456 0x23412080a1016e 0x19ac30a85db0ffe 0xb9c1b286f303be)) (q (w 0x14c40ae86670b82 0xa44147839d0f02 0x2c443c284e30efa 0xec39c80010f2a) (w 0x2844a286c085e7 0x1e64062854d04fe 0x8a42d085930ece 0xbcc3a885271122))) (q (q (w 0x198423882950526 0x57433585db0c6a 0x1e04298803b0e72 0x1e140008795073a) (w 0x2c140a942f39622 0x11c414a828f0452 0x1340ae86670d22 0xa5602e86f303be)) (q (w 0x3840a6810f0439 0xa543a881eb110a 0x13402e86f303be 0x19ac3f2861505e6) (w 0xec39c847102ba 0x1df41ce87810a62 0x1e14000879509c6 0xd2c27840019622))))))) (q (q (q (q (q (q (w 0x43c0a5403b89f2 0x57626684f0829b 0x2b5a14ac123029d 0x14a442942f38a4a) (w 0x148c2c985488603 0x13421cec459063b 0x7cc10944e38346 0x72c0a8450781fa)) (q (w 0xcc15d46ab8242 0xf0c2a688128de7 0x1e6601a81068f23 0x145c21389ab030e) (w 0x164c250888f0afa 0xf0c2a68aa09027 0x22ce1e188fc90a7 0x15fa486c7e50cd5))) (q (q (w 0x243e286851704d6 0x25ac37483dd11c1 0x1fb2470c61f0fca 0x2384110494587ba) (w 0x25ac1cd48e18e32 0x874160861f1383 0x354069852f0e4a 0x28764b587ec93db)) (q (w 0x18ac13e4a2f8c3e 0x354069821d100a 0x290e2b88a469483 0x1ff251eca3d0135) (w 0x107a3fec0610582 0x35c0688a61854a 0x254e4628952957f 0x28256bc0c90509)))) (q (q (q (w 0x34c43e4afd80b6 0x27b438a4aff81aa 0xe9c2a487190756 0x35406989fc93db) (w 0x27b4114870701a2 0x1c52580c52b0b2a 0x1c1c58080610756 0x165429589ed0452)) (q (w 0x17bc4028a0493db 0xeac38a80610276 0x1a7a502c0d101a6 0x1c644da82c11382) (w 0xe9c38a87210e4a 0x1c1c23a846b08be 0x270606989ed140a 0xb744f6c3930759))) (q (q (w 0x254c3454a059382 0x1c84392872d157e 0x1524235845f08e2 0x34c50287190a62) (w 0x2816114852b01ae 0x281438a83a911c1 0x270438e80d501a6 0x27044a2871c91c3)) (q (w 0x34c110861f12d6 0xea438c494581aa 0x1844fe4945928a 0x35406989450e2a) (w 0x2386470870701a2 0x1c540308a430c39 0x27f60818574928b 0x25161d489450439))))) (q (q (q (q (w 0x17bc39289530e59 0x1064523845508c6 0x164c396495380c2 0x187434e84370972) (w 0x35c06a80d3043a 0x290e30e8a06940b 0x2afc36f83c112c1 0xea438a836309be)) (q (w 0x1e6c1ee83e10e32 0x1f9442b86e90b1e 0x1a4435c821d0c3e 0x55406a80d31486) (w 0x1c742b087290e26 0x1c3c2c9872d1382 0x952521c8e10b2e 0x1ba43cd86050c4e))) (q (q (w 0x34c10e8a410fca 0x1c4c0ad815501aa 0x1c742b081fb0e52 0x284c26c848f1382) (w 0x1cb425f85970e1e 0x2b7c39088e10b26 0x270438e8a43096e 0x554504869482ab)) (q (w 0x5564708a050e4a 0x25120adc697086d 0x8a438380d501a6 0x1a5e492858a84ab) (w 0x354069854d043a 0xada389c1550e62 0x15042794725865e 0x1cb41a9848b09ea)))) (q (q (q (w 0x26442018565035e 0x1c5406283c315fe 0x1c4c25b854d0752 0x186440781550e62) (w 0x35410e861f10ae 0xe9c38e471381a6 0x1c82389c7130e3b 0x11c4235872d0fe2)) (q (w 0x1c1a394c3c301a2 0x35c069872912a6 0x291a06bc1550e62 0x35406980611572) (w 0x238604288bc8e53 0x3f41318b0b1312 0x1fc439087290e0e 0x35c2a485a10e5a))) (q (q (w 0x3441d487150786 0x95429883930a4e 0x1cc42a687130e1e 0x1cc206bc71d02aa) (w 0x1f94374815511da 0x34c06b87190442 0xf742c440d381aa 0x48455340d58a9a)) (q (w 0x5561a782da81af 0x2f409342558892 0x22144258a06824f 0x346069870b01a2) (w 0x12c2069c2411185 0x283a0c7c335031e 0xc6427347078782 0x1f944a4470b8646)))))) (q (q (q (w 0x1c4e1e1878a8e1f 0x13c427c834b09a5 0x1c6601a82b68e2b 0x160c213842507aa) (w 0x1bca390c5290e3b 0x14bc01f46f3865a 0x1f6294807c807f 0x2bca394c5271039)) (q (w 0x164c419472d8a5e 0x1fc629388988e63 0x141a355c45b0d55 0x142429c45078a5a) (w 0x35e22d80d68a73 0x292226ec4dd1469 0x2ec05a481d878e 0xcce28483329067))) (q (q (w 0x1ca425c47b12c1 0x14ac3c740738632 0x226605f89c28f1f 0x204a476c1c71665) (w 0x11ac0a448138a4a 0x112c289844e8293 0x113e23188128897 0x2532409c3dd0fc5)) (w 0xf4c46f49258822 0x251600a8aae91bf 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,14499438098204019703812),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(18,130868728892618215167950853),(19,846777897163235461),(29,9445818463007429746864),(31,1071984270166999137),(54,7674638256168252850309),(55,35738154696712),(57,4612235513113841639501),(58,47834259308582),(61,292766964349403144),(62,9445872508951535780027),(64,2550398984),(76,153936527171616),(86,8117549265121833009292),(104,35),(105,1153060607592603709),(106,1720443784515035223),(107,9076883578782177681577),(120,10773389459995748507652),(121,10773348923201055662084),(122,10773348927599370608644),(128,794677),(131,810742502202318980),(132,50582098542612),(133,1026915284316102788),(134,1026919682631049348),(139,13208332681418425835527),(142,10847144907794660253702),(147,193520556802135),(148,126455515504774),(152,1715907196182986784),(153,11207442440),(154,169328347856932),(156,15975096563157124284424),(161,101716705206406),(163,73751411787513494880026761),(164,77682818994189794413027497),(166,8560118009301034106919),(170,1076477972109123718),(173,495452590437023782),(174,77380144848956864486310063),(177,73752887558569537844977832),(196,125355601207437),(199,131957302001805),(200,900799097895395409),(204,170427658133519),(206,15680227885003563122702),(211,1062977070778040484),(233,1531277205123473476),(235,8633945523490613641361),(236,8892384591956164354210),(252,102266662445202),(259,14351864145614343290884),(264,846777897163456660),(269,15680241429891399680048),(281,15237560077027937501210),(283,154485746171936),(284,47833453690900),(285,9076897086833086128283),(286,14020088513050473570349),(298,4990047236500344315685013342699654),(299,8633945525140149616802),(300,1053948428361777314),(301,9335106449725394895010),(307,4612194984565821653040),(308,9076870068535266418886),(310,1053946228801650850),(313,1139539361270186146),(314,1573055),(315,563012083211083824),(324,1711436585126035516),(330,70126220762165797121491079),(331,887298196832829572),(332,896305396087570564),(333,950348591616016516),(334,124804368744580),(341,15385147569556373078084),(343,2028429149014349121198275170451460),(347,112163609419908),(348,125357748953220),(349,125358017388676),(356,12027664488512367419431),(357,12027736550504854511622),(358,127008627089607),(360,3449113),(365,963883583378350214),(373,12101573072442572193800),(376,1445708812874547232),(377,1139545961830064312),(384,9335137996365948010692),(385,15053020595190753755202),(387,923326993851793540),(390,932334193106534532),(392,986377388634980484),(394,15436906723),(398,1139545961830088888),(402,126034501605920164077404172),(405,23623114832),(409,633901773785977887723682726069),(419,2629913),(437,2271892346101135253292025345753104),(450,119861130453138),(461,22951944262),(462,1139545961830080696),(473,186923352809492),(475,74357940935341591244529842),(493,193520556793888),(495,2941225),(497,1585320400517718048),(511,12581116359116990316576),(522,756685010740740136),(524,1026920227353051177),(532,1062977070777794724),(535,421967749281312230811522458248172875595780),(542,495449291633590304),(543,77380144848956314797605031),(544,131957436063918),(545,35737349390356),(546,14362869824),(549,1071984270166769830),(551,9335137994716076212392),(569,72845197092194933510815880),(589,13429734148748914294828),(590,13429788193594314162220),(591,13429788191944442740780),(594,73753367372096930460377261),(599,2810165),(600,1080994217999302828),(601,1135039063399170220),(602,5192920853161189796119410466226348),(611,13503521126143398363182),(616,131957436039342),(617,131407076245678),(622,37480722203630075017445425),(625,131957436039345),(630,636377351153428858003856367752),(643,8449455565305607004329),(654,609136625549340423124380074134),(668,135802303979668),(673,436893148682518560),(686,1477220814650114089),(687,138555311210682),(693,14020088513050473963612),(694,114859759342597481028755488),(695,92368641007625),(696,3481897),(698,9335097462319832473764),(699,3383334),(700,1153056760107901109),(705,1153060608667254972),(707,169328817643570),(724,216195324652552200),(725,11806208974137992675345),(726,549492487162134560),(727,23019135063),(728,6510272582),(729,14942159955973048942596),(730,1318965),(731,15089733908562725355524),(732,7748447747163028619411),(733,15790975944126590918748),(734,73753035317191154129739940),(735,14352044302795457003554),(736,3481929),(737,9003056068993060806820),(738,12433582936723997425730),(739,188574432346206),(740,8389320786),(741,4612194980714644938793),(742,3350797),(743,1612345298226110505),(746,107605761626495690282967060),(748,3514649),(749,3547417),(750,3350811),(751,3383583),(753,3547423),(755,3252517),(757,20871757918),(761,1333105625097642022),(762,391858252256002086),(763,9445872513900143747292),(764,3547433),(765,14499618272979467206722),(766,14794766178158820032578),(767,188023401275465),(768,1612349146651058246),(769,15089914065743839068194),(770,14942340130748496445506),(774,1860047126156468294),(775,1391681010508726292),(778,3547445),(779,564567155771016743521914978452),(781,3449143),(784,1720442135448969310),(785,1945622115810689074),(788,1026900988382969956),(794,3547457),(795,3252551),(796,1153055660596584632),(797,2150183033198643116711202311913476),(799,900800198816596040),(803,3023177),(804,2695449),(805,12101573072442572193833),(807,864771401797632064),(808,1134987379439861884),(809,4612194985664729186352),(810,1080944183911415920),(811,963850593599782998),(812,1035908187637710950),(813,1008886589873487968),(814,13429788193594314162225),(817,463924093772152873),(818,1099010815733539000),(820,14647012050793696116740),(822,127008962560166),(824,1535771458297954312),(826,15385147569556373119044),(829,810728206269186100),(834,1932097572764778528),(835,15385039458423552778281),(838,50583038066708),(839,3449189),(840,3481957),(843,20871856238),(845,3449191),(846,3481959),(853,8892371076208741654664),(854,1026915284316102793),(856,15053047628335000698926),(860,3481969),(861,3547186),(864,1860053722890649650),(865,3137586),(866,484578873986762150476164635482004518109218),(867,1080990366486618164),(868,51683221233684),(869,4169450602747180384273),(870,25637544058),(872,13135613059884743163924),(873,11438080307375241461781),(878,3137877),(879,12987016787981905764417),(885,9002857885867424759941),(889,125359158239381),(890,262468376417292007190525165572),(894,35737349439520),(895,9445602263833815416977),(899,1585329197751574560),(901,1657386791521067056),(903,29058572326),(905,563003283762225172),(906,77380144848956866029813934),(908,112163609419941),(910,5192923329947888935605788651094204),(912,633901773380113489857359708348),(913,12101573072442572177416),(914,130305551278212),(915,77380144655277889709932689),(916,869298094323679365),(918,1126026915805282482),(920,1139543212245614776),(925,414368551261077512),(937,1098984424299995299),(948,1603372183831986244),(959,126037453499358650271760452),(961,1878038432035807252),(963,5192923329947815094563755007525026),(964,13577312605486631624745),(965,563000534983155732),(967,633901773084911518939671339176),(968,563009333559541792),(971,1612350795918647337),(972,887308094182588581),(973,25636380763),(1009,4169428083102863474761),(1010,3547447),(1011,3579091732647238598664),(1012,846777897163497605),(1013,25636610142),(1014,22952001623),(1015,14021056788619290443844),(1016,1139548159443738805),(1017,436900847075721236),(1018,3416421),(1019,34156213174253781957345348),(1020,1720561982014783508),(1021,423386198426517512),(1022,463924093772177449),(1023,20670021685),(1024,3383639),(1025,20804558886),(1026,3383607),(1027,2547993),(1028,3355705364),(1029,434208),(1030,25636610145),(1031,3416445),(1032,1026930678283411508),(1033,4169428084752130916425),(1034,37783433323428041827393568),(1035,77380144655275690485457056),(1036,210014909112423),(1037,3383390),(1038,229256563826765),(1039,188022797295667),(1040,2539573),(1041,3383679),(1042,3137917),(1043,87),(1044,37783433377478385121067088),(1045,27716862046),(1046,8744567407048492089396),(1047,141304223498304),(1048,141295566454848),(1049,157236471537678),(1050,1612349146651205702),(1051,14020088513050473963580),(1052,869298644079460476),(1053,74357498236005667501834374),(1054,2271904730338006202848682145497134),(1055,68725651284021),(1056,3137889),(1057,1724931989905735712),(1058,549490835948273696),(1059,3121461),(1060,1544791303614152742),(1061,307042076661112988414421516332),(1062,1603336998251692068),(1063,3416405),(1064,2892117),(1065,563010433071169568),(1066,23690330206),(1067,3514721),(1068,102767107283366575499378708),(1069,2924853),(1070,2629941),(1071,1878030185027371028),(1072,210015110414430),(1073,1927609368179343420),(1074,3121493),(1075,3025572302003441532948),(1076,4612194981816908087334),(1077,3579082725450399875092),(1078,6510092341),(1079,25636610158),(1080,6863004042621361627236),(1081,3137857),(1082,495447640419729440),(1083,9445746381770938843312),(1084,2629943),(1085,21542354982),(1086,292761466791313440),(1087,9113790554088039424148),(1088,77380144655277889508679840),(1089,27716370470),(1090,20669964324),(1091,1724940787072729168),(1092,3023207),(1093,16442687540),(1094,25636487219),(1095,9445872508951536042172),(1096,1153056760107802793),(1097,2150158270771006118241827568320546),(1098,846777897162416149),(1099,1098981675520925843),(1100,60479649620016),(1101,9445872513898734166197),(1102,131957435981998),(1103,15053002578593220976646),(1104,1153060609606779061),(1105,13577312605488041033805),(1106,563000535318757408),(1107,563003286044246048),(1108,210014305050718),(1109,1053947328648847525),(1110,3416373),(1111,139104395829429),(1112,900782054793936963),(1113,1878069770600349756),(1114,1535786853340037188),(1115,3726683700737352171540),(1116,9335151480773329436820),(1117,3514709),(1118,4949482416688577839808586030219284),(1119,72846340790327503502999688),(1120,1044936279962443912),(1121,1153060607593250925),(1122,3383655),(1123,2941285),(1124,1612349146651205673),(1125,77380587593335931865440464),(1126,25636356147),(1127,1607825203843858440),(1128,3383346),(1129,14905446625006743552034),(1130,274853821881965740856030101538),(1131,24764170350),(1132,70126220762169645747732615),(1133,8523301086745796616327),(1134,25637544030),(1135,9445872508951536083125),(1136,4949482416688577839821780371325020),(1137,4169450589554852831249),(1138,9445872482560236716192),(1139,4612194981816907989030),(1140,24093081710),(1141,563012082741067817),(1142,633895424932924320242417828000),(1143,228702781145120),(1144,169878909059104),(1145,2398346974700297781268),(1146,5213203261858073305844492354977968),(1147,208915598639164),(1148,2398346974700297814048),(1149,563000534983131174),(1150,1878069770264805436),(1151,27716984926),(1152,1607847196761096240),(1153,3023201),(1154,7121289990348647751840),(1155,2531625),(1156,2398292924906894262280),(1157,20804427814),(1158,2793783),(1159,1153060608667312321),(1160,1387154318989631508),(1161,34156139337732942207516704),(1162,21475369020),(1163,3449175),(1164,2924825),(1165,1724930340168548422),(1166,175928370536496),(1167,3449161),(1168,29319919473868721810046984),(1169,255044968012293734397047472136),(1170,13134545706772720951337),(1171,67076517937190),(1172,307041168527758110209454997538),(1173,5111771407403575510474127448834244),(1174,623994324093810174514053849224),(1175,3449129),(1176,202317723689008),(1177,563003285909766176),(1178,37783433305410893599178784),(1179,9261364533069014925476),(1180,2793801),(1181,1612356293946564678),(1182,9335097462319832735908),(1183,129208253546568),(1184,3023129),(1185,9076870067985174544455),(1186,8634058124478226407589),(1187,25703465047),(1188,20804182054),(1189,9076843046387410583663),(1191,23690428510),(1192,9445872513900143747260),(1194,1878228099939205158),(1195,14020088513049064480837),(1196,1603340847750471748),(1197,1878060425020145732),(1198,25569501281),(1199,1477236208484032582),(1201,95668787273862),(1202,109413085282471),(1203,68725987049552),(1204,35738154844192),(1205,3514711),(1206,2810167),(1207,2924841),(1208,194069976875028),(1209,8389378135),(1210,25637412989),(1211,208915598770268),(1212,76473634987712128990462130),(1213,1024087),(1214,20805115957),(1215,9076843046387410083975),(1216,12987016787982039982112),(1217,194068164870176),(1218,3579091739246523285536),(1219,1026930679088717888),(1220,1022420481855627428),(1221,68725986828341),(1222,18790744083),(1223,9445818464106941382829),(1224,12987016787981905764384),(1225,12101573059248096681992),(1226,1022418282630906004),(1227,4612235516959917572128),(1228,8892371100950437871782),(1229,3514697),(1230,12101424440460393652241),(1231,1612349146651205670),(1232,1080943079768596521),(1233,9445818464106940571697),(1234,1477224663142154281),(1235,1531279404817858633),(1236,1711471770639220828),(1237,1062977070778040516),(1238,11843372712352746872892),(1239,186923151155220),(1240,9445818464107210014801),(1241,633898146676441610717049970822),(1242,13208332683068834390054),(1243,9445872510598051225709),(1244,23623114844),(1245,4362387464),(1246,14362935393),(1247,68726389743657),(1250,1477234008990973969),(1251,20804755494),(1252,186926976696388),(1253,29058547750),(1254,123314344747337198942650434),(1255,70730683680981960566825122),(1256,1711498158918287452),(1257,9261364506677514371220),(1258,463906498968625184),(1259,108210667235642776568061984),(1260,22884556836),(1261,1098981675520925859),(1262,12101573072442572193860),(1263,14610298719827390726178),(1264,186923151482948),(1265,1855551773201891348),(1266,114861087508179586625601596),(1267,14610298737421724516418),(1268,77380587498732848476881044),(1269,6510305312),(1270,15034024023),(1271,29058400264),(1272,2539539),(1273,2924873),(1274,186923487027268),(1275,6174277652),(1276,9445872510600199241915),(1277,25636487265),(1278,9335097462319832539309),(1279,3579091739247663906836),(1280,1612350795918647366),(1281,981897982156210240),(1285,1477236208484032553),(1286,1657454962584436816),(1288,153934379614215),(1290,3137817),(1291,8389402650),(1292,2891870),(1293,13134644792563942072388),(1294,28790472791),(1295,1585335794821365792),(1296,1711436585461653564),(1297,14314961665113761153068),(1298,208915598762076),(1299,1711436584052072507),(1300,1711436585461653596),(1301,563012082607071324),(1302,210014908588079),(1303,20871626839),(1304,1333122117772058660),(1305,307042983687519092713074475052),(1307,307042983687532610109160570929),(1308,1333156202162733064),(1309,210027525054511),(1310,35738154696724),(1311,20804231206),(1314,20804149295),(1317,1612345298225864751),(1318,153934379614213),(1319,108211847827261846859669536),(1320,1603340847884836932),(1321,2150158270771006118228631750754308),(1322,3547174),(1323,25636356155),(1324,869295895300309140),(1325,13134536697925876686916),(1326,15053020599040051101762),(1327,14094897806459651350560),(1328,1603336999258365988),(1329,108312969494662),(1330,1441220604597854240),(1331,13134644785966536564809),(1332,609134207218054320003948789910),(1333,1333122117302255624),(1334,812187196989031197201966637124),(1335,10920657160112907026437),(1336,8634103167071704154212),(1337,1333121018260430853),(1338,270245118056071188),(1339,1771072098454196092936),(1340,210014908981327),(1341,25636487227),(1342,2271899778577775274351287710793772),(1343,7707949547534089733677800754200668),(1344,122105418783587037975224354),(1345,981902380337037398),(1346,563000535318749216),(1347,238048629981216),(1348,292759817054060552),(1349,495452590638350377),(1350,51681408974880),(1351,3800484181232660586504),(1352,3800484180132679155720),(1353,68725987065888),(1354,4612194981816908128297),(1355,106694640385524583476461636),(1356,2854839792045954126928880629707672437950742690),(1357,56627600556040),(1358,20871880801),(1359,8389402662),(1360,4501501003276764282912),(1361,170431214927919),(1362,421967749342159459622477478531063248732164),(1364,8892371093251171860631),(1365,14647975838707683180576),(1366,1477288984572379144),(1368,2941239),(1369,24092491814),(1370,14942340134597927993410),(1371,14610298741271156064322),(1372,19931742246),(1373,9445872497403442266260),(1374,1612345298024800335),(1376,1612420065151172646),(1377,14020088513050138124341),(1378,4612194984565821636688),(1379,9003074085041173471396),(1380,188024743510103),(1381,1603411766250586180),(1382,13208377720165357969481),(1383,210014305050721),(1384,227056735281249),(1385,34156213124709237045723168),(1386,1153055661200564408),(1387,7121298999747529801873),(1388,129757876101316),(1389,127008962543725),(1390,118208774864936),(1391,130857387728993),(1392,1153055660529459384),(1393,633896029395852148003835232401),(1394,4501514520123564343376),(1395,99441085467836808428224580),(1396,37783433377478384651305040),(1397,1477242805083996177),(1398,13135613063734913171476),(1399,1531279404817784852),(1400,1603340847884836900),(1402,169328817643540),(1403,1400676115538296870),(1404,29058400276),(1405,153938137980948),(1406,1261030437799755793),(1412,1067452079008948356),(1415,53332622934081),(1417,869298094323679380),(1418,3547189),(1420,563000535318700064),(1421,170431214952489),(1422,1616832403098599465),(1423,21475369008),(1424,29058670640),(1426,169333179818037),(1429,76473561187228334476247204),(1432,604186074354943536045479108789),(1434,9003056070092773687460),(1436,1135039063399170237),(1440,2695489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2689477,get4 s2689477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2689477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160c0c7c18f0161 0x1c3e08a870e929b 0x4545258ab9026d 0x4540f58ab892a7) (w 0x153c1bf862292c3 0xc8426c865d0b66 0x107c20e86c5003a 0x4dc01c870f0d2a)) (q (w 0x16fc35189610276 0x10e42e7800111a6 0x7ac4a98411022a 0x344464847d01d2) (w 0x154437a86228cbb 0x1b1606883211466 0x1b142ab837d0c45 0x107426c81790cba))) (q (q (w 0x43878695083e 0x4dc464847d0b9e 0x45421c813b0072 0x19c41c540398822) (w 0xabe06882ae8aaf 0x30c27b81d10de1 0xdbc0b8809b099a 0x156c2c18a030952)) (q (w 0x228445782710ab2 0x1ddc38886c90776 0xf743f686770bb6 0x1db423783ab0ede) (w 0x132401f46238752 0x4541e687731406 0x146c28f82211142 0x19c6457859303d2)))) (q (q (q (w 0x132417d898f0d59 0x2282356c36f059a 0x4e2362c559079a 0x38408a867700b6) (w 0x27a43b987ed0de2 0xfc1ee81af03a2 0x1dbc3b684f7010a 0xeac1d4836f0c46)) (q (w 0x8a439b84cd0b26 0xb0c18c86f48273 0x10e450588590722 0x23144cd88bb010a) (w 0x3ac345869313d2 0x454548841b01c2 0x122c3b387750822 0x1843b889870b06))) (q (q (w 0x26ca21cc0d10ed6 0x2a64224834905ae 0x1c4409c84390ee6 0x223c19b85230eee) (w 0x8a439b84cd0b26 0x11bc21c87728273 0x8a439b813908b2 0x4e62c9888f066e)) (q (w 0x1e3c21cc4710639 0x156c25481710272 0x223c2c185110a2e 0x164c3bb87111142) (w 0x26d420c413984e2 0x1a643b88737022a 0x1dc43b589870efe 0x1164231846f0ee6))))) (q (q (q (q (w 0x1b22311c27108e2 0x1db404286c987ba 0x188c2a485310a72 0x188e13885930a46) (w 0xf4c3b783bb0d91 0x1b144578a030272 0x145c21346c98b26 0x1b2420c84a112a2)) (q (w 0x9c42918085041e 0x1dbc31182290e6e 0x280c09c83bb07a6 0x83e2c986c5115e) (w 0x254428b83a90e41 0x9c43b684190942 0x1dbc31182290e6e 0x280c09c83bb07a6))) (q (q (w 0x1b262c986c5115e 0x1c8426682f509dd 0x40c28b81711356 0x164c250807d12a2) (w 0x23243b9410384e2 0x15cc27786ad096e 0xdbc3b887370b26 0x1ab418a85208e1f)) (q (w 0x42c00383850a72 0xa7c387857f0952 0x1dc44d3838b0ed6 0x1a7433882190206) (w 0x19bc33987e5109e 0xf741bd87ed0cee 0x1c4410786c90726 0x1cdc13885230eee)))) (q (q (q (w 0x1dbc1dd86230452 0x22bc501813907a6 0x1daa081c5930d8a 0x11bc3b984190ffa) (w 0x1cdc081845908c6 0xf4c3b786230452 0x1b1450181390776 0x1c62081c593115e)) (q (w 0x10942138139865a 0x107a107c4a10e62 0x87218ac20310b6 0x200c21b4521845e) (w 0x10d2311c1970a73 0x19c6208866f8582 0x160a356c7cb14e1 0x106a137c4a904de))) (q (q (w 0x1b2628082a3091e 0xe2a141c9ad0505 0x16dc1578303077e 0x255c1c5470f81a2) (w 0x1c86407884f078e 0x1bda07ac17301e9 0xd8c1b487a703ae 0x106c0be849c83af)) (q (w 0x5a37bc501083e 0x1c04008800b002a 0x1ff61e98584802f 0x6560ca819b09c9) (w 0x137c27281791095 0x210e42186209007 0x3441f383eb1125 0x1b6c31a827c87cf)))))) (q (q (q (q (q (w 0x216e0f6858690b3 0xff24a9c0bb013d 0x23524c7c4010632 0x34410348d581a2) (w 0xe0688002840f 0x16da37ac0d10de9 0x34433445b781a2 0x16ce06885b28cd3)) (q (w 0x180a469c0d111a5 0x3444ef460381a2 0x16fe06885be935b 0x2a02449c0d11125) (w 0x34449449b381a2 0x26d60688aaa9253 0x2a924e0c0d114a5 0xd4c27c40d181a2))) (q (q (w 0x233405f88f29387 0x17b408e49df87ca 0x294059411d8b66 0xcf418185dd0112) (w 0x177c23e8401131e 0x22631988570c56 0x222052c5b311a5 0x15544ef827f0002)) (q (w 0x163c05f879b0b1a 0x234479408987ca 0x1ebc074873e8167 0x22454386e88bbb) (w 0x29c0574089817e 0xb60038031005a 0x29e07985b30bd1 0x196a057c36309c9)))) (q (q (q (w 0x1f0400a800b0022 0x17b62db83028bbf 0x252243bc25910ed 0x277e08c84c50d2e) (w 0x52a501c0e90405 0x273a014c1510052 0x233c20d49cf81b6 0x80400f80a6919f)) (q (w 0xb64226401f83fe 0x131a502c5330246 0xa842f644c7832e 0x4dc49786e2940f) (w 0x153425c81150b16 0x109c23482b69413 0x1f4c50480e1085a 0x121c241830b15c2))) (q (q (w 0x250e0878942941f 0x284e1d384190bbd 0xc4c187830b0726 0x20041f68396946b) (w 0x2b643e54a418cc2 0x29041c7829f054a 0x120c1d587a7011a 0xf4c2c14a4386f6)) (q (w 0x1224294857e948f 0x1c642134a498906 0x120c18584250e33 0x5ac13c4a4b890e) (w 0x250c2f94a5382de 0x250e2438485134a 0x111a538c04505b5 0x121c24284490096))))) (q (q (q (q (w 0x2a1e291857e9503 0x2ba409c37b1025 0x23542c54aa58972 0x2aae08a8222954f) (w 0x208c557c54d1031 0x2afe25c82769573 0x2a1a48cc9190835 0x2352543c4830912)) (q (w 0xfa62c587eb07d2 0x3843d38469084d 0x121c24181370be6 0x1ca45074af38a4a) (w 0x2c6c10e876103d2 0x45457985ef100a 0x8762928a870fbe 0x26ac27782f51495))) (q (q (w 0x12142d0852508c6 0x1d82394c4870906 0x23404e4a0f811a 0x2c061f283f895ff) (w 0x109a581c5250f95 0x120c09b80e10a82 0x194a582c749090e 0x176c04e4b0787ca)) (q (w 0x2c0c08a8b049617 0x2c0e3a487cb035e 0x35454183a903ad 0x1f7c2ef84b909ca) (w 0x208c35f85970b46 0x6bc58185ef0bf2 0xc3c185816f0e56 0x1f2c39487db0626)))) (q (q (q (w 0x2c162928a4a9607 0x29263ef826b1491 0x2dc40789a9050d 0xf7406a88530dc2) (w 0x1ed44d4c3c30a9a 0x1e6411389a8961b 0x75c23489ab084e 0x5940d783dd0ca6)) (q (w 0x121c241816f0e56 0x2c1a329c52514a6 0x1cac0d783a903ae 0x125444949a982de) (w 0x194c4d48a82960f 0x2c0c189830f0616 0x1f2c39487db0972 0x10ec1ef8af28ca7))) (q (q (w 0xb0447543df8972 0xe9c3da83ab0f4e 0x1f6c3a486530f82 0x2c0c52487cb0e52) (w 0x165c54346538f96 0x28c44b087488e53 0x1d2432981af01d2 0x1f6c47387de91d7)) (q (w 0x284a4d4c5a10b2e 0xc3c1898a83082e 0x23ac3b04a138616 0x23ae32987491426) (w 0x5ac3ef8839150d 0x15de2bb85ee9073 0x4544d4897b1071 0x23ac3298749035e))))))) (q (q (q (q (q (q (w 0x26a6135872891d7 0x3a408a8961026d 0x194c0d788eb0ec2 0x23ae11586538e92) (w 0x162a509c9a90fbd 0x235c2724a319046 0xd9e2a684b906ce 0xeac1d48b0d0bbd)) (q (w 0xc3c18583670f4e 0x294c0d784b90626 0xc4c18781db002e 0x1f6c50988eb0616) (w 0x287a1b3c65303ba 0x30c27286bd10ae 0xc2c2d185df06d2 0x1f6c25c8313061e))) (q (q (w 0x77400b8a1306ce 0xc2c0d7865303b6 0x250a00bc313061e 0x1afc35b85f9123e) (w 0x33c3e0436789ce 0x139c12081d7050e 0x6bc2a6848d106e 0x203c529816f0e56)) (q (w 0x75e2fc86bf0be2 0x7ac09f890703fd 0x1ca43b0824101d2 0x177a329c7df1072) (w 0x2dc06787fb07ba 0x28d43da8263050e 0x3a42288761057a 0x75c09e813f021e)))) (q (q (q (w 0x1842a385410ca6 0x1f6c356874903ce 0x6bc22c845508be 0xc3c185816b02ca) (w 0x1f4c29784870626 0x1e9c2428a53002e 0x79e1d387c083af 0x111c540803f05b6)) (q (w 0x121c187848503ae 0x75e00b87d30a5e 0x117401f83ab0f81 0x1f4c243848503ae) (w 0x12342704017802e 0xc2e540896283af 0x120c24485230af9 0x109c3cc84248627))) (q (q (w 0x121c24181650ca7 0x167c1bb84ee8d5b 0x121401f87298f82 0x1122395c4870906) (w 0x1cac0f2430b8616 0x5c0b5816503c6 0xf740628a8c8e57 0x20e631a891c8ff7)) (q (w 0x5c0b2845903c9 0x1ed2395c72b02d6 0x121401f48d787ba 0x1f04395845f090e) (w 0x1f2c438842691d7 0x121c241816f02d6 0xe9c1d582da82df 0x241e540844710e3))))) (q (q (q (q (w 0xc3c242852f08be 0x1cae475872b090e 0x5be3e5852d02dd 0x23ae0bd817f0839) (w 0x1f6c172859f1361 0x13fc0b78819054a 0x1b9c410821f0ec2 0x19cc4b587e50b82)) (q (w 0xdec16083990cee 0xe9c1d587b50f4e 0x1cac3e98483090a 0x77c55287da82df) (w 0x1e9c15289c50e02 0x18c41d4891f0d72 0x1fec14087b50c5e 0x1cac3e981af018a))) (q (q (w 0x2c12318c0170eee 0x18c43da87cb0752 0x1ddc3e081af0ff6 0x9243014631802e) (w 0x5bc31846738486 0x18c642e827c82df 0x2ada42ec3130fbd 0x18448449438cd2)) (q (w 0x1f043d38115018a 0x1514277837706ea 0x1ddc0d78483090a 0x78c3a4872b0fa6) (w 0x5ac00b816503ca 0x248e1ee892292c7 0x1d8412586870c89 0x10643ef8a0b054a)))) (q (q (q (w 0x14c4582831d0f96 0x1ddc06289230f6a 0x18439587d3002e 0x20fc3b049238f4e) (w 0x2c1420c89b18786 0x13bc2c987df0ff6 0x120c242892306a6 0x7943a48963035e)) (q (w 0x1ddc0b5816502de 0x1fec3da4923802e 0x1ddc0d789230752 0x120c2428729002e) (w 0x5940b781e503c6 0x24920b7c16b002e 0xf0c42e41e3854a 0xefc2b247298776))) (q (q (w 0x23439d47fb8a9e 0x31420c80610ec2 0x2aaa42ec7cb054a 0x45409e85ef100a) (w 0x79426a893f00c2 0x6bc0b581650e92 0x5bc39587d3002e 0xe9c44c87c082cb)) (q (w 0x12e400b8777035e 0x5bc0b284710fb6 0x269a00bc72b0fa6 0xc4c1dd81e586f6) (w 0x1f0424687df0b2a 0x213c35980af09c2 0x6bc3378699118a 0x1f2c20884750f4e)))))) (q (q (q (q (q (w 0x11c43ed84b908d6 0x1cac3e9816f02ca 0x59400b87b482cb 0x142428a8212802f) (w 0x5be030813e82cb 0x69a189c4bd1125 0x1ab20d3c4870906 0x14bc185472b8a4a)) (q (w 0x1f7c1358a868617 0xf741d487b49247 0x1f4c3d384b90b1e 0x1f6c243803f1322) (w 0x120c242801709e2 0x258e1d387b4924b 0x2494509c3d30f81 0x18ac319882310ae))) (q (q (w 0xeec543824104fe 0x148c24484830afa 0x24963ef89230eee 0x1ddc49280c51425) (w 0x1f7c291857d1246 0x1972492c4830912 0x19760748af1118e 0x121c0b584850615)) (q (w 0x93c123865c82d7 0x1cac3e5848d0b96 0x1d843a4816b0fa6 0x1d82185c2270456) (w 0xc2c3bb8229164a 0x5c27887db124a 0x208232ec483090a 0x1974395c60b100a)))) (q (q (q (w 0x69a32ec2290ec2 0x239c50487cb01c2 0x5ac0de87d3022a 0xc2c3bb865d0e92) (w 0x5c27887db124a 0x352185c483090a 0x12e406ac3dd128e 0x239e29887b50cbb)) (q (w 0x23439488d113c5 0x14940f587cb091a 0x239c2bc85490ec2 0x1f6c243803f0fa6) (w 0x120c242801709e2 0x106a468c9230616 0x1044152860d0d16 0x1f2c16084b9091a))) (q (q (w 0x1f6c31c8a4b0fa6 0x120c242801709e2 0xe9c3da83ab0f4e 0x29041c7460d8616) (w 0x1d843e5808d054a 0xdec30685270a4a 0xeac1d387a70f6a 0x234649188d10f82)) (q (w 0xeec29888d71309 0x2a1c2be85490482 0xc2c24184890a46 0x235e4688777018a) (w 0x239c2a485271361 0xfc3e988d70fbe 0x5c27887db090e 0x1ddc1858483090a))))) (q (q (q (q (w 0xf4c2be430b91a2 0x120c244852311af 0x1862473c30b0f82 0x23441082a50f06) (w 0x14943b087cb0496 0x239c3ef860d0a4e 0xc2c3e083ab0f4e 0x1f7a185c8d10eee)) (q (w 0x1f4c25c859701aa 0x12142d187c1007e 0xc2c2d087db090e 0xd8c57487ca81ab) (w 0x12e42a687a7160a 0x121c242803f0fa6 0x1f041e185a10fb6 0xc2c2cb87df0b46))) (q (q (w 0x234655c86ce8c1b 0x3543da83a90c19 0x12e44a3858e81ab 0x121c242803f0fa6) (w 0x18361ee85930fb6 0x16bc40f86c30b1d 0x18343e048e787ba 0x2642306c30b0b2a)) (q (w 0x9c42c283bb152e 0x248e15284830912 0x1614120878311dd 0x1d84046886b0776) (w 0xd8c3e582a51246 0x1ed41d487a7160a 0x148c24184890c1a 0x1ddc06285930fb6)))) (q (q (q (w 0xc2c2ca87c101aa 0x52a306c30b0a8a 0x2c5437448ef81c2 0x1122492caaf1247) (w 0x251e243848512fa 0x208c2b689eb154d 0x19f431a880f103a 0xd4c20186890cfe)) (q (w 0x169c3e98a8509e6 0xfcc01f80c50786 0x1e4c2438483090a 0x3543bb830b002e) (w 0x13ce30687df0a9a 0x121c1878485120d 0x19c4463841a861f 0xc3c3e984b90822))) (q (q (w 0x1e9c3da848d054a 0x167c1d583a70fb6 0x1f7c18584f30f82 0xbd447a430f8c1a) (w 0x1f2c4d58a4b0756 0x121c2418485061e 0x183406a830b002e 0x207c2198926861f)) (q (w 0x239c1ee85af0b62 0x1d24477841c8867 0x10442468abf037a 0x206437087f5002e) (w 0x3f40d345b18a9a 0x4543e587610e92 0x88c08785b1124a 0x1f6c40c86e90fca)))))))) (q (q (q (q (q (q (q (w 0x1ed421987c10b3e 0xc3c29785310fa6 0x3543bb830b0a9a 0x21a2187c60d0fbe) (w 0x8143e980e1029a 0x1b6c3f28615128e 0x172c2a685670e92 0x1f042cf87db091a)) (q (w 0x1f2c125898b011a 0x142429385250ec2 0x1ddc1858017061e 0x53630687df01aa) (w 0x53411489bf0e91 0xfc3e9860d0fbe 0x23e2187c487090a 0xc3c3b0824b03d6))) (q (q (w 0x13cc3e581a701c2 0x1f7c06a8777018a 0x2a543e9430f8c1a 0x1ddc114816b0e92) (w 0x53430687df01aa 0xc3c3e0859f0fb6 0x24943e944f38616 0x1b6c3f289470b63)) (q (w 0x13cc3b0824b106e 0x53429a80d50eee 0x1f6c30687df0a9a 0xc2c18787c10b3e) (w 0x1f4c0de8a0889e7 0x1ddc114816b0e92 0x53430687df01aa 0xc3c3e0859f0fb6)))) (q (q (q (w 0x1f2c0d380e10616 0x11242d840d589e6 0x3543b086ad0282 0x1f6c27987cb034e) (w 0x14f418787c10b3e 0x18343ef814d0a6a 0x35624384850616 0xfcc20b89ed0831)) (q (w 0x35422e845f0e92 0x90437f8700829b 0x1d8407485cb0d96 0x117c3a48017029a) (w 0x35422c87db091a 0x3542a089a90fbe 0x269447f8642829b 0x13d4160874906a6))) (q (q (w 0x12143ed893f08e2 0xf7406a80170906 0x11d4096874882d7 0x1a6c3d38af1086e) (w 0x1b8437183630fea 0x12e43108ae504ce 0x15341ee816b091a 0x2b120b5c41101aa)) (q (w 0x78a0d3c48d06c6 0x106432287610fea 0x13d43a483531416 0x1ca40d387db08e2) (w 0x5ac3da83a90f4e 0x35400b8483090a 0x1f4c20b89a90fbe 0x2ae4345414d829a))))) (q (q (q (q (w 0x3542a0814c82d7 0x69e1318760829b 0x1c04067828d1486 0x1d243ed848d11c6) (w 0x35400b845f08b2 0x1e9c15283a70f6a 0x69a067c5a30756 0xa3432282410d0e)) (q (w 0x13d43a484090aba 0x5c241848508e2 0x1f4c16082a501aa 0x1ed44d487df019e) (w 0x168c1d587a7074e 0xe6a0d3c14d0f82 0x106c34581e39002 0xb040d387db091a))) (q (q (w 0xa9406787d30822 0xe9c3da83ab0f4e 0x5343e089a90fbe 0xa940b5841a819f) (w 0x1a743728aae829b 0x2dc131828c82d7 0xf9442941a7802e 0x1c020d3c4b9034e)) (q (w 0xa3410e80c9037e 0x1d84046878b0482 0x1f7c00b8729034e 0x1f6c23587491352) (w 0x35422a87d308c6 0x17fa0d3c0cf0f96 0x1ed455786e3122e 0x1f7c0d387c1074e)))) (q (q (q (w 0x1f4c23187db1352 0x1f2c23487a708aa 0x3542a080d5019e 0xf9405e8842819f) (w 0x1a6442781e4834f 0x79625c83bb0ce2 0xd8c0628a0f10d5 0xe9c3e082a504e2)) (q (w 0x15f41dd81e50f6a 0x120c2448523150e 0x117c3e980cf0eee 0x11d43d3846b0f96) (w 0x79606a84710fb6 0x53210ec08d0f05 0x1e9c0f287df091a 0x104423887db08ea))) (q (q (w 0x117c3e9846b0f96 0x27cc172414d81aa 0xf9421e41e58836 0xd8c185c4b904cf) (w 0x33c3bb80bf061f 0x1f6c0a685950f82 0x1f4c23a87a708e2 0x53606a874908be)) (q (w 0x1ae420d82df09bd 0x2abc37086e50fea 0x1f7c246816b1402 0x1f6c20884b9029a) (w 0x11c43e987cb0f4e 0x1d2422f846b08ea 0xb04331814d81aa 0x11643e9893f0f6a)))))) (q (q (q (q (q (w 0x2a3a1cdc0d50fb6 0xddc380805f0376 0x1ed4160839b0f82 0x24fc0a680cf0eee) (w 0x118c3e584590fa6 0x1f6c24284f501aa 0x217200bc0170906 0x5341c9893f0e52)) (q (w 0x118c00b80cf0eee 0x5c0f380d50fb6 0x5c2a080d4802f 0x12e41ee8a8a802f) (w 0x11743e98017029a 0x1ed406a84690f96 0x12341b341e78752 0x1354095841708ee))) (q (q (w 0xb408543678f4e 0x1e9c1b18542805b 0x5c0a681bd03ce 0x224a0f3c0cf0eee) (w 0x79a1cdc491091e 0x79e0678777017e 0x33c3bb81bd1519 0x235a22ec14d002e)) (q (w 0x79c3e084830912 0x120e06a853f0a82 0xf9a242c8c50f2d 0xa0c122824d1512) (w 0x1f7c1b3854d06ba 0x1e9c3da80610906 0x11e429b83ab074e 0x5c0de80d50f26)))) (q (q (q (w 0x79c3e080cf0eee 0xa0e3e5845d029a 0x6f4160811507bd 0x11a43d380cf0eee) (w 0x11543e98017029a 0x1f044b180d50506 0x33c3bb80bb03ce 0x159443289a6802f)) (q (w 0x53648d8620819f 0x139a0f3c16b1401 0x1a6c337428386ba 0x18840a686e30a02) (w 0x3520a6c2c10972 0x1e2a00bc0170a8e 0x216441b40d58482 0x2abc439827c86cf))) (q (q (w 0xf9e152838e87bf 0x3c620f80f10835 0x11761f084c30b11 0x11e604682a50f05) (w 0x120e15283bf13c1 0x121e07281b7027d 0xdb2244c06113dd 0xab420f44f38b8a)) (q (w 0x23404d44f581d6 0x26a29bc5db0a6b 0x296c201453d9382 0x14f2151c35b0546) (w 0x14f604f805700a2 0x15c02880030c11 0x8bc10f453f838a 0x279a2a1c893045f))))) (q (q (q (q (w 0x12fc27245b1936a 0x18417645c58676 0x17fe53d88928b97 0x19a2304c3d907c2) (w 0x16c2306c9ad0226 0x6f413e45b187b6 0x154412385668cc7 0x19c62a686208cdf)) (q (w 0x1a1e272817909bd 0xf262fe86790791 0xf0420145fd863e 0x1ab627d84368cf3) (w 0x94a365c4b90c42 0x9fa129c5bf0c4a 0x1dfa312c635017e 0xa944264701854a))) (q (q (w 0x1d261dd84028e53 0x1d862cc83d31575 0x159a041c0910105 0x16c09f47778932) (w 0x16142a58588827f 0x1e5e2cc88de8f27 0x1f622a8c5510acd 0x6f409e47a789be)) (q (w 0x4ec07a813c8f6b 0x74170863a81eb 0xecc1cc809d0682 0xe341c7831f0fda) (w 0x9343bb401d86f6 0xd0600c8a6e85c3 0xd0e19c834309bd 0x3a40f580e3085d)))) (q (q (q (w 0xf1c1df89e68767 0xec438583c8885f 0x114c212470b8b8a 0x1f0625681068eef) (w 0x5c23bbc4130eed 0x5c2764171802e 0x12d600b84b489db 0x9b2139c01704e5)) (q (w 0x5c495426d802e 0x95e00b82568f97 0x22aa12cc01704b1 0x5c12d47d3802e) (w 0x2e00b800a84b7 0x423c3c0170f0d 0x5c00a4011802e 0x1f6e00b8a98802b))) (q (q (w 0x2b8a0ecc01703b1 0x5c4a247df802e 0x207e00b88769003 0x126a00bc017139d) (w 0x2c33d483782fe 0x139e0de84e68cf7 0x269a421c5bf1445 0x4433d484d909e)) (q (w 0x23b412b467b802a 0x5420a425781fa 0x142443f48598016 0x219622b8b3490bb) (w 0x21a6121824911a5 0x10a243bc08d0eb1 0x85a43fc4670942 0x107a06ec0dd01b2))))))) (q (q (q (q (q (q (w 0x2343b148ab8822 0x235e2468420918f 0x219629680fd10c9 0x237e0e581d502e1) (w 0xbea473c1870b05 0x4442c48ed80ca 0x8c12480a690b3 0x29e2ad81708047)) (q (w 0x16da477c2a7140d 0x162a2dbc0870116 0x28b413e48f58982 0x23fe1b784d291f3) (w 0x1132483c17b01e5 0x1d4c388425584aa 0x11c40e58028922f 0x18e622f86389237))) (q (q (w 0x112207cc0f90ae9 0x21241cc492b8996 0xf742d787ec9093 0x17644b5801c927f) (w 0x7630c861f109e 0x109a49dc4b91275 0x5c24a2c4a108ce 0x15d40b84947895a)) (q (w 0xa56230829492c7 0x9c4283898912c5 0x11860a78153033e 0x109a0e4c1c902a1) (w 0x18d435f45078e4a 0x162c25b844892c7 0x3f4460846092fb 0x23062db830288c3)))) (q (q (q (w 0x162c02b84c10239 0x26165858676823b 0x1c920b9c17309c1 0xce21584270066) (w 0x85e2898515042e 0x267a392c88d043d 0x19414a488d9562 0xb3c1b788ec852b)) (q (w 0x7cc07b8170859f 0x9b4476c2150422 0x26c61e1868c9353 0x165c3f885110a91) (w 0xac459c47f18a4e 0xbdc27649b5884e 0x12f408c8436939f 0x27862498b06897b))) (q (q (w 0x16ea45ac8b50715 0xe2c45a88bb09f6 0x258c14045bb891a 0x27be135874e92c7) (w 0x27a4f9c19b0b15 0x6d41404237846e 0x282615b87ca940f 0x11ac07e82171121)) (q (w 0x22d2507c5270452 0x5c49548b5854a 0x5e28b855b02e2 0x1ffa509c0510139) (w 0x23a44cf4a238e56 0x28d60cf8128933f 0x224a520c3850e59 0x16ea521c3c7077e))))) (q (q (q (q (w 0xa7c56d45bb854a 0x49a525c4df1493 0xf0c1c6884f0cfe 0x202a093c08d06f6) (w 0x14942a44a538176 0x270a537c46b14b7 0x36c0a549c38916 0xa40864a8181b2)) (q (w 0x2a1605b828c821b 0xa02517ca2f043d 0xe32543c0c70382 0x4d22fec38f0bfa) (w 0x8e04682010046 0x97c13988df02b9 0x1f446f803a84bf 0xee23384a104be))) (q (q (w 0x2b7a544c17b04a5 0xd741e44a8b913a 0x137c4818400951b 0x3644a2872e9207) (w 0x2a564628038951f 0x80c18a860b055a 0x7ac074841112c2 0x39e07383b292c3)) (q (w 0x1eea1d9c1a10f0d 0x10323c3c7bd15c2 0x264a1a4c34d0692 0xd944ce405f80be) (w 0x1a2c2fc8a94869b 0x1044074841d0d2a 0x55441d499d83d6 0x2a560618afc82ab)))) (q (q (q (w 0x23ba4c2c9850fd9 0xfb451748ef851e 0x81406985d4945f 0x156c0c5802c81a7) (w 0x274a2eac9e90b06 0xaec17d41898312 0x83e291820e85f7 0x1d3a4e9c187020d)) (q (w 0x7ac51749e98206 0x10943e0842a945f 0x41421547c18a52 0x12422642b38566) (w 0x20041b784f88093 0x10942ac81d90562 0x14a45954a97884e 0x1f428b8a969533))) (q (q (w 0x2a5e250852912a2 0xe2552c67f07f1 0x1fd42b8869d09ea 0x3a420886190c3a) (w 0x208c365403983d6 0x119454b46cb918a 0x2c008863e88cb 0x241c3ff4a97802a)) (q (w 0x1f40ec4907910a 0x2ac60ef84f8954f 0x22255dc4a902e1 0x67c2784adb8482) (w 0xe601c8b1a833f 0x23320cfc1a9033d 0x604213487390e6 0xf342c248cd8ca6)))))) (q (q (q (q (q (w 0x145c38e4ae38ab2 0x12842c9852312a2 0x114c563471d88c6 0x24064808af0958f) (w 0x29de02d80c114ed 0xe5a4a3c55b128d 0x140c4e5439792da 0x5520adc15b0dd2)) (q (w 0x251c2c1496d800a 0x1f024a3c2730b02 0x2ba600289cb856e 0x15d625688e70ae9) (w 0xc4a473c1b510d1 0x38c0ff43138976 0x7fe43988f281c7 0x12ee0f586310401))) (q (q (w 0x2512318c2270fe1 0x37c54747f18a52 0xace29682b290e7 0xaba149c2930de9) (w 0x14cc28e42af851e 0x37606e89a88a3b 0x251a37ac9db11d9 0xa3c31d48ed8a52)) (q (w 0x85e28482168c77 0xe6a284c47b13c1 0x118c107439b88f6 0xc4e23e8312841f) (w 0x95a311c1190c45 0x24c43854257844a 0x1c3e149870e8e17 0x23ce2958271112d)))) (q (q (q (w 0xe72439c52910e5 0x144c107439d8a5e 0xf4c3c7420f85e6 0x2542179c59504e2) (w 0x22a2498c4a11662 0x2aea0adc4b902b6 0x9cc2c085830ab6 0xdbc26684f6928b)) (q (w 0x30402e80a086df 0x26a61bb8ab0928f 0x9fa441c8830ba1 0x154c44941ff83fe) (w 0x1336266817093c3 0x212642485030be9 0x16e02d80c1046d 0x2a1a0adc11502b5))) (q (q (w 0x8de063836905e2 0x88a1b4c6c50ba9 0x22821cbc3ed072e 0xda613883d306d2) (w 0x63c05881890ff9 0x166413883d30a56 0x1ab440c418986d2 0x13142f58aa2831f)) (q (w 0x6e40da860286d3 0x17ae13886f48bab 0x17aa3fec3dd1439 0x27e40b845eb8a56) (w 0x16024fcc52b04e2 0x7a50ec5170a1a 0x34a00fc1570486 0x34e07488ad0fea))))) (q (q (q (q (w 0x1f9a0abc2bd1559 0xa023f3c06106c6 0xa32473c27f11ce 0xe521d9c2870766) (w 0x6840b843958b8e 0x8ac2cb86388343 0x61e0c381708b8f 0x18e2543c1ed0401)) (q (w 0x6e425d46398456 0x78427b44bb8492 0x145c2a5897c951f 0x3341d94aa38a22) (w 0x16761e9826b0b3a 0x7060de81c10dd9 0x7060e089a10e95 0x2b1a358c6030d61))) (q (q (w 0x8ac53749a18a52 0x18541a08a02955b 0x267457886950bf2 0xd0608a81eb01d2) (w 0x17d4110850115ed 0x5c22fac8490a0a 0x156c07c88df02ba 0x212623384a10a2e)) (q (w 0x17d24cec1ef0149 0x2cc22fac1150582 0x1cc4447844f0a2e 0x1cc623184a10bee) (w 0xada447c26f13f1 0x1426887c1060a 0x19b4223883b0352 0x1f0620984550a5e)))) (q (q (q (w 0x1e3a558c1b10501 0x9c44f7478f84ca 0x53427e87e293df 0x1f8e08a86ca829b) (w 0x1c8a4edc9db0e19 0x1e9a02cc0590552 0x11ca154c47b08fa 0x7b400f419f833e)) (q (w 0x4fe0df813e803f 0x5b60b68169111d 0x7140dfc5bf0c0d 0x10cc2d78ac8838b) (w 0xa9433a41ed87ba 0x16be065840c8867 0xaa63ec83630551 0xa9418a8505116d))) (q (q (w 0x1324134460781d2 0x19d6488838c84d3 0x18323d3c6b91005 0xc8424d460d8222) (w 0x223e08c899e8643 0x22de2248965088d 0x24464088aed0eb5 0x1bc605d80b90de1)) (q (w 0x1c6a4b2c8270ead 0x1fd4528499f904e 0x2b261528a509577 0x2bc63228aed8fea) (w 0x34c50183bb135d 0x26be2e988ad109e 0x163a579c8271505 0x26a57bc3e1097e))))))))) (q (q (q (q (q (q (q (q (w 0x26b200cc09f0032 0x111a2b6c56d144e 0x2c0e297841308aa 0x5a071c24f01c5) (w 0x15341b3401788b6 0x180c354849e86cf 0x127e1af88a288b7 0x16aa451c4550855)) (q (w 0xf5c4304b058182 0xac4964861896e 0x22fe23888be925b 0x1d5c583c4190e7d) (w 0x1d542e58734961b 0x14041f34b119022 0x37c22646078c0e 0x2c244d54b1781b6))) (q (q (w 0x2c2623185250856 0x296a4cfc3a7133d 0x7745404a5b88c6 0x36c545866c9503) (w 0x12844d04a8b82ce 0x36c00782549343 0x14c149425581be 0x2af415f82e49647)) (q (w 0x14a4250842c957b 0x10ea216c0df01b2 0xe3221dc11b0586 0x14ac4ed4b2586fe) (w 0x1c7a4edc70d04ca 0x3642e1471f933e 0x258c05745c381be 0x109c2e184b292c7)))) (q (q (q (w 0x2c9e5a08280933f 0x105406281bd0c96 0x1124228845f057a 0x36c00780090026) (w 0x237629788dd01be 0x208c46e88a90cb1 0x4c1f284010cfa 0x3141b1800f0012)) (q (w 0x3640b0899e91bb 0x10cc55240df81be 0x6fc0e141618786 0x149c1138916837f) (w 0x70e46e87110e1a 0x37c22a86710cb1 0x2400984d50e66 0x196206fc525001e))) (q (q (w 0x192c15e866d0fc6 0x36c00780090026 0x36c556870881b7 0x208c48f80df0b2e) (w 0xd8c1fc867d0d02 0x195c29888dd0e22 0x3c0098009104e 0x152c572865881b7)) (q (w 0x160c2c08a8b0916 0x2400984d50b2e 0x1cca06fc525001e 0xd8c06f84338786) (w 0x37e1dd88dd0e22 0x1c4406f826b0865 0x183a06dc0db11ba 0x9ac3ff87330786))))) (q (q (q (q (w 0x58206fc08d0482 0x25c41fc416186c6 0xeec2da894c8867 0x58439985970866) (w 0x254152808d01be 0x2374388836309aa 0x4c06d862903f6 0xf940e1800f0012)) (q (w 0x37e046860681b7 0x58615084930fdd 0x70e21b82c90869 0x4c164c3a90cad) (w 0x1c5c413800f0012 0x12bc1cc40db81b6 0x36e06d871e886b 0x37e07489d901bd))) (q (q (w 0xb6a257c0c115f9 0x18431f43498692 0x183e461841a8c0f 0xb441d48607013d) (w 0x2ec0de82810c5e 0x87c028899c8c0f 0x186c04f801913e2 0x25c1d2401985a2)) (q (w 0xa6c14c83d7012f 0x111a1d2c53101b6 0x22a425b865908be 0x36c14c829d0b1e) (w 0xe9c4c085de8c37 0x1c5e1d48a968c97 0x186c37388570c96 0x14c43038415074a)))) (q (q (q (w 0x36c183830d0622 0xf1c0b043a58176 0x21c04585b282c3 0x111c0d484d0882b) (w 0x18dc0e14607889a 0x192e0308afe8c37 0xc4418683a707e1 0xa6c14c809701b6)) (q (w 0xc4457980db0a62 0xa6e06d830d060e 0xf9c21081fd13c9 0xa9442787f5101e) (w 0x13f427d88b487e3 0x10d43ff44218aca 0x31c2d5443586f6 0x16ae2088a4e818f))) (q (q (w 0x213c3fa87290715 0x1ca603188d88e3f 0x1f8e1ad83c50805 0x1c523f7c2d504d1) (w 0x6060af81810316 0x296a38ac1bd015d 0x128c21248b58b42 0x6f409b48c388c6)) (q (w 0xd9417880c691b3 0xbc63428692818f 0x1a1605b81af0519 0x20ea46ec06114d5) (w 0x104418a40498092 0x1404307491781d2 0x1fd410e838f0482 0xd5c546460f909e)))))) (q (q (q (q (q (w 0x149420988a292e3 0x2606232871c9147 0x234a4cec1b11239 0x13e24cfcab1156a) (w 0x159a4ecc4a308ce 0x6bc146824111a2 0x293e2a6848d157e 0x2b22474c8e91191)) (q (w 0x293a535c6d50d1e 0x14040674a4f8b46 0x15ac36a868f0836 0x290a347c54d019f) (w 0xd9c25f8245049a 0x15221b3c1bd04ee 0x6b40b846d5845a 0x2a361e6867a9517))) (q (q (w 0xbc61b182f11591 0x17ec55b85530c41 0x26b257ec63d0c6e 0x271c474461b8c36) (w 0x232435087e5022a 0x1d541d4896491d3 0x87c0f789288eab 0x2bfe1c98964938f)) (q (w 0x263c2e883550a79 0xf9450c881b0802 0x1d544c7c0bf13d6 0xbc2594c7510ebe) (w 0xf9405e81a7136e 0x1d6c3b1836313de 0x165c1158aad0872 0x222c3b28b290e9e)))) (q (q (q (w 0x2bfc3ab85310eaa 0x26de18284b085e3 0x1d742e3898f0e9d 0x1d943af875105e2) (w 0x1c52178c7551116 0x1c8a38ac7630d8e 0x1d7c40889a71646 0x123c3ad805905ba)) (q (w 0x213c48f8adf0eb6 0x19fc34084b7097e 0x1cd42018ad31226 0x1d543b1836305e2) (w 0x1cd43b181bd017e 0xfdc140405985e2 0xe2405049138b1e 0xd8c03080c50b96))) (q (q (w 0x247c35f85db0e6a 0x208c48943898d6e 0x1e2435f86b30c6a 0x1cd40de875506c6) (w 0x14c165491385e2 0x18f41b1895f0e46 0xef41e088110bf6 0x1d6c16e875f0ea2)) (q (w 0x12fc56f80bf164e 0x2bfc02c8913096e 0x1d8c0de87550862 0x4f2029c2f10e6a) (w 0x6bc087841b12de 0x13dc225848b081e 0x16622c84ef007e 0x132c4a283d51519))))) (q (q (q (q (w 0x1b52489c70d0992 0x164c178853104f6 0x1d5c02984591116 0x2c42029c76515fe) (w 0xaf4322805906a6 0x122c1dd88cf12b6 0xfc207890f143a 0x1c74489875b1022)) (q (w 0x1844f782dd08b2 0x1d94029874f0b2e 0xbc439a87551116 0x214064894c80b3) (w 0x256c48886ef0776 0x1d6c3b182dd11c6 0x155a36ac7f5109e 0x11441dd810f1216))) (q (q (w 0x1b54245890f0b06 0x2b7c1b189ef0a62 0x1c8c322864d0fca 0x14c3a7859700c2) (w 0x1d5457f87570eca 0x1643b182f10e6a 0x2b8c1ea867b05aa 0x191436a848b0b06)) (q (w 0x165c03089ef0e46 0xbc439a80590ec6 0x2bfc3ab80530e9e 0x2b7c3b2888b0eaa) (w 0x1d5416e8adf1022 0x155c096890a919f 0x2bc2c183bb0e3e 0x1f9436a86bd0916)))) (q (q (q (w 0x204432686451336 0x27bc16e875b1622 0x14c3a7859700c2 0xd8c17887350eca) (w 0x12dc3aa80590ec6 0x1af45064053919e 0xbac0af899b0ca6 0x11543e082bd113a)) (q (w 0x233c25b80530826 0x18402c876306c6 0xbc439a82dd1116 0x2ada029c7650eaa) (w 0x1d4436580f50bce 0xa9c15081150ebe 0x1adc2fc891f0b96 0x122c26f86bf0d66))) (q (q (w 0x1cd403084170eba 0xd8c02986c705e2 0x9ac2cb89810ec6 0x1663aa870d0eca) (w 0x2be3f2869b0a71 0x1642bf854b034d 0x1c344c0876306c6 0x165c13580530eba)) (q (w 0x1663aa888b0eca 0x3d638a8ad10d65 0xbc439a84a1105a 0x14c3ae87650eaa) (w 0x4b602c874f082e 0x12e438a838915a5 0x1d7426a8363037a 0x19ea175c0c50e6a))))))) (q (q (q (q (q (q (w 0x1bbc1e681d102ba 0x9cc1dd80c707aa 0x1c7422784630482 0x1c3406282eb0ec6) (w 0x1d54178873505ba 0x1643a780530eca 0x3d43b140c7825a 0x1643a780c70b26)) (q (w 0x1cd4029875d0eca 0x190a02cc75505e2 0x1d8c1b18a0b090a 0x1d743aa82f10e6a) (w 0x31e02c875b00a6 0x17e44ad89a30279 0x1bba07ac64d0c8a 0x2c441a68353151e))) (q (q (w 0x4b616e88110e6a 0xef41e08a331591 0x4b432280f50fea 0x1d4446485cf096e) (w 0x2a44072811509aa 0x1cd416e881100c2 0xd5426e40f58eb6 0x4f44fa8ac91622)) (q (w 0x17e442787f51336 0x3d435086990d3e 0x1d743a88547022a 0x1d94063859300a6) (w 0x1643ad82dd1022 0xbc439a875500c2 0x4b6064872681eb 0x2b2424587490b05)))) (q (q (q (w 0x19142e087f50d06 0x1bbc0618365069a 0x1d3c4f780f5025a 0xbc439a80530eba) (w 0x20443b280c70b26 0x1643ad875505ba 0x16ac1518a3281eb 0x1a0c24389f51592)) (q (w 0x17e442787f5118a 0x193432286430b82 0x1bdc1f3415d8822 0x2842e9884f0fea) (w 0x181418186a70b6e 0xf6c42889f483a3 0xd541ad82c303a2 0x3140ae8b110aba))) (q (q (w 0x1d44408806101ea 0x14c3ae82dd0ebe 0x1d6c3aa82f10e6a 0x14e06384d500b2) (w 0x1663ac83a712c9 0x191c273405380a6 0x3d608a8396818f 0x13e427b818d1515)) (q (w 0xb0c174415d846a 0x10ac197892c831b 0xbb20e8c0ff084e 0x44c441427380ae) (w 0x2a4a151c5051422 0x2bc37142eb817a 0x70a057c58b0dd2 0x231441182f195fa))))) (q (q (q (q (w 0xe265358420869b 0x14a1cbc3dd12e5 0x2b82029c3e505d6 0x12c1a443dd8a4a) (w 0x11542098b030892 0x50a1a4c52f0756 0x12e22384490096 0x2a9a029c05300b1)) (q (w 0x1fba02cc1cf04b6 0x14433441438a66 0x166c02c425b80ae 0x86010863a80b3) (w 0x50a0e9c2a103a5 0xd541fc414388a6 0x115c502442187c2 0xa4c1c544858826))) (q (q (w 0x2aec35a44dd8116 0x14ce44484de89cf 0xf8a29cc10f153d 0x203c4f2454786aa) (w 0x139c27045578fea 0x115c07c44e78972 0xcc415b40f98826 0x25641f3402f805e)) (q (w 0x1fd442782a5091a 0x66c1ab889288af 0x6f42f985cb09c2 0x8d40c181a08b57) (w 0x172e28083148343 0x36406d89a10e5d 0x129231dc7330b9f 0xa6c32a44a58a5a)))) (q (q (q (w 0x195606d872e8c8f 0x1eda334c38112f1 0x28233dc73f0f6a 0x24c32346c78176) (w 0x209c39f46cb8122 0xcd41988ad88dab 0x22740b4855e8663 0x1ddc09c89a0866b)) (q (w 0x7d414d41398942 0x8442968105042a 0x16be1bb85ae8ddf 0x81c20a837f07cd) (w 0x14402b85e50bd2 0x16dc1be838e840f 0x179631e86410bf6 0x159a26ec4dd0721))) (q (q (w 0x159e126827d02f2 0x21ca03ac37b00e9 0x10b432a40db81b6 0x171e29185c6885b) (w 0x22fa2f4ca810ca9 0x114c13446f78456 0x1c3629288c284d3 0x119201dc0db0075)) (q (w 0x36c42444658b36 0x1c56292873081b7 0x5a22dc47b08b5 0x6840ae40178a22) (w 0x68623e86b082bb 0x29da358c2a50e3d 0x14a4498471f8376 0x16e0dd805a8e4f)))))) (q (q (q (q (q (w 0x8a397cb170fb5 0x28942b64023851e 0x15b6046860e851f 0xe2c1c68a250041) (w 0x183e00586468043 0x14b443280fd0a0d 0x16842bc45078826 0x1eba399c4710e63)) (q (w 0x96c04f4735904e 0x19e61ad86788e93 0x15c02889c115f5 0xf041de80c5013e) (w 0x1d462db809a8e9f 0x25423aac09f00a2 0x14a42cd84a1126e 0x4416b82688a53))) (q (q (w 0x9a629784130e1a 0x89c13185a3050d 0x154045809c850f 0x13fc2b3860c80ab) (w 0x28a216bc1f103de 0x116c26f436786ce 0x166e41387b088b7 0x410f82d70445)) (q (w 0xa4c12d818c85af 0xdf41bf8abd13ce 0x2bac324809c831b 0x209c3dc464980ba) (w 0x1f9437287248e1b 0x1c32392c6a10d3a 0x31c5054759874e 0x17c43fa8a60818f)))) (q (q (q (w 0x7bc306848701ca 0x39610f82230a06 0x6f453984870c19 0x1d7625c88e88eb7) (w 0x2ba2f2c5e50595 0x17ca3afc1150972 0x1cac50147638aee 0x58c3e982108ecb)) (q (w 0x1b423bbc287051a 0x1c12368c84f0fea 0x1450447058186 0x104c303883b060a) (w 0x1f0620a89b28f6b 0xe341be837f11dd 0xc640c647d38722 0x22ec505839107ce))) (q (q (w 0x1a2c34988c51336 0xa4a3edc2a50822 0xa941c883e70646 0x2046585866a8fdf) (w 0x20d2416c7b30fde 0x20d626182bf163a 0x1e043ed882d1591 0xa9441a80610f66)) (q (w 0x115c3228992905b 0x1f7c0ec86f90f6e 0x3341318163051a 0x20d615284170e36) (w 0x18422b85d30139 0x104427a882c9093 0x13d6152855d0586 0x1c7c0bb85cd00d5))))) (q (q (q (q (w 0xf1c18185f914e6 0x3ac1c88483004a 0x1a5434987db1176 0x282c2ae833909ea) (w 0x19943d88061054a 0x1e043d988490f6e 0xeb406f87570a4e 0x176c363402585ba)) (q (w 0x9603080250c9a 0x943b685a31069 0x37c3ab852700c2 0x9616e812b075a) (w 0x105c01282f30f71 0xb741d680df0eae 0x1aec33540258256 0x106c281850107ce))) (q (q (w 0x9c42c1848b054a 0xf22035c0df0eae 0xf9c19c831906fa 0x22ec505855d0722) (w 0xf4c03586931336 0x1ecc3c087b90b2a 0xb741d683f3054a 0xce41e384f280d7)) (q (w 0x282c2ae83910906 0x176c4cd88bb095e 0x3ae15286950d26 0x17ec32f805b06d9) (w 0xa94505855d0672 0x25d4206405b878e 0x28437c80b706ee 0x18d42ed8823160a)))) (q (q (q (w 0x158c02d864d0c86 0x120c1dd85010836 0x184152839107ce 0xfcc42480eb0f6e) (w 0x204202dc7810f66 0x1edc2cf805b00c2 0x1ac16e83ad1092 0x1db4113802480b7)) (q (w 0x9606f875700b6 0x149c11385a30eed 0x10643d680cd04c6 0x1d5c04284170256) (w 0x16aa02dc76d011a 0xa9424681610aa2 0x1b5c3fa86b51336 0x1a4c45d84830d22))) (q (q (w 0x21c03080e480d7 0x1e043d987e50116 0x3ae2ed80610d8e 0xb20b0c37d12e1) (w 0x1d840b686c504de 0x1be44c987b70b32 0x1eb41e981890196 0x3ac20c82710c9a)) (q (w 0x214046805b0eae 0x18415284170256 0x2302016c7b9004a 0x5b620882c314ce) (w 0x269a0c4c5b7113d 0x9be53383c70a02 0x116430e85710cf5 0x103c297883b0442)))))))) (q (q (q (q (q (q (q (w 0xaf4030812b0a06 0x62401e80370f62 0x1a54335848302da 0x282c19c87b3005a) (w 0x3ac326855d0f02 0xbce152802500b6 0xdb406081bb0b51 0x197c179841b091a)) (q (w 0x62401e826f0bf6 0x1574241833902da 0x193433586951416 0x9402d80eb0832) (w 0x18406f8757005a 0xa9420b87b30f02 0x914521838a804b 0x106c349806b1176))) (q (q (w 0x66c2288293081e 0x43c15e803d096e 0x17cc243855d03ae 0x17c432286b514e6) (w 0xb603081bd091a 0x224a01ec0c5143d 0x25a202dc3170ff6 0x228a035c24503de)) (q (w 0x43c070866d02ae 0x247c497813d02de 0x18bc58f40eb80c2 0x1054469413d81d6) (w 0x2fc1f285ac82af 0x96c503828e82db 0x203c57d809f010e 0x1a2433f86350bb6)))) (q (q (q (w 0x15340b641bb9322 0x6dc09882e083af 0x3ac35b4131849a 0xd8c56f84b70f12) (w 0x19fc33c40eb837a 0x6ee06281ba83df 0x14f20f7c81d03dd 0x96e1ed86790a8e)) (q (w 0x96a137c50f0b09 0x12dc4fd425b817a 0xf1c1df883c851f 0x6fa0acc159144e) (w 0x6fe26f84e502f2 0x14ac02c816303b1 0x12d20ecc1dd04ca 0x95e13081dd04ae))) (q (q (w 0x1062130c5991195 0x2a0a179c26512a2 0x255a18bc3cb079e 0x114c2524319863e) (w 0xc64449431f8826 0x162c53c83910336 0x185441188bb0db6 0xc662a6860b0c26)) (q (w 0x2b0c1a284d914f9 0x1b6c3f5858b04fa 0x22b430a88230c5a 0x10843e9436d8c16) (w 0x3144c186de881b 0x114e49d862088a3 0x1cf2241c26300a5 0x14c43998a5b0832))))) (q (q (q (q (w 0x89c3cf83ad0726 0x209c3ce44878b42 0x121c257c3a7094b 0x12dc12b8880896b) (w 0x1b9c55585910e82 0x1fb433b896b0fca 0x1ef43e283ed0a9a 0xbac38642578f5a)) (q (w 0xa3212bc25707ca 0x95a0ecc26503b2 0x16840ec852715aa 0xeac1d4846f044e) (w 0x149c1138753096a 0x95e41387b683b3 0x764175c7a90752 0xea43db41d980a6))) (q (q (w 0x13661e1838c896b 0x61a272c67f1371 0xbe423986f7034a 0xa2c146823502ba) (w 0x168411581dd0bd2 0x234389415d88de 0x278c1908390830f 0x88430c8805109e)) (q (w 0x4544ef86030d52 0x153445e84130f62 0x91c07085dd0a4a 0x2bd44428a0301c6) (w 0x1ecc1e1808d08de 0x38e0f5815d0e7e 0x13f40f0837514fd 0x1b6c54a838d0df2)))) (q (q (q (w 0x184c30a85d91176 0xf0c093873f01c6 0x2340ae846f0b42 0x49e395888481c7) (w 0x209c38d84650bba 0x574071870d04d6 0x38e1d481d905d6 0x8ac0ee80d50519)) (q (w 0x1eac1e1808d0b42 0x12dc43740d58a46 0x182c22c803f1046 0x2344b088850f46) (w 0x1e8406a873d01d2 0x143429185250f56 0x1cf44df87a281ab 0x208c3cd415d81c6))) (q (q (w 0x93c123860b0632 0x2340c383c3110a 0x7861cb879c830f 0x61e3d2877d030d) (w 0x19bc07340e981d2 0x1f94407848b13e2 0x38437486e1158e 0x2b7c25b81870b16)) (q (w 0x2a7c08980e90f42 0x1e943be854d02ba 0x1cf40ec82eb01aa 0x14c40f040e781c6) (w 0x39c11584710a92 0x38c17580d50b42 0x77447240d583b2 0x1c72073c5a10456)))))) (q (q (q (q (q (w 0x1d943d040e984d6 0x1cf40f5808d01d2 0xbac06a87ab01ce 0x1eb206ac0e303b2) (w 0x3541d583a9145e 0x12bc3cf40e383b2 0x4a206ac0d501c6 0x14c41d640e3834a)) (q (w 0x3a61f287f281cf 0x352094ca9d1041 0x1414346415d8b6a 0x34c50183bb030f) (w 0x23429a85d3115a 0x174c282885e81a7 0x69604685351362 0x13c20ecc8d50341))) (q (q (w 0x67a0f0c4f911fe 0x77427c81e105f2 0x1e741d38486833f 0xbcc54f870c83c3) (w 0x149c56a87b1022a 0x16842bc8511044e 0x18c40558214846b 0xf943c8870d04ca)) (q (w 0x8d439f819f0916 0xeac2bc87ad0a2a 0x209c0f0846f0752 0x14c113852715aa) (w 0x35405b85a102ba 0x235206ac2eb0157 0x188c0ce415d86fa 0x6660cc84c50232)))) (q (q (q (w 0x20ec1a782ef05b5 0x62c00688b71356 0xc4083809502be 0xc622a84130a5e) (w 0x22da04ac5a109a1 0x67e0af819d89a2 0x19a20f0c5970af1 0x4e42fb41f983f2)) (q (w 0x1c5200bc0f9002e 0x12c27b40f98272 0x194a09cc4090097 0x12cc15b8427020a) (w 0x49416d83050f96 0x22dc224844702be 0x273c28341258826 0x8d622a841310ca))) (q (q (w 0x1342145c9390721 0xc14193809509f2 0x194c01a815f056e 0xd629289ab119a) (w 0x12dc1b18a4b0e45 0xb6e22a8413007e 0x216a07cc52501f1 0x262c3f042eb8486)) (q (w 0x247c35c82da85df 0x2a16dc6e30dca 0x13fc561400b856a 0x209c2ca87ac856b) (w 0xbe63ac87c485e7 0x1eb218cc34f10e1 0x211c5614321904e 0x102642a83fc86eb))))) (q (q (q (q (w 0x23cc13887e90749 0x2ad447343a58452 0x21a427e88f488cb 0x208c427821d07ce) (w 0x119455a862b0c5a 0xa941b1886b0782 0xdfc2d9421d818a 0x18d442788e707ce)) (q (w 0x1a2433f805100ae 0xd8c10e84011242 0x279210ec2a5018a 0x199c45d86910db2) (w 0x11ce126860288cb 0x141427e83750401 0x11941f343758496 0x802232c48d054a))) (q (q (w 0x37c3ce42b5856a 0xb2a243c6d50f5e 0x257c001863d15ee 0x176c411891f131a) (w 0x19f4340805700a2 0xf9419589210d12 0xe05e82a506c6 0x34a028c41900a5)) (q (w 0x1ac455240d3817a 0xf5c05d81fe8967 0x132416a844a83ff 0x14bc22c873085ab) (w 0xadc5848a0889e7 0x1c0fc44f5800a 0x20ec1828ae8800f 0x7e6209889d09a2)))) (q (q (q (w 0x1192268c59301f1 0x234246824b06ea 0x1196090892a86eb 0x21940a4802b09d9) (w 0x104c29788910a0e 0x89c52c414988aa 0x4840e3814a89db 0x13a627484268a1b)) (q (w 0x117c20981d10469 0x208c4be42358a76 0x23dc47d86cf021e 0xf0c0eb450f8a9a) (w 0x156c0fb872c8a77 0x7f4312868883ef 0xa9425983f90866 0x115c1c383f083fb))) (q (q (w 0x1cfa155c48d0556 0x10141a4438792f6 0x1154209852f0096 0x2924144404b87ba) (w 0xd9a144c80f11fa 0x6f400082770982 0x1234152855686cf 0x224c1cd828287e3)) (q (w 0x154c26084bf11d6 0x295c2c6858f09f6 0xed411942838002 0x8ce1a281a1107a) (w 0x1534152848d019d 0x165c113878e819f 0x14bc26781f88737 0x16f445143b588aa))))))) (q (q (q (q (w 0x1dfc12088b2880b 0xa9439e44338786 0x15602a82d68967 0x18ac36785d10fca) (w 0xdec1cc81e30cee 0x7060e086fc83c7 0x183a16bc2d90895 0x1c2c52b43998022)) (q (w 0x1b844f885f30eb6 0x430c85f10d6a 0xa0a2a3c1bd00c2 0x208c35e86630e16) (w 0x1934321899b0c6a 0x249a141c1bd0002 0x154c1d881130a06 0x135c4b881890836))) (q (q (w 0x41418a0b0aba 0x12fc2a387f5054a 0xdf436483c88763 0x425f83b1071e) (w 0x151c3fa884f054a 0x21c3f280e48763 0x162c1f386e90116 0x184000855306fa)) (q (w 0xa0c4b88a0a81cb 0x3942a387f50002 0x1dbc2a3884f0762 0x1d043cf87c30f76) (w 0x44c3b140e58f7e 0x1eec20c87428507 0xf261ab81888763 0x17cc505855d0226)))) (q (q (q (w 0x176c2fc85c1013a 0xa94000866b0cce 0x1eba20dc1bd00c2 0x541cc44d7804a) (w 0xd9c407802c802b 0x31c23e84bf06ba 0xa94000848d04ee 0x1234347402d837a)) (q (w 0xd5c1a182e4818f 0x16ea13bc6b50c8a 0xd7418183bf06fa 0x1914246827714da) (w 0x25b450442e58c82 0x6ea1b3c413024a 0x2c45141bb8786 0x5a445b400b820a))) (q (q (w 0xc2439683350abe 0x104c3238a0903ea 0x7d629785270f6a 0x293450887070bd9) (w 0x215c1f089f10733 0x18cc43a880505a2 0x247425b862b0c5e 0x3140de8adf13d6)) (w 0x1e9439e87a90f3e 0x281c0010ed6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,34155917994821205384306754),(3,5132058769976014935574129696735365),(5,8523427206229074026629),(8,119860593524871),(10,131956026753228),(11,5192923329948073398542924374155426),(12,127243353552982406831898656),(14,11474352250389262778388),(15,6247229765882245932743214602797062),(16,63145226128563981892316690497135018056),(17,6247229766788940270430939452162054),(18,963825851366449193),(19,846777897163235461),(20,8560118009301034123397),(22,609136319406684820800725852201),(23,13423386765),(24,69823915655399881393348757),(25,73753035317191153793925269),(26,39715473597214221067639819907768844453),(28,56631627259945),(29,9445872508951535935657),(30,1585335794821365825),(31,1071984270166999137),(36,74357498236005667501834391),(37,633898146676437118664979431584),(40,1026874047126208553),(41,1474612),(42,940931155360700581579487453225),(44,9335137994714264248482),(45,517249969098023308741178281742587857846316),(47,12101573059248096878609),(53,68723839295520),(54,7674638256168252850309),(55,35738154696712),(57,4612235513113841639501),(58,5839044646),(61,292766964349403144),(62,9445872508951535780027),(64,2550398984),(65,7748447760357436604563),(68,53330676514869),(74,1157556509699743918),(75,74357129229057803179671686),(76,153936527171616),(82,262463237744553761983627837444),(83,1139548706112372898),(85,132504104075336),(86,8117549265121833009292),(87,67077592113190),(89,292766964685094944),(99,4612194980716792586308),(103,563012082607030345),(104,51509735027119074660946957828498800644),(105,9445872431976862359593),(106,12952928328),(107,9076883578782177681577),(109,77380587638373577205080233),(110,9002839869819178000532),(111,55530236583977),(113,126456656355462),(114,326708959785735780295543714723261535985750),(115,16577724616),(116,53332488224788),(117,69823915200490682920214569),(120,881501563282706316697627066372),(121,10773348923201055662084),(122,56630687973417),(124,77380587593332083373179048),(128,794677),(129,1139543209762267200),(131,810742502202318980),(132,50582098542612),(133,1026915284316102788),(134,4706083584322330994628697534021797),(139,13208332681418425835527),(142,519971729674294539185082517045668797816838),(146,343045504566678583783684559111466365026472),(147,434212),(148,8389402677),(150,9445818439364976771217),(152,37783433323410446352719904),(153,11207442440),(154,169328347856932),(156,42540285934638844825996185865129762977),(158,8523427126505017573417),(159,1333127614860394513),(161,1085494519158989007),(163,73751411787513494880026761),(164,1040457421427220649),(166,508963389050642505),(170,4990064567963310287404148496597126),(171,32038969451239472898416646),(172,63140865378316080824322469980528975931),(173,62129319952425),(174,33551491897425698708996140),(176,2515298597341762042041812239589442),(177,73752887558569537844977832),(178,1112492474403037348),(181,197370726719591),(182,67076719607873),(183,1333105625097642020),(184,102266259734690),(185,13577312605488510509093),(192,9445818460808271995045),(195,50580957691924),(196,30830781591473530024927238),(198,487338849928801524487256429595160413224964),(199,14094924823110485860390),(200,900799097895395409),(202,1657386790648406055),(204,15681344921750932439087),(206,609139043437913678974645813416),(207,609139043437913678974645805224),(208,33854018585804027250196524),(210,563003283292323872),(211,549501283859177552),(221,4612194978516494204993),(223,61146779990770190921103793021832724496),(224,8855193839287182606368),(225,886463599641378489965073776712),(226,277330607474187983474303238160),(228,70124486727690471911596168),(232,5111771407403501709985381642215557),(233,1531277205123473481),(235,68725987049537),(236,2271904725501417417617634327117868),(240,1139545961225789621),(241,4612163447821343137833),(242,32644723813294625893433412),(243,563012082741321798),(246,6913007703),(247,4612140935321234251808),(250,343044507402270544211357808813717276639364),(251,9335092958719131476115),(252,344406633953230221529427173151618998059176),(254,250093207855174731295588098101),(255,1004338455058489364),(259,12545105580343551344649),(263,1139543212245450936),(264,846777897163456660),(267,74659729681887830950191268),(269,15680241429891399680048),(270,2292174759029923200943065368272916),(279,20804247611),(281,37726371511525987513354182232515752179013091967020),(282,636377351374798795737094594729),(283,508960090381361169),(284,47833453690900),(285,9076897086833086128283),(286,14020088513050473570349),(297,37480611406061045989883948),(298,9076843046386605293731),(299,16107880560),(300,106115557081250),(301,12987768894067814506562),(303,5192923329041194570882719658877090),(304,76473450493253093336817872),(307,60479649742880),(308,8892371100950639181959),(310,103915996954786),(311,9335178530961013309619),(313,1477224663142137861),(314,1573055),(315,15348200035463169908804),(321,40135395975175),(323,1013416031782609056),(324,15385625014890159374396),(325,180875837341716),(327,25637544033),(329,3911083585281550499844),(330,8523301086745326813319),(331,887298196832829572),(332,896305396087570564),(333,80273342496881),(334,124804368744580),(337,45632484278279),(340,1657456611449118793),(341,126035128889805806980595765),(343,30225949719762040749342724),(345,8560320698774204096645),(346,940927521757171778295085572116),(347,112163609419908),(348,125357748953220),(349,125358017388676),(356,905303798443966550),(357,12027736550504854511622),(358,127008627089607),(359,72846340853387245947003015),(360,3449113),(362,8892375605649576943782),(363,8781695141207319298183),(365,115763170655249240875933704),(368,14020088513049668362285),(370,566297651719807640858208550351626356424770),(373,169329153237045),(375,9298239938639344181301),(376,34897343578491753037052001610801300593439343706178),(377,141304224464992),(380,16912449632),(381,574473094674898860917516206212),(384,9335137996365948010692),(385,15053020595190753755202),(387,923326993851793540),(389,508963389251911712),(390,932334193106534532),(391,508963389251854368),(392,986377388634980484),(393,279808000370424893023302664236),(394,30528992813381748808515604),(395,9335065932723589333078),(396,131406740643974),(398,1139545961830088888),(399,1085494519158710445),(400,15034138720),(402,126034501605920164077404172),(405,23623114832),(408,127008962617485),(409,633901773785977887723682726069),(410,9298289548613520146631),(416,486445391383273513),(417,1657386792527716423),(419,2629913),(420,633897239723808981262551138464),(422,4605257709405457075418461952541329095368704066),(435,343045504566678581970258927185928920826024),(436,56631157473327),(437,2271892346101135253292025345753104),(438,3445635294629318863352165791495640468360175660),(439,77380144830928721678827695),(442,4612194980715517452341),(450,119861130453138),(451,117659019485224),(452,4612172463818771497033),(458,4501501001627026997318),(459,8389402711),(460,479164097896708586432722229940440239702034),(461,9335079442971306139816),(462,139104396042424),(466,76472491005821440687480897),(472,8412724203445163950166),(473,5192923329947298464132501670740128),(474,5132043913184570748964880701096104),(475,74357940935341591244529842),(484,2292164850975546798538396910395398),(493,193520556793888),(494,140752992379064),(495,4612194981814492168240),(497,1585320400517718048),(499,1531279404146696212),(500,945823973447362953717261746220),(504,15385147569556372922428),(511,12581116359116990316576),(514,73753035326200004061274276),(516,495449291633688608),(518,871612550262721600381547347974),(522,222655533981702),(524,1026920227353051177),(525,844309262710624162638400593961),(528,1585320401323024457),(532,1062977070777794724),(534,139103590449315),(535,14610384314611744227394),(537,126037305911864475387699268),(538,47833453920309),(540,1139545961829695657),(541,1612349146650976263),(542,495449291633590304),(543,77380144848956314797605031),(544,131957436063918),(545,35737349390356),(546,14362869824),(549,1071984270166769830),(551,9335137994716076212392),(552,4169401060404647960636),(553,14094924823110016024646),(555,15385147569556372922388),(557,61147003104704680988952183158996320300),(558,1720442134777831503),(560,76473118411300978417803400),(562,74357830281905344559308969),(569,123617277219031559224901678),(572,1878056574850138165),(577,12953559092),(578,1040457422433755271),(579,8412679177894250594357),(580,238049166696480),(589,13429734148748914294828),(590,13429788193594314162220),(591,13577312605488041173069),(594,14362935368),(599,15101132872),(600,1080994217999302828),(601,900812291229392936),(602,131954885132374),(605,508942495577907220),(606,1612350795918622767),(611,13503521126143398363185),(614,8892407117650882560162),(616,9335137995816191983784),(617,131407076245678),(619,1026938368556605481),(620,1531292599292936212),(622,102762605791361158047367174),(625,131957436039345),(626,27918082140),(627,4169450606049742061616),(628,636374933560089085075470958756),(630,106115020128404),(633,132506654875829),(634,41875631349641538574489916205534871687),(641,594281042772682978825973596232),(643,70126220964844823924514948),(644,309519165997544756919495245870),(646,70126220802706440843501732),(647,609136625549358388037751898162),(654,70126220933327874010955926),(656,170428396429350),(660,76473450452700903064961188),(665,1616854396015837264),(666,18790916128),(667,29058572320),(668,11208204385),(669,8389402689),(670,693278461854797997441634811936),(671,18610672720312785016853357643666948105),(673,6287809447624055307756441291833388),(686,1477220814650114089),(691,14020966716627682336813),(693,14020088513050473963612),(694,126039962567322489535889461),(695,92368641007625),(696,3481897),(698,77380587552798587014054061),(699,2433062),(700,1153056760107901109),(705,1153060608667254972),(707,169328817643570),(717,15436791910),(718,9335151503314123161762),(726,549492487162134560),(727,9445818456959444811921),(728,7140101458947501041643905551245344),(729,1823994134176776196),(730,1318965),(731,224854557237254),(732,7748447747163028619411),(735,1751958533056086060),(736,3481929),(737,1099005867796832419),(738,1657386791655301168),(739,139103724642473),(740,8389320786),(741,30528439411059537521967124),(743,139103724937379),(746,15089945617330784911409),(748,3514649),(749,3547417),(750,8412679160296561352741),(751,1008926177124515936),(753,3547423),(754,56494340008842674472850417184825425926),(755,3252517),(756,1044941228771451043),(757,9334881263145949929620),(762,56630687899689),(763,9445872513900143747292),(764,3547433),(765,14499618272979467206722),(766,6896326306411387118469117458792468),(767,7748152847443435870651825453908012),(768,1612349146651058246),(770,14942340130748496445506),(771,74357793388417197140459718),(772,7748152847443694201630051052929068),(774,262463237744544753136515039236),(778,3547445),(779,564567155771016743521914978452),(781,487302628465916385529830490323858858819628),(786,238050777505852),(788,1026900988382969956),(794,3547457),(795,3252551),(796,1153055660529164457),(797,127008962273404),(799,900800198816596040),(803,131951194325124),(804,508946894630846481),(805,153936527269929),(807,864771401797632064),(808,1134987379439861884),(809,604186074354943536044875022504),(810,1966243),(811,963850593599782998),(812,1035908187637710950),(813,1008886589873487968),(814,563012082741289047),(818,1099010815733539000),(822,127008962560166),(823,1711436585125765173),(824,1720443784716410974),(825,15089914069593136472110),(826,12545173129389287055380),(828,1585320400316342304),(834,9445602263833814376481),(835,1657386792661942317),(838,50583038066708),(840,3481957),(843,20871856238),(845,3449191),(846,3481959),(853,8892371076208741654664),(854,1612356293946564646),(860,3481969),(864,1860053722890649650),(865,3137586),(866,140754468692149),(869,131953543258246),(870,25637544058),(872,1878056574849941524),(873,11438080307375241461781),(874,14362673192),(878,3137877),(879,12987016787981905764417),(885,9002857885867424759941),(887,69217939977471082215030897),(888,12886081569),(889,125359158239381),(890,73751411801025943365296276),(894,35737349439520),(895,9445602263833815416977),(896,126037453499358650271760457),(898,1134986279256858657),(899,1585329197751574560),(902,16913186940),(903,462804790350093479192495440965841130143748),(906,9445872508951536042152),(907,981902930092851272),(908,604186074354943536046485864645),(910,1139543212245450940),(912,1878069772278186061),(914,2941038),(915,5192923331761462132468469508546741),(916,70126220762169645747806343),(917,2531381),(918,1126026915805282482),(919,42540427923887284501318277863484997820),(920,1108018015055126709),(922,15302574180),(925,414368551261077512),(932,14647975842557651582994),(935,693278462113119969567490719809),(936,1842126183651868678),(938,1842126184121909280),(942,62129320009769),(943,67077793439785),(945,40135395975206),(948,1603372183831986244),(959,126037453499358650271760452),(961,1878038432035807252),(963,77380255475351715889053792),(964,13577312605486631624745),(965,563000534983155732),(969,945862663575195233759448121438),(971,1139543212245655733),(972,887308094182588581),(979,70617752574672206583436846660133158978),(986,41875671944174631588166372946561515688),(992,262463238002862224961412702214),(1001,102762605791361157845647366),(1007,77378373745327715944513681),(1009,12987070831176427577376),(1010,3547447),(1011,34155733495842073737429012),(1012,846777897163497605),(1013,25636610142),(1015,6896289168210392970453460357005316),(1016,9335137994716478775460),(1018,3416421),(1019,34156213174253781957345348),(1020,1720561982014783508),(1021,208915598770267),(1022,28790497367),(1023,20670021685),(1024,981897982156251301),(1025,61147003104704680988997221355635703874),(1026,3383607),(1027,2547993),(1028,3355705364),(1029,434208),(1030,25636610145),(1031,3416445),(1033,508963389251969097),(1034,37783433323428041827393568),(1035,77380144655275690485457056),(1036,210014909112423),(1037,3383390),(1038,229256563826765),(1039,77379554359465331444269218),(1040,2539573),(1041,3383679),(1042,3137917),(1043,87),(1044,37783433377478385121067088),(1045,27716862046),(1047,141304223498304),(1048,141295566454848),(1049,157236471537678),(1051,13429734148748914294845),(1052,238050777505840),(1053,74357498236005667501834374),(1055,68725651284021),(1056,3137889),(1057,32038895677780574549164076),(1058,549490835948273696),(1061,307042076661112988414421516332),(1062,1878056576125386825),(1063,3416405),(1065,563010433071169568),(1067,3514721),(1068,981897982156013608),(1070,1112492474403037332),(1072,210022761750653),(1073,1927609368179343420),(1074,1040457421158785193),(1075,3025572302003441532948),(1077,3579082725450399875092),(1078,6510092341),(1079,25636610158),(1082,495447640419729440),(1083,123157382692885),(1084,2629943),(1085,21542354982),(1086,292761466791313440),(1087,9335137994714465509540),(1089,18858000422),(1090,20669964324),(1091,1724940787072729168),(1092,3023207),(1094,1400679964164792358),(1095,549499634591768623),(1096,1153056760107802793),(1097,262470492037476332793191841836),(1098,846777897162416149),(1099,1098981675520925843),(1100,60479649620016),(1101,9445872513898734166197),(1103,15053002578593220976646),(1104,1153060609606779061),(1105,127008962543780),(1106,563000535318757408),(1107,563003286044246048),(1108,210014305050718),(1109,1603338098971279396),(1110,3416373),(1111,139104395829429),(1112,900782054793936963),(1114,1108018014853800120),(1116,9335151480773329436820),(1117,3514709),(1122,3383655),(1123,131953475846165),(1128,209465354625127),(1129,1819512527466643500),(1131,13134644792563807584292),(1132,10920981434130827100196),(1133,8523301086745796616327),(1134,1333122119449780260),(1135,1085469776657326242),(1136,4949482416688577839821780371325020),(1142,9445872502353861918882),(1144,169878909059104),(1145,139100570427539),(1148,14094753691269427855407),(1150,1878069770264805436),(1152,34156213174254881670037540),(1153,34156213174251582665654304),(1154,7121289990348647751840),(1155,11364509455475414466564),(1156,2398292924906894262280),(1158,2793783),(1162,21475369020),(1163,31133566403653505653219348),(1164,1265570875697807428),(1165,8892159402078050238597),(1166,175928370536496),(1167,3449161),(1169,3137589),(1170,68727060881461),(1172,37480611392548597437677612),(1177,563003285909766176),(1178,37783433305410893599178784),(1182,9335097462319832735908),(1183,794711),(1184,3023129),(1185,262472608284849956897687650308),(1187,1261048032200392721),(1188,20804182054),(1189,9076843046387410583663),(1191,23690428510),(1192,9445872513900143747260),(1193,18791014408),(1194,1878228099939205158),(1198,25569501281),(1201,34156213124698790678626336),(1203,68725987049552),(1209,8389378135),(1211,208915598770268),(1215,9076843046387410083975),(1218,51682885140488),(1219,1026930679088717888),(1220,1022420481855627428),(1221,68725986828341),(1224,12987016787981905764384),(1226,1022418282630906004),(1227,4612235516959917572128),(1228,8892371100950437871782),(1229,3514697),(1230,1441205211434967081),(1231,435579043897374346502137561992874783219744),(1234,1477224663142154281),(1235,1531279404817858633),(1236,77380144848956865694212241),(1237,1062977070778040516),(1238,1783483730447679532),(1239,84936484700359673432580116),(1241,14905446628855839596585),(1242,41875631369449486008200255760758186148),(1243,1080994217999327404),(1245,4362387464),(1246,14362935393),(1247,68726389743657),(1249,9445818460804647592017),(1250,1477234008990973969),(1251,93696326290079140104486956),(1252,186926976696388),(1253,5132024103121443053809331965591684),(1254,123314344747337198942650434),(1256,1711498158918287452),(1257,851279296895164548),(1258,463906498968625184),(1259,108210667235642776568061984),(1260,77380144817418472820965545),(1261,1139516820946182196),(1262,12101573072442572193860),(1263,67077121941551),(1264,304565289076457720656460890156),(1268,1139543209761308724),(1269,6510305312),(1270,15034024023),(1272,2539539),(1273,210014908571687),(1274,186923487027268),(1275,6174277652),(1276,77380587498728999716487330),(1277,25636487265),(1278,9335097462319832539309),(1279,3579091739247663906836),(1280,1612350795918647366),(1282,8560329705974398263431),(1284,5111771407403501709985382984646788),(1285,1477236208484032553),(1287,1153047412111483049),(1288,153934379614215),(1289,153936526999559),(1290,3137817),(1291,8389402650),(1292,2891870),(1293,13134644792563942072388),(1295,1585335794821365792),(1296,1711436585461653564),(1297,491573),(1298,208915598762076),(1300,1711436585461653596),(1301,563012082607071324),(1302,210014908588079),(1304,27716960366),(1305,307042983687519092713074475052),(1306,126455716831366),(1307,307042983687532610109160570929),(1308,1333156202162733064),(1309,210027525054511),(1310,35738154696724),(1311,20804231206),(1312,75566387153120553030008978),(1313,309517049787010571166598676524),(1314,20804149295),(1315,1153060608667295932),(1316,127008961830981),(1318,153934379614213),(1319,557131355138339993354840629349),(1320,1603340847884836932),(1321,532533),(1322,3547174),(1323,25636356155),(1325,1153056760712175800),(1326,15053020599040051101762),(1327,14094897806459651350560),(1329,108312969494662),(1330,1441220604597854240),(1332,609134207218054320003948789910),(1333,1715930838569099337),(1334,812187196989031197201966637124),(1335,1153056759906500777),(1336,963883583378350217),(1338,270245118056071188),(1341,25636487227),(1342,2271899778577775274351287710793772),(1345,981902380337037398),(1346,9445602263833815416865),(1347,1387141674538803220),(1348,37480611406061045989883941),(1355,981897982156275784),(1356,9335137996365948010660),(1357,56627600556040),(1359,8389402662),(1360,4501501003276764282912),(1361,1720513061935964326),(1364,8892371093251171860631),(1365,20804591657),(1366,1153056759906574505),(1367,210015110439015),(1368,1441187618040913952),(1369,24092491814),(1370,14942340134597927993410),(1372,227057540669543),(1374,108210962383546307593183300),(1375,563012082741321776),(1376,1612420065151172646),(1377,14020088513050138124341),(1378,4612194984565821636688),(1380,1603340847884836937),(1381,1603411766250586180),(1382,13208377720165357969481),(1383,210014305050721),(1387,7121298999747529801873),(1388,129757876101316),(1389,103910358917173),(1390,118208774864936),(1391,130857387728993),(1394,4501514520123564343376),(1395,99441085467836808428224580),(1397,1477242805083996177),(1398,1878060425154437193),(1399,1531279404817784852),(1400,1481743657945833545),(1401,119861130412236),(1402,169328817643540),(1403,210014305001551),(1404,29058400276),(1405,153938137980948),(1408,193520556802128),(1410,1441187618913329169),(1411,8412679167448890220630),(1412,72846230258488446756913284),(1414,8412679160297299820596),(1415,53332622934081),(1417,869298094323679380),(1418,3547189),(1420,563000535318700064),(1421,170431214952489),(1423,21475369008),(1424,29058670640),(1426,186923150901267),(1436,1135039063399170237)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2689477 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163c48e81b7133d 0x1764411863314f6 0x151e06280010ba2 0x4f204cc0c50132) (w 0xa3a09ec7c3037a 0xa3e56f806105b6 0xb6e37485db12a5 0x1f942ed880f00a9)) (q (w 0x162c37486e10c6a 0x209c39f87b30eda 0x199411484b70a9a 0x1560298527075a) (w 0x104c29781390095 0xbe402a859f08aa 0x19942cf822901f2 0x1561d680530a4e))) (q (q (w 0x4e622a84130809 0x82439683350f69 0xd9c18483850272 0x8a40aa800d0a4e) (w 0x101629784550826 0x12ac1e7820d0b05 0x156457943cf927a 0x15464fc8581099e)) (q (w 0x15441e585731481 0x228c56c8209041a 0x10144fe83cf056e 0x149c0aa800d000a) (w 0x115429782550826 0x32c0e042098452 0xf4c1a440b7816e 0x104c224810f016e)))) (q (q (q (w 0x15141048125088a 0x149c22a8229075a 0x2b205bc52f00a6 0xcd41c2872d0416) (w 0xc241988139001a 0x1ed409283670632 0x16542058407046a 0xeb402a80b707ba)) (q (w 0x115402985270a5e 0x341d58320801b 0x15608789ba801b 0x1154209852f0892) (w 0x5243a0879f00c2 0x2b61d383a900a6 0x12dc2a682db0b15 0x1e7c03082f9015a))) (q (q (w 0xea402981490e82 0x134409e40ad874e 0x1e7c3b78741015a 0x341d383a90292) (w 0x1b4c1c8400d80a6 0x213c0b780e101ca 0x193432287e50bf2 0xa941c985270862)) (q (w 0x9c43e181bd0ac2 0xea43cf876f0e82 0x14c1d3800d0f76 0x106c14185e4815b) (w 0x1574505833906ba 0x10c43a081bd015a 0xa943df83930002 0xea43cf87c30ede))))) (q (q (q (q (w 0x2b600683a70f76 0x2de02980370749 0x32e17683c90139 0x13ec207894b0b15) (w 0x32c02b820701e2 0x1f943fa85d90dd2 0x10c411186190c3e 0xe4c15e82a50002)) (q (w 0x13f434b821e80af 0x21445c40e58a0a 0x12dc072838f01e3 0x43c226844b0a3e) (w 0xa94293852f00ae 0x8a409583a90f3e 0x2dc15e805308be 0x47202bc3a70f86))) (q (q (w 0x88c10f80cb09fe 0x176c41189f10002 0x15c33586610fca 0x1e7c15283930862) (w 0x1f0c05b812b0752 0x1da44c44057874e 0x9c41d28a05081e 0x1e7c15286450fea)) (q (w 0x8a422f83a9074e 0x103c3b440b780a6 0x32e0918a05029e 0x32c0d78b210d29) (w 0xba402683a50e52 0x2dc57580570df6 0x1f0c056845f0452 0x1e7c152876f00a6)))) (q (q (q (w 0x341d387bb0752 0x177c02a82d480af 0x1d0403088af0d8a 0x11641ce85930452) (w 0xea43cf805300ae 0x112a02ac3a70ede 0x293405240578266 0x299455889f11422)) (q (w 0x431a87e50bb6 0xaf425b8056814b 0x1934374855d0b16 0x2ec2a68131014a) (w 0xa943df874100c2 0xe9c3dd83a90f3e 0x1bf202bc45905f2 0x5640d0819b032e))) (q (q (w 0xb843f5858b068a 0x153400086db0dd2 0x51c0428946815b 0x1ca40a8851f0df6) (w 0x1fa432d8123140a 0x9fc0d78241112e 0x2b431a85db0502 0x8a405d87bf0862)) (q (w 0x149c26a845900ae 0x1eec1d4879f00a6 0x224202bc2f9074e 0x169c3a080ad88be) (w 0xbe43b7852f005a 0x1eec02a80570f86 0xe9c1d4879f0ede 0xc84016c00d00a6)))))) (q (q (q (q (q (w 0x235c120889480ab 0xa943fa83f108ae 0xb9405d875480af 0x19943db80570ba6) (w 0x94152873f0452 0x209c3ce87b30eda 0x14c29380010862 0x2b439f40b78756)) (q (w 0x1654413879d004a 0x14c29780b705f2 0x3402a87350756 0xe9c3b6400d805a) (w 0x135c3ce40258ede 0x15629780ac805b 0xbea056c26d00a5 0x1b2a05bc441060a))) (q (q (w 0x32e06e81db0e52 0x157436580370595 0x32406587410c2e 0x2bac21786fb0c6e) (w 0x31c32282770776 0x15e4418848d00ae 0x149c000852f0862 0x105c3df822704f6)) (q (w 0x1eb41d4879f054a 0x98c27987c3104e 0x115a065c00d00a6 0xe6c27682f9010a) (w 0x1c0409f83bb01c2 0x17c32686450bf2 0x1d040b187df0df6 0x89c293845f0a82)))) (q (q (q (w 0x1e7c15284170caa 0x1f0c41387ad0752 0x34029826309e6 0x112c022864680bf) (w 0x6ac0d6807f00da 0x29b4482828506a6 0x1bec31b80c9039a 0x191413b8aeb085e)) (q (w 0x20c42468057018e 0x225c02f85790196 0x4297843104c6 0x1efc113827b0a4e) (w 0x1eb41d4879f054a 0x3427987c3104e 0x2ce4108405f80a6 0x4140198139084e))) (q (q (w 0x1ed41cf82d903ea 0x11540a4859700db 0x17c3dd87870826 0x10c441387ad0752) (w 0x13cc11385270a5e 0x1cfa02fc053001a 0x18e41ee8827005a 0x17c2d183a70756)) (q (w 0x14c293800d044e 0x14bc03683ac801b 0x13cc00683f30a4e 0xf742cb84550826) (w 0x1064016c053044e 0x14c16e800d0256 0xb400183b080bf 0xfcc00084310e96))))) (q (q (q (q (w 0x14c27982dd001a 0xd8c3f0405f80be 0x2f41f2826710a6 0x48c16c844b096e) (w 0x98c44b87e90c8e 0xb7400683f3075a 0x171c22f84f3044e 0x209c02f80530a4e)) (q (w 0x341f989ec80bf 0x50c534406d85ba 0x5c429381f3076e 0x2b7c2658053063e) (w 0xfcc1d682d90092 0x116429782dd001a 0x1bc404040498826 0x17c05480790ade))) (q (q (w 0x226454f877a80f3 0x8542a2843f035e 0x12428c823f00f2 0xcbc193810f008e) (w 0x25fc008866d005e 0x116402f82d904d2 0xedc13684b70286 0xfcc1d6852703e6)) (q (w 0x14c18f817105ba 0x104c0068adf0996 0x8ec04140118a5e 0x20ec1cf83a30532) (w 0x7cc1db800b0022 0x1164293852f02e2 0x50c029831f0826 0x132c16e83f3075a)))) (q (q (q (w 0x228a005c00d15be 0x2406c85c3056e 0x116402985270016 0x28b4140400b85ba) (w 0x17442ec88230c66 0xf8444983030eaa 0x22942d6824d048a 0xf0c2a681ef13d6)) (q (w 0x1cdc3a3874d018a 0x400584190e86 0x1b402f800d00a6 0x174c4aa85d08017) (w 0x28ec29089288023 0x208c140827f02ee 0x19f431a87e5064a 0x19e41ad86890cfe))) (q (q (w 0x122c00887550606 0x43c1dd85170afe 0x132416a872f088e 0x27ac2598337059a) (w 0x10643a188590e8e 0x9c445786c5018a 0x158408184d10b26 0x14bc22c83ad0016)) (q (w 0xfcc02985270002 0x17c03682dd001a 0xa8448f8a6c8017 0x264432083030d02) (w 0x27ac000874f0eaa 0x4657b8363018a 0x19e40da81b90a85 0x18cc344828104fe))))))) (q (q (q (q (q (q (w 0x2bdc00885d90bb6 0x27ac00088051046 0x27342004011818a 0x174433e87550cf2) (w 0x1d2c4f583630022 0x4606280010e8e 0x1d54508889f05cd 0x1a2434085db123e)) (q (w 0xbf433c835b0542 0x3ac25b87d90132 0x4420c806115be 0x14c0008431018a) (w 0xa3c20c4011801a 0x14c00887370ef2 0x1b4005800d00be 0x4600081ba8017))) (q (q (w 0xb6441186cd0895 0xe4432786610246 0x14c04280930122 0x28c50b402f8a9a) (w 0xe7c16c829d0b72 0x35c232891b1552 0xf0c01780dd0242 0x1db43bd8149130e)) (q (w 0x1b402f82dd0a4e 0x14c114852f0872 0xbe006800b08be 0xa7444b824100dd) (w 0x1aac48d804d008a 0x149c09080d708ca 0x31402982290a5e 0x34005845f005e)))) (q (q (q (w 0xa7409182d6808b 0x20aa023c45f007e 0x28428e85d107ae 0xb640a8804d0082) (w 0xf0c08440418246 0x1043148651054a 0xeb402384b709d6 0x37404280930122)) (q (w 0xb741f98527008a 0x8a429784391122 0x117c01780c500a6 0x2b7a017c00d0016) (w 0x149c20980fd09d2 0x14bc0298891001a 0xbe005802f08be 0x1163658a050759))) (q (q (w 0x191a024c2710b4d 0x29c42d382d911e6 0x133c014844d02a2 0x11406e81210346) (w 0x11602482148053 0xeb402081af0885 0x147c02280850d96 0xfcc29384b70052)) (q (w 0x2244114805f05ba 0x2c22f852f00a6 0x12600680c5005e 0x24c04880470759) (w 0x11400683f300a6 0x149c024803f0a3e 0x17c16e800d07e6 0x14bc02988910452))))) (q (q (q (q (w 0x116017800b08be 0x1143bc80030ee1 0x17c00680010862 0x2b7a001c02f00da) (w 0xfcc29384130052 0x8a402f82dd001a 0x117c29780531122 0x9d4001802f0016)) (q (w 0xa401f400380be 0x224411482348017 0xa622f852f00a6 0x14c583841915b9) (w 0x1ea2017c003001a 0x132c053403f896a 0x2b7c31d831f0e4e 0x164c114802f0826))) (q (q (w 0x209c01f8459073a 0xc00680530ac2 0x1c341d487aa807f 0xc01f853b008b) (w 0xe5c0224049801a 0xea43b6800d007e 0xc06a80490ed6 0x71c05b8094807f)) (q (w 0x236c03282d30896 0x1fa41d6829b0246 0xfcc2938263112e 0x8a401f84d5001a) (w 0x117c29780531122 0x17e25f85088093 0xea43d083c31455 0x341f985a70092)))) (q (q (q (w 0x14bc02988910006 0x13542b0802908be 0x1b9c2c54029807e 0xea43d240498a9a) (w 0x2934149406d8f66 0x203c16880211422 0x31448e862d0c5e 0x124c10d86828043)) (q (w 0x19aa037c70706be 0x6f403780211072 0x1cf4016876b018a 0x2b7c25b8417007e) (w 0x1b40068029005e 0x1d4203cc003104e 0x122041c0011422 0xbc56f84b71176))) (q (q (w 0x1264138029001a 0x3140de806f0041 0xb4c29c866c8043 0x89c13188970c8e) (w 0x1cfc02480210eda 0x149c03c83a90566 0x105c01f84d500a6 0x2b7c25b84550826)) (q (w 0x1b40068029005e 0x1cfa010c003104e 0x4e2024c73d0752 0x20ec1a780151472) (w 0x14bc01b804f0226 0x104c26a80530a4e 0x1240178adf08aa 0xebc00188270052)))))) (q (q (q (q (q (w 0x3401f85f10042 0x21c045870e80df 0x942048c4d900f3 0x24e31388d3133a) (w 0x210c08881b3026d 0x12dc53d409595f6 0x105407080948133 0x125421380990126)) (q (w 0x1b643fd85690916 0x1b8403780911176 0x431685d30be2 0x105c01f80530a4e) (w 0xbc56f84550826 0xa4024806d001a 0xdf417f8003104e 0x1fea037c0210a9e))) (q (q (w 0x213c40789f51492 0xbc006802100de 0xa8a010c8270052 0x21ec049406f817a) (w 0x262048c0010c1a 0x1bc20a80910d86 0xe44282837f0116 0x125456c829f0716)) (q (w 0x1b456f80010916 0xa2442780030092 0xfc4138029005e 0xa64078977001a) (w 0xa433f83e107f1 0x3401f802106b2 0x17fa010c00d0786 0x2bdc0dc81b509b6)))) (q (q (q (w 0xf6c38384030502 0x19fc3168001018a 0x115401740298dc2 0xb4281406f88be) (w 0x135400683f3005e 0xea40018827007e 0xfcc293800a805b 0x2244114803f09aa)) (q (w 0x14c2e3800d0a5e 0x84022882700de 0x3c4074400b8006 0x1dac062800b0a3e) (w 0x149c01682290b8e 0x84022800d00a6 0x1372005c3a90006 0x28445268707055e))) (q (q (w 0x2014168885713e2 0x18ac317863307c2 0x6f425b828110ea 0xbc024841715be) (w 0x1db4014884f018a 0x14c037800b03c2 0x114413806d0a5e 0x3401f80030042)) (q (w 0x24609081c88117 0x2141c685051011 0x1a404882710dea 0x213c11b86f90116) (w 0x1b429385450052 0x1db4062803f0f3a 0x14bc029806f03c2 0xc0108045104e))))) (q (q (q (q (w 0x22a005c00d0016 0x2e029800b00aa 0x171c2cb83dd0735 0x2c1dd8053044e) (w 0xf840418a5c8053 0x3140de854710ea 0xb456f876d096e 0x1b401780490782)) (q (w 0x2c0018001104e 0xb6014800d007e 0x219401582f70a0d 0xc14271402b88c2) (w 0x3c407b80410962 0x145c28f89890b0a 0xe943f48a05008e 0x1dac062827111e6))) (q (q (w 0x13541f98527075a 0x34014803f0776 0x8a4001802b0016 0xa6029802d08be) (w 0x145c27189b70b09 0xb4c07b844d0896 0x191c091829511b6 0x14bc13888f30fd2)) (q (w 0xeec01f84d50a4e 0x117c114802b0016 0x12dc023400b80a6 0xa413888f30fd2) (w 0x341f9800b075a 0x114029802d0452 0x1eb2001c0030042 0x2e41384a50756)))) (q (q (q (w 0x2ac006ca530ed5 0x861d4800309aa 0x361d4800d0005 0x2a5c003c0071395) (w 0x57c0b486530956 0x115456f81f9076a 0xc0fd852f0826 0x34c3d040298a46)) (q (w 0x171c2cb80490052 0x840018827001a 0x361d383a90f3e 0x1fe2010c0e1024d) (w 0x18643f2884f0dd2 0x384451829f1042 0x2b7c25b872b026a 0x34005808d03d6))) (q (q (w 0x2bec3b640298006 0x176409a85dd0b8e 0x7ac30c861f115a 0x20840018827011a) (w 0xc006800b0052 0x3641080028017 0xe44014c3bb0ad9 0x2c179808d054a)) (q (w 0x213c00188270f5e 0xb740068619137a 0x904511400d8016 0x2bcc2ac802b8b02) (w 0xb741d685950a46 0xaa016c0030016 0xd22015c0030a46 0x156c0b884cf0b6a)))))))) (q (q (q (q (q (q (q (w 0x15d438d802d0056 0xeb422a84130b2a 0x209c006800b05ba 0x1b84551402b8006) (w 0x50414f82410f06 0x194c56c85830afa 0x15d401584ab0272 0x23422a84130a46)) (q (w 0x16541ee800303f6 0x3400582dd075a 0x104c38c8ad88057 0x84001402d88aa) (w 0xbe58a866a8043 0x84451829f0722 0xc046802b0776 0x404001400d801a))) (q (q (w 0xf341ea80148043 0x164c00b80f88057 0x173c00582dd0a46 0xfe529876e802f) (w 0x341d380210b8e 0x1c00a40418006 0x12ac0cf8652800f 0x7ec2978041000e)) (q (w 0x2c16e85230006 0x5c22a8413001a 0x104c297819c800f 0xee2020c16908aa) (w 0x8ec30383a10056 0x104c291852f0702 0x5c003855b08aa 0xe0c0fb4047801a)))) (q (q (q (w 0x4e456c80ff052e 0x121402380150956 0x3429180070082 0xe3a003c0170b9e) (w 0xa7c0468949121a 0xe0c32380ff1146 0x19b40878379090a 0xe9c1668447076a)) (q (w 0xb7422a84130a5e 0xc0fd800d0016 0x25a00ac017000e 0x5c4242801503ee) (w 0x12b40d483b506a2 0xb34016866d088e 0x173c00b8007060a 0x7ec297841308aa))) (q (q (w 0x2c16e85230006 0x1d02003c00d074e 0x843dd801581be 0xe9c00580030b8e) (w 0xfa003c007001a 0x1c00683a70202 0x172c43340078006 0x272006c0ef0017)) (q (w 0xcaa00bc61f0bb2 0xd8c016c3e51432 0x106403864a807f 0x563dd80150f3d) (w 0x1eb2023c0411041 0xeac00188270202 0x3543b540558752 0xbe0178aee80db))))) (q (q (q (q (w 0x1432037c3c3011a 0x57c09081c7021a 0x22e1208a848107 0xc0fd8035084d) (w 0x1154209852500aa 0x2460948002806b 0x24e02a83a70f3d 0xc02a83a70029)) (q (w 0xaac30c821e802b 0xbe40f585a10f86 0x2561528003000e 0x202a04bc1db0dfd) (w 0x25404b86fb0172 0x17a404187bb04b2 0x5422f83a70456 0x56001809303f6))) (q (q (w 0x4e4070872b0405 0x8ac2d081d11412 0x1540f5852f155a 0x1494001808d000e) (w 0x5600a84550826 0xc04980470e81 0x162a00ac3a7002a 0xf1c47c82e10466)) (q (w 0xdd43e140938fd6 0x1e7c00382f90006 0x24a04ac76f00aa 0x1e2c31686e10db6) (w 0x1ffc23c860b0c2a 0x153404a84d5011a 0x1e7c0f580010862 0x92c3dd87bf00aa)))) (q (q (q (w 0x1c17c80030ede 0x159a049c015074e 0x18541b6862d0db6 0x1ffc1e383bf115a) (w 0x2562a6824b0002 0x1efc3b7824b0a1e 0x1c17c81eb0a5e 0x104c20b80150006)) (q (w 0x841d3809308aa 0x1be432487b6802b 0x20c40f81db03ba 0xa9439f845f0456) (w 0x1c6c0fd87af09ae 0x1e74001808d0b46 0x2c2010c055002a 0x554018800513a6))) (q (q (w 0x4941e881390662 0x1c00181fb06ce 0x149400a80cd00aa 0x8455684550826) (w 0x13d2002c5a30a5e 0x12c01a81550946 0x104c22a8aad000a 0x3342d180210a4a)) (q (w 0x1c00181fb0a5e 0x20fa002c01500aa 0x1c3dc87b3012a 0x143b684170006) (w 0x1b3427b4021802a 0x117c2cf81df06ee 0xf9c39f87b709fa 0x843d784d706ea)))))) (q (q (q (q (q (w 0x176445d89470df2 0x1ffc30586131046 0x92c02a879d011a 0x1ee400180050eda) (w 0x1ee2001c007002a 0xc3d680070122 0x14a001c827002a 0x209451040058452)) (q (w 0x19bc1a1805a800f 0x28044478ae514a2 0x1fd425c8001091a 0x1b9435c86e30d36) (w 0x1b84407854d047a 0x234451440158ce2 0xc61d584ae8043 0x20a4367835f0699))) (q (q (w 0x104425c848d0ad6 0x14cc17840358a9a 0x117401a83c507ea 0x12342a684110ce2) (w 0x3b448040358972 0x2522025c1b90922 0x45446c4055911a 0x6d40dc89c680b7)) (q (w 0x1f94140827f1042 0x10ec20640838c6a 0x1af442788c510ae 0xd8c26f86b50d66) (w 0x1d143a3874b0972 0x24e11380528123 0x168452d8531070d 0x89c0808052812b)))) (q (q (q (w 0x27141dd8ae6812f 0x4b402986ed0736 0x12cc13580970202 0x2ac16e85a1082e) (w 0x25e3a6874109aa 0xca41a583cd10b1 0x128402c84f909e2 0x25c3a184630e2a)) (q (w 0x1662d087090e9a 0x254113812900a5 0x2563a180590e82 0x23f437682410259) (w 0x20344b386e106ca 0xb7404a84b30b42 0x1641e184d50156 0x1bc02940978e82))) (q (q (w 0x16404a8097044e 0x16626a80ab0e82 0x164037c3a70da9 0x2560a6873c80b3) (w 0xc3a28363034d 0x1d1432e8048812f 0x1d042a680970006 0x26602c874b00de)) (q (w 0x1d2c03780970e81 0x214048409d80b2 0x11dc24584230422 0x89c13285790afe) (w 0x14c416e85970a46 0x1bc3a088130e7e 0x1643a580030e8a 0x5ec0ca82528123))))) (q (q (q (q (w 0x1ae41018201086e 0x19843338615118a 0x14c046838d0cd6 0x13ec27e85550122) (w 0x1d1c04e84ff0a96 0x2643a684b904f6 0x1d14037874106c6 0x24602c874b0006)) (q (w 0x9ac2c0854b012d 0x165c29180910776 0x1bc3a080990e9a 0x12202cc0590e96) (w 0x28a2024c059104e 0xc5201ac035104a 0x27ea02cc2ad01de 0x13f4550406f9246))) (q (q (w 0x25e37580528123 0x26608c811b02ad 0x27624881730839 0xf0c02481d70e6d) (w 0x1cda053c74d0147 0x74a054c049017e 0x3dc02940b1909e 0x31e1098052816f)) (q (w 0x14a065c21500a5 0x84402940d38432 0x3763f4805281af 0x14a072c52700a5) (w 0x14b402940e98a56 0x3c6112805281d7 0x14a07bc0fb00a5 0x97402940f983e6)))) (q (q (q (w 0x3f607e805281f7 0x41a07fc1fb0459 0x9c4029410383f6 0x41e4508052820b) (w 0x14a086c89100a5 0x9c0294111902e 0x44e4c48052804f 0x14a08ec99500a5)) (q (w 0x1dfc02941218666 0x49645780528247 0x14a093cb1300a5 0x7ec22741299136) (w 0x4d63cb80528267 0x1e6209bc6c500a5 0x594029413983f6 0x4fe0fd8876827b))) (q (q (w 0x14a0a0c1fb118d 0x85c029414390ba 0x52644b8052828f 0x14a0a6ca0f00a5) (w 0x17ac029415191e6 0x55e0fd8b0882ab 0x14a0acc6cb00a5 0xa1c029415f8dde)) (q (w 0x596398805282c7 0x14a0b4c70100a5 0x15c029416f8866 0x14e0f0805280af) (w 0x5ce20884b90385 0x26aa0bbc501086d 0x118c4a884a10a2e 0x1a740bb838c82f7))))))) (q (q (q (q (q (q (w 0x252430c861d109e 0x177429487b70972 0xeec046888501c2 0x8ac39f81150126) (w 0x5de13580030f62 0x8041018a7b1511 0x7ac3d987e50dd2 0x1c6c47681930ac2)) (q (w 0x1ebc0bd87b70972 0x24c2c1848b0682 0x165c13d822b0e7e 0x23413580030f62) (w 0x45404981771292 0xc3d8822b0e7e 0x656046809282ef 0x12e421b8501071d))) (q (q (w 0xc3d881330f6e 0x1a7430c884f053e 0xeec1c841338c3a 0x1cfc08a80930266) (w 0xa7c00187b10456 0x1ebc30c884f032a 0x24c0f58195122e 0x1ec414f822b0e7e)) (q (w 0x45404989490006 0xc3d8822b0e7e 0x186445681768267 0x45404989490266) (w 0xc3d8822b0e7e 0x7ac02082208267 0x24c00187b1022a 0x106115873f01aa)))) (q (q (q (w 0x10200bc0170441 0x24c09987b9124a 0x2ba020c0030f62 0x1d7c3d84133822a) (w 0x1a7421b84fb0006 0x45425c89490c3a 0x3520bbc0030f62 0x5de0bb8195808e)) (q (w 0x148c38d80410b39 0x66e43687ac832f 0x29ec068419d8062 0x15b430c86e113e2) (w 0xa9402c87ad07a6 0x1e043d9808d10da 0x15408c841103d6 0x24943dc84b90096))) (q (q (w 0x22ec56685fc8097 0x1ffc3058613118a 0x13f42a985810482 0x156046854b09f6) (w 0xe441c7816105d9 0x7c01180d10036 0x213c48f89f1110a 0x45408d87e50c2a)) (q (w 0x2bc37486e10dc6 0x23b40c980551032 0x1ebc04684bb07a6 0x1c6c3d985230096) (w 0x1ee425c81eb0f02 0x16543d6876d124a 0x6e49287b90f5a 0x11ca00fc11d0855))))) (q (q (q (q (w 0x203c15a4023848a 0x15341f4404b915a 0x46e06a877880ab 0x586456884f0ce9) (w 0x8bc28284d91251 0x213c402821f148a 0x110c0ba85d30ba2 0x1ecc0428a3d15f6)) (q (w 0xc8c24d419f818a 0x68612585691586 0x9041258a470f71 0x206453d89e08347) (w 0x6e41ab835d1046 0x139c3fb868b036a 0x12e420882a51592 0x1e0038aae834f))) (q (q (w 0x6a627f8ab30d59 0x1a7435641ab815e 0xe22057c61d015e 0xe220d6c48d0786) (w 0x1a4445541b3891a 0xf0c0d68034836b 0x6b656d871c806b 0x12e408a80af1635)) (q (w 0xeac04a873e815f 0x29c3a08095874e 0x5fc13e41bb8ac2 0x20a0bfc1b909c2) (w 0x2543a08747018a 0x12439b88a90dd2 0x164c38a40838376 0xe9c0538740812b)))) (q (q (q (w 0x6ec4b9873e8377 0x20c3a580950e9a 0x9042c381048107 0x6ee2c4879309fe) (w 0x1d120e0c08d128d 0x1d02041c0830006 0x20c1f281c3874e 0x7241f6873e8393)) (q (w 0x17243a640838106 0x1cfc1bd808307a6 0x28c3a041c9874e 0x2b3c3a240a38392) (w 0x73633e88230006 0x1d041dd83631602 0x746041873d0392 0x12438e8adb0e6d))) (q (q (w 0x7243a081d10e96 0x26420e8c0a30e9a 0x20c1dd874b039a 0x12439b80c50e7a) (w 0x1c72041c1c90e82 0x74404181c9820a 0x1b52041c0a30e9a 0x34a041c0830752)) (q (w 0x27444940a39392 0x29ec1ec83e1093e 0x208c45486b913ae 0x19f43418635118a) (w 0x104439c87470d12 0x1fd425c80830e86 0x38445541cd8cfe 0x1b842a287f5018e)))))) (q (q (q (q (q (w 0x161428d854b0b16 0x73436f83bb0b06 0x41425c87f70916 0x12cc1b180a7018a) (w 0x1d1420880490e6e 0x20c00180e50e86 0x7360e183a90e7a 0x1ce43a3808d0439)) (q (w 0x12439b80830e86 0x1cf40e683a70e82 0x2b2c2c241cd8752 0x6320e8c54b09f6) (w 0x19e429e418d8cf2 0x2af44fa80c503a7 0x176c46288bb10ae 0x107c34a868b0d26))) (q (q (w 0x1cdc25987390e8e 0x20c3a184110092 0xc3a283a90e7a 0x176c42b81d283af) (w 0x21aa0e9c6950d26 0x146c1ad80d3010a 0x160c2bf8a330776 0x74c564848b02fa)) (q (w 0x216419b80c513d6 0x1d1c0928105026e 0x164c2b084b30e72 0x29c29181cd0e96) (w 0x20c3a180490e6e 0xc3a283a90e7a 0x189437440d381c2 0xda433985bf14ae)))) (q (q (q (w 0x1a8c35486a7156a 0x7f2092c1eb093a 0x4941e0835b07ca 0x1cdc2b087390e8e) (w 0x1d1404187430092 0x6341c741378006 0x22ec42b808d018a 0x2b243458693118a)) (q (w 0x34c07780ed026e 0x12cc39c874703ae 0x12439b81cd014e 0x1cf404187430822) (w 0x3be00187450752 0x34c09280a90cf1 0x1a0c56488ab02fa 0x3bc32285c10fea))) (q (q (w 0xc02487450e6e 0x1ce43a380a70ac2 0x1d0c1d484b30e7a 0x1260e181cd0106) (w 0x1b52041c5630721 0x209c0cb40498092 0x2a64118a7a814f 0x1eda053c3a7014d)) (q (w 0x14442458439034e 0x1ecc1e981070b06 0x11140008827000a 0x1cd4001859b014e) (w 0x1112069c1050b2a 0x3be06980a714a6 0x135c00185f50b35 0x199a083c0ef0092))))) (q (q (q (q (w 0x49657782a5036a 0x201441189f31291 0x2314411818e826f 0x16c2f7818d8972) (w 0xeec2a5816c80b7 0x1edc2c9809512a2 0xc2cd80e100b6 0x145c2bf405b8256)) (q (w 0x12842318593084e 0x2c340cbc105031f 0xeac10741b581d2 0x9ec01c80ff0e6a) (w 0x148c0cb40398256 0x65e1d5879c81ff 0xe407f81c3820e 0x4ca07fc0030f62))) (q (q (w 0x1ec43db84b90352 0x41c3ce41cd8006 0x13320e9c46308de 0x4140c0826100fa) (w 0xc5c01c80ff06e2 0x164c38d81c3012a 0x4ac053876d03a6 0x1be201cc0030f62)) (q (w 0x184c2ec81c11352 0x12840a681a30ffe 0x12401882dd01de 0x29c0e9876d0072) (w 0x121c02840398b26 0xe43d6846308de 0x31429a407d8256 0x2344d780390f5a)))) (q (q (q (w 0x60409c40ef8b26 0x148c001818f02f6 0x3bc3d740ff8b26 0x4ac03e824101fe) (w 0x314478820481df 0x23407780390f5a 0x4bc56084ee81ff 0x58439d82f50d32)) (q (w 0xeec14f840f075a 0x128404a8429084e 0x23407f80e10bba 0xc3d8852301de) (w 0xe43d680c50b26 0x1eb203ec07d0256 0x1f40958039036a 0x144082805a812b))) (q (q (w 0x1f408a80390f5a 0x16e04a80030f62 0x2a0c0b8836f0759 0x156c25384a911be) (w 0x1c6c2c085830ab2 0x11c401c85930a46 0x66a03ec05b0092 0x67c0a140958072)) (q (w 0x164c04a8005021a 0x1eb402d804908e2 0xeb204ac2410072 0x1fc44d588010562) (w 0x164c28b855901b6 0x10e206dc4a108e2 0x26ac4ec8513028a 0x164c196832910fe))))))))) (q (q (q (q (q (q (q (q (w 0x2a0a077c4a108e2 0x17dc077803b079a 0x12401c859301b6 0x7ac059403b80b6) (w 0x15fc288810d0167 0x164c291871b04be 0x11c401c87ad018a 0x36e04a805b0092)) (q (w 0x2340b085d30135 0x195c16783ac81df 0x50c06e81510de6 0x15ec0778005021a) (w 0xf541e68a8301b6 0x12423880c50b26 0x25401c87ad00b6 0x41201dc3bb0076))) (q (q (w 0x25401d807d0166 0xee01c87ad018a 0x2ac16e80390759 0xe626a803b0eda) (w 0x73201dc09113fd 0xc3d88049022a 0x34c1d6405b8072 0x43453784750f3a)) (q (w 0x4f203ec05b000a 0x1f4082812101fa 0x1f602d80050072 0x163a048c8870b15) (w 0x1ba424f817f0c12 0x20143f286b90c56 0x7a43d7821f0c3a 0x35c065819301fa)))) (q (q (q (w 0x1e043d9819f02aa 0xc3d887b70972 0x16c2ca87ad000a 0x165c3b685230072) (w 0x29d202dc10500fa 0x12e40374095811a 0xc3d880390f6e 0x29c3d6806f80b6)) (q (w 0x2ac0ce876c8157 0x1bc00d40b380b6 0x1ec405980ab00b6 0x6e01c87b70006) (w 0x12201cc5e30dd1 0x3f4024405b82a6 0x16940e7828c80df 0x142c28d80ca8157))) (q (q (w 0x32e0a780488167 0x1bea069c0030f61 0x843d440db818a 0x119c18040218f46) (w 0xe9c413865681bb 0x59c26984ee81df 0xa5c001864708de 0x164c29d865081fb)) (q (w 0xa6c06a871101fa 0xb74077865b052e 0xc1432382b906e6 0x17a207ec2bb065e) (w 0x1ff416440ff8456 0xadc24585650db2 0xa5c29285c3084e 0x3bc32d83c30a9a))))) (q (q (q (q (w 0x298c07e8a990ca2 0x191c2318647053a 0xe9c32d40ef81fa 0x37c090c05101fb) (w 0x3bc21686290c7e 0x209c32b83a90cae 0x1c42097c6510092 0xe9c086865b10da)) (q (w 0x191c2c9853108e2 0xc2086c12f0ca2 0x19640f6865b020e 0x10b408686570006) (w 0x3fa018c65101de 0x24c4ed40ff88e2 0x122083c0d501be 0xa6c323810701fe))) (q (q (w 0xc4077842d0c52 0x1c5c57940318ca2 0xc418683070622 0x42401485d281ff) (w 0x314152808d0a6a 0x191c2c983a70cb6 0xc1c328831115e6 0xa607f8031061a)) (q (w 0x10e206ec0dd02ad 0x37c083c0490456 0x37431480290c9e 0xa7432380ff0a62) (w 0x19441888af301de 0xa6018830d060e 0x12206ec0050871 0x191c29880dd0242)))) (q (q (q (w 0xc1c328831115e6 0xa44138031061a 0x30606080da8063 0x7a06dc0cd02c5) (w 0x1314447401f81d6 0x3fe148818881bb 0x162084c47b14f9 0x130402f4059811e)) (q (w 0x12e125804a80bf 0x122047c47b0fdd 0x754024410d88e2 0x2de05b8048825f) (w 0x12209cc1c70091 0x774024413d83b6 0x51623580488287 0x1220a6c4670091))) (q (q (w 0x8ac024414f88da 0x3c6078804882a7 0x1220aac1df0091 0x1a402441578396) (w 0x19e033804880d3 0x122031c0630091 0x3dc024406580ca 0x47e08f804881ef)) (q (w 0x122002c0050091 0x4ac08540498296 0x40e09581028217 0x191c25084630849) (w 0x1944074829d01de 0x191a014c0310052 0x1bc215403188c6 0x237432c412b81d6)))))) (q (q (q (q (q (w 0xa6409d810f1332 0x3ac21580e10c8e 0x18401880ef053a 0x43c4cc86588277) (w 0x201432382231556 0x4ee14c813b0bde 0x26ac215818b0205 0xa7409d81038a4a)) (q (w 0xa209dc03101de 0x149421580e1034a 0x3bc018812b017a 0xe9c2ef813b053a) (w 0x18fc183830d0622 0xea431f40318752 0x118c081412b81be 0x191c09586290207))) (q (q (w 0x10aa095c29d01de 0x53401880d90a4a 0x4ac14e80ef0c8e 0x2b2404184788277) (w 0x1fd4427808d054a 0x2b244e182ec8107 0x199c02d8691009a 0x494577864501c2)) (q (w 0x54c2d082a50106 0xf0c327814301aa 0x234014829b1316 0xc32c8647021a) (w 0x4ac09d862901fa 0x8e4045843481fb 0x54c06a85a10582 0x3f432b829b0286)))) (q (q (q (w 0xc32c8647011a 0xa41258a228117 0x196a045c08b0c9e 0x354327898b0756) (w 0x40c31480df0c7e 0x191c014829b0116 0x193a045c29d01de 0xe9c0b2865b0a76)) (q (w 0x22c3238029021a 0xa641386570a62 0xc423180d90855 0x39414e80ef0c8e) (w 0xc641386570116 0x195c01881210051 0x712014c08b104e 0x2c942d94031945a))) (q (q (w 0xc3e8408b882a 0x1db41d4876a81b3 0xf9458740df81aa 0x4bc0ab817081df) (w 0x1b9c34f845281fb 0x4861258af48207 0x49600189250f79 0x32e02d8a350195)) (q (w 0x1f1412080e1031d 0x7ac09082010406 0xd7442541218a4a 0x4be1238a868257) (w 0xc7209dca3f1365 0x2dc02d414b821a 0x12408f804302e2 0x6140c5805a816f))))) (q (q (q (q (w 0x58e15487a4823f 0x1a920b3c5d50605 0x3ce0d080f30bce 0xf8a0bdc10f0091) (w 0x147c051418186b2 0x3ac2148427053e 0x2400780288147 0x4f456b40098026)) (q (w 0x4e07c80c6801f 0x16c20c2c31308b5 0xca0c0c7070302 0x5640af40338226) (w 0xdfc360415f8906 0x17429f418983e2 0x18c033864680bb 0x120423e858a80cf))) (q (q (w 0x63e53d82528317 0x6120cdc8b10f19 0x208c0dd41858d0e 0x1a2433e848b0c2a) (w 0xf841ac84011206 0xab4006419d8972 0xd54261843c801b 0x146c137419f87c2)) (q (w 0x14940a285488343 0x7041a38b048347 0x3ce15380f2834b 0x6d63b783c30ef5) (w 0x18620ddc1010edd 0xbe43dd88210106 0x6ec02381068387 0x14c4529839301be)))) (q (q (q (w 0x13540ca40df89aa 0x70c3de4195836a 0x6540a988b50202 0x135406f81b501aa) (w 0x37e298800314a6 0x6561f280bd0fcd 0x70e40189410ea9 0x27120cac08d0329)) (q (w 0x716381848b15e2 0x1e7a048c4b90121 0xeca023c3a9008e 0x54c004826b0b6a) (w 0x6ec2cb8101008e 0x11e52983bb0a46 0x1f0a0e3ca530369 0x1e82092c2f9024a))) (q (q (w 0x27743d587a5002a 0x1f8200ac1031336 0xf0c3eb41038786 0x176c42b81808397) (w 0x72a0c0c6e90dce 0x38a0e6c003015e 0x3c024805b00c6 0x1ffc442824101c2)) (q (w 0x29ec0c2400f827a 0x231441186b90332 0x12e43058611100a 0x18c007870480c7) (w 0x5140228363087a 0x54c25c8003082e 0x22a2007c1eb0002 0xafc161808f0dba))))))) (q (q (q (q (q (q (w 0xd8c15280150fee 0x16404684b905ba 0x1f3c022841103d6 0x72c1de83c1001e) (w 0x3e08183c30006 0x5620b81c30089 0x25404e84bd031d 0x1a5435086bf0dd2)) (q (w 0x543e784110a6e 0x12e43ee83c114ba 0xf640f580030396 0xf0c1f083f707ea) (w 0x40c0e68001001e 0x37c02381c7024a 0x2bc4575400f94a6 0x11e50a8a7a802b))) (q (q (w 0x3a031c2a704e5 0x12f430d400f874e 0x91c12789ac811f 0xdf41508108812b) (w 0x203c1c683910aca 0xa2c031409d909e 0xa9c0454063854e 0x4dc45d88d30722)) (q (w 0x22e046860b0c26 0x1b3a06fcab90ba1 0x5c2071c4b91462 0x2405641258012) (w 0x4de004881e815b 0x3f20b8c0090765 0x2405b40fd8012 0x117442084208013)))) (q (q (q (w 0x13140588892816f 0x90c0cf84fd0cfe 0x27ac1fe84090492 0x2fc1f2808902da) (w 0x2fe05e830e8163 0x2f425c83e50075 0xf841ec87a682db 0xec15282a10d06)) (q (w 0xf9405e803a830b 0x1e8c046816c8077 0x6fe53d81be831f 0x54c0d1802f0f75) (w 0x1dbc3cf882f011a 0xbe1d385310202 0x1a220e1c13d0dfd 0x3141b1840315f2))) (q (q (w 0xbac06841c7811a 0x7ac3f2861513e2 0x3c529802e839b 0xdf402f803a805f) (w 0x213c407838d0aca 0x264449a867f048e 0x2f42a6808d06c6 0x22a02fc0030fae)) (q (w 0x22e04689071426 0x66c046816d00bd 0xc0c7800306c6 0xa94127809c80bf) (w 0x287c43589350cfe 0x91c127815c813b 0xf94499803b13fe 0x2dc05e809d06b6))))) (q (q (q (q (w 0x3540a087e10a9a 0x17c3ea87790f2a 0x1eaa01dc003001e 0xec17781c7107e) (w 0x15a201dc02f001e 0x25202fc54d01c6 0x153404589df0bce 0x18c5628495048e)) (q (w 0x6cc3c2808d01be 0x180202fc05f0f7e 0x1a6c1c8838d05be 0x2abc37086e3109e) (w 0x1f1404684b900be 0xec3cf87bd0f86 0xbc1d38003001e 0x100c0c2886a805f))) (q (q (w 0x6540c7403b86c6 0xb0c4a1405f8006 0xe344d283fb06fe 0x176c42785c10d12) (w 0x28415085d30bae 0x18e03180610e76 0xe343e98501022d 0x17441aa884f118a)) (q (w 0x28403182df0ba6 0x18e05e80610e76 0x1e543ec87a90282 0x17e001805f0faa) (w 0x1f0c00180af0f79 0x3c017805f074e 0x11ec2408090805f 0x18e046806280bf)))) (q (q (q (w 0x342045c13f15dd 0x7ac0c48199025e 0x256462808d0a9a 0x293a017c3a9005d) (w 0x54c45a409d819a 0x2be29883a70376 0x14c41c981070049 0x18540768094816f)) (q (w 0x16418a87e5012b 0xa9433586610cce 0x1efc0458411011a 0x3541d387bb0f7a) (w 0x40f584d50006 0x198404a866681a3 0xe4400586190cd6 0x2344c380590106))) (q (q (w 0x1dcc3ba87710822 0x7ac00080d10ed6 0x2dc17c80af0006 0x2e017800f0202) (w 0x4540f58061002d 0xc1d387bd027e 0xbc08084d501aa 0x3c03140178016)) (q (w 0x1dac00587750ece 0x2e00180170ee6 0x5c00583a70edd 0x1f5c120871c8017) (w 0x5e0018b190112 0x2841c882e30805 0x184c2e9867f1176 0x23406287ff02c2)))))) (q (q (q (q (q (w 0x43ee80b080b3 0x164120871d0496 0x1eaa00bc0c5002e 0x5e00b898b035a) (w 0x1f4c27e84c30b15 0x176445d8a13071a 0x48430586131046 0xc1d387bd0f7e)) (q (w 0xe9c00b879f027e 0x66407681cc802f 0x3418a87e5118a 0x7ac33586610cce) (w 0x22c20882a5027e 0x1e7c3de87850f7e 0x5c00183a70f76 0xbc005800f01de))) (q (q (w 0x5f4079400b8752 0x12c3c18479040a 0x3612588ad101e 0x209c007c01b0f71) (w 0x1db2017c00b002f 0x1eb2025c00b02ee 0x2c12b40599316 0x2c49287b080c7)) (q (w 0x18c413802f0006 0x9042da828c805f 0x50c02085a11446 0x106017800b0eda) (w 0x5542d7886109ed 0x1b840e086f906ee 0x20fc00683bb0ba6 0x43404684d50a9a)))) (q (q (q (w 0x3c02080590b3e 0x1640cb802f0016 0x36005800f0082 0x7fc2d740418096) (w 0x20fc0d283bb0df2 0x1642cf824b011a 0x2c006800f0082 0x10402c8197005e)) (q (w 0x2e413800b001e 0xfac26182c50729 0x1dac053879e801b 0x10609c8124805f) (w 0x68a025c0611375 0x109a02cc00b000a 0xc6c08440638226 0x22624486888107))) (q (q (w 0x2b407d81570011 0x4540d440098016 0x18a045c4b90ebe 0x16c0758183023e) (w 0x131a031c00b00de 0x8c453d811514be 0xa0413f89b30276 0x6f435780c50316)) (q (w 0x20a046c0c50502 0x297c1fe840307b2 0x52401380288107 0x16c021800b0906) (w 0x53407881430092 0x9e00580eb00de 0x102021c3db0a79 0x19407c805b00c6))))) (q (q (q (q (w 0x3ac241815f018e 0x2c078814f00de 0x203c4e880a28083 0x762031c00b109e) (w 0x162c51d803106c2 0x19fc3708281007a 0xf84031862d0c32 0x91412688a713d6)) (q (w 0x1bc06288a50482 0x2382018c00b0a9a 0x1592032c0d70226 0x1a2436d86e90106) (w 0x1534452824d014a 0x3ac0324083818a 0x18cc04640658016 0x17442ec88051046))) (q (q (w 0x108433c8043156a 0x15a2046c0c507fa 0x174c4078565106e 0x1f8c55a80430d4e) (w 0x256210854d07fa 0x26e04d81871105 0x722050c0bd0615 0xea400740a38016)) (q (w 0x174412d40a5904e 0xf94053ca191036 0x3ec00940af8fba 0xcc06b40138016) (w 0x112058c2410067 0x2c002820f015e 0x2c0e487aa816f 0x1d54403813a81a3)))) (q (q (q (w 0x3141e08a5d0c0a 0x18454d87d681bf 0x34400181c9018a 0x1dea05bc0b70016) (w 0x14c40b280b713d2 0x2c2318827001e 0xc205bc001014a 0xea41e1893f0f66)) (q (w 0x20940c540d188c6 0x20e1e18083144a 0x218a068c41701a2 0x153403282410ffa) (w 0x1bc00283a90eda 0x26fc00583c308c6 0x35400180d10ee6 0x90403240d185ba))) (q (q (w 0x406880b681c7 0x153407188a481a3 0x118c037800501c7 0x20c00583c3018a) (w 0x39c0b240ed882e 0x25742b440e78016 0x142a680650482 0x39c2b081b500de)) (q (w 0x3c600583f308c6 0x3c2044c0890129 0x40768773137e 0x34407380b70006) (w 0x7a04ac3f308c6 0x21406b811d136a 0xea43db837b0d1a 0x11a4075806f000a)))))))) (q (q (q (q (q (w 0x15841e180830016 0xb7408d80c5014a 0x19e4021401f882e 0x18cc16888570087) (w 0x9fa05bc0c50c5e 0x5140cf80b70162 0x314075806f000a 0x1f9429040b18016)) (q (w 0x23413f86891252 0x6c40db80df016e 0x31448489eb033e 0x2c4005811500c2) (w 0x1ea400187d50fb2 0x184040408d803e 0x16408a801f0f52 0x1f8404687790b2e))) (q (q (w 0x1f54413800f0a62 0xc2046c0bd0006 0x2341e187d9028a 0x105c0418001012a) (w 0xc604a8001011a 0x5142a6848300c9 0x404683c300de 0x25401887790126)) (q (w 0x1f6420b80890016 0x2341e1801f0f52 0x19200fc0950002 0xc6005806f028a) (w 0xca00fc0bd003d 0x632019c00b01d6 0x5140194065822a 0xce005806f000a)))) (q (q (q (w 0x6f43af84ff10f9 0x2bdc1cc4083822a 0x208c168885713e2 0x18ac3178633100a) (w 0x6f4062828113d6 0x3c1e180e28113 0x1bc00280c5127e 0x20c00583a908d2)) (q (w 0x1ec2046c01f018a 0xc1d4808d127e 0x25608285a6811b 0x2c13d84d507e6) (w 0xcc0a385490163 0x3ac0378005028a 0x20c005808d003e 0x162041c01f018a))) (q (q (w 0x5c29880330162 0x22400187a30022 0x4046808301b2 0x1043b64083803e) (w 0xea400b84d50cba 0xc424187728083 0x5c1e1854d0082 0x7c04180030752)) (q (w 0x252018c00b000a 0x120a020c00b0906 0xfcc02040838016 0x51c02c803309aa) (w 0x2c002814500de 0x27ea018c01f0062 0x292044c0bd0302 0x166a046c115153e))))) (q (q (q (q (w 0x236001808d0752 0x11fc0b18889086d 0x23408a84b90112 0xfc3d1408989aa) (w 0xc4001808d0112 0x31a00fc01f0002 0x2c04940318016 0x23600580d68113)) (q (w 0x3a2049c00b01c9 0x2c07540958016 0x2c600580f8814b 0x2b2063c00b0209) (w 0x2c08840ad8016 0x35e005812281a3 0x14206cc00b1251 0x2c04b40518016))) (q (q (w 0x37e0058126812f 0x4d2071c00b0251 0x2c0a340e58016 0x3ae005815081d3) (w 0x59206dc00b01b5 0x2c0b440ed8016 0x3ce005816e81e3 0x562029c00b00a5)) (q (w 0x2c02b40f98016 0x16005800480af 0x1f2037c00b00dd 0x2c059407d8016) (w 0x2e00580f68167 0x290a051c3a90145 0x13403d83ef02f2 0x1ac42288a5132e)))) (q (q (q (w 0x2b405d80cb0326 0x7c3df80010012 0xcc120854d00de 0x1f1400180050752) (w 0x14c4076876f0146 0x2aaa004c01f08c6 0xc0c011891510f2 0x1ba2011c4c50986)) (q (w 0x8a03dc86f14aa 0x1f02011c3c7077e 0x26c4ea806b009e 0x8c08a80bb1376) (w 0x4543df800100f6 0x1f1400187bd0012 0x14c4076876f0146 0x18a004c01f08c6))) (q (w 0x15a446e824101c2 0x186430e880f0ae2 0x7c00487c2809f 0xb04034879e8013) (w 0x43c04080750182 0x3f402d8049009a 0x29403780050026 0x12600187bd08c6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,231),(2,1515560),(3,563012082741321788),(4,125909115527280),(5,11074052136),(6,549495785227173967),(7,14362312790),(8,563012082338439233),(9,134152969453732),(10,34156139364759487304466449),(11,1753212),(12,127243353552982406831898656),(13,16980295766),(14,11474352250389262778388),(15,1876065),(16,72544035579940308605698120),(17,309518561424013040204143665193),(18,105559559422016),(19,132506520657960),(20,9798992004),(21,139104328851662),(22,794704),(23,1139520663330553920),(24,1098981675520901284),(25,125907504693288),(26,309519165886922851918858076226),(28,3137823),(29,2515298598550724750635490640920596),(30,1585335794821365825),(31,7584096329),(32,141303352131773),(33,871594416375427373247345737760),(34,16912449608),(35,18858491963),(36,72846230249426265678815272),(37,40136536825894),(39,6308403860129513326746881546068009),(40,125350835830825),(41,139104731594945),(42,115457027923128061063020588),(43,15385413288532263084105),(44,140753999011880),(46,2271810634803806764752607134236681),(47,62129588461648),(50,227056735281193),(51,1080944184649654312),(53,68723839295520),(54,109958679560256),(55,15369281576),(57,4612235513113841639501),(60,56494725384532895409240166133525553158),(62,140754468651094),(64,2550398984),(65,1581245),(68,1581241),(69,7584145449),(70,103366442385556),(71,487303127007551872439725255637096854929452),(72,549501284194771024),(73,245),(74,2072821),(75,1098981675520901253),(76,32040334546336321494114325),(78,68009198625266401461198949),(80,62129319977040),(82,2007269),(83,477434893124051010),(84,27716862011),(85,72846082535912671599255712),(87,1134975282328444994),(88,1532083),(89,138001327259796),(91,97020208170709667403022401),(95,62129319977033),(99,2072765),(103,563012082607030345),(104,9445818439364708245664),(105,14362132566),(106,12952928328),(107,15385431335365560205380),(108,4575269945379467411500),(109,15101075646),(110,67077122334767),(111,106115490005140),(113,1153060609606779073),(114,139104396026081),(115,1085495068579135681),(116,9113736533433573114020),(117,16980050067),(118,135256105353409),(119,6510313537),(120,15385431335365560205385),(121,15385413288531457744964),(122,56630687973417),(124,16107348102),(127,3763523143490420776966),(129,1135039055009685597),(133,1026915284114505769),(134,16175145000),(149,20605326116852563699248948854506668076),(150,9445818439364976771217),(152,37783433323410446352719904),(153,67077592113193),(155,9445746381770670342318),(158,106114751537192),(161,132504104607784),(162,15638241320),(165,1139545961829695528),(166,132506789388328),(169,12953526312),(173,62129319952425),(179,2292174755704676234238833057022001),(181,197370726719591),(184,633901773675207332047424520352),(185,886463599752058956056598528072),(189,8560118009300697546791),(191,13578244852260778025005),(200,900799097895395409),(206,626471412470475267300068548640),(207,463924093235306528),(208,1139540462862303411),(211,279807093786799207033199935553),(213,7382818854),(223,63478101005271574995478210930440208400),(225,9445602263833815162920),(226,4868365131980484212723097189032004),(229,1135033556780458077),(232,881489781532283384274107539524),(241,4612163447821343137833),(242,32644723813294625893433412),(243,563012082741321798),(247,4612140935321234251808),(299,16107880560),(315,15348200035463169908804),(380,16912449632),(385,15053020595190753755202),(400,15034138720),(405,23623114832),(437,2271892346101135253292025345753104),(495,4612194981814492168240),(499,1531279404146696212),(511,12581116359116990316576),(516,495449291633688608),(552,4169401060404647960636),(594,14362935368),(606,1612350795918622767),(626,27918082140),(699,2433062),(705,1153060608667254972),(717,15436791910),(726,549492487162134560),(731,224854557237254),(738,1657386791655301168),(762,56630687899689),(765,14499618272979467206722),(834,9445602263833814376481),(872,1878056574849941524),(902,16913186940),(912,1878069772278186061),(914,2941038),(932,14647975842557651582994),(938,1842126184121909280),(942,62129320009769),(943,67077793439785),(945,40135395975206),(964,13577312605486631624745),(969,945862663575195233759448121438),(1010,3547447),(1013,25636610142),(1018,3416421),(1019,34156213174253781957345348),(1026,3383607),(1031,3416445),(1034,37783433323428041827393568),(1036,210014909112423),(1037,3383390),(1038,229256563826765),(1043,87),(1048,141295566454848),(1049,157236471537678),(1058,549490835948273696),(1062,1878056576125386825),(1063,3416405),(1097,262470492037476332793191841836),(1106,563000535318757408),(1107,563003286044246048),(1117,3514709),(1134,1333122119449780260),(1164,1265570875697807428),(1191,23690428510),(1201,34156213124698790678626336),(1218,51682885140488),(1219,1026930679088717888),(1224,12987016787981905764384),(1227,4612235516959917572128),(1235,1531279404817858633),(1238,1783483730447679532),(1245,4362387464),(1250,1477234008990973969),(1264,304565289076457720656460890156),(1269,6510305312),(1272,2539539),(1275,6174277652),(1290,3137817),(1292,2891870),(1293,13134644792563942072388),(1302,210014908588079),(1307,307042983687532610109160570929),(1313,309517049787010571166598676524),(1326,15053020599040051101762),(1330,1441220604597854240),(1333,1715930838569099337),(1341,25636487227),(1357,56627600556040),(1365,20804591657),(1367,210015110439015),(1375,563012082741321776),(1397,1477242805083996177),(1398,1878060425154437193),(1423,21475369008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2689477 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x74427872100f1 0x88c00682c70c32 0x4541bd854d03c6 0x420b80490bea) (w 0x7c00187bd0f7e 0x35416e80e6801b 0x5c3d6800d0ede 0x7c3e184630012)) (q (w 0x88c08c80188013 0x2644dd400d8176 0x2994126808700ba 0x2ec45289f7163e) (w 0x761d38008802f 0x162024c0e50e19 0x1bc2cf800501d2 0x24026c3ab029a))) (q (q (w 0x1761d5800880b7 0x4cc011804f0445 0x153400087b30f3a 0x118c2cd8827022a) (w 0x12402d805d0006 0x132024c009003a 0x1363b6837b01ea 0x2372027c2dd01a9)) (q (w 0x35407480e10aee 0x13c231808901da 0x740268027022a 0x1dca004c0090092) (w 0x21406f404d8006 0x1841f68083130a 0x3b406a87b10a2a 0x134013800308c6)))) (q (q (q (w 0x26024801d0012 0x26004801d04ad 0x154c0bf85c50255 0x18ac359878909c2) (w 0x19425c815b0ebe 0xea43cf401d837a 0x31c0194027803e 0x1ef2013c02705ba)) (q (w 0xea43cf801d0006 0x9c0048001082e 0x14a00ec01f0f8a 0x1dbc3e2853108d2) (w 0x1d8a024c01f003a 0x45403080810d0a 0xc41880890f7a 0x1dbc13580490f3e))) (q (q (w 0x7c3e28027003a 0x140208548803b 0xea42988033028a 0x9e00484d5014a) (w 0x9c001875f0f79 0x7c004801d0a9a 0xe9c00ec01f0642 0xbe01787aa804f)) (q (w 0x1292020c1af02f5 0x126013801d0756 0x12e41ef80410355 0x209c00280d3004a) (w 0x1642ca85a30e1a 0x1401980e90482 0x2400f806f028a 0x12416e8027003a))))) (q (q (q (q (w 0x209c04580d2803b 0x260138009003a 0x2c400980970215 0x13f442640138012) (w 0x762d683fd0cfe 0x27a00fc0391065 0x1744200828100ee 0x31440d8a190c56)) (q (w 0xcfc00f858e804b 0xb4012836b067a 0x1d5450a8a2c803f 0x7bc53283031126) (w 0x9fc14081750a9a 0x232012c0c5016e 0x2e07c80290016 0x9dc25c80ff07cd))) (q (q (w 0x1fd43fb81e51176 0x16140e8848b0d26 0x13f427d854b012a 0xffc4d34027854a) (w 0x152c27e80e30776 0x1f2405387a08053 0x2052016c0090002 0x1143d2801f0a9a)) (q (w 0x7e05e800100da 0x7c00e83c3015d 0xb400080bd13d6 0xf200ec3a909aa) (w 0x224c40e80730cfe 0x934208854d01ba 0x19fc021401f848a 0x72016c0d70ba6)))) (q (q (q (w 0xf8400f401d87ca 0xf0c4f588a7114a 0x3c06287b30f02 0x1db400480d30f5e) (w 0x11c3aa401d803a 0x123c4b1830302ce 0x69c25c89eb033e 0x1eac3eb87e1018a)) (q (w 0x243bd87dd0f9e 0x1e8400887cc803f 0x1f6401240118012 0x229c1f08021019e) (w 0x31400883c313d6 0xd43bc40118006 0x443b887750ee6 0x40048003003e))) (q (q (w 0xd406940118752 0x1ebc3d9800f0f02 0x7400887b70012 0x1b842b18aec8023) (w 0x762a687eb108a 0x290c15f833b03c9 0x1044122824d0ac6 0x2014006401f854a)) (q (w 0x265c315862f0932 0x37400e801f04fe 0x1d22006c0bb0a9a 0x26b430c85d313e2) (w 0x904122824d01ae 0x3405d82a5114a 0x15343df878501ba 0x1eb400283a90f3e)))))) (q (q (q (q (q (w 0x2400187bd0f76 0x46008876f05f2 0xd8c00180a10f8d 0x52c3e683a90f42) (w 0x7600480050a62 0x7e07086d10dc1 0xc440c8021810a 0x16140d0854b0166)) (q (w 0x28dc48c8754804b 0xb415280c514ba 0x67c4f580b70502 0x10443ec87a9054a) (w 0x1c940b9402d818a 0xf040ce85fb0c7a 0x3144f584b90776 0x401687a501de))) (q (q (w 0xea400e80c70ac2 0x4400d85310296 0x92019c093000a 0xe61dd81a70916) (w 0x264406c80a90cf9 0x17c0dc803908a2 0x464019836312c6 0x158401684b90356)) (q (w 0x7406380c50002 0x6c298814b0752 0xb604980050022 0xb43d1803f0fa9) (w 0x14298814b0006 0xb6008801b0752 0x6842c5801f0061 0x16dc01d83bb004e)))) (q (q (q (w 0x15840cf89eb0606 0x123c24584b906c6 0x10441b184b90fee 0x2cc0108030803f) (w 0xfdc2c281a10f26 0x12f40df40218776 0x3c434c86b50dc2 0x122c00f80c30042)) (q (w 0x10441b184b90fee 0x1dcc3b589870ef2 0x2c01b802d0eea 0xc07580c70002) (w 0x14c40a583a90126 0x4400d801d000a 0x27842c5400b8012 0x35c19b86e114f6))) (q (q (w 0x46401283bb0056 0x6ac245848f0922 0x24c06382a5034e 0xea43cf87bf0f0a) (w 0xc3de84b90f76 0x14298814b0f86 0x6c005876f0012 0x434076400b8022)) (q (w 0xa9407984e48023 0x1f843e187cd0206 0x14c4008800501aa 0xd43d1401b8012) (w 0xc3d087a50f56 0x33c3eb401d8012 0x7405f81cb0f8e 0x6c1d480030002))))) (q (q (q (q (w 0x2aba00ec0090016 0xbe43cf80570dc2 0x6c00e87bb0f7a 0x2c1d480050006) (w 0x3240e2401b8012 0xa9413581710b06 0x1fa00ec0090f9a 0xd4c09e80c900ce)) (q (w 0x27141fd80710e06 0x1784322867f016a 0xf9400e83bb01ae 0x1404980eb017a) (w 0xc3ea859704d6 0x2406a87cd054a 0x3240b8401d8f86 0x28420481910776))) (q (q (w 0x9ac04980bd07ca 0xc3d184b90b2e 0xa44a7401f800a 0x1f1c05e83e50656) (w 0xd8c2cb8003017e 0x1bea00fc01f0012 0x160c064848b002a 0x1eec152826b02e2)) (q (w 0x70c37d40158012 0xeec078864515d6 0x1eec152826b002a 0x7c3de802f0012) (w 0x6c2b08597003a 0xc29883a90022 0x2c13d80050126 0x35416e83ac800b)))) (q (q (q (w 0x1eb401a80050016 0x3c06987af0f66 0x1600480050f02 0x46004800b80a2) (w 0x4541d4804b0f3d 0x443b780030f7a 0x2e454d4015800a 0x1ef4041812d0df6)) (q (w 0x1406a80610006 0x1f0c00a85a10112 0x1d7400240158022 0x443de87bb002a) (w 0x1eb2002c0090006 0x209c00480050016 0x1ebc005c3a7000b 0x1592008c8270012))) (q (q (w 0x2ac09b401594d6 0x54c2d280cd0106 0x2c03e401b8286 0x141f982f90b32) (w 0x159424b8054803b 0x1f94011880f0dd2 0x153455581330c32 0x64317401f8002)) (q (w 0x37400a80170932 0x42a68011001a 0x1ecc00e83ab0f3a 0x2ec002800b01a6) (w 0x4098801e8003 0x153400880bb00d6 0x2c06987b3003a 0x34400982788003))))))) (q (q (q (w 0x20c00d80db0156 0x43b68089019a 0x2c002859f0126 0x400587b68003) (w 0x2c0074001904e 0x23c16f8a1a801b 0x1b8412283390fea 0x2abc00380910372)) (q (w 0x10440f3816b157e 0x123400187b10972 0x1ebc000800d0a9a 0xe004800b0f66) (w 0x43d7809d0019 0xc3b6808901a6 0x209c004800b000a 0x0))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h12 h14 h15 h27 h28 h42 h44 h52 h58 h59 h63 h64 h78 h91 h106 h108 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u27 (R u15 Z1572 15) 27) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2689477 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1311 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3524⟩,⟨(R u65 Z449 65),(R (R (R Z1631 u28 28) u31 31) u64 64),(R u37 (R u21 Z2720 21) 37),Z3760⟩,⟨Z926,(R u37 Z1878 37),(R u57 Z2926 57),Z3913⟩,⟨(R u85 Z1103 85),(R u121 Z2102 121),Z3207,Z4083⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R (R Z2567 u52 52) u58 58),Z3579⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u42 Z1723 42),Z2790,Z3792⟩,⟨Z969,(R u37 Z1911 37),(R u121 Z2945 121),Z4001⟩,⟨(R u85 Z1157 85),(R u108 Z2201 108),(R u124 Z3308 124),Z4106⟩⟩,⟨⟨(R u65 Z116 65),Z1500,Z2630,Z3651⟩,⟨(R u12 Z794 12),Z1773,(R u63 Z2815 63),Z3833⟩,⟨Z1017,(R u37 Z1969 37),(R u124 (R u108 Z3095 108) 124),Z4025⟩,⟨Z1202,(R u42 Z2340 42),Z3335,Z4136⟩⟩,⟨⟨(R u12 Z161 12),Z1537,Z2683,Z3707⟩,⟨Z883,Z1822,(R (R Z2881 u52 52) u64 64),Z3882⟩,⟨(R u85 Z1061 85),Z2026,Z3158,Z4045⟩,⟨Z1228,(R u63 Z2390 63),Z3462,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1316,(R u108 Z2479 108),Z3546⟩,⟨(R u42 Z469 42),Z1656,(R u101 (R u85 Z2746 85) 101),Z3764⟩,⟨Z931,(R u101 Z1891 101),(R u121 Z2930 121),Z3982⟩,⟨(R u85 Z1108 85),(R u42 Z2135 42),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4087⟩⟩,⟨⟨(R u65 Z64 65),(R u124 Z1435 124),Z2590,Z3613⟩,⟨(R u78 Z698 78),Z1728,Z2794,Z3817⟩,⟨(R Z988 u91 91),(R u101 Z1933 101),(R u121 Z2977 121),Z4005⟩,⟨(R u85 Z1168 85),(R u124 (R u108 Z2257 108) 124),Z3317,Z4110⟩⟩,⟨⟨(R u65 Z128 65),Z1511,Z2642,Z3656⟩,⟨(R u78 Z817 78),Z1787,Z2838,Z3861⟩,⟨Z1036,(R u101 Z1985 101),(R u124 Z3100 124),Z4029⟩,⟨Z1214,(R Z2353 u14 14),Z3340,Z4142⟩⟩,⟨⟨Z186,Z1541,(R u124 Z2687 124),Z3713⟩,⟨Z898,(R (R Z1842 u44 44) u52 52),Z2887,Z3886⟩,⟨(R u85 Z1066 85),Z2031,(R (R Z3181 u58 58) u64 64),Z4066⟩,⟨Z1235,(R u63 (R u15 Z2398 15) 63),Z3495,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1335,(R u57 Z2490 57),Z3568⟩,⟨(R u78 Z491 78),(R u37 (R u1 Z1672 1) 37),Z2766,Z3780⟩,⟨(R u27 Z941 27),(R u101 Z1898 101),(R u121 Z2935 121),Z3988⟩,⟨Z1128,(R (R (R u42 Z2143 42) u44 44) u58 58),(R u63 (R (R Z3237 u31 31) u59 59) 63),Z4091⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1456 21),Z2594,Z3617⟩,⟨(R u78 Z723 78),Z1750,Z2802,Z3825⟩,⟨Z995,(R u101 Z1938 101),(R u124 (R u121 Z3028 121) 124),Z4013⟩,⟨Z1187,(R u37 Z2278 37),Z3322,Z4126⟩⟩,⟨⟨(R u12 Z150 12),(R Z1521 u14 14),Z2646,Z3663⟩,⟨(R u21 (R u1 Z836 1) 21),Z1799,(R Z2856 u127 127),Z3874⟩,⟨Z1040,(R u101 Z1998 101),(R u57 Z3112 57),Z4036⟩,⟨Z1218,(R u78 Z2370 78),Z3432,Z4148⟩⟩,⟨⟨Z300,(R u78 Z1545 78),(R u124 Z2691 124),Z3719⟩,⟨Z904,(R u108 Z1849 108),Z2907,Z3903⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2045,Z3188,Z4071⟩,⟨(R u57 (R u27 Z1251 27) 57),(R (R Z2432 u79 79) u127 127),Z3509,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1339,Z2560,Z3574⟩,⟨(R u12 Z576 12),(R u101 (R u65 Z1698 65) 101),Z2771,Z3786⟩,⟨(R u27 Z954 27),(R u37 Z1907 37),(R u121 Z2940 121),Z3997⟩,⟨(R u21 Z1141 21),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3304,Z4099⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1481 85),(R (R Z2618 u52 52) u59 59),Z3632⟩,⟨(R u15 (R u12 Z782 12) 15),(R Z1762 u106 106),(R u63 Z2811 63),Z3829⟩,⟨(R Z1012 u52 52),(R u37 Z1959 37),(R u124 (R u108 Z3088 108) 124),Z4020⟩,⟨Z1197,Z2325,Z3328,Z4131⟩⟩,⟨⟨Z157,(R u78 Z1529 78),(R u124 Z2678 124),Z3670⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,Z2863,Z3878⟩,⟨(R u21 Z1050 21),Z2019,(R u121 Z3137 121),Z4041⟩,⟨Z1223,(R u63 Z2385 63),Z3437,Z4154⟩⟩,⟨⟨Z401,(R (R (R Z1605 u79 79) u91 91) u127 127),Z2700,Z3746⟩,⟨Z922,(R u108 Z1862 108),Z2911,Z3908⟩,⟨(R u21 Z1080 21),Z2064,Z3199,Z4075⟩,⟨(R Z1282 u91 91),(R (R Z2456 u44 44) u64 64),Z3515,(R Z1282 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1312 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3525⟩,⟨Z455,(R (R Z1632 u28 28) u64 64),(R u101 (R u85 Z2736 85) 101),Z3761⟩,⟨Z927,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z3914⟩,⟨(R u85 Z1104 85),(R u121 Z2106 121),Z3208,Z4084⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59),Z2580,Z3589⟩,⟨Z618,Z1724,Z2791,Z3810⟩,⟨Z972,(R u37 Z1913 37),(R u124 (R u121 Z2973 121) 124),Z4002⟩,⟨(R u85 Z1159 85),(R u108 Z2205 108),(R u124 Z3309 124),Z4107⟩⟩,⟨⟨(R u65 Z117 65),Z1501,Z2636,Z3652⟩,⟨(R u12 Z795 12),Z1775,(R u63 Z2823 63),Z3840⟩,⟨Z1020,(R u37 Z1970 37),(R u124 Z3096 124),Z4026⟩,⟨Z1203,(R u42 Z2341 42),Z3337,Z4137⟩⟩,⟨⟨Z173,(R u78 Z1538 78),(R u124 Z2684 124),Z3708⟩,⟨Z894,Z1831,(R Z2883 u64 64),Z3883⟩,⟨(R u85 Z1062 85),Z2028,Z3178,Z4046⟩,⟨Z1229,(R u15 Z2391 15),Z3467,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1322,(R u108 Z2480 108),Z3563⟩,⟨(R u42 (R u12 Z474 12) 42),Z1657,Z2753,Z3775⟩,⟨Z932,(R u101 Z1892 101),(R u121 Z2931 121),Z3983⟩,⟨(R u85 Z1109 85),(R (R (R u42 Z2138 42) u44 44) u58 58),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4088⟩⟩,⟨⟨(R u65 Z65 65),(R u124 Z1438 124),Z2591,Z3614⟩,⟨(R u78 Z710 78),(R u42 Z1729 42),Z2796,Z3820⟩,⟨Z989,(R u101 Z1934 101),(R u121 Z2979 121),Z4008⟩,⟨(R u85 Z1169 85),(R u124 (R u108 Z2266 108) 124),Z3318,Z4112⟩⟩,⟨⟨(R u65 Z130 65),Z1513,Z2643,Z3658⟩,⟨(R u78 Z818 78),Z1791,Z2839,Z3866⟩,⟨Z1037,(R u101 Z1987 101),Z3105,Z4030⟩,⟨Z1215,Z2358,Z3341,Z4143⟩⟩,⟨⟨(R (R Z271 u5 5) u14 14),(R u78 Z1542 78),(R u124 Z2688 124),Z3715⟩,⟨Z899,(R (R Z1843 u44 44) u52 52),Z2894,Z3899⟩,⟨(R u85 Z1068 85),Z2034,(R Z3182 u64 64),Z4067⟩,⟨(R u57 (R u27 Z1239 27) 57),(R u63 Z2399 63),Z3501,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1336,(R u121 Z2516 121),Z3569⟩,⟨(R u78 Z502 78),(R u37 (R u1 Z1677 1) 37),Z2767,Z3782⟩,⟨(R u27 Z944 27),(R u101 Z1901 101),(R u121 Z2936 121),Z3989⟩,⟨Z1129,Z2170,(R u124 Z3301 124),Z4092⟩⟩,⟨⟨(R u65 Z70 65),(R Z1470 u31 31),Z2613,Z3618⟩,⟨(R (R u15 (R Z747 u11 11) 15) u31 31),Z1754,Z2803,Z3826⟩,⟨Z1001,(R u101 Z1939 101),(R u121 Z3039 121),Z4014⟩,⟨Z1189,(R u37 Z2287 37),Z3325,Z4127⟩⟩,⟨⟨Z151,(R Z1524 u14 14),Z2674,Z3665⟩,⟨(R u21 (R u1 Z842 1) 21),Z1801,(R Z2858 u127 127),Z3875⟩,⟨Z1041,Z2011,(R u63 (R u57 Z3117 57) 63),Z4037⟩,⟨Z1220,(R u78 Z2371 78),Z3433,Z4149⟩⟩,⟨⟨(R Z323 u5 5),(R u78 Z1546 78),Z2692,Z3721⟩,⟨Z906,(R u108 Z1853 108),Z2908,Z3904⟩,⟨(R u21 Z1077 21),Z2049,Z3192,Z4072⟩,⟨(R u121 Z1268 121),Z2435,Z3510,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1340,(R (R Z2562 u52 52) u58 58),Z3575⟩,⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2776,Z3787⟩,⟨(R u27 Z956 27),(R u37 Z1908 37),(R u121 Z2941 121),Z3998⟩,⟨(R u21 Z1142 21),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3305,Z4100⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1490 85),(R (R Z2619 u52 52) u59 59),Z3635⟩,⟨(R u15 (R u12 Z783 12) 15),(R Z1763 u106 106),Z2812,Z3830⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1960 37),(R u124 (R u108 Z3090 108) 124),Z4021⟩,⟨Z1199,Z2329,Z3331,Z4133⟩⟩,⟨⟨(R u12 Z158 12),Z1530,Z2680,Z3672⟩,⟨(R u85 (R u65 Z868 65) 85),Z1813,Z2869,Z3879⟩,⟨(R u21 Z1053 21),Z2022,(R u121 Z3138 121),Z4042⟩,⟨Z1225,(R u15 Z2386 15),Z3439,Z4155⟩⟩,⟨⟨Z402,Z1606,(R u37 (R u21 Z2710 21) 37),Z3756⟩,⟨Z923,Z1867,(R u57 Z2923 57),Z3909⟩,⟨(R u21 Z1081 21),(R u57 (R u42 Z2067 42) 57),Z3204,Z4077⟩,⟨Z1288,(R Z2457 u44 44),Z3517,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1314 u28 28) u58 58),(R u108 Z2472 108),Z3540⟩,⟨Z459,Z1653,(R u101 (R u85 Z2742 85) 101),Z3762⟩,⟨Z929,(R u101 Z1889 101),(R u57 Z2928 57),Z3916⟩,⟨(R u85 Z1106 85),(R Z2112 u106 106),Z3209,Z4085⟩⟩,⟨⟨Z61,Z1431,Z2588,Z3598⟩,⟨(R (R Z643 u5 5) u14 14),(R u42 Z1726 42),Z2792,Z3813⟩,⟨Z981,Z1931,(R u124 (R u121 Z2974 121) 124),Z4003⟩,⟨(R u85 Z1166 85),Z2222,Z3310,Z4108⟩⟩,⟨⟨(R u65 Z118 65),Z1504,Z2639,Z3653⟩,⟨(R u12 Z796 12),Z1782,(R u63 Z2824 63),Z3841⟩,⟨Z1026,(R u37 Z1972 37),(R u124 (R u108 Z3097 108) 124),Z4027⟩,⟨Z1205,Z2343,Z3338,Z4139⟩⟩,⟨⟨Z177,Z1539,Z2685,Z3710⟩,⟨Z896,(R (R Z1839 u44 44) u52 52),(R (R Z2884 u52 52) u64 64),Z3884⟩,⟨(R u85 Z1064 85),Z2029,(R (R Z3179 u58 58) u64 64),Z4048⟩,⟨Z1230,(R u63 (R u15 Z2392 15) 63),Z3488,Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1325,Z2485,Z3564⟩,⟨(R u42 (R u12 Z475 12) 42),Z1658,Z2764,Z3776⟩,⟨Z934,(R u101 Z1894 101),(R u121 Z2932 121),Z3984⟩,⟨(R u85 Z1111 85),(R (R (R u42 Z2140 42) u44 44) u58 58),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),Z4089⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1441 u76 76) u91 91),Z2592,Z3615⟩,⟨(R u78 Z719 78),(R u42 Z1732 42),Z2797,Z3823⟩,⟨Z990,(R u101 Z1936 101),(R u121 Z2981 121),Z4009⟩,⟨(R u85 Z1170 85),(R u108 (R (R Z2271 u76 76) u106 106) 108),Z3319,Z4124⟩⟩,⟨⟨Z141,Z1515,Z2644,Z3660⟩,⟨(R u78 Z819 78),Z1797,Z2842,Z3868⟩,⟨Z1038,(R u101 Z1995 101),(R u63 (R u57 Z3106 57) 63),Z4032⟩,⟨Z1216,(R u78 Z2365 78),Z3380,Z4144⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1543 78),Z2689,Z3716⟩,⟨Z901,(R (R Z1844 u44 44) u52 52),Z2900,Z3900⟩,⟨(R u85 Z1069 85),Z2035,(R (R Z3184 u58 58) u64 64),Z4069⟩,⟨(R u57 Z1242 57),(R u63 (R u15 Z2401 15) 63),Z3505,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1337,Z2537,Z3570⟩,⟨(R (R Z509 u76 76) u106 106),(R u37 (R u1 Z1678 1) 37),Z2768,Z3783⟩,⟨(R u27 Z945 27),(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z3993⟩,⟨(R u21 Z1130 21),(R (R Z2191 u44 44) u59 59),(R u124 Z3302 124),Z4095⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1475 85),(R (R Z2615 u52 52) u59 59),Z3619⟩,⟨(R (R u15 (R Z749 u11 11) 15) u31 31),Z1757,Z2804,Z3827⟩,⟨(R Z1010 u28 28),(R u101 Z1941 101),(R u124 Z3085 124),Z4017⟩,⟨Z1191,(R u37 Z2291 37),Z3326,Z4128⟩⟩,⟨⟨(R u12 Z155 12),(R Z1525 u14 14),(R u124 Z2675 124),Z3666⟩,⟨(R u21 (R u1 Z847 1) 21),Z1808,Z2859,Z3876⟩,⟨(R u21 Z1045 21),Z2016,(R u63 (R u57 Z3118 57) 63),Z4038⟩,⟨Z1221,(R u78 Z2375 78),Z3434,Z4150⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1602 u79 79) u91 91) u127 127),(R u124 Z2693 124),Z3722⟩,⟨Z908,(R u108 Z1855 108),Z2909,Z3905⟩,⟨(R u21 Z1078 21),Z2056,Z3193,Z4073⟩,⟨(R u121 Z1271 121),Z2437,Z3512,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R Z2563 u52 52) u58 58),Z3577⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z2777,Z3789⟩,⟨Z959,(R u37 Z1909 37),(R u121 Z2942 121),Z3999⟩,⟨(R Z1154 u31 31),(R (R Z2196 u11 11) u59 59),Z3306,Z4104⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1493 85),(R Z2620 u59 59),Z3644⟩,⟨(R u15 (R u12 Z784 12) 15),Z1765,Z2813,Z3831⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1961 37),(R u124 Z3091 124),Z4022⟩,⟨Z1200,(R u42 Z2330 42),Z3333,Z4134⟩⟩,⟨⟨(R u12 Z159 12),(R u78 Z1532 78),(R u124 Z2681 124),Z3689⟩,⟨(R u85 (R u65 Z873 65) 85),Z1818,Z2875,Z3880⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2023,(R u121 Z3150 121),Z4043⟩,⟨Z1226,(R u63 Z2388 63),Z3449,Z4158⟩⟩,⟨⟨Z403,(R (R (R Z1628 u28 28) u31 31) u64 64),(R u37 (R u21 Z2716 21) 37),Z3758⟩,⟨Z924,(R u37 Z1873 37),(R u57 Z2924 57),Z3910⟩,⟨(R u21 Z1083 21),(R u57 (R u42 Z2070 42) 57),Z3205,Z4079⟩,⟨Z1305,(R (R Z2458 u44 44) u64 64),Z3519,Z1305⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1315,(R u108 Z2473 108),Z3545⟩,⟨(R u42 (R u12 Z463 12) 42),Z1655,(R u101 (R u85 Z2745 85) 101),Z3763⟩,⟨Z930,(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3981⟩,⟨(R u85 Z1107 85),(R u42 Z2124 42),Z3210,Z4086⟩⟩,⟨⟨(R u65 Z63 65),(R u124 Z1433 124),Z2589,Z3603⟩,⟨(R (R Z670 u69 69) u79 79),(R u42 Z1727 42),Z2793,Z3816⟩,⟨(R Z983 u91 91),(R u101 Z1932 101),(R u124 (R u121 Z2976 121) 124),Z4004⟩,⟨(R u85 Z1167 85),(R u124 (R u108 Z2255 108) 124),(R Z3314 u127 127),Z4109⟩⟩,⟨⟨(R u65 Z126 65),Z1507,Z2641,Z3654⟩,⟨Z797,Z1785,Z2829,Z3854⟩,⟨Z1029,(R u37 Z1973 37),(R u124 (R u108 Z3098 108) 124),Z4028⟩,⟨Z1213,(R u42 Z2346 42),Z3339,Z4141⟩⟩,⟨⟨Z179,(R u78 Z1540 78),Z2686,Z3712⟩,⟨Z897,(R Z1840 u44 44),(R (R Z2885 u52 52) u64 64),Z3885⟩,⟨(R u85 Z1065 85),Z2030,(R (R Z3180 u58 58) u64 64),Z4065⟩,⟨Z1231,(R u63 Z2394 63),Z3491,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1328,Z2488,Z3566⟩,⟨(R u42 Z479 42),(R u37 (R u1 Z1666 1) 37),Z2765,Z3778⟩,⟨Z936,(R u101 Z1896 101),(R u121 Z2934 121),Z3987⟩,⟨(R u85 Z1112 85),(R (R (R u42 Z2141 42) u44 44) u58 58),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),Z4090⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1452 21),Z2593,Z3616⟩,⟨(R u78 Z722 78),Z1735,Z2799,Z3824⟩,⟨Z992,(R u101 Z1937 101),(R u124 (R u121 Z3027 121) 124),Z4010⟩,⟨Z1182,Z2276,Z3321,Z4125⟩⟩,⟨⟨(R u12 Z149 12),Z1518,Z2645,Z3661⟩,⟨Z823,Z1798,Z2851,Z3873⟩,⟨Z1039,(R u101 Z1996 101),(R u57 Z3111 57),Z4035⟩,⟨Z1217,Z2369,Z3388,Z4146⟩⟩,⟨⟨(R u78 Z287 78),Z1544,(R u124 Z2690 124),Z3718⟩,⟨Z903,(R u108 Z1846 108),Z2906,Z3901⟩,⟨(R u85 Z1073 85),Z2043,Z3186,Z4070⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u63 (R u15 Z2402 15) 63),Z3508,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1338,Z2541,Z3572⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u101 (R u65 Z1692 65) 101),Z2770,Z3784⟩,⟨Z946,(R u37 Z1906 37),(R u121 Z2939 121),Z3994⟩,⟨(R u21 Z1133 21),(R (R (R Z2193 u11 11) u44 44) u59 59),(R u124 Z3303 124),Z4096⟩⟩,⟨⟨Z88,(R u85 Z1478 85),(R (R Z2616 u52 52) u59 59),Z3620⟩,⟨Z777,(R Z1760 u106 106),Z2806,Z3828⟩,⟨(R (R Z1011 u28 28) u52 52),Z1958,(R u124 (R u108 Z3086 108) 124),Z4019⟩,⟨Z1193,(R u101 Z2322 101),Z3327,Z4129⟩⟩,⟨⟨(R u12 Z156 12),Z1527,Z2677,Z3668⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,Z2862,Z3877⟩,⟨(R u21 Z1046 21),Z2017,(R u57 Z3124 57),Z4040⟩,⟨Z1222,Z2382,Z3436,Z4152⟩⟩,⟨⟨Z372,(R (R (R Z1604 u79 79) u91 91) u127 127),Z2696,Z3724⟩,⟨Z920,(R u108 Z1859 108),Z2910,Z3906⟩,⟨(R u21 Z1079 21),Z2057,Z3198,Z4074⟩,⟨(R u121 Z1280 121),Z2439,Z3514,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59),(R (R Z2565 u52 52) u58 58),Z3578⟩,⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),Z1712,Z2778,Z3791⟩,⟨Z968,(R u37 Z1910 37),(R u121 Z2943 121),Z4000⟩,⟨(R u85 Z1156 85),(R u108 Z2198 108),(R u124 Z3307 124),Z4105⟩⟩,⟨⟨(R Z113 u11 11),Z1496,Z2627,Z3645⟩,⟨(R u15 Z787 15),Z1771,(R u63 Z2814 63),Z3832⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1962 37),(R u124 (R u108 Z3092 108) 124),Z4024⟩,⟨Z1201,(R u42 Z2335 42),Z3334,Z4135⟩⟩,⟨⟨Z160,(R u78 Z1536 78),(R u124 Z2682 124),Z3690⟩,⟨(R u85 (R u65 Z875 65) 85),Z1819,(R (R Z2880 u52 52) u64 64),Z3881⟩,⟨(R u85 Z1060 85),Z2025,(R Z3155 u127 127),Z4044⟩,⟨Z1227,(R u15 Z2389 15),Z3460,Z4159⟩⟩,⟨⟨Z404,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u37 (R u21 Z2719 21) 37),Z3759⟩,⟨Z925,(R u37 Z1875 37),(R u57 Z2925 57),Z3911⟩,⟨(R u21 Z1085 21),(R u57 (R u42 Z2074 42) 57),Z3206,Z4080⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2459 u64 64),Z3521,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
