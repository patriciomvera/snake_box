import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s2690538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456722931776) (lf 57349) (lf 57349)) (lf 1433763) (lf 6376005711) (lf 7584210991)) (node (lf 92918464454791) (lf 106114751766673) (lf 50583239688212) (lf 68727731888189)) (node (lf 5838659603) (lf 11658900734477227950124) (lf 139103053717709) (lf 3227955)) (node (lf 29139809902597) (lf 55531042021381) (lf 1044961022799544484) (lf 125353990062096))) (node (node (node (lf 873787397950718084) (lf 1925187) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 16040845519) (lf 62129789829168)) (node (lf 44532435656713) (lf 1466515) (lf 122610110881943) (lf 8188182590)) (node (lf 14698111123) (lf 16980091053) (lf 778327) (lf 3342663)) (node (lf 125906229436549) (lf 56630687948871) (lf 9076843046387410583718) (lf 14228414548))) (node (node (node (lf 13221666949) (lf 125358687682646) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 132506252353743) (lf 1007667)) (node (lf 5570224147) (lf 12819161239) (lf 8255152219) (lf 3260675)) (node (lf 6375858199) (lf 35738221944865) (lf 141302345490641) (lf 3293533)) (node (lf 15503581351) (lf 630851) (lf 1941739) (lf 16912769148))) (node (node (node (lf 13355835527) (lf 138553766936676) (lf 13355835527) (lf 13355835527)) (lf 62126769446957) (lf 102157552558725185994768402) (lf 16577781975)) (node (lf 46732801122309) (lf 12685107355) (lf 68725718556749) (lf 3211559)) (node (lf 12953329809) (lf 565315) (lf 8634112179769926238370) (lf 3285391)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 139104396091621) (lf 13087703092)))) (node (node (node (node (lf 286739) (lf 138551351017536) (lf 286739) (lf 286739)) (lf 1925307) (lf 7449731143) (lf 132507192058063)) (node (lf 1207006484530044932) (lf 132504104607913) (lf 972894631594852500) (lf 68727664771132)) (node (lf 117657878806662) (lf 12685107381) (lf 1826911) (lf 3277117)) (node (lf 55528894275589) (lf 125907840311429) (lf 61029808365639) (lf 138548129792016))) (node (node (node (lf 4630585349) (lf 16107724912) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 6510223439) (lf 132507192107185)) (node (lf 6493974569610265067656) (lf 29140480991253) (lf 8191327264458147414166) (lf 141304224686273)) (node (lf 14832378005) (lf 4362592303) (lf 123160269373646) (lf 3260747)) (node (lf 1368103) (lf 127007486173319) (lf 128108608659625) (lf 15033720928))) (node (node (node (lf 2617319431) (lf 131955757547606) (lf 2617319431) (lf 2617319431)) (lf 12819226767) (lf 123709085556881) (lf 67076786634802)) (node (lf 14161191059) (lf 135251876954262) (lf 16846135515) (lf 3260685)) (node (lf 423372451980951566) (lf 35738154827808) (lf 141302345441489) (lf 3228003)) (node (lf 1384489) (lf 1695949) (lf 1941613) (lf 13087604776))) (node (node (node (lf 7305658333200028598407) (lf 138553901154406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446929) (lf 14698602707) (lf 1024123)) (node (lf 117110136283283) (lf 12550824091) (lf 123709890978005) (lf 3162411)) (node (lf 1335331) (lf 1614019) (lf 59930162274341) (lf 3187075)) (node (lf 385069) (lf 7315628109) (lf 139104396091565) (lf 125356405981236)))) (node (node (node (node (lf 1204357) (lf 14362894422) (lf 1204357) (lf 1204357)) (lf 4094042157) (lf 4058707078566841466894) (lf 1080995317913600174)) (node (lf 13758505101) (lf 1466419) (lf 52232641470535) (lf 139105067180221)) (node (lf 2214764553) (lf 12953559221) (lf 6510338135) (lf 3178821)) (node (lf 99517413531813) (lf 1026937276495052932) (lf 60480052543526) (lf 12080930868))) (node (node (node (lf 9463472261) (lf 123159530176596) (lf 9463472261) (lf 9463472261)) (lf 4228259887) (lf 6510223437) (lf 9445818464107210014928)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 9076798001593970114710) (lf 141304157569216)) (node (lf 990895282450497676) (lf 516143) (lf 53332689952801) (lf 3211601)) (node (lf 10846892702916925472774) (lf 5436399685) (lf 128108541542568) (lf 15436374118))) (node (node (node (lf 4764917767) (lf 15033262176) (lf 4764917767) (lf 4764917767)) (lf 35737416622121) (lf 1008921229322190992) (lf 2023603)) (node (lf 7748434236364146507923) (lf 4228358203) (lf 9224371956933029675162) (lf 3326229)) (node (lf 532513) (lf 141300197744801) (lf 9445746397716005191840) (lf 3195245)) (node (lf 22542538801160) (lf 1695939) (lf 68727060930637) (lf 125355600674856))) (node (node (node (lf 2751537159) (lf 16913358972) (lf 2751537159) (lf 2751537159)) (lf 106114751783081) (lf 1744981) (lf 1007675)) (node (lf 117110136283269) (lf 68723839311931) (lf 14832853205) (lf 3309867)) (node (lf 811043) (lf 1613893) (lf 486444291670442020) (lf 92368640737296)) (node (lf 385059) (lf 14832738501) (lf 139104127393965) (lf 131953475846196)))) (node (node (node (node (lf 1335431) (lf 15302418532) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 14027448463) (lf 62129856946225)) (node (lf 113809185431687) (lf 1482931) (lf 47834259308566) (lf 1139548160517701820)) (node (lf 2147647496) (lf 16980123837) (lf 6376087639) (lf 3162439)) (node (lf 125906229469349) (lf 5302181895) (lf 128108608413863) (lf 1597475))) (node (node (node (lf 10000375941) (lf 15772319828) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 6510223377) (lf 9445818464106941382832)) (node (lf 3422724115) (lf 103366241173652) (lf 15034163412) (lf 3187075)) (node (lf 4228128791) (lf 1581121) (lf 53332622835744) (lf 3277139)) (node (lf 11342766215) (lf 4698177544) (lf 893035) (lf 1925283))) (node (node (node (lf 11208302727) (lf 126459138850916) (lf 11208302727) (lf 11208302727)) (lf 35737416605737) (lf 6107603027) (lf 1859795)) (node (lf 46732801122323) (lf 4228341811) (lf 68725718605909) (lf 3227941)) (node (lf 6510092321) (lf 9445602264933595480224) (lf 1859683) (lf 3342701)) (node (lf 128104984289447) (lf 1925339) (lf 68726792429613) (lf 131952670539816))) (node (node (lf 2751602697) (lf 132503030849681) (lf 51132995510293) (lf 16846119099)) (node (lf 5838659603) (lf 68723839311917) (lf 15101305045) (lf 3244337)) (node (lf 1859747) (lf 6778691653) (lf 128108474179749) (lf 13087408144)) (node (lf 10994736881380318609442) (lf 15906480269) (lf 1957999) (lf 116561118134336))))) (node (node (node (node (node (lf 155655) (lf 12885778496) (lf 155655) (lf 155655)) (lf 1532079) (lf 7449747535) (lf 7449927759)) (node (lf 92918464454789) (lf 132504104607917) (lf 121510599237829) (lf 68726792364093)) (node (lf 5838659591) (lf 106115557187765) (lf 14832804045) (lf 3277107)) (node (lf 55528894308389) (lf 97926681115943859833552900) (lf 1062975421309026468) (lf 126453501706256))) (node (node (node (lf 1089541) (lf 1597547) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 16040714383) (lf 62129789599792)) (node (lf 44533509398537) (lf 1482805) (lf 119311441649815) (lf 8188051518)) (node (lf 119859250946194) (lf 1564735) (lf 778319) (lf 3162443)) (node (lf 6641602578041397330052) (lf 56630687883271) (lf 9076870068535266164902) (lf 14362001443))) (node (node (node (lf 13221798021) (lf 126458199326806) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 123709085573265) (lf 811091)) (node (lf 10134659219) (lf 104465551376534) (lf 6376087635) (lf 3293443)) (node (lf 423355958903881742) (lf 35738289143856) (lf 123710025113761) (lf 3342685)) (node (lf 127005338427527) (lf 745549) (lf 1958123) (lf 98967321215016))) (node (node (node (lf 11208417415) (lf 15435915366) (lf 11208417415) (lf 11208417415)) (lf 35737416572945) (lf 14430150867) (lf 2023655)) (node (lf 10182981059645083369476) (lf 16845873339) (lf 12839366271999406669900) (lf 3227943)) (node (lf 15100813457) (lf 581699) (lf 1876069) (lf 3309935)) (node (lf 1044928033423917192) (lf 7315529805) (lf 132507057823949) (lf 116560312827956)))) (node (node (node (node (lf 548883) (lf 14227767363) (lf 548883) (lf 548883)) (lf 1053944579064430754) (lf 5302181903) (lf 132507192058031)) (node (lf 9731940485) (lf 132503030800529) (lf 990909030104334484) (lf 563017030879117372)) (node (lf 2214780949) (lf 139100906021045) (lf 6510338139) (lf 3309885)) (node (lf 88253503491431971867082756) (lf 125908377182341) (lf 56631493189671) (lf 11274616867))) (node (node (node (lf 2483200005) (lf 16912449603) (lf 2483200005) (lf 2483200005)) (lf 8707709976289488437388) (lf 7583965263) (lf 132507057856721)) (node (lf 7674566190327676371080) (lf 33538661720085) (lf 9076798002144061571222) (lf 141304224555201)) (node (lf 990879889287708812) (lf 4362592303) (lf 1843297) (lf 3293515)) (node (lf 25841275035655) (lf 127008023044231) (lf 132506789404841) (lf 15301640227))) (node (node (node (lf 4764803079) (lf 138552827412566) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 132505178579089) (lf 2056439)) (node (lf 10403111059) (lf 135252682260630) (lf 16846151899) (lf 3178773)) (node (lf 423372451578298382) (lf 106115691421873) (lf 141302345441441) (lf 3309923)) (node (lf 26940786663461) (lf 1679555) (lf 68727060930661) (lf 116559507521576))) (node (node (node (lf 1122313) (lf 16107044971) (lf 1122313) (lf 1122313)) (lf 91880723694654925561987088) (lf 14430134419) (lf 8389615707)) (node (lf 12147925125) (lf 16845856923) (lf 139103322218715) (lf 3195179)) (node (lf 303139) (lf 1630403) (lf 59380406698052) (lf 3219847)) (node (lf 368675) (lf 14027432133) (lf 139104127590605) (lf 126455917625396)))) (node (node (node (node (lf 1335429) (lf 15033172035) (lf 1335429) (lf 1335429)) (lf 7315267629) (lf 14027448519) (lf 1076488969238724782)) (node (lf 918828891648401540) (lf 3959857203) (lf 52232641372183) (lf 1153060609606910172)) (node (lf 2147663892) (lf 139101174472885) (lf 6510338127) (lf 3227973)) (node (lf 95119098552453) (lf 1630279) (lf 56631426072614) (lf 12885426211))) (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 7583965261) (lf 9445818464107210014896)) (node (lf 1204243) (lf 32988905898004) (lf 123709622509781) (lf 141304157438144)) (node (lf 990895282853150860) (lf 12953575611) (lf 53332555735073) (lf 3293521)) (node (lf 10847144907794593103878) (lf 5436399625) (lf 131957033582760) (lf 876579))) (node (node (node (lf 4765048839) (lf 15772418144) (lf 4765048839) (lf 4765048839)) (lf 62125695688745) (lf 1080978823360118928) (lf 2056419)) (node (lf 1220629) (lf 4094124083) (lf 1810525) (lf 3293467)) (node (lf 794657) (lf 869299194305052832) (lf 9445746397716005126304) (lf 3244397)) (node (lf 26391030841352) (lf 1794255) (lf 68727060930605) (lf 126455112319016))) (node (node (node (lf 2751537157) (lf 138554572243056) (lf 2751537157) (lf 2751537157)) (lf 132503030849705) (lf 51132995625029) (lf 8255135803)) (node (lf 954862087049461892) (lf 68723570860085) (lf 16980353243) (lf 3326251)) (node (lf 1351843) (lf 5704884293) (lf 59380406452260) (lf 98965710602256)) (node (lf 483375) (lf 15906480325) (lf 8855504637150434525356) (lf 138550545711156)))) (node (node (node (node (lf 1597575) (lf 15435874371) (lf 1597575) (lf 1597575)) (lf 11879686309) (lf 14966972615) (lf 62129856716849)) (node (lf 113811198713999) (lf 12550840499) (lf 51682885550102) (lf 1153060608667254972)) (node (lf 1269787) (lf 12685058221) (lf 6376087639) (lf 3211591)) (node (lf 125905424130181) (lf 6912925767) (lf 131407143297191) (lf 1335363))) (node (node (node (lf 11074117765) (lf 131955623329876) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 7583965201) (lf 9445818463007429755056)) (node (lf 5570207763) (lf 99517749035156) (lf 1794139) (lf 3195139)) (node (lf 6375612439) (lf 35738356260913) (lf 53332488618016) (lf 3178845)) (node (lf 15503532199) (lf 5369282568) (lf 909419) (lf 16107044899))) (node (node (node (lf 13355786375) (lf 15301697636) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 5704933395) (lf 1859763)) (node (lf 3556941829) (lf 8254906427) (lf 53332555767885) (lf 3309861)) (node (lf 4362346513) (lf 1153027620231053472) (lf 6913040483) (lf 3162479)) (node (lf 128104984289445) (lf 1053962173398220994) (lf 110016382146554406048989228) (lf 138549740404776))) (node (node (lf 139273) (lf 106114751766697) (lf 50583239802948) (lf 1135045110511911098)) (node (lf 188423) (lf 68723570810925) (lf 139103322218701) (lf 3260721)) (node (lf 1351717) (lf 5704818693) (lf 130307497435301) (lf 116557896908816)) (node (lf 1433773) (lf 8707854109071898083468) (lf 7584211047) (lf 117660629778496))))) (node (node (node (node (node (lf 286727) (lf 15772155968) (lf 286727) (lf 286727)) (lf 1925295) (lf 5436465167) (lf 7449927727)) (node (lf 79174032212100) (lf 132503030833297) (lf 990910679573217476) (lf 68727664902236)) (node (lf 14429642899) (lf 12953559227) (lf 16980353237) (lf 3178813)) (node (lf 55528088969221) (lf 125908377247941) (lf 1062977070777794724) (lf 15771762704))) (node (node (node (lf 1409359877) (lf 1925315) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 8781650092566125265038) (lf 62129655382064)) (node (lf 44533509529617) (lf 33538661834789) (lf 122609976533143) (lf 7382745150)) (node (lf 12684894363) (lf 4362592315) (lf 123710025195735) (lf 3195211)) (node (lf 8412490009117514285188) (lf 98531217821735768159698950) (lf 9076870067985174806694) (lf 14362632278))) (node (node (node (lf 1105927) (lf 14362173526) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 132505178595473) (lf 811059)) (node (lf 10403094675) (lf 135252682358950) (lf 4501428942933745877018) (lf 3326211)) (node (lf 423372451980984342) (lf 35738289143840) (lf 123709890961617) (lf 3318163)) (node (lf 15503515783) (lf 745551) (lf 1925347) (lf 105564391079976))) (node (node (node (lf 13355901063) (lf 15772467302) (lf 13355901063) (lf 13355901063)) (lf 62126769446953) (lf 14698586323) (lf 2023639)) (node (lf 12147925139) (lf 12819325083) (lf 12839492374438441861196) (lf 3309863)) (node (lf 15101075617) (lf 680003) (lf 59930162520101) (lf 3342703)) (node (lf 1044931881915957384) (lf 6241755205) (lf 132507057823917) (lf 117659824472116)))) (node (node (node (node (lf 9518817198302440767492) (lf 14228676692) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417261) (lf 7449862223) (lf 132507191861423)) (node (lf 112709673787525) (lf 132504104607889) (lf 990910679573102740) (lf 68726725247036)) (node (lf 1543675913) (lf 16980091067) (lf 6510338139) (lf 3326269)) (node (lf 88255274378863047984037892) (lf 954875284410613892) (lf 61029808136231) (lf 11275624488))) (node (node (node (lf 4630683653) (lf 16913031292) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 62128917192783) (lf 141303419314385)) (node (lf 7674638256168252850316) (lf 32988906012708) (lf 9076770979996205891734) (lf 141303419248833)) (node (lf 990895282853200020) (lf 532543) (lf 53332690051153) (lf 3342667)) (node (lf 56628003282983) (lf 963883583311200390) (lf 132506789388457) (lf 15302156388))) (node (node (node (lf 1543626759) (lf 125359358771296) (lf 1543626759) (lf 1543626759)) (lf 16040452239) (lf 132506252353681) (lf 2023651)) (node (lf 12013723795) (lf 1107989973884518550) (lf 14967070875) (lf 3227925)) (node (lf 1318945) (lf 106115691323553) (lf 9445746397716005191888) (lf 3342691)) (node (lf 26940786647049) (lf 1794253) (lf 62129722662989) (lf 117659019165736))) (node (node (node (lf 2751537159) (lf 16108052592) (lf 2751537159) (lf 2751537159)) (lf 91882494582086001678942224) (lf 14698569875) (lf 8389615675)) (node (lf 14295408773) (lf 1548349) (lf 15101305051) (lf 3244331)) (node (lf 319523) (lf 1728707) (lf 59380406698020) (lf 9663963152)) (node (lf 483373) (lf 14832771277) (lf 139104127590573) (lf 12080472116)))) (node (node (node (node (lf 1597573) (lf 15033983072) (lf 1597573) (lf 1597573)) (lf 4094009381) (lf 14966989007) (lf 1974385)) (node (lf 1171471) (lf 3557187603) (lf 51682885648454) (lf 1153060609606910140)) (node (lf 1476558856) (lf 12953559213) (lf 6510338127) (lf 3293509)) (node (lf 125905692598437) (lf 5839118407) (lf 60480052314150) (lf 12886237248))) (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 4228243495) (lf 62128917192781) (lf 8892402629997261095088)) (node (lf 1543675923) (lf 103915996881045) (lf 14564376788) (lf 141303352131776)) (node (lf 4228128795) (lf 12953575599) (lf 53332622934096) (lf 3162451)) (node (lf 11745435815) (lf 5436383241) (lf 131957033566376) (lf 1925155))) (node (node (node (lf 9597689991) (lf 131956428636256) (lf 9597689991) (lf 9597689991)) (lf 35737416622097) (lf 1728595) (lf 2056403)) (node (lf 3556941843) (lf 4094124059) (lf 53332555817045) (lf 3178789)) (node (lf 4362346513) (lf 1153027620231151792) (lf 9445746397715736690848) (lf 3260781)) (node (lf 26391030824968) (lf 1925327) (lf 62129722466349) (lf 11275165736))) (node (node (lf 73733) (lf 106114751783057) (lf 51132995624981) (lf 16980599003)) (node (lf 1237015) (lf 35738221977645) (lf 123709890928845) (lf 3178801)) (node (lf 1368227) (lf 6778626117) (lf 130307766132933) (lf 105562780467216)) (node (lf 483363) (lf 13758931085) (lf 9298240007368015970476) (lf 12885450816)))) (node (node (node (node (lf 1335443) (lf 15436636262) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 16040714439) (lf 62129722499121)) (node (lf 113261375774854) (lf 12148170899) (lf 122610110881991) (lf 7449862207)) (node (lf 1270064576834265106) (lf 139100905971885) (lf 778331) (lf 3227975)) (node (lf 99517413499013) (lf 5839052807) (lf 9076870068535266394310) (lf 1597603))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 62128917192721) (lf 1007715)) (node (lf 1812127763) (lf 846776247694688404) (lf 6376104027) (lf 3227907)) (node (lf 6375858209) (lf 35738356260897) (lf 141302345490653) (lf 3244381)) (node (lf 127004935774343) (lf 5369266184) (lf 876643) (lf 16107462768))) (node (node (node (lf 10134610055) (lf 15772450916) (lf 10134610055) (lf 10134610055)) (lf 62125695672361) (lf 6107619411) (lf 1728691)) (node (lf 5704425477) (lf 4501284810151336230938) (lf 68725987057749) (lf 3326245)) (node (lf 6509830161) (lf 1153027620096835744) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 792726454291169416) (lf 1679437) (lf 110016824881924623630434348) (lf 105565196386356))) (node (node (lf 2751602697) (lf 97318390276241) (lf 50583239802900) (lf 2072701)) (node (lf 712727) (lf 11658630518499585720364) (lf 15101305037) (lf 3326257)) (node (lf 29140078370853) (lf 6778560517) (lf 1062977070778040516) (lf 117657408552976)) (node (lf 1532077) (lf 1695823) (lf 62129856897103) (lf 123158187999296))))) (node (node (node (node (node (lf 548871) (lf 131954281152576) (lf 548871) (lf 548871)) (lf 1532067) (lf 6375989319) (lf 110620845065368920025317422)) (node (lf 92368171745412) (lf 106114751733905) (lf 990910679573217428) (lf 68727664902204)) (node (lf 14429642887) (lf 139101174472891) (lf 16980353229) (lf 3244349)) (node (lf 55528894341157) (lf 117111747289221) (lf 1892455) (lf 131951059927056))) (node (node (node (lf 2483101701) (lf 16107044931) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 1712209) (lf 141303419363565)) (node (lf 2951623176328392572936) (lf 33538661834773) (lf 9076798002144061571270) (lf 141304224686305)) (node (lf 12684894357) (lf 4362592315) (lf 123710025162959) (lf 3244363)) (node (lf 8412526040113556504708) (lf 127008023109831) (lf 132506789404901) (lf 15033172003))) (node (node (node (lf 1543577607) (lf 15772336214) (lf 1543577607) (lf 1543577607)) (lf 16040452263) (lf 132506252353741) (lf 679987)) (node (lf 12013707411) (lf 135252682358934) (lf 14967087323) (lf 3350935)) (node (lf 423372451980984334) (lf 35738289045536) (lf 141302345474265) (lf 3162467)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 2056427) (lf 11274838056))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 62125695639569) (lf 14295916691) (lf 2056315)) (node (lf 14295408787) (lf 16845889723) (lf 12839492372788973043788) (lf 3326247)) (node (lf 123708011454609) (lf 811075) (lf 55531981545509) (lf 3252619)) (node (lf 1044931881915941000) (lf 7315497029) (lf 139104396091597) (lf 123157382692916)))) (node (node (node (node (lf 1106053) (lf 14362001475) (lf 1106053) (lf 1106053)) (lf 3288703013) (lf 7449731087) (lf 131407143362735)) (node (lf 11611021453) (lf 8855234388183685070992) (lf 1761367) (lf 139105067180253)) (node (lf 2214780937) (lf 106115557138605) (lf 6510338135) (lf 3350935)) (node (lf 88255274414894044026257412) (lf 1026932878448541828) (lf 60480052543558) (lf 12080021539))) (node (node (node (lf 4630814725) (lf 117661971955796) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 53331750412305) (lf 132506789224625)) (node (lf 7674638256168252850312) (lf 32988906012692) (lf 9076798002144061472918) (lf 141304157569248)) (node (lf 990895282853200012) (lf 516155) (lf 53332690051105) (lf 3178833)) (node (lf 56627600613383) (lf 1035941177349128326) (lf 131957033582820) (lf 15435874339))) (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 1080987069898670284) (lf 2023635)) (node (lf 14161207443) (lf 1531963) (lf 16846119067) (lf 3277077)) (node (lf 270353) (lf 141300197744817) (lf 8302034753247350751392) (lf 3178861)) (node (lf 26391030841380) (lf 1925325) (lf 62129722662957) (lf 123156577386536))) (node (node (node (lf 73735) (lf 16912449643) (lf 73735) (lf 73735)) (lf 91882494649641645491191824) (lf 8043744303020015894674) (lf 1007707)) (node (lf 14295670933) (lf 35738222026805) (lf 139103053766869) (lf 3260715)) (node (lf 417827) (lf 1859779) (lf 55531914428452) (lf 10939924496)) (node (lf 876589) (lf 15906513101) (lf 130307497500845) (lf 15772057652)))) (node (node (node (node (lf 1204359) (lf 15301640259) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 16040730831) (lf 62129856946257)) (node (lf 5301739535) (lf 11289668610479358230546) (lf 51682885648406) (lf 1153060609606779068)) (node (lf 2147663880) (lf 139101174472877) (lf 794719) (lf 3342661)) (node (lf 99517145063557) (lf 6912860231) (lf 131407277777063) (lf 548899))) (node (node (node (lf 13221568645) (lf 14227955796) (lf 13221568645) (lf 13221568645)) (lf 7449468967) (lf 7584096337) (lf 9445818464107209818288)) (node (lf 1812111379) (lf 103366241173668) (lf 15034163414) (lf 3162371)) (node (lf 6375612443) (lf 105565935583406) (lf 53332622934048) (lf 3227987)) (node (lf 127005338443943) (lf 5369282628) (lf 1925227) (lf 1335403))) (node (node (node (lf 10134560903) (lf 138553498501216) (lf 10134560903) (lf 10134560903)) (lf 62126769446959) (lf 5839167571) (lf 2056371)) (node (lf 5704425491) (lf 8254890043) (lf 68725987057755) (lf 3195173)) (node (lf 6509830161) (lf 1153027620231151776) (lf 9445746396616225063072) (lf 3309933)) (node (lf 97318121824421) (lf 1794243) (lf 68726792429645) (lf 15771959336))) (node (node (lf 2751537157) (lf 132504104607919) (lf 46734814781461) (lf 16980598971)) (node (lf 188435) (lf 68723839311925) (lf 139103322218709) (lf 3211569)) (node (lf 1466531) (lf 5167947781) (lf 130307766132901) (lf 9664225296)) (node (lf 876603) (lf 15906611405) (lf 9298226494919463764140) (lf 13087801408)))) (node (node (node (node (lf 1597587) (lf 876611) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 13893165199) (lf 62129789829200)) (node (lf 1187857) (lf 1532083) (lf 135804653084887) (lf 8188182622)) (node (lf 12550627475) (lf 16980091061) (lf 6376054863) (lf 3293511)) (node (lf 125906229502117) (lf 6912794631) (lf 9076870068535266394278) (lf 14227767331))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 101553901350691461298487312) (lf 1007699)) (node (lf 3422740499) (lf 103366241058964) (lf 6241869907) (lf 3252619)) (node (lf 4228079639) (lf 35738356162593) (lf 141302345490649) (lf 3277149)) (node (lf 11745419399) (lf 647245) (lf 1007723) (lf 16912449571))) (node (node (node (lf 11208351879) (lf 131956697071716) (lf 11208351879) (lf 11208351879)) (lf 35737416605713) (lf 5839151123) (lf 1126035161941164210)) (node (lf 5704687637) (lf 12819341499) (lf 68725987057741) (lf 3162407)) (node (lf 6510092321) (lf 1597507) (lf 15504023779) (lf 3244399)) (node (lf 1044931881915957412) (lf 5436448837) (lf 110016824868412175078228012) (lf 12080144436))) (node (node (lf 335881) (lf 132503030833321) (lf 46734747664404) (lf 68727732019293)) (node (lf 5838659591) (lf 11658900736126696767532) (lf 16980386013) (lf 3162419)) (node (lf 55528357437477) (lf 55531042086981) (lf 1062977070778040484) (lf 123154966773776)) (node (lf 1925293) (lf 5436465223) (lf 7584211023) (lf 125357211287616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6243ac39b0929 0x194416548778a0a 0xc6c15f42c38586 0xb1a0cec0eb033a) (w 0x65c15f42cb8532 0x19a4351487981d6 0x21f622b849690f7 0x21fe342863f08f5)) (q (w 0x22062e583790ae5 0x24a441c63f0d45 0x144424d488587ea 0x222606f82ae910f) (w 0x167a445c3110571 0x1a82446c6510cb6 0x1041c7488f8bf6 0x1a4c24284870bc2))) (q (q (w 0x48a448c4650cea 0xb86095813305c2 0x121a449c647092d 0x225e34988958caa) (w 0x12ba44cc6690d11 0x221a254c4a90c9e 0x17843f444af81fa 0x20ca443c7f10fe6)) (q (w 0x226e41d883d0bc2 0x1c9244ec55b0b1d 0x1d843aa489f8ed6 0x190c2b747558e7e) (w 0x228e2f0857c9143 0x1a7a452c6690d3d 0x22a624a88a78c7e 0x82a455c6690d41)))) (q (q (q (w 0x5cc0c8819910ba 0x22be0c8820a915b 0x1a62458c27b0415 0x1a6a459c4d30b92) (w 0x1d1439548b58bc2 0x22de0fc83c70de2 0xae245cc1b90591 0x22a245dc0e9053a)) (q (w 0xb1a205c40b081e 0xbb434b440f8646 0x7e436386f2917b 0x22fe23184868de7) (w 0x1a5a460c6450add 0x19dc10548c3863e 0x231e2878538918b 0x121a464c5fb0d49))) (q (q (w 0xa6415c48cb8a0a 0x233e10d820a919b 0x234628385e70d35 0x6ec469c6630b45) (w 0x235e18f82b891ab 0x6d416148d981de 0x235e14c88d691b7 0x5d40f148dd81de)) (q (w 0x172434d48df82e6 0x238e33786a291c3 0xb22472c5e10c61 0x1a8a327c64f0cba) (w 0x19d426848e78c82 0x23a627d854c89a3 0x7e2475c64708fd 0x13fc46146f18de2))))) (q (q (q (q (w 0x23be33282c891db 0xd72478c17502ee 0x19a434348f38632 0x1a2247bc5c911eb) (w 0x19e432f48f989a6 0x23f6287849491f7 0x227e1e3889f0eb9 0xcb41a348ff8c0e)) (q (w 0x1af2481c1591203 0x3437689058ece 0x87c11281e6920f 0x134c24549098bea) (w 0x2436196887a9217 0xf1c00689050e4d 0x22be45782ba920b 0x1a1a487c63d0ad9))) (q (q (w 0xa6415d491185da 0x24562f5857e9227 0x14e248bc0910155 0xc8410549198a2e) (w 0x91404e430d861a 0x246e0c1856e848b 0x342362c6c70d89 0x190c2b5429d853a)) (q (w 0x197a48ec47b0d8f 0x11a448fc679053e 0x248e07288d69243 0x249619186670d45) (w 0x235a493c29f0415 0x1424486492981d6 0x24b633486849257 0x1a8a497c6750cbd)))) (q (q (q (w 0x5ec15849318a2e 0x24d60c185729267 0x1ffa49bc33306ad 0x10dc29d493986f2) (w 0x24f62e986869277 0x54c49fc0fd022d 0x250e03f83ba9283 0x18924a2c0f5022d)) (q (w 0x10f429c4947886e 0x252603f81d0887b 0x324a5c37908f5 0xd5235ec6bf0d7a) (w 0x11f235fc2430476 0x7424a6c2b10c8e 0x8ec1ac494f8352 0xfbc2fb423b8486))) (q (q (w 0xee24a8c6330c72 0x109c31c495386f2 0x255e28b853692ab 0xee247dc46911f5) (w 0xde43f4495980fe 0x2576379876492b7 0x1a124afc5c90c69 0x109c31a496187ce)) (q (w 0x70449382c692c7 0xa6415b492782ea 0x259e173865e92cb 0x1a824b4c2990fdd) (w 0x10dc1dd496b8646 0x241c0fc496d80fe 0x25be0cf8964920f 0x7e24b8c437076d)))))) (q (q (q (q (q (w 0x18f42b546ed8dda 0x1c9e39383c692e7 0x23324bac3030415 0x5ec48949778622) (w 0xc6c184820a92f3 0x195c17188ae92f7 0x18fc34448af8b8e 0xde41db497d88f6)) (q (w 0x260632b82bc92ff 0x1ac08c49839186 0x261e47582b0930b 0xae24c4c03f0571) (w 0x37c158498b8442 0x263e047822a931b 0x24624c8c1530a71 0x1ec3b8499382a6))) (q (q (w 0x17b42bf499580fe 0x1ae435b800c932f 0x1ae607e81128d6f 0x126a4ccc2ed06a5) (w 0xc8c165499b81ea 0x5ac0b7898c933b 0x26860a98116933f 0x14e24d1c18103a1)) (q (w 0x143c29b49a5876a 0x26a60a686b8934f 0x25721d6c36b0759 0x1a8c11c8607064e) (w 0x141434d495d8d3e 0x26b61c585809357 0x222a4d7c07f022d 0x172c342488b81a6)))) (q (q (q (w 0x26ce06d81189363 0x25c24dac18303a1 0x23c05649b786e2 0xabc32086889373) (w 0x26f61c5848c9377 0x21ea4dfc32d0689 0x1fc08c49c18a2e 0xabc069848a9387)) (q (w 0x271e03f89b4938b 0x197a4e4c50f0f99 0x1f124e5c4670542 0x19a434549cd8376) (w 0x273e23184aa8d17 0x197a4e8c4d30d09 0x1a1a174c2eb05d2 0x25d2175c5d305f6))) (q (q (w 0xc541054975861e 0x180434f4305860a 0x16041f9857e862b 0x27561b8848c93a7) (w 0x1a8a4ebc4630911 0x276e29089d9865a 0xac44eec6450ad9 0x278603f81d293bf)) (q (w 0x278e00e80190211 0x27961cd85210935 0x279e24c86430b1d 0x1a5432b821b056d) (w 0x10ec1dd421b843e 0x27ae2fd869e93d3 0x27b6008800f0211 0xd6a4f7c527094d))))) (q (q (q (q (w 0x26244b249f182ca 0x11a429284a69313 0x41423584ac93e7 0x228423f49f58cca) (w 0x18f434249f786f2 0x25d24fdc56b13f3 0x160a4fec31310e2 0x24e423f49ff86e2)) (q (w 0xa6c0d282b69403 0x19c16441fd83fa 0x5ec15f4a0380ca 0x281e20e8610940b) (w 0x28263018605116d 0x1532505c6430b25 0x157c2cf4a0d89a6 0x28462fd858e941f))) (q (q (w 0xd6c1ae83350609 0x82c18289369427 0x24de509828304ee 0x154a50ac5fb0c41) (w 0x18f42c74a1782ce 0x286e1d8847a9433 0x287622085270aa9 0x287e22384fd0aad)) (q (w 0x288629284ed0aa1 0x1692511c5cb0d0d 0xc8c43d4a258726 0x28a62e58572944f) (w 0xb22515c5211095 0x1232516c1a901ea 0x195c15c4a2f89a6 0x134c06986971463)))) (q (q (q (w 0x82a519c47b08fe 0xd7419983350506 0x7041624a3586ae 0x28e61cd849a946f) (w 0x1aac51dc4ff0d2d 0x28fe199820a947b 0x15ba520c4b3139d 0xd415f4a4386e2)) (q (w 0x34c5024a458066 0x291e2f08694940b 0x20d2524c69510e1 0x21ea525c83b0bf6) (w 0x17ec2c84a4d8a42 0x294635588ec949f 0x1682467c23d119d 0xa6c4674a5380b6))) (q (q (w 0x29561ae82b9057e 0xef243ec52110f9 0x10ec1de4a5786e2 0x296e1f7855694b3) (w 0x1682362c6c50019 0x29762af85a70cc2 0x25d252fc07d0779 0xc8c5264a6184ee)) (q (w 0x29960e282c894c7 0xd741ad833512e9 0x29a61cd859494cf 0xaea535c2df066d) (w 0x91c1624a6d8342 0xb2c12182c894df 0x19dc10582438532 0x17ec3114a718c96))))))) (q (q (q (q (q (q (w 0x156c2c84a738876 0x28de3318a3694eb 0x29aa53bc6630595 0xaea535c2cb0486) (w 0xc8c161498b9316 0xc8c1624a798352 0x29f622680b094f7 0xe6c53fc55b0b25)) (q (w 0x2a0e33386949503 0xae2542c66913b5 0x2a2535c29914d6 0x1e02543c05900be) (w 0x121a544c85f04ce 0xc1c1054a8b89ee 0x157c2ce4a8d862e 0x299c5308a34951f))) (q (q (w 0x1a4c329858294c3 0x195c2e0869494cf 0xc4c1ab82b914aa 0x2a461bc886094ab) (w 0x2a4e01d82230349 0x912442c03d1109 0x5cc549405f80be 0x19ee2e3867a848b)) (q (w 0xeba309c5c30c25 0xdbc2b043af86d6 0x11be1b6846e8ac3 0xe3a1c6c3690719) (w 0xda41c8438f86d2 0x71e0ba81c68723 0x17ca308c5c30c21 0x17042fa45f38b82)))) (q (q (q (w 0x17de2e085f68beb 0x68a0d2c1730349 0x5cc0d341a382e6 0x233e0b988ce834f) (w 0x177a503c5c3140d 0x16e42ee45df8b72 0x176e2dc85da8bbb 0x6ca0d8c16d0361)) (q (w 0x5bc14b41b382da 0x11861b28460852f 0xe921c1c3610705 0x5ac0c543a586c6) (w 0x181e2dd86068317 0x6322aec5bd0ab9 0x5ac0c7418d82d6 0x2a4e07e89e4831f))) (q (q (w 0x249a10dc31d0435 0x170448449278cc6 0x7f610381fc9213 0x102a448c3d71121) (w 0x16ec504440b8a3e 0x1b0e361800c9413 0x3235dc6bb0019 0x1ba40fc400d8d82)) (q (w 0x1ba637581f88d83 0xa5a0fcc6ef03f1 0x1c0c14b46eb8e02 0xa5e37f82968ddf) (w 0xf1a37fc723078d 0x1ca41e347018e4a 0x1c8e39583c68e07 0x11821e3c72d078d))))) (q (q (q (q (w 0x1ce423047258e6e 0x118639a84608e53 0x1572395c7490ab9 0x1d2c2ae472d8e9a) (w 0x15763a3855c8e6b 0x1c6236fc7690dbd 0x1da43ad47198ed2 0x1b063b486c08e6f)) (q (w 0x1bfa14bc769052d 0x1da423046ff8ed2 0x15763b4855c88c3 0x1d4236bc76b0dad) (w 0x1dac35d47398ed6 0x1ba63b586e88d77 0x1b32380c76b0e01 0x1d9c36c46cd8ece))) (q (q (w 0x1b8e3b386e28db3 0x1c72389c7670e25 0x1d9c375471d8ece 0x1c963b387248dd7) (w 0x1b22395c7670e55 0x1d8437d46c98ec2 0x363b0800c8df7 0x1c0a0fcc76103f1)) (q (w 0x1d1436947038ec2 0x1c563a287148da7 0x1cca38fc7450e3d 0x1d143a047338e8a) (w 0x1b0e3a286c28e83 0x1b72391c7450e45 0x1c3c37346dd8e1e 0x1b4638786d08dcf)))) (q (q (q (w 0x1bf2386c70f0e19 0x209401046fd8e1e 0xf461e880208e1f 0x821b6c36d0041) (w 0x1e64010436986d2 0x1d1e41180208e8b 0x821afc35f0041 0xdbc010436b86d6)) (q (w 0xf2e1e5802086df 0x821ebc3d70041 0x206401047498f92 0x1d3640680208e97) (w 0x823a8c7f70041 0x20a4010475b905a 0x1d9e40880208ec3 0x823b4c81d0041))) (q (q (w 0x1f84010476b902a 0x863bc80208f33 0xf6a00fc01f07b5 0x541ed47798f3a) (w 0x6e00d83da802b 0x1c3a1edc7b90ef1 0x5e42b0470f8f72 0x1d160b487448ac3)) (q (w 0xd7a3a3c7b70e8d 0x5e41b7435f8f36 0x1cb60b8872c86df 0x157239ac1710e69) (w 0x5c4395455d82e2 0x1d263c687488e57 0x1d323a5c7ad0e95 0x1e543a8474d8f42)))))) (q (q (q (q (q (w 0x1d6e3e0875a8ea3 0x1d9a3b0c7bd0ec1 0x1ec43b447678f4a 0x1dae3d4876a8ed3) (w 0x823bcc7910f31 0x249c16140218ede 0x1e661e688908edf 0x160a3cec18313bd)) (q (w 0x230415647b98b92 0x241a3f0c1830f93 0x6043fbc2950526 0xab2406c2b3055e) (w 0x198c2d0481193ba 0x1a5a40cc1bb102b 0x195440ec5f3044e 0x225c243848d07e6))) (q (q (w 0xe6c3f5482389ee 0x117c1ce86bc904b 0x1faa414c4970936 0xd1a416c7f10bf6) (w 0x65c15d489184d2 0x207640e8692912f 0x1892493c4410a99 0x6ec2cf49dd8876)) (q (w 0x99c03c81d493bf 0x2a5e0c182ac952b 0xd5c13a8281147d 0xcd41ad4a3f86ba) (w 0x28fc54682751533 0x2a7626985369537 0xb2254fc3710915 0x2a1e3328107150e)))) (q (q (q (w 0xada550c15f1275 0x82c0fe829b007e 0xd741ab821b047a 0x91409941fd94aa) (w 0x27e42b6421b857e 0x116c22c890493f3 0x2a8e21b83bc94ab 0xafc552c17b0add)) (q (w 0x120423d80d30c86 0x2aa647582ae954f 0x1a6c34b821f1189 0x6b40d78906843f) (w 0x241e1328900918b 0xc4c0fe4aab82be 0x2ab60a6895683fb 0xae401f82250349))) (q (q (w 0x1a6c34b8657056e 0x7f455684d3155f 0x72455587f90626 0x1ad2555c8390f42) (w 0x2ac630a852b0672 0xa0614082750415 0xd4a559c06b0161 0x34c4664ab58646)) (q (w 0x1fe40a983131386 0x238a555caab1562 0x10d41e34ab18a16 0x3943a64ab7885a) (w 0x2aee337869e9573 0xaf42f986570d31 0x4cc122808f0122 0x2adc2858aba957b))))) (q (q (q (q (w 0x19c43794abb8c36 0x2ac430d8ab70d42 0x14ec4598624957f 0x2b0628685369167) (w 0x2b0e36087050601 0x1882562c2650691 0x73a563c5b90b76 0x177a564c16d02d6)) (q (w 0x11f2565c7230eae 0x144c1e34acd88b2 0x2adc29d853909b6 0x35c07d86c4959f) (w 0x2b4608c811701ba 0x2b4e06b80f70225 0x10dc164864b1165 0x6a40a9811301ea))) (q (q (w 0xae40bd80d3039e 0x11ea56ac29912ca 0x13545604ad789aa 0x73c51681129583) (w 0x11fc502856e945b 0xd941b08367102e 0x1b456986bc95b3 0x1c9c55b8ad100e6)) (q (w 0x2b4621a842d1582 0x34c56dc17b0579 0x2b7e33b869695bb 0x2212567cac1159d) (w 0x4cc2458abd0452 0x195c28280ef0d32 0x4cc12282bc95c3 0x2af2571c50501de)))) (q (q (q (w 0x2af63be850501de 0x1b3a570cae115c5 0xdc42b94ae3801a 0x2b862318ae095cb) (w 0xae40bd80d31459 0x1cec2734a2d92ca 0x2ba625e8ae78dfe 0x28b633282991459)) (q (w 0x1a8a575c5fb14e9 0x2bb625586670a12 0x2bbe07480f106bd 0x5ec578c07f03a9) (w 0x2bd62ad8a1095e7 0x5400d801f0ea1 0x7542b4862495ef 0x2be603f8437077a))) (q (q (w 0x2c256ac31f15a9 0x136c45b4afb8116 0x1a8c29a85ff0ce2 0xef257ecab10d4a) (w 0x2c0603f8aff86f2 0x14e430d8ab50d49 0x10d429d4ab5849e 0x2ad628b8ab49607)) (q (w 0x145c582c32f0d45 0x2b3c3798b078ce2 0x99455a87931006 0x2c2656c825d04a6) (w 0x1b4585c0fb022d 0xd4454186a0961b 0x3d411282c70646 0x34c01f8113034a)))))))) (q (q (q (q (q (q (q (w 0x199414c89650572 0xd460e489190c36 0x1bcc48c832f157d 0x1e4c12e8253159e) (w 0x2c241a882651006 0x11cc324435195b2 0x5c42b687aa9507 0xd4456a4acf82d6)) (q (w 0x1fea1a8c1531556 0x1df40b08265156a 0x99413383510ff6 0xd4618f815315aa) (w 0x2af2555c0e30229 0x18540e4814d15c2 0xd461a88ad504ce 0x205c2b7817b12c9))) (q (q (w 0x1bca55ac36106ce 0x2aec55f869f05b6 0x145c16dc5390c36 0x242e069890a9577) (w 0xef408c853b06e2 0x1a7a55ec07f086e 0x2b3c28b82db0b7e 0x246430e861b156a)) (q (w 0x2b541a8825d04a6 0x137449642db863e 0x2ad62e5856a86a3 0x5341ae4ad59056) (w 0x14ac30a86af049e 0x2b3c2df8abe95c3 0x246430d861d0d42 0x20dc55d4abf95b2)))) (q (q (q (w 0xc8c55f879f1016 0x205a55dc24f06aa 0x2afe1b0836715aa 0x9741298ae11575) (w 0x2aee29586150d5e 0x16e42df868710dd 0x2b863348a2295ab 0x2aea584c83d1066)) (q (w 0x172c1a84abb8622 0x2aec40487ff0ff2 0x1c1417e435184ca 0xb5e16b86c11577) (w 0x24621a8c2db06a1 0x2afc5638ac915a2 0x2b1e1a882db02a6 0xd445638af91065))) (q (q (w 0x2b1e069848686a3 0x2af623181531579 0x1a3434285bf05ad 0x2b4614c82bc85af) (w 0xfd4587c03d071d 0x2c4607781330916 0x28b21a8cabd06a1 0xca41a34a2d8622)) (q (w 0x2c4e3368688957b 0x91415e865d1621 0x3bc18881610266 0xb5c26984dd105e) (w 0x94c12e877d0ff6 0x724151826704ca 0x2be442085cb0f46 0xb6c1a888411096))))) (q (q (q (q (w 0xb6e2e5892c85af 0xd4611882330d41 0x2be61b2836108f5 0x2c5611882330d49) (w 0x1b408b804f03a1 0x2c660a98956962f 0x9bc2ee87390ded 0x177258dc21307c6)) (q (w 0x2c762dc86ff0e9e 0x2c7258fc3930775 0x181c34f4b218426 0x2c9636086f49647) (w 0xb42b94b2784de 0x2cae37f872e9653 0x462596c2130bb9 0xd844ac4b2f805a))) (q (q (w 0x16f42b64b3186c6 0x2cd637586ec9667 0x181c3504b3785b2 0x41c082875a9673) (w 0x175c1bf891c9677 0x175c1ef89fa86ff 0x2b8e57180e293f7 0x164a59ec1530a6d)) (q (w 0x8bc53a4b3f80a2 0x37408c4b418466 0x156c2b64b4380e6 0x101c206858e968b) (w 0x2cbe0398b2e968f 0x1be259fc04f167d 0x2c6c56746f98d7a 0x156c2b541f183e2)))) (q (q (q (w 0x2d2e0d989489693 0x2592594c1851651 0x21bc4018b4d8626 0x2d461f48b1c969f) (w 0x2d4e1f283e90ae5 0x1af439f80d709cd 0x11825aac7270e06 0x2ee23a84bf0176)) (q (w 0x100c324855b0c0d 0x2ec351869f166e 0x1bd433880b50e6e 0x9bc59381170232) (w 0x5ec10781cd169e 0x2d2a5a7cb150546 0x100c30387650dce 0x2d142b6863d0d3e))) (q (q (w 0x2c6c0f88b4f162e 0x2b420f8c539162a 0x195c34b4b1b863e 0x14e421c81f09697) (w 0x54c58c82d70a2e 0x2c861f48b2083e3 0x1c04193875d1671 0x2d1431e85bd116e)) (q (w 0x1d6259ccb530ada 0x2d3e2dc8b2d0de6 0x2d5e2df85bb0d3d 0x22da5acc4d501c5) (w 0x7e43678b590852 0x2b441768345064e 0x45c08c80d3016a 0x5ec0b581cd030a)))))) (q (q (q (q (q (w 0xf8412c82510546 0x2d665ab815f0a72 0x2d3c59083271561 0x2d1431e895c96b7) (w 0x2d6e5ab8b5b0ada 0xc9c31e8b4f0ad9 0x2d6c20186a50d3e 0xc044df4b5b87c2)) (q (w 0x2b3c59687590e1a 0xf845ac8b5b03ea 0xb5c15185170a72 0x964128815f1632) (w 0x19c43514b2d83e2 0x2d3c28b8b59864e 0xd841b383c10ad6 0x94412c8b2d0f2e))) (q (q (w 0xafa0f8c2d703e2 0xfa42b54b2d8622 0x2d6e2ad8b3e969f 0x51a5aec4630915) (w 0x1bb4192834505aa 0x1a4a16acb0d0d7a 0x30408a4b5f8b92 0x159432484610176)) (q (w 0x2c9c16c82d10d0e 0x9bc43d8b570dea 0x135c26e815d0a5e 0x2ee107866906a2) (w 0x29c296842f1645 0x1b2437d808904de 0x2d6c36586cf0e6e 0x2d457180e3009a)))) (q (q (q (w 0x61405d81170232 0x137c26e820f039a 0x21ea026c66906a2 0x1c043748513065e) (w 0x84c2ad81b30dc2 0x2cbc594856f0b72 0x45c08c80b515c6 0x2c5c334835103a2)) (q (w 0x14e4201869e8113 0x16e459940a78a26 0x10be10886868177 0x1e404446c98bb2) (w 0x29c37f86f504de 0xa8c02680bb02a6 0xd4426b84df09ba 0x1922026c6690d92))) (q (q (w 0x1bfc0fb85bd052e 0x2d407186cb08c2 0x7340c281170232 0x7de19383448113) (w 0x2ec59c88b70d06 0x1340af80a70112 0x135c26f84dd0546 0x13633486c906a2)) (q (w 0x22623180ef153d 0x5ac0b8879f0ade 0x19fc2b28648852f 0x1b2e4b9868688c3) (w 0x14e237dc0b515c5 0xf1c28a82d5080a 0xda216ac15f0d8a 0x1a0c2b944058086))))) (q (q (q (q (w 0x7de17881f68e6f 0x1b22591c4390779 0x132364c5d9121e 0x7c426e8b31052e) (w 0x13616b8b1909a6 0xf3433285290961 0x1bec011838f0792 0x45c08c80f500a2)) (q (w 0xef41dc85330726 0x3bc5ae837100fe 0x14ac26e883308c6 0x13440b87ab0546) (w 0x2ac445b41f189a6 0x2d6419683dd0852 0xe3c03f83bd0a2e 0xaf45ae804306e2))) (q (q (w 0x1eac42d831f01de 0x134c1288259102e 0x17a40d242978532 0x235c354803f0d36) (w 0x1ffc189890f969a 0xa5e26981c9052e 0x1b458b8add0231 0x216c07b82d495bb)) (q (w 0x26bc5a188170f56 0x136c128825915ba 0xa64430831f09aa 0xb5448787fe85ab) (w 0x218418f84d30392 0x243e23a864885ab 0x218414b82d51065 0x13442f81f102a6)))) (q (q (q (w 0xac0e8404d85ae 0x7c00d874a83e3 0x13458c4297802a 0xb562ed8684809b) (w 0xb4456480a7116d 0xd1c1958349068e 0x15aa597c34905f2 0x2cbc2de88370112)) (q (w 0x137c26b86830d02 0x752044c34909a6 0x222340c18500e6 0x5fc57840899662) (w 0xd1c1688ac91586 0x34c4e14b2f8692 0x2ec0bd8ad11667 0x2ce455e8b2e9673))) (q (q (w 0xd2417682a30112 0x1b8405387008113 0x15b431e8b170366 0x5fc10c81cf168a) (w 0x13741688ac91586 0x192258bc4d509b6 0x2b7435b8113017e 0xa64382847908e6)) (q (w 0x7bc2de83010ad6 0xa8c58b85b90b7e 0x1a0416882ed1592 0xbb456c832b09ba) (w 0x1340448349068e 0x46402786fa8113 0x7be56481d3022e 0x7ba180c3231381))))))) (q (q (q (q (q (q (w 0xa8c3408b3100fe 0x11ce33282ca83df 0x44a564c0f10eb5 0x6a40e94ad981a6) (w 0x2c5e0bd81d495bb 0x27f618987c113f9 0x21ea0f7c04d03dd 0xcc40d94b2f8a12)) (q (w 0xffc31e86a50b1e 0x1c9c37080a70806 0x14b456986bd0d76 0x2b440bd81cf1232) (w 0x1e4c3fa84d509b6 0x1374404831f1006 0xb3248cc06d00e6 0x163c1918801038a))) (q (q (w 0x100c1ff863d0d4a 0x145c3938539014e 0x1d4407a80f70d7a 0x34c07580e50226) (w 0x136c039806d1232 0x200c3c987f509aa 0x75248cc2990cca 0xc7c48c8119140a)) (q (w 0x246626e804d1012 0x4640698b171659 0x224026891900fe 0x3bc245408983de) (w 0x22248cc46303df 0xc8c351408982a6 0x10160b98404940b 0x2bda58bc1410225)))) (q (q (q (w 0x5ec2b94af7900a 0xf7c1f1891c9673 0x226044895696c3 0x2225b1c75f0c0d) (w 0x16f42b5408982a6 0x19c43504b658b72 0x3d40d482cc96cf 0x13448187fe96d3)) (q (w 0xf8c43f40898112 0x2b4c4824b6b87be 0x24165a18ac1161a 0x2db639187570bb5) (w 0x1d943034b6f8432 0x2240a98a2c8ecb 0x10c4482404d809a 0x2572044cb010852))) (q (q (w 0x96431e855b0a2e 0x1bec0c286810ade 0xee41de805107fe 0x224417848d06e2) (w 0x1fc08b811901a6 0xb5c151852b096e 0x1fec422880f0f46 0x1bc2044c04d1082)) (q (w 0x167a482c25104b2 0x255a516c60b0382 0x1d9a044c08909a6 0x211c00f80150036) (w 0xc4407788cc96e3 0x255c26e882f16e7 0xd525bac04d0112 0x82c13b8b77866a))))) (q (q (q (q (w 0x1a6c34b85e90cee 0xc4c3d2884709a6 0x2dd442589570d52 0x13416b88490112) (w 0x2d6445b404d82a6 0xb5e22c847a8113 0x16925bac6770d31 0xdf41dc4b79874e)) (q (w 0x2df62fc869e96f7 0x14a25bfc32306a9 0xfc41c74b818792 0x4407484870912) (w 0x2e1633b86949707 0x1af22d1c60b0b45 0x2c365868ad31686 0x1c8a5c3c3710771))) (q (q (w 0x1c9a5c4c5130a16 0x2b5a5c5c5130a16 0xc7c4c14ad788b2 0x2e3e0a08116971b) (w 0x82a5c8c4dd0a6d 0x14e25c9c28304ee 0x5cc15b4b958872 0x5841ae4b9782ee)) (q (w 0x2e6e1c984b09733 0xbb44be4b9d81ea 0xa341ae4b9f954e 0x2e8e1888b969743) (w 0x1a125d2c0e906d5 0xc7c15e4ba78cd6 0x15862e285609753 0x18825d5c669111d)))) (q (q (q (w 0x72e2b68a750396 0x4ca5d6c46b06d9 0x25ec15c4baf8122 0x17ec0e54bb181de) (w 0x1c841d241cb8ab6 0x2c8e03d8b229767 0xedc5dac4070a71 0x2ee636e818a976f)) (q (w 0x2af25dbc429176d 0x3bc15e425584aa 0x2ef65a083469777 0x2efe1ba85d70ad5) (w 0x62a57ccaf91015 0xfcc1c74bc18db2 0x2f160bd81e09787 0xef41db806f0749))) (q (q (w 0x2f265a38538978f 0x163a592cb2504d9 0x2f245e5c40307fe 0x20404187509793) (w 0x2f3e1c983b6979b 0xeda5e8c2910c91 0xd225e9c36306c2 0x145429c425f84be)) (q (w 0x2f560da82c48a2b 0x1aca5ebc2170315 0x3742404bd98a56 0xbdc3434bdb8702) (w 0x106c25283ac97bb 0x32c0914bdf80ca 0x11be067846e8197 0xb0a5cac15d1729)))))) (q (q (q (q (q (w 0x172c3104be181ea 0x2f96353869297c7 0x2a625f3c5e10d25 0x28d41838a8d1726) (w 0x2fa61bc8b9e946b 0x23e2532c66314c9 0x16c1d748f985da 0x2fae25584ad0a4e)) (q (w 0x15aa02cc05914a5 0x1aa451a4a538b92 0x2fb621b8538946b 0x2fbe255841b075d) (w 0x17f62fe83970b1d 0x1a625f8c3930b39 0x282c43a4bf38bda 0x3d416181a91417))) (q (q (w 0x21ec5faca390646 0x67c2bf4bf78736 0x5644634bf98bca 0x2fee2af857e918f) (w 0x12b2537c24b14dd 0x3943a44bfd88c6 0x71e03181c697ff 0x1b12600c5ff0d3d)) (q (w 0xf1c41480f901fe 0x102c2084c038e4e 0x10462ff83950817 0x62c602c6d90e4d) (w 0x30261b88484980f 0x2962605c4b3117d 0xccc4674a5980f6 0x21f607e887c981b)))) (q (q (q (w 0x1a6a606cc0d12c9 0x1ec4f44c0f89ee 0x2a6e0b38a9a93d3 0x2ff2608c0eb14d9) (w 0x1b1c23f4c13820e 0x2ffe0758bfe982b 0x305e25e84c308f9 0x30662fc83231155)) (q (w 0x204c356816514c1 0x11ec410879b09ba 0x306e415836106ca 0xd841b280df08fd) (w 0x307460d87de983b 0x1aa41898a329837 0x1f7c1b083651836 0xb944674a33983a))) (q (q (w 0x209a467c35d06ae 0x19a43244a339466 0x121402084869837 0x7941438776983f) (w 0xee2610c06b00f6 0x10f2611c36106c6 0xd9423f415782ae 0xd9460d443d86c2)) (q (w 0xd8c4b84c1b86ce 0x3b41af497186c2 0x17842b58816984b 0x309e1b383610b92) (w 0x30a61b383610ad5 0x154a615c1630a9d 0x23f2616c6a7089a 0x153a617c36506c6))))) (q (q (q (q (w 0x1ac1dc4c31884e 0x30d60aa89009867 0x30ce1b083631865 0xd7a61bc427076d) (w 0x12b261cc01f002a 0xd8448d4c3b8cc2 0xc6434d4c3d86ce 0x310624c880e987f)) (q (w 0x15ba2bdc57b0915 0x19ea621c36706c2 0x12cc4074c4585d2 0x12ac20d84ac988f) (w 0x121c1f884889893 0x313613183469897 0x154a627c151068d 0x1942554c5182ca))) (q (q (w 0xa2c0f04c53894e 0x17842bf4c5580d6 0x31661c6858098af 0x28461b383631421) (w 0x316e2f085e7071d 0x18e262ec07b022d 0x17e43bb88270516 0x163c2138439086e)) (q (w 0xd9c1b08363076e 0x31862c9881a98bf 0x1a6a631c09105c1 0x13e42434a5b94b6) (w 0x319e223854e98cb 0x30e2634c2890c75 0x17845c24c398036 0x30e64108c38970b)))) (q (q (q (w 0x1342635c55f0b01 0x314c1b544d18a4a 0x24f617c893c98db 0x17d2637c43b0c45) (w 0x11a46294c71844e 0x31d6132862298e7 0x309263bc2f70559 0x2440584c2581ce)) (q (w 0x22d263dc44b18f3 0x2cc43e34c7d863e 0x18ca640c5ad18ff 0x1e5c5924c83882e) (w 0x18343194b25903e 0x321e0e485b0990b 0x199425583cd1701 0x322619182cc9703))) (q (q (w 0x1252645c4690955 0x32361b283630a42 0x1a9c45a4c8f901e 0x324e33282cc9923) (w 0x192264ac1a90b25 0x19c1d74c978552 0x326632e82c680cf 0xb2264dc4f70909)) (q (w 0x19944e74c9d8376 0x327e14882ae939f 0x68a650c6e30365 0x4840684ca38446) (w 0x6ec630412188da 0x11b61b383630352 0x209a630c7330dc9 0x93c30e81e10b56))))))))) (q (q (q (q (q (q (q (q (w 0xb4c59a4ca58376 0x207c3cb8b37068a 0x19e44e5481f8016 0xe14202820b1872) (w 0x1e6c2bf857d032a 0x247c61c46799042 0x19e42f285e30416 0x167c1d383ab0c16)) (q (w 0x20843cd855f14ba 0x6ec2d584630cca 0x15bc1458bc48cf3 0x308c035807b0eee) (w 0x16ac0dd8679102e 0x2cc43e3836706c2 0x177433e86b28cf3 0x15bc2e482170c6e))) (q (q (w 0xf041b383611852 0x309c35943c1904e 0x205c6408c5f0c6a 0x6c437087390782) (w 0xa2c2fc8237084e 0x1ddc2c7859317a6 0x19e440d8c2300f6 0x25c459888270f8e)) (q (w 0x1c1b184b31026 0xf06647833906ce 0x19e663f81991225 0xd941b0847f01a6) (w 0xf044058c1d0fbe 0x247e50888268e73 0x118440f81110771 0x5ec11b8b1b1056)))) (q (q (q (w 0x30a42b7858f042e 0xd8c39c881714fe 0x2be460e87df06ce 0xd941b0847f01a6) (w 0xd2239cc3c11016 0x1f1c0358111194a 0x1a0c5e98b311846 0x15ac0bd8b1b1056)) (q (w 0x30743ef83670ade 0xd8423f80d315f2 0x206c1e0880b06ca 0x19e440b47398e72) (w 0x1f7c23f80d30e72 0xd941e0880b183a 0x308461143c186c2 0x204c4b888270b5a))) (q (q (w 0x3234236880f0966 0xf043fa8b310f8e 0x10f414c888a8cf3 0x19e44058c1d0fbe) (w 0x2d3221ec3c10fea 0x28cc3ef8abf154a 0x205c1b38361183a 0x3d40838c408cf3)) (q (w 0x2bbc19a81bf0586 0x5ec4b282bb12ea 0x1e6c1b182991886 0x202c40b83651042) (w 0x30cc0ee47398cf2 0x311c409481f8512 0x19e44058971191a 0x19e621e83c10fea))))) (q (q (q (q (w 0x11b4621817b103d 0x30f43e38679104e 0x10f440b87390fbe 0x1d321e0c3c10fea) (w 0x20e400d8015003e 0x12ac1d58bac887b 0x1842236c6610952 0xa6c15b46798482)) (q (w 0x9c4458429b8332 0x207e33182c48e73 0x222e1f484bd078d 0x884458c0430345) (w 0x8dc0d84a338afa 0x2062552c58f0b26 0xf941db4aef8abe 0x2be62e884330d0a))) (q (q (w 0xb440fc870905fd 0x43c29c41f98472 0x3bc15d47098776 0xc64354869a9637) (w 0x82c1868b74966b 0x36407086c496eb 0x2f1626e897c975b 0xa7623380e90539)) (q (w 0x1346275846909a1 0x308606f85051075 0x1a1c01586c51115 0x309e1568689055e) (w 0xc601d803103b9 0x1a223fbc7f7055d 0x3f424b4c3385f6 0x160a61ec4571873)))) (q (q (q (w 0x16a457745ef8bde 0xab410b868c95df 0x5bc63b468d85f6 0x125a620c78f02d6) (w 0x310e290832d1106 0x311e3d781bb0589 0x1d1262fc5c9159d 0x1fc4a04c7781d6)) (q (w 0x2f5619a8bd49283 0x5c40b6839b0b25 0x32062e5856c98ff 0x323e3d585cb159d) (w 0x1eba5fbc50f17ed 0x329e3dd8ca5949e 0x32a60b5816d1291 0x1e2c2d485ad194d))) (q (q (w 0x329e0b8816d1952 0x1eac655c3790add 0x32b60b8816b194e 0xae244bc0f1112d) (w 0x4140748243115e 0x22e2457c6650532 0x22bc3a288b9820e 0x1e8c332865f112e)) (q (w 0x16ac3d7856118fe 0x11542e5878b0f76 0x19243d58ca9159e 0x19a4656879f194e) (w 0xa640b8816902de 0x5c40b58caa912f 0x22bc46c879e915f 0x1efc14c85ad0f56)))))) (q (q (q (q (q (w 0x23743df48d9912e 0x16a46524897912e 0x225c3cf88af0f56 0x5c40b688d90f76) (w 0x2366654878a912f 0x31fc3d14897912e 0x329633187af0cca 0x31da656c97b057d)) (q (w 0xa6416481b901ca 0x65c01981e2995f 0x303462187928067 0x1e8c0f181e5056a) (w 0xcc3a2810700ae 0x3d444b87b50582 0x18c63b40338186 0x32bc0618033058a))) (q (q (w 0x452019cca50532 0x3f4621406381fa 0x290e521848a856b 0x8f43a2819703bd) (w 0x6d412182c5020a 0xa6433288b9112e 0x30360cb8cac912f 0x1ed40b481050e8a)) (q (w 0x225c14c86651172 0x310e01982b50f46 0xcc3da81691819 0x303615a87a3112e) (w 0xb9410581911959 0x30343a2846b01a2 0x22e444b8c430596 0x5a415a87a30cca)))) (q (q (q (w 0xb9601982990f6a 0x1ed40b489750571 0xb943c980330532 0x303663f87ae8067) (w 0x6d444b881f0f46 0xb943c98033066a 0x3d44f240338532 0x70450742e58586)) (q (w 0x27960a889be912f 0x125a507c5c90ad9 0x5841a948a7914e 0xce01988d89887) (w 0x1d1263bc0790231 0x329600a801b003e 0x1eea656c2ed0d31 0x5c40b686a9149e))) (q (q (w 0x32c61f383b6995f 0xe32659c7030e51 0x115c3244cb587e6 0x293a22bc17102de) (w 0x1a7a527c17102da 0x168a65bc6690a1e 0x19a422b45a3836e 0xa6e181829a88af)) (q (w 0xeb265cc3b10a69 0x1eea65dc59f083a 0x32f63d58acf0b96 0x3292620c0331881) (w 0x32fe3da850309e2 0x794467834f0585 0x1ac096806503c6 0x10741dc8165075a))))) (q (q (q (q (w 0x167c1c98371096e 0x157c577848b090e 0x32ec40c41e38376 0x78c52187aa919f) (w 0x78e0b8816b0f6a 0x290e2d585a91979 0x1eac2b783710911 0x167a660c17102d6)) (q (w 0x33042af8aef083a 0x78c27c8cbf096e 0x1e2c3d781bb1486 0x11542478ca918fe) (w 0x31043c981710c92 0xac415682ed01a6 0x1e3c0b5816f0f3e 0x198c60641e38066))) (q (q (w 0x54c4d341e383c6 0x115c33481e2934f 0x115e14f82c483c7 0x3036019899f0f1d) (w 0x17ca63fc2ed11c1 0xab2661c3f90452 0x1e3c0b5816f117a 0x136c58148bd8066)) (q (w 0x5ac0b782b09607 0x34c662c0330f1e 0x33262828696998f 0x26aa665c6550915) (w 0xbb415649ab85da 0x333e20a8556999b 0x5bc22e866f0c91 0xf842734cd182e2)))) (q (q (q (w 0x143c0af853689cf 0x1954587848a99a7 0x1a5c45a88d10266 0xac415680d305da) (w 0xcc3c7816b02de 0x30343cf84f70d56 0x1672587c1e30f7e 0xfe42f987af194e)) (q (w 0x17e42fd864b0ca6 0x1a5c34d82290726 0xc64099849b114e 0x2c3c3dd8cc501a6) (w 0x30343cf84f70d56 0x3f429081e30f7e 0x269c3d345f382ca 0x2c3e15a87930be6))) (q (q (w 0x1c2c3a084e71321 0x78c0fa81eb05fe 0x23f24c8c50f181a 0x329e05383ff0c7e) (w 0x139c1f0873b0dfe 0xab44c8815f0a72 0x5ac0b7850f19a2 0x30340f187b30f2e)) (q (w 0x78e58780330f1e 0x1e4a44bc663112d 0x78c3d385f3056a 0x17ce3da8ca483c7) (w 0xe324c8ca4f0f5d 0x267c3cf4b0f8086 0xcc3c78505194b 0x18341f585f299a3))))))) (q (q (q (q (q (q (w 0x68c13986330c76 0xc342bf857d0086 0x22d432986750642 0x1ed40b485e117ce) (w 0x5bc6664cd58066 0x3336019878f02d6 0x17cc1d3860f0b39 0x1a6c2f685eb0416)) (q (w 0x19d452787af199a 0x5a432586530cee 0x1eec0f187a30f6a 0x334445e8cd119aa) (w 0x122c1b88570917b 0x34c06f879f08c6 0x1e8c0b8816b198a 0x1724019878f03c6))) (q (q (w 0x22f43d58ccd0d36 0x111c31d457199a2 0x16a43d548bd8bce 0xdc4654878b0ade) (w 0x37c3cf850516ba 0x5c40b58cc501a6 0xcc3c781e30f46 0x293c3dd45718ae2)) (q (w 0x296a2b8c5710f5e 0x12cc5454a5b89f6 0x22d462f4ccd88c6 0xbb43cf85050d36) (w 0x5ac0b782ad133e 0x15c6019878f0ae2 0x1efa62fc31911a1 0x335662085718ae2)))) (q (q (q (w 0x335e27c84b3090d 0x78c3d1899f0f3e 0xe3a66cc0330f1e 0x2dfc43d4cdb87ea) (w 0x32a43c582890a2e 0xab41768cd50f26 0x115466c87a702d6 0x5c4019878f0c92)) (q (w 0x34c0b785710cd2 0x26dc5ae4b7f998a 0x2bbc1c983a7197e 0x1e7c4c881e30f46) (w 0x34c654878b181a 0x2dfc3dd8c8f198a 0x13e445f45718ae2 0x331406980df0f3e))) (q (q (w 0x15c43d381e30f46 0x32924dbc0330f1e 0x15c43d389b70966 0xcc3c781e30f46) (w 0x17cc1d38aee8ae3 0x1a645ae8675070a 0x78c3d18cd10bc2 0xa8401a8744936f)) (q (w 0x128c16481e503be 0x198457781bb0756 0x2e2a5bfc1e30f46 0x1e5c004850b0e4a) (w 0x258a647c1e30f66 0x323c34f85350bf2 0x2b3c5df85c90d06 0xab45218b7f0f56))))) (q (q (q (q (w 0x1acc14487a702d6 0x1e8c4cf879f0966 0x1efc334864903c6 0x32a43c5817102de) (w 0x290e2b880330f1e 0x15bc64786831971 0x5c40b58bbf168a 0x4441f383bc959f)) (q (w 0x109c29a853b191e 0x19a434285c90c6a 0x137c26b8cb296ff 0x2b3c3d585ad16fe) (w 0x164c2c884090bf2 0xa243248a430f5e 0x5b43df86b30cd2 0x1ecc3cb81710012))) (q (q (w 0x5ac0b782b1055a 0x267c3cf84b30f4e 0x1e3c2b88ca90f16 0x260f187a30066) (w 0x17e42f984450c69 0x1ebc43b85910cea 0x26dc2f083850516 0x2c8c3d5876d0b5a)) (q (w 0x33445ae83710ade 0xbb40b8816d0012 0x5bc15880d3055a 0x1e7c25987a702d6) (w 0x1e3c654878b133e 0x260f187a30066 0x1c640888bb70749 0xdc438283b7077a)))) (q (q (q (w 0x141419c8b5d05fe 0x1abc35a8a4f0cfa 0x1e9c00487bb086e 0xac43cf80d30966) (w 0x140b7899f055a 0x1e8c0fa81eb02d6 0x15c4019878f03c6 0x142b18cc0800b)) (q (w 0x260f187a308c6 0x2bbc24383a7197d 0x118c00280090f56 0x307a004c1e30f46) (w 0x304c5bf874509a6 0x16441c985f913ea 0x118c00487af0b26 0x34c06f879f0c92))) (q (q (w 0x5b435687a7198a 0x142b8817102de 0x1e3c0f187a30cca 0x1aba004c6690066) (w 0x143df800918ca 0x1e8c606879f08c6 0x15c466280d303c6 0x2466884868013)) (q (w 0x1e7c2318cc501a6 0x140f187a3181a 0x118c00288ca8013 0x7ae66381e30f46) (w 0x32bc3d585a90f5d 0x15c40f5879f115e 0xab4567859283d7 0x1ebc3d588af0c92)))))) (q (q (q (q (q (w 0x14ac35785ab0b5a 0x5c40b5816f02da 0x19a42b880330f1e 0x32f2019c1eb0f7e) (w 0x26420b5c5710d5a 0x7ac3df816b0b52 0xcc3d386ad0f76 0x293c62340338ae2)) (q (w 0xd3c39c87bb053e 0x199401980090512 0x78c3d187b502d2 0x232c3df40098ae2) (w 0x30343cf84631882 0x140f187a301a6 0x236466280090f26 0x261b38734800b))) (q (q (w 0x1cb2019c3670e55 0xd9c2ae416986ce 0x5b63548c5e82d7 0x22e20b7c6651825) (w 0x16e444541718cca 0x7ae2d585a283c7 0xdfa0fac4ef0f31 0x55412a437f89c2)) (q (w 0x15762dc8aca84ab 0x1b222b8c6ab1535 0x147c20845a3841e 0x17ce2338b828823) (w 0x27ea364c3e116c1 0x13845b5472b87c2 0x104621584108e5b 0xf1a39ac1911699)))) (q (q (q (w 0x246a26ac4d509b6 0xbec59347458ab6 0x31f23b6c00505e6 0x19542bd478b89fe) (w 0x141434b869b1306 0x2f0a2bdc0ef063e 0x1a6c32a848b0086 0x3bc18f88c31306)) (q (w 0x330c099478f8a0a 0xac23cbc69b0f27 0x1b40e847998312 0x13cc461479f835e) (w 0x158432f47a38cea 0x1eae1f9869a8f4f 0x2c3a3d7c5f912a9 0x3e424c47b387e2))) (q (q (w 0x15423dac39b08be 0x2c9437c47bb896a 0xe3a37cc00504da 0x1efe62580430af2) (w 0x222e2ad839b0b1d 0x1a6a14bc85d052d 0x6c2457c5e9063a 0x3e424b48b98092)) (q (w 0x246e1cd849891b3 0x190c1ba85cd0ad5 0x267e0788ba49323 0x125a4dbc20f031d) (w 0x172c4ee49fb8c86 0x15ac10b85dc9487 0x82527c6430ade 0x1e1400d8015003e))))) (q (q (q (q (w 0x2b2e66785509537 0x11f4240837b14a9 0x2b3e00286830ba2 0x154a592c4ff0d31) (w 0x188a5b0c44709fa 0x30025b5c22f046e 0x12cc64d4b7f8c7e 0x1e7423c89349707)) (q (w 0x2e960c185cb13f2 0x187c31182130ab9 0x130e26187289803 0x22da12fc15b04bd) (w 0x135c26f86250b46 0x303600285cb086e 0x15b41f385cf116d 0x1a7a609c0050ade))) (q (q (w 0x229a620c66f0a32 0x125a623c0fd0a42 0x22da28dc0fd0a36 0x317e00285190a3e) (w 0x5263ec2931111 0x45a647c4490886 0x32a607e8ca582a2 0x32be29c83e10a6d)) (q (w 0x28224aec00512b9 0x1457e4a09800a 0x2036002880c95fb 0x1ada462c0051189) (w 0x1400646b7800a 0x1aee00286ba801b 0x1b1252ac00514a9 0x1435e46c5800a)))) (q (q (q (w 0x1b0e00286c28d7b 0x1bca378c0050de1 0x1437646f3800a 0x1b0600286c08ddb) (w 0x20a2374c0050dd1 0x140444829800a 0x22de00288b68113 0x241259bc005166d)) (q (w 0x145934905800a 0x2b0e0028ac2964f 0x2d52586c0051619 0x145714b55800a) (w 0x1bee00286fa95c7 0x7e2601c0051805 0x143fb41f9800a 0x309e0028c268fef))) (q (q (w 0x22da002c0051759 0x39c3a44bad8852 0x32f61ba856a9973 0x32fe2ff860310cd) (w 0x139e27387030e7d 0xcb4660c1590689 0x331636186f09987 0x2cfc36186e50361)) (q (w 0x2dc0a24cc7816a 0x1af43af4145816a 0x23f4204839d0c0e 0x22341644ccf90ea) (w 0x6ec2d4859e99a3 0x93c4b14cd58abe 0x336621c878892c7 0xfc01d81230261)))))))) (q (q (q (q (q (q (q (w 0x1b0c36d41318022 0x1bb437181b099bb 0x338621b862299bf 0x1daa671c50f0d49) (w 0x214c00f80150036 0x339e36283c699cb 0x33a62148395076d 0x11ac33281050955)) (q (w 0x1eae1f887aa99d7 0x77a676c1830561 0x1a4a677c1e5006a 0x89c0994cf18cae) (w 0x1cec27142298452 0x100430f4cf38dfe 0x168267ac5ff0d3e 0x6f633081bd0756))) (q (q (w 0x339a67bc2330c0d 0x198c64e4cf986e6 0x33ee0d48a24993b 0x1a6a67ec5211871) (w 0x21b267fc5c109fe 0x1f43c2828d174a 0x2e960c1824f03aa 0xd2c1a78cff10e2)) (q (w 0x34060dd85a499ff 0x155c52184ff10e1 0xa2454d845310da 0x93c67f87d7050e) (w 0xd341ec83d5079e 0x171c34a4cff869e 0x2cbc2aa4d038b82 0xf541e784531a0b)))) (q (q (q (w 0x15f4587857e9a0f 0xf3c68385a71a13 0xd3419185c50b82 0x2174681887108e2) (w 0x33fe1a7834b19fe 0x17142e083cf1a11 0x34260d485a49a0f 0x170c4a18cfb13c1)) (q (w 0x198c3eb8cfb8b8a 0xa1c682824f084e 0xc8c681887119fe 0x33fe1a5834f069a) (w 0x226428582f3116d 0x103441085b70c02 0x13742e885d30a6a 0x33843128a491a0b))) (q (q (w 0x171c127886d086e 0x342e1a5834f0b82 0x18c42d38aff052d 0x2a6c228843900fa) (w 0x170c3eb8d0b051a 0xf54672834f0b82 0x21c257fc3d9079e 0x33843128d031a0a)) (q (w 0xa2454d886d0872 0xd3c1278aff050e 0xf3c1ea8ce50696 0x198c66a4aff87b2) (w 0x137434d88709a0b 0x2bfa685c5c109a6 0xc046724cff99fe 0x21c41ec83cf07aa))))) (q (q (q (q (w 0x34361a7834b1a06 0xc8c59784f90aa1 0x340c438834d1a1a 0xd3c1a58cff1072) (w 0x170c33189de99ff 0x290c14b49df8b8a 0x2a6c12789df0b52 0xf3c1ec83d5050e)) (q (w 0x171c524828910da 0x290e1a7834b0b82 0x34361a5834f1a05 0x154a687c5a71a0d) (w 0x22ac284861713a2 0xeec213866910f6 0x17142e185a50726 0x74c0d486630646))) (q (q (w 0x2174687886d00fe 0x93c2388aff174a 0x290c3eb834f069a 0x154a4e8cd0d10e2) (w 0x109c21b8853165e 0x160c1b88483077a 0x7540bd818310ba 0xc8c2e285c100fe)) (q (w 0x21742d3859e8907 0x74c0c181a90cc6 0x2bfe2e285c303aa 0x2bfa5d2c18303a9) (w 0x21b41468a9b00fa 0x21c44e888390906 0x33fc52187d71a1a 0xf641ea83cf049e)))) (q (q (q (w 0x1692241c34f069a 0x17142e181c51406 0x197c064870e93a3 0x17142e389890572) (w 0x120c3f7834b13a2 0x120c4b449d18cc6 0x19444c4448393a2 0x27460a781188ca3)) (q (w 0x1ec21d89ff0779 0x76c54d886d0b5e 0x17142e082870512 0xf3c1ea83d90906) (w 0x2dc4259885283b7 0x21c443d8a4d0a2e 0xf641ea83cf1a06 0x2a6c03f89d09487))) (q (q (w 0x22ac2fd886d051a 0xf3c1ea83d90646 0x253257fc48310ca 0x2bfc4384cff8306) (w 0x290c41c80df1a06 0xd3c19181db0fae 0x34c15c41db8696 0x21c43eb829915fe)) (q (w 0xd2c0ed87ef1a06 0x2eac43641db869e 0x340c43881db0512 0x21941a5834f0646) (w 0x145c67241db8906 0x142431785551487 0xc8c5d5887b10da 0xf541ec834f069a)))))) (q (q (q (q (q (w 0x76c2418865079e 0xd3614c865e83b7 0x17042e381db1491 0xeea0edc34b069e) (w 0x109c03c81d30b1a 0xa243188a9b0fae 0x2eac350886d051a 0x17042e1824f0cd2)) (q (w 0xf541ec834f0646 0x76c2418865079e 0x28220edcd0d10e2 0xd2e350887b0a3a) (w 0xef4241c17b13fd 0x15562e285c103aa 0x3d4317c14f022d 0x1f40e981a90586))) (q (q (w 0x2a6c3eb81db049e 0xf3c1ec83d5051a 0x292606f811493ff 0xb1257fc5170a69) (w 0x161c2d94d0d8352 0x1f5a687c17b0afe 0x17ec6234d1180fe 0x344468781d49a27)) (q (w 0x27fc2e285c1049e 0x1a7a4ffc7d710ba 0x17ec687c6690a2e 0x345e18c8d029a2b) (w 0x21742c385b31a0d 0x346e2e988b69a33 0x1fbc33282991a19 0x34440ea81d30306)))) (q (q (q (w 0x2dc43eb81db049e 0x27fc1e783d507b2 0xb140e382c69a1b 0x347618882b69a23) (w 0xa6416581c70589 0x19461888650838f 0x71c32881a51a39 0x76c10281ff0532)) (q (w 0x19464ff85630b0e 0x93c0e781a905c9 0x27fc0c18d0d03b6 0xb9632887ef0fae) (w 0x171c23186650cbd 0x27fe14c86518b8a 0xa1c54d824f18dd 0x17ec1e783d907aa))) (q (q (w 0xb96172828910da 0x207a637c14f162d 0x7540d4818312d2 0x59c2ab496983a6) (w 0x1ec14387849a1b 0x34764a183bb0fae 0x6ec68fc9e10fad 0x3486331859f0352)) (q (w 0xb9443285c5049e 0x170c6904d238b86 0x1fc52b4d218b8a 0x45c03d8a9a9a4b) (w 0xf541e7814d02ce 0x1fc2aa4d2787b2 0xb341c9899a9a53 0x34ae33185a51337))))) (q (q (q (q (w 0x93c0d481d91a3d 0x75424183b883b3 0x93c241c5b500fe 0x7642d283930b82) (w 0xb9443286630b8a 0x25a268fc7d70b86 0x347c2d3829700fe 0x21940ed824f0fae)) (q (w 0xf3c1ea83d905ca 0x10ec68e41db9a46 0xa1c1448a9b10da 0x7642d2839303b6) (w 0xf3c1ea83d91a46 0x219433185c50b86 0x170424141d985ca 0x21c20edc7d70b8a))) (q (q (w 0x171c34942e590ee 0x27f468144838b82 0x15f24b4c871040a 0x7fc458c57f1162) (w 0x21924fec5c50b82 0x277c4324a9b8376 0x34762b185b49a07 0x17142e384550cbd)) (q (w 0x348e0a889009a3f 0x7660ec8805049e 0x12cc41c837912b1 0x34be27c85529a5b) (w 0x81442e88ad0afd 0x22b62e285c10412 0x2e0a698c0eb06d5 0x20e41b88b8388c6)))) (q (q (q (w 0x307a699c97f076e 0x12aa69ac4f708c6 0x198c6804d378c9e 0x44a69cc5c50b86) (w 0xbdc1724d3b81ea 0xb962e085c705da 0xb1269ec2ab0901 0xac0c54d3f8532)) (q (w 0x85410c856c9a83 0x351644188749a87 0x351e14982951189 0x282a6a4c32d1155) (w 0x57c1a34a0b8736 0x353636c86ec9a97 0x13643424d4f8316 0x199469b4d518cd6))) (q (q (w 0x354e04580aa9a6f 0xab25f0c32317c1 0xaac1a44d5582f6 0x356617b8cc29aaf) (w 0x1b920f3c17b03cd 0x28226adcaa50d86 0x5ec1594d5d89ae 0x358621b85349abf)) (q (w 0xe6c57a4d638a1e 0x27c60ec89f095eb 0x22da6b2c51713d5 0x37c5544d6785a2) (w 0x35ae19686a49ad3 0x22da6b6c1310349 0x18926b7c5cf0b9a 0xdc45174d718866))))))) (q (q (q (q (q (q (w 0xac449a89f901a6 0xeba4fcc1830b96 0x60c640406180c2 0x7645cc4a2f8ab6) (w 0x35ce1bc847e9903 0x25a4334891112c9 0x26d40bd85690fde 0x198c2d281a903a2)) (q (w 0x1fc4a183bd0726 0x169c2d5885d0fae 0x109c31988050b8a 0x170443685c30c6e) (w 0xc64640491183b2 0x35d625488469903 0x21c40b0830106b5 0xf5442984511902))) (q (q (w 0x7642e085c30c6e 0x32064368805079e 0x96c23c875305a9 0x1f5c2aa8119161a) (w 0xde41b9885d0b5a 0x211c0a789ff1072 0x19a41dd83bd0736 0x109c319882112d2)) (q (w 0x18dc226878500f6 0x21b40ec85c10b86 0x129c1918b2e84b7 0x12cc231887113e2) (w 0x21741bc88391706 0x17042e186330b5a 0xb56332837103b2 0x12242aac03f0345)))) (q (q (q (w 0x7fc25984630b06 0x27424f8c5c50b82 0x16c44f8883901be 0xe6c1b8884705aa) (w 0x1fbc1dd83bd0726 0x11343c2807b04b6 0x109c48888651902 0x17042e186330c6e)) (q (w 0x96e436880503b2 0x2e2c39384d70a69 0x2c7a16ac8210b6e 0x198c3eb859d00fe) (w 0x24462e285c313be 0x20e44e8c4dd17d1 0xaca4f8c8ad13fe 0xdf42b486bd01aa))) (q (q (w 0x15bc03581e69903 0x6a453a41e7877a 0xa4414982c51412 0x17640f38569055a) (w 0x79e0ec88210ab6 0x19442bf82911aa9 0x137c41c81e710ba 0x226434384d709ba)) (q (w 0x1fbc0b0835305da 0x2fdc423866513e2 0x19a40ec85c50b82 0x79e48888650602) (w 0x6b416a876d1901 0x26d41ba8b4503aa 0xef441085b70306 0x250c1cb839f00fe))))) (q (q (q (q (w 0x27c44fe885c93e3 0x79c3eb809f0fde 0x21941e783d508a2 0x76431a84271222) (w 0x1aa443885c10b86 0x21b440286ad10a6 0xe6c4238665038e 0xc040f387d71286)) (q (w 0x109c228891110ca 0xf3c10285c30c6a 0x214c0ec85c107aa 0x201435488710d5a) (w 0x304324409f90da 0x1af406a8295022a 0xaba060c3bd06fa 0x35414a81611332))) (q (q (w 0x1d403d86bd0f0a 0xe7c1cb82d50182 0x2efc33481d91042 0xb520f3c8650ab6) (w 0x1bc3018aa50dc6 0x2efc0f383bb0b1e 0x79e18088650ab6 0xabc32480d50e49)) (q (w 0x1a7c3938a0905b2 0x135c26e85d910f6 0xbb444c86870a5a 0x10e43c2816106a6) (w 0xc045fb81e70852 0x19a40ec88210b6e 0x21942ad8bbf0392 0x2fdc4ff884683cf)))) (q (q (q (w 0x15bc5eb856a85ab 0x274416a8838879f 0x219442e81e70fde 0x1aa443885ab0b5a) (w 0x23120f3c6ad10a6 0x8c06a82f305f6 0x68c0e882b1055a 0x20842db81ff02f6)) (q (w 0x339a0ffc7ef0fae 0x135c0c082d581aa 0xbb444c82ad055e 0x10a41cf816106a6) (w 0xef41dc87850862 0x7fc2c183711646 0x211c3328d110522 0x17042db820517ee))) (q (q (w 0x1fc0ec88210b8a 0xc042c387ef0fae 0x1ab442986a910e2 0x79c2c385b110da) (w 0xa4c15641ff90da 0x1c963b68b2708a3 0x1443b6c71d0749 0x45c1ba850f1716)) (q (w 0x2c8c5ca8943014e 0x168c392843902ba 0x21740c181d506a2 0x1fbc0ff88650b4e) (w 0x21c433488210b6e 0x1fc35688530d52 0x201404f81e70fae 0x199442341ff90da)))))) (q (q (q (q (q (w 0x81418081c717ee 0x3d424b43018b0e 0xa6433182c71a3e 0x134287887b0646) (w 0x7fc18088650b4e 0x21c404f81e70fae 0x201435688530d52 0x180c34f409f90da)) (q (w 0x27c12d41e78a26 0x7fe01686fa813f 0x27c33e833917b1 0xe4c1cd8d7484b7) (w 0x45c07a8d030776 0x11343c2807b02b6 0x18d421385410a92 0xc060ec85c10b86))) (q (q (w 0x1ec08b8b5b0181 0x1bb437486f704da 0x16dc0fb834906a2 0x1a1c2ec855b1042) (w 0x2aa2060c66905ee 0x27922a0c0df06f2 0x27fc41c472585ee 0x33124ccc3bd06f2)) (q (w 0x176460349f18b46 0xedc2b5856f072e 0x20e41bc8b9f09b2 0x16dc4cc807513fe) (w 0x156c5df81c91042 0x1bc6ad49998fde 0xe6c3da83bb00ea 0x7244108999108e)))) (q (q (q (w 0x1b6c0c549998ab6 0x15bc36185d913fb 0x20e41bc80dd0ad6 0x46405a8b5b13fe) (w 0x21742ad8821022e 0x318455249ff8fde 0x1ec03783b3087e 0x29d62ad8bcb177e)) (q (w 0xee4302837d198d 0x211c1cd8a811116 0x29d408b811913fe 0x27fe42e855b1042) (w 0xde453ac4d905ad 0x117428c84949503 0x27fa5ebc39b173f 0x2174392899902a2))) (q (q (w 0xc042d585ad10ca 0xc0643688530392 0xcac01580b51989 0x45c08c82f900a6) (w 0x27841a381d503ee 0x1e14131815b0692 0x16dc213844d1286 0x1d3a4ffc07f1042)) (q (w 0x176c1a88bd98d82 0x1a1c1a483e90426 0x7dc33485b71132 0x22ac2c683b8980f) (w 0x754462833b005a 0x1fbc568817b03a2 0x301c17682f705f2 0x45c08c80b501a6))))) (q (q (q (q (w 0x27c41085b703ee 0x5442b187d700fe 0x27fc31a85870b62 0x76404f88530fae) (w 0x301e2e085c310da 0xd2402786c31209 0x16dc17b89b51366 0x46408b80b51042)) (q (w 0xdf45714c6180fe 0x250c1de8b0100a2 0x320605a807f1042 0x1c7c0d4890513c1) (w 0x123c33083a50b4a 0x21942e285b70b86 0x9640ea4cc78726 0x124c4234d0382fe))) (q (q (w 0x1441ff8cc712ba 0x34b44eb4cc78b6e 0x211c07f8ae293af 0xde41be883913ae) (w 0x3204663895906e2 0x46405a80d318c2 0x19a441081f7022e 0x21942d3885d1a06)) (q (w 0x21b40ec89ff0c6a 0x275e03f85c10b86 0x275a595cb2b087d 0xc043eb8c0702a2) (w 0x96e04f825b10a6 0xc060c283810add 0x275e0d783a314fd 0x56c429844d0f09)))) (q (q (q (w 0x27fc31b4a7f82be 0x27fe0ec85c10b86 0x135c26f84070e4d 0x27fc429853b0a72) (w 0x14405a802d0d7a 0x1fc1de81170232 0x109c41085b71286 0x17042e1863714fe)) (q (w 0x3044cc49ff83b2 0x16ac4328a7f084e 0x27fc3eb85ad10ba 0x170c0ec86330c6e) (w 0x27c12d886d0b82 0x44c05f86bc8183 0x2b0406f898d0e4e 0x96e41085b71686))) (q (q (w 0x10c41de83e50a75 0x27fe17689e49333 0x145c29b84d30d32 0x27c0af85c10b8e) (w 0x30443886a710a6 0xaac5614c0790da 0x75416882150656 0x16dc1a483470232)) (w 0x11343c2807f04c6 0x27c53f87d70182 0x17042e18c070c6e 0x630c86d03b2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,222108194734179),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(24,792726454290980997),(25,218259904036963),(38,1026920227353051177),(44,9076843046387410083975),(47,13825794191),(48,126457663250575),(49,5838635016),(51,126457663250599),(68,2150168177918171692144604718940204),(79,15771500608),(83,67076719501344),(93,7181475876),(96,15771607152),(101,119859250946199),(144,986386184996552851),(152,8117549280517546090629),(162,423372451980943379),(171,62128917299217),(180,224307217989731),(181,213861857525859),(182,139104395829441),(183,972895731307823239),(184,118209446748295),(197,10773132750418941878276),(198,10773348923201055662084),(199,10773348927599370608644),(206,12148121733),(209,810742502202318980),(210,1026915284316102788),(211,1026919682631049348),(216,1324083581899038726),(217,1324114368627269638),(222,8560329705974398263431),(227,9076834016645147377832),(229,508966138433806377),(236,1925297),(237,8855495629397396340784),(241,15053034108739421585474),(243,67077122302031),(245,9076883578782177681577),(247,990909030104334517),(248,184668476852469765),(250,9445872508950864920789),(251,68723839295520),(252,37480796062654617038069804),(254,5192923326925279062997258722361504),(255,25389988159855548839403526),(269,68916889132202542184530068),(271,633901773306272447823716139170),(276,1067474069577007252),(285,9445602263833211363488),(289,135252078354582),(290,125355601207437),(298,4362461201),(301,39048039980386841514721399807374786566),(303,35738154803217),(320,8633945523490613641361),(331,1026940575633997924),(333,1031430430090764457),(334,959366236768223379),(346,712769),(353,12752044182),(357,135252682383510),(362,2150158270771006118239077111218180),(363,50583642480708),(365,68727060865116),(368,8117549265121833009292),(370,1058463014783000629),(372,1108009767241474203),(373,563017031214342189),(384,454917444138770437),(386,1053948428361777314),(390,1139539361270186146),(394,67077793366063),(421,309521885859214903958502326316),(422,1126035161941164213),(424,8187682863),(431,80273342496835),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(447,68726255427661),(449,11953940565911115702276),(454,116561924366468),(455,125358017388676),(456,125358554259588),(466,12027736550504854511622),(470,117661570228358),(471,126457663250566),(480,1777731),(483,15053020595190753755202),(485,923326993851793540),(487,88255311515560969450618884),(488,932334193106534532),(491,986377388634980484),(493,119860593524899),(514,108312969494662),(517,4058707082415199346758),(519,135251876823103),(520,7584014415),(535,563017030878765101),(542,981901280825409620),(552,32989308690468),(555,135252682432678),(560,37782953708079925550268453),(566,69823657410009289765077124),(567,981902380739747991),(569,118210252152982),(577,140754468823260),(596,999917878962077846),(599,6510272582),(609,14757823148216879308818),(616,1139534415481462938),(618,123314344747336099095494722),(627,2515281262251981731508037960171586),(650,53331683303456),(653,6107619410),(672,55531041947701),(682,810742502202318997),(686,307042076661112988414421516332),(688,15436906723),(696,9335106467317849276561),(701,1153060608197435573),(721,68726255132717),(749,13429734148748914294828),(750,13429788193594314162220),(751,13429788191944442740780),(759,8449626711987856973988),(761,1026939476591943827),(762,1135039063399170220),(763,1135037413527748780),(766,62129319985231),(771,13503521126143398363182),(776,131957436039342),(777,131407076245678),(791,1476534280),(807,14161330326),(808,129207046414514),(828,131957436039345),(829,138555311210682),(832,55528558764037),(837,68726725247036),(838,563000534513369133),(859,1751936540138848260),(860,5838733332),(861,1769950938648330244),(862,1787965337157812228),(863,1153027620096827559),(864,1751958533056086060),(865,1823994134176776196),(866,1842008532686258180),(867,59380406575172),(868,55531042119757),(869,563009333827764284),(870,3252501),(872,3350805),(873,3318043),(875,3219749),(876,3252517),(878,3350821),(879,3186983),(881,3252519),(883,3350823),(884,1769972931565568044),(885,1787960941393371154),(886,1783483730447679532),(887,1801471740275482642),(888,1819512527466643500),(889,1842030525603495980),(892,18610368442077862137924355328336510980),(893,25389877416324768745963524),(894,3350833),(895,14352044320389790793794),(896,14499618272979467206722),(897,14794766178158820032578),(900,436900846270726167),(902,3350845),(903,129202415255684),(905,3252549),(906,3318085),(908,3187015),(910,3252551),(911,3318087),(913,14942340130748496445506),(914,8389140533),(915,14610298737421724516418),(916,14757800630218742456338),(917,68726255394893),(918,68725181653069),(921,3318097),(922,1139516820744937641),(923,4612140933121606918180),(924,8633945523490613698722),(928,3318109),(930,463926291520200745),(931,80273342496875),(932,756685010740740136),(933,1026900988382969956),(934,954843394345042004),(936,864771401797632064),(938,2990429),(941,1134987379439861884),(944,1080944183911415920),(946,15053047628335000698926),(947,963850593599782998),(948,1035908187637710950),(949,1008886589873487968),(950,14647174208971610841094),(951,1053969319149797526),(956,810728206269186100),(965,9445872508951536083125),(967,1153060608130326709),(969,72544293960510362747142292),(971,633901773527669423098173849748),(972,454892702778163205),(974,486444288650321940),(975,56627600588807),(977,140754468692149),(979,9224480048822248685746),(981,1153060606586691772),(983,9445818460804647608401),(985,121510263562405),(986,6912925715),(988,1031448572636463213),(989,77379554490089514397761696),(991,70427898945374174525563028),(996,454900949786730532),(1008,454900949786730537),(1019,2150098844208105591415719610859524),(1030,2150098844208105591415721020260358),(1032,486444289120182308),(1034,1044962122311188646),(1036,1044962122311188649),(1038,77380587633869427754893516),(1039,127006345150630),(1041,633901773527669425848832401556),(1042,1035926876180766772),(1044,14647138180723541983236),(1046,1080990366486618164),(1082,56631157776466),(1083,1139548160517644476),(1084,103366241099909),(1085,8389378110),(1086,712789),(1087,563009333223923780),(1088,563012082606972964),(1089,6308913214),(1090,108313439240333),(1091,8744567407048492089396),(1092,46733271146546),(1093,60480052568151),(1094,1071984270166614182),(1095,67077793439806),(1096,508942496181780497),(1097,51682885394454),(1098,1130524467246309524),(1099,1071984270167023791),(1100,8389361724),(1101,8744711522236567945300),(1102,60480052568134),(1103,13540387581146570522690),(1104,55530907795492),(1105,9335137996365948010692),(1106,8389509214),(1107,60479448473622),(1108,60479448473670),(1109,8389509182),(1110,1058473467928977508),(1111,9445872508950931742893),(1112,71335183677961894102401192),(1113,626473224678613065226743316512),(1114,9445872508951536042172),(1115,262470492037476332793191841836),(1116,1324083581899038729),(1117,117110606307475),(1118,77380587593332632860598448),(1119,990910679707459732),(1120,55529901023268),(1121,1153060609606779061),(1122,2150190453584585897409895756611588),(1123,53332153073729),(1124,62129319952446),(1125,1139529467276443796),(1126,12617949332),(1127,609136625549358436971187585158),(1128,1153060609002676412),(1129,1071984270166769830),(1130,1071984270166769833),(1131,16980025492),(1132,51682885648403),(1133,104465350074518),(1134,16980287669),(1135,127554691555464),(1136,1153060607593250925),(1137,6308978750),(1138,77380587593335931865440464),(1139,6308741171),(1140,77380587521269540660576461),(1141,46733808001044),(1142,1153060609606820021),(1143,118209446723734),(1144,14429741206),(1145,1153060605781213344),(1146,8389492796),(1147,15905824828),(1148,121508719468666),(1149,9076816018191838306482),(1150,53332153090118),(1151,2271904730338006202848682145497134),(1152,4362469408),(1153,6510092336),(1154,14905446628855839596585),(1155,62126769381408),(1156,76171182140357687318487176),(1157,959382182504931349),(1158,8389378113),(1159,4501446957881608257557),(1160,129208187412560),(1161,12148048020),(1162,9335097462319832735908),(1163,7674768860557446594696),(1164,990910129817288885),(1165,56630687973398),(1166,486444291267928132),(1167,16106971203),(1168,1108009767845683387),(1169,16980025491),(1170,16845889630),(1171,77380144799411771899838671),(1172,16980025477),(1173,14966300737),(1174,8389492828),(1175,9335160511064878760114),(1176,8188076094),(1177,90713266470932),(1178,486444289657053225),(1179,9445818461905300504736),(1180,1026926273861558336),(1181,62128917282848),(1182,563017031214440493),(1183,5838733320),(1184,6510272553),(1185,5369282601),(1186,10133700616),(1187,62129655521328),(1188,2751774756),(1189,55531511914578),(1190,414377898519330836),(1191,91811972677640),(1192,5192920853161189796119410466226348),(1193,55531042029576),(1194,9445818464106941120593),(1195,6510313504),(1196,4698177577),(1197,1026919676791791668),(1198,302091223419751159162976346156),(1199,8892402627796626964589),(1200,563017029805252677),(1201,8892402629997260054577),(1202,12617949348),(1203,9076816013242425368754),(1204,1153050710176604284),(1205,12818792558),(1206,62128917102633),(1207,125906699329709),(1208,7584096323),(1209,67627213692996),(1210,8633945525140149616802),(1211,12953493652),(1212,12147916837),(1213,1053946228801650850),(1214,563000536661000252),(1215,55531042111558),(1216,1130506872711053460),(1217,77380587498732848476881044),(1218,9194176532),(1219,382843355278901268),(1220,103366241173637),(1221,99517749108884),(1222,46732801359908),(1223,8707709976289488437393),(1224,62129185644621),(1225,794704),(1226,11275468809),(1227,9335097462319832473764),(1228,53331481591816),(1229,74356280566222827522080855),(1230,135252078149695),(1231,7859209291242790887558),(1232,6509740040),(1233,238713322789208069),(1234,436900845532217353),(1235,6510313559),(1236,10805239828),(1237,1153060608667197501),(1238,8560320698775009263749),(1239,2751725590),(1240,563017031214735452),(1241,29139205685253),(1242,454892702174330888),(1243,10773348927599706152964),(1244,7674638263316085088398),(1245,563000534983155732),(1246,8449599696438547349637),(1247,4362567712),(1248,8389402686),(1249,2751725588),(1250,66498779337643682792120370),(1251,55528894308390),(1252,963862685744357416),(1253,1126035161941188755),(1254,1040437078246555688),(1255,999917878962200726),(1256,815220258809585749),(1257,1044961022799618212),(1258,990910679572709445),(1259,463926292795170823),(1260,8188051521),(1261,8187994177),(1262,62129655119889),(1263,129208187412649),(1264,3221561382),(1265,14362632343),(1266,532540),(1267,495452589698629654),(1268,7583875089),(1269,67077793439838),(1270,14362534021),(1271,74357239914028594649227462),(1272,20771337619641134942900394858547036164),(1273,9076811514592278274246),(1274,118761685827731),(1275,55531041751060),(1276,534854476883373738474149920809),(1277,54432134520854),(1278,14905203422929881440260),(1279,1548353),(1280,8412580035474758303764),(1281,135253286338695),(1282,12818792542),(1283,131957435981998),(1284,33551491928950896100589612),(1285,56631157776422),(1286,9445746397715736690781),(1287,130298906689572),(1288,7584145475),(1289,9445786914166779691168),(1290,62129655570480),(1291,77379554490089513994952849),(1292,67627347927110),(1293,414377900465856583),(1294,77380144799408473029337248),(1295,9445818456959042035872),(1296,9445746396066469306528),(1297,563017031214735420),(1298,9076870067985174544455),(1299,12818817118),(1300,563012082606833700),(1301,138552827412575),(1302,9076883579334148505775),(1303,4612194981816908029993),(1304,138001327235220),(1305,584377824689863841435209760933),(1306,9335137997463043195040),(1307,127006345150639),(1308,56631157776406),(1309,1153060609606820028),(1310,1139548159779283132),(1311,77379886400860856299815057),(1312,9076811516241478590614),(1313,1008926177124515935),(1314,103366240837765),(1315,9445872513900143747260),(1316,46732801130504),(1317,1080990368634101844),(1318,8389320766),(1319,110016824881920224040419396),(1320,1139548159779283125),(1321,130298906689604),(1322,262468981064678267941168398340),(1323,13221101576),(1324,7583858705),(1325,77380587521266241387331744),(1326,8892371100950437871782),(1327,43985028849681),(1328,77380144839928223009882272),(1329,12818817111),(1330,127005539614855),(1331,77380587570812985120686244),(1332,60480052453414),(1333,1107991073597341844),(1334,1031423832416747653),(1335,135255970693295),(1336,76473819410092127646138518),(1337,62129319575569),(1338,68725584339012),(1339,127006345175190),(1340,10066845735),(1341,135251876954175),(1342,72846082459336082153635976),(1343,1085496716838838305),(1344,68726255476821),(1345,4501446957881608413234),(1346,8389320769),(1347,64986330637898063820193927),(1348,8855464055267173736489),(1349,9335065929974743187604),(1350,9335106449725394895010),(1351,9076870068535266418886),(1352,1135032458745126981),(1353,843863),(1354,62125158727697),(1355,454896551270432809),(1356,1153027619291521184),(1357,129203959029862),(1358,121502545199136),(1359,990909030103941189),(1360,62128917282881),(1361,62128917086216),(1362,10847149439983603220486),(1363,6936790978778857381956),(1364,382843355748802580),(1365,83418980840613072718594052),(1366,10805321820),(1367,77380587534779238151790760),(1368,6510305342),(1369,7674638256168252833801),(1370,563012082607079492),(1371,123314603042287727034376258),(1372,7822234720708013883476),(1373,14314961665113761153068),(1374,35737349513248),(1375,138553766846531),(1376,53332421550112),(1377,37480611392548597437677612),(1378,508942496047636512),(1379,990910679573217301),(1380,76170185763930494244798588),(1381,9445746396616225054880),(1382,50583642480660),(1383,20771479616327491387610388546950692870),(1384,103366241058964),(1385,5704515603),(1386,16912310332),(1387,53332421550148),(1388,9999482902),(1389,846776247694557221),(1390,91812442480648),(1391,1153060607593251003),(1392,68727060865084),(1393,25389877416323669033009156),(1394,108309143920676),(1395,307041169708493863709275947074),(1396,307041169782294350802996265026),(1397,62129320009766),(1398,75869171951797976918310974),(1399,127008962560169),(1400,3221561380),(1401,11073355817),(1402,62129320009815),(1403,981897982156210240),(1404,563017031214538822),(1405,7674638256168252801157),(1406,18777495616068704296262747039990136876),(1407,6510313552),(1408,55531042111529),(1409,508960089911697440),(1410,8188051515),(1411,794683),(1412,9298185950420471021628),(1413,2147549191),(1414,1787975785739788320),(1415,116561924366501),(1416,68916889244808477129744544),(1417,68725651243067),(1418,6308634671),(1419,52231030439956),(1420,794716),(1421,117110136520868),(1422,307042983687519092713074475052),(1423,13355319304),(1424,307042983687532610109160570929),(1425,6510116881),(1426,1139548160517742780),(1427,277330607695589446404865884176),(1428,486444287844851717),(1429,2271892347914856037619194541916176),(1430,106115020128404),(1431,14966300734),(1432,548905),(1433,9999556640),(1434,1139543212715376833),(1435,32038858743756181790359570),(1436,90716957876292),(1437,1135025313731870844),(1438,6510329948),(1439,56631425687559),(1440,56631627227183),(1441,46731995906053),(1442,59380540940324),(1443,56631426277455),(1444,59380540940356),(1445,1153060607593250995),(1446,139101174407332),(1447,454917444675936324),(1448,307042983687532610109160570924),(1449,55531578957860),(1450,20605184100368234123130393486312914948),(1451,876638),(1452,6308765755),(1453,56631627014151),(1454,990910129817288852),(1455,1153060609606778989),(1456,9445818456959444689056),(1457,14610325770565971460142),(1458,7181475908),(1459,7382483003),(1460,1107989973883478039),(1461,62127776063527),(1462,2271899778577775274351287710793772),(1463,2271899778577775274351287710793789),(1464,981902380337037398),(1465,14295769269),(1466,76473266007791356970631330),(1467,1153027620096835759),(1468,74357719596934553157623974),(1469,55530034888709),(1470,16040018014),(1471,62128715882575),(1472,8265114240752985677974),(1473,1139534415213011140),(1474,9445872508951535780027),(1475,13221019656),(1476,14942340134597927993410),(1477,14610298741271156064322),(1478,9445872497403442266260),(1479,52231030439944),(1480,563003286044188704),(1481,8892384591956164354210),(1482,6510329873),(1483,12617949347),(1484,1153027620096835729),(1485,9076798001593969721415),(1486,9076798001593969074199),(1487,6107619398),(1488,9445818439364976574609),(1489,12953493667),(1490,454892702644117512),(1491,68726725247067),(1492,1139510223473770644),(1493,68727060881470),(1494,2150175605558518084890695901233196),(1495,8117490733720645304465),(1496,8634035592734449189026),(1497,15053002578593220976646),(1498,436893149622231072),(1499,53331616104480),(1500,15089670863666976956420),(1501,959370086871089316),(1502,3800484178484821090336),(1503,68726255534157),(1504,14646949005897947717636),(1505,130307430326404),(1506,563003285440069692),(1507,12027736550504988786756),(1508,463924644199129120),(1509,56631426162767),(1510,7084310912915574169664),(1511,13355319364),(1512,98414478770258),(1513,655427),(1514,1107991623152033961),(1515,6912958551),(1516,1643872141999194156),(1517,55531511914501),(1518,563017030878896181),(1519,14966907031),(1520,11140587543),(1521,563012083211083824),(1522,9335178533710866424028),(1523,9445872513900143747292),(1524,815220258809544789),(1525,609136020865042665328319053961),(1526,62128917299232),(1527,609136020532996765652402487430),(1528,9076870068535266394183),(1529,9335178527112722612397),(1530,463922444504711231),(1531,68726389743703),(1532,8892375604550803300525),(1533,1062977070912282788),(1534,9076770979996407218326),(1535,815243901531111464),(1536,2515298598550835422096582739853378),(1537,262471701406067351385574752260),(1538,10810269458237556883522),(1539,17248903280),(1540,990910679573217349),(1541,1013430876867567764),(1542,20771479608898340437413006971932983342),(1543,9445872506202488479932),(1544,125906229543045),(1545,18777495625973433720823837405930176548),(1546,486444290798026772),(1547,52232909922324),(1548,16040583293),(1549,8389156914),(1550,5704802357),(1551,990910679573217413),(1552,9335133486711153532949),(1553,548872),(1554,117107988676675),(1555,170161456337575601869779096912309474443270),(1556,7248584771),(1557,8302034753247350751377),(1558,76473450434700800018350225),(1559,6510272579),(1560,8302034753247350358097),(1561,563017029805056045),(1562,4362469393),(1563,14026326084),(1564,6308946002),(1565,8523368657784919343254),(1566,6308946005),(1567,1153060608667254977),(1568,7382720599),(1569,869299194305052817),(1570,76171588009256407979933851),(1571,901207),(1572,9076770979996205965462),(1573,972894631594926228),(1574,292768063391268881),(1575,4362584112),(1576,9445746397716005126337),(1577,9076798002144061571207),(1578,72846340682231216505757705),(1579,9335137996365948010660),(1580,70126147164364328817426564),(1581,1139543212782297220),(1582,2147663889),(1583,262472003526792244406432153644),(1584,129207717134448),(1585,66498963782546636447826065),(1586,1013428677710069908),(1587,72846082666534655126773920),(1588,77380144848956864553558185),(1589,1044962122512498852),(1590,4990022473165680938140083596443780),(1591,52231030341649),(1592,1135039063399170237),(1593,9076798003793396162695),(1594,508967236401635369),(1595,22542136016913),(1596,7674768869354546274440),(1597,8892253978219376681096),(1598,46733271195701),(1599,1153060607592603709),(1601,77380144848956864620781744),(1602,77380144848956864486310063),(1603,128108541542441),(1604,1107983376009314367),(1605,9076798003793396162710),(1606,712771),(1607,8634089656273022886021),(1608,9335137994716412084412),(1609,968378385436033174),(1610,91816133935174),(1611,4501446951832146714645),(1612,135254091743382),(1613,9335065929974743187652),(1614,127005539770518),(1615,98410317651988),(1616,1787985130246430726),(1617,810740302977540228),(1618,4362256392),(1619,436896998047211552),(1620,5839003656),(1621,55531914567716),(1622,1139548160517701693),(1623,53332622811168),(1624,59928753053766),(1625,2150158273189152981948456065581074),(1626,130306356584580),(1627,68726859505751),(1628,7859069662060277170216),(1629,609136625549358436973200851078),(1630,59380406698061),(1631,131956831281231),(1632,53330676531260),(1633,6510092348),(1634,262463237744553761983627837444),(1636,1153060609606721724),(1637,1130524467044843668),(1638,1139534415213011092),(1639,18611443528643608144297874386730500100),(1640,9076870068535265902742),(1641,53332488675393),(1642,1108016365720871081),(1643,1013428127954256020),(1644,1134986279256858705),(1645,125357547167876),(1646,1319590975911280644),(1647,32038674249289998237229062),(1648,62129789739056),(1649,60479649800254),(1650,1008926177124515936),(1651,262470492037476332790507159556),(1652,53332153065540),(1653,122060287959187),(1654,454892702778335252),(1655,1044931881915957381),(1656,1153060608667254963),(1657,262472305979671137239970709570),(1658,67077793480783),(1659,13503521126143398363185),(1660,2150158272886700103058918511525892),(1661,9076856557176493572137),(1662,712786),(1663,3726656680787848798228),(1664,9076870067985174806697),(1665,454899299512557576),(1666,130857387729065),(1667,129208187396308),(1668,9076870067985174806567),(1669,9445791415012325826645),(1670,77379554481080115716956305),(1671,8389509217),(1672,9076834016644946051240),(1673,7584145495),(1674,68727060881505),(1675,140754468823233),(1676,8855495617852524519524),(1677,20771479616327491572077834781940203566),(1678,131957033074789),(1680,129208187412528),(1681,532528),(1682,13221101609),(1683,1058469620443521046),(1684,1058471811882549289),(1685,589329282504707858800415850583),(1687,9445746397715535364256),(1688,7342619381939397869702),(1689,76473229073768059226423366),(1690,9335065929974877429893),(1691,999917878961815702),(1692,129208120033449),(1693,10133700628),(1694,3394583752918373408805),(1695,135252682383526),(1696,10773132750418941878293),(1697,55531914371117),(1698,56631157776446),(1699,2150190453584401461496005454520324),(1700,8389509185),(1701,53330676531248),(1702,1319612968828518444),(1703,262460819671553603842240454660),(1704,68726725238869),(1705,7674566190327676338309),(1707,2398315446753254703125),(1708,68725986828341),(1709,255045269358210324930184134660),(1710,2535576054278599099717986134999084),(1711,90713736257556),(1712,62128917299292),(1713,62128917282903),(1714,67077793439841),(1715,2150158270771006118244577354039340),(1716,46733808074805),(1717,7382745153),(1718,564567156877839405092045127845),(1719,2292182188181463838263381710028846),(1720,62129655357488),(1721,55531042127892)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2690538,get4 s2690538 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2690538 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x214c29d84d30905 0x18dc2138a7f18c2 0x7642e085c3180e 0x304438809f10da) (w 0xdf4015856e94ff 0x4645ad80b50d7a 0x301e2ad8821022e 0x29541bc80d708fd)) (q (w 0x2e6a630c8210b6e 0x3d45528b9b8cca 0xc7c43b4c818dc6 0x320408980d50fde) (w 0x1af4630883908c6 0x2e2c603807500de 0x20842e085b70b8e 0x143c42385090ab6))) (q (q (w 0xdd45a7853a98c3 0x19444234b4f8862 0x20e443a8c818522 0x130456084bf0c92) (w 0xecc5524cc78a6e 0x1c9c3728c0700de 0x318429c8cc70e46 0x16dc2ad8bc9169e)) (q (w 0x301e0af88711042 0xb942878c810559 0x109c3f7817b0a72 0x18d44568d070afe) (w 0x17042e1885d0b5a 0x1bda172c1d90b8a 0x9b403a806f0d76 0x21942d589de915b)))) (q (q (q (w 0x57c0e482e5180e 0x21b443886a710a6 0x20e45c1884685cb 0xeec1b883790736) (w 0x11343c2807b077a 0x301c42949df884e 0x16b4432885d13be 0xb9431986370b56)) (q (w 0x3044388a7f0392 0x17042e1886d013e 0xc9c5b3409f83b2 0x171c18f8b248183) (w 0x171c59242e58b82 0x5441a482ed0b82 0x27c3eb826510a6 0x22dc25e887a90db))) (q (q (w 0xbc419e86010e56 0x18843128cf50d0a 0x20842db85cb1446 0x33ea4efc669127a) (w 0xcf433186870c2e 0x994334887b0d3e 0x198467d4a7f813e 0xbc462f8847180f)) (q (w 0x1744300869d0686 0x20842db86250c46 0x27c334893d04ca 0xcf430b88aa98c3) (w 0x154c26988990d0a 0x29fc2848c61084e 0x29fe04f814d0cd2 0x14242138d2f1a31))))) (q (q (q (q (w 0x21942fd89eb0c46 0x18540a689df14fe 0x19a404f87d704ca 0x21b443886b11202) (w 0x214c30a833904ca 0x345a436c09f0fae 0x347469049df8d56 0x1fba53fc09f0c2a)) (q (w 0x16d44884c6196e6 0x158c30a869f0c36 0x20144ef88710cd2 0x27c53f885310da) (w 0x16dc5808cf29223 0x24d46304c819042 0x320427083e51072 0x172c34284bd19ea))) (q (q (w 0x20144ef88710cd2 0x22aa630c09f10a6 0x1cac30d88b705a2 0x97448884bd18c2) (w 0x20842db8a7f04a6 0x172c3428cf51446 0x20144ef88710cd2 0x1f5c04f885310da)) (q (w 0x24440e588649223 0x20144ef88710b96 0x1f5c04f885310da 0x29fe19788b69223) (w 0x1a2441085b709b2 0x17fc3008c618cd2 0x8545784c81813e 0x20842db84d9116e)))) (q (q (q (w 0x4440ea4cc787c2 0x341e03f811499f7 0xe4c68bc6630b49 0x7540bd857f03b6) (w 0x21944f0807f0352 0x18542e285c10b86 0x244442e87d7013e 0x27ac09e8baa83b7)) (q (w 0x21c433481db1a33 0x214c436880513be 0x13846b341db813e 0x1864342868709b2) (w 0x16dc43d869f0bfe 0xd3268ec6691042 0x101c4a1434d8cc2 0x174427086849a3f))) (q (q (w 0x34b627c848a9a43 0x5ec0e881a91a2d 0xef41c983710b06 0x170c432807f1286) (w 0x171642e85c50b82 0x171268bc4bd19e5 0x277c43886691a32 0x2444429886d100a)) (q (w 0x1a7a2e2c09f0fae 0x171430d88ab027a 0x277c438866903b6 0x27c429886d100a) (w 0x1a7c640887a83b7 0x17164ef88710cd2 0xb44488cb0d0dd9 0x20842db85d30b8a)))))) (q (q (q (q (q (w 0x19a434f860110f6 0x171604f89df10e2 0x1a1c31282d1198d 0x1712640c09f0d0a) (w 0x18042ff8c810ba2 0x21c4334887b0d3e 0x1c9a2e2c09f13be 0x37c17e4c81961a)) (q (w 0x22dc3608c170e0a 0x3202663c8210b6e 0x171441085b70a3a 0x188a68cc853100a) (w 0x34626aac4010bfe 0x19a42e28d551a42 0x214c40289df10e2 0x34a442e45c5813e))) (q (q (w 0x346604f85cb0c2e 0x13c01582ab0df5 0x1fc08b811903aa 0x1a7c68c868713c2) (w 0x277c43886691042 0x345a690c7d7100a 0x22da68bc8210b6e 0x20842db8d758a3a)) (q (w 0x35dc11a89e09aef 0x22ac68b889905a2 0x21c42e985d11a32 0x34846aa880513be) (w 0x214c43681db0b8a 0x33ca2e9c09f0fae 0x1a1431284bd07c2 0x17146908d550ba6)))) (q (q (q (w 0x21c433488210b6e 0x214c436880513be 0x17160ed87d7013e 0x148c63082d1198d) (w 0x347430c85d11156 0x277c438825d04a6 0x32022e9c09f100a 0x33d434284bd09c2)) (q (w 0x20842db8d1d0ba6 0x94c4ef88710cd2 0x214c402809f04ba 0x226425e8a7e8ba7) (w 0x97412988210b6e 0x186434f88ab0ba2 0x277c43886690b8a 0x1f5c429886d100a))) (q (q (w 0xb446ba4a7f813e 0x94c41085b714fe 0x19a434f85d104ba 0x21c42e286191156) (w 0x214c436880513be 0x1a7c68f87d7013e 0x21c433486190c3a 0x27c429880513be)) (q (w 0x29fe3eb886d0b8a 0xa9e3ce82a713f1 0xa9c0198bd10ca1 0xbf428d88470966) (w 0x1c143768685097e 0x19a434382d10d82 0x27c40289df10e2 0xef2153c5b70fae))))) (q (q (q (q (w 0x1c8c1f282fd80fe 0xb4430d86f1054e 0x16dc43d89eb0d3e 0x33d412e82531042) (w 0x21c433486870d0a 0x1f5c04f880513be 0x20842db8cf2854f 0xf941f082fc8ca3)) (q (w 0x1a1415384bd0ca2 0x174c41c8a7f19ea 0x21c433481db0b8a 0x1f5c436880513be) (w 0x1fba0edc853013e 0x1bcc55b42a785ca 0x342c193832b0a76 0xd1c56082ed0432))) (q (q (w 0xce40af83490d6a 0x14ac30a88210b6e 0x134c34c45c5813e 0x17042e386170a6a) (w 0x15a467d45d3813e 0x14cc31f847b08fa 0x174c436c6230d3e 0x17144028319013e)) (q (w 0x1fbc63e88b68ba7 0x143c311804d0c02 0x174c298850b0a26 0x16dc2b185cf0b9a) (w 0x27a2e9c09f1042 0x14c469449f99ac2 0x217434c84d313f2 0x17042e383190ba6)))) (q (q (q (w 0x74a2e9c5c5100a 0x10b46404a7f846a 0x2b0441085b70a72 0x1a625e8c09f0b9a) (w 0x33ee2698c618632 0x10dc2e383191165 0x2014438809f0ba6 0x7e457e45d38b8a)) (q (w 0x16dc43686010c2e 0x8642e2809f1042 0x37c67f41f98ba6 0x14bc287804d0fde) (w 0x96a0fcc56303f2 0x37c0c1811900da 0x144c287804d0fde 0x158c2e681f917a2))) (q (q (w 0x10d469441f9813e 0x27e428585130aba 0x7e442e869909a6 0x171c2e982ed0432) (w 0x21c404f88210b82 0x96e0a981da83f3 0x2d9c3f782d118f9 0x144c28788b7009a)) (q (w 0x171641085b70a16 0x96e0ed825b0a71 0x27c2b185cd0b89 0x37c46b87ee8b8b) (w 0x14be297848101a6 0x14bc2e9c3e90a75 0x144c2e28c0107ce 0x186430e825b0a16))))))) (q (q (q (q (q (q (w 0x20840fc825304ba 0x21c404f87d703b6 0x201418c887683f3 0x96e2e085c702be) (w 0x120c34c83190d69 0x17042e3853709a6 0x96c295809f0c2a 0x301c432452f90e2)) (q (w 0x10dc04f86230bf6 0x27c297850f108e 0x33ec29d452f9072 0x14bc132861d100a) (w 0x171c0fc883904b6 0x27c3eb81db0b82 0x2b0464041f990e2 0x17164a3809e8a5f))) (q (q (w 0x21b63378671116d 0x10d4216861b0d3e 0x14d2459c8210b6e 0x17042e388b319f6) (w 0x201412e825310e2 0x145c04f85c504ca 0x7e63eb81db03f2 0x27c34f86191a31)) (q (w 0x1e122e2c5170cd2 0x201454a835902c2 0xb4445b82f9042a 0x16dc43d83150646) (w 0x19f435781d91042 0x135c67a86150a56 0x1a1434382ed09be 0x145c334809f0b8a)))) (q (q (q (w 0x76e3eb81db03f2 0x7e633584bd0d09 0xc5607c80ff0d89 0x171633682f30d0d) (w 0xe4c69c47d7916e 0x27ac459c49510ca 0x76c04f866f08ba 0x198c66a885c928f)) (q (w 0x17fc45b88650b9a 0x189431182190bf6 0x27c41085b70b86 0xbd415349f983b6) (w 0x120e27b848295fb 0x1aac2418c3d1071 0xe4c6994bd1900a 0xf0c43285df1a72))) (q (q (w 0x189431189f90bf6 0x1d6443881db013e 0xd524fcc5b70de6 0x1aac600c1d90632) (w 0x21c4191832d100a 0x30f630086ec980f 0xabc26982ed0d35 0x37c44188e708fa)) (q (w 0x25a424187ef1072 0x301c62788050d56 0x313e43888530b82 0x18f407f8cdf0b21) (w 0x33ee2fd89eb114e 0x12542088991116d 0x34e466a839310ba 0x251c67d88650cc6))))) (q (q (q (q (w 0x20842db85c3064e 0x251e0ed81c9013e 0x2d644418cfb1165 0x76c0e4809f0b6e) (w 0x27c1308257128e 0x2172459c87117a2 0x219445b8cd5197a 0x19bc2fd85ff0c32)) (q (w 0x1a8c3528b590c7a 0x76c41085b70b86 0x198404f825704c2 0x27c35285fb10ca) (w 0xc8c6004947865a 0x84445b4bd18d56 0xabc2ff83e51803 0x11fc23e866f0ce2))) (q (q (w 0x220c35188e70d4a 0x20e406f8b1517a2 0x1aac4b484830fde 0x22cc4238947100a) (w 0x27c41085b7189e 0x1af2241c87110a6 0x1941d648b3804a 0xf540dd8d390586)) (q (w 0x251e33489ea87ab 0x120c0ed83d510ca 0xf56191848f013e 0xf561ea887b0905) (w 0xb0c1a980f51a4d 0x288c176832d100a 0x21940dd8cd510ba 0x76c0ec85c313d6)))) (q (q (q (w 0x19941918669013e 0x120c1ea884710a6 0x25a664e83ae87ab 0xf5624183d510f5) (w 0x120e2ad83791569 0x1c2255ac2610685 0x34e41c9849b086e 0x1c2604f83d503b6)) (q (w 0x27c3848d1310c9 0x25fc12d883897a3 0xe4c42e843717da 0x76c2e18d3919aa) (w 0x187a12dc09f07aa 0x2adc627c6230426 0x14c66f81b10dce 0x19c42c8858f046a))) (q (q (w 0x27ac2fd863d0cde 0x211c332825b10ca 0x72441085b717a2 0x21c404f83d503b6) (w 0x2ade26d88b68363 0x211c38488c910c9 0x2192384c09f0362 0x21c404f88c904b6)) (q (w 0x6c638486650362 0x288c34282d11819 0x198466a885d0b96 0x219442386010bfe) (w 0x19a44a38bd10d3e 0x76c41085b70b86 0x21ec04f83d50362 0x37c15341b18362)))))) (q (q (q (q (q (w 0x1c0c39f84e484b7 0xf561f4861e854f 0x6c2384c39d0d79 0xf941534bd18a42) (w 0x18941a08d68981b 0x32f61f083e907ca 0x2d9c13082570de1 0x1d0437f85ff1aaa)) (q (w 0x16dc65e84e50e76 0x6c460b809f1042 0x21c417287ef04b6 0xf7c45b4cbd90a6) (w 0xbbc30085ff13f2 0xabc3508afd0682 0x11f424086470c7e 0x16dc17287ef197a))) (q (q (w 0x6c460b809f1042 0x214c4388c0704b6 0x201435588f284b7 0x21c40ec814d04b6) (w 0xbb4592425b90a6 0x17042e38c07068a 0x277c40242e590e2 0x2f44423825b05ca)) (q (w 0x1c3a12dc85310e2 0xb963328ceb18a6 0x20e425984631a6a 0x14245e8884704b6) (w 0x96e42988710362 0x6c22e0c4db0a75 0x96e12d85c78a2e 0x211a438ca6306a5)))) (q (q (q (w 0xf8430f484797a2 0xeda479c5d10d0a 0x4f40d849df880e 0xb145d58a9a93f3) (w 0xa643328337065a 0x96c0ed8209040a 0x2192102c339013e 0xc8c0828bab193a)) (q (w 0x59443c83530e1e 0x76414c81710622 0x1c3e0ed825b013e 0x20124efc40113bd) (w 0x211c42982050e1e 0x21945a38c04840b 0x199466a8645031a 0x35a41bd82af0566))) (q (q (w 0x1544259883901be 0x134c25e885d0ba2 0x1ac444c8a230d0e 0x170c19c82f7127a) (w 0x72430a88210b6e 0x19f40d8850903b6 0x8143f7884710a6 0x1c3e04f825b0cd2)) (q (w 0x288c17d82f3198d 0x219466a885d06fe 0x1a845d586010bfe 0x6c40ed85c313f2) (w 0x96c33482050fde 0x19940a6870f013e 0x3b4095470f908e 0x53c3c284f90116))))) (q (q (q (q (w 0x118c52082e50196 0x199438788390966 0x6c428483d90412 0x4ae0a6884710a6) (w 0x1fbc12d82f7137d 0x327a104c12b040a 0x7641a982c705da 0x21740bd888085cb)) (q (w 0x21940dd8cd503ba 0x199417283231756 0x211c0ed81d90b86 0x464035811301ea) (w 0x20140b2812b01be 0x8143f7809f0412 0x22da095c85304b6 0x1a74198832f11e6))) (q (q (w 0x19a404f88210b6e 0x6c428e852304b6 0x2be4328868483b3 0x219466a885d0b96) (w 0x148c28e81d91756 0x170c33284a70726 0x27c0d8850903b6 0x214c259825b0cd2)) (q (w 0x4ac175883908c6 0x211c04f825b0cd2 0x27e2e382050fde 0x4ae19583270de1) (w 0x6c635584ff187d 0x4ca0ecc0ed1379 0x113431b41db807a 0x8262698d62840b)))) (q (q (q (w 0x9641288caf1759 0x240c0ac88c71562 0x18f42c8425b865a 0xf662fd89eb05cb) (w 0xbfa2dbc403116d 0x16422e1c6c10e0a 0x18922e3c2350472 0xde455346518432)) (q (w 0x1c3e1bc88a08e0b 0x4523c2c0e10d79 0x1d2a3f7c06d01fe 0x2242402c0eb01ca) (w 0x54435c482182b6 0x211e361812a9073 0xc5436283a30931 0x1a9c27f8b8c90a7))) (q (q (w 0x1306260864890bb 0x1254432c4091149 0xf1427248818a3e 0x21962038864878b) (w 0x1364448c66b0d11 0x26f62ec86869143 0x7440ea822f0365 0x13b427e8af693f3)) (q (w 0x2be602981d09537 0x2bf618986ab155d 0x59435584ff0f75 0x1a64333869e8f77) (w 0x1e2e353878a968f 0x1682336c66d0d0d 0x187c4354b8d8c96 0x301e13281d297a3)))))))) (q (q (q (q (q (q (q (w 0x74a64fc2d30c91 0xaca4dbc1d1136e 0x61c1594cbd8d06 0x8ec1664cc785ea) (w 0x1a5c1ac864b043e 0x26f211dc09f0d56 0xbc433649bd85f2 0x328665086ec8cdb)) (q (w 0x33ee1ec8a791191 0x1682538c09f14e1 0x24941ab4cff838a 0x281416349258d2e) (w 0x82a685c64b0cce 0xb24199833502ea 0x7c268bc09f058e 0xac0ea41f1804a))) (q (q (w 0x2cac1de4d19804a 0x16fc2de86489a3b 0x348637089f89a3f 0x349e1ff84090c3d) (w 0x34a62dc892d10dd 0xf1a582c6711609 0x1a9435184090cde 0x34e610981d49a67)) (q (w 0x1a925a5cb4b0475 0xb443514d618c02 0x1c8c0044d758ce2 0x97412986ec9aef) (w 0x138426c87269af3 0x35f627f884c9af7 0x11426bfc4ff0ff9 0xca4376445185e6)))) (q (q (q (w 0xefc1e24d81864a 0xbb46af8a66878b 0x2be2533c5e1116a 0x2be608184990096) (w 0x357e35386a90ff9 0x328a6c1c5e11669 0xaba01dc5830076 0xa543624ca3995a)) (q (w 0x1f9c35387f0995b 0x361e329857c9b0b 0x68a6c4c5a70af9 0x157c6c44d8b8bda) (w 0x1fac44387f11b13 0x27c1054d8d8fd2 0x1dbe04f876e8417 0xc324a8c09f12a1))) (q (q (w 0x27c4bd430d813e 0x25d604f897492f7 0x284a182c09f0609 0x27c5304a13813e) (w 0x2a3604f8a8c94c3 0x7f200ac09f0029 0x27c51f41fd813e 0x87e04f821e947f)) (q (w 0x6a140c09f0501 0x27c00f401b813e 0x2ec604f8bb0803f 0x28d25c9c09f1725) (w 0x27c49b4a35813e 0x15c604f8570926f 0x2dd239cc09f0e71 0x27c6474b75813e))))) (q (q (q (q (w 0x323e10c85da813f 0x1de26c7c6ad14c1 0x9943124d91802a 0x8dc11a88aa9b27) (w 0x2aee3608aba9b2b 0x1da26cbc3190f2d 0x366600a801f0036 0x7c6c8c01b1b21)) (q (w 0x6542f2857e9b37 0x1d226cfc5ad1b3b 0x1ce26d0c015003e 0x368e1ae83570666) (w 0xc1c54687391531 0x2cfc5524a999b46 0x369632082ac954b 0x1bc2635c5a918d5))) (q (q (w 0x1a226d3c2ef05ea 0x156c2b74da99b4a 0x31ae0cc8c6a9b57 0x278e0ba89e30591) (w 0x36b6139827f0415 0x20026d7c6d50319 0x6644b24db195de 0x36d60b28a989b67)) (q (w 0x11ea262c66b0989 0x6c6d04db79af6 0xcce199820a9b43 0x20626dcc2991939) (w 0x207a64ecc9d0cb6 0x30c3bc4dbb8376 0x36fe46b88569b7b 0x37060b98b4d0f81)))) (q (q (q (w 0xcca6dac6ab1b69 0x16b40d34333866a 0x33e26e1c1dd03ca 0x3743624cf986f6) (w 0x18043504dc581ae 0x37261f083bc9b8f 0x198c5778a0719a9 0x17e4682882c99ab)) (q (w 0x373610b82ac9b97 0x4ac35086190685 0x19a417b868705d6 0x1a8467b83429b9f) (w 0x1a9c220855299ef 0x24de35689369ba3 0x374e35686a71011 0x18826eac3510685))) (q (q (w 0x16ac64e4dd78c02 0x16b42f08d86993b 0x28243524d8797ce 0x376e1f083b69bb3) (w 0x16ec2df85210d3d 0x284c13883049bbb 0x32ec2d04ddf9b46 0x3786503859e9977)) (q (w 0x29aa463c437118d 0x378e14c898b1a2e 0x8e46f2c2191575 0x2f565ea89749bcf) (w 0x1e526f4ca630589 0xa645ea4ba39746 0x265e0ca899697ab 0x82a6f5c60b0b3d)))))) (q (q (q (q (q (w 0x183431b4ded823e 0x37c63538be69bdf 0x15fa50cc5fb1431 0x82a6f9c5e10b5a) (w 0x25cc4d84df58bda 0x1a842fc859e92e7 0x17e45f883b89bef 0x37e61a88dd697e3)) (q (w 0x16042bf80411969 0x346e2e88d1a996b 0x37ee27684fd003d 0x1f72609c63d1825) (w 0xc2415e4dfd8632 0x377e0b28dde9bff 0x3642700cdc10f29 0x366a6c8c4ed1bf6))) (q (q (w 0x3752701c4eb09f6 0x95c6eb4dd58656 0x381e2fc88d29c0b 0x1602704c02f1551) (w 0x280c1b5464d8c9a 0x383618283529c17 0x383e27084d9116d 0x176a2b3c56708fd)) (q (w 0x19c45ec4e1197b2 0xd3c22b4bd98bbe 0x9a41a4434f8e72 0x111c2ab445782b6) (w 0x38560a881129c27 0x77a70bc2ed1445 0x381a70cc17302ea 0x92c1614e078726)))) (q (q (q (w 0x386e0dd8d0519aa 0xabc15882f50319 0x11fc606847c9c3b 0x387e19688c8981b) (w 0x388616882150b85 0x17a4711c33306a9 0x10cc1534e258512 0x5cc6f987bc9c4f)) (q (w 0xd5c11e821e9c53 0x106c20985529c57 0x38ae7158a129c5b 0x38be24b80f519f5) (w 0x31da685c6571a15 0x1b8c6bc4e3182ba 0x33e2719c9f903aa 0x31fc3ce4cf986c2))) (q (q (w 0x8946b6479d8566 0x260e4c1869b0cee 0x2602476ca3111d9 0x29ec4734245848a) (w 0xc6451d49818522 0x18042ff8c129463 0x28ee58286a50d46 0x29ee2be8d8b0b01)) (q (w 0x237e46f873903c9 0xcca609cde10b41 0x15c04247358e6a 0x2e165c28b92810b) (w 0x31fe27584fb15ed 0x82a6b6c4f30d2d 0x198c6684d8b8bd2 0x19d4279869899a3))))) (q (q (q (q (w 0x381e0d48e069bc3 0x194c33b8a2d0415 0x38de33a8da09c6b 0x2fea71cc66713b5) (w 0x19dc6fa4bfb8b4e 0x17ac28386929beb 0x1a4c32988b09c77 0x38fe1f1855c9c7b)) (q (w 0x1a6a720c06d022d 0x37d618686971bea 0x369a53dc38d14f5 0x13fc6fa4e4384ae) (w 0x39160d681d29beb 0x74a091c4cd0245 0x12cc69a4e4780e2 0x22f635388bc9a6b))) (q (q (w 0x28b2714c1791c51 0xd9452a4a2d8cc6 0x146e22e851a94ab 0x278a6c6c67d1b19) (w 0x59449b49e382ee 0x55e28b8156926f 0x35ba68dc5b91a35 0x1aa47124d6f8b72)) (q (w 0x34ce1b18d329c4b 0x1e3a4aecb5712b9 0x2d5c699457b8af6 0x2b3e2dc8ace8f1f) (w 0x34ce18f84ff155d 0x362a71fce3f0c45 0x362e34b869b0cee 0x1ec08c430d861a)))) (q (q (q (w 0xb32725c15b1c93 0x1882726c64b0cae 0x6041584e4f8432 0x394e33788b69ca3) (w 0x13fc46187a31305 0x9145924983863e 0xc7c27f87930266 0x15aa122c9830d4e)) (q (w 0x28cc5fd49839ade 0xc8c3524a338abe 0x234c32d85f9059a 0x125c1c980f50b42) (w 0x3956287866311fa 0x82a506c5091419 0x1a5a56fc31f15be 0x92c66a4e578ca6))) (q (q (w 0x1e760c1879c99ab 0x331c15981890fed 0x396e07f84969cb3 0x232a72ec0490365) (w 0x30fa72fc0e708ce 0xfc2464c3f8a0a 0xd6413a821e9cc3 0x1d32731c335043f)) (q (w 0x7400980190a0a 0xc3413b83589ccb 0x54c35c4e678632 0x5dc0ba82c88d73) (w 0x39ae65385389cd3 0x39b671982930561 0x82a737c2ed137d 0x390c1a34e718382))))))) (q (q (q (q (q (q (w 0x39ce0958e43868a 0x4ca73ac18113f1 0x341a73bc08b01da 0x20e43e24d0781fa) (w 0x341c3e548399a0e 0x341c3e74e7990fa 0x83c31246b98d72 0xc8c10f4e7b842e)) (q (w 0x1dc424b83191106 0x3f4089814f0a42 0x1aac27b8d070f1a 0x20e473c86b91352) (w 0x20e671c86968d73 0x233a11ec23d0415 0x4aa467c1bb0cc6 0x66c4d649a984c2))) (q (q (w 0x22344cd4d078abe 0x1a7c19185f911a6 0x143c72a863f1106 0x164467499b8cc6) (w 0xdbc1b5881880b3 0x335666a8d049cab 0x26a61a289a90691 0x230273cc9911805)) (q (w 0x23060c4879906fa 0x20a422e89910e4d 0x143c2088e7d892e 0x3a061f5838e9cff) (w 0x369a741c15317d9 0x39ce73989a903d2 0x207a742c293055d 0x17e419185a50cb6)))) (q (q (q (w 0x126c45388830726 0x1484743c663092e 0x1252745c1bb1d13 0x1a9444185f9144a) (w 0xc8c32d85211d1b 0x3a2c07a82c30592 0x1ae4745c1bb0cc6 0x3a3e07387788d73)) (q (w 0xbd4159820f0691 0x194c3338df69d23 0x2df46954df78c96 0x281432986570cce) (w 0xad43ff4a058cce 0xe4c2fc88a896fb 0x1ff2454caef1a0a 0xbf46d04d2b856a))) (q (q (w 0x4cc21380930886 0x13dc60785ed0aa6 0x20460c188109d27 0x3a1a616c1631859) (w 0x17fc73c4e9581ea 0x311c24b88070ffe 0x2d5c07e82b50a36 0x34c41180db0782)) (q (w 0x6c00f83689047 0x39e61c5838507b6 0x1e5474381c11be9 0x208e41180fd056a) (w 0x3a1c74bc1c10619 0x3a6607e82b50f2a 0x1ae4290882309ee 0xad43fc48239a56))))) (q (q (q (q (w 0x208e43e88231d37 0x143c15a8e83100d 0x3a5e0ba8e969d3b 0x3a6628785051d31) (w 0x32a274fc0fd1d0d 0x3a6474e4ca980fe 0x208e43e8e9b1046 0x125274cc06f0d85)) (q (w 0x2d8a74ec36306ca 0x126c45388290812 0x22a473e87fe96c7 0xad440380fd0822) (w 0x14845ab80db1d3a 0x35e44f048a98d72 0x2c1474388290352 0xad43e2880701fa))) (q (q (w 0x36c2908b571d3a 0x357a454c8a90d72 0x208e41188a9056a 0xb1c65783230f1d) (w 0x125c07a810b062a 0x232c32e845511fa 0x34c24784b71d3a 0x198c287852b01b6)) (q (w 0x1ae443e88231d36 0x208e07e8e888f1f 0x1c9c24584331a49 0x125c414845508ba) (w 0x106c210859c9153 0x39e41c585751d26 0x1eac25b81650f2e 0x19d424588cb06e2)))) (q (q (q (w 0x30fc34b8e570caa 0x3a2c24783190a0a 0x59471545758cc6 0x1ae4069857491fb) (w 0x1aec69045758f1e 0x1a5c2908a049a43 0x15d418c85051d2e 0x12d456545758f1e)) (q (w 0x4cc26683f9087a 0x5940d887bb025a 0x3a7a266c31909fe 0x143c74147bb8376) (w 0x1a8c11c8cce9a4b 0x15b431e86430d3e 0x19f42e4889b0306 0x226e287887d1016))) (q (q (w 0x226c59a84d3134d 0x1eec3e58d251076 0x15d426688310a1e 0x36c069887d091e) (w 0x13363c786b901aa 0x8a44428333043d 0x22a210fc3190266 0x3f42908c470bfe)) (q (w 0x21542828e8b0f9e 0x21f4418881310a2 0x1aac35c80db01a6 0x8a63c784cd0d52) (w 0x30e22bac1110779 0x123c25b88cb08aa 0x221635580d30a1e 0xe0a3ddc50f0f75)))))) (q (q (q (q (q (w 0x39fc1f2889b8e22 0xe7408582fd0d6e 0x25b45f684371ac6 0x143c5ab80d501b6) (w 0x202c41d87bb0f96 0x1ae443e8229110a 0x8a63c784cd0d52 0x1fc55184b713a9)) (q (w 0x1e3e07a8a78899b 0x1f723ddc0ff1c81 0x22a61148885856a 0x6c434b821f1995) (w 0x141418c86ab02ca 0x269e0e08a04843f 0x1f0c10f84cd0fcd 0x123c3f885051d16))) (q (q (w 0x1e443f186b901a6 0x1336454822910fa 0x229c24b82391105 0x34c10f48a796c6) (w 0x21f43c887e3043f 0x1a5c74b8a0493ab 0x1f9c28783190a0a 0x22a426686a913aa)) (q (w 0x1ae443e82290fc6 0xc6435588fc899b 0x355c0ea46b989ee 0x23f60ad8c5c9153) (w 0xd241a283271209 0x28161308d8093ab 0xe3c01e80370155 0x146422e849694f3)))) (q (q (q (w 0x188c2ea8c3c96c7 0x1c9c6bc84330c4a 0x1af408188288bab 0x169421180688207) (w 0x172440840698752 0xea65f38693109a 0x1f8454fc0d3153d 0x60c2b64c398f3a)) (q (w 0x1d963798764987b 0x2d12667c38f1935 0xa241aa4d258306 0x17842d38a329aaf) (w 0x358e32184949467 0x24d26bcc4390f05 0xc646644a9f953e 0x2c9a720c64b1993))) (q (q (w 0x19d473c4e7d845e 0x213a6c3cbe71b0e 0x1f9c3e7884d1a4a 0x30e432a83a89a4b) (w 0x122c1b889348753 0x1a6c49ac6550b92 0x34c1d482ed0d2e 0xcd473343a98f3a)) (q (w 0x1e3427b8165061a 0x19145078be49cff 0x13dc61c8a970caa 0x24d434b4a0f8306) (w 0x34c50782ed181e 0xd6249ac4f70f3a 0x19dc1998b9302ca 0xc6460786970bd2))))) (q (q (q (q (w 0x283e27b89350f5a 0x209444587af1285 0x1fa43e185b10fd6 0x2f9632a84848f5f) (w 0x299a744c5e1187d 0x18da745c48b01a6 0x3a4e2208dd10842 0x15562c185550915)) (q (w 0xc1c5468b931bdd 0x6141be856e860f 0x362e5468d8a830b 0x1ea418c8e251669) (w 0x13bc2808ce49bdf 0x82a280cd8709df 0x19dc4cb8dad190a 0x32162d685e10ca6))) (q (q (w 0x236c4f680851b85 0xa242b88333036a 0x39044f1408583f6 0x5dc18982b693db) (w 0x198c0f54dad82e6 0x126c4008393061a 0x333a0f5c0fd1526 0x7aa667c4f7183e)) (q (w 0x7ae27b87950a42 0x365a642cc851b0d 0x217c3ce80d302ca 0x365e2bd87f09b0f) (w 0x4540a680f50475 0x1ef4199821f0232 0x1fc32b8c0f0bda 0xc643ec84f70d2e)))) (q (q (q (w 0x333e32a8cce8477 0x21d2712c6130c6d 0xf6c1b64e4188aa 0x76432a8e3b0036) (w 0x13dc73c8c9b1cbe 0xdd46a18b1c83b3 0x60c3a28a97168a 0x22bc56f4c9b8ab6)) (q (w 0x241457c86c295bf 0x191c1498295005a 0x2ec54b87e10566 0x180c64d4af98306) (w 0x21d4445864708ba 0x250426687d29117 0x326a4a0ca930546 0xdf428c83c7195a))) (q (q (w 0x1d144eb888b07ce 0x13341fe884f1a4a 0x21443e783a909de 0x185433e89411026) (w 0x393466443a98546 0x3d4441832309df 0x282c51c88750352 0x133442c488b8a1e)) (q (w 0x21343ff888b1283 0x96a1d4c2a30752 0xea212dc50f16ae 0x2d6412d43a9856a) (w 0x13343d7425b8a1e 0x1f745ca8773051a 0x222e1d4850f0af6 0xea464dc57b0fcd))))))))) (q (q (q (q (q (q (q (q (w 0x9441a3488b9116 0x19bc43a895c84a3 0x1f7c12d4cad88ba 0xea4445857b0f86) (w 0x340a12dc3a91936 0xcac12843a980e6 0x222e61f87c484a3 0x20045058b691471)) (q (w 0x33c41518a33187e 0xc8c45a864b0bc2 0x143c5f386670d46 0x18dc4128c369417) (w 0x1e442aa8b9306e2 0x178418983171466 0x19dc32a8653116a 0xc7c3ee455597ce))) (q (q (w 0x1a7c2fc8a0b0aaa 0x143c5f388b50cce 0xc4c45845558a0a 0x2f9c45a8653062e) (w 0x155412d48258bc2 0x141471c8be68aab 0x96a2aac25b0aaa 0x9e41054a0b9d12)) (q (w 0x282c4ed87fc84f3 0x96c5f386670aaa 0xc643e2425b8a0a 0x282e18c87fe8aab) (w 0x73a51cc2ed1022 0x28e46fe4b699cba 0xeb22aac5c90aaa 0x16d42cf859d0386)))) (q (q (q (w 0x27ac54687d30387 0x123c3c687d90f8a 0xbb461c8a0a9473 0x20b40e18a8c9417) (w 0x28e450587dd0f22 0x199c287869f0bf2 0x1a4c32586530caa 0x96c18f848f0aaa)) (q (w 0x282c61f87dc8387 0x207434886551116 0x96c0e1831f0792 0x15ec26641c38a0a) (w 0x1a5c33389eb0fa6 0x141424789c90fb2 0x207654f879c8aab 0x143c42f89eb1281))) (q (q (w 0x20b2445c6970cce 0x1724445881d099a 0x143c34f86550d36 0x15542bd86970cce) (w 0x70e282825b0386 0x209c42f8af90fe1 0x3104391455584ca 0x222e1a489a90c36)) (q (w 0x222c3ec857b0aa9 0xd2429c8caf194e 0x5642878b57185e 0x155612d81c305da) (w 0x1f644e4815f17d9 0x20746cb488b891e 0x172432a8bed10be 0x14dc269869b0d2e))))) (q (q (q (q (w 0x15540ac850f1116 0x37f20e1c25b0386 0x18fc7174555863e 0x1334400881d93d6) (w 0xc64403850f0546 0x21d2445c55504b6 0x143c5f649418c7e 0x1e1a4e4c7d91353)) (q (w 0x2b1c4e14a0b8872 0x134c34b8655096e 0x2724287848f0a6e 0x207a4e4c25b1116) (w 0x14147154a39838a 0x2f9434b4a9f829a 0x2a7c732892495f3 0x222c0a6850f10fa))) (q (q (w 0x269c40049259392 0x199c33b89eb0416 0x143c34d86970bda 0x249440385050f2a) (w 0x70e0e1825b1116 0x4ac6538cad0e45 0x9641a28539195e 0x209c176850f0692)) (q (w 0x96c0ac87d910d6 0x70c0ac89a90386 0x14dc26988389117 0x5640e1888b0a1e) (w 0x16cc71e41c38386 0x20e62c38a150b92 0x30e4408865516bd 0x133441c884e9023)))) (q (q (q (w 0xc843f38811109a 0x1ff413282ed0af6 0x1f3c12d88550632 0x27aa408c5050386) (w 0x199c266884f0a42 0x96c0e188550d2e 0x70e282857b1022 0x40641481010205)) (q (w 0x14e4653851b15cd 0x21da081ccaf0a6e 0xc5212dc5050f26 0x1cc4d9479380e6) (w 0x20462878e6a80e7 0x181a414c5f90c69 0x16ca41cc69f0472 0x5ec2c185850abe))) (q (q (w 0x18940ea83710b92 0x1f6133807d14be 0x222e58281010ba9 0xee2492c6b70e21) (w 0x1aa43ec49a79812 0x2a9424d49a98f8a 0x272643a839b0c86 0x1a9252fc28703b9)) (q (w 0x1aa46344a9f8662 0x16e42dd8bd0954b 0xedc014838296bf 0x3543624bd18776) (w 0x16243244be581b6 0x190c248858e9813 0x12bc1d084e6986f 0x14e429b8caf0a36)))))) (q (q (q (q (q (w 0x21f433e8e9d16ae 0x218c40d81029873 0x133443e867d1872 0x1aa46ab41038a1e) (w 0x40a39ac3130e6a 0x15f2081c15311ba 0x30fa1f5c3ef07d6 0x24d43ee4c398d52)) (q (w 0x1a9c2bd49358ffe 0x329e1cd895898d3 0x25064ed85211281 0x213c08181c31abe) (w 0x39fc3e241c38206 0x2e4c3d749db8d4e 0x1a9c49a47af8f22 0x19dc50787ae926b))) (q (q (w 0x13dc49a83190d2e 0x1ebe0e189db0d4e 0x24d62f086a7187d 0xe6c03f8b871d15) (w 0x37c432a89350fba 0x1a9c27b89db0f5e 0x276e0e18c690386 0x276c40089350f5d)) (q (w 0xc4c5bb47af8386 0x20046c582770f5e 0x1a9c27b89db0f62 0x21520e1c2b50386) (w 0x40c42787af9a26 0x2a4c3e949358386 0x283e6c387f093b7 0x1fac42c821f0f39)))) (q (q (q (w 0x13dc54987b11002 0x8ea5c3c9db126a 0x344c403423b9a26 0x222a11dc23b187f) (w 0x3f428d811501b6 0x1fac208852100fe 0x8ec40d886310ce 0x276c49a81c3170e)) (q (w 0x1aac61f88008477 0x24d40e1823b1117 0x24d40e1888b0af6 0x8ee18a87168387) (w 0x70a445c5c91429 0x107c05741c3856a 0x215457a884c926b 0x357c0f549db8206))) (q (q (w 0x123c04241eb8206 0x14146f74b879b16 0x31a608181c30ffa 0x27b415184f7170d) (w 0x36b43c849ed891e 0x123c39a8084970f 0x70c4f68b871b16 0x40c6af8c6909ee)) (q (w 0x31a40f581c2810b 0x2bd43de4085810a 0x217a0f5c9db1b6a 0x2140e181eb1a26) (w 0x2164a08085187e 0x2dea0f5c2611429 0xe8c24d494180ea 0x117c46c40ff81fe))))) (q (q (q (q (w 0xe6c3da8d5a8747 0x13dc6428df091b3 0x276e35386151c52 0xa245528c830a01) (w 0x1ff42d685e11abe 0x140615a81030f5e 0x344c3de8db5100d 0x70c042850113b6)) (q (w 0x14062848874810b 0x7a412b8e3f1c09 0x21615a80848f5f 0x213c0e187b11b69) (w 0x2002081c0850206 0x2160428103056a 0x21604288dd0999 0x2b7a081c2370365))) (q (q (w 0x1e520e1c2070406 0x198c69f48dd9b5a 0xe2c2c149db8376 0x1b0437a49ed8342) (w 0x238c51d4aa584da 0xde448c88369477 0x154a57acb6506e2 0x30f442d4b6582c6)) (q (w 0x21ac21b8b5e96f7 0x2e1e0c18caa96bf 0x129a61ec0f114d9 0x12aa61fc4630966) (w 0x333441b4c699932 0x6c2641c0d301be 0x18245474c858bc2 0x31463568c50951f)))) (q (q (q (w 0x3b40b281db0919 0x304410d41db85da 0x5943f6829910f2 0x20dc08980d301be) (w 0x4f4196880303b6 0xbb407a81070e8e 0x1a841918c6909a6 0x16e43438d29114a)) (q (w 0x21bc33285bb0b7e 0x4f458b41db99d6 0x216a58bc0df10f3 0x41c3a38c1115ea) (w 0x1fb414c899d020a 0x34a445284d3162e 0x211433285bb1156 0x76c259883710de))) (q (q (w 0x75c1aa41db908a 0x16fc4ce86a083af 0x1d1a4cec6650b76 0xc7c14c81051312) (w 0x2d5a4cec99d020e 0x1fb464186a110f2 0x21142dd85bf133a 0x14245ab41db83b6)) (q (w 0x145c5ab41db83b6 0x1154258499d90a2 0x16f42dd858e95eb 0x76e0ed899c98d3) (w 0x2f724cec0df0225 0xf9c2ed4c838b92 0x2f2c2008d629933 0xf4c0fa8452995b))))))) (q (q (q (q (q (q (w 0x37c08c41f5879a 0x33c63be87e500f6 0x154426881250d2d 0x33c2092c4eb0cea) (w 0x534461812510fa 0x153422686750aa2 0x58c22944d189d6 0x15341e683d309a2)) (q (w 0x3172229c4eb0aa2 0x7d43bd882f01fa 0x1fe404287fa83eb 0x15340b181f489a3) (w 0x114c2758551029a 0x2e741dd4125824a 0x3ec36241f5822e 0x1fa2229c3c701ee))) (q (q (w 0x197a461c95b182a 0x1dd25cec17702f2 0x462678c151029e 0xc5c34d4d25932a) (w 0xc6434b43178bd2 0x17a627586ab0cea 0x34a63f1887d0fc9 0x2146abc87d0e99)) (q (w 0x4c00c87a51ab7 0x17240d84d63803a 0x7f26c3c183168a 0x2143f141fd9532) (w 0x28c63558a309b2f 0xc4c0cf833306ad 0x29cc3bd4357969a 0x93c5c282811076)))) (q (q (q (w 0x1a84191831906b2 0x21464288351496 0x199c3558357099a 0x20d2140ca310cee) (w 0x2a643e588331b0e 0xa040fe8d97099a 0x1e820fec0850d56 0x5940fe4281810a)) (q (w 0x192c51e41fd8502 0x2e1414786bf058a 0x1aac0cf833306aa 0x15c45a682990626) (w 0x34cc140c67d1b82 0x24dc41d428f8d56 0x60c2b8877b152a 0xa3c3e588330fc6))) (q (q (w 0x2b2c1ed428f8d72 0x13dc18c81650f56 0x1e943d084b31706 0x149c6e843578d56) (w 0x26d411781d48d73 0xa3a35fc18300fe 0xa3e2f481fd06ae 0x109c221807d0ef5)) (q (w 0x1f2c6e885531076 0x17ac0d849b58a4e 0x13fc0b289b5087a 0x7f441785e90d56) (w 0x33ac63649b5851e 0x34d40ec8527187e 0x76633284630966 0x1df418c8e631be9))))) (q (q (q (q (w 0x28c63558119029e 0x13dc518814d0231 0x1aac2f481d9043e 0x17a40ec87cd00fe) (w 0xd5c14789b50d56 0x36d20ecc1fd0bd2 0x7640fe85e906ae 0x7f61bc8b4883b3)) (q (w 0x5cc0ee806b0229 0x53c089421f82ea 0x3d410f82870042 0x38043c888f101be) (w 0x36d400e80130032 0x87e0ec83390cfa 0x1aac10f87a51bbd 0x1f9210fc1d910fa))) (q (q (w 0x21f406980df11ae 0x21f410f87cd1386 0x53c3be428f83b2 0x21f43d2828f0ae2) (w 0x1724363428f83b2 0x35a4176869b08fe 0x1f0c3e8837906af 0x1e0454489dc8ae3)) (q (w 0x37442a98a0f0886 0x2162363c6ab0a4e 0x93c33c859d142a 0xccc2a98359093a) (w 0xfbc52d8a0f0b6a 0x1b1c14b88d10be2 0x59433285e90f5a 0x6c42e483191cae)))) (q (q (q (w 0xa3c27f8afd0ae2 0x127635581d9043e 0x15c424e879d1185 0x13fc57e81d90d56) (w 0x12760d885c9043e 0xfe435c80df1b35 0x127406981330f2e 0x2bf418c81b102ca)) (q (w 0x7642f486ab09fe 0x4b21fcc28f043e 0xccc0798b4b0196 0x17a41ed801f002a) (w 0x76410f828108e2 0x6c42f685eb02ca 0x1aac18c86970cee 0x4b401c809283b3))) (q (q (w 0x104c25880cb025e 0x76429385530886 0x17ac2f686550cee 0xc640d881650d2e) (w 0xa3c33285e90d56 0x16940ba8e708073 0xe41fc40938abe 0x32e1988dc68073)) (q (w 0x18ba01cc4ff0071 0x21f421e407980f2 0xda45c141d996e2 0x10f400d801f07b6) (w 0x49210fc449013e 0x17fc35241258a4a 0x4141b442818a26 0x94089428f820e)))))) (q (q (q (q (q (w 0xbc462f43f9822e 0xdc0f0443d85f2 0x2ba24ec19b0b02 0x13d4242457182ce) (w 0x2bb22f8ce790bd3 0xf1a35cc64b0caa 0xa452a46c789ae 0x464240847d008e)) (q (w 0x12c2c947818226 0x1265ad81170092 0x3423cbc0ef1815 0x34623582a1020a) (w 0x1e761b5836d094d 0x134c26e89190e99 0x26d643e87fa8f5b 0x10ec03e4a0f89a2))) (q (q (w 0x1bcc3ac85de80fb 0x242601b89088bbf 0x5ec3208c830b09 0x28c617b82b3055e) (w 0x28f643e80851061 0x1f8c4ad82fd0f85 0x2e1c3218d729497 0x5d40bc85a094e7)) (q (w 0x1f940428d289513 0x2bb61448e189533 0x5fc5a28213039d 0x2bf62f08bfa82ff) (w 0x32ea5a5c4631739 0x2e1e0bc81750032 0x376a605c4f90909 0x18745e84c6d87ca)))) (q (q (q (w 0xfa46794bd18b96 0x5e40b9857e9907 0x2f2c1cb83b6990b 0x34ce2f585829977) (w 0x5e40b985e10b05 0x365e04e80ac9b0f 0x1e126dac407116d 0xe7c35e478581b2)) (q (w 0x36422d847c9b83 0x37be1d78c3e9bb7 0x279a6fac413075d 0x279e2fd8bab17c2) (w 0x5e60bc817313a5 0x274e0b981771635 0x2d7258dc5171d05 0x446069811114ae))) (q (q (w 0x1e4252bc3190f55 0x37c5394bbb9776 0xdcc2e8887e9bfb 0x380603f874890ff) (w 0x34c06f8ba90f21 0x2e9a5d4c17302ee 0x274c3c84ba789ae 0xbb417b8bba93a7)) (q (w 0x15425ddc17302ee 0x37ba70cc52509d2 0x1b2a6f7c3d30a4a 0x2e8a714c5cb06f2) (w 0xbb45cb4ba393ca 0x56c63b4b979746 0x5d40b98a5e9747 0x1e5e27c879694bf))))) (q (q (q (q (w 0x1b0c22e85191cb5 0x36c06f80d509c6 0x5dc40f45198e82 0x356c3e08a6302ea) (w 0x298e00c801d0026 0x298c3b4839b13cd 0x4c6ad87c102ea 0x29a24f3c019003a)) (q (w 0x251c4798c5f046a 0xeb2531c5fb1756 0x23842b54a699c5a 0x30c41db4c7789a6) (w 0x12141c9837102ca 0x19ec29284e9187e 0x81c2598463173a 0x37c0a78e48973b))) (q (q (w 0x740098b970ef2 0x3d44784c318032 0x1fc52f878c9c57 0x23c407a811500d6) (w 0x279c3b38c310042 0x4c5cb877901be 0x251a478c019003a 0x30c65d58a5f90f2)) (q (w 0x19945ce88f10f41 0x1d9c58d87a90072 0x4c00e801913ce 0x45c06a8e988f53) (w 0x324c07a811307f2 0x5dc19b81511ce6 0x1e6c103820102ea 0x279c3b387510f6e)))) (q (q (q (w 0x4c3d48b970ef2 0x2fb2103c019003a 0xdb41b584b10a12 0x1744342479b840e) (w 0x1da42fc8d008f53 0xdac1b788c90d4a 0xd1c1328749040e 0x23c6270887e8f6f)) (q (w 0x1b1446b83c70eb6 0x35c06e806f0ef2 0x44c08b80d301be 0x148c67284b30e9a) (w 0x1e7407a85170a3a 0xd7c3a385090962 0xf2c1e8836b07ae 0x19940a8820706da))) (q (q (w 0x279c19687b693cf 0x12b23dbc66502a2 0x37436149e78cca 0x1c641d24b9781ae) (w 0xe0c2e487111a4e 0x39b40bd802f0b06 0x1e6c29a810b07ca 0x12e4284877908e2)) (q (w 0x14425684b10596 0xda43a3836f01ea 0x81c247836d06d6 0x10dc295807f0ac6) (w 0xc8c4b68aa31342 0x122238cc07f0cca 0x25dc3bc479b8966 0x34c3cd874d01be)))))))) (q (q (q (q (q (q (q (w 0x45409c89c292ef 0x1c6467289771343 0xda42d4874900fe 0xf443db8af706da) (w 0x161c10383cb07ae 0x167412386108e33 0x1c642da49778b42 0xdac1e8866512ee)) (q (w 0x2e7630a836f040e 0x1aac3ad4d018376 0x4f41ad8ce5114a 0x1ac08b814d02a6) (w 0x2e7446d81dd01ea 0xf2c1eb87b715ee 0x69c33c85f90646 0x7ec4bb87190546))) (q (q (w 0xdac68085a50c22 0x81c1e8836f0cca 0x34fc3bc435b8c2a 0x19941918d0106b6) (w 0x45c09e88a486b7 0xb2c01c80f50eb6 0xf443db8af700fe 0xc8c10383cb07ae)) (q (w 0x1da43a485fb0cca 0x14f4242471986b6 0xd4a5cec4b3187e 0x66439c858318e2) (w 0x152c24182970536 0x1d3445285090f3a 0xda41b78615173a 0x1994191836d06d6)))) (q (q (q (w 0x1d6c1ad87690bf6 0x1edc57b87190d56 0x81c1e583d707a2 0xb140eb89648537) (w 0x1c6414d829917aa 0xf5c1e887b715ee 0x199419182070796 0x197c3338d6483af)) (q (w 0x19941b6836f0532 0x75c672835b0ed2 0x81c1eb83cb07a2 0xd6c68a876883af) (w 0x120e58b874c8537 0x22946728509187e 0xf5c1e8836b0536 0x17ec33282070796))) (q (q (w 0xd6c3b481d70ef2 0x1edc01c8af683af 0x81c1e583d707a2 0x152e0eb875b0537) (w 0xf5c1e583d11486 0xfe45aa4719840e 0x44c29b8caf1792 0x19bc2c7805302a6)) (q (w 0x1c641ec89eb0c7a 0xd7c3a384b101ea 0x17ec332836d06d6 0x33940eb835b0ed2) (w 0xf5c1e583d10a96 0xf5c2a58529040e 0x29220ebc20707a2 0x1ee414b435b80fe))))) (q (q (q (q (w 0x1edc1888af6852f 0x81c1e583d707a2 0xf2c521887a87b3 0x75c3ad83d707a2) (w 0x93c4f0454b840e 0xb040dd83530e92 0x12c40d4854b02ca 0x17e43b486610b4a)) (q (w 0x21ec28486a11756 0xdac1b7875b0cd2 0xf443db8af706da 0x75c10383cb07ae) (w 0x24c214dc29b07b2 0xf2c14d8ce503ae 0xb0610383d707a2 0xf441e5829b1485))) (q (q (w 0x1da214dc20707ae 0x199c14d88c9069a 0x75c1b6836f0582 0x85455b429b840e) (w 0x37c70081148583 0x12c42d280f50376 0x2eac28485f90ed2 0xe43ad887b1156)) (q (w 0x2bdc1b6836b06de 0xf2c1eb83d10f6e 0x1de433281d7040e 0x54c4ce434d8536) (w 0xdb41b584b101ea 0x339414d87790cca 0xf5c1e583d1069a 0xb0415743d9840e)))) (q (q (q (w 0x19c423e8601131a 0x1a8c44186a511ce 0x1d1c06f83d90a12 0xa0414d877906be) (w 0xf441a68ce51562 0x75c10383d70796 0x14a45c1875a8503 0xf441b4850910f6)) (q (w 0x75c140874d07ae 0x2c6c67241d7840e 0xa043a681d7187e 0xf441b583d70cca) (w 0x7ba0ebc2070796 0x344c5b841ef89a6 0xf5c1e583d103ae 0xaac3654281840e))) (q (q (w 0xa6e1bc8d730ae6 0x339425b82090909 0x21f43a6836d06d2 0xf2c1e881d716e2) (w 0x2f72104c20707ae 0x19040bd8a23052e 0xb0617b82af0566 0x288c343817b052d)) (q (w 0xcd41a942978566 0x198c2d2834f0c22 0x18543b48ddf0376 0xf443a4836b06de) (w 0xbcc5318165040e 0x19a4175829705da 0x122c06982c115ee 0xd7c3a3836f09f2)))))) (q (q (q (q (q (w 0x21f43a6836d06d2 0x75c5b88d5b0eb6 0x81c1eb83cb07a2 0x1e3c5d542978412) (w 0x27ac61b891b0b2a 0xb06334839b0bf6 0x31ac3a581ef1361 0xda433482810ed2)) (q (w 0x1d6c43e874d06da 0xf440eb8b711ab6 0x1de410383d70796 0x18a140c749052e) (w 0xda427c848b01a6 0x2dc443e874d06da 0xf5c1e583d103ae 0xa04104807f040e))) (q (q (w 0x11740fc849480c7 0xa062928c528413 0xe9c32f84cf003d 0x7fc08c42978abe) (w 0x169c638434d822e 0x6844f68ad10b02 0xba21ecc55f0716 0x2292233c29d08ce)) (q (w 0x1bc22a5cd550bfe 0x343238cc12b1ac2 0x168239cc6ad089a 0x19362d3855f0c9a) (w 0x2ef235dc0d50d75 0x11ea3c7c55b0b8e 0x1bc46c470f8e1e 0x137c29d479d80ea)))) (q (q (q (w 0xe9c54747b78862 0x1efe3df848891b3 0x2a2498c0431cc1 0xc1220cc0b10832) (w 0xb9c649427584ea 0xa844e581bb0416 0x26763308105145a 0x12b4263841b1cf1)) (q (w 0x11b6330846308da 0x290e20e84210951 0x298e35e806f1615 0x2a3e037804f022d) (w 0x2ade28184f10029 0x27be33083a713dd 0x24c427a84e90029 0x2e7627a8e1295a3))) (q (q (w 0x2ef610c82130691 0x36ea5eac55f1029 0x237e0dd88df053e 0x389a61bc3df0705) (w 0x14946454c6b8856 0x340614481de9917 0x3436108820f0565 0x1bc2626c1551899)) (q (w 0x366a689c2511712 0x1056263841507da 0x366a68ac4e91b35 0x1f92693c4490886) (w 0x93404e4d3f950a 0x359627e8d9a849b 0x392a6ddc66f13d5 0x5845d04e019b8a))))) (q (q (q (q (w 0x384e5278d729743 0x389e22084471b35 0x1542716c14f0ee5 0x38be50e8b611b22) (w 0x15442ab85251c4d 0x38e42928d649c73 0x35960b28a1d1c5e 0x1faa0e5c5cb0395)) (q (w 0x17e44524e2f9526 0x346c27186849c77 0x1cfc198832f1c7b 0x147439fc6690e06) (w 0x10bc50a4e3f8a46 0x14742918d1b116e 0x23cc4a38331065e 0x1fb43ef86691156))) (q (q (w 0x10be3f8882d0fd6 0x10bc726c0390fe5 0x28745ce8d14885f 0x359268ac4b31c72) (w 0x39126b2c6ad0966 0x8641ac8abb049e 0x1a2434282ed05a2 0x31ba71cc3230672)) (q (w 0x113417e877308f2 0x38e42698553084e 0x1fb445588a50a12 0x1f0c03f86690d5a) (w 0x1f0c03f89a09c73 0x39161cf83b89343 0x21ea72dc4791b8a 0x4544d08e5d8276)))) (q (q (q (w 0x13841e38e5b1386 0x1fc3f687df09b2 0xb3c5c949a18f86 0x172410c86331576) (w 0x180c4d086890d0a 0x59471c85f90c0a 0x1ab419c87ed0f22 0x10bc6b287e30cd2)) (q (w 0x26863f58e2f0fca 0x11041838b850c75 0x1fcc44388251c06 0x10bc30a86ad1342) (w 0x383a183c7910ac6 0x8b42038cf3065e 0x12ec45588a5113a 0x110471385f90c26))) (q (q (w 0x175c2ec863b0c66 0xbb434486870b92 0x19a429587ed0fbe 0x7f2217c7eb0fe6) (w 0x22ac2fc86330b92 0x1ab40b283590646 0x150c6398dee8c27 0x22922a1c4b31c4e)) (q (w 0x17242fc8685141a 0x19942a1863b0c72 0x184c3f184b31a2a 0x19a435687e9085e) (w 0x38bc3f280390fe6 0x3442217c7eb060e 0x1e443328333053e 0x10bc13b82831726))))))) (q (q (q (q (w 0xa0e71787e50f22 0xa0c3f881cb1c99 0x1fac3e183070fd2 0x28541078b448507) (w 0xfcc48443078b9e 0x10be0cd857f0b02 0x5ba2a1c0750779 0x19ac60146138756)) (q (w 0xe4c4ad89588c77 0x242621b861e904b 0x28fa4a8c60b12a1 0x19ea13aca1304ea) (w 0x2686174865f099e 0x50645581411149 0x283613b8a8d1709 0x197a2f8c5f11b35))) (q (q (w 0x30c06384ab0996 0x11b4066865e818f 0x31c24384890992 0x31e2af866108c6) (w 0x36f2066c66111b1 0x322c1408487183e 0x118c4f785f109d2 0x44063446d8cc2)) (q (w 0x1de42788c1e818f 0x118c3c880c70c26 0x39e4281848491b3 0x236623188d91b36) (w 0xe9c25385091d05 0x118c23687e711b2 0x2fb2236c7f10cc2 0x1f9c0a987f10a2e)))) (q (q (q (w 0x1de2236c46d0966 0x36740de8d07133a 0x1e442af846d0b4e 0x145c5f888a4894f) (w 0x31c03f84b30fce 0x221c2c08d9b06e2 0x1e4445881a30bc6 0x18542af86610ac6)) (q (w 0x1f0c23685a7019a 0x22da458c011094e 0x75458288d9962a 0x54c28b8bb71332) (w 0x31c03f84b30fce 0xdc473c817b0976 0x8342f2857d17f6 0x1e443f687df1162))) (w 0x11b42d380cd0abe 0x63c4a70f86 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(4,222108194734179),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(24,792726454290980997),(25,218259904036963),(28,16980385985),(29,71335072983970160288530573),(36,463926293533294599),(38,1026920227353051177),(44,74357498236005668575584393),(47,13825794191),(48,126457663250575),(49,80273342496881),(51,126457663250599),(52,609136323133350497794323972231),(57,29139809861637),(60,2751643665),(62,8855468572061812989969),(66,16980287575),(68,2150168177918171692144604718940204),(73,74357719596936201284042924),(79,1013429776952729733),(83,67076719501344),(93,7181475876),(96,7382507579),(99,69823915659921623767736372),(101,8188207151),(102,8892375605650516533455),(104,118207835963539),(127,56631157776391),(128,1787980734951604228),(129,1324119320187691014),(136,8117535783455444705301),(144,986386184996552851),(145,122608030015634),(146,9445872500154771898583),(149,1819512527936544812),(152,8117549280517546090629),(160,8389509143),(162,423372451980943379),(171,7584096273),(180,224307217989731),(181,213861857525859),(182,139104395829441),(183,972895731307823239),(184,118209446748295),(188,127558718431395),(191,463926289976598566),(194,55531914207237),(197,10773132750418941878276),(198,10773348923201055662084),(199,10773348927599370608644),(206,12148121733),(209,810742502202318980),(210,1026915284316102788),(211,1026919682631049348),(216,139104060448961),(217,1324114368627269638),(222,8560329705974398263431),(225,9445872508950931792053),(227,9076834016645147377832),(229,563012082741321769),(235,968354193227153521),(236,981902380739707084),(237,876630),(241,15053034108739421585474),(243,67077122302031),(245,508966138433511469),(247,959382182505652317),(248,22542538678277),(250,74357129229057795259891720),(251,68723839295520),(252,68726725271643),(254,59380540940373),(255,25389988159855548839403526),(258,77380144857966263972266129),(259,1335409),(260,563009333156831302),(261,102266259734690),(269,68916889132202542184530068),(271,626465669999504546960073957460),(276,139103723774005),(285,1463717712080592900),(286,860289795288826018),(289,135252078354582),(290,76472970819332340091977876),(294,131405465116806),(296,35737282355232),(298,4362461201),(301,626473226597592426628607377556),(303,35738154803217),(314,1153027618351874193),(316,8892168410377017901201),(320,74357239927539943622721671),(321,70126184053338429638115380),(327,968382232652865668),(331,40878446674046132131719805835955888275),(333,4612172462718186045493),(334,959366236768223379),(339,307041169819187842248950251586),(346,712769),(352,68727060881495),(353,12752044182),(357,135252682383510),(362,2150158270771006118239077111218180),(363,50583642480708),(365,68727060865116),(368,8117549265121833009292),(370,67627347927078),(372,1108009767241474203),(373,563017031214342189),(382,5369266217),(384,454917444138770437),(386,106115557081250),(387,62129320009773),(390,9445872508950931685538),(394,1842020080779714564),(395,9445872508950931841197),(409,106115691282594),(421,309521885859214903958502326316),(422,25389988159855549443276806),(423,77682560577616235778588834),(424,8187682863),(427,633901772789227628772026916884),(429,46732801286166),(431,80273342496835),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(447,68726255427661),(449,11953940565911115702276),(454,116561924366468),(455,125358017388676),(456,125358554259588),(465,6308945939),(466,12027736550504854511622),(468,454899299512557573),(470,117661570228358),(471,126457663250566),(480,1777731),(482,1567320846489067599),(483,15053020595190753755202),(485,923326993851793540),(487,88255311515560969450618884),(488,932334193106534532),(490,508967237274173517),(491,986377388634980484),(492,623991603715482568025936396421),(493,119860593524899),(501,1044961022799651021),(508,2147663877),(514,108312969494662),(517,4058707082415199346758),(519,135251876823103),(520,7584014415),(522,1004424226965717044),(524,7637744768020833730696),(535,76171182117838041390588037),(542,2535563672459985595237813312790574),(552,68723436593188),(553,32039854985043497655132164),(555,62126769537041),(560,37782953708079925550268453),(563,74357276793990548076806291),(566,72544072604082330758709300),(567,981902380739747991),(569,118210252152982),(577,64078455492399793659437109),(590,70126147164344535259332741),(595,69823915659921623767916596),(596,999917878962077846),(599,6510272582),(608,441403896880578610),(609,14757823148216879308818),(610,4612109407376003186714),(614,139103724535895),(616,1139528366354497600),(618,123314344747336099095494722),(627,2515281262251981731508037960171586),(631,77380587467210400468353174),(640,122602459422802),(650,53331683303456),(652,1002760449472315026431912878101),(653,745559),(663,262472607915924088123531010080),(672,55531041947701),(673,5369266181),(677,68727060684848),(682,139100905013300),(686,307042076661112988414421516332),(688,15436906723),(691,3726688205987186515988),(696,68009752068149049088393352),(698,43985028784149),(701,140754468642997),(721,68726255132717),(731,2251609936497483573855380341899308),(736,436895898468458528),(737,37480611406061045989883948),(738,68726724976693),(739,56631426015279),(745,490945691066671136),(746,980482667179540401472563265577),(749,13429734148748914294828),(750,13429788193594314162220),(751,307042076882518952194490089516),(756,8302007727800893153476),(759,8449626711987856973988),(760,4645228938148338070026940874915892),(761,1026939476591943827),(762,1135039063399170220),(763,1135037413527748780),(766,62129319985231),(771,13503521126143398363182),(776,131957436039342),(777,1040450275608535175),(791,1476534280),(797,2535605765746125606070615756259332),(806,72846304058976641062584484),(807,14161330326),(808,508950742452011053),(822,68726725025851),(828,131957436039345),(829,138555311210682),(832,55528558764037),(837,68726725247036),(838,563000534513369133),(859,1751936540138848260),(860,1130522268155428926),(861,14499438108649581494276),(862,1787965337157812228),(863,55528894357545),(864,1751958533056086060),(865,1823994134176776196),(866,1842008532686258180),(867,1010196854899879905402200621122),(868,55531042119757),(869,563009333827764284),(870,3252501),(872,3350805),(873,3318043),(875,3219749),(876,3252517),(878,3350821),(879,3186983),(881,3252519),(883,3350823),(884,1769972931565568044),(885,1787960941393371154),(886,1783483730447679532),(887,1801471740275482642),(888,1819512527466643500),(889,1842030525603495980),(892,18610368442077862137924355328336510980),(893,25389877416324768745963524),(894,3350833),(895,14352044320389790793794),(896,14499618272979467206722),(897,14794766178158820032578),(898,846776242526715989),(900,14647106646730057334788),(902,3350845),(903,454914145604108324),(905,3252549),(906,3318085),(908,122105677222671446914318380),(910,3252551),(911,3318087),(913,14942340130748496445506),(914,8389140533),(915,14610298737421724516418),(916,14757800630218742456338),(917,68726255394893),(918,68725181653069),(921,3318097),(922,9335137974922249576610),(923,4612140933121606918180),(924,8892344074404938391697),(927,20771479608896829021843539257555697727),(928,3318109),(930,463926291520200745),(931,80273342496875),(932,756685010740740136),(933,1026900988382969956),(934,954843394345042004),(936,864771401797632064),(938,2990429),(941,1134987379439861884),(944,1080944183911415920),(946,277332120402588641210264829996),(947,963850593599782998),(948,1035908187637710950),(949,1008886589873487968),(950,14647174208971610841094),(951,127006345101462),(956,810728206269186100),(960,32039928803546090067722260),(962,14647097636781151133702),(965,1139543212245655733),(967,463926291318824992),(969,15089828501748629823497),(971,123709488275637),(972,454892702778163205),(973,8302003224201265709204),(974,3800470679780835262473),(975,56627600588807),(977,140754468692149),(979,9224480048822248685746),(980,563017031214661709),(981,1153060606586691772),(982,4361203391989789400602839052197981),(983,2515298598550835422095482422829103),(985,121510263562405),(986,6912925715),(987,68725986926624),(988,1031448572636463213),(989,47831507533831),(991,8597155632980245651604),(996,454900949786730532),(1003,20771378196846996932004104412875571244),(1008,454900949786730537),(1015,47831507435527),(1019,2150098844208105591415719610859524),(1026,1026920230843105380),(1030,2150098844208105591415721020260358),(1032,53332153065504),(1034,1044962122311188646),(1036,1044962122311188649),(1038,62129319952471),(1039,127006345150630),(1040,62126769553425),(1041,15503507543),(1042,8412611612899153444905),(1044,8892393620597372223599),(1046,1080990366486618164),(1052,110621214004751794283593791),(1059,262463238002884740209226858500),(1065,123616465476733269268643844),(1070,9335137992514435580052),(1074,8389255239),(1078,37178380014216030353473580),(1080,7121289985949594263639),(1082,56631157776466),(1083,1139548160517644476),(1084,6375858196),(1085,8389378110),(1086,712789),(1087,563012082002993229),(1088,68725315878991),(1089,6308913214),(1090,105565196574772),(1091,8744567407048492089396),(1092,46733271146546),(1093,130299712036912),(1094,1071984270166614182),(1095,67077793439806),(1096,68725651497020),(1097,51682885394454),(1098,1130524467246309524),(1099,1071984270167023791),(1100,8389361724),(1101,14315123807345938309124),(1102,60480052568134),(1103,13540387581146570522690),(1104,68725584339004),(1105,9335137996365948010692),(1106,8389509214),(1107,33853686508386851798302724),(1108,19647000139804861551255560),(1109,8389509182),(1110,2271793298505211346592742542278665),(1111,9445872508950931742893),(1113,14647012043646870560774),(1114,9445872508951536042172),(1115,262470492037476332793191841836),(1116,1324083581899038729),(1117,117110606307475),(1118,9335137996365679403184),(1119,990910679707459732),(1120,55528894136325),(1121,8412526004923814805524),(1122,2150190453584585897409895756611588),(1123,62128917241921),(1124,62129319952446),(1125,1139529467276443796),(1126,12617949332),(1127,8560329705974331154566),(1128,1153060609002676412),(1129,1071984270166769830),(1130,1071984270166769833),(1131,16980025492),(1132,2150168177918171692144604249202732),(1133,104465350074518),(1134,139100368953408),(1135,8560329687830778683528),(1136,1153060607593250925),(1137,6308978750),(1138,77380587593335931865440464),(1139,6308741171),(1140,77380587521269540660576461),(1141,46733808001044),(1142,9445872500152691237012),(1143,118209446723734),(1144,68727060734029),(1145,563017031214809165),(1146,8389492796),(1147,15905824828),(1148,121508719468666),(1149,9076816018191838306482),(1150,4362256401),(1151,2271904730338006202848682145497134),(1152,4362469408),(1153,6510092336),(1154,14905446628855839596585),(1155,62126769381408),(1156,62129789829217),(1157,959382182504931349),(1158,8389378113),(1159,4501446957881608257557),(1160,262468980437398880948345708576),(1161,12148048020),(1162,9335097462319832735908),(1163,7674768860557446594696),(1164,990910129817288885),(1165,56630687973398),(1166,486444291267928132),(1167,16106971203),(1168,1108009767845683387),(1169,16980025491),(1170,1463706163987136516),(1171,77380144799411771899838671),(1172,16980025477),(1173,14966300737),(1174,8389492828),(1175,9335160511064878760114),(1176,990910679572848773),(1177,90713266470932),(1178,62871780468320326447669384),(1179,132506252222626),(1180,1026926273861558336),(1181,62128917282848),(1182,563017031214440493),(1183,5838733320),(1184,6778568709),(1185,5369282601),(1186,10133700616),(1187,68727060881502),(1188,2751774756),(1189,55531511914578),(1190,414377898519330836),(1191,91811972677640),(1192,5192920853160968421677524556570796),(1193,55531042029576),(1194,9445818464106941120593),(1195,6510313504),(1196,4698177577),(1197,1026919676791791668),(1198,36876370028337545041420332),(1199,8892402627796626964589),(1200,563017029805252677),(1201,8892402629997260054577),(1202,12617949348),(1203,9076816013242425368754),(1204,7600954872562059493510),(1205,12818792558),(1206,62128917102633),(1207,125906699329709),(1208,7584096323),(1209,4612194984565687418948),(1210,869298644079460514),(1211,74357793388417197140459718),(1212,12147916837),(1213,103915996954786),(1214,563000536661000252),(1215,55531042111558),(1216,135251071057971),(1217,2292162378722577750531410277908526),(1218,9194176532),(1219,382843355278901268),(1220,103366241173637),(1221,99517749108884),(1222,46732801359908),(1223,8707709976289488437393),(1224,62129185644621),(1225,794704),(1226,11275468809),(1227,9335097462319832473769),(1228,53331481591816),(1229,1044962118283829335),(1231,7859209291242790887558),(1232,9298267022916855414939),(1233,238713322789208069),(1234,436900845532217353),(1235,8117540287063796531208),(1236,9482765956958927716392),(1237,1153060608667197501),(1238,8560320698775009263749),(1239,2751725590),(1240,563017031214735452),(1241,29139205685253),(1242,117660629770304),(1243,88255274414892394825711620),(1244,7674638263316085088398),(1245,563000534983155732),(1246,563017030409134125),(1247,4362567712),(1248,8389402686),(1249,2751725588),(1250,66498779337643682792120370),(1251,55528894308390),(1252,1324114921604702248),(1253,1126035161941188755),(1254,1040437078246555688),(1255,999917878962200726),(1256,815220258809585749),(1257,14295523380),(1258,14905446628855973748768),(1259,463926292795170823),(1260,8188051521),(1261,127006345175209),(1262,62129655119889),(1263,6375989316),(1264,3221561382),(1265,16510533795),(1266,532540),(1267,972895731106496662),(1268,7583875089),(1269,67077793439838),(1270,8707894651364685815941),(1271,8523409190731657134287),(1272,20771337619641134942900394858547036164),(1273,9076811514592278274246),(1274,118761685827731),(1275,55531041751060),(1276,10847144905045612494854),(1277,54432134520854),(1278,14905203422929881440260),(1279,1548353),(1280,8412580035474758303764),(1281,135253286338695),(1282,14610330271414336610353),(1283,131957435981998),(1284,33551491928950896100589612),(1285,1080943082923106385),(1286,77380587593330981445443746),(1287,139102583783488),(1288,7584145475),(1290,62129655570480),(1291,77379554490089513994952849),(1292,67627549253702),(1293,414377900465856583),(1294,77380144799408473029337248),(1295,9445818456959042035872),(1296,9445746396066469306528),(1297,563017031214735420),(1298,9076870067985174544455),(1299,12818817118),(1300,563012082606833700),(1301,138552827412575),(1302,1085495069049110703),(1303,4612194981816908029993),(1304,70126147029208501911461908),(1305,76473450461726243993059496),(1306,1139543209829220512),(1307,127006345150639),(1308,127006345150599),(1309,34156065568772144451010596),(1310,139103254085719),(1311,9445602263832338890897),(1312,9076811516241478590614),(1313,1076479072627450006),(1314,103366240837765),(1315,9445872513900143747260),(1316,46732801130504),(1317,8412670159699879526452),(1318,8389320766),(1319,110016824881920224040419396),(1320,1139548159779283125),(1321,130298906689604),(1322,32039670540121858879045636),(1323,1153060606586691777),(1324,7583858705),(1325,77380587521266241387331744),(1326,8892371100950437871782),(1327,563012082741010452),(1328,9445818439364506828960),(1329,1787965338097434628),(1330,127005539614855),(1331,633901773564567414845756317716),(1332,77379554481079015601078406),(1333,1107991073597341844),(1334,1031423832416747653),(1335,135255970693295),(1336,9335183004320849477782),(1337,454910295165706260),(1338,68725584339012),(1339,127006345175190),(1340,68916446482411162749247630),(1341,5132024103121443089840328007811204),(1342,72846082459336082153635976),(1343,283753167957860360),(1344,68726255476821),(1345,4501446957881608413234),(1346,8389320769),(1347,64986330637898063820193927),(1348,1108013067185733795),(1349,9335065929974743187604),(1351,2617507847),(1352,1135032458745126981),(1353,843863),(1354,62125158727697),(1355,454896551270432809),(1356,139102583685172),(1357,1013431426019229760),(1358,121502545199136),(1359,7382745135),(1360,62128917282881),(1361,62128917086216),(1362,277330607474187983474303238160),(1363,6936790978778857381956),(1364,382843355748802580),(1365,83418980840613072718594052),(1366,10805321820),(1367,77380587534779238151790760),(1368,6510305342),(1369,7674638256168252833801),(1370,508942496182009901),(1371,121510330744965),(1372,7822234720708013883476),(1373,32038895677780574549164076),(1374,35737349513248),(1375,138553766846531),(1376,53332421550112),(1377,37480611392548597437677612),(1378,508942496047636512),(1379,990910679573217301),(1380,76170185763930494244798588),(1381,9445746396616225054880),(1382,50583642480660),(1383,2535581007851702181243768159764486),(1384,8302007727800624390277),(1385,5704515603),(1386,16912310332),(1387,53332421550148),(1388,9999482902),(1389,846776247694557221),(1390,91812442480648),(1391,77380587593326032837787810),(1392,68727060865084),(1393,25389877416323669033009156),(1394,108309143920676),(1395,307041169708493863709275947074),(1396,307041169782294350802996265026),(1397,62129320009766),(1398,1085495066498506915),(1399,127008962560169),(1400,3221561380),(1401,11073355817),(1402,9076798001593164415059),(1403,981897982156210240),(1404,77380587498748243787415740),(1405,7674638256168252801157),(1406,1139543212379906212),(1407,6510313552),(1408,55531042111529),(1409,508960089911697440),(1410,770107),(1411,794683),(1412,9298185950420471021628),(1413,2147549191),(1414,1787975785739788320),(1415,116561924366501),(1416,68916889244808477129744544),(1417,68725651243067),(1418,6308634671),(1419,52232507088949),(1420,794716),(1421,925793),(1422,307042983687519092713074475052),(1423,13355319304),(1424,307042983687532610109160570929),(1425,6510116881),(1426,1139548160517742780),(1427,277330607695589446404865884176),(1428,486444287844851717),(1429,2271892347914856037619194541916176),(1430,106115020128404),(1431,14966300734),(1432,548905),(1433,9999556640),(1434,1139543212715376833),(1435,32038858743756181790359570),(1436,90716957876292),(1437,1135025313731870844),(1438,6510329948),(1439,56631425687559),(1440,56631627227183),(1441,46731995906053),(1442,59380540940324),(1443,9335115471767988977758),(1444,59380540940356),(1445,1126035161202991267),(1446,139101174407332),(1447,454917444944371744),(1448,307042983687532610109160570924),(1449,55531578957860),(1450,20605184100368234123130393486312914948),(1451,876638),(1452,6308765755),(1453,56631627014151),(1454,990910129817288852),(1455,16107004001),(1456,9445818456959444689056),(1457,6107619350),(1458,9445746397716005126289),(1459,7382483003),(1460,88859811093664354722414601),(1461,62127776063527),(1462,2271899778577775274351287710793772),(1463,2271899778577775274351287710793789),(1464,981902380337037398),(1465,14295769269),(1466,9335115471767049961634),(1467,1153027620096835759),(1468,74357719596934553157623974),(1469,8412201745201760739369),(1470,125357211287639),(1471,62128715882575),(1472,8265114240752985677974),(1473,1139534415213011140),(1475,1108013067185864867),(1476,14942340134597927993410),(1477,14610298741271156064322),(1478,9261310487124506099878),(1479,52231030439944),(1480,563003286044188704),(1482,6510329873),(1483,1824004582758588422),(1484,1153027620096835729),(1485,999917328870326343),(1486,77380144799408472895103136),(1487,6107619398),(1488,1153054008711544977),(1489,35736879530001),(1490,454892702644117512),(1491,68726725288027),(1492,139099160354837),(1493,68727060881470),(1494,2150175605558518084890695901233196),(1495,8117490733720645304465),(1496,959366238379032738),(1497,15053002578593220976646),(1498,436893149622231072),(1499,53331616104480),(1500,15089670863666976956420),(1501,959356339216719933),(1502,59927746158624),(1503,68726255534157),(1504,14646949005897947717636),(1505,130307430326404),(1506,563003285440069692),(1507,12027736550504988786756),(1508,463924644199129120),(1509,56631426162767),(1510,7084310912915574169664),(1511,13355319364),(1512,802222928558244474498673328177),(1513,655427),(1514,1044962122512515238),(1515,6912958551),(1516,307046308233595102631970586668),(1517,55531511914501),(1518,563017030878896181),(1519,14966907031),(1520,11140587543),(1521,563012083211083824),(1522,1842008535035191302),(1523,9445872513900143747292),(1524,815220258809544789),(1525,609136020865042665328319053961),(1526,62128917299232),(1527,609136020532996765652402487430),(1529,9335178527112722612397),(1530,463922444504711231),(1531,68726389743703),(1532,8892375604550803300525),(1534,9076770979996407218326),(1535,815243901531111464),(1536,2150158270771006118243477641109550),(1537,262471701406067351385574752260),(1538,10810269458237556883522),(1539,508942494772543496),(1540,4501505510174121058354),(1541,1013428677710069956),(1542,2515281263158676100723159224303636),(1543,9445872506202488479932),(1544,125906229543045),(1545,74357793388417197140197542),(1546,486444290798026772),(1547,52232909922324),(1548,16040583293),(1549,8389156914),(1550,5704802357),(1551,990910679573217413),(1552,9335133486711153532949),(1553,548872),(1554,117107988676675),(1555,170161456337575601869779096912309474443270),(1556,7248584771),(1557,8302034753247350751377),(1558,9335137992517187502225),(1559,6510272579),(1560,68727060881428),(1561,563017029805056045),(1562,4362469393),(1563,11953940565911451246596),(1564,1139543212715319489),(1565,8523368657784919343254),(1566,1031441424804364421),(1567,9076811516241478590662),(1568,7382720599),(1569,869299194305052817),(1570,76171588009256407979933851),(1571,901207),(1572,9076770979996205965462),(1573,972894631594926228),(1574,35738288988177),(1575,62129789599789),(1576,8892344075504718577857),(1577,9076798002144061571207),(1578,72846340682231216505757705),(1579,9335137996365948010660),(1580,70126147164364328817426564),(1581,1139543212782297220),(1582,2147663889),(1583,262472003526792244406432153644),(1584,1139548160517701825),(1585,66498963782546636447826065),(1586,1013428677710069908),(1587,72846082666534655126773920),(1588,7181492294),(1589,307043285808320561773151920194),(1590,6241755206),(1591,52231030341649),(1592,1135039063399170237),(1594,508967236401635369),(1595,77380587354569826074599492),(1596,7674768869354546274440),(1597,8892253978219376681096),(1598,46733271195701),(1599,9335065932723052347456),(1600,262470492295739762522475274272),(1601,269902968640626434002379194434),(1602,129757943210147),(1603,128108541542441),(1604,1107983376009314367),(1605,9076811514592278274198),(1606,712771),(1607,13429734148748914294845),(1608,9335137994716412084412),(1609,968378385436033174),(1610,91816133935174),(1611,4501446951832146714645),(1612,13429734148748914237484),(1613,9445872499604612448308),(1614,1085494517078237334),(1615,549493036112388155),(1616,32040297616812779986280454),(1617,76473782525632611971645460),(1618,4362256392),(1619,56630687858729),(1620,5839003689),(1621,55531914567716),(1622,463918595811434566),(1623,53332622811168),(1624,59928753053766),(1625,2150158273189152981948456065581074),(1626,8560320698774942154901),(1627,68726859505751),(1628,7859069662060277170216),(1629,56631426146372),(1630,4612176961917619044372),(1631,131956831281231),(1632,53330676531260),(1633,6510092348),(1634,262463237744553761983627837444),(1635,454899300049461268),(1636,1153060609606721729),(1637,1130524467044843668),(1638,1139534415213011092),(1639,76473819383094722090934476),(1640,1071984270166507670),(1641,53332488675393),(1642,1080990919531421865),(1643,1013428127954256020),(1644,1134986279256858705),(1645,125357547167876),(1646,1319590975911280644),(1647,32038674249289998237229062),(1648,62129789739056),(1649,60479649800254),(1650,1008926177124515936),(1651,262470492037476332790507159556),(1652,53332153065540),(1653,122060287959187),(1654,454892702778335252),(1655,1044931881915957381),(1656,12886081569),(1657,262472305979671137239970709570),(1658,67077793480783),(1659,906208985126926689974234890300),(1660,32039855016569794759639046),(1661,82470956228702),(1662,712786),(1663,9076843046387410583687),(1664,8892375584755768672420),(1665,454899299512557576),(1666,130857387729065),(1667,8560329707623531487365),(1668,9076870067985174806567),(1669,16845553758),(1670,29140346839060),(1671,8389509217),(1673,17614238573113269018064480211472556064),(1675,1107991623152009366),(1676,26391030702085),(1677,309519165997544756919495245870),(1678,18611342114118500549486965647818752008),(1679,7181320242),(1680,252559716803036370987714134020),(1681,532528),(1682,92368640671764),(1683,8302016732799110881332),(1684,117661972725812),(1685,123158187999319),(1686,1013427028241186964),(1687,9445746397715535364256),(1688,7342619381939397869702),(1689,9335083949870273822884),(1690,1139534415213011077),(1691,999917878961815702),(1692,490917101146767368),(1693,10133700628),(1694,3394583752918373408805),(1695,963869284692926516),(1696,10773132750418941878293),(1697,55531914371117),(1698,56631157776446),(1699,2150190453584401461496005454520324),(1700,8389509185),(1701,53330676531248),(1702,1319612968828518444),(1703,262460819671553603842240454660),(1704,68726725238869),(1705,7674566190327676338309),(1706,62128782958640),(1707,954843394345042007),(1708,68725986828341),(1709,1139490979067232343),(1710,2535576054278599099717986134999084),(1711,1157564208629153856),(1712,62128715710511),(1713,16980295843),(1715,2150158270771006118244577354039340),(1716,46733808074805),(1717,7382745153),(1718,1153060609606770876),(1719,279807395833728110513388732462),(1720,62129655357488),(1721,55531042127892),(1722,6308732987),(1723,262474119626695511910847709250),(1724,1035907085978312785),(1725,119688268305299409180672066),(1726,1139536064882180192),(1727,1139532214645293120),(1728,1783483730917580844),(1729,1139543212245614785),(1730,9482765963555997745204),(1731,1139543212245418147),(1732,1085497268072390852),(1733,77380587593326033643094178),(1734,76471790025011701868167220),(1735,8892344059559182352544),(1736,8302030241950336450612),(1737,508966136890007593),(1738,8388993063),(1739,515045322516465976012119834758),(1740,1035947774888738918),(1741,981897982156111924),(1743,1085493419445690537),(1744,981897982156013608),(1745,9445602263832808669344),(1746,67623992074276),(1747,14905446628856040955950),(1748,563000534983155748),(1749,56631627382820),(1750,139101174407331),(1751,14315123785353289572356),(1752,8449500604049652498496),(1753,125906699329705),(1754,2150170653798176453410861072367660),(1755,980486293956976729561779175490),(1756,127005741097110),(1757,62129319952475),(1759,1008905832266432608),(1760,14647178704324095262724),(1761,596741507091464576815783280772),(1762,1842018981268070406),(1763,67077793103919),(1764,51132458631176),(1765,8855468578662641426484),(1766,490925348289396781),(1767,14905532223640260059189),(1768,76473450434700800018735264),(1769,1157557610485874752),(1770,67074571862063),(1771,62129655119919),(1772,255044061170305523542269575212),(1773,50583239565331),(1774,876631),(1775,1153045212618367138),(1776,139104060399804),(1777,135252078149780),(1778,32947139582506186584784942),(1779,274855635860936928313903366196),(1780,1107983376009109591),(1781,74357830281905344559308966),(1782,783720904035360915),(1783,74357424422003927749927046),(1784,9335178533710396661980),(1785,9335137994716478775460),(1786,126457864577158),(1787,1130531065322324030),(1788,67077793480751),(1789,123709890871443),(1790,55531041890345),(1791,842272648067317908),(1792,15089819494550985646086),(1793,9335065932723052249140),(1794,62129655259183),(1795,1044962114592628775),(1796,3136216737647807332357),(1797,9076694398458353827972),(1798,7121298993149788831904),(1799,2535563671855448907461402672087084),(1800,277331515939669825596911108140),(1801,901257829432690476438627319828),(1802,4362256404),(1803,851249057237966949),(1804,77379554476576516559511712),(1805,1080990919531241622),(1806,722987208486467894123423760388),(1807,62129319952449),(1808,37480611406062145702838309),(1809,9445602263833278513314),(1810,633898146602645627224366383278),(1812,563012082606972988),(1813,14429741079),(1814,98965710602273),(1815,126455917502516),(1816,53329065574417),(1817,279806489176112752157872160774),(1818,626473529050466816413817733282),(1819,9335183018066892357672),(1821,16040042590),(1822,3880499826000807981575817840424163371890720814),(1823,2535581006945413721473508165828671),(1824,116005389713495),(1825,122105677222655503794348064),(1826,56629412298759),(1827,26391030841351),(1828,2147647505),(1829,4362240017),(1831,508967235126427693),(1832,238718270792957957),(1833,304565289076457720656460890156),(1834,70126220694607953212260484),(1835,1153060608063275196),(1836,2150185501824687082370019671310342),(1838,68723637755927),(1839,139102718173331),(1842,139103053307988),(1843,633901773564526867605301248160),(1844,16510115990),(1847,12684107808),(1849,14905478176593689354272),(1850,88859811116179601865359365),(1851,8117526762517664243845),(1852,1031444175731146949),(1853,62127776047141),(1854,277330607695589446404731625488),(1856,125358352932996),(1858,32989308690452),(1859,1040422779696635926),(1862,74357461319966529617059902),(1863,7859123705255805616180),(1864,292763115857379348),(1865,5192923329041194539364670300881056),(1866,1040422783521898583),(1867,9445872508951670259879),(1870,6308945987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2690538 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68c269803f0915 0x1fcc2e485e5125a 0x158c6c68d890b02 0x169c30a855f0b0e) (w 0xeac0e28a5c807f 0x118c01f838b0ef2 0xfe23684a7018e 0x3312063c791051d)) (q (w 0x74c0f8820f162a 0x31c254446d83a2 0x1fc1b883b90726 0x936211824c818f) (w 0x108e03a806f0d79 0x1f9c269842715fd 0x22c64a284a8894f 0x53c458893f0fc9))) (q (q (w 0x104c221877300f6 0x36442538545082a 0x1a5a1f6c3ed094e 0x35aa209c6990c4e) (w 0x1aa450644158a2e 0x15163648afe894f 0x332313cb591bb1 0x20e435140cd8b4e)) (q (w 0x1a7c20483b69073 0x45a458c5130852 0x14d249fc0510a66 0x22924cec5130852) (w 0x226416886851bce 0x2bea506c66910f6 0x16a40de4a138106 0x295423d41bd8abe)))) (q (q (q (w 0xeac61d4a8d81ba 0x2e160af8a0c95f7 0x8445828ab111b1 0x54c19683471982) (w 0x2d5408c48d98a2e 0x221c2b5837d076a 0x17e435486370b92 0x1a8c35287f30c7a)) (q (w 0x109c3f687df10f6 0x30241d248878fe2 0x139c1dc8669114a 0x1ca437786c5005a) (w 0x46408b8dc5016a 0x1c9c38e8703078e 0x1f0c0dc8dc28ddf 0x834377806b00fe))) (q (q (w 0x1f7c4438331116e 0x11400787f10fda 0x1aa4733400f960a 0x1fcc19181610e53) (w 0x1e4400784d71562 0xa34269851702a6 0x1fb421488d90fba 0x14dc21b87f10fbe)) (q (w 0x2e543b98153195e 0x3e24789930a2e 0x199415081050591 0xc40b080b0910f) (w 0xc644387790106 0x81614686ad0409 0x1f725aac50d116d 0x13dc34b4b93865a))))) (q (q (q (q (w 0x2fee0768e8e97e3 0x2cf626985091679 0x1f9c29384f51b35 0x15ca263c4c7167a) (w 0x131c2434b3d842a 0x14143f944c788c6 0x18d42fc8d0e9877 0x31ce3f3828b0b5a)) (q (w 0x174428582311acd 0x20b44a38ce11756 0x172410c8c730fe2 0x1dcc61d8899125a) (w 0x31c591899d0f86 0x1f7c01f838b0fd6 0xfb426983710fda 0x344c29b403f8fce))) (q (q (w 0x1f743e182cf02be 0xa14146828b0416 0x2ab453c80b1047e 0xe3c3b98037007a) (w 0x1e443f687df1646 0x1fc410c85d706e2 0x19a444c89b1125a 0xfb401f8c3b0fd2)) (q (w 0x22fc26387e709a6 0x12342698b18806f 0x1a8201bc7e7006e 0x13e401b403f8b8e) (w 0x118c6258463090e 0x31e5c28536806f 0x2c921f6c4631701 0x5444df82ed0d72)))) (q (q (q (w 0xfcc0d887dd065a 0x153a0d8c3ed1706 0x1dcc69381631256 0x1fcc28180d31c96) (w 0xdc1e683ed0362 0x1424633882c87e7 0x2e72263c87b1156 0x12f439f46b98d5a)) (q (w 0x1fc44a389b10bfa 0x1f740b284c70d72 0x11c43f687df07e6 0x156c295850307ba) (w 0x19a43f48afb0fd6 0xfb42f881b10fe6 0x2fec1e684630792 0x349c48b41b1806e))) (q (q (w 0x44c0a6814f0ee6 0x34c5fd805700ba 0xdc0d880f5079a 0x1f9c0a9811280af) (w 0x34c0d880f500ae 0x3c5fd4057806e 0x149c6cd405d806e 0x2f3c25441b18a4a)) (q (w 0x314a1e6c11301ea 0x1f9c0d88bfb0cca 0x118c01b805700ba 0x12cc4c987e6806f) (w 0x58449a4057806e 0x12c401881bb00ce 0x3d403582870cca 0x44c08c87dd0f86)))))) (q (q (q (q (q (w 0x54c00788d91386 0x10c421c84290ee6 0x1fb43ef8057084e 0xdc25987e708c6) (w 0x1de40b08a128063 0x1f0c3ee828b020a 0x10a43f888d90ee6 0x32bc5ca89af084e)) (q (w 0x54c007899317da 0x3d43f687df0a2e 0x176108834680af 0x1f9a033c15d18b9) (w 0x15e01b84b300ae 0x1de421380951aa5 0x145c00789930286 0x2b8c05b80b300d6))) (q (q (w 0x45c03784710fbe 0x19c3b9815307f2 0xc401b84b30fce 0x145c1968144816f) (w 0x2b8c05b81610fba 0x1bc1fc84710fbe 0x19c3b98153022e 0xdc25987e70062)) (q (w 0xd345cd83b880cf 0x19c086810b01f6 0x11c43ef803100ae 0x21ec273403188c6) (w 0x1fb43ef83231562 0x45c07d86ee80af 0x11b40d484ee80cf 0x270c4d780fb016a)))) (q (q (q (w 0x362c46d87c300fe 0x134c58287910d52 0x1fb446c87dd00ae 0x10a45f687f10fbe) (w 0x264c58c8153195e 0x22c3bc405788e2 0x1ac21180b10166 0x135c393806702c2)) (q (w 0x2c6458280570fe6 0x23643ee828d084e 0x1fb465789930852 0x1fc45ca87730fbe) (w 0x123c007815317da 0x1f9c01885090942 0x2d72007c0370966 0x10a428a40318716))) (q (q (w 0x15e1258610806f 0x156c5a080491989 0x157c2d4899680cf 0x1fa42e588c2816f) (w 0xde42e58c148287 0xd3606d86ba828b 0x8f21c5c3ff1959 0xb3210ec2df043a)) (q (w 0x6ec44688d317be 0x16d211ec6630b56 0x6a446985a50abe 0xee430d839303a6) (w 0xfb603f81c905fa 0xfce4528bd90d3d 0x31d40e985f91a11 0xec1fd446d84ca))))) (q (q (q (q (w 0x131e4ca81148077 0x13be496820919e5 0x17c607b80fb108d 0xd141a4811704b2) (w 0x3ec35e45fd82a2 0xc9436046bb81ee 0x21f442546ef8652 0x92c166473f907a)) (q (w 0x198c0e08897108f 0xa6416f82b8917f 0xb7c0678a7685bf 0x4141d640c98192) (w 0x23340618a76819f 0x32432f82e305ce 0x32614c855f0cc6 0x15fc11380e50579))) (q (q (w 0x157c0e0820b033e 0xb7e064801d0532 0xb7c14c80c30591 0x89c15e48c38cc6) (w 0x22fa113c19f0afe 0x230c113820b019e 0xb7c40a859f083a 0x198c00b801d0192)) (q (w 0x29b2064c2990abe 0x2022067c1a1196a 0x21f441842df856a 0x67c65a82269187) (w 0x2052113c2990abe 0x157c33181c51406 0x21f43b348d98532 0x32446c874d11b7)))) (q (q (q (w 0x33e14c855f019e 0x23662c089ad06d1 0x157c51682991761 0x245e33180cf170e) (w 0x7141b581a111b1 0x3242af859f0b3a 0x24ae33180cf170e 0x68449ac0630ec1)) (q (w 0x22fc503499791b2 0x265c0e2881500ca 0x2e1c06482990abe 0x245c4958663019e) (w 0x29740d48948819f 0x6640d0874906d6 0x32446c899702f6 0x1d2245fc55f019e))) (q (q (w 0xe4c1b8895903be 0x2a242c0859f0c52 0x5d410387bd190a 0x32445f801302e6) (w 0x33fa314c6630abe 0x17d245fc6630756 0x15fc00a830b0c12 0x1042028389057a)) (q (w 0x1d22020c55f06d2 0x16040bd81a11292 0x89c10588fb0082 0x167454481a90382) (w 0xa6433185a115de 0x33c45f86290192 0x1a442fa40418abe 0x82c32f81c11bd6))))))) (q (q (q (q (q (q (w 0xaf400a88fb08d2 0x16042bf8cb50712 0x198c113836b0342 0x22fc31480c90532) (w 0x33c02083a70abe 0x5cc0bc8c588083 0x22fc31480410026 0x1ef2020c55f019e)) (q (w 0x11a449740c9840e 0x541c48d32819f 0x304470542078342 0x3243318299110e) (w 0x89e02085990b4e 0x198c50181090591 0x235c33d41098532 0x34c22fac2e70713))) (q (q (w 0x11bc32f85f50186 0x280c16483ad07a6 0x166414c855f103e 0x198c02085a70192) (w 0x2bc43e64227844e 0x54408c43d390fa 0x1f322fac07f08df 0x32a43ec462992b2)) (q (w 0x1042d385a90cf7 0x207c19a89748d23 0x42614c81091176 0x4244248691100d) (w 0x169c0648599044e 0x29343ed46918082 0xc8c042834304ca 0x89c2d48299058a)))) (q (q (q (w 0x1a4402085990cc6 0x34b425b47bd85da 0x115415e87bf0af2 0x3d40328499133e) (w 0x89c3de83930532 0xb2402085a70192 0x10433185990532 0xc0278aaa8933)) (q (w 0x1b4431082370366 0x1c4438b85c90dbe 0x5ec0178c370b06 0xdc44f08af11286) (w 0x1f34314826500fe 0x157c2c385630932 0x11c41c985a90546 0xe3488041044e))) (q (q (w 0xe0c000802f13f1 0x1c0437f86e10e22 0x10cc215851b0707 0x1fec03f89591286) (w 0xc3fa88030f8a 0x161c2b181090d22 0x3242cc83930b52 0x89c23880410b4e)) (q (w 0x13241fb80148007 0x122a084c03113da 0xa7414b83850a06 0x197c084836b020a) (w 0xeac1d38463133e 0x157c33182270006 0x1042d380c90532 0x119c26783888007))))) (q (q (q (q (w 0x118c32f8105053a 0x426331855f0532 0x31c20ebc1d70ec1 0x27b415e868f07ee) (w 0x15a113c0310342 0x12c42d28c930842 0xa5e3318107038a 0x422113c0f1044d)) (q (w 0xa5c11381d701d2 0x157c33184630cbe 0xc02085a70532 0x67c18e82bc8213) (w 0x24c0e0884683af 0x32414c86630416 0x89e00180410b4e 0x25d4049ca6f0125))) (q (q (w 0x198c466898b0606 0x1042d380c90532 0x24c10542978006 0x262c1c4c2e3053b) (w 0x169c06482991176 0x272c07480030082 0xae2233c55f0cc6 0x198c32f898b0712)) (q (w 0x169c06482990abe 0x82a1c4c0030082 0x198c14e449994de 0x1042d380c90532) (w 0x19ec424429d8006 0x133e0bd8dfe8993 0x1f32314c26515e1 0x1324314867b856a)))) (q (q (q (w 0x169c2d48299099e 0x132614e81090082 0x33c43fe8a9b18c5 0x1fc08b814d02a6) (w 0x13243fd87c501fa 0x119c08480410b52 0xe261e4838908ca 0x11963e68c071091)) (q (w 0x17ba101c2030c21 0x99431044c9833e 0x132414b8388899f 0x12621c4c55f070a) (w 0xf2c0e285a50406 0xa64331838901e2 0xc02085a70192 0xe1426483c908ce))) (q (q (w 0x25d44b742038abe 0x22ac40443898666 0x126619185f9141e 0x1e2442b81631a5d) (w 0x1ac4425882119c6 0x11922f7c8ab10e6 0x1fc3d786e30366 0x1f3440788490baa)) (q (w 0x16fc33785ef010a 0x105c45580c10d42 0x126402b83fd0842 0x158c191824b0712) (w 0x169c06485a90b0e 0x7142d285f9008a 0x424001855f0cc6 0x71414c82c50082)))))) (q (q (q (q (q (w 0xc2c14e41098cc6 0x27b41ec82bd0bda 0x42449a80f10342 0x169c14c855f0406) (w 0xe22084c4670082 0x32414c8a3914de 0x7142d280410b4e 0x6ce001855f0cc6)) (q (w 0x198c53b82430711 0x80e02085a70192 0xc0c4ba830f0125 0x80c06189351312) (w 0xa6433182970366 0xc02085a70192 0x30e07589348127 0x16a43ec80d30be9))) (q (q (w 0x24c02085a7100e 0x80e0838a648367 0xa640d98a6d126a 0x21f442480410b4e) (w 0x1042d381091076 0x39462280d08367 0x11ac32f84b10996 0x21f442481b3020a)) (q (w 0xa642af86631076 0x42400180410b4e 0x11ac4d080d08367 0xb34125897a81a3) (w 0x5ec0d482bd0b4a 0x198c06883d313c2 0x3292121c2650532 0x90c07a824b80fe)))) (q (q (q (w 0x169c06485a90abe 0x90e0d980030082 0x5ec49a810707a5 0x99414c82bb14da) (w 0x1042d481b30b4e 0x15c16642978486 0x6a4034829d8b4a 0x7540e7893500d6)) (q (w 0x157c331817b0342 0xc02085a70532 0xc2418d822680d3 0xa5c03482bd039f) (w 0x6cc13282990486 0x157c33180d080d3 0x306416640d18532 0xa5e0e282438b4a))) (q (q (w 0x73c15e81a1126a 0x169c14c855f0cc6 0x1f3406887db0006 0xc0e020887d0b52) (w 0x108c1a48a050689 0xaf408b8ad305da 0x41c49a81a102a2 0x1f34068830301ea)) (q (w 0x21f40ed80690f8e 0x16a40d985a70532 0x92c3e540698082 0x3d402085a90212) (w 0x24c331806914d6 0x27840d4824280d3 0x92e1328663107a 0x2b3c2ae8c170d49))))) (q (q (q (q (w 0xc8c3108343042e 0x10cc2d282cd0bf2 0x11b402781a90856 0x1fc08a89e115e2) (w 0x2cc413282990cc6 0x92e14c824b01a6 0x92c3ed829717fd 0xa642af86630ac6)) (q (w 0x16a40d981090006 0x3852125c0690082 0x34c125829781ea 0x34c536406980d2) (w 0x41c49a807f022a 0x169c14c80f5020a 0x21f43fd85a90f8a 0x24c02081090ff2))) (q (q (w 0x1141678e328497 0x6840cf8935044e 0x1042d3858702f6 0x200c14c80d1057a) (w 0x4243fc887d0ff6 0x16a43e281cf00fe 0x24c0d9824b0082 0x198c12140d180d2)) (q (w 0x39406141b38532 0x3440d981c50187 0x202400185a70abe 0x1a412580930082) (w 0xc7c06182bc80d3 0x41c068c9350342 0x1a402085a70532 0x2bc418f8ada8343)))) (q (q (q (w 0x34c43e884904ca 0x73e654882e8367 0x90e14c82970366 0x92e3e5887d0f99) (w 0x684121ca0f0486 0x42402085a90b4e 0x90a0d0c0690126 0x16a42d381a1020a)) (q (w 0x1a404981090082 0x73c0d985f48343 0x6ce1258a0f0532 0x7c18e87ab0991) (w 0x19dc29f8527044e 0x27d432f84b10972 0x6840d980cf08d6 0x16a400181090126))) (q (q (w 0xa6403480410b4e 0xa720e7c6630abe 0x33c1038935038a 0x42404981a10366) (w 0x1042d385a90006 0x198c2af829900d2 0x133c3fc40cf839e 0x1a843378c0d1076)) (q (w 0x1a542a38698840f 0x5441da8118844f 0x1f643e2847f0c3e 0xaf406982070f96) (w 0xc8c11385c90aee 0x17e42cb82cd063e 0x123c0ed867d0532 0x115432a852b07fa)))))))) (q (q (q (q (q (q (q (w 0x12a41e086630962 0x6840d980cf0a4e 0x169c084809300d2 0x81e02085a90006) (w 0x3462d281c501a1 0x1042d38003040e 0x198c2af829900d2 0x290c0684207839e)) (q (w 0x6cc06782070972 0xc08480930342 0x1a402085a70b52 0x73c331855f0532) (w 0x10673c857c8007 0x1312034c3791239 0x23fa049c45909b2 0x8cc30c840d097a))) (q (q (w 0x2b541a186a30d42 0x19a45ee83e90cfa 0x3682067c2f71132 0x3792068c4e909ea) (w 0x1ecc57e410985a2 0x227a0d0c5e11b12 0x22643438cf707d2 0x19a434484bd0cd2)) (q (w 0x6ce455887b081a 0x2d920e7cbbb1981 0x135c5d64207889a 0x90e65785370a72) (w 0x1adc5cb845b1ae5 0x1bc03a86d50db6 0x4144b489f4852f 0x385c1a9429d82e2)))) (q (q (q (w 0x341414381670fd2 0x1fc03d87c30ee6 0xee43b68d7a8607 0x24c68d8cf90d0a) (w 0x45c07b80fb027e 0xc8c19687dd0606 0x17e42ff8601105a 0x19a4452887b128e)) (q (w 0x21f430a87df0fda 0x2e4c01c87f3160a 0x35ec43f413f8d3a 0xe9438d871d0e02) (w 0x1f7c3f6851d1616 0x21ec2fd85ff10fa 0x1f0c23c89c28607 0x1fa430b8d050d0a))) (q (q (w 0xc0c4a983b90776 0x185441685f90cd2 0x1f0c682895a8607 0xd1c30d8265077a) (w 0xc0c3f980390fba 0x4fc30a882d0bf2 0xfb42c687ea827f 0xd1a181c6150bf2)) (q (w 0x1fb40a88b0d1b02 0x5ec3dc43098fbe 0x327c1a1430b8fd2 0x1b0422c83270ce6) (w 0x63c36a816b0dfe 0x17f20b5c7df0fda 0x188411b816b042a 0x1fb43f5855f0616))))) (q (q (q (q (w 0x99457889e10fbe 0xdcc1b889530fd2 0xeec21583b906f6 0x222c2c2416b80fe) (w 0xdc40b585870b66 0x18544a983b90fd2 0x2bc40bd807f0392 0x1984181416b84ca)) (q (w 0x18942c683b10fd6 0x116423f43038c42 0x1c6c39087011b8a 0xc0c10b83088617) (w 0x9944f08af102d6 0x12020b5c4711a52 0x95c6a74303951a 0x173c0158d2304ca))) (q (q (w 0x19c42b58cab1ae6 0xde43f6863d0c7e 0x2892184c00f0fc6 0x15ac4bf81bb0ab2) (w 0x99430c861b0f86 0x20b469185f906f2 0x1f8c30a83090d42 0x1fcc54c8665001e)) (q (w 0x177c30f4309865a 0x11ea18dc3bf0856 0x22dc1b9843307aa 0x95c3e18dcb0636) (w 0x19bc691826504c2 0x1fb431f86710cd2 0x3c3f186150fbe 0x84c343431b8fd2)))) (q (q (q (w 0x32c21a1c2f90686 0xec6636892d07c6 0x21ec1e9c2391149 0x3266c380c887ab) (w 0x30b21ecc5a91a0d 0x36b439a441789fe 0xa0623482808843 0xe22233c4630f35)) (q (w 0x1aa46c54389866a 0x87e221821e88db 0x42224cc5b90bbd 0x16ec3b241098b72) (w 0x13263258e34898b 0x1c3a265c6a71d25 0x3a7408044cf86f2 0xf861f084e68203))) (q (q (w 0xd5a273c07f0f39 0x2ec51d435781be 0x1f60e4807c8a7f 0x2c4055823f0139) (w 0x48615081208157 0x97a11fc4ed18a1 0x5449a425f85f2 0x347c6bb86488a8f)) (q (w 0x24b461985da8aef 0x16ce10888f48b2f 0x1bfc39d86691c79 0x177e26e86888b7f) (w 0x17be33584bd0d11 0x4ca2e0c4310b81 0xb122fec4ff063e 0x5c04342c58666)))))) (q (q (q (q (q (w 0x26d43fc40118022 0x21e3538c0e802f 0x20d2308c4491b31 0x87a314c87d010a) (w 0x58c27f85571442 0x93c55981188ce7 0x87c0488d2302a2 0x121c06981631b32)) (q (w 0x200441a84ff08c6 0x18a442186730d56 0x109c0a883cc843f 0x200410f85250a9e) (w 0xdc406986730d56 0x20d42318b83090e 0x13fc0b186291086 0xf362218610843f))) (q (q (w 0x21641b885eb07f5 0x32fc153894b08f6 0x1a8c35288830cde 0xf7433e88631036) (w 0x187a1fdc091065a 0x95c13080c10932 0x10ac6aa8cbf06f2 0x17f43f5461193be)) (q (w 0x1e022fec0d301be 0x184460b82a702a2 0x218c40d886707f6 0xf7427f867d0a56) (w 0xfee0b180910bfa 0xfec35389ff11a1 0x17f601c880087f7 0x108c37643fb87f6)))) (q (q (q (w 0x184606f82ef0232 0xa6446681710185 0xbb43e986110fd6 0x2b4c132825704c2) (w 0x206c0a88d2313ca 0x219c43e884310c6 0x154c35588010c23 0xfec6cc8527082e)) (q (w 0x210c0b184ff079a 0x18442fe43cd90fa 0x210c1e68525082e 0x149c2a743cd90fa) (w 0x12cc10f83fb8886 0xf3441a816309fe 0x87c0428842843f 0x210a10fc3cd106a))) (q (q (w 0x9a469143cd8c52 0x19ce43388010c53 0x1e0c52d88d102ca 0x5544df468f843e) (w 0x1a3c17683191002 0x19ca347c21f0f06 0x2b2c2a681650882 0x4943478d990a4e)) (q (w 0xf3410f878309fe 0x1a9c31488668ce7 0x1e0c33986ab1002 0xbb422b4629843e) (w 0xfbc223869b10ce 0x152410f878309fe 0x37c56144578c52 0xc9c19583490232))))) (q (q (q (q (w 0x27741a38673977a 0x36646e8886704d2 0x19f4431815b08ae 0x1ec259883509fe) (w 0x87c3c183cd0c52 0x56c33989dc88af 0x219c40082691042 0x19f443186a70d56)) (q (w 0x37c725426980f6 0x115c3d187eb0ce7 0x12cc41a82690aa6 0x87c3c18629079a) (w 0x23b222bc5fd09fe 0x34c06f87eb063e 0x20d4134814d1c92 0x18a410f87830966))) (q (q (w 0xbb4468468f879a 0x53c2fe89bf0c22 0x115c29385251b32 0x12cc41a82690d1e) (w 0x87c3c183cd0c52 0x9a61f287a8843f 0x1d8c22e83770e45 0xd8441c8497114e)) (q (w 0x100c20088a486ef 0x17f66cf820a88af 0xd22308c1071925 0xa7c2fe462985ee) (w 0x2143e5429f8cb6 0x8e42ca45fd8fb6 0x30dc1dc468f846a 0x108c72246918776)))) (q (q (q (w 0x116c65d872714aa 0x28ac40e469588b2 0xe9234ec8691096 0x99469146d18616) (w 0x1c3e49286908dbf 0x351239accd511bd 0x1cee1cd850f17ea 0x11f422c845b19f1)) (q (w 0xa6447747618902 0x1db628289188ecb 0x12046b983e914a9 0x11c425a478186f2) (w 0x13642708b2a896b 0x5ec26984ce8f37 0xc442b182bf0436 0x724026883f02ca))) (q (q (w 0x37c3f280d30ac6 0x1446e2421b8ff6 0x2cac0ad8ba3022e 0x2a0458083ff078e) (w 0x1fc1bc895906fe 0x21144078e290f3b 0x158c6fe87e5009a 0x8dc5f1879c8f53)) (q (w 0xbc448286ed13c2 0x203c5cb86bd0f52 0x37f43f2804d108a 0x35c03f8d030ac6) (w 0x14c232423781ba 0x203c3ce89590c2a 0x1fc1bc81c9108a 0x158c6fe87e5009a))))))) (q (q (q (q (q (q (w 0x8de03f846f046e 0x11965658a5b16e1 0x58c3be82631869 0x212c2fa80d3048a) (w 0x13441f81c9046e 0x8de2b18dfd0fca 0x19d4232421b8436 0x1fec131ca510d56)) (q (w 0x12d44e1814d02b6 0x1f9418f84ff0436 0x98a232c84b1bfa 0x1fea131c31f09fe) (w 0x1df40b18263046e 0x12d46fe87e508ca 0x158c026883f1096 0x2122131cdfd0fca))) (q (q (w 0x1ab428483a5128e 0x1442ab854f0616 0x2c044ac842707fe 0x98c1bc8845101e) (w 0x134c2708165022a 0x98c03f83790902 0x1f942b1804d107e 0x8dc3fd84b51bfa)) (q (w 0x98e6e28bb2846f 0x46210dc21b046d 0x1f9211bc1130f26 0x3c3f1430b801e) (w 0x17646a188f488cb 0x1e4e28783d4896b 0xebe6cd83af13e5 0x1f8a3cec6691279)))) (q (q (q (w 0x1f9c21b800f1602 0x1ea63f98a990072 0x11943d4816b0fb9 0x234a232c7f31532) (w 0x1ea61c983b315ba 0x1cac45b81f91219 0x19b467a8d931bae 0x1f7c3f686690f3a)) (q (w 0x1e7613284650b96 0x23c3bc82471bd9 0x1142ce88150116 0x98c2ac8133025a) (w 0x34c17684d30ee6 0x29644ac856b0856 0x292c0a18e2900d2 0x1e440a685b512b6))) (q (q (w 0x172c30a81c90fbe 0x1194412866110fa 0x1fac2388d290ac6 0x2c3467a87268287) (w 0x35443ef87ed0cd2 0x11942e5837f0286 0x1f7c3dd86fa8287 0x45c2e58b290286)) (q (w 0xc2c23289c300fe 0x54c123c1430fc6 0xc2e31d89b084c7 0x1b0c0e986e50205) (w 0x82424b8051021e 0x100c1858cf3097e 0x1a045f186250e56 0x98c2e587df0fda))))) (q (q (q (q (w 0x3c3f284650746 0x40e0a187e3048e 0x9745708d751575 0x1e743f6810304a6) (w 0x7341de410388ca 0x33cc5a9872b04d2 0x1fb4334892d0a3e 0x11942e581f90fbe)) (q (w 0x50c3f1800f0fca 0x13ba0e6c10304c6 0x7242b185b50f52 0x1cac5f185f90c2a) (w 0x7346aa85cb0c4a 0x3c3f282630206 0x1f7c3f681430fc6 0x1192081c4650fd6))) (q (q (w 0x2c320a1c1030396 0xc5455541cb829e 0xdd439583bc839b 0x91e1c3848c8413) (w 0x154a131c28504f1 0x5644ab42698a02 0x33ac20d829c84f3 0x5c60b8877913ea)) (q (w 0x3542142c2511221 0xa763ac83c70bb6 0x20e2185c42f0ef1 0x264c3918763086e) (w 0x19a42c3850f014e 0x137c26b87ed0fbe 0x143c29b84cd0fe6 0x24b40848688862b)))) (q (q (q (w 0x54c18a41098cd2 0xdd607e849a862b 0x147c26687f310ca 0x22342fc8c468807) (w 0x6ec6f481bb0b56 0x1fc426687f30cc6 0x4246e488fe8837 0x293462383d506ee)) (q (w 0x1fb407e85210a36 0xce403f86690fbe 0x13343f987c30b0e 0xdde201841b110a) (w 0x157c2d480590e69 0xd3c43840598cc6 0x288c17681651bbe 0x198c3c880590fd2))) (q (q (w 0x6ec30a8669091e 0xd3e06088b680b3 0x1fcc3f380591109 0x16618a8377099a) (w 0x45416c80b90dd5 0x124424987270aee 0x229462086a111e6 0x1fb41c985a50bf2)) (q (w 0x1fcc33485870fbe 0x2e63f4855f099a 0x25641d88b9f0705 0x33744db42d980fe) (w 0x22942fc83ed005e 0x40c30a87df0746 0x1fcc03f81d10b0e 0x2e40d48521099a)))))) (q (q (q (q (q (w 0x1fc08182d9073a 0x1fb420880590f86 0x1fcc33185870fbe 0x1661bb887d099a) (w 0x2e607e852113f5 0x33d46bd82151781 0xb6c5118a2901ba 0x1fb433481450b96)) (q (w 0x1f72081c3790fbe 0x40c3f980390612 0x1a82081cb1b0fce 0xc2a16cc32d0636) (w 0xb643ee8039110e 0x34142d481bd0bf2 0x1f9c08187e90abe 0x1fc40dd81c91636))) (q (q (w 0x1643f2800f0fc6 0x109c4af856a8207 0xb6669183b7049e 0x334467784a302e1) (w 0x256c16c87dd0512 0x235444685590726 0x3c3f186630b3e 0x5c62b185ab0376)) (q (w 0x1de408383ab1939 0x6ec144888719de 0x380c47042d98b56 0x1f9c6c2863d0ad6) (w 0x1054350895b05da 0xcb445587f313ca 0x5c42fc86090ac6 0x1f7430a800f0fc6)))) (q (q (q (w 0x259c166417185b2 0x82c23581050542 0x1e440cd81950ef2 0x2bf46a487f28613) (w 0x6f46f585f90612 0x5c43f4855f1a0a 0x40c2d582d90fba 0x1643f286630376)) (q (w 0x50409e81168207 0x1fcc0b8c8ab114a 0xee41b88d8d05b3 0x161c5ea839300fe) (w 0x1fa42d386150f86 0x2c346bd81088613 0xcb4291813d0662 0x1f8c3ef87ed114a))) (q (q (w 0x27d2084c7c3001e 0x6842028c910972 0x161c6c68afd1466 0x157c2d388bf0c2a) (w 0x42445541a18fd2 0xc242cd81a10fe6 0xfca084c5f9001e 0xdcc129825d0a2e)) (q (w 0x10dc5518ce10c3e 0x3c3f187ed0fce 0xe416c41a180fe 0x1fc0b587dd0342) (w 0x1f8c2fc81090fe2 0x1f0c02c87e5001e 0x1fc0b841098206 0xb4c37541718f86))))) (q (q (q (q (w 0x11e423b86490d12 0x1c9c08a800901ae 0x1fb428e813b0e46 0x23c433485870fbe) (w 0x1f8c0b8813f0bfe 0x40c3e1807f001e 0x2832004c0590fca 0x1fb409c811508f2)) (q (w 0x1fc09f800910f6 0x1f0c0b883ed02d6 0x1f8c08486630fe2 0x40c02c87e5001e) (w 0x4fe28b80c68013 0x1fb400487e709ba 0x1643f2800f0fc6 0x26dc36e84d48013))) (q (q (w 0x169428b81a90a6a 0x2a8c2ff839306f6 0x1f9c0d0843712da 0x1f7400487f30072) (w 0x1f7c3f687f102d6 0x1f0c03f855f0cc6 0x3c3f187e90212 0x2608180590fca)) (q (w 0x1fcc36e84570539 0xdcc1bd8afd031e 0x250c1dc817b041e 0x6a41c981d103a6) (w 0x18542d3859f0b3a 0x157c084807f0012 0x198c3ef87ed0fd2 0x1643f2800f0fc6)))) (q (q (q (w 0x10fa004c1030f86 0x45c0e98531014a 0x20e41d2805100a6 0x1bfc3b1871d0e5e) (w 0x25641ff87230e4e 0xde403f8b011502 0x1fb4052c37f0cd2 0x1f8c0a185870fbe)) (q (w 0x252a084c7e5001e 0x1c7452783a5127e 0x2b5c39187270eae 0x25720b5c6c907fe) (w 0x5c6153866f097a 0x5c403482d71639 0x1f9c01c87dd1a06 0x25641ff86c902d6))) (q (q (w 0x1fcc4ad8a4b00fe 0x242b181430212 0x3c3f181030f86 0x1f7c3f680590fca) (w 0x11342a740098b0e 0xa5c32183ce80b3 0x40e08c8d7300ea 0x2f6c1c086831691)) (q (w 0x256c5a4406780ce 0x324434d87e90b92 0x14ac30a8d8509fe 0x152402283ae8213) (w 0x18cc31a8b970882 0x172464c85ad0902 0x2c3449683dd0f86 0x383c3f48a090eb2))))))))) (q (q (q (q (q (q (q (q (w 0x147437986f10dda 0xd442fc860300ce 0x19a445581f710f6 0xbb410881090fe6) (w 0x240412789e515a6 0x1f7c3f6832d02a2 0x199430a80090fd6 0x45c07d8dc480cf)) (q (w 0xf1c39384230232 0x844313410995a6 0x1f7c19689031986 0x1fac0ac85c11582) (w 0x145c03387e70012 0x11c469480670fce 0x170401b810880cf 0x2d9c56141439582))) (q (q (w 0x26fc455826104ae 0x1fc43f681511a46 0x24033882d065a 0x2a6469f87f280cf) (w 0x19e03387e3001e 0x137c29a83e30d09 0x245fb87ea82d7 0x5c62478a990fe6)) (q (w 0x50a0d0c7ed1419 0x1f7c3f6814382a6 0x5c43f2800f0fc6 0xb4e0048e2e82e3) (w 0x16c43b985e30409 0x13640848ddf029e 0x1fb43c883dd0342 0x3c3f186ad0fbe)))) (q (q (q (w 0x180c2fc82d30fca 0x1f9c01c87f3114a 0x1fac03387dd02e2 0x113471641a18012) (w 0x138426c85530212 0x4263ef87ed09a6 0x180c0d081b1141a 0x1fac35687ed114a)) (q (w 0x1f9c01c87f30012 0x3c3f180670fba 0x6860b882d30fca 0x2db4396837305f9) (w 0x368c3e185b10ac6 0x1a2434282ed0432 0x1424291851d0212 0x1f7c3f687910342))) (q (q (w 0x2433486ad0c2a 0x1f743f380390fe6 0x1f9400787e300ce 0x1f740b2817105a6) (w 0x3e0b887e700ce 0x243c88ddf0505 0x1f740b887e70d5a 0x3202007c00f00ce)) (q (w 0x42628e813d0a46 0x346c45b85b30c41 0x1474291832f0662 0x19a44168bab11e6) (w 0x1fcc3f587df0fda 0x1fc403387dd0072 0x5c43f38009001e 0xe43f987eb128e))))) (q (q (q (q (w 0x3c3f880670fba 0x260b887e70012 0x3e014802f03a9 0x25fc6b9839315e9) (w 0x19e51988b48053 0x30aa0b8c07b0c5d 0x295423f41a189f2 0x18620f80608363)) (q (w 0x2392141c8b5155d 0x8442db42d38d4e 0x2ac45828caf0a72 0xd1c4df8415162a) (w 0x220acc32d02b2 0x291c02642d992ea 0x332c66443098626 0xc2618480088617))) (q (q (w 0x20ba18ac3e512c1 0x3a4564421b8436 0xdde0f88ae28637 0x38621c1c1531385) (w 0x21f441943af8966 0x23a21f9c08507db 0x371c5b644038d4e 0x21ec350840d116e)) (q (w 0x324c2648056882b 0x395415081051396 0x1e5405b84d1037a 0x34142d4855f0cc6) (w 0xb3202bc7f907b2 0x6f472a82a1020a 0x1fea05bc5a90cc6 0x1a8419180b70a42)))) (q (q (q (w 0x17e43ca86690d3e 0x15c40487f907b2 0x15e2388d05083a 0x27aa0decafb1269) (w 0x13d412343d99432 0xc4618880088837 0x107607680e71269 0x107e042887d1075)) (q (w 0x21ca217c2f31625 0x41449a4465883e 0x37c4a64477820e 0x1246530800888f3) (w 0x126e421887d1069 0x16c2251c28d0ae1 0x132631c86370bc6 0xa0a266cb730011))) (q (q (w 0xa0e35484210626 0xbec47a82170565 0x10865b9873e8627 0x13be31b85f90d41) (w 0x20fa280ccaf15cd 0xfcc420454f947a 0x15c60be81d087e7 0xb522bbc4df1ab9)) (q (w 0xbbc63e42d581b6 0x9446d389d48b37 0x16c63208bdc8b4b 0x155a2d9cb891ce5) (w 0xbe437945578892 0x28a406989788b6f 0xaba313c379028a 0x37f43fc45b18b62)))))) (q (q (q (q (q (w 0xcd451b462f8ffe 0x6f623b81bc866b 0x37f4430463b983e 0x18c0e2864e8d03) (w 0x13400441bd837a 0x1b966fe8830809b 0x1cae27e84ed0029 0x234a397ca8f1a41)) (q (w 0x1312304c609074e 0x3ac55c44098812 0x1d8e17b87e08e6b 0x25ca3b9c1b71bd5) (w 0x2adc12347798b96 0xbac3eb4247802a 0x51423a829a8f23 0x2214dc5cb0ef2))) (q (q (w 0xde43e54475954e 0x14ec57485388ef3 0x151e00d85468f3b 0x151a10dc21b1081) (w 0x58c2ab4547803e 0x1ea64bd80088aaf 0x346a3d7c4231715 0x1bfc44d47b38bfe)) (q (w 0xbec6e686868f73 0x1efe1b88a308f7b 0xb6a152c2a51505 0x5443e247c39c1e) (w 0x1f764ca83bc8faf 0x12123efca1f1b41 0x1f9606887e39cf2 0xbfa3f3c0390fb5)))) (q (q (q (w 0xc3c15b470b8e16 0xa3463c47e9833e 0x7bc004428d82c2 0x1fae4c4800883df) (w 0x1fb603a80db0229 0x4d422b8093116d 0x14d40b582190662 0x24b443d86890a6e)) (q (w 0x145c58284dd0cd2 0x1f645d587d28127 0x190c2b3898c826b 0x188a29ac0df0c8a) (w 0x1f3a2b3c601162a 0x1f6c01c87f19636 0x16c6fa47f38b96 0x18404789b90152))) (q (q (w 0x177c5b7892c80b7 0x142c33484dd0762 0x1d7441c40618a26 0x14b6214852d0e02) (w 0x1f1c0acc51702b1 0x3b465c48218faa 0x17f643e85fc904b 0x22077c0ef0011)) (q (w 0x111c20147978f2e 0x110427f8c508807 0x30141e7482d8a4e 0x14da423ca8117b6) (w 0x37ec079487189ae 0x188a079c4f90e56 0x20da395c60106a2 0xc5a43fc86f010a))))) (q (q (q (q (w 0x85c50a43178d52 0x2f741078da4910b 0x83e17a8bbd0692 0x222e18a84330779) (w 0x220c8c1910011 0xaec00442b7856e 0x6760ce80088577 0x22165c2cb0011)) (q (w 0xc3c00442b98572 0xaf615e8008861f 0x2215fc2bf0011 0x39400440eb81d6) (w 0x3a6074800881cb 0x22078c0f10011 0xa640044197832e 0x6660cc80088533))) (q (q (w 0x68a0cfc19f0011 0xa8c0d341a38546 0xc7e18f8008834f 0x2218ec31d0011) (w 0x2594004488d91ae 0x227e49480089137 0x22469c9130011 0x262c00448d5948a)) (q (w 0x2366535800891af 0x2246fca6d0011 0x2d34004447388e6 0x2396588800891c3) (w 0x22466c8cd0011 0x2ec400445f38be6 0x23b6557800891d3 0x22477cbff0011)))) (q (q (q (w 0x22bc00448fb9822 0x1e2e3c58008915f 0x223d1c7a30011 0x15ec004490597d2) (w 0x71e0e380088af7 0x22488c9d10011 0x2174004491394e2 0x245e596800890bb)) (q (w 0x22402c8050011 0x36fc00449199bc6 0x24a66dc8008924b 0x22495cdb30011) (w 0x914004492f9b1e 0x248e4918008848b 0x2249fc2a31465 0x2374004494993b6))) (q (q (w 0x70e0e1800891bb 0x224a6cadf0011 0x22ec00447ad8f5a 0xe261c480089177) (w 0xea4adcbf90011 0x75c004403b8546 0x30e061800883af 0x224afcc3d0011)) (q (w 0xa8c03340038006 0x1d963b2800880cf 0x223b6c76d0011 0xc6c00444218842) (w 0x1cd639a80088637 0x224b0c2a314f5 0x1c1400442838506 0x189e31380088e0b))))))) (q (q (q (q (q (q (w 0x3ca004c7e90011 0x23ac3cc40f38546 0x37e43c842a38702 0x19a42e58cf51aa2) (w 0x1e6649b88488703 0x1fa622b88650775 0x23ae0708e090565 0x21ea4b2c1391cb9)) (q (w 0x25941ad49678272 0x1cfc41780df1386 0x19446749698072 0x16a42af8e1b15de) (w 0x233c6188842919f 0x210430a89690f9a 0xe439f80df028a 0x185403e4145905e))) (q (q (w 0x354467a879080fb 0x2bcc15b48cf8cd2 0xd4a4b4c2990622 0xe244b4824f0622) (w 0x1e940a286271082 0x59401c873f105e 0x2104188892a92d3 0xe439f882f0c4e)) (q (w 0x5160a289690f9a 0x1e624b4c17d0565 0x24da0a2c7a5028a 0x39423ccc8490f4a) (w 0xd44600496d81b6 0x33d431081f905a2 0x23cc45288ab11ea 0x118c3f1496f8cd2)))) (q (q (q (w 0xbc42db47e38966 0xd2e334834a8b6f 0x226447a85ef1905 0x34d462d8b8292e7) (w 0x32bc3934087810e 0x42e06d810b0d7a 0x25d614886571945 0x2e0c6248c8b1cf1)) (q (w 0x33c24bcc4630966 0x1134358497b8122 0x13e40b181a10aa2 0x1d4469a81710eea) (w 0x12cc2318c5319d6 0x25fe3308a4101ea 0x8f4008c01105c1 0x45419185f901a6))) (q (q (w 0x374c035887b114a 0x58c04885570156 0x2bdc22381710eea 0x1fc4d342e18a12) (w 0x149457b84f50f8a 0x3d4256839313de 0x262633084630966 0x27bc29285e915ed)) (q (w 0x2aa2f4c4630966 0x1ac03d877502c6 0xe1c74083f50772 0x6ec02b85e906e2) (w 0x12b457d83931312 0x149457b866101ea 0x15e23184b313de 0x2ac3588e5f1799))))) (q (q (q (q (w 0x58c2ab809105c2 0x5c43ba84490c26 0x27bc2928af709ea 0xb8602b84630966) (w 0x34c30980110155 0x45c08a814d12f6 0x1dd43e2844900fe 0x13d402b817105c2)) (q (w 0x12cc4f7852515ee 0x2f9a008c97f08c6 0x22ac17388091ba6 0xa7c1668323066e) (w 0x34143b984a50bf2 0x19843ca855f14ba 0x15e0e489cd0b56 0x93404e82490479))) (q (q (w 0xa2c63d80ad0102 0x111c0a68cf112f6 0x12043418a4e813b 0x24e450085410ad6) (w 0x14d415186bb0ea6 0x2bdc1ee87f50226 0x1fe406f85270a4a 0x185402b87ff0022)) (q (w 0x149c2928af7013a 0x18c202bc5271536 0x14f41fb88091c76 0x111c2d5850909f6) (w 0x276293852515ee 0x253211ec3231291 0x20246e988bd04e6 0x27411e8b2f0f2a)))) (q (q (q (w 0x149457b85ab00ae 0x34143ff40578a4e 0x21ec2fc823d0702 0x27640187f5114a) (w 0x15ac22c8b7f1add 0x1ffc3fa89391402 0xa7e06f87ff0a6a 0x16a405b819b1229)) (q (w 0x8f44e6829f0abe 0x7243ca83230662 0x201c04e8809160a 0x149457b83dd00ae) (w 0x443fc85090a4e 0x1ffc49c8982813b 0x18042ff87f51a0a 0x1a9431e866f0bf2))) (q (q (w 0x201c582809d0d46 0x142400887f900ae 0x93c45e880880af 0x6a42fc81d3114a) (w 0x348204ec8150b3a 0x16141ad817b01f6 0xdc41bd80030bc6 0xe4c4a983b90ffe)) (q (w 0x22fc3a880b3013a 0x1fc33085870fea 0x1424293852515ee 0x15c3e280110ff2) (w 0x172463f8692847b 0x2942b588091ba6 0x15642af87ff1272 0x161c40187f50ca6)))))) (q (q (q (q (q (w 0x3dc690429f8c2a 0x16141ad817b01f6 0x1ffc1b880030bc6 0xe4c01189530772) (w 0x161c3fa809d047a 0x2bdc14f807f0cc2 0x15c3e285090a4a 0x123c00887f90a4e)) (q (w 0x179c2aa869a813b 0x2944048dd318fe 0x2742d387ff0c5e 0x123c40187f50c2a) (w 0x149457b87c50b0e 0x443fc80570a4e 0x18042ff8e52813b 0x38cc35286a302fa))) (q (q (w 0xd6c08c80fb0272 0x1fc2da800301be 0x33e2052cb050b0e 0x3ec07b813911c6) (w 0xc06f835b0232 0xee44a187ff0856 0x8f603f880312a6 0x1874368805313c1)) (q (w 0x24e4580856b0856 0x25dc2ac855f0ffe 0x201c052823d0726 0xf7402b87c5013a) (w 0x1424292852715ee 0x161c24788030fea 0x15e00887f90cc2 0x15ac029861d13c1)))) (q (q (q (w 0x1b2421585590da2 0x16d4580895312ee 0x200c3fa87ff1272 0x1f1403f88070b0e) (w 0x154c2f586b0813b 0x2bdc1b8809f0076 0x80c54d847f0ea2 0x197422a846b08d2)) (q (w 0x46407a814d0962 0x1f406f835b0eea 0x123c04e855f0006 0x443fc80570cc2) (w 0xee3e2807f100e 0xd6c08c813b0479 0x254c3ff800301be 0x1f1403f803b0726))) (q (q (w 0xee40380110ff2 0x335433c849d016d 0x6ec2af85a91a0a 0x108c39e84e4813b) (w 0x27e3fa80f51492 0xa4166861712d5 0x134c2e48975013e 0x18fc22d84591322)) (q (w 0x2804240856b1012 0x198406f85350536 0x1faa014c9390ffe 0x2f340cb81dd043a) (w 0x2524494810508ee 0x29643ba80290532 0xec0dd809d1272 0x1fe402b852b0f2a))))) (q (q (q (q (w 0x2d9201dc8070022 0x202435882db09a6 0x22fc1b6409d900e 0x12c42da865908d6) (w 0x27444f84771252 0x24e452c87750886 0x19843ca80030ffe 0x201c00887f900ae)) (q (w 0x21b204ec03b074e 0x2784351860104ba 0x4ec0d483230d4a 0xd6c4e1864f058e) (w 0x11fc57783e50f8a 0x197422a8a0108fa 0x198440187f50962 0x36c4014409f81be))) (q (q (w 0x3d41ad87c5139a 0xff41d3809d013e 0x1fe429585870076 0xa640380570022) (w 0x133a01dc17d1a71 0x1d6202bc3790e6e 0x2762ee82ff0e1a 0x176a04fc5230989)) (q (w 0x1b40ea40a587d2 0x13740a2883e80db 0x56441f40b788e2 0x17140c180a4843b) (w 0x1aea052c1ed08a2 0xc441ae423d9366 0x11dc239429f82ce 0x8dc3dd8be4859b)))) (q (q (q (w 0xb8626b8700846f 0x44c263814d00b1 0x123420d828e80b3 0x12cc3c6805901a6) (w 0x3b420d42e781ea 0x368408381050e92 0x1dc219bc4b30a4e 0x3d422081a102e2)) (q (w 0xb9c6d0435d8966 0xb9e19b835d01a2 0x13a42928ac700b1 0x12cc23180f505ce) (w 0xb9e25989ce80b3 0x59435c433780b2 0x21ec19687c506bb 0x12cc2318a8b0fb6))) (q (q (w 0x149c2928da10a12 0x3dc37c4381866e 0x27940898b150422 0x1ce43e287d71a46) (w 0xee403d899500de 0xe1e58286151282 0xdc41c3839313cd 0x34c3f284850fa2)) (q (w 0x149c29280d10702 0x118c02c83370a12 0x3b43a440598966 0x209219bc16f13ea) (w 0xe4c1ec87d30756 0x1643ec84b3066e 0xb9e07a82e6866f 0x1f6c62986610269)))))))) (q (q (q (q (q (q (w 0x1f5c2a886ab104a 0x21e41738113029a 0x12cc23183370a12 0x121c06880d300b2) (w 0x346259846301a2 0x4d219bc46319ad 0x34c3e987d914be 0x118c25989ef00b2)) (q (w 0x44a09ac33701a2 0x1dc41fd814d05ce 0x2e0c27b837114b2 0xcdc06981350fb6) (w 0x1643ec80d10a4e 0x1f1433d80598966 0xbec3f68cc481a3 0x117c1ba839d099a))) (q (q (w 0x33f42908331065e 0x1f1c3ea8a4d01fa 0x34402c87cd0bfa 0xe542df88fe81a3) (w 0x1484198832f06ea 0x293428d8a93188e 0x1f543e385fd026b 0x23d4334868907d2)) (q (w 0x11c429585fd01a2 0x1fc402cc0590f9a 0x34428d88fe81a3 0x32dc3e387d50736) (w 0x143c334816b0f26 0x1643e785fd10ca 0xb9e02c87cf095e 0x1f3a1c0c04b0d89)))) (q (q (q (w 0x27021c3c0591042 0xe761e386f30662 0x1f1c33480a709be 0x298a1ecc7d509ae) (w 0xc4c1fbc0db01aa 0x137c26b872707b2 0x29c3ea87c70d12 0xf6602c87cf0cd2)) (q (w 0x29c3e387d50739 0xbec02c87cf0cd2 0x117e2858870873b 0xf6422f87b70739) (w 0x2ac21cec0590f9e 0x2db43608b8907a6 0x176c4ce874f0eae 0x54c1ce43d38d06))) (q (q (w 0x1f3a1cec0590f9e 0xe761ce8059160e 0x13321ecc503175d 0xe1c3e2439d873a) (w 0x58473b439d873a 0x1f12234c5050632 0x2c8c3b8846902b2 0x1f54076848b06e2)) (q (w 0x1643e784630f8e 0x1f341ce87db0a0a 0x14240fa447385ce 0x6fc30841f5972a) (w 0xc2c35188250646 0x2f0c32b86670a2e 0x11b459a88b51992 0xc6406887d91352))))) (q (q (q (q (w 0x141423983870f8a 0x1f3402c87cf0f1a 0x1661ce87db05ce 0x3182068c5fb1211) (w 0xe43e780d10b92 0x337a068c9eb0cce 0xbbc74241bf80a6 0x34470f87c485cf)) (q (w 0x1f6a068c9470fb6 0x222418f4387921a 0x1a7c5a3864105da 0x1f3c4ff8c90873b) (w 0x3443ec83871042 0x5b44168e36870f 0x110462844739be2 0x110602c824b0a4e))) (q (q (w 0x19246e280bf098d 0x162452a83c719f2 0xeec1bd8373073e 0x36844ca84bb077a) (w 0x1f542138447089a 0x2fe02c87cb0f8e 0x71c0a780df1a49 0x81413b87710cca)) (q (w 0x14946d085e30992 0x180c22080bf18a2 0x21ec45283230bf2 0x1ab423987db0cd2) (w 0x3443ec85870496 0xe1c3e280590f96 0x8166c187da838f 0x5ac168821907a5)))) (q (q (q (w 0x21ec2ef84dd125a 0x1f3c102824b8cd2 0x1f641c387c5038e 0x1f2c3e387d501a2) (w 0x2242068c56300b2 0x35a20e3c8b71c1e 0x81617b80df0f7e 0x1eca0e3cc7d038d)) (q (w 0x71c6ba8683159a 0xc4c30085ff119e 0x71e06f88a511e2 0xa5419e84230231) (w 0x116433786490d46 0x2dfc23e427781be 0xcc13b88b709ca 0x1c643a080df0dda))) (q (q (w 0x358213bcb5905ea 0x10cc5e3433d8656 0x1c7c13b83bf06e6 0x2d6443e82f50e32) (w 0xe43e289e5067a 0x1f5400181c70fb6 0x1643e585630f8e 0x1f9a0e3c52b0fa6)) (q (w 0x71c3ec42778cd2 0x3ac09941c781a2 0x50c3e743878116 0x1f1c3ea81c7093b) (w 0x154a0e3c0590f96 0x9044a644a58d4e 0x1a9c45e82d300ce 0x12742af85a707d6)))))) (q (q (q (w 0x2bf46c48043071a 0x1f1c3c687d50bc2 0x1f4c0e380590f96 0x1f54125406781a2) (w 0x1643e585630f8e 0x1f1435686308483 0x21ec452832d0bf2 0x14946d085e3088e)) (q (w 0x1643e5887d0f9a 0x17e458f859c8497 0x109c2268995114a 0x19842af86ad0aa6) (w 0x21f43e680cd0496 0x1f6c30a82410f9e 0x1f2c0e385a700ce 0x92e06887d300b2))) (q (q (w 0x1643e582050005 0x1f140b2824a85a7 0x1f6c12087cf05a6 0x71c30a85a700ce) (w 0x1f3a033c0d10fa6 0x100414e40d18a2e 0x90628b8066838f 0xec44b78601119d)) (w 0x82c4908da08497 0x157c3c685ed0bd6 0x29d8cc2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15504023604),(2,15089819494550180372486),(4,1031430429486719028),(6,1805979735667294212),(7,37936372719621),(8,8523409190181766955072),(10,119860593524869),(11,117661972824128),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(20,8855477610603995463744),(24,8449599695888791535749),(25,218259904036963),(27,6510207008),(28,16980385985),(29,490921499461754888),(31,549499634591744047),(32,71335183677961896652873934),(36,463926293533294599),(38,1026874047126208553),(43,563005484463267876),(44,14295564328),(45,8486398587000874860689),(46,292768064733552672),(47,13825794191),(48,2535578531065482733678795216699458),(49,80273342496881),(51,1031445272221958184),(52,59380406648917),(54,26391030824967),(57,29139809861637),(60,2751643665),(62,125901665017873),(66,16980287575),(67,9335137992516717682876),(68,2150168177918171692144604718940204),(73,563008234047840322),(78,307042983687456034620703195180),(79,33854018585813373099032620),(82,110016861775403971802210345),(83,67076719501344),(85,62871743399174749788635270),(91,7896075727001489162325),(92,811095),(93,7181475876),(95,40047557432702614596727193083572764712),(96,7382507579),(97,131951395651636),(99,4612163453320512110644),(100,139103590449315),(101,8188207151),(102,1085494519158989007),(103,4612145421877625995317),(104,123156577378344),(114,10000425012),(116,117107988783156),(117,10000310324),(119,14295408692),(120,117107988668468),(121,1013431426018877493),(127,56631157776391),(128,218259367059460),(129,250089580118368086589478010900),(132,32040039484009432142569513),(133,144295842370696156140246871918623695454214),(136,8117535783455444705301),(144,120406590783635),(145,122608030015634),(146,9445872500154771898583),(149,1819512527936544812),(152,8117549280517546090629),(154,37782843005094186755653698),(159,563008234047897652),(160,8389509143),(161,58280626528322),(162,1013427578131193942),(171,7584096273),(172,58280626372673),(180,224307217989731),(181,563017030140936269),(182,139104395829441),(183,972895731307823239),(184,180241),(188,127558718431395),(191,463926289976598566),(194,55531914207237),(197,10773132750418941878276),(198,10773348923201055662084),(199,10773348927599370608644),(200,95119098552372),(203,92919806599220),(204,125905424130100),(206,11610923060),(207,125905692565556),(208,8302034751048126169233),(209,774711505958502453),(210,1026915284316102788),(211,1026915284114505781),(216,262468980880201815603684622340),(217,309518863655463425418335862844),(222,594281042293027073022000922737),(223,32039153918680209994088487),(225,9445872508950931791924),(227,555361594274298060806707824004571190542380),(229,1787975785739788305),(230,8296188897092454660194901763883012),(231,7859047130865517207614),(235,9335083923479846879284),(236,981902380739707084),(237,876630),(241,15053034108739421585474),(243,67077122302031),(245,508966138433511469),(247,959382182504931380),(248,22542538678277),(250,609131486839280785672988925960),(251,68723839295520),(252,68726725271643),(254,59380540940373),(255,25389988159855548839403526),(257,127008022872199),(258,8560320643241081315381),(259,9445818456959444811921),(260,68726255362056),(261,102266259734690),(263,562985691106353184),(269,1026938377012428841),(270,8265105173622024585281),(271,139103657795686),(275,9335178530961349091516),(276,139103723774005),(283,15089828501749435277344),(285,1463717712080592900),(286,14647012061239996243976),(287,8892344075504651468993),(288,1031445272221982760),(289,2535563673064706714421764238442528),(290,76472970819325192729428020),(291,8043753310768690528389),(293,309519165960723330214673268789),(294,16040190086),(296,35737282355232),(298,4362461201),(301,626473226597592426628607377556),(303,68723839180817),(305,1085469776657268881),(308,633893310308972252761967747154),(314,1153027618351874193),(315,1013416030305738792),(316,6510313537),(320,9076811514592278274183),(321,1139543211641413684),(322,262468980437430412742807068704),(326,8892267504963391987848),(327,968382232652865668),(331,1319610221861552137),(332,1466420),(333,4612194980716322783285),(334,5132036483126409547426731834802216),(335,9445746381770133217332),(337,454910295165534213),(338,302086991699690587105714937893),(339,307041169819187842248950251586),(346,712769),(347,103366039732276),(348,103366039601204),(349,97867541938228),(350,846774597487591476),(351,103365100077108),(352,68727060881495),(353,12752044182),(354,9076667376861260857506),(357,135252682129460),(358,1080982120820670516),(362,262470492037476332792856092678),(363,50583642480708),(364,869298643609600052),(365,68727060865116),(367,138551351017559),(368,973058653721318497155226894402),(370,67627347927078),(371,35738087759892),(372,1108009767241474203),(373,563017031214342189),(382,5369266217),(384,454917444138770437),(385,32039928803546090068017158),(386,106115557081250),(387,62129320009773),(388,5192923331761461956755506877333545),(389,77380587498746593379098772),(390,9445872508950931685538),(391,106115557072948),(392,12953559092),(393,68723033874452),(394,68727664648261),(395,1139543211641413805),(397,9298118361792853803060),(398,139100905906228),(399,16980090932),(409,106115691282594),(410,127006546477231),(411,123709488275604),(414,62128715735087),(417,563017027993190445),(421,37782732234546205602299948),(422,1769950940997263366),(423,2231327526893721222966991303065644),(424,8187682863),(427,77380587498685013277835317),(429,46732801286166),(430,8892344072205713907905),(431,80273342496835),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(442,6308945990),(443,207993875794613579707081441286),(447,68726255427661),(448,15089756444153048276996),(449,6509895700),(451,8117414157132810461236),(452,1031430430359044148),(453,56630687965263),(454,116561924366468),(455,125358017388676),(456,125358554259588),(462,9335115471762754355285),(465,6308945939),(466,12027736550504854511622),(468,454899299512557573),(470,117661570228358),(471,9445746396066402181280),(472,8389238854),(480,1777731),(482,1567320846489067599),(483,15053020595190753755202),(485,923326993851793540),(486,139103657705574),(487,88255311515560969450618884),(488,932334193106534532),(489,170159794863455340866993034869145713721388),(490,8389378095),(491,986377388634980484),(492,7859236316688711581841),(493,119860593524899),(496,307041169708493863709477290050),(502,125358553464919),(505,139103523487844),(507,1787965339506835477),(508,2147663877),(509,68010194893611054184792209),(513,9335137992517187469517),(514,108312969494662),(516,33854018585800178959499308),(517,4058707082415199346758),(519,135251876823103),(520,7584014415),(521,9335178533711067709628),(522,170161456398450072011575910210939197538348),(523,1139543211977195665),(524,7637744768020833730696),(525,8302007727800557142149),(526,131955690741894),(527,139104327958615),(528,1135024766794563636),(529,218257487446025),(535,68725651234869),(542,2535563672459985595237813312790574),(544,72846082657520307502645288),(552,68723436593188),(553,32039854985043497655132164),(555,8389271631),(559,68725987041312),(560,37782953708079925550268453),(562,131949717749847),(563,1013428127954141332),(564,1139527816666292357),(566,9335137989766461898914),(567,4362240008),(569,5132046386042113369231973978275880),(570,6936430685860395515956),(571,131955824976004),(572,50583239565348),(577,64078455492399793659437109),(584,9445818439363231744052),(588,37480722248663321169739820),(589,126458200227942),(593,72846082603469412171366536),(594,76473450434700800018743456),(595,9335137994714264248482),(596,999917878962077846),(602,68726255534125),(608,441403896880578610),(609,14757823148216879308818),(610,33854018585804027250196524),(613,626470506366910834173971660960),(614,14295769140),(615,55531511914532),(616,1139528366354497600),(618,123314344747336099095494722),(627,463924643527933961),(631,77380144848943668265959486),(640,20605184110272963916698432820180697120),(650,53331683303456),(652,1002760449472315026431912878101),(653,745559),(662,20272998828069695564858565632446791746),(663,262472607915924088123531010080),(666,55531981676597),(671,4169419075902199283748),(672,55531041947701),(673,5369266181),(674,454916894853079117),(675,131956026753228),(677,68727060684848),(679,139103255052384),(682,139100905013300),(686,307042076661112988414421516332),(688,15436906723),(691,62128715857967),(696,238715522014035976),(698,43985028784149),(699,309518561313305554164122075180),(701,140754468642868),(715,901258132033129809413424119861),(717,46733606740021),(721,68726255132717),(722,14905446628855503986720),(728,4612172442925298786324),(729,2292174757820923607862940237471776),(731,15089999660526313381934),(735,170159960956082823346942273597896275738670),(736,53332018831392),(737,37480611406061045989883948),(738,68726724976693),(739,56631426015279),(745,490945691066671136),(746,980482667179540401472563265577),(749,13429734148748914294828),(750,13429788193594314162220),(751,563017030140862524),(759,68725852823612),(760,32038969482774016138862596),(761,1026939476591665204),(762,4362412052),(763,1135037413527748780),(771,13503521126143398363182),(772,8892375605649576943782),(777,1040450275608535175),(787,563012082606972980),(788,562985691106377760),(797,594281042440605564949929541778),(806,72846304058976641062584484),(808,508950742452011053),(822,68726725025851),(825,46733606690833),(828,131957436039345),(832,9298185902040080097321),(837,68726725247036),(838,563000534513369133),(839,56629546967087),(840,11953940565910712549380),(842,2150190463256988754166538337533956),(846,1135033564296872049),(859,1751936540138848260),(861,218257487486980),(862,1787965337157812228),(863,55528894357545),(864,1751958533056086060),(865,1823994134176776196),(866,1842008532686258180),(867,1010196854899879905402200621122),(868,55531042119757),(869,563009333827764284),(870,3252501),(873,3318043),(875,3219749),(876,3252517),(878,3350821),(879,7583834153),(881,3252519),(882,8265096163674661756969),(883,3350823),(884,1769972931565568044),(885,1787960941393371154),(886,1783483730447679532),(887,1751958533525987372),(888,1819512527466643500),(889,1842030525603495980),(893,25389877416324768745963524),(894,3350833),(895,14352044320389790793794),(896,14499618272979467206722),(897,14794766178158820032578),(898,846732261457567796),(900,14647106646730057334788),(901,14905527693099577851948),(903,247613397882129379983378923524),(905,3252549),(906,3318085),(910,3252551),(911,3318087),(913,14942340130748496445506),(914,8389140533),(915,14610298737421724516418),(916,76473450412166856949645472),(917,67077793251375),(918,68725181653069),(919,2068969200050584712673784680742916),(921,3318097),(922,954845043612090420),(924,8892344074404938391697),(925,6913007703),(927,138552828133500),(928,3318109),(930,463926291520200745),(931,80273342496875),(932,756685010740740136),(933,1026900988382969956),(934,954843394345042004),(936,864771401797632064),(938,2990429),(941,1134987379439861884),(944,3911124121526621863942),(945,4612140919377510178857),(946,118208641286196),(947,963850593599782998),(948,1035908187637710950),(949,1008886589873487968),(950,1139528917520515124),(951,127006345101462),(956,954855486757838888),(960,269902968825057839341090422788),(962,14647097636781151133702),(965,1139543212245655604),(967,463926291318824992),(968,170161456479584663999728471862468642512942),(969,68725987008559),(971,123709488275508),(972,1013427576855461974),(973,20771459326487225480858085001590751248),(974,2515281263460686172177734709035040),(975,56627600588807),(977,140754468692020),(979,9224480048822248685746),(980,103915527094324),(981,1153060606586691772),(982,4361203381411245748106015319760948),(983,32040113316021723254112265),(986,6912925715),(987,68725986926624),(988,2150183033198864486649485104529412),(989,47831507533831),(990,563017027187785773),(993,20771479608898339994623588610886451244),(996,454900949786730532),(1003,105564390883361),(1006,92368641065028),(1007,5192893613643884288452806634111016),(1008,454900949786730537),(1009,69219305198682468769243342),(1012,8389255176),(1013,103366039478324),(1014,3556950021),(1015,47831507435527),(1017,7121199879319007830056),(1019,2150098844208105591415719610859524),(1026,1026902637650149428),(1030,2150098844208105591415721020260358),(1032,53332153065504),(1036,1044962122311188649),(1038,62129319952471),(1039,127006345150630),(1041,15503507543),(1044,8892393620597372223599),(1052,13503566162689428013134),(1059,1393940871415229774986871402197352540107341864),(1065,123616465476733269268643844),(1070,9335137992513294598196),(1074,8389255239),(1080,563003286044237856),(1082,56631157776466),(1083,1139548160517644476),(1085,8389378110),(1086,712789),(1087,68176902283348),(1088,68725315878991),(1089,6308913214),(1090,508963385963290661),(1091,14429765779),(1093,563017031214538760),(1094,16979755060),(1095,67077793439806),(1097,51682885394454),(1098,1130524467246309524),(1099,1071984270167023791),(1100,8389361724),(1101,12617809972),(1102,60480052568134),(1103,16979632180),(1104,68725584339004),(1105,9335137996365948010692),(1106,8389509214),(1107,33853686508386851798302724),(1108,19647000139804861551255560),(1109,8389509182),(1110,2271793298505211346592742542278665),(1111,9445872508950931677236),(1112,67076719501380),(1113,14647012043646870560774),(1114,9445872508951536042172),(1115,262470492037476332793191841836),(1116,1324083581899038729),(1117,117110606028852),(1118,9335137996365679403184),(1119,1044962122311327879),(1120,55528894136325),(1121,123159530176599),(1122,2150190453584585897409895756611588),(1123,62128917241921),(1124,62129319952446),(1125,1139529467276443796),(1126,12617678900),(1128,1153060609002676412),(1129,11007066164),(1130,103363288014900),(1131,97868145918004),(1132,1107991071516950580),(1133,963850593599782997),(1134,139099160182836),(1135,1031422181135917108),(1136,139101174267956),(1138,68916889244808477129572404),(1139,6308741171),(1140,959364588843057204),(1141,46733271146501),(1142,77380587534779238151684148),(1143,756686660007526440),(1144,68727060734029),(1145,563017031214809165),(1146,8389492796),(1147,15905824828),(1148,121508719468666),(1149,125906027847732),(1150,4362256401),(1151,2271904730338006202848682145497134),(1152,4362469408),(1153,6510092336),(1154,563005484933226548),(1155,62126769381408),(1157,959382182504931349),(1158,8389378113),(1159,4501446957881608257557),(1160,563005485268770868),(1161,9335182999372375965748),(1163,106113879146548),(1164,135249997758516),(1165,56630687973398),(1166,486444291267928132),(1167,16106971203),(1168,1108009767845683387),(1169,16979746868),(1170,1008887688713732148),(1171,77380144799411771899838671),(1173,125906699231284),(1174,8389492828),(1175,8892344059557907267636),(1176,990910679572848773),(1177,90713266470932),(1178,131951194325124),(1179,132506252222626),(1180,1026926273861558336),(1181,62128917282848),(1182,563017031214440493),(1183,76473450461726243992961077),(1184,6778568709),(1185,5369282601),(1186,10133700616),(1187,68727060881502),(1189,55531511914578),(1191,91811972677640),(1192,5192920853160968421677524556570796),(1193,55531042029576),(1194,9445818464106941120593),(1195,6510313504),(1196,4698177577),(1197,8892375604550803234868),(1198,36876370028337545041420332),(1199,1031441424602669108),(1200,5132024103121443089840327202209845),(1201,8892402629997260054577),(1202,8388878359),(1203,68725785239575),(1204,270245117720600596),(1206,29140413915141),(1207,4612194985665668923458),(1208,7584096323),(1209,309517049897767606699468275772),(1212,76473634920157584555679894),(1214,563000536661000252),(1216,135251071057971),(1218,9194176532),(1219,382843355278901268),(1222,46732801359908),(1223,8707709976289488437393),(1225,794704),(1226,11275468809),(1228,53331481591816),(1229,1044962118283829335),(1230,6510313551),(1233,238713322789208069),(1234,436900845532217353),(1236,9482765956958927716392),(1237,1153060608667197501),(1238,8560320698775009263749),(1239,2751725590),(1243,88255274414892394825711620),(1245,563000534983155732),(1246,563017030409134125),(1247,4362567712),(1248,8389402686),(1249,2751725588),(1250,66498779337643682792120370),(1251,55528894308390),(1252,1324114921604702248),(1253,1126035161941188755),(1254,1040437078246555688),(1257,14295523380),(1259,463926292795170823),(1260,8188051521),(1263,6375989316),(1264,3221561382),(1265,16510533795),(1266,532540),(1268,7583875089),(1271,8523409190731657134287),(1272,20771337619641134942900394858547036164),(1273,9076811514592278274246),(1275,55531041751060),(1276,10847144905045612494854),(1278,14905203422929881440260),(1280,8412580035474758303764),(1284,33551491928950896100589612),(1285,1080943082923106385),(1288,7584145475),(1290,62129655570480),(1291,77379554490089513994952849),(1293,414377900465856583),(1294,77380144799408473029337248),(1296,9445746396066469306528),(1299,12818817118),(1301,138552827412575),(1302,1085495069049110703),(1303,4612194981816908029993),(1306,1139543209829220512),(1307,127006345150639),(1310,139103254085719),(1311,9445602263832338890897),(1312,9076811516241478590614),(1316,46732801130504),(1321,130298906689604),(1323,1153060606586691777),(1324,7583858705),(1326,8892371100950437871782),(1329,1787965338097434628),(1330,127005539614855),(1331,633901773564567414845756317716),(1332,77379554481079015601078406),(1337,454910295165706260),(1338,68725584339012),(1342,72846082459336082153635976),(1343,283753167957860360),(1344,68726255476821),(1346,8389320769),(1347,64986330637898063820193927),(1351,2617507847),(1352,1135032458745126981),(1353,843863),(1354,62125158727697),(1355,454896551270432809),(1358,121502545199136),(1359,7382745135),(1360,62128917282881),(1361,62128917086216),(1362,277330607474187983474303238160),(1364,382843355748802580),(1368,6510305342),(1370,508942496182009901),(1373,32038895677780574549164076),(1374,35737349513248),(1375,138553766846531),(1376,53332421550112),(1377,37480611392548597437677612),(1378,508942496047636512),(1379,990910679573217301),(1384,8302007727800624390277),(1385,5704515603),(1387,53332421550148),(1388,9999482902),(1392,68727060865084),(1393,25389877416323669033009156),(1394,108309143920676),(1395,307041169708493863709275947074),(1397,62129320009766),(1398,1085495066498506915),(1400,3221561380),(1401,11073355817),(1404,77380587498748243787415740),(1406,1139543212379906212),(1407,6510313552),(1408,55531042111529),(1409,508960089911697440),(1410,770107),(1411,794683),(1412,9298185950420471021628),(1414,1787975785739788320),(1415,116561924366501),(1418,6308634671),(1419,52232507088949),(1420,794716),(1421,925793),(1422,307042983687519092713074475052),(1424,307042983687532610109160570929),(1425,6510116881),(1427,277330607695589446404865884176),(1428,486444287844851717),(1429,2271892347914856037619194541916176),(1432,548905),(1433,9999556640),(1434,1139543212715376833),(1435,32038858743756181790359570),(1436,90716957876292),(1437,1135025313731870844),(1438,486444289657118765),(1439,56631425687559),(1441,46731995906053),(1442,59380540940324),(1443,9335115471767988977758),(1444,59380540940356),(1445,1126035161202991267),(1447,454917444944371744),(1448,307042983687532610109160570924),(1449,55531578957860),(1450,2150175607069564678944540112306220),(1451,876638),(1452,6308765755),(1453,56631627014151),(1454,990910129817288852),(1455,16107004001),(1456,9445818456959444689056),(1457,6107619350),(1459,7382483003),(1460,88859811093664354722414601),(1461,62127776063527),(1462,2271899778577775274351287710793772),(1464,981902380337037398),(1466,9335115471767049961634),(1467,1153027620096835759),(1468,74357719596934553157623974),(1469,8412201745201760739369),(1470,125357211287639),(1471,62128715882575),(1473,1139534415213011140),(1476,14942340134597927993410),(1477,14610298741271156064322),(1478,9261310487124506099878),(1479,52231030439944),(1480,563003286044188704),(1482,6510329873),(1483,1824004582758588422),(1484,1153027620096835729),(1486,77380144799408472895103136),(1488,1153054008711544977),(1490,454892702644117512),(1491,68726725288027),(1492,139099160354837),(1493,68727060881470),(1498,436893149622231072),(1499,53331616104480),(1500,15089670863666976956420),(1501,959356339216719933),(1502,59927746158624),(1503,68726255534157),(1506,563003285440069692),(1507,12027736550504988786756),(1508,463924644199129120),(1509,56631426162767),(1512,802222928558244474498673328177),(1513,655427),(1514,1044962122512515238),(1515,6912958551),(1518,563017030878896181),(1520,11140587543),(1522,1842008535035191302),(1523,9445872513900143747292),(1525,609136020865042665328319053961),(1526,62128917299232),(1527,609136020532996765652402487430),(1528,9445872513899069874364),(1529,9335178527112722612397),(1531,68726389743703),(1534,9076770979996407218326),(1537,262471701406067351385574752260),(1538,10810269458237556883522),(1540,4501505510174121058354),(1541,1013428677710069956),(1542,2515281263158676100723159224303636),(1545,74357793388417197140197542),(1547,52232909922324),(1549,8389156914),(1550,5704802357),(1552,9335133486711153532949),(1553,548872),(1554,117107988676675),(1555,170161456337575601869779096912309474443270),(1556,7248584771),(1559,6510272579),(1561,563017029805056045),(1564,1139543212715319489),(1567,9076811516241478590662),(1568,7382720599),(1569,869299194305052817),(1571,901207),(1572,9076770979996205965462),(1574,35738288988177),(1575,62129789599789),(1576,8892344075504718577857),(1578,72846340682231216505757705),(1579,9335137996365948010660),(1583,262472003526792244406432153644),(1586,1013428677710069908),(1588,7181492294),(1589,307043285808320561773151920194),(1591,52231030341649),(1594,508967236401635369),(1595,77380587354569826074599492),(1597,8892253978219376681096),(1598,46733271195701),(1601,269902968640626434002379194434),(1602,129757943210147),(1603,128108541542441),(1604,1107983376009314367),(1605,9076811514592278274198),(1606,712771),(1607,13429734148748914294845),(1608,9335137994716412084412),(1609,968378385436033174),(1610,91816133935174),(1611,4501446951832146714645),(1612,13429734148748914237484),(1613,9445872499604612448308),(1616,32040297616812779986280454),(1619,56630687858729),(1621,55531914567716),(1623,53332622811168),(1625,2150158273189152981948456065581074),(1627,68726859505751),(1629,56631426146372),(1630,4612176961917619044372),(1632,53330676531260),(1635,454899300049461268),(1636,1153060609606721729),(1637,1130524467044843668),(1638,1139534415213011092),(1639,76473819383094722090934476),(1641,53332488675393),(1644,1134986279256858705),(1645,125357547167876),(1647,32038674249289998237229062),(1650,1008926177124515936),(1651,262470492037476332790507159556),(1652,53332153065540),(1654,454892702778335252),(1656,12886081569),(1657,262472305979671137239970709570),(1658,67077793480783),(1660,32039855016569794759639046),(1661,82470956228702),(1662,712786),(1664,8892375584755768672420),(1665,454899299512557576),(1669,16845553758),(1670,29140346839060),(1675,1107991623152009366),(1676,26391030702085),(1677,309519165997544756919495245870),(1678,18611342114118500549486965647818752008),(1680,252559716803036370987714134020),(1681,532528),(1685,123158187999319),(1687,9445746397715535364256),(1690,1139534415213011077),(1691,999917878961815702),(1693,10133700628),(1694,3394583752918373408805),(1696,10773132750418941878293),(1699,2150190453584401461496005454520324),(1701,53330676531248),(1702,1319612968828518444),(1707,954843394345042007),(1708,68725986828341),(1709,1139490979067232343),(1711,1157564208629153856),(1713,16980295843),(1716,46733808074805),(1718,1153060609606770876),(1719,279807395833728110513388732462),(1720,62129655357488),(1721,55531042127892),(1722,6308732987),(1724,1035907085978312785),(1725,119688268305299409180672066),(1726,1139536064882180192),(1727,1139532214645293120),(1728,1783483730917580844),(1732,1085497268072390852),(1738,8388993063),(1739,515045322516465976012119834758),(1740,1035947774888738918),(1744,981897982156013608),(1747,14905446628856040955950),(1748,563000534983155748),(1749,56631627382820),(1751,14315123785353289572356),(1754,2150170653798176453410861072367660),(1755,980486293956976729561779175490),(1757,62129319952475),(1760,14647178704324095262724),(1762,1842018981268070406),(1763,67077793103919),(1764,51132458631176),(1767,14905532223640260059189),(1769,1157557610485874752),(1770,67074571862063),(1773,50583239565331),(1774,876631),(1776,139104060399804),(1781,74357830281905344559308966),(1783,74357424422003927749927046),(1784,9335178533710396661980),(1785,9335137994716478775460),(1787,1130531065322324030),(1788,67077793480751),(1790,55531041890345),(1792,15089819494550985646086),(1794,62129655259183),(1795,1044962114592628775),(1798,7121298993149788831904),(1799,2535563671855448907461402672087084),(1800,277331515939669825596911108140),(1801,901257829432690476438627319828),(1806,722987208486467894123423760388),(1808,37480611406062145702838309),(1809,9445602263833278513314),(1810,633898146602645627224366383278),(1813,14429741079),(1816,53329065574417),(1823,2535581006945413721473508165828671),(1824,116005389713495),(1825,122105677222655503794348064),(1826,56629412298759),(1827,26391030841351),(1828,2147647505),(1829,4362240017),(1831,508967235126427693),(1835,1153060608063275196),(1836,2150185501824687082370019671310342),(1839,139102718173331),(1842,139103053307988),(1844,16510115990),(1847,12684107808),(1849,14905478176593689354272),(1850,88859811116179601865359365),(1851,8117526762517664243845),(1852,1031444175731146949),(1853,62127776047141),(1854,277330607695589446404731625488),(1856,125358352932996),(1858,32989308690452),(1859,1040422779696635926),(1862,74357461319966529617059902),(1864,292763115857379348),(1866,1040422783521898583),(1867,9445872508951670259879),(1870,6308945987)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2690538 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x225c14e824b0fb5 0x1f1c3ea87d90006 0xe9c1c980590f96 0x1724330855f0b3a) (w 0x225c490820a8497 0x178c6d086610abe 0xe9c3c6824b0bca 0x92e330855f0b3a)) (q (w 0x5ec00180df130d 0x92c2be857f06e2 0x92e2af80590f96 0xb4e06f8cbd08f1) (w 0x1f2c0338b171155 0xfae12585f900b2 0x11e224ec93f1921 0x343401186ff1b5e))) (q (q (w 0x2584200843318d6 0x17242f5861f0c42 0x1f6c2b187c70faa 0x1643e580df182e) (w 0xdc40bd8986895f 0x131e06f857d0afe 0x1f6402c87cb095e 0x19c1f587db093a)) (q (w 0x17e412087cf0abe 0x1dc2125c0030496 0x166469b43eb8ce6 0x8b414e449d8952) (w 0xbbc36a82270d82 0x38743ed82ed05ea 0x195c01180cf055e 0xb243a483230522)))) (q (q (q (w 0xe9c2cc88870586 0x158c3e387d50756 0x8e00186610b0e 0xdcc0678523054d) (w 0xb1c23f847d0646 0x8c258865d08aa 0x19843e387d5093a 0x161c06f8c170a56)) (q (w 0x92c03380030a12 0x44a011c0590f96 0x37c01180f50fae 0x1f1400180590f96) (w 0x632011c06701a2 0x1b6c179845111d6 0x32c3c887231a36 0x19a4175851d0a46))) (q (q (w 0x34401c87db11e2 0x1f642b187c70faa 0xc02c87cb0b4e 0x8e12580670046) (w 0x285a068c71b178d 0x2794113c7c50d56 0x188c213843b0ee2 0x92e2fd82190426)) (q (w 0xedc012845b1b81 0x10cc240847b077a 0x1bcc24c81e306e6 0x346c3ed824b0dda) (w 0x1f2c28487c70faa 0x7ac113424b80b2 0x10cc21d88b70ee2 0x25bc30f87db084e))))) (q (q (q (q (w 0x14243e387d50496 0x145c28e87cf0bf6 0x8c3e9856300ce 0x2d9a0f5c0670a46) (w 0x89e19787d30bf6 0x17ec3958b6b05c9 0x1a8413b87c48497 0x10cc455855d1c0a)) (q (w 0x7a43e985fb0f8e 0x148c28e85170f9e 0x8c11381eb0662 0x7ac125856300ce) (w 0x7a601187d3044e 0x1a843ed86671be1 0x1f6419881eb9156 0x8c3e9860503d2))) (q (q (w 0x89c12087ce844f 0xdcc21883b6844f 0x17602e834484ef 0x1643e5841707d5) (w 0x324423987c5063e 0x19c28482410f9e 0x71a120c1e90fb2 0x1af41cf83bb0762)) (q (w 0x3740fb86ed0de6 0x392c0ad825f01ae 0x1f141038771132a 0x1f6428487c70faa) (w 0x71e3ed80590f96 0x33e40f580d718dd 0xef4203839f017e 0x1dc44ca84bb0776)))) (q (q (q (w 0x109c223844d1b42 0x1f540e3844118a2 0x89c03385090ac6 0x8c3e981e90fb2) (w 0x1f6c33480590f96 0x15d42e040bf8482 0x1d845b683730862 0x184496839f0432)) (q (w 0x142c28984dd0bbe 0xe7c45940618cd2 0x1cb41d8845b077a 0x32642ed848108f6) (w 0x22e41dd41c7925a 0x282420384010b2a 0x71c27084bd1c1e 0x1ba437687590dc2))) (q (q (w 0x71e17882f90b6e 0x2db4708840d0181 0x7ac196834283d7 0x23d42f7889909c2) (w 0x2fc35687c5038e 0x1f6c33480610f9e 0x7a43ec82270482 0x1643e587c70faa)) (q (w 0x8c3e980670ac6 0x147429183c68047 0xd4411782e480c3 0x8c29087cc817f) (w 0x21f43e5402380ce 0x1143b0406780b2 0x1f2c3ea80d311de 0x1814455404580b2)))))) (q (q (q (q (q (w 0x11ac08284b0838f 0x11446641e98cca 0x3012022c02309a6 0xbc0c6845906e6) (w 0x37c23c847d0902 0x1f1c3ea8045005f 0x1a2410c82ed0ac6 0x8c269892d0cd2)) (q (w 0x36841fe80590f96 0x13fc27e84ed0fb6 0x1f5404940458046 0x1f3c02c87cb0f8e) (w 0x10dc57f41eb808a 0x8c02287cf09a6 0x9062698afe844f 0x97e01180450f9e))) (q (q (w 0x1f144d484a70c6d 0x17e412f842702b2 0x17843e3878d0faa 0x7ac3ed82270fb2) (w 0x163a12fc0450f9e 0x1a7c31e863f1436 0x90402c87cb0a2e 0x1143e784d304be)) (q (w 0x89c3ec80cd0fa6 0x8c27985071b42 0x7ac43e87cd0fb6 0xaf2011c0590f96) (w 0x8c472c404581a6 0x7ae0af8cc10692 0x220c56182ab1ae5 0xcb44df805d0a7e)))) (q (q (q (w 0xce43e387d50fae 0x1643e5833d16b2 0x89e33e80230fa2 0x1f2c06980df0489) (w 0x1f0a118c02300b2 0x24f43368e0519ea 0x35ca120c5cb0cd2 0x190c29a818b0056)) (q (w 0x89a122c56b0ae6 0x1f6c3bc82d7097a 0x1f2c01187d10482 0x97e3ea87c700b2) (w 0xa766b782571a45 0xa747028d4d0489 0x16741c98952853b 0x15ac1228559052e))) (q (q (w 0x34638080d0848b 0x198412285cd0c2e 0xc9c44785f90fa6 0x1f5414e86710182) (w 0x1643e5848f0f8e 0x31aa122c0230fa2 0x9840348625086e 0x277c113429d8b9e)) (q (w 0x1de412f829d048a 0x9043ed86150b6a 0x1643e580230fa2 0x245a113c7d50f8e) (w 0xeda120c0d302f6 0x10dc55184d50702 0x3643ed80390f9e 0x35cc01582410536))))) (q (q (q (q (w 0x15cc31e864319ea 0x1f1c3ea856b00d2 0x1f4402c87cb0ef2 0x36611387c50046) (w 0x90601187f30fa1 0x362122c297079d 0x36611387c50482 0x2ee2070c0e10545)) (q (w 0x12041e3802b0556 0x175c2ec84cf15ae 0x13744968899133a 0x1de43e387d50fb6) (w 0x1643e580230fa2 0xef402586b6844f 0x62c36482770daa 0x906015845b163a))) (q (q (w 0x2674267894b0432 0x15ca12fcad7123a 0x135458e86dd1a82 0x294c34c427789b6) (w 0x2cf214ec6670c7a 0x1d3c70942a38432 0xa7445886ff04ee 0x2b5c33e84d309b6)) (q (w 0x120213bc2a305da 0x97e33e827704be 0x22c213bcd3d099d 0x15cc2b78b1d0c7a) (w 0x22c458e856a854f 0xaac23f863f0c86 0x97c13b84db054e 0x97e56b867d0546)))) (q (q (q (w 0x1c6c31e852d178d 0x2c7438081fd0ad6 0x1e143a942a789b6 0xedc2b583990bba) (w 0xa9c45884290c7a 0x151458e42d789b6 0x61c16b891d133a 0x1f1c3ea8aa90f92)) (q (w 0x8c3e88ad7091e 0x252a0c3c0590f96 0x24744ce84810482 0xa74458424195ae) (w 0x19f412084d3054e 0x14b4068424195ae 0x18f426d829d9162 0x2b5c0fe856b00d2))) (q (q (w 0x90610b8240854f 0x133c5a9863d0539 0xa9c120856f1b56 0x2b5c12f8187063e) (w 0x1de424787c70faa 0x1f2c06c80230fa2 0x61e113867d00b2 0x1f2c1f482771ad1)) (q (w 0x8c3e880590ef2 0x1c840028d72844f 0x15ac0258bc70c86 0x1b241db83bd03fa) (w 0x123c3e587c7044e 0x8c3e880590ef2 0xc7c4764005877e 0xdfc3ed86a709fe))))))) (q (q (q (q (q (q (w 0x8c3e880590f96 0x61c3e780d90fb2 0x28743ef4005800a 0x3745cb89fc844f) (w 0x23f47258b5b0483 0x43c22c8d1c84ef 0x2d6c120810308fe 0x40e2ad8cbb1b56)) (q (w 0x11fc08a80270d29 0x1f6c36c8db6821f 0x374118818b0d2a 0x1dc40b18103021e) (w 0x3643e387d504ee 0x32ec00281870f9e 0x1f2c6d582170ab6 0x1f4402c87791692))) (q (q (w 0x1a5423f41038046 0x1f5408180df01c2 0x1643bc87cb0f8e 0x8c3e8855b000a) (w 0x9c1d2895281c3 0x1b7438d83cf0002 0x32ac22c83c70e02 0xffc4a941038c86)) (q (w 0xa5c0c5410f877a 0x85c081810f004e 0x1f543218cab0ad6 0x1de424787cb0f8e) (w 0x1401187d100b2 0x1f1c122410381c2 0x1f446b9802b0ef2 0x8c602c87cb0046)))) (q (q (q (w 0x159436582ed057d 0x21743ed87790462 0x34c0c387cf02f6 0x8c3e881031ae6) (w 0x3643ec80590f96 0x62c31e89bc8463 0x43c1e386dd079e 0x21743ed8a750462)) (q (w 0x1f1c3ea817b0056 0x1f3c06c87d90ef2 0x35cc0698005030e 0x1f2c01187d10206) (w 0x14447e410f80b2 0x35ec3cd871d074a 0x1a9c18f869a8317 0x28405183488463))) (q (q (w 0x2840c589528143 0x1c743988bc7087e 0x28653a8d7b0e02 0x28e4328457076d) (w 0x8c43ed80570142 0x134c08785730b92 0x1f1c3ea810308f6 0x1643bc848f0f96)) (q (w 0x3643ec80230fa2 0x38400281870f9e 0x19fc154890e800b 0x1f24554897d0aca) (w 0x1de43e582f70d96 0x1401187d100b2 0x1a9c27f835680af 0x1f2c00280570fb6))))) (q (q (q (q (w 0x8c3e880590ef2 0x61c3e780d90fb2 0x1ab45108226800b 0x1f3c0b280d90fb2) (w 0x1a0c2404057830e 0x37c2a0856b0143 0x21ec19182cb0a6a 0x142424f84a10fb6)) (q (w 0x1de43e58b6102da 0x1ab401187d100b2 0x15c0b280d90fb2 0x61c3e780050f8a) (w 0x81c21387dc80af 0x11046d08525047e 0x8c3e880590ef2 0x1f1406c87d90d5a))) (q (q (w 0x15c0c387cf000a 0x37c1fe8846800b 0x1f6c6d085d70aca 0x13b403484cf0902) (w 0x15c00284d309fe 0x1de43e587c70faa 0x1f3c01187d100b2 0x19c3e64005830e)) (q (w 0xe340644005800a 0x195446540238026 0x1a5c3d58cce80af 0x169202cc4f715f2) (w 0x102a033c0730d86 0x1a622b86030a3e 0x2d5206cc92b0009 0xe02070c243006e)))) (q (q (q (w 0x961de83b7004a 0x51a081c79f00cd 0x2762087c523012e 0x1fec3538be70cce) (w 0x93c48041478072 0x178401c87fb0996 0x12942848146830f 0x61c5b88147888e)) (q (w 0x1a9c27f8be70cea 0x98c0aa877c830f 0x19dc0a38b710996 0x1a9c3d28be70cea) (w 0x61c2f080390ff6 0x534737414789fe 0x51e01c87fb028e 0x51e0a384ff1921))) (q (q (w 0xae20c3c3890599 0x664002418b8cb6 0x89e21b8a0a8333 0xe3a11fc2d116cd) (w 0x11a40b08b5d07b2 0x158c6fe88310a0a 0x2a543bf82ed0a9e 0xf8c24c42418306)) (q (w 0x9165b481d48487 0x98e2eb83151691 0x1814301843d12e5 0x9de33486a110f6) (w 0xf6a14bc5ad1145 0xef214ec5250a4e 0x1534010842700f6 0x2eec3a886ad0e72)))))) (q (q (q (q (q (w 0x172434288f509a6 0xa741c684b3190a 0x24d4334836906e2 0x315c3ad836902f2) (w 0x5e6202836f126a 0x25641c98665187d 0x141b88385053a 0x24d41b481790b5a)) (q (w 0x1e6c70083c6853b 0x2caa153c30314ea 0x2ea4725847f08b2 0x35ea153c2a70f82) (w 0xe43ad879b0396 0xe7c18182a70ea2 0xf7417e83b907fe 0x1fc14e874d071a))) (q (q (w 0x16b42d380050ed2 0x1d1c031893502f2 0x14ac1b4837106be 0x12cc1ae893482f3) (w 0x1e545dd89e4853b 0xe441c78369053a 0x49c5ce429d82f2 0x1f043538059199a)) (q (w 0xe441c784b3053a 0x1661b4893502f2 0x1d1c238852b0269 0x2143ad83dd06be) (w 0x1da209ac0590ece 0x16b42d38005194e 0x1ec20bcc371126a 0x25641c9839b17aa)))) (q (q (q (w 0xda40ba8371000a 0x340402c876702f2 0x24d41b48175080a 0xe3c02c876702f2) (w 0x4d41c7429d826a 0x5e447b8c84826b 0x1e546ad875b1776 0xa7402c876706d2)) (q (w 0x1643b38d57026a 0x4d63a2804c80b3 0x1e540af89ab0691 0x1dac49a824f0512) (w 0x38920bcc36900b2 0x5e41c78e810792 0x17241c88201126a 0xdc41b487691692))) (q (q (w 0x2d6436041798e96 0x177458e874f0a16 0xa741f185d2853b 0x1e540af878f1792) (w 0x18c49a81790d52 0x85c2ad835f0e8e 0xdc43b48b491b56 0x1dac3a583690f82)) (q (w 0x1da409a800500b2 0x1643b5874b06e2 0xa9e3548a5682f3 0x1a84558835111fd) (w 0xa9c3ca832d1a96 0xe3c33388b107ba 0x5e42c386611696 0xd7c3a38063126a))))) (q (q (q (q (w 0x1dac3b3839106e2 0x5e61b487c100b2 0x25640028c550771 0x168459183930042) (w 0x10141b8836f126a 0x1643b5836902ea 0x1d8c10c8b26854f 0x2bc42b984510d7e)) (q (w 0x13459181830fc2 0x198415385ab000a 0xdc43a38063126a 0x1dac0bc874b0ece) (w 0x5846cb42d780b2 0xf241fa83690402 0x21c2100c9350516 0x1bdc38083038bde))) (q (q (w 0x1e3c5dd834904da 0x8043a8433d82be 0xd7c3a38063067a 0x36ac10b839106d2) (w 0x32ec7408b490bae 0x2c8c010838f0ab6 0x1dac3a5876906e2 0x1da409a800500b2)) (q (w 0x1dac1b8817905ae 0x22209ac74b00b2 0x300a044c0a708be 0x3f4288851b07f2) (w 0xd7c3a380a782a6 0x1dac1b883dd19d2 0x4d609a838f00b2 0x2f1424082ed0089)))) (q (q (q (w 0x37c240404589ba 0x1160bb84dd008a 0x270c0af8b350ea1 0x8c00283f11752) (w 0x24d43e08df30bc2 0x1643b5840506de 0x1143a68369026a 0x1dac20283710e9a)) (q (w 0xa9a011c36900b2 0x4d449a85a70cc6 0x108c72286c4808b 0x1c9c15e80d501b6) (w 0x137c26b82ed078e 0x19a40f3892d11ea 0x1da40bb85c901a6 0xda402c876b008a))) (q (q (w 0x1d1c1af8371080a 0x8063328c8882f3 0xc4407a8795039e 0x5d40bb8533135e) (w 0xda401180590ed6 0xaf41768899000a 0x5de1b48177080a 0xf1c26b866b0b2d)) (q (w 0x35406d86c50eb2 0xe5c1cf843102ee 0x329c4ac82fd0ece 0x5e464285ad000a) (w 0x24d406980450ed2 0xdc41af874700c6 0x4d42b180590ed6 0xbf4002404586d2)))))))) (q (q (q (q (q (q (q (w 0xf4c64283e30b5a 0xbec179892d0b92 0x1d1c03189351376 0x4d41b4856306be) (w 0x5de02c876b06e2 0x5e617e85331385 0x1ac08c85330779 0x142d6828b03c2)) (q (w 0x101449a817702f2 0xda4591802102ea 0x1643b58371026a 0x1141b4802313a6) (w 0x30e40ac8794808b 0x24d402287c10bc2 0xda4011835f0e8e 0x8e02c876b026a))) (q (q (w 0x11c47328b3316b9 0x1e545c1876b02be 0x1d9a022c0050046 0x1e52022c045010a) (w 0x1143a68ba90bea 0x13ba022c75b000a 0x15ac226828b0b92 0x392c31f86430042)) (q (w 0x1d345d483791ae6 0x24d45c186a7065a 0x16601180c90e96 0xa7209ac78103f9) (w 0x142c5734177977a 0x15ac1da879c82f3 0x2f245a7813502ee 0x16ac3b4855b0f1e)))) (q (q (q (w 0x1ac03a828b03c2 0x44c08c8021008e 0x5cc03189351c96 0x1643b5815f02ea) (w 0xd7c3ca80450e8e 0x1d6c01180c90e96 0x1e847328b5c808b 0x8c02280d31752)) (q (w 0x1163ad8d630eb6 0x14ea02ccaed1269 0x2e545a78bc902f2 0x5e62ad815d0872) (w 0xa2435483191731 0x16ac3b481790042 0xd7c3a3893500b2 0x1dac01180c90e96))) (q (q (w 0x1663ad80450072 0x24d435483191741 0xc2c0698e3082f3 0x24d435480231cca) (w 0x143d080390ed6 0xc2a0bcc1790042 0x1640bc41cf8a0a 0x13202cc0450eb6)) (q (w 0x15020bccba914e6 0x5e446e837904be 0x1d1c031805910fa 0x8c064874b06be) (w 0x11401c876b0672 0x34ec25840458eb6 0x14a432580d302a6 0x2143b38cc9039e))))) (q (q (q (q (w 0xf441b6836b0046 0x24d4354804507ae 0x1663ad80390ed6 0x1db2064c0850eb5) (w 0x3243b3875b0046 0x1da406a810282f3 0x146c4817b1386 0x24d414b85e10b06)) (q (w 0x8c1af836f0e8e 0x34c282848a8207 0x2d245c489a4839f 0x2f245a781771b4e) (w 0x20620bbc55b0f1e 0x7ac0bb8d990b56 0x4640898005008e 0x18c081874b1386))) (q (q (w 0xdac1af836f0e8e 0x24d40af83cb07ae 0x3243b38b830ed6 0x5e40e780590ea2) (w 0x1d6c022836d07a2 0xd7c0a140478046 0x166023874d0e8e 0x1d2c064c37906ad)) (q (w 0x8c06f84ff14ce 0x1643b589350d4e 0x1663ad80470e9a 0x112081c87d10fd) (w 0x3bc39a4045803a 0x5e6076824682ef 0xa320f5c44d0945 0x13fc11842478896)))) (q (q (q (w 0x97e0b082748463 0x384213ac2990589 0x8c3d6428d8b72 0xa762dd88fe852f) (w 0x2fa153c5b916d9 0xbdc2d840bf8466 0x27610c809c8467 0x6f2162c4dd0f35)) (q (w 0x19a46ea41bd88ee 0x1a61d0806885af 0xc22185c5d117a1 0x156c02443098d52) (w 0x9ee13d80048093 0x1213ec27d0009 0x64c002427f84fe 0x6460c880048327))) (q (q (w 0x12138c2710009 0xa240024287850e 0xcf62d680048513 0x121abc5a90009) (w 0xa2c002435d8b56 0x9ce13980048517 0x12041c0830009 0x65c00240818102)) (q (w 0x6d60da8004832f 0x120dbc1b70009 0x65400241bb8376 0x66e0cd8004832b) (w 0x120dcc1b90009 0x77400241df83be 0x7960f2800483bb 0x692002c1e10009)))))) (q (q (q (q (q (w 0x7240d141a58392 0x7260e485b48347 0x22320f0c5b90829 0x12c407a811301a6) (w 0xf5c0ec866506d6 0xdb41e5804707a2 0x1640a8875b008a 0xda428489d886d3)) (q (w 0x764332865f0cce 0xf2c02383d107ae 0x1141b6836f0532 0x4a414141d980b2) (w 0x1d44354888d0922 0x1643ad893503b2 0x24bc3a84059808a 0x5443b58a490253))) (q (q (w 0x3d408b814d02a6 0x24d433284ad00fe 0x4a20ecc36d06d6 0xd6c08b8151029a) (w 0x24d407a84b900fe 0xe2416541298e9a 0xe06486805886d3 0xd6c06f89670231)) (q (w 0xe043a8836900fe 0xdac09484b10a12 0x1d340ec805906da 0x4a63328935067a) (w 0x14dc67241d9899a 0x2d74233850909a6 0x270c07a80d30962 0x7643a88151022e)))) (q (q (q (w 0xf2c1b6836b0046 0x1fc33283d107ae 0x76649a8129067a 0x119c25980f30909) (w 0xbec01d88f481e7 0x1aec22f87268703 0x1cc08b8999006e 0x3cc6728153070b)) (q (w 0xd7c3a3807f03b2 0xf5c1e5836d0046 0x24d402c833d07a2 0x6642c041298252) (w 0x16414b827883b3 0xd2c001876884f3 0xbe43cb874d09c2 0xcb449688f505e2))) (q (q (w 0x1641af82790ed6 0xdbc011857d0b92 0x199413a42798252 0x24d44ad81d10352) (w 0x8c1b7858102f6 0x9e43a8807f0252 0x160411281a284f3 0xdbc13c82258afa)) (q (w 0x168213cc1290046 0x1da4330838d8376 0xe3e094836b06de 0x145c3b580f30905) (w 0xf441b688ab0d3e 0x8c09481d90cd2 0xe4613c805906de 0x1d1c04989370ed5))))) (q (q (q (q (w 0xe8602c893506be 0x24b467282fb0aed 0x1042e480f311ea 0xcbc3a883a10e9a) (w 0xf2c1b6835f065a 0x4a40ec83d107ae 0xe3c02c836f0046 0x1d42020c39104f2)) (q (w 0x30fc3a682050742 0x4a40ec836b0cca 0x142402c836f0046 0x1044e0887b0ed6) (w 0x792020c27900b2 0x3dc21140f38512 0xfe302803e8253 0x4fa13cc3331c19))) (q (q (w 0x7bc3b580590e8e 0x4fe0b9836d0046 0x7be6d4890b0565 0x1a1c26986411389) (w 0x5ec2c185c90d16 0xcf40ec41ef83de 0xe36331838c83b3 0x1d2c0208e2b06b5)) (q (w 0x5cc2c0438f9bfa 0x24d4020c33d0082 0xe3e1c7836f0046 0xde40fe80a10a81) (w 0x2846b4439181be 0x28606f82d30ad2 0x19a449682a511e9 0x14d4050856d0ad6)))) (q (q (q (w 0xe3c3a580590143 0x114402789f0854b 0x60c4e386bf174a 0x23143b442d380fe) (w 0xbcc15585a703a2 0x1d2c0f7822505f6 0x270c4d780d505a6 0x24d43a3835f00fe)) (q (w 0x1cc231836f0046 0x7be02c82a50e9a 0xe3e3a3835f08a5 0xe3c2148bb50775) (w 0x45c4cc82ab0606 0xe860c480590232 0x108c18180370e4d 0x1d1c1af80d50556))) (q (q (w 0x3dc3d7430380b2 0xe3a1dec74706be 0x44c1de853709ae 0xc0c01b83bd80b2) (w 0x15b20c4c3a10312 0xac415986450d06 0xc0c0698b5c8607 0x1d34011853b09a6)) (q (w 0x1643db8189054a 0x108c1c781168743 0xe3e39380db01aa 0x1d1c1af84d70606) (w 0x10a402c87b70312 0xd7c1c741898742 0x23041de43038e8e 0x14dc28583030232))))))) (q (q (q (q (q (q (w 0x1edc1d084290312 0x1043a5418980b2 0x8c49a81ef0312 0x168c73e404186de) (w 0x1020c4c1d503a2 0x12cc605404182a6 0x1d3423180410ed6 0x26ea020c023054a)) (q (w 0x3fc4ae41d585ee 0x220462f828d1cb2 0xfa4323829305ae 0xabc15982170cfe) (w 0xd7c17b81d50466 0x1d9c02c80630e8e 0xcf42fb40ff8082 0x93404786390c6e))) (q (q (w 0xa2422681eb0162 0x1ac03f8021048e 0x44c08a814d029e 0x3fc3a886ad01fa) (w 0x1d9c02c867d126a 0x2efc60140ff8082 0x125c1ba8643072a 0x5c401082070a12)) (q (w 0x1d1c1af80fd0a36 0x1043b38059126a 0x24d435680db0e96 0x9a43b441d581fe) (w 0x16042c1864d0c56 0x11541b6817302ea 0x59453481d50916 0xdbc01189350d5a)))) (q (q (q (w 0x3fc06980410ece 0x4ac13b80ce82e7 0xbdc44c88f507d2 0x2bc419e857c8257) (w 0x26f410b82130e96 0x17241f485190256 0xbdc334889911ea 0xd7c07f81730ea2)) (q (w 0xdbc01189350e8e 0x1d9c295847100b2 0xda07fc4f90082 0x5ac053c0a702a6) (w 0x1d1c1af86690a1e 0x1d9c07f876b00b2 0x10446d40ff8082 0x1d42020c0ff0e9a))) (q (q (w 0xc8c16540ff899a 0x10428486690d46 0xdb2095c66500b2 0x199409584b11cd2) (w 0x4ac734836a8257 0x4ae332811701ea 0x348c0b9c3511549 0x1d1c33481f7137a)) (q (w 0x7643a5805900c6 0x10449a802306de 0x1d44095807f00f6 0x18c356829e80c7) (w 0x1ec010828b0082 0x18e49a812b00fe 0x53c01083111741 0x1ab40318041126a))))) (q (q (q (q (w 0x5440314021926a 0x2c62010c0210ea2 0x104010876b052e 0x4ae46d806380b2) (w 0xdbc1c689d306d5 0xd74095874d0082 0x1b3c0e64175926a 0x2f2c5eb8703078e)) (q (w 0x2efc4a084e70776 0x1d1c1af839b0f6a 0x1da42ad812b0082 0x18c3b3805902ea) (w 0x34c07a891882eb 0x1fc02089c3022e 0xada0e6c66302ea 0x278c16c892f027e))) (q (q (w 0x5340a88751066a 0x18c49a8663039a 0x10414c812b0e9a 0x2f5c0c28ce6827f) (w 0x156c4eb87b500d2 0x1fc104813f0ed2 0x1d9c02c874706be 0x1663a5817500c6)) (q (w 0x1eec4e181ff022d 0x329c07f807f02a2 0x1d341af80030ed2 0x10402c81d90256) (w 0x1d9c49a802306de 0x58c53e402380c6 0x166045828b0083 0x36c08a80270561)))) (q (q (q (w 0x6ec1ae8004804f 0x52a07fc28b000b 0x4ae42580fd1456 0xd601a888700c5) (w 0x21bc031c82b02b1 0x4d61cb8134827f 0x1a940a5c5231819 0x32c300863f0cde)) (q (w 0x1ac0dd81dc82eb 0x17ec0bd8a4910d2 0x35d411f898d0276 0x37c0ba85c30526) (w 0x834191882b10de 0x215c49b88730666 0xa1c1a981530f82 0x5d6404814d05da))) (q (q (w 0x2542d786130255 0x2c405481950a92 0x6e404081e503ba 0x4bc073811b008e) (w 0x20f427c8e770266 0x23c191825f02ea 0x54c42b89370666 0x534176828706a6)) (q (w 0xafa023c7c11012 0xa640c88a870186 0x215c49b80470842 0xd4c199808f02a6) (w 0x53417687c1050e 0x53c3c440479012 0xcf431a4047808e 0x19d418c8d6c812b)))))) (q (q (q (q (q (w 0x9fc139820a8153 0xeb4032876e81cf 0x2b2032c38d0666 0x35c202ac0b100aa) (w 0x1bd4271826b0ba2 0x2b637986c10e86 0x2c40da808f04f1 0xcca095c28703ba)) (q (w 0x47c0114175811e 0x47e0e081c50416 0x4044538b7f0ba9 0x148467e8b57160a) (w 0x1a74439418596c6 0x73622e86488383 0x3f444980270201 0x19a417583d50dda))) (q (q (w 0x7562908b0516ae 0x76624782290799 0x6140f5c1bb1045 0x17ec01381d90382) (w 0x75407e8c471126 0x123c30a85211d3a 0xc8c32d8e8c804f 0x3a1c07a82c30592)) (q (w 0x39d20c2c6630376 0x1b8c080800100ee 0xabc015818c80ef 0x1ba4179829308a2) (w 0x66c0ef41018dae 0x75619680ce8383 0x251c47981db1c7d 0x7be33485fb1756)))) (q (q (q (w 0x7fe0dc81070585 0x2002103c2f51569 0x13c69040118022 0x230408a82951a8e) (w 0x271c03f818319da 0x18740298942809f 0x19146a3856d1a42 0x36c06a89c700fe)) (q (w 0x60c578825d009e 0xc8c0fc887a8427 0x222c1ac8cf50f22 0x215c35786690b96) (w 0x84c54b82ed0482 0x1ff402780d302c2 0x2bc4127826504ba 0x2144409807f0d7e))) (q (q (w 0x60c42a8a950efe 0x35414a82b08427 0x12c0288114842f 0x8a65f78bfc8097) (w 0xd5c2af819b1359 0x121c47c82b88337 0x8a623182288467 0x234a120c3df1655)) (q (w 0x7543fe41998332 0x91e1798e8483ab 0x108a0e3c32b038d 0x171c6da42698f6a) (w 0x2824350889d114a 0x9d213bc6690ab6 0x9e618782d9036a 0x11600980190089))))) (q (q (q (q (w 0x6de1ae81b71bd5 0x5400d801f0041 0x2c3a010c4fb09d6 0x39c2be8c57117a) (w 0x22d45f382e30ca6 0xcf42f0867d008a 0x39e2938926808b 0x9cc2ac8a530c65)) (q (w 0x9fe1ae860b036e 0x35a214bc0390ff1 0x22d453382ed06e2 0xa8c5a8429f81be) (w 0x7f424084591976 0x24e4500855b0a82 0x19f406f829f0ffe 0x20f214fc7f50c2a))) (q (q (w 0x5401142a58d02 0x2e7400ac01f0036 0x6e2598a1d075e 0x191c22e896d1805) (w 0x9f4115401f90ea 0x226a13ec195011e 0x1b0c72142b78322 0x50c41742d98be2)) (q (w 0x41c3b242e3901e 0xc7415b43038372 0xc3e1088650856f 0x218218ec4bf0981) (w 0x87c434433d8a82 0x24404c8546843f 0x151a048c055015e 0x24604884490886)))) (q (q (q (w 0x44c13080750be1 0x5441a283490232 0x17c4211811684c3 0x83c06a80db0dda) (w 0x54413083250652 0xc960bb82be84c3 0x1452017ce0f005d 0x17b413e4359885a)) (q (w 0xd7e1438c4284fb 0x106411583ef089d 0x932115c08f0162 0x17c2cf85a10756) (w 0x9361bc829a80bf 0xbdc0a882610689 0xa6e0d78e4684c3 0x10ac03883990775))) (q (q (w 0x2c0c1ac852e80e3 0x188c0e48e0686b3 0x10ec03e89e11286 0x17b44c7407d84ce) (w 0x3820cfc31f033e 0x138414640e18f6e 0x1a12133c6890d0e 0xd2210cc6890432)) (q (w 0x114a1b5c25905f2 0x117c4d780370f6e 0x1fc1c2436d82a6 0x1ec456436f82a6) (w 0x2040418934870b 0x1b0c6d387f6871f 0x46407d80f700ea 0xb621cace910226))))))))) (q (q (q (q (q (q (q (q (w 0x1d4748811301ee 0x3de089811901f6 0x7400980190045 0x6621183b88027) (w 0xc200ec06b03b9 0xa9c2e242d981da 0x22a44e141ed83da 0xb4c387439980fe)) (q (w 0x1cc08b80d501f6 0x2d721d0c07f1386 0x3ec08543ad9cf2 0x54c08c811701aa) (w 0x23f406d86ba8217 0x1bbc37a826d1c96 0xca41a4820f1b02 0x83e0a882f7068a))) (q (q (w 0x85411a88c51941 0x2bc41a38d1905a2 0x270c1328ac513c2 0x2f605e811c842b) (w 0x10a408ec3b50361 0x209c0a141b18a72 0x50e5af8b1b1076 0x6c211ac83702b1)) (q (w 0x1d4037851716ae 0x6c606f85c10232 0x1ef211ac80b0469 0x42c0708423052a) (w 0x21ec26b82390e4e 0x28d441e8669114a 0x32bc4058837160e 0x4c29c84290a6e)))) (q (q (q (w 0x1dec11a87f902c2 0x50c0d88517172a 0x42e6ba8c7c81c3 0x103a070c15301c1) (w 0x2cc40ac41438542 0x8fe11f85c28363 0x806148820111cd 0x562136c1591011)) (q (w 0x5f417f429583b6 0x282454f88b685a3 0xabc16882b085ff 0xabc71082b085a3) (w 0x2f605e81488653 0x5261d2834d0e35 0x131a04ac5e10129 0xe962af85a70bc2))) (q (q (w 0x21a033ca8f00cd 0x20cc666801b024e 0xc8413e43af909a 0x1a9c093801a84fb) (w 0x52043cccd010e 0x1a9c201812501ce 0x1ff426e880881cf 0xbec4b441258ff2)) (q (w 0x4bc0628132824f 0x654115808f071e 0x584143835f0666 0xe7c16a40c58026) (w 0x9c45bb412f872e 0xc641448e22832b 0x3ca115c013062e 0xc1405881b50c5a))))) (q (q (q (q (w 0x97c73b808b0106 0x20e009828902c2 0x22e29285270fc5 0xa1c0ff817500a9) (w 0x19e40e040558026 0x221c2cf83a70046 0x157c0dd838d117e 0x6ec5f540b18cca)) (q (w 0xdec2a14175910e 0x2c61ab80b08383 0x24da0ffc41d090d 0x13c400a42718026) (w 0xbec37642d58a06 0x2c9c0e9432185e6 0x11641b982a6871b 0xe9e23e84810d0a))) (q (q (w 0x118c1c7810502e9 0x31920bac6650966 0x4c10543b581a6 0xef600987a88417) (w 0x28fa182c0130609 0x4c47443bf8026 0xf2e0098a348793 0x244a1e8c01316e9)) (q (w 0x4c19943d38026 0xc36009830c8667 0x1ca21ebc01308d9 0x4c14743d98026) (w 0x97e009825e851f 0x129a1c4c0130711 0x4c13a43db8026 0xda6009836884eb)))) (q (q (q (w 0x61a032c01300c9 0x4c09541878026 0x47e009811e8257 0x6a009c01304f1) (w 0x22c073401b82ca 0x1dfa073c4b309ee 0x2fc0e9427984be 0x1b9442641ad835a)) (q (w 0x7ec307806487d7 0x198c0dd8c130b3e 0x1da032c55f06ae 0x2bc203bc6ed0a42) (w 0x7ee03f81150556 0x157c0dd83570b3d 0x14140ca830c87df 0x332c12d41958632))) (q (q (w 0xf6099819b007a 0x14da090c1210045 0x118c465419b8a02 0x212c02b8cc884b7) (w 0x4ca02bc0d30ff6 0x118c01e848b19b6 0x14c348403d8a0a 0xf601e854e87e3)) (q (w 0x21a21fac2111c9d 0xfe60ec850f030a 0x21021fec5050221 0x10063fd884300ca) (w 0x12e037804b0775 0x4aa201c5171301 0x1e1c2138161071e 0x5ec28b8b951326)))))) (q (q (q (q (q (w 0x21244438403055a 0x219c0dd866307f2 0x89c4c9412b900e 0x101633e86af04be) (w 0xac40bd801d0231 0x2745728b5c803b 0xa1c00e80d30556 0x2c1c657822709a6)) (q (w 0x54c28b89931632 0x384201885f0256 0x10141fc88490162 0x219c40386630376) (w 0x2c4032409d9636 0x2c61f28bc680cb 0x39cc2d985130e3e 0x10dc55088c717da))) (q (q (w 0x562095c15f12e2 0x2745af812b104e 0xe7c03783ba813b 0x145c68589ca8257) (w 0x15401184770ac2 0xc640b08469018a 0x109c11386650a0a 0x21cc42480e11326)) (q (w 0x2c6c40384050e76 0x2d7c48f81590b0e 0xa4400e409d813a 0x1dfc07a82870592) (w 0x6ec33181131c92 0xdc452c877e818b 0x141401e8b5d02c2 0x215406980df1062)))) (q (q (q (w 0x2a1a01ec3190a9e 0x23c15880230522 0x774199817b0326 0x1dfc143838f06be) (w 0xf4062814d029e 0x6ec2a788870632 0x53c11e8170807b 0xc8412f877f00f6)) (q (w 0x19a457085cb1bf2 0x213401e86af10ae 0x2154409885100ca 0x35453186ec807b) (w 0x81c177825701b6 0xcb44df890101ee 0x3de4098851018b 0x27442a803d0ffa))) (q (q (w 0x213c01e87fd02a2 0x147467d403d813a 0xeec07a83e7025e 0x29640b88e490c3e) (w 0x64e2fd843b00f6 0x7a40d4838f03c9 0x16c28482e50b5e 0xccc46486a104fa)) (q (w 0x58402dc35f0646 0x64c3bf82870632 0x161c40988510a9e 0x64e3fe88550bf6) (w 0xb040f2cb1703dd 0x7a64098bab128e 0x1dfc18c828700b5 0x153c0c9814d029e))))) (q (q (q (q (w 0x161c3fe81e910ae 0x215202dc8550bf6 0x16c0a8805b01ee 0x2b9a01ec09d007a) (w 0x266406f850b0a26 0x2cc44e18bed1276 0x1440a4405b80fe 0xdc44ac8bb700a3)) (q (w 0x26bc0698c2116ba 0x21240708b311386 0xdbc4398153083e 0xf45af8b311636) (w 0x2d7c0a9805a813b 0x16c598836e80b7 0x1bb202dc03d16be 0x1a7c198858d0ae2))) (q (q (w 0x14343378ab1160e 0x25641cf812f0d7a 0x34c06a8b5d06e2 0x1fc03989c31332) (w 0x38428281531662 0x3de5af841f1092 0x16c07b836f10e5 0xf45988b5f013a)) (q (w 0xbf41ff805080b7 0x14145ae837112b2 0x45c06980df1062 0x28f403f8b311386) (w 0x1aec2ea40518a9e 0x2c142ff866f12da 0x4ec35286a311ce 0x48c258409d8272)))) (q (q (q (w 0x256464983930542 0xdc4174811f0666 0x4cc5ae812d011e 0x157c04e811501a6) (w 0x11a41098477109a 0x1fc598850508c6 0x198403e877f10a2 0x53442a884f0a9e)) (q (w 0x3de3fe831900a2 0x20c408fc09d06b5 0x214459880f70247 0x54442b805110aa) (w 0x16c42b803d00a2 0xf1c2848dba81ef 0xe5c21984b117ca 0x256417e8393073e))) (q (q (w 0x14142318b5d06e2 0x34c06f80f51062 0x199403f89c3022e 0x64e2a78b3110a2) (w 0x2564097851d1b75 0xff45ae843306e2 0x141404e811501a6 0x21440c9854f00fe)) (q (w 0x215442b80f71662 0x64c091803d00b6 0xf4598885701ee 0x3de02d885110aa) (w 0xe8407d85ff0291 0x37c24781238282 0x1fc08b88511386 0xaa40e641499662))))))) (q (q (q (q (q (q (w 0x8dc6908169078e 0x52441f84110f76 0x270c08b80d505a6 0x19a44458b3100e6) (w 0x23d20a4c85100fe 0x229430b861b03f6 0x25641c984b10a12 0x118c5ae811106e2)) (q (w 0x44603f811501a6 0x1c5436183f103a1 0x10bc34486f10556 0x11dc08841699662) (w 0x3540b484d305b2 0x27406587ed022a 0xbac03f8b3108e2 0x198c0a488510cd2))) (q (q (w 0x2154109884d109e 0x94c53f8dc68223 0x47e598811e8327 0x20c40888027107d) (w 0x21544288149023e 0x33cc22b89428223 0x3540b484bd025e 0x2cc403989c301be)) (q (w 0x251c09e866900fe 0x64c0888a2f1756 0x3dc33482eb1116 0x1fc02d885510a2) (w 0x94390403d807a 0xf344344025978e 0x123420d828e80b7 0x5408984f501a6)))) (q (q (q (w 0x30fc5fe852701ea 0x77207bc4b313e6 0xa1c44381bd15a2 0x21a43c489ef0376) (w 0xedc03583711706 0x3dc1c989e90776 0x44623184b30cca 0x118c25983b50225)) (q (w 0x221c04681bc8293 0x6ec0b381750156 0xe443487890756 0x3d46458c49002a) (w 0x10ec33280f70292 0x118c2598111084e 0x2340628010811b 0x184c27c81fe811b))) (q (q (w 0x12cc01c88690157 0x107207bc01108c6 0x54407b41118c26 0x23601e808d007a) (w 0x3de1878e7b0565 0x3dc08585670dd9 0x33e45e340f781be 0x1c8407b85230a3a)) (q (w 0x44c56986bb0d8a 0x37c08c807500de 0xa6014880081ef 0x3dc21584330239) (w 0x37c08c806f00ea 0x7207bc03d052e 0x11fc3c48647050e 0x19406f8a911c92))))) (q (q (q (q (w 0x3dc434883d0376 0x314046803d0052 0x194023833c803b 0xa401c8869107a) (w 0x23400e8151007a 0x11e0888ccc803b 0xf0460e882b1016 0x7601e801d1036)) (q (w 0xe43fd880f0189 0x212c01c87fb02a2 0x4200ec03d003a 0x2744e1408d8072) (w 0xa5c07bc0df06b6 0x236598803d011a 0x234088c0390ff5 0x23601e81db003a))) (q (q (w 0x256407a839317f9 0x2e0c0698371022a 0x198403f84b3199a 0x9940a88398823b) (w 0x2360ed801d011a 0x2ae25984630155 0x20f20a4c8691096 0x74598814901ee)) (q (w 0x76046803d03b6 0x46408981290dd9 0x34c19b408d848e 0x32c175808d01ef) (w 0x19455f41298cd2 0x4a633e81291036 0x9845e9861d11e9 0x4a400882f70692)))) (q (q (q (w 0x5d414080908253 0xcdc3c1841d050e 0x2420a4c6650966 0x522040c2810102) (w 0x534008814f0156 0x24609481510252 0x1bcc43281e31149 0x226438a830b0c32)) (q (w 0x2f7431481f705ae 0x19a417582f71b9e 0x1bb41fb808c8157 0x2b842e582f31bf2) (w 0x203c23880ab0802 0x2ae048866905d6 0xd7c094c51d144d 0x37e40a7877d015a))) (q (q (w 0x172c16d82ed05e6 0x11c43fd840115c2 0x2ac0a8866905d6 0xc82048c52b0122) (w 0x20d40328b0914c6 0x23406f80db01aa 0x24433e80290196 0x7433482eb007a)) (q (w 0x52660e880a8157 0x2440a482610155 0xba055c03d003a 0x40437b826b0a96) (w 0xbac06f824d048e 0x4a41a9402f8cd2 0xb6c17682f3015a 0x19414388331612)))))) (q (q (q (q (q (w 0x32c01788350ef6 0x53433e8029029e 0x14ac05580910292 0x7433482eb007a) (w 0x812017c0ab02a2 0x9343fd884106ae 0xbc421882f028a 0xbe00e803d0122)) (q (w 0x270c08b80df0245 0xc72048c07f1662 0x14c27181d10552 0xcc35e87410d22) (w 0x2cc437686f10e26 0xb72019c0d500fe 0xa4c582832f026e 0x5a2055c66905e6))) (q (q (w 0x1fc44582eb0066 0x186c4a1403381aa 0xcc4e38ba500a6 0x1c41e3851d114a) (w 0x2ac37686f30d7a 0x2743f6811501aa 0x64c175888b023e 0x2cc401e852b0cd2)) (q (w 0x268c35d403380fe 0x1c607d86ed1942 0xbc00e80330121 0x31414b401d83b6) (w 0x1d43fb402f907a 0xed4019c11900de 0x12cc06285fb047e 0x2214159409188c6)))) (q (q (q (w 0x22c0d040ab9a1a 0x3334430878909f2 0x109c21d80ab01a6 0x17ec627830707ea) (w 0x4bc08c40ad8966 0x18f4337858f0766 0x17ec12580cb0866 0x8fc06f80328203)) (q (w 0x3142fd8091005e 0x37c01740338202 0xcc1fa80ad0156 0x3143fd40338bf6) (w 0xf4019884b0072 0x20f2019c01d123e 0x6fc2c84091852e 0x191414980ad8b1e))) (q (q (w 0x1c2a062c23f055e 0x190433782af0e46 0x92c065842b0866 0x3162fd80c503e6) (w 0x2aa080c1111095 0x2ae2fd80c507ea 0x34c06f83370121 0xcc0a881010156)) (q (w 0xce00e803d123e 0x2ae4a381e51755 0xf42958033123e 0x6bc2ca4033803a) (w 0xcdc08040c5873e 0x37c06a802f042a 0xbe59889c301a6 0x4460808ccd0121))))) (q (q (q (q (w 0xd6c08a80f70121 0xbc0a8809d0202 0x1fc59885fb018a 0xbe019801d007a) (w 0x22a04ecb310155 0xba045ca4109f2 0xf42958033013a 0x1af200ec1db003a)) (q (w 0x72017c6e31cea 0x1c241dc401d804e 0x1a42013c7b90e4e 0xe52019c10d0476) (w 0x6ec609822d02a2 0x21ac330855f06ae 0x27601c8807104e 0x1772023c4b3008d))) (q (q (w 0x15ac1f484e50eaa 0xde429a84590902 0x331c023883b1ae6 0x219c295809d10be) (w 0xf44398039100e 0x333441d4047803a 0x11c04ec0d301be 0x11e00e803d10e6)) (q (w 0x12cc23184f90c75 0x28441d40ab910e 0x6ec032885f0156 0x1c94403406590ce) (w 0x7401e804700ca 0xdec0c08986808f 0x2864b2811480cb 0x2ae439807f1386)))) (q (q (q (w 0xcdc41d40f78072 0x3dc086c0d301be 0x201c08685f481ef 0x7401e804701ee) (w 0x21240f58866808f 0x1c9a07bc01d008e 0xf5428f84930762 0x3e401786ed0a36)) (q (w 0x1fbc1238127022a 0x21ac20f887300fe 0x6ac613411f904e 0x2bc40e982ab0552) (w 0x1fc1ea83510a3e 0x1d5a091c66901aa 0x171405283e90a32 0x36c03f816900ee))) (q (q (w 0x1de091866901aa 0x8242288c5f114d 0xe0403b818305a6 0x35406d807f0246) (w 0x21cc43e852b023e 0x3dc413886b083e 0x7401e80471092 0x1de0508118808f)) (q (w 0x37bc114817908ed 0x12cc27c808107f6 0xcc40f040818cca 0x99c45088f509c2) (w 0xe9a050c6691376 0x21ec1a5852309c2 0x284176835f0646 0xa1c040883b0722)))))))) (q (q (q (q (q (w 0x1dc03d878702ce 0x161c41382470626 0x43401c88730cd2 0x348c05f83948103) (w 0x201c04e80a182a2 0x11c01e88490102 0x29600e882710d6 0x201c052820f10e5)) (q (w 0x209c01e88490102 0x206023801d10d6 0x282445b868f1155 0x1a45eb83b10626) (w 0x9da052c2470736 0x9c323842f0d1a 0x36c134885319e6 0xec40528727078e))) (q (q (w 0x1ed41cd806917ae 0x107c43e8873004f 0x209c01e852b0102 0x206023801d10d6) (w 0x2124403809d0be9 0x7401e841f0072 0x434055409d8102 0x2940138848814b)) (q (w 0x209c29580ab01be 0x20404e887310d6 0x7601e801d008e 0xf631f866f0295) (w 0x94219861b069d 0x9612b851d0a46 0x2e0c69a828f12f1 0x10e40fa40478cca)))) (q (q (q (w 0x1fec231866102ba 0x213a040c07b0ffa 0x384418409d81c2 0x2ae070877e814b) (w 0x1ffc240853518ed 0x35e207bc0911272 0x436354899304be 0x43408fc1591001)) (q (w 0x436427881b10d2 0xd445f865b0405 0xd7414480f303be 0x80449940358376) (w 0x44c03580f5000a 0x20a2091c1bb0232 0x19bc00a869f0bce 0x109c14583e10976))) (q (q (w 0xdc28b8b190eea 0x1ff404081531326 0xd740dd860908e2 0x26140024081806a) (w 0x15642b6817b0556 0xfbc2cf85c9109a 0x93c6fb841310ee 0x348c196850505da)) (q (w 0x2040ac815113ca 0x4341ae81bb0cca 0x24c472f8022800b 0x1ac3bb80ff0a0a) (w 0x308c4098b230c26 0x43400283610782 0x215c415826c800b 0x740868035000a))))) (q (q (q (q (w 0x48c01e8172800b 0xa2c0a88d231d22 0x392c2cd80ab007b 0x38401a80df0ffa) (w 0x140a4809d014a 0x462002c01d0c2a 0x1aa4035814d00ae 0x212c3fd80f30796)) (q (w 0x741ae880f02b2 0x20fc02d82e30376 0x72002c005096e 0x11340d04057810e) (w 0x392c09187890a12 0x13e41278ac70966 0x4402b8d2302a2 0x87c01a84b308c6))) (q (q (w 0xbb407b4081803a 0x24449c80df1ad2 0xbb46fb8696813b 0x11404e89e5065a) (w 0x182401a86a70042 0x8600e835d0376 0x19cc2cd803d0f11 0x8441e880901be)) (q (w 0x185401a80810292 0x1410f852b003a 0x73c0258e588043 0x395c1b8842705da) (w 0x6dc13f86390cb2 0xc3411682730c16 0x210427f80c9105e 0x40442581470d4e)))) (q (q (q (w 0xd740108663101e 0x76c00e8005043e 0x16c0dd899a800b 0x9c416f4021891e) (w 0xd740ec802110ae 0x1400e848f00b6 0x141459a811e800b 0x862f088631662)) (q (w 0x5430689551325 0x1aa4054816d07ae 0x57c033403d8a0a 0x85c127803d1002) (w 0x321c4e38183174a 0x74070802110b2 0x218c002807f1662 0x8410f884e8043))) (w 0x43 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,15504023604),(2,68176566460456),(4,1031430429486719028),(6,1805979735667294212),(7,37936372719621),(8,8302003224200056979520),(9,1107991623889223720),(10,14631420108),(11,117661972824128),(12,1787967539537002514),(13,9445818456958974992577),(14,1966133),(15,2150190462048136699010205729857577),(16,1139537157884264501),(17,9798992004),(18,1260136400390138673521541772733833127303225362),(19,309517050156026528980699463733),(20,8855450583507128860736),(23,982955221236201042364967485446),(24,8449599695888791535749),(25,247614305093020965806922702852),(26,1085494518219284520),(27,6510207008),(28,16980385985),(29,490921499461754888),(31,67077122310191),(32,8892344050210917417096),(35,1139536614907371733),(36,56631627087879),(38,1026874047126208553),(39,32040260759357277876854804),(40,76472822691390259286319136),(42,64987437519103680058548264),(43,1139534415213010997),(44,8892344033167883149352),(45,126458199507046),(46,35738289020960),(47,74357498236005668642996367),(48,1837526928459399234),(49,1134975282932621377),(50,382835108136255493),(52,68726389661775),(54,26391030824967),(56,17614339913355324351975356166142353416),(57,29139809861637),(59,8388771848),(60,2751643665),(62,1080990911745564689),(65,72845898158546673212629032),(66,16980287575),(67,1139543211977138389),(68,170161456337580558466008478801594526564384),(69,9076829532289255514262),(70,309517048790773790199542710292),(72,1013426472713093184),(73,563008234047840322),(74,76473450493251442659688488),(78,5192923325111779738685309983391797),(79,33854018585813373099032620),(80,3911173650676290330644),(81,8389255236),(82,123159530078261),(83,477434892654313538),(84,140754468692161),(86,272378848977474111987511558184),(88,98531217853265364201881677),(91,7896075727001489162325),(92,811095),(93,7181475876),(94,698226595234408607161312829454),(95,6912614447),(96,7382507579),(97,131951395651636),(98,60480052076551),(99,4612163453320512110644),(101,8188207151),(102,1085494519158989007),(103,4612145421877625995317),(104,2150187984959095424155178775380034),(108,125906698272808),(112,14227873845),(114,10000425012),(115,9335137994716412043477),(116,117107988783156),(117,10000310324),(119,14295408692),(120,117107988668468),(127,8892371065211611840552),(128,1013427572224737344),(129,8322375767),(132,32040039484009432142569513),(133,51682751242293),(135,355818457570426897),(136,76472859792059384942198848),(142,9335092956520443977769),(144,986370791699431556),(146,9298167936027263213632),(149,6912868359),(151,262474421489111940856354873365),(152,8117549280517546090629),(154,262474421894980842871523950596),(159,138546787393601),(160,8389509143),(161,135249997750335),(162,1013427578131193942),(163,9335137994716412035158),(171,7584096273),(172,58280626372673),(180,93547249921238058656504339446257706592748180728774660),(181,563017030140936269),(182,139104395829441),(183,972895731307823239),(184,180241),(185,302091223419552976038078513168),(187,81922609545268),(191,463926289976598566),(194,126999901954088),(195,8855468597905705697332),(196,20771459326488735568099827829914599432),(197,124807187431476),(198,10773348923201055662084),(199,10773348927599370608644),(200,95118829191208),(202,9445872508950462079016),(203,90718635196456),(204,125904013918248),(205,2515281263461055152098503842873376),(206,11610923060),(207,9335083922380335226932),(209,774709854475821097),(210,1026915284114505769),(211,1026915284114505781),(214,56628003282952),(216,58280626364457),(217,309518863655463425418335862844),(218,11745419304),(220,11208286248),(221,15503515688),(222,72544072545535531106205809),(224,5704908805),(225,9445872508950931791924),(227,68726389481519),(228,131957033566249),(229,1787975785739788305),(234,67706930011149573208686645),(235,9335083923479846879284),(236,139095066730549),(237,876630),(238,792724804889280552),(243,67077122302031),(246,2535578529251724983796537707946037),(247,37783101291041364017578050),(248,22542538678277),(251,68723839295520),(252,68726725271643),(254,59380540940373),(256,968365189416861747),(257,127008022872199),(260,68726255362056),(261,12483674284),(267,3557064723),(268,68727664771117),(269,1026938377012428841),(270,8265105173622024585281),(274,70126147164355527891656745),(277,9445872508950931841064),(280,1139543212715417652),(281,534854480019612990823908458548),(282,116554742792257),(283,15089828501749435277344),(288,2271892347914856037619194072154128),(289,37480722248666069948809260),(290,10847144908894574551076),(291,68723436593172),(296,35737282355232),(298,4362461201),(301,1139529467410686100),(305,563017030543646797),(307,2535603291679657116643798167175212),(312,16175079617),(313,132503030849576),(314,1107991622749306932),(315,2535563674878353806357027938058284),(316,1153044662861955088),(317,106114751766568),(321,1139543211641413684),(322,262468980437430412742807068704),(324,132504104607784),(325,132503030603816),(326,33853944789819433645621292),(327,118210721669252),(330,53332085850177),(332,1466420),(333,56628070391815),(334,277332120254960645426268094510),(335,5192923329040604094871194273579061),(337,55529901105197),(338,9298185950421208965161),(339,277331515718263861816842534956),(346,712769),(347,139099831173160),(348,103366039601204),(349,97867541938228),(350,846774597487591476),(351,103365100077108),(353,12752044182),(354,2535578531065224425210870703341584),(357,135252682129460),(358,1080982120820670516),(360,782415583890212866594286411796),(362,14832804046),(364,1031445275377049733),(365,68727060865116),(367,138551351017559),(368,973058653721318497155226894402),(369,963886875604164694),(371,35738087759892),(382,5369266217),(383,2150190462048247379474647987208236),(384,454917444138770437),(385,118206560108584),(386,12953559214),(387,62129320009773),(388,626473226634328225010548113449),(390,1153060609002799278),(392,12953559092),(393,68723033874452),(394,68727664648261),(395,1139543211641413805),(397,9298118361792853803060),(398,53882311630898),(399,16980090932),(402,846766898892406836),(404,307041168638461093199873425428),(409,12953575596),(410,127006546477231),(411,123709488275604),(417,563017027993190445),(421,37782732234546205602299948),(422,1769950940997263366),(424,8187682863),(428,34156065550752798139031584),(429,46732801286166),(430,132506789404712),(431,869299194304798760),(436,1108011415367761972),(437,562985690569449504),(438,4612163453318632644612),(442,6308945990),(443,207993875794613579707081441286),(447,68726255427661),(448,562979093499682824),(449,6509895700),(450,277318517883936931957121892361),(451,8117414157132810461236),(452,125907034955828),(453,56630687965263),(454,18611342034880665447929960270103969800),(462,9335115471762754355285),(465,6308945939),(466,9335137995816191041589),(467,20771662165439751357913012604575776788),(468,454899299512557573),(470,69219120722232883017269396),(471,633901773564562908490907779156),(472,8389238854),(478,12685000756),(479,1153027620096704657),(480,1777731),(482,1567320846489067599),(483,15053020595190753755202),(484,117109935161396),(485,139104395731104),(486,139103657705574),(487,88255311515560969450618884),(488,1139540462862188716),(489,1139548705977974836),(490,8389378095),(491,1139543211641413806),(492,9335137989766462029984),(493,1139543212245393585),(496,307041169708493863709477290050),(501,8412724220482761957417),(502,125358553464919),(505,139103523487844),(506,62129789444141),(513,135251071082547),(516,33854018585800178959499308),(528,1135024766794563636),(529,218257487446025),(535,68725651234869),(552,68723436593188),(555,8389271631),(559,68725987041312),(560,37782953708079925550268453),(562,131949717749847),(567,4362240008),(570,6936430685860395515956),(571,131955824976004),(588,37480722248663321169739820),(589,126458200227942),(602,68726255534125),(609,14757823148216879308818),(610,33854018585804027250196524),(614,14295769140),(616,1139528366354497600),(653,745559),(679,139103255052384),(682,139100905013300),(698,43985028784149),(701,140754468642868),(731,15089999660526313381934),(735,170159960956082823346942273597896275738670),(737,37480611406061045989883948),(738,68726724976693),(759,68725852823612),(761,1026939476591665204),(771,13503521126143398363182),(772,8892375605649576943782),(787,563012082606972980),(840,11953940565910712549380),(859,1751936540138848260),(861,218257487486980),(862,1787965337157812228),(865,1823994134176776196),(866,1842008532686258180),(867,1010196854899879905402200621122),(868,55531042119757),(870,3252501),(873,3318043),(876,3252517),(878,3350821),(879,7583834153),(881,3252519),(883,3350823),(884,1769972931565568044),(885,1787960941393371154),(886,1783483730447679532),(888,1819512527466643500),(889,1842030525603495980),(893,25389877416324768745963524),(894,3350833),(898,846732261457567796),(906,3318085),(914,8389140533),(915,14610298737421724516418),(919,2068969200050584712673784680742916),(921,3318097),(927,138552828133500),(928,3318109),(946,118208641286196),(950,1139528917520515124),(965,1139543212245655604),(967,463926291318824992),(969,68725987008559),(971,123709488275508),(972,1013427576855461974),(975,56627600588807),(977,140754468692020),(979,9224480048822248685746),(987,68725986926624),(988,2150183033198864486649485104529412),(989,47831507533831),(990,563017027187785773),(1012,8389255176),(1013,103366039478324),(1014,3556950021),(1019,2150098844208105591415719610859524),(1026,1026902637650149428),(1030,2150098844208105591415721020260358),(1032,53332153065504),(1038,62129319952471),(1039,127006345150630),(1052,13503566162689428013134),(1070,9335137992513294598196),(1083,1139548160517644476),(1085,8389378110),(1086,712789),(1091,14429765779),(1094,16979755060),(1098,1130524467246309524),(1100,8389361724),(1101,12617809972),(1103,16979632180),(1106,8389509214),(1107,33853686508386851798302724),(1109,8389509182),(1111,9445872508950931677236),(1115,262470492037476332793191841836),(1117,117110606028852),(1119,1044962122311327879),(1121,123159530176599),(1122,2150190453584585897409895756611588),(1123,62128917241921),(1124,62129319952446),(1128,1153060609002676412),(1130,103363288014900),(1131,97868145918004),(1132,1107991071516950580),(1135,1031422181135917108),(1136,139101174267956),(1138,68916889244808477129572404),(1139,6308741171),(1145,563017031214809165),(1146,8389492796),(1149,125906027847732),(1150,4362256401),(1152,4362469408),(1153,6510092336),(1154,563005484933226548),(1155,62126769381408),(1160,563005485268770868),(1163,106113879146548),(1165,56630687973398),(1169,16979746868),(1170,1008887688713732148),(1174,8389492828),(1180,1026926273861558336),(1184,6778568709),(1185,5369282601),(1186,10133700616),(1187,68727060881502),(1191,91811972677640),(1192,5192920853160968421677524556570796),(1195,6510313504),(1196,4698177577),(1199,1031441424602669108),(1201,8892402629997260054577),(1202,8388878359),(1207,4612194985665668923458),(1225,794704),(1239,2751725590),(1243,88255274414892394825711620),(1246,563017030409134125),(1247,4362567712),(1249,2751725588),(1251,55528894308390),(1252,1324114921604702248),(1254,1040437078246555688),(1263,6375989316),(1266,532540),(1275,55531041751060),(1276,10847144905045612494854),(1288,7584145475),(1290,62129655570480),(1301,138552827412575),(1302,1085495069049110703),(1307,127006345150639),(1310,139103254085719),(1316,46732801130504),(1326,8892371100950437871782),(1330,127005539614855),(1344,68726255476821),(1346,8389320769),(1352,1135032458745126981),(1353,843863),(1355,454896551270432809),(1358,121502545199136),(1368,6510305342),(1373,32038895677780574549164076),(1374,35737349513248),(1375,138553766846531),(1376,53332421550112),(1377,37480611392548597437677612),(1378,508942496047636512),(1385,5704515603),(1388,9999482902),(1392,68727060865084),(1393,25389877416323669033009156),(1395,307041169708493863709275947074),(1397,62129320009766),(1400,3221561380),(1401,11073355817),(1406,1139543212379906212),(1408,55531042111529),(1410,770107),(1411,794683),(1414,1787975785739788320),(1418,6308634671),(1420,794716),(1422,307042983687519092713074475052),(1424,307042983687532610109160570929),(1428,486444287844851717),(1429,2271892347914856037619194541916176),(1432,548905),(1435,32038858743756181790359570),(1436,90716957876292),(1437,1135025313731870844),(1439,56631425687559),(1441,46731995906053),(1442,59380540940324),(1443,9335115471767988977758),(1452,6308765755),(1454,990910129817288852),(1459,7382483003),(1468,74357719596934553157623974),(1469,8412201745201760739369),(1470,125357211287639),(1477,14610298741271156064322),(1478,9261310487124506099878),(1479,52231030439944),(1480,563003286044188704),(1482,6510329873),(1483,1824004582758588422),(1490,454892702644117512),(1491,68726725288027),(1493,68727060881470),(1503,68726255534157),(1515,6912958551),(1518,563017030878896181),(1520,11140587543),(1522,1842008535035191302),(1526,62128917299232),(1528,9445872513899069874364),(1529,9335178527112722612397),(1531,68726389743703),(1540,4501505510174121058354),(1545,74357793388417197140197542),(1549,8389156914),(1550,5704802357),(1554,117107988676675),(1556,7248584771),(1559,6510272579),(1561,563017029805056045),(1564,1139543212715319489),(1568,7382720599),(1571,901207),(1574,35738288988177),(1588,7181492294),(1594,508967236401635369),(1597,8892253978219376681096),(1601,269902968640626434002379194434),(1606,712771),(1607,13429734148748914294845),(1610,91816133935174),(1611,4501446951832146714645),(1613,9445872499604612448308),(1616,32040297616812779986280454),(1619,56630687858729),(1621,55531914567716),(1623,53332622811168),(1625,2150158273189152981948456065581074),(1627,68726859505751),(1638,1139534415213011092),(1641,53332488675393),(1644,1134986279256858705),(1647,32038674249289998237229062),(1650,1008926177124515936),(1656,12886081569),(1657,262472305979671137239970709570),(1658,67077793480783),(1660,32039855016569794759639046),(1662,712786),(1665,454899299512557576),(1670,29140346839060),(1675,1107991623152009366),(1676,26391030702085),(1681,532528),(1685,123158187999319),(1687,9445746397715535364256),(1701,53330676531248),(1708,68725986828341),(1711,1157564208629153856),(1722,6308732987),(1725,119688268305299409180672066),(1726,1139536064882180192),(1727,1139532214645293120),(1732,1085497268072390852),(1738,8388993063),(1747,14905446628856040955950),(1749,56631627382820),(1762,1842018981268070406),(1764,51132458631176),(1769,1157557610485874752),(1773,50583239565331),(1774,876631),(1776,139104060399804),(1788,67077793480751),(1799,2535563671855448907461402672087084),(1824,116005389713495),(1829,4362240017),(1835,1153060608063275196),(1852,1031444175731146949),(1864,292763115857379348),(1866,1040422783521898583),(1867,9445872508951670259879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2690538 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x25640d4839314b9 0x36240bd837103a2 0xf603f85e115fa 0x1162dc85bd16f5) (w 0x3a5c00a860b16f1 0x5b418c83d71cae 0x1ffc28286a90152 0x1cc397404b8cc2)) (q (w 0x85c4e3807f1662 0xc5c19940678306 0x54c033407387b2 0x7401e804b0103) (w 0xf40228b3102b2 0x1ff2022c0e1003a 0x534282807302a2 0xf4022805107d6))) (q (q (w 0x1160108005003a 0x8845f983931719 0x68c28289590352 0x10c417837103a2) (w 0xe942d38d8902f6 0x1fc2af85e115fa 0x57c03987fa8087 0x21042828067029a)) (q (w 0x1142a780430436 0x10e0108005003a 0x1fc1d780df08dd 0x19a022c6a70a56) (w 0x274022804b82a2 0x1a9c08e803d0072 0x51c0258840808b 0x8402180450202)))) (q (q (q (w 0x2c62010c005003a 0x12ec1ff843115ce 0xdc473c895905fa 0x169c16a82d9044a) (w 0x2cc400e80cd0abe 0x384238886910de 0x14010884b10ae 0x10c04088608087)) (q (w 0x10e010800510ae 0x6e6e9801b1011 0x6c0a889450115 0x116425807f003a) (w 0x1c1c08588e705a1 0x2cc435d81390276 0x1fc06f811900ca 0x4640a8883d06b6))) (q (q (w 0x1fc022883d01be 0x6a022c84b0cc2 0x11415288610096 0x8442588690086) (w 0x229a00dc005003a 0x3f451580218fda 0x742478b310c2a 0x1600d800503b2)) (q (w 0x135c22b82390539 0x264c0b588a510f6 0x6e33485171632 0x23d2021ccb308c1) (w 0x20e2022c2fb0bb2 0x6a025c75f1716 0x35643fa40518c2a 0x14440d880f006a))))) (q (q (q (q (w 0x20fc01a81d480a3 0x740288813109e 0x36540e94035800a 0x6a028c66906a2) (w 0xa3c090401b9662 0x22fc1d68b5d0062 0x3342af85a709a6 0x34c334884d02d2)) (q (w 0x5440c440319062 0x60c0338451029e 0x37c06d80d50062 0x6c427883f00ee) (w 0x1fc1c081db00a2 0x1400e8615006a 0xc63cc87fa8037 0x69a01ac01d0c2a))) (q (q (w 0x2bc047805f0abe 0x58c02c804101fe 0x1ec3ba844d0516 0x2734304866500d6) (w 0x259408c404186ba 0x1fe406f80411492 0xd413888010022 0x1c9400d8005003a)) (q (w 0x14c0e94011800a 0xbc03c869104de 0x1bb403887170dee 0x1fc59886f30dd2) (w 0xa4c19782dc805f 0x4b408d802f05e6 0x157c2d38a2d060a 0x18540b4883309a6)))) (q (q (q (w 0x34c02883810cd2 0x20d43fc80d501b6 0xbe03f807701be 0x19c228814f0311) (w 0x1fe40b2802f0306 0x1dc06980df066e 0x1400e8615006a 0x76c008807f0036)) (q (w 0x2e9419f80668037 0x22641f48327051a 0x6c17b8bdd019e 0x2cc403f838100a2) (w 0x19a400e86150022 0x14840104005800a 0x32dc428401181fa 0xd94008401b8b76))) (q (q (w 0x320c217401199fa 0x4400240218b8a 0x204a002c01d0c2a 0x137c0534011985e) (w 0x2c64269822a805f 0x8a020c01d0d52 0x2cec02a8ab10286 0x1994041816107c2)) (q (w 0x104415884b19b2 0x134c0a98037003a 0x11c44c984271632 0x802020c1db01c2) (w 0x3d41d98645192a 0x14608981190652 0x1ffc2ad8c971b55 0x34c5ae8371012a)))))) (q (q (q (q (q (w 0x1a7c19885f900a2 0xf843378ab1097e 0x20243fa87750516 0x38423880410ff6) (w 0xdc5ca84d3084e 0x54c28b8b191326 0xde00281db003a 0x37c08c807b04f1)) (q (w 0xf2c0a68195014a 0xdc42b8d5f0ffa 0x9c400e4037803a 0x35fc14f4041806e) (w 0x21c04840518a56 0x374c020880900a2 0x1400e8037006a 0x117c3db82fe806b))) (q (q (w 0x19a40f381530a2e 0xc4c12381db006f 0x337a020c035000a 0x1c1b38593007e) (w 0x91c189804106c6 0x1401a81db0cd2 0x1edc18a8574800f 0x10c0f6403f8862)) (q (w 0x11442e2842f09ae 0x1ee400c40418526 0x30cc26b812f0e4e 0x36c06f81e7008a) (w 0xdc334803f01aa 0x37c0f381db0082 0x66334803f01aa 0x164c33281a90805)))) (q (q (q (w 0xd8c1b3880f1836 0x1401a80070032 0xd2a003c01d0c2a 0xd4c2ad8bbf0646) (w 0x1b641768217031a 0x1bc437687f70d86 0x1d40378313048e 0xcc4455403f80ee)) (q (w 0x53404640418c0a 0xfe0208313007e 0x5c41d88457087d 0x1b0c35d839f0256) (w 0x10437886ed0e66 0x17bc29180208087 0x2d72010c2f3160a 0x134c16382d9051e))) (q (q (w 0x30cc1998291109a 0x10c10687bd008a 0x36c06a80a50042 0x199401f80d301be) (w 0x76c003883f1026 0xd433480050c2a 0x74138801d0512 0x200c3fa8036800f)) (q (w 0x9da010c313048e 0x156c5df80150976 0x2bc011818d0132 0x164059821718f6) (w 0x1b64211828b089a 0x1ac03a814d19e2 0x10403b808d0dda 0x91c18980210ffa))))) (q (q (q (q (w 0x1ff2010c7f51006 0x37c00c87f9066e 0x1fec3fa802101a6 0x1400e8615000e) (w 0xcac6a54007806a 0x14245ac4019817e 0x164c23184ab19be 0x3074407880b0cca)) (q (w 0xa541b183670782 0x3a4407a806f0032 0x76c0af81130232 0x1c0ed80a08033) (w 0x15c4054021800a 0x204c60e880f1056 0x1c00280190042 0xe7c02486908033))) (q (q (w 0x1bb438a86c30846 0x203c12d882a8043 0x14ac05282950782 0x1a4201ac0df01a6) (w 0xde38a86c3073e 0x2af2010c0210de1 0x27941778021017e 0x36c06f81db02a2)) (q (w 0xbd44f2403f81aa 0x140038019007e 0x20ac043880a807f 0xd401f8813101e) (w 0x1c00e801901be 0x215a003c0070e4a 0x2a4c0034019947a 0x34345784007800a)))) (q (q (q (w 0x4ec6ba403582fa 0x45401fc9c30b86 0x6b401a839f101a 0x54459881db00fe) (w 0x191459f40419386 0xfc021c80d055e 0x45401a81db035a 0x376a01fcb3100fe)) (q (w 0x1af4348843f078a 0x1ccc3a0829b001e 0x369c1a086ed0e2a 0xf7c01f8e4b05ce) (w 0x270c020894312b2 0x6b40218383009e 0x1fc08a803503b6 0x185403f80771662))) (q (q (w 0x3e0038005003a 0x1fc0d68b070041 0xe3201acb3103b6 0x130c324403f918a) (w 0x74c2c6858b0d3e 0xd3400686f704de 0x19c414980df073e 0x3540d681db007e)) (q (w 0x106598807f01b6 0x1adc37e826f0535 0x2a5c34887110e2e 0x1044a185311aea) (w 0xd40ae803f0526 0x6b406a80db01be 0xd659881db00fe 0x2c145b384c31811))))))) (q (q (q (q (q (q (w 0xa4c1cf800d065e 0x2f94030400d8ce2 0x25641ef80fb160a 0x45c010800d1286) (w 0x6b406a80db01be 0x3659881db00fe 0x231437889c7006d 0x36c06f807f1662)) (q (w 0x9044ac402181aa 0x10428e85231286 0xd4006814f160a 0x2cc40ed80210c2a) (w 0x2e3a006c07f035a 0x1634350869f027a 0xab438b86410d22 0x7445a2821117ca))) (q (q (w 0x5f401d8af10f3e 0x2cc406d80df001a 0xbbc4f2400d80fe 0x5f412c8af0806b) (w 0x76c00680350042 0x74007807f035a 0x242006c007000a 0x5340ad8dd31a5e)) (q (w 0x9c59582370032 0x18545eb850f078e 0x7c284842710fa 0xe2c5988ca707be) (w 0x341cd8c691286 0x1600e8005000e 0x199408282a11a2d 0x362f08c38800f)))) (q (q (q (w 0x2182007c0ed0045 0x2d9a00cc84d0072 0x40441f401d865e 0x860488830803f) (w 0x76a013c1510509 0x21404840358206 0xde2a7801f10fa 0x1b1a01dc1471091)) (q (w 0xc441f403f89be 0x1060a287fa8063 0x1429586b50af5 0x1418f88768087) (w 0x215c3cb884a808b 0x2f82024c005027e 0xc6c1a281130372 0x3640cc82ed01a6))) (q (q (w 0xca027c00502a2 0x270c1cd8117005a 0x13c019c07f194e 0x123c001815100b6) (w 0x20ac23885630092 0x257c59d4049800a 0x212c332829906d2 0x13e00280491012)) (q (w 0x124404848f0841 0x326a024c005009e 0x362027c0050d6a 0x1460028049063e) (w 0x285421a83f50931 0x30463a8251158a 0x14e2fd815104ca 0x6c202ac0f1030d))))) (q (q (q (q (w 0x7c202bc051006a 0xc7c5718b470b1a 0x2d741b88959000a 0x134c06980b501f6) (w 0x145c58c89c3135e 0x2004598847102a6 0x3402b803d0bc2 0x1332006c04900a2)) (q (w 0x34021803d800a 0x258c578400d8092 0x18340bd857905fa 0xf4415e83711cf2) (w 0x141418f876d1bc2 0x34c00281d70bc2 0x1414c81511386 0xc641c483548087))) (q (q (w 0x1ff46af805787b6 0x14400680e70086 0x13a021c0050092 0x1544924047808e) (w 0x340238039000a 0x112006c0430092 0x270c0698505112a 0x1aa402b404382be)) (q (w 0x1784028804309a2 0x3425b804908e2 0x1342021c0050a56 0xc02d8053099a) (w 0x10c42484710ac6 0x124042800d00a2 0x2bcc15e4043800a 0xa6400280ef063e)))) (q (q (q (w 0x20fc00f803b04ca 0x214028800d0086 0x15ea006c0050092 0xc546e4401f800a) (w 0xc5417e404399e6 0x24b410c82a707c6 0x141bb40458cd2 0x1b9c4e4829c808f)) (q (w 0x1e4c00d803f09ae 0x32dc0b585371022 0x2fb4334852b0a1e 0x16344ac403f8a1e) (w 0x5041b681f1005a 0x662024c9af1386 0x502027c00501de 0x7c44ac89f90b1a))) (q (q (w 0x38c000802d0056 0x1bb405a86cd0dc6 0xdac12881f7022e 0x1fc0ed81511386) (w 0x54c0244001800a 0x1fec40087970ffa 0xc00684710002 0x13c59884cd03b6)) (q (w 0x7dc650402b800a 0x2b8c0238d19045e 0x3e4002886302a2 0x1eec1b581170066) (w 0x2cc403f81511386 0x14c47208488805b 0xe6c653894306e2 0x133407788010066)))))) (q (q (q (q (q (w 0x2cc400184710ac6 0x123c29584b7000a 0xc027802b005a 0x142b18471001a) (w 0x115407e891a8067 0x329c27c83710916 0x133407788010ffa 0xb401980050006)) (q (w 0xac2b184710006 0x36002800d009e 0xae00283110649 0xb63428c8f0d11) (w 0xc42019c15306b1 0x1415d4047800a 0x13e002819c8093 0xaf2028c0050571))) (q (q (w 0x1415f4053800a 0x15e00280ee80ab 0x3c202cc00501d1 0x1414c405f800a) (w 0x19e002818e80cb 0x2232035c005063d 0x1444d406f800a 0x1ce002889e80e3)) (q (w 0x235203ac0050779 0x1446b4079800a 0x20e00288de8103 0x1baa043c00508e9) (w 0x14165408b800a 0x23e00288e0811b 0x17ca04ac00511c9 0x1459b4099800a)))) (q (q (q (w 0x2860028ac2813b 0x132052c0050df5 0x141e4404d800a 0x2a600287ea814f) (w 0x22ba055c00511f5 0x143c540af800a 0x2d600287a28167 0x244205fc0051209)) (q (w 0x141e940c9800a 0x33e00289b6819b 0x155206ac00510b9 0x1448b40db800a) (w 0x386002880481bf 0x248a071c0051575 0x140e140e7800a 0x3b6002879681d3))) (q (q (w 0xe22077c0051175 0x1446c40f1800a 0x3de00283ce81e7 0xa063c005018d) (w 0x1413a4003800a 0x3f6002876481f3 0x108207fc0050611 0x140bb4103800a)) (q (w 0x43600282828217 0x1c12072c00501c9 0x140044119800a 0x30e00280c28013) (w 0x3aa08dc0050c4d 0x141c340eb800a 0x47e00282cc823b 0x8c2090c00506d1))))) (q (q (q (q (w 0x140c54123800a 0x4a60028196824f 0x362095c0050321 0x140cc40d9800a) (w 0x4be0028186825b 0x8ca09bc005056d 0x14181413d800a 0x4e0028012827f)) (q (w 0x43a002c005033d 0x1843698097017a 0x5542db86f11c1e 0x138417c82f104aa) (w 0xbe404f409789b2 0x6cc43d88ab05e2 0x19bc25e86a2813f 0x3ae0758022817b))) (q (q (w 0x5441a181f7004d 0x112087c669065a 0x33a022c3c309c2 0x50636e86c5035e) (w 0x1d641e384d90059 0x37406b8140805b 0x50e02380508283 0x51612e82530de1)) (q (w 0x2eac4a388f30211 0x1d2084c5fb0cd2 0xd1419182c3036a 0x364176811301ea) (w 0x1d60a8812d01a6 0x19405580e50045 0x5a096c13f025a 0x1d406c800d008e)))) (q (q (q (w 0x5644184075825a 0x202c24781db01b3 0x20f441d80b3001a 0xfd4121412d801a) (w 0x9440608623142a 0x9940a88563158a 0x20d409685fb00ea 0x2096c003001a)) (q (w 0x4b603a812d091e 0x282031c06310ad 0xdcc4ac4147960e 0x111404d84250726) (w 0x26e03a83dd19ca 0x26c42786030e4d 0x14746f080050416 0x3045ac85f90a12))) (q (q (w 0x2c3401385e1059e 0x51c40988550efe 0xbb4127825900c6 0xcb44df8d23189a) (w 0xc128848f03b6 0x1603a8151025a 0x14742c68cf912b1 0x3045ac80cf0c06)) (q (w 0x17436180270db6 0x76c2b1832d01f6 0x1fc08b8b43091e 0x1d40a889c301ae) (w 0x20ac4348063825a 0x18a04dc0b30006 0x26c0018867104e 0x1b7c03a4005800a)))))))) (q (q (q (q (q (q (q (w 0x2e5c4e14005800a 0xcec04f406380ea 0x1bc4031879f00da 0x76c37686d900ce) (w 0x158c1338b43091e 0x9440fb836b0cd2 0x26e03a8151025a 0x2e005808b1835)) (q (w 0xdac12886ed0136 0x76c03a815103ee 0x2844031408b891e 0x22c132806d048a) (w 0x1bc436c86e300ce 0x7dc1288b430dda 0x76c0a8856306d6 0x1403a812d091e))) (q (q (w 0x203c01d821c800b 0x3439f8035056a 0x76c0874035800a 0xad4417403b80ea) (w 0x18c407803a80c7 0xd4542800d000a 0x8a002c0750dbe 0x199404681070156)) (q (w 0x20bc0788009000e 0x14032800d0ff2 0x212407f873e806b 0x192c33287fb107e) (w 0xee0028075001a 0x2c3439386030739 0x2b042f08caf09a6 0x202428b8b1902a6)))) (q (q (q (w 0x143fa87fd100e 0x34c041406780ea 0x3d408381150046 0x24003812100fe) (w 0x2002004c07500ca 0x19e002800300ce 0x19c00482e3107d 0xee0ed800d0076)) (q (w 0x19e4078093107d 0x243fa80930ff9 0x1401d80670cca 0xcc41f403b83b6) (w 0xcc3fe4067901e 0xce00280750fea 0xcc036c0ab025d 0x19401d861500ce))) (q (q (w 0xce01a81db00ea 0x114016814100ed 0x1d42b1807f0fd2 0x201c05988090cd2) (w 0xc00487f51002 0x2322004c665000a 0x270c08a81390276 0x514579403b80fe)) (q (w 0xec0698b9700a6 0x1fd4032806b018a 0x1440085fb003a 0x14404800300ea) (w 0x1854032806d0012 0x424400401d8012 0x1403a80030fea 0x2430a801d00da))))) (q (q (q (q (w 0x14032800d0082 0x1601a803303b6 0x123c0018a930935 0x1fe2001c005001a) (w 0x2a4011400581b2 0x3094243400981de 0x1344ab813f09a6 0x54423182950782)) (q (w 0x202c0ac400d8006 0x3a006c1db001a 0x4a4024400f80b2 0x203c0ac401d80be) (w 0x3ca006c1db001a 0x740118059020a 0x763328065027e 0xbf41f1851d1639))) (q (q (w 0xdf45948d75080e 0x405280a11282 0x270c0ed89e501f6 0x340c0a8811704a2) (w 0x204c00e803380fe 0x344268831107e 0x13400e400d8006 0x343fc87fd0ff6)) (q (w 0x1b7c00e400d8006 0x1343fe400d801a 0x36001801d001a 0x76c006880b0009) (w 0x1fec407821c800b 0x5ca002c1db000a 0x24041a281f7012e 0x844050400d8cd2)))) (q (q (q (w 0xd201dcb07006b 0xd65ac887b162a 0x240c4f28b150075 0x76c28b81511722) (w 0x1cc011403b800a 0xd4445b404981ce 0x215c33482f106fe 0xd4291851d0092)) (q (w 0xcb469189e50422 0xc09f8813109a 0x174013405983b6 0x204c013cb59065a) (w 0x1b24580405d82a2 0x2c34291851d0e4e 0x21340ed805d00cf 0xec0a880591026))) (q (q (w 0x2c6201dc003000a 0x1ff42388049024a 0xec3fe804d027e 0x872002c003000a) (w 0x143fd880f108a 0x9ec09581dc800b 0xa2435483548077 0x4fc02440598632)) (q (w 0x4a400380228093 0xac003c13f0256 0x50a015c005027e 0x134015405d80ae) (w 0xf4418402b8006 0x3aa015c0050056 0x1c02a806d81ca 0x14023813f00e7)))))) (q (q (q (q (q (w 0x20e001804c80eb 0x1fa46bd81cb0589 0x22e03f80bf1602 0x1dfc176814d077d) (w 0x33d46bd8b0d0396 0x172c16d8ae10d5e 0x215c334808b0c2a 0xc42688511026)) (q (w 0x5ec06989f6811b 0x2134046808f00de 0x1401580750106 0x2dc58c402b8006) (w 0x20fc01e882f0e7e 0x1df203ac02b000a 0x212418c835f02ae 0x1d409b833300b2))) (q (q (w 0x14015883f009a 0x21416f40058006 0xac03187f88057 0xae002887d091e) (w 0x140af8011007d 0x2041398950807f 0x20041ae8057014e 0x19433e800517ee)) (q (w 0xfc40380170006 0x19f43598005091e 0x5fc04e40178056 0x310418e84950b1a) (w 0x156c287845d1562 0x57c43e819a8057 0x13141d486bc807f 0x19bc620802b0096)))) (q (q (q (w 0x20446698caf007e 0x9443dd83a316b2 0x143c430886f1056 0x2022015c00302be) (w 0x214015403f810a 0xae00b8005007e 0x21f401582350ff1 0xdac044402b800a)) (q (w 0x143c334816b0f26 0x57c00280110036 0x200c01780c68023 0x5c28780110fea) (w 0xf4008c02b000a 0x4340a68a9c802f 0x123c39f84650796 0x5c00280110a1e))) (q (q (w 0x6e00183ec8023 0x6c06481851069 0xb82015cbf70a1e 0x181c063875d0412) (w 0x1fa441988370472 0x2cc443d887d114a 0x143c5fb802b00fe 0x1400b80110006)) (q (w 0xc1f988608023 0xae0c2805a802f 0x1400888c7007d 0x123c40e802a805f) (w 0xbc3fc8151120e 0x44002850f10fa 0xbe0018b7c8057 0x5ac45b80b90969))))) (q (q (q (q (w 0x16ec5708ba71aea 0x33d443d88a50472 0x19a433e850f157e 0xbc025c0030b96) (w 0xf40158011000a 0x71474a8a648057 0x20741e6810b00ca 0x123c39f850f00de)) (q (w 0xac008800510fa 0xbc025801a805f 0x4600280110056 0x230c01e80051a56) (w 0x692002c011000a 0x2182008c0d50262 0x4200dc0030092 0x2bc074806b016a))) (q (q (w 0x6c4e180d31afa 0x643ff81510d4e 0x218442080050a56 0x5a008c00310be) (w 0x12008c011091e 0x400e401781da 0xc19c88411066 0x45c06e86ba8003)) (q (w 0xe1430186ed074e 0x2b4c4558343001a 0x216c40b832d1202 0x71c0a881f70cd2) (w 0x3600180110002 0x1bcc3f480450059 0x4006836b00fe 0x205c0a881f7038e)))) (q (q (q (w 0xc008866910b6 0x3613887fe8003 0xc002885f0002 0xd1c1a181728003) (w 0x207c07a832311fa 0x19a442d81bb01fa 0x7dc000885900ca 0xc0a880111082)) (q (w 0x205c00b8833021e 0xc008884110b6 0xc002885f001a 0x454280108003) (w 0x3401e87fe801b 0xc000887d1066 0x27c13188b68003 0x21ec1a8840d0a3a))) (q (q (w 0x7dc19689011156 0x360008669137a 0x460a88067004d 0x277c5908b3900a9) (w 0x21c01a80bd00da 0x4fc00e883d1522 0x348c19683391056 0xc00089e505da)) (q (w 0x3340dd87a6802f 0x8c2358105110e 0x199409f81370152 0x5c00dc00300ca) (w 0x5e0ed89e505da 0x76c59880110065 0x1bb200bc0170002 0x7dc00683510016))))))) (q (q (q (q (q (q (w 0x19a44de81511a46 0x5c0ed800b8002 0x1407687f8801b 0x5e006800504e2) (w 0x6e40480db0035 0x92451b402384e2 0x149c30684251002 0xc342e4801503fa)) (q (w 0x35fc09180b511a2 0xe4c032852b01b6 0x24e45808959084e 0x40118dd31012) (w 0x141388003000a 0x3da00ac017001a 0x8e0e080d10ab6 0x1ec07d8dc500ed))) (q (q (w 0x1b6401182c502e2 0x2fc0518d7b078e 0xdfc0ed89391502 0x1fd400b8001002a) (w 0x2caa011c003001a 0x2c0405187270396 0x1fd401189391502 0x76c00680050a56)) (q (w 0x5c000801506fe 0x9c4002400d8006 0x44417400d801a 0x1a9c422880f003e) (w 0x3345f84015800a 0x44c4fb80f5105e 0x1c4028817b01a6 0x544035813700ca)))) (q (q (q (w 0x34002884b0d4e 0x442580150002 0x21140054015801a 0x343fd800d002a) (w 0x5419c8030802b 0x36002852b001a 0x3443980491091 0x3334008883a802b)) (q (w 0x540a889c301a6 0x209c424800510e6 0x2c000800d10d6 0x152005c00d10d6) (w 0x1c09f80130186 0x12cc09e40118cca 0x1dc41d80d308c6 0x194008807f0116))) (q (q (w 0x201c01c88730cd2 0x2124413886b0016 0x2e0008005001a 0x24401b8103007d) (w 0x3643e848f0a56 0x148428d8b0505fd 0x98c03484b50016 0x377464686690ab6)) (q (w 0x1022008c00b0002 0x311c1ba8b0507aa 0x12d200ac00b0a42 0x4467e80150c86) (w 0x2a000c0010016 0x197404a4011856a 0x2c0068004802b 0x88c0d2400b8022))))) (q (q (q (q (w 0x6000800a8023 0x11c27c801500b9 0x304056400b8006 0x17ec2ad878f060e) (w 0x9401a40158002 0x279456982a30226 0x2a4419180f51a46 0x21a40dd881f0592)) (q (w 0x2184415883d002a 0x419c801d0092 0x76c332815100ca 0x5e00086df0006) (w 0x1c8403080b11259 0x16dc291861b0c32 0x32c5d5887b1156 0x2afc19689bf1202))) (q (q (w 0xc00086690cfa 0x5e00b81db02a2 0xd141768ad900a1 0x207c164832301ea) (w 0x5442186630376 0x19400b88451082 0x436f800302a2 0x14ac00c87fe802b)) (q (w 0x1e401d40178006 0x11dc00d801301f2 0x1994000861501fa 0x6e57580008033) (w 0x6c014803910d1 0x185400c81a90376 0x1408080170002 0x5bc0074019802a)))) (q (q (q (w 0x14ac01081110966 0x36c029400f8202 0x32ac09a817b01a6 0x194404800f0602) (w 0x6bc1c9855b03b6 0x1400a80170036 0x3e40278476801f 0x6c0d4800f01fa)) (q (w 0x18542fd855b0b1e 0x400c81010cca 0x3e0028015002e 0x47406f80110265) (w 0x134c0b3800300da 0x24403e81190f12 0xcd410183050012 0x3c014803910d2))) (q (q (w 0x5c00080190c2a 0x54002810100ca 0x46c0768834801f 0x152008c001000a) (w 0x4fc009800701c2 0x6f2003c0030cca 0x26409e885900be 0x20cc0f784630966)) (q (w 0x205c03286690a56 0x3c00280010c2a 0x253c60940138006 0x34c02a812702f6) (w 0xc140e4807f00ee 0x4c0848859066a 0x185440b87ff000e 0x19940328001002a)))))) (q (q (q (w 0x1e001800f03b6 0x430a80290009 0xbb409f80730027 0x5e00085cb11ea) (w 0x47443d8323023d 0x243bd81f902ce 0x1fc101807d0086 0x1854002852b0022)) (q (w 0x4c2ff80650cd2 0x30a44b785fb002e 0x134c47a82ed03b6 0x400385cb125a) (w 0x1c08d8015001e 0x2a003c001001e 0x1fec002804102ca 0x32003c007002a))) (q (q (w 0x260038005056a 0xa8a005c2b5000d 0x14ac2df80e3062a 0x37e467a800510fa) (w 0x1c00485cb0cd2 0xf441940058002 0x2c003887d0ffe 0x2c14002400d8006)) (q (w 0x19f455f85210a36 0x24000800d15c2 0xe00180070016 0xc05d817b00e1) (w 0x40068ae105da 0x12 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h12 h14 h15 h28 h36 h44 h52 h58 h59 h60 h63 h64 h78 h91 h92 h100 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2690538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4072,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1065 85),(R u37 Z1960 37),(R u63 Z2815 63)⟩,⟨Z173,Z1222,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3168⟩,⟨(R u15 Z525 15),(R Z1525 u14 14),Z2372,Z3557⟩,⟨Z897,Z1732,(R Z2591 u122 122),Z3910⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4092,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1107 85),(R u101 Z1998 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z371,(R u121 (R u91 Z1277 91) 121),Z2203,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z651 78),(R u78 Z1546 78),(R u63 (R u15 Z2401 15) 63),Z3651⟩,⟨Z929,Z1782,Z2644,Z3996⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4125,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),Z2045,(R u57 Z2925 57)⟩,⟨(R u1 Z421 1),(R u91 Z1384 91),(R u37 Z2284 37),Z3323⟩,⟨(R u15 Z743 15),Z1620,Z2469,Z3747⟩,⟨(R u91 Z980 91),(R u37 Z1874 37),(R u101 (R u85 Z2736 85) 101),Z4014⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4146,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1197,Z2086,(R u121 Z3039 121)⟩,⟨Z479,(R u85 Z1481 85),Z2346,Z3500⟩,⟨(R u78 Z817 78),(R u37 (R u1 Z1666 1) 37),Z2537,Z3823⟩,⟨Z1038,(R u37 Z1907 37),Z2790,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4077,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1073 85),(R u37 Z1970 37),Z2838⟩,⟨(R (R Z272 u5 5) u14 14),Z1226,(R Z2167 u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z560 u76 76) u79 79),(R u78 Z1532 78),Z2382,Z3602⟩,⟨Z903,Z1757,Z2606,Z3916⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4096,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u36 Z2016 36),Z2889⟩,⟨Z400,Z1296,Z2218,Z3305⟩,⟨(R u78 Z710 78),(R u15 Z1561 15),(R (R Z2432 u79 79) u127 127),Z3666⟩,⟨Z936,Z1810,Z2677,Z4000⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4129,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1169 85),Z2052,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u65 Z441 65),(R (R u91 Z1391 91) u92 92),(R u101 Z2310 101),Z3376⟩,⟨(R (R u15 Z749 15) u143 143),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2478,Z3769⟩,⟨Z989,(R u101 Z1889 101),Z2753,Z4021⟩⟩,⟨⟨⟨Z139,Z4152,Z139,Z139⟩,Z1202,(R u121 Z2102 121),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z495,(R u85 Z1490 85),Z2356,Z3517⟩,⟨Z830,(R u101 (R u65 Z1692 65) 101),Z2560,Z3866⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),Z2794,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1078 21),(R Z1983 u167 167),(R Z2856 u127 127)⟩,⟨(R u78 Z288 78),Z1235,Z2181,Z3193⟩,⟨(R u12 Z576 12),(R u78 Z1538 78),(R u15 Z2389 15),Z3632⟩,⟨Z920,(R Z1762 u100 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3984⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4115,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1131 21),(R u36 Z2022 36),Z2906⟩,⟨Z405,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2222,(R (R Z3312 u124 124) u127 127)⟩,⟨(R u78 Z722 78),(R u63 (R u15 Z1573 15) 63),Z2444,Z3690⟩,⟨(R Z957 u27 27),(R u36 Z1819 36),(R (R Z2697 u100 100) u124 124),Z4004⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4135,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1187,(R Z2059 u100 100),(R u121 Z2938 121)⟩,⟨Z455,(R u21 Z1449 21),Z2325,Z3420⟩,⟨(R u15 (R u12 Z783 12) 15),Z1642,Z2484,Z3811⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1894 101),Z2767,Z4026⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4159,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1213,Z2117,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z505,Z1504,(R u78 Z2362 78),Z3524⟩,⟨(R u21 (R u1 Z849 1) 21),Z1712,(R (R Z2566 u58 58) u178 178),Z3900⟩,⟨(R u21 Z1049 21),(R u101 Z1936 101),Z2799,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4088,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1085 21),(R u101 Z1988 101),Z2863⟩,⟨Z333,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u78 Z1542 78),(R u63 Z2394 63),Z3642⟩,⟨Z924,(R u36 Z1772 36),Z2630,Z3990⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4119,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),(R u36 Z2029 36),Z2910⟩,⟨(R u1 Z414 1),(R (R Z1337 u92 92) u122 122),(R (R (R Z2275 u76 76) u100 100) u124 124),Z3318⟩,⟨(R u15 Z730 15),Z1606,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3703⟩,⟨(R u91 Z970 91),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u37 (R u21 Z2710 21) 37),Z4008⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4141,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1193,(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨Z469,(R u21 Z1458 21),Z2335,Z3491⟩,⟨(R u15 Z787 15),Z1656,Z2488,Z3817⟩,⟨Z1022,(R u101 Z1901 101),Z2771,Z4030⟩⟩,⟨⟨(R u12 Z158 12),Z1218,Z2135,(R u121 Z3150 121)⟩,⟨(R u12 Z516 12),Z1515,(R u78 Z2368 78),Z3547⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1726 36),Z2583,Z3905⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),Z2806,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4073,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),(R u37 Z1961 37),(R u63 Z2823 63)⟩,⟨Z179,Z1223,Z2154,Z3178⟩,⟨(R u15 Z530 15),Z1527,(R u78 Z2373 78),Z3559⟩,⟨Z898,Z1737,(R Z2592 u122 122),Z3911⟩⟩,⟨⟨⟨Z35,Z4093,Z35,Z35⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z372,Z1288,Z2205,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R Z670 u69 69) u79 79),Z1553,(R u63 (R u15 Z2402 15) 63),Z3661⟩,⟨Z930,Z1785,Z2645,Z3997⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4126,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),Z2046,(R u57 Z2926 57)⟩,⟨(R u65 Z434 65),(R (R u91 Z1388 91) u92 92),(R u37 Z2287 37),Z3325⟩,⟨(R (R u15 Z746 15) u143 143),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2470,Z3749⟩,⟨Z981,(R u37 Z1875 37),(R u101 (R u85 Z2742 85) 101),Z4017⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1199,(R u121 Z2093 121),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R Z484 u14 14),(R u85 Z1482 85),(R Z2351 u14 14),Z3501⟩,⟨(R u78 Z818 78),(R u37 (R u1 Z1672 1) 37),Z2541,Z3824⟩,⟨(R Z1039 u92 92),(R u37 Z1908 37),Z2791,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4081,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),Z2839⟩,⟨(R u78 Z284 78),Z1227,(R Z2168 u122 122),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u12 Z566 12),Z1533,(R u63 Z2385 63),Z3603⟩,⟨Z904,Z1758,Z2610,Z3981⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1128,(R u36 Z2017 36),Z2897⟩,⟨Z401,Z1305,Z2219,Z3306⟩,⟨(R u78 Z719 78),(R u63 Z1562 63),Z2435,Z3668⟩,⟨Z942,Z1811,Z2680,Z4001⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4131,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),Z2053,(R u121 Z2935 121)⟩,⟨(R u65 Z443 65),(R (R u91 Z1392 91) u92 92),(R u101 Z2316 101),Z3412⟩,⟨(R (R u15 Z750 15) u143 143),Z1634,Z2480,Z3773⟩,⟨Z990,(R u101 Z1890 101),Z2764,Z4023⟩⟩,⟨⟨⟨Z141,Z4154,Z141,Z141⟩,Z1203,(R u121 Z2106 121),(R u57 Z3111 57)⟩,⟨(R u78 Z502 78),(R u85 Z1493 85),Z2358,Z3519⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨(R u21 Z1045 21),(R u101 Z1932 101),Z2796,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4085,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R Z2858 u127 127)⟩,⟨(R Z296 u69 69),(R u57 Z1242 57),Z2188,(R Z3205 u122 122)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1539,(R u63 Z2390 63),Z3635⟩,⟨Z921,Z1765,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3987⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),(R u36 Z2023 36),Z2907⟩,⟨Z406,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2250,(R (R Z3313 u124 124) u127 127)⟩,⟨(R u78 Z723 78),(R u91 Z1580 91),Z2450,Z3694⟩,⟨(R Z962 u27 27),(R u36 Z1825 36),(R (R Z2698 u100 100) u124 124),Z4005⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1189,(R Z2060 u100 100),(R u121 Z2939 121)⟩,⟨Z459,(R u21 Z1452 21),Z2329,Z3447⟩,⟨(R u15 (R u12 Z784 12) 15),(R Z1653 u92 92),Z2485,Z3813⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1895 101),Z2768,Z4027⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4163,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1215,Z2122,(R u57 Z3124 57)⟩,⟨(R Z509 u76 76),Z1507,(R u78 Z2365 78),Z3525⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1723 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3901⟩,⟨(R u21 Z1050 21),(R u101 Z1937 101),Z2802,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4089,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1103 85),(R u101 Z1995 101),Z2869⟩,⟨Z336,(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3210 u122 122)⟩,⟨Z618,(R u78 Z1543 78),(R u15 Z2395 15),Z3644⟩,⟨Z925,(R u36 Z1773 36),Z2639,Z3991⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R u36 Z2030 36),Z2911⟩,⟨(R u1 Z415 1),(R (R Z1338 u92 92) u122 122),Z2276,Z3319⟩,⟨(R u15 Z731 15),Z1608,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3742⟩,⟨(R u91 Z971 91),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u37 (R u21 Z2716 21) 37),Z4009⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4142,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨(R u12 Z473 12),(R u21 Z1462 21),Z2340,Z3495⟩,⟨(R u12 Z794 12),(R Z1657 u92 92),(R u57 Z2490 57),Z3818⟩,⟨Z1028,(R u101 (R Z1904 u69 69) 101),Z2776,Z4032⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1219,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3155 u127 127)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1518,Z2369,Z3548⟩,⟨Z883,(R u36 Z1727 36),Z2586,Z3907⟩,⟨(R u85 Z1060 85),Z1957,(R u63 Z2811 63),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4074,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1068 85),(R u37 Z1962 37),(R u63 Z2824 63)⟩,⟨(R (R Z189 u76 76) u100 100),Z1224,(R Z2164 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z554 91),(R u78 Z1529 78),(R u78 Z2374 78),Z3598⟩,⟨Z899,Z1755,(R Z2593 u122 122),Z3913⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4094,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),Z2009,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z373,Z1293,Z2214,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z700 78),(R u15 Z1556 15),Z2409,Z3663⟩,⟨Z932,Z1791,Z2646,Z3998⟩⟩,⟨⟨⟨Z88,Z4127,Z88,Z88⟩,(R u85 Z1167 85),Z2047,(R u57 Z2927 57)⟩,⟨(R u65 Z437 65),(R (R u91 Z1389 91) u92 92),(R Z2299 u173 173),Z3327⟩,⟨(R (R u15 Z747 15) u143 143),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2472,Z3756⟩,⟨(R u91 Z982 91),(R u37 Z1879 37),(R u101 (R u85 Z2745 85) 101),Z4019⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1200,(R u121 Z2096 121),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u78 Z491 78),(R u85 Z1487 85),(R Z2353 u14 14),Z3505⟩,⟨(R u78 Z819 78),(R u37 (R u1 Z1677 1) 37),Z2548,Z3825⟩,⟨(R Z1040 u92 92),(R u37 Z1910 37),Z2792,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4082,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1076,(R u37 Z1972 37),Z2842⟩,⟨Z286,Z1228,(R Z2169 u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z567 12),(R u78 Z1536 78),(R u15 Z2386 15),Z3604⟩,⟨Z906,(R Z1760 u100 100),Z2613,Z3982⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,Z2019,Z2902⟩,⟨Z403,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2220,Z3310⟩,⟨(R u78 Z720 78),(R u63 (R u15 Z1563 15) 63),Z2437,Z3670⟩,⟨Z943,(R Z1813 u100 100),Z2686,Z4002⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4133,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1171 85),Z2057,(R u121 Z2936 121)⟩,⟨(R u65 Z446 65),(R u91 Z1393 91),(R u101 Z2317 101),Z3415⟩,⟨Z777,Z1640,Z2482,Z3774⟩,⟨Z1001,(R u101 Z1891 101),Z2765,Z4024⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4155,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1205,(R u121 Z2109 121),(R u57 Z3112 57)⟩,⟨(R u78 Z503 78),Z1500,(R u78 Z2359 78),Z3521⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3898⟩,⟨(R u21 Z1046 21),(R u101 Z1933 101),Z2797,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1081 21),(R u101 Z1986 101),Z2859⟩,⟨Z300,(R u57 Z1245 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u78 Z1540 78),(R u15 Z2391 15),Z3639⟩,⟨Z922,(R u36 Z1770 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3988⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1140 21),Z2025,Z2908⟩,⟨(R u1 Z408 1),Z1331,(R (R (R Z2273 u76 76) u100 100) u124 124),(R (R Z3315 u124 124) u127 127)⟩,⟨(R u15 Z727 15),(R u91 Z1584 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3697⟩,⟨(R u91 Z967 91),(R u36 Z1831 36),(R (R Z2699 u100 100) u124 124),Z4006⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4137,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1190,Z2064,(R u121 Z2940 121)⟩,⟨(R u12 Z462 12),(R u21 Z1455 21),Z2330,Z3488⟩,⟨(R u15 Z785 15),(R Z1654 u92 92),Z2486,Z3814⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1896 101),Z2769,Z4028⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1216,Z2124,(R u121 Z3137 121)⟩,⟨Z512,Z1511,Z2366,Z3545⟩,⟨(R u85 (R u65 Z868 65) 85),(R u36 Z1724 36),Z2579,Z3903⟩,⟨(R u21 Z1053 21),(R u101 Z1938 101),Z2803,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4090,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),(R u101 Z1996 101),Z2875⟩,⟨(R (R Z352 u69 69) u79 79),(R u121 Z1271 121),Z2201,(R u63 Z3231 63)⟩,⟨(R (R Z643 u5 5) u14 14),Z1544,(R u63 (R u15 Z2398 15) 63),Z3645⟩,⟨Z926,(R u36 Z1774 36),Z2641,Z3992⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4122,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),Z2031,(R u57 Z2923 57)⟩,⟨(R u1 Z417 1),(R Z1339 u122 122),(R u37 Z2278 37),Z3321⟩,⟨(R u15 Z734 15),Z1609,Z2464,Z3745⟩,⟨Z972,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u37 (R u21 Z2719 21) 37),Z4010⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4143,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1195,(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R u12 Z474 12),(R Z1470 u157 157),Z2341,Z3496⟩,⟨(R u12 Z795 12),(R Z1658 u92 92),Z2511,Z3820⟩,⟨(R Z1036 u92 92),Z1905,Z2777,Z4035⟩⟩,⟨⟨(R u36 Z160 36),Z1220,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3158⟩,⟨(R u15 (R u12 Z519 12) 15),(R Z1521 u14 14),(R u78 Z2370 78),Z3551⟩,⟨Z894,(R u36 Z1728 36),(R Z2588 u122 122),Z3908⟩,⟨(R u85 Z1062 85),Z1958,Z2812,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4075,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1069 85),(R u37 Z1969 37),Z2829⟩,⟨(R (R Z191 u76 76) u100 100),Z1225,(R Z2166 u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u91 Z558 91),Z1530,(R u78 Z2375 78),Z3601⟩,⟨Z901,Z1756,Z2594,Z3914⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4095,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),Z2011,Z2887⟩,⟨(R Z375 u136 136),Z1294,Z2217,Z3304⟩,⟨(R u78 Z709 78),(R u63 Z1557 63),Z2413,Z3665⟩,⟨Z934,Z1808,Z2674,Z3999⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4128,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1168 85),Z2051,(R u57 Z2928 57)⟩,⟨(R u65 Z440 65),(R (R u91 Z1390 91) u92 92),(R u101 Z2304 101),Z3328⟩,⟨(R (R u15 Z748 15) u143 143),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2473,Z3765⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101),Z4020⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1201,(R u121 Z2100 121),Z3105⟩,⟨(R u78 Z492 78),(R u85 Z1488 85),(R Z2354 u14 14),Z3506⟩,⟨Z823,(R u37 (R u1 Z1678 1) 37),Z2551,Z3854⟩,⟨(R Z1041 u92 92),(R u37 Z1911 37),Z2793,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4083,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1077 21),(R u37 Z1974 37),Z2851⟩,⟨(R u78 Z287 78),Z1231,Z2170,Z3192⟩,⟨(R u12 Z570 12),Z1537,(R u63 Z2388 63),Z3613⟩,⟨Z908,(R Z1761 u100 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3983⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4114,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),Z2020,Z2904⟩,⟨Z404,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2221,(R (R Z3311 u124 124) u127 127)⟩,⟨(R u78 Z721 78),(R u63 (R u15 Z1569 15) 63),Z2439,Z3689⟩,⟨Z946,(R Z1814 u100 100),(R (R Z2694 u100 100) u124 124),Z4003⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R Z2058 u100 100),(R u121 Z2937 121)⟩,⟨(R u65 Z447 65),Z1447,(R u101 Z2322 101),Z3417⟩,⟨(R u15 (R u12 Z782 12) 15),Z1641,Z2483,Z3810⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1892 101),Z2766,Z4025⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4158,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1206,Z2112,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u78 Z504 78),Z1501,Z2361,Z3522⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3899⟩,⟨(R u21 Z1048 21),(R u101 Z1934 101),Z2798,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4087,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),(R u101 Z1987 101),Z2862⟩,⟨(R u15 Z309 15),(R Z1256 u27 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3207 u122 122)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1541,(R u63 (R u15 Z2392 15) 63),Z3641⟩,⟨Z923,(R u36 Z1771 36),Z2627,Z3989⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1142 21),(R u36 Z2028 36),Z2909⟩,⟨(R u1 Z411 1),(R (R Z1336 u92 92) u122 122),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3317⟩,⟨(R u15 Z728 15),(R (R Z1603 u79 79) u127 127),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3701⟩,⟨Z969,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2700,Z4007⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4139,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1191,(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨(R u12 Z463 12),(R u21 Z1456 21),Z2332,Z3489⟩,⟨(R u15 Z786 15),(R Z1655 u92 92),Z2487,Z3816⟩,⟨Z1016,(R u101 Z1898 101),Z2770,Z4029⟩⟩,⟨⟨(R u36 Z157 36),Z1217,Z2126,(R u121 Z3138 121)⟩,⟨(R u15 (R u12 Z513 12) 15),Z1513,Z2367,Z3546⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1725 36),Z2580,Z3904⟩,⟨(R u21 Z1057 21),(R u101 Z1939 101),Z2804,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4091,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z353,(R u121 (R u91 Z1274 91) 121),Z2202,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z650 78),(R u78 Z1545 78),(R u63 Z2399 63),Z3649⟩,⟨Z927,(R u36 Z1775 36),Z2642,Z3995⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),Z2035,(R u57 Z2924 57)⟩,⟨(R u1 Z420 1),(R (R Z1340 u92 92) u122 122),(R u37 Z2281 37),Z3322⟩,⟨(R u15 Z736 15),Z1614,Z2467,Z3746⟩,⟨(R u91 Z979 91),(R u37 Z1873 37),(R u37 (R u21 Z2720 21) 37),Z4013⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4144,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1196,(R u57 Z2080 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u12 Z475 12),(R u85 Z1475 85),Z2343,Z3498⟩,⟨(R u12 Z796 12),Z1659,(R u121 Z2516 121),Z3821⟩,⟨(R Z1037 u92 92),(R u37 Z1906 37),Z2778,Z4036⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1221,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3166⟩,⟨(R u12 Z521 12),(R Z1524 u14 14),(R u78 Z2371 78),Z3553⟩,⟨Z896,Z1729,(R Z2589 u122 122),Z3909⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),(R u63 Z2814 63),Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
