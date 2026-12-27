import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2752305 : Store4 := (node (node (node (node (node (lf 57349) (lf 401425) (lf 15504023779) (lf 3359091)) (node (lf 97317584773257) (lf 8389042205) (lf 131407143362735) (lf 136353804124246)) (node (lf 14429659287) (lf 15906513101) (lf 141304358887615) (lf 14429659287)) (node (lf 11745435815) (lf 119311441748119) (lf 3440961) (lf 11745435815))) (node (node (lf 11074117765) (lf 29140480991253) (lf 1062977070777794724) (lf 3441021)) (node (lf 15944596496403) (lf 6778691653) (lf 2056403) (lf 139654889193596)) (node (lf 6789122479188201341064) (lf 14027448519) (lf 3195139) (lf 6789122479188201341064)) (node (lf 8560118009301034123428) (lf 119311374647448) (lf 3260747) (lf 8560118009301034123428))) (node (node (lf 13355835527) (lf 101167016493206) (lf 136904835916005) (lf 1245208)) (node (lf 83418980732527781374738436) (lf 5839052807) (lf 136904768684216) (lf 83418980732527781374738436)) (node (lf 1288081174635429910) (lf 6107603027) (lf 3408153) (lf 1288081174635429910)) (node (lf 7315234853) (lf 68725718605909) (lf 3359067) (lf 7315234853))) (node (node (lf 79790579942186610048679940) (lf 12819325083) (lf 13429788191944442740780) (lf 136350717116456)) (node (lf 117110136348821) (lf 180325276221448) (lf 1711436586065690716) (lf 117110136348821)) (node (lf 99517413531813) (lf 1531274456545656852) (lf 3424553) (lf 99517413531813)) (node (lf 12819226791) (lf 995415378645057692) (lf 3359079) (lf 12819226791)))) (node (node (node (lf 1204359) (lf 3959857203) (lf 1603340847750594628) (lf 3408249)) (node (lf 7674638256168252850312) (lf 8523341883) (lf 202317522370640) (lf 1884262)) (node (lf 1253401) (lf 15906611405) (lf 140203773386943) (lf 1253401)) (node (lf 15503581351) (lf 118211661586583) (lf 3547567) (lf 15503581351))) (node (node (lf 13221798021) (lf 101167217918116) (lf 1612349146651181094) (lf 3441023)) (node (lf 46732801122323) (lf 55531042021381) (lf 1728691) (lf 46732801122323)) (node (lf 7969822190145161576584) (lf 14966972615) (lf 3326211) (lf 7969822190145161576584)) (node (lf 385069) (lf 6376104027) (lf 3375445) (lf 385069))) (node (node (lf 7305658333200028598407) (lf 12416622745) (lf 136355080093924) (lf 139648178307096)) (node (lf 117108257235091) (lf 127008023109831) (lf 8523833435) (lf 117108257235091)) (node (lf 10805805208) (lf 14430150867) (lf 3522841) (lf 10805805208)) (node (lf 15906218149) (lf 51132995575837) (lf 3293533) (lf 15906218149))) (node (node (lf 84122371432581) (lf 1126004372998078618) (lf 139104127393965) (lf 1474612)) (node (lf 1237015) (lf 181425459019852) (lf 140754468946140) (lf 1237015)) (node (lf 125906229469349) (lf 990910679573217476) (lf 3244331) (lf 125906229469349)) (node (lf 16040452239) (lf 8523604059) (lf 3506535) (lf 16040452239)))) (node (node (node (lf 4630585349) (lf 12550840499) (lf 130307766132933) (lf 3506553)) (node (lf 3422740499) (lf 17114325179) (lf 1007715) (lf 126459138850916)) (node (lf 1261021641035644936) (lf 6376005711) (lf 1153061708313116862) (lf 1261021641035644936)) (node (lf 22542605918217) (lf 972895731106496662) (lf 3375433) (lf 22542605918217))) (node (node (lf 4764803079) (lf 101167217803412) (lf 128108608413863) (lf 83572547584016)) (node (lf 29138736029701) (lf 125907840311429) (lf 3080313) (lf 29138736029701)) (node (lf 119857237680274) (lf 16040714383) (lf 3547567) (lf 119857237680274)) (node (lf 1433773) (lf 8255168603) (lf 3490133) (lf 1433773))) (node (node (lf 1677795335) (lf 16711622809) (lf 1941613) (lf 1277980)) (node (lf 86321931657349) (lf 126457663250566) (lf 16980599003) (lf 86321931657349)) (node (lf 55528357437477) (lf 14430134419) (lf 3227941) (lf 55528357437477)) (node (lf 7449485359) (lf 105181121517887267174711324) (lf 3162467) (lf 7449485359))) (node (node (lf 86321394720901) (lf 8389091381) (lf 8523735143) (lf 117661971955796)) (node (lf 5838675991) (lf 14631420108) (lf 69826438225983) (lf 5838675991)) (node (lf 810742502202318980) (lf 990910679573102740) (lf 3391797) (lf 810742502202318980)) (node (lf 3288719377) (lf 8523604047) (lf 3285391) (lf 3288719377)))) (node (node (node (lf 9463472261) (lf 12550824083) (lf 1062977070778040516) (lf 3342715)) (node (lf 10403111059) (lf 21475344432) (lf 811059) (lf 138553901154406)) (node (lf 119307817394327) (lf 5302181903) (lf 17249059064) (lf 119307817394327)) (node (lf 1333091880732491784) (lf 119311441764505) (lf 3490121) (lf 1333091880732491784))) (node (node (lf 10134560903) (lf 12416508055) (lf 1071984270166999206) (lf 92369177608216)) (node (lf 46731190509573) (lf 1630279) (lf 141303956054201) (lf 46731190509573)) (node (lf 720662262378037388) (lf 663569) (lf 3178773) (lf 720662262378037388)) (node (lf 1417261) (lf 14698569883) (lf 3424599) (lf 1417261))) (node (node (lf 22541666230281) (lf 1116994424494424216) (lf 8389501005) (lf 98967321215016)) (node (lf 117108257235077) (lf 5436383241) (lf 1144052860663316666) (lf 117108257235077)) (node (lf 55528894275589) (lf 51132995510293) (lf 3309863) (lf 55528894275589)) (node (lf 11879702695) (lf 139103053717709) (lf 3391845) (lf 11879702695))) (node (node (lf 918828892453707908) (lf 368669) (lf 8523735087) (lf 138552693194836)) (node (lf 10268893331) (lf 7315529805) (lf 1720444884026638398) (lf 10268893331)) (node (lf 56628003282983) (lf 1540282755446358038) (lf 3244349) (lf 56628003282983)) (node (lf 401453) (lf 139652943790286) (lf 3441009) (lf 401453))))) (node (node (node (node (lf 141838207991812) (lf 97318390276241) (lf 15436906723) (lf 3391859)) (node (lf 6493974569610265067656) (lf 11658900732827557789724) (lf 131407076245678) (lf 138552827412566)) (node (lf 14429642899) (lf 14832738501) (lf 141304358756543) (lf 14429642899)) (node (lf 127005338443943) (lf 122610110881991) (lf 3473729) (lf 127005338443943))) (node (node (lf 13221601413) (lf 3557072917) (lf 1892455) (lf 3359103)) (node (lf 29138736029715) (lf 5704818693) (lf 2056371) (lf 29138736029715)) (node (lf 7969714099905612644488) (lf 14966989007) (lf 3227907) (lf 7969714099905612644488)) (node (lf 8560118005452542083208) (lf 136354006220952) (lf 3293515) (lf 8560118005452542083208))) (node (node (lf 11208417415) (lf 104465954029718) (lf 128108608659625) (lf 126454038577176)) (node (lf 83418980840616371454885892) (lf 6912794631) (lf 2056315) (lf 83418980840616371454885892)) (node (lf 1288081174635429902) (lf 5704933395) (lf 3424537) (lf 1288081174635429902)) (node (lf 11879686309) (lf 51133398294557) (lf 3178845) (lf 11879686309))) (node (node (lf 84122371432583) (lf 16845889723) (lf 139104127590605) (lf 138549740404776)) (node (lf 117110136283269) (lf 647245) (lf 141304224653533) (lf 117110136283269)) (node (lf 95119098552453) (lf 119311307530389) (lf 3457321) (lf 95119098552453)) (node (lf 11745419407) (lf 1826911) (lf 3408231) (lf 11745419407)))) (node (node (node (lf 9798992004) (lf 3557187603) (lf 1603340847750594596) (lf 3424633)) (node (lf 7674638256168252833928) (lf 516143) (lf 202317522370608) (lf 2031736)) (node (lf 13745439023113) (lf 15906480269) (lf 1153061709118554334) (lf 13745439023113)) (node (lf 15503515783) (lf 122609976533143) (lf 3178821) (lf 15503515783))) (node (node (lf 1105927) (lf 101167217918100) (lf 1612345298024710182) (lf 3473791)) (node (lf 15944596496389) (lf 11953940565911115702276) (lf 137454121795762) (lf 15944596496389)) (node (lf 7969822190145161560200) (lf 16040714439) (lf 3350935) (lf 7969822190145161560200)) (node (lf 483373) (lf 8255152219) (lf 3391829) (lf 483373))) (node (node (lf 1122313) (lf 16711622837) (lf 128108541542568) (lf 92369446043676)) (node (lf 99516339626131) (lf 127007486173319) (lf 8523833403) (lf 99516339626131)) (node (lf 10805805200) (lf 14698586323) (lf 3440927) (lf 10805805200)) (node (lf 15906218125) (lf 68725718556701) (lf 3342685) (lf 15906218125))) (node (node (lf 92918464454789) (lf 483381) (lf 130307430383788) (lf 125356405981236)) (node (lf 1677910035) (lf 1695949) (lf 139105000063196) (lf 1677910035)) (node (lf 125905424130181) (lf 990910679573217428) (lf 3309867) (lf 125905424130181)) (node (lf 1450033) (lf 69825364418639) (lf 3539303) (lf 1450033)))) (node (node (node (lf 2483200005) (lf 12148170899) (lf 130307766132901) (lf 3539321)) (node (lf 5570224147) (lf 17114325167) (lf 1007699) (lf 136354743648356)) (node (lf 153933305790472) (lf 7449747535) (lf 1148555359906676926) (lf 153933305790472)) (node (lf 1333091880732508196) (lf 999917878962077846) (lf 3408201) (lf 1333091880732508196))) (node (node (lf 2617434119) (lf 12416606359) (lf 127008828350631) (lf 92368640737296)) (node (lf 46730922074117) (lf 125908377182341) (lf 3080313) (lf 46730922074117)) (node (lf 119859250954395) (lf 1712209) (lf 3383707) (lf 119859250954395)) (node (lf 1532077) (lf 104576584825608357357961242) (lf 3539285) (lf 1532077))) (node (node (lf 2751537159) (lf 101716973658265) (lf 8389501029) (lf 136349911810076)) (node (lf 99516339658901) (lf 5436399685) (lf 16980598971) (lf 99516339658901)) (node (lf 29139809902597) (lf 14698569875) (lf 3309861) (lf 29139809902597)) (node (lf 4228243495) (lf 12839492372788570325020) (lf 3309923) (lf 4228243495))) (node (node (lf 95117487743109) (lf 434221) (lf 7449927759) (lf 1736788)) (node (lf 47830433718279) (lf 1679437) (lf 1720444884832075870) (lf 47830433718279)) (node (lf 1026915284316102788) (lf 1761367) (lf 3473717) (lf 1026915284316102788)) (node (lf 401455) (lf 140202699612375) (lf 3309935) (lf 401455)))) (node (node (node (lf 10000343173) (lf 1482805) (lf 1062977070778040484) (lf 3375485)) (node (lf 14161240211) (lf 1613893) (lf 679987) (lf 139653412798566)) (node (lf 119307280507017) (lf 7449862223) (lf 17249042680) (lf 119307280507017)) (node (lf 128104984289447) (lf 136903762043033) (lf 3539273) (lf 128104984289447))) (node (node (lf 11208302727) (lf 12819161239) (lf 1044962122311188646) (lf 98966247473176)) (node (lf 46732801187861) (lf 5839118407) (lf 140754200363224) (lf 46732801187861)) (node (lf 990879889489035404) (lf 14027440332) (lf 3227925) (lf 990879889489035404)) (node (lf 3288703013) (lf 16846119067) (lf 3473751) (lf 3288703013))) (node (node (lf 1677860873) (lf 1531963) (lf 8389500973) (lf 116559507521576)) (node (lf 117110136316053) (lf 180325276237892) (lf 2072701) (lf 117110136316053)) (node (lf 10773132750418941878276) (lf 1531274456545771588) (lf 3326247) (lf 10773132750418941878276)) (node (lf 12819243183) (lf 121510330736797) (lf 3424613) (lf 12819243183))) (node (node (lf 9961593105863934074886) (lf 1024045) (lf 13503584176538181550126) (lf 139652204838996)) (node (lf 118207768879251) (lf 6241755205) (lf 141304358985967) (lf 118207768879251)) (node (lf 56627600613383) (lf 1540278906820018198) (lf 3350935) (lf 56627600613383)) (node (lf 3288670225) (lf 1859683) (lf 3457393) (lf 3288670225))))) (node (node (node (node (lf 1106053) (lf 97318457409704) (lf 1876069) (lf 3252619)) (node (lf 7674566190327676371080) (lf 1564735) (lf 139654017433774) (lf 139652339056726)) (node (lf 14429642887) (lf 15906480325) (lf 140204578824415) (lf 14429642887)) (node (lf 11342766215) (lf 122610110881943) (lf 3506497) (lf 11342766215))) (node (node (lf 11074183301) (lf 1387137825643986964) (lf 61029808136231) (lf 3383707)) (node (lf 46730922074131) (lf 6778560517) (lf 1859795) (lf 46730922074131)) (node (lf 7969822190145161576596) (lf 16040730831) (lf 3252619) (lf 7969822190145161576596)) (node (lf 8560118009301034123400) (lf 136354006204568) (lf 3342667) (lf 8560118009301034123400))) (node (node (lf 13355901063) (lf 104465551376534) (lf 136904835915945) (lf 136349643374616)) (node (lf 86321931657363) (lf 56630687948871) (lf 8523849851) (lf 86321931657363)) (node (lf 1288081174635397134) (lf 6107619411) (lf 3473689) (lf 1288081174635397134)) (node (lf 15906250925) (lf 68725718605853) (lf 3244381) (lf 15906250925))) (node (node (lf 92918464454791) (lf 12550824091) (lf 139104127590573) (lf 139649252048936)) (node (lf 6641530511650192507012) (lf 745549) (lf 1153060609606910172) (lf 6641530511650192507012)) (node (lf 125905692598437) (lf 117112149942421) (lf 3506473) (lf 125905692598437)) (node (lf 16040452263) (lf 69825364451415) (lf 3424615) (lf 16040452263)))) (node (node (node (lf 1409359877) (lf 1378133375302656018) (lf 1603336999258325028) (lf 3449251)) (node (lf 1204243) (lf 8523341871) (lf 202317522141232) (lf 2064508)) (node (lf 1261021641035644936) (lf 1695823) (lf 1153061709118554302) (lf 1261021641035644936)) (node (lf 1035923583082487942) (lf 999917878962176198) (lf 3293509) (lf 1035923583082487942))) (node (node (lf 1543577607) (lf 828761849185206420) (lf 1612349146650951718) (lf 3506559)) (node (lf 29139004497941) (lf 125908377247941) (lf 2039929) (lf 29139004497941)) (node (lf 102814874558611) (lf 13893165199) (lf 3416479) (lf 102814874558611)) (node (lf 483375) (lf 6241869851) (lf 3424597) (lf 483375))) (node (node (lf 1140924423) (lf 12416524441) (lf 136355080093864) (lf 116558702215196)) (node (lf 117108525670547) (lf 127008023044231) (lf 13946306041455445753914) (lf 117108525670547)) (node (lf 1351717) (lf 14295916691) (lf 3522847) (lf 1351717)) (node (lf 1062946280693858444) (lf 12839492372788973043740) (lf 3318163) (lf 1062946280693858444))) (node (node (lf 92919001325701) (lf 483357) (lf 138554371571884) (lf 126455917625396)) (node (lf 47830433718291) (lf 1794253) (lf 140754468831452) (lf 47830433718291)) (node (lf 125906229502117) (lf 972894631594852500) (lf 3326251) (lf 125906229502117)) (node (lf 3288719401) (lf 6376054863) (lf 3309933) (lf 3288719401)))) (node (node (node (lf 4630683653) (lf 1532083) (lf 128108474179749) (lf 3187075)) (node (lf 10134659219) (lf 139650796044462) (lf 1007667) (lf 139653278580836)) (node (lf 153933305774088) (lf 6375989319) (lf 141304359002361) (lf 153933305774088)) (node (lf 1333088032240467976) (lf 999917328870719638) (lf 3424585) (lf 1333088032240467976))) (node (node (lf 4764917767) (lf 12819308711) (lf 131407143297191) (lf 1179664)) (node (lf 46732801155093) (lf 116561924366468) (lf 3080313) (lf 46732801155093)) (node (lf 1286173) (lf 663631) (lf 3211529) (lf 1286173)) (node (lf 1532079) (lf 16846135515) (lf 3359063) (lf 1532079))) (node (node (lf 22541666164741) (lf 136901614280857) (lf 7315693645) (lf 138548935098396)) (node (lf 117108525703317) (lf 4765294601) (lf 17114816731) (lf 117108525703317)) (node (lf 55528894308389) (lf 981902380739747986) (lf 3211559) (lf 55528894308389)) (node (lf 7449468967) (lf 139103053766869) (lf 3342691) (lf 7449468967))) (node (node (lf 95118293082253) (lf 434205) (lf 7449927727) (lf 126458065109076)) (node (lf 5838659603) (lf 5436448837) (lf 1720444884832075838) (lf 5838659603)) (node (lf 1026919682631049348) (lf 52232641372183) (lf 3506485) (lf 1026919682631049348)) (node (lf 3288703017) (lf 140202699579599) (lf 3375473) (lf 3288703017)))) (node (node (node (lf 11074084997) (lf 3557187621) (lf 1044961022799544484) (lf 3391869)) (node (lf 7748434236364146507923) (lf 5704884293) (lf 1666398938913718322) (lf 138555109113976)) (node (lf 101715094446217) (lf 7449731087) (lf 3162371) (lf 101715094446217)) (node (lf 128104447402121) (lf 136903762026649) (lf 3162443) (lf 128104447402121))) (node (node (lf 13355786375) (lf 104465954128038) (lf 1071984270166769830) (lf 116558433779736)) (node (lf 46732801122309) (lf 6912860231) (lf 140754200363192) (lf 46732801122309)) (node (lf 4228079639) (lf 1728595) (lf 3326229) (lf 4228079639)) (node (lf 7315267629) (lf 9224371956933029675162) (lf 3490135) (lf 7315267629))) (node (node (lf 2751602697) (lf 516155) (lf 7315497005) (lf 117659019165736)) (node (lf 99516339626117) (lf 180324605132808) (lf 68727732019293) (lf 99516339626117)) (node (lf 10773348923201055662084) (lf 1531274456545771540) (lf 3375401) (lf 10773348923201055662084)) (node (lf 11879702671) (lf 139103053717661) (lf 3457381) (lf 11879702671))) (node (node (lf 113261375774854) (lf 1024029) (lf 140203773452495) (lf 1753174)) (node (lf 10268893319) (lf 7315628109) (lf 141304358985919) (lf 10268893319)) (node (lf 1324083581899038726) (lf 1540282755446259734) (lf 3375425) (lf 1324083581899038726)) (node (lf 401449) (lf 6913040483) (lf 3482023) (lf 401449))))) (node (node (node (node (lf 1204357) (lf 97318457409680) (lf 55531981545509) (lf 3375481)) (node (lf 7674638247921714299016) (lf 516155) (lf 7449976913) (lf 1867876)) (node (lf 963853893275631750) (lf 13758931085) (lf 140204578824383) (lf 963853893275631750)) (node (lf 15503532199) (lf 119311441649815) (lf 3522881) (lf 15503532199))) (node (node (lf 13221666949) (lf 101716973625493) (lf 1612349146651181126) (lf 3408255)) (node (lf 46731190509587) (lf 55531042086981) (lf 1859763) (lf 46731190509587)) (node (lf 7969822186296669536392) (lf 14027448463) (lf 3293443) (lf 7969822186296669536392)) (node (lf 8560118009301034107016) (lf 1794139) (lf 3359055) (lf 8560118009301034107016))) (node (node (lf 13356032135) (lf 12416622761) (lf 136904835899561) (lf 138548666662936)) (node (lf 99516071190675) (lf 56630687883271) (lf 8389615707) (lf 99516071190675)) (node (lf 88521223381137) (lf 5839151123) (lf 3490073) (lf 88521223381137)) (node (lf 11611185293) (lf 68725718556749) (lf 3277149) (lf 11611185293))) (node (node (lf 92919001325703) (lf 16845856923) (lf 130307497500845) (lf 117659824472116)) (node (lf 7822122132367603810436) (lf 745551) (lf 140754468946156) (lf 7822122132367603810436)) (node (lf 99517145063557) (lf 121510599237781) (lf 3522857) (lf 99517145063557)) (node (lf 16040583343) (lf 6376087639) (lf 3457383) (lf 16040583343)))) (node (node (node (lf 2483101701) (lf 1482931) (lf 1603340847750348836) (lf 3473785)) (node (lf 1543675923) (lf 1040447) (lf 202317387923504) (lf 2080894)) (node (lf 153933305790484) (lf 5436465223) (lf 1153061709118423230) (lf 153933305790484)) (node (lf 1384489) (lf 999917878962176150) (lf 3342661) (lf 1384489))) (node (node (lf 2617319431) (lf 99517749035156) (lf 131407277777063) (lf 3539327)) (node (lf 46731190542357) (lf 117111747289221) (lf 3080313) (lf 46731190542357)) (node (lf 120407060603027) (lf 16040845519) (lf 3449251) (lf 120407060603027)) (node (lf 163831125229612) (lf 6376087635) (lf 3473749) (lf 163831125229612))) (node (node (lf 22541666164743) (lf 16711622825) (lf 136355080077480) (lf 117658213859356)) (node (lf 117110136283283) (lf 117661570228358) (lf 17114833147) (lf 117110136283283)) (node (lf 29140078370853) (lf 14698602707) (lf 3178789) (lf 29140078370853)) (node (lf 3288719399) (lf 12839492372788972978204) (lf 3514795) (lf 3288719399))) (node (node (lf 92919001391241) (lf 1024059) (lf 1957999) (lf 136351522422836)) (node (lf 1677910023) (lf 1794255) (lf 2089087) (lf 1677910023)) (node (lf 125906229436549) (lf 990909030104334484) (lf 3309875) (lf 125906229436549)) (node (lf 3288719401) (lf 8523604055) (lf 3342701) (lf 3288719401)))) (node (node (node (lf 4630814725) (lf 1466515) (lf 130307497435301) (lf 3219847)) (node (lf 14161191059) (lf 516145) (lf 811091) (lf 136354877866086)) (node (lf 88520954929301) (lf 7449731143) (lf 17249059068) (lf 88520954929301)) (node (lf 1333091880732508168) (lf 136903762043093) (lf 3457353) (lf 1333091880732508168))) (node (node (lf 4765048839) (lf 12819308695) (lf 1071984270166999238) (lf 85772107743256)) (node (lf 29139004465157) (lf 125358017388676) (lf 3080313) (lf 29139004465157)) (node (lf 51129237069845) (lf 663629) (lf 3293455) (lf 51129237069845)) (node (lf 12483674284) (lf 14967070931) (lf 3408215) (lf 12483674284))) (node (node (lf 1677795333) (lf 136901614182553) (lf 7315693613) (lf 139648446742556)) (node (lf 99516071190661) (lf 5436399625) (lf 17114816699) (lf 99516071190661)) (node (lf 55528894341157) (lf 1744981) (lf 3227943) (lf 55528894341157)) (node (lf 7449600047) (lf 139103053766813) (lf 3375461) (lf 7449600047))) (node (node (lf 112710479126669) (lf 1024053) (lf 8523735119) (lf 136353669906516)) (node (lf 5838659591) (lf 6241787981) (lf 1720444884831944766) (lf 5838659591)) (node (lf 1368103) (lf 1540282755446358086) (lf 3522869) (lf 1368103)) (node (lf 3288703017) (lf 122610177982670) (lf 3408241) (lf 3288703017)))) (node (node (node (lf 13221568645) (lf 3557187605) (lf 1062975421309026468) (lf 3416479)) (node (lf 1220629) (lf 6778626117) (lf 2056419) (lf 139654620758136)) (node (lf 119307280490633) (lf 100949364644900102929432590) (lf 3187075) (lf 119307280490633)) (node (lf 6789194545579406164104) (lf 136354006221012) (lf 3244363) (lf 6789194545579406164104))) (node (node (lf 11208351879) (lf 104465954128022) (lf 1071983720075411622) (lf 117657945423896)) (node (lf 83417800140907063963435012) (lf 6912925767) (lf 140754200232120) (lf 83417800140907063963435012)) (node (lf 6375858199) (lf 5839167571) (lf 3375385) (lf 6375858199)) (node (lf 368677) (lf 1810525) (lf 3539287) (lf 368677))) (node (node (lf 2751668233) (lf 483379) (lf 68726792429645) (lf 1376296)) (node (lf 117108525670533) (lf 180325276237832) (lf 8389501021) (lf 117108525670533)) (node (lf 10773348927599370608644) (lf 1531270608053633044) (lf 3408169) (lf 10773348927599370608644)) (node (lf 16040468655) (lf 139103053652125) (lf 3506533) (lf 16040468655))) (node (node (lf 97316510998665) (lf 3557138461) (lf 140203773452463) (lf 126458199326806)) (node (lf 118207768879239) (lf 14027432133) (lf 141304358887647) (lf 118207768879239)) (node (lf 1324114368627269638) (lf 122610110882003) (lf 3408193) (lf 1324114368627269638)) (node (lf 3288670225) (lf 194620404039779) (lf 3539313) (lf 3288670225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fa351c2bf06ed 0x131427b46a5841e 0x1aa619f83788d4f 0x1762355c49309ed) (w 0x1abe2fb86ad8c3e 0x14fc29985b506f9 0xfd41c646b18226 0x1ad631285b48d67)) (q (w 0x10e230ec61f0c39 0x11c427a46b7894e 0x5a40b0846a8d73 0x12a41b28305045e) (w 0x1af635a853e8d77 0xcfc1ae46bf86f2 0x1b0e31286228d83 0x1224270861d0bed))) (q (q (w 0x1b1e1fe84268d8b 0x12cc31186250c0d 0x16d431285a88d93 0x1b3626784e88d97) (w 0x1272367c6cb06bd 0x12ea299c5330c02 0x17f42dd46018a2a 0x125c20646d18bce)) (q (w 0x1b5630f85aa8da7 0x13ca36bc60d0b59 0x139a36cc3770926 0x18942be46db899e) (w 0x1b7e26982688dbb 0xba42b585cd0b45 0x84c11546e1835e 0x1b62372c0cf0dc7)))) (q (q (q (w 0x15b218cc319063a 0x90a2b6c1af0a56 0x126420646d9830a 0x1ba614282988dcf) (w 0x1962375c3dd06d5 0x6da376c249049a 0x187c2b846ef8386 0x16c42e785748de3)) (q (w 0x16ba2bac35f044a 0xd7c379c5dd0bfa 0x61c21e46f5881a 0xa4614881b6887b) (w 0xa64311c6dd0c45 0x1bde28a84bc8dbb 0x182a37cc45109d9 0xa6425885810c1a))) (q (q (w 0x1bf636a86088df7 0x90237fc6250bc1 0xefc27447018952 0x1c1624d835e8e07) (w 0x8aa2b5c56b035d 0x4bc1de470781c2 0x83c11543bd86a6 0x1c2e07c800a8e13)) (q (w 0x18342c0470d81fa 0x92c260470f8ac2 0x1c4e30685b88e23 0x1c5e1bb87158c52) (w 0x165238cc28f0531 0x8d4288471b8c1a 0x1c7e267850a8e3b 0x15a4390c6050a45))))) (q (q (q (q (w 0x72423647238006 0x1582392c419083a 0x1c842cf45618c1a 0x8fa390c2e90006) (w 0x1c9e10b84ab09fa 0x164a394c20f0459 0x1f2395c5ab0c3e 0x554206407d83c6)) (q (w 0x14a6295852883c7 0x1022295c2130139 0x17641ad872d892e 0x12aa2ecc52d0b56) (w 0x173c2de472f842a 0x1b8e06586e28b7b 0x6da398c1550325 0x3743844733842a))) (q (q (w 0x1cde26884aa8e6b 0x12ec25e83830e39 0xb3c194871c8e73 0x10c439c8047097a) (w 0x135c0db4435886a 0x1ce60fe81968e3b 0x15942ccc5cf0b31 0x152629885488acb)) (q (w 0x44a39dc05f05bd 0xa841ad473d81d2 0x1b5e36b86208e7f 0x148e29285230005) (w 0x149629685410229 0x18843a0c45309c1 0x452297c5ad0a5e 0x114c20445ad80be)))) (q (q (q (w 0x1d1602f82dc8e87 0x8fa3a3c2a10cd5 0xd823a4c1890e66 0x83c114474b813e) (w 0x159e29885668e9b 0x15da0c1c183036d 0x1c8c0d745318a62 0x1c8e0b6874c8aef)) (q (w 0x1072394c24b0e51 0x6ba3a7c14d0536 0x124420441af8ad2 0x167e2cf82e88ad3) (w 0xb6a2fdc5fd0bf5 0x128c11747518542 0x7f4398475389d2 0x16ac38282248eab))) (q (q (w 0x8aa296c52d0ae2 0x2d41124571804a 0x165e2fe85968eaf 0x1cac1af47598a8a) (w 0x1d76038813a8eb7 0x18ca3afc24b0e99 0x1a92319c05f00b6 0x119420d47618496)) (q (w 0x1d9614d835e8ec7 0x125427b4767883a 0x1dae36a85408ed3 0x147628f851d0005) (w 0x151428fc5fd0ac5 0x1dbe074837c8edb 0x1c9a3b8c5310ead 0x940058097012a)))))) (q (q (q (q (q (w 0x83c125875f0456 0xd743b5810e8e4f 0x150e30685428ee7 0xa6408787758b02) (w 0x1de6267850c8eef 0x10723bdc349071d 0x1dd4089477d8566 0x1e0612587088eff)) (q (w 0x44a3c1c0b10229 0x85c25547598eb2 0x18942c84785869a 0x1e262c887508f0f) (w 0x1e2e2e785df081d 0x13023c6c0690109 0x18942ae478f873a 0x1e4e14784f68f23))) (q (q (w 0x99613382650955 0x1e3a133c71306ed 0x944260478f84a2 0x13023cbc39b0f2b) (w 0x11c393479984aa 0x92c25e44338866 0x149629285aa8e4f 0x158c2fe85450229)) (q (w 0x10d4347479b832e 0x15962b282dc886b 0x10ce21a84330d1d 0x10cc3cec2770cd1) (w 0x10d434785150d1a 0x17f42a281128867 0x9dc34644358ac6 0x1e7e31285d68ac7)))) (q (q (q (w 0x102a3c9c3ef0f25 0x13023d0c2250932 0x17c3cd47a3872e 0x1e9602f81968f37) (w 0x13ca3d3c497084d 0x183431447a988e2 0x6c40d982948f57 0x1ebe200843a8f5b)) (q (w 0x1408347b18882 0x1d409d4007800e 0x1ed623f81b68f67 0x1d7a3dbc72b05c1) (w 0xe422b8c20f0ae2 0xd7a3dcc10306a2 0x2a369c2a10da6 0x1b2c1ae47bb8206))) (q (q (w 0x152408647bd8d52 0x8440b98228821b 0x187c2f147bf8366 0x11402382408f83) (w 0x254012800a8f87 0x83c3e2c22b0e9a 0x1f2619584848f8f 0x17e23e5c4010871)) (q (w 0x17d424647cd8c1a 0x1f4601d81288f9f 0x35c095801d0459 0x1f56357848a8fa7) (w 0x176a3ebc491084d 0x1bcc20445db8c1a 0x1eae3d585e48de7 0x16aa2f3c5fd0bcd))))) (q (q (q (q (w 0x1e442f045ab8f82 0x16c63c585b08f23 0x1e2e1c884310481 0x4922eec5fd0bb9) (w 0x13022fec1290036 0x34c11847c18882 0x16563e685948fb3 0x181a3edc4a30455)) (q (w 0x12bc1be87dd8d6a 0x1f741bc47df857e 0x1f8e19f87e1895e 0xd72353c6c90d4d) (w 0x16d237ec4af0dfa 0xdec206879f8f3e 0x1f961fe82bf0542 0xdb2377c1db0ddd))) (q (q (w 0x100421f47e781b6 0x1fae25382288fd3 0xa3f6c33905c1 0x17417045298a52) (w 0x1fc60c582408fdf 0x8b2148c2930521 0x4dc0a047f382de 0x16a42a5835f06b6)) (q (w 0x16d42dc86250c1a 0x4de19f82a106f2 0x14342a5c1e50479 0x9022dac4cf0526) (w 0x16e610786a503c2 0x6da311c62309f1 0x10a23fac4d30b72 0x1f3430547f787fa)))) (q (q (q (w 0x1d6e3ad82dc8c17 0x5dc3e6c2850485 0x1fee238848a8ff3 0x8f22c3c5890b0d) (w 0xa4435247fd850a 0x20061fe842a8fff 0x1c541bc4803857e 0x1c5626283ef0f26)) (q (w 0x12aa402c1c30409 0x1e1c16e4807812e 0x178640182a10bc2 0x17923c3c0430479) (w 0xcfc3de45e58c1a 0x18a41f782668c1b 0x15362c4854c84cf 0x13d22c4c5b106b5))) (q (q (w 0x13143c945b1898a 0x202614786fa8f7b 0x15c203ec03f00f9 0xfac18c45718496) (w 0x149e29380028633 0x832001c5210005 0x1674174420d8ade 0x15be2d082e88a43)) (q (w 0xba22cec5a305d1 0x169c18f42e98b4a 0xece2e083b2863f 0xffa2d0c5d507fd) (w 0x17441ff45a38ba6 0x1276301849c87ff 0xc7a266c6190999 0x18941d9431f8c4a))))))) (q (q (q (q (q (q (w 0x127630f849c8767 0x14822a3c5cf0a8d 0x18541ff45218c2a 0xe30b800287ff) (w 0x154229dc6050a75 0x18142ab45518c0a 0x15be2f8856e8aaf 0x163229bc5cd0a6d)) (q (w 0x17342e4458d8b9a 0x149e2e685268b4b 0x156a2cec5cd0b39 0x15ec29e455b8af6) (w 0x15ee3a482428a7b 0x103a2d3c1550f41 0x9dc32a45c182aa 0x61c21d45c984ea))) (q (q (w 0x173e25084e88b9b 0x8fa0edc1db040d 0xafc33642078522 0xd1c16085228ba3) (w 0x16722e9c37906fa 0x1a522eac3ed07ce 0x80437d45f18542 0x18160c2800a8c07)) (q (w 0xce4257860b091d 0x185614d836e8c17 0x84430bc0250451 0xd0439046198f7e) (w 0x1dac1b0461f8686 0x66232ac1150c4b 0x72423547498ace 0x1e861cb84be8ed7)))) (q (q (q (w 0x15de0bc817b0aed 0x5ca3dfc4cf0a1d 0x8a411580250392 0x202e27684e90946) (w 0x11ac406c4a309d5 0x20462508390901f 0x2022409c0ab0229 0x17b4230481583fa)) (q (w 0x147c30745ed8b3a 0x43a40cc4b7102f 0x11aa40dc0a501d6 0x534117481d8612) (w 0x208601482b6903f 0x1c62411c30909d1 0x28429348258b0e 0xff42388426904f))) (q (q (w 0x17c15082e09053 0x13c07781129057 0x20be02f8112905b 0x1eea418c27d0ca5) (w 0x83c11747bb820a 0x117c15385d89067 0xbd42b484e0906b 0xd4215445f88be)) (q (w 0x7440e787f68ad3 0x1540598114906f 0x20ee2ee860e9073 0x184a2b4c0330ad1) (w 0x12d4089883d8a92 0x21061fe8408907f 0x210e17d82fd081d 0x171c05280a107a1))))) (q (q (q (q (w 0xf462cf856f0a46 0x211614484cb09ed 0x15a2423c83d096d 0xd241b7484987fa) (w 0x213622884e49097 0x652427c0290015 0x24c1ae48518026 0x1db40cc4093814a)) (q (w 0x1664308476d822a 0x206640c819890a7 0x176617a82f90bb1 0x13d242ac28b0531) (w 0x179c30748578996 0x5dc1224859896a 0x144c11d839490b7 0x7b40fa856a8477))) (q (q (w 0xa64387819690bb 0x217e1a483948e1f 0xa62430c34106b5 0x1e440cb46238c46) (w 0x219628f819890c7 0xada433c2b90725 0x21a61b5836d0606 0x16e438486190529)) (q (w 0x15c40b946198ec2 0x148a435c24b0e9a 0x20b6416881b1072 0xd7a436c29b05b9) (w 0x165c3a2486f8daa 0xd241cb836a90e3 0x21d628a86da90e7 0x5dc2a1873d0481)))) (q (q (q (w 0x150e14c870f0b02 0xe52387c1770e1d 0x2a43bc0e90572 0x8aa43cc0cf01c6) (w 0x79c24146178c2e 0x208e411887490f7 0x13ca43ec3510015 0x1dc09d487f898a)) (q (w 0x139c0e4875e9103 0x21ae28a84cf10d6 0x1212441c28f0c45 0x7c442a4885864a) (w 0x20de41b829883e3 0x109a443c305056d 0x452444c313061e 0xfcc1c642d985b2))) (q (q (w 0x56e0e0815a9117 0x13bc21b84330871 0xca41c582ce8867 0x1314362438b808a) (w 0xcfc37e46c588e2 0xa3c1f781368dfb 0x223631684f8826f 0xb42447c2a105b9)) (q (w 0xec0934891807a 0x124c1bc48938482 0x225e080838e912b 0x226608087010721) (w 0xe3c44dc32905a1 0x109a44ec3510722 0x13e244fc473057a 0xa842c448a188e2)))))) (q (q (q (q (q (w 0x11c42de888c8b13 0x100420c488d8d46 0x79c2a548a38882 0x22961a483908a97) (w 0x1d82453c0cb0015 0x13a23c3c20f0f0e 0x632454c4cf0a2a 0x7ac24548ab8086)) (q (w 0x22be23b84f2915b 0x22c607680f30a51 0x174e2cf82e90ba6 0x11dc15d8319063d) (w 0x109a18cc6c30d6a 0xff43a1431f8da2 0x143c2a5871c8da3 0x1bd23a1c2910a22))) (q (q (w 0xb7a459c3fd0542 0x1bcc1af48b58b22 0x22e608288a4916f 0xd82396c72d06bd) (w 0xff420548bb8542 0x229e06e88a68817 0x22f626286c909e9 0xebe1d483af06b9)) (q (w 0x16c23eec7dd0965 0x12aa2d8c46f050a 0x9c1b548bf8802 0x21c42a248c186d2) (w 0x1896312810e90e3 0x1022461c0ad021d 0xdea41dc4b11076 0x5a411848c58fba)))) (q (q (q (w 0x12cc42982dc918f 0x232620b836e90a7 0x43a465c3dd09d5 0xca41c848cd8d7a) (w 0xe5c1c74329871e 0x95612a822a919f 0xdb2468c5150f7d 0x1032181c36b0606)) (q (w 0x233a2b9c5730bba 0x7ec14c48d387ea 0x235e22084ba91ab 0xe3a431c05f10c5) (w 0x11aa46cc38d008a 0x1ec0a148db860a 0xd241cb88d880f7 0x102435784888287))) (q (q (w 0x142c43d850e91bb 0xe6406a86ea90f7 0x114446548df8692 0x84c1a8809c91c3) (w 0x11b2471c0fb018e 0x100420e48e58396 0x80419c848c91cf 0x23661a788d891d3)) (q (w 0x1232475c4450981 0x5dc0cb48ed83fa 0x23c61a7838e91df 0x68a479c2170481) (w 0x3f444948f5830e 0x23de37485129127 0x66247cc6e90489 0x145425f48fb8446))))) (q (q (q (q (w 0x10241df884c91fb 0x23fe110849c909b 0x1c22480c04705a1 0x7ec0cc490381a6) (w 0x241e0c38240920b 0x1c22484c0db0459 0x9c093490b81b6 0xf444c401f803e)) (q (w 0xbb41fc48998076 0x242e124890a921b 0x8b2487c3bf09d5 0x10aa488c169018e) (w 0x155c0bf485990b2 0x24560e381709227 0x4be1a9812f0139 0x21f21a9c247118d))) (q (q (w 0x21f61c9838f059a 0x231e0b482110451 0xb72462c33f1189 0x64640182bf0322) (w 0x245e17e83a905d1 0x5f248cc02902e1 0x246e213842b03aa 0x20ea48ec4010b99)) (q (w 0x2f4294483b88a6 0x33c295491f8152 0x640cf4921869a 0xd3c44540198042) (w 0x248e06b822a9117 0x107a492c39f0249 0x110c48e492788ce 0x7a41988482923b)))) (q (q (q (w 0xde436486aa9253 0x1aae1f7828f0fba 0x1f92364c847021d 0x27c38447dd867e) (w 0x201e13188068fcb 0x8aa423c2a106bd 0x91c384492b81b6 0x24be07486c8925b)) (q (w 0x5a411449318482 0x8fc14286fa9267 0x91c1078932926b 0x24de123874c9267) (w 0x20f6259883d0229 0x24e60b3801b0345 0x1f82355c0f10d55 0x1f2a3f0c51307c6))) (q (q (w 0x27c36447cb8312 0x24f60b687629277 0x1ea249fc3050569 0xcac167494187c6) (w 0x19c09049438872 0xae448e494581fa 0x252612784c0928f 0x72e18581cb08d5)) (q (w 0x12724a5c3dd09d1 0x93c25e494d8992 0x254602582e0929f 0x1e1a185c30b11c9) (w 0xd2446747878496 0x234e1a488d2919f 0x2512472c2531221 0xf1c41a4911849a)))))))) (q (q (q (q (q (q (q (w 0x2276004889c906b 0xc62411c4cf1045 0x92c30c431987d6 0x239610988e48c33) (w 0x1762411c5151045 0xbdc22f45d985ee 0xc6619a831888bf 0x209a0f1c3fd03c5)) (q (w 0x128446440ab8156 0xf7427484ed0ea6 0x236c1b7482781c2 0x1d4c27684a10392) (w 0x1d4e1ee80e109d2 0x4ea464c8ff06bd 0x56411241cb8396 0x254e1eb84e8928b))) (q (q (w 0x10324aac4030955 0x1bfc2cb85dd0322 0xcfc39f85a90b5e 0xd9c115495787fa) (w 0x3b41bd49599016 0x257615f895b868e 0x1aa22b9c5730449 0xada35ec10f0d7a)) (q (w 0x109a15bc029082a 0x25861fe895f857e 0xde24b1c4cf0955 0x6140d1496581da) (w 0xafc1bd496780ce 0x25ae22a840892d3 0x11ea4b6c34f0729 0x14e405f447b83aa)))) (q (q (q (w 0x6ec0af496f8a3a 0x25c627d84aa8377 0x187a3dac7b5087d 0x11641ae83610546) (w 0x75424644df89be 0x124c4574973839e 0x10c0238392915f 0x13241f284f2808f)) (q (w 0x3c41f3837892eb 0x25e6078811292ef 0x5d24bdc4471291 0x15640be497d8f5a) (w 0x25fe04785690a4e 0x10e24c0c6b70481 0x260e20081870886 0x5f60d7855702f9))) (q (q (w 0x6824c2c3eb09f1 0x13924c3c1a5003a 0x9242dc49898946 0x1dee080877a9317) (w 0xfae1f582bb06ed 0xafc160891f0b41 0x263e07886bc931b 0x1cca4b7c08f12dd)) (q (w 0x1cce12182070302 0x264606b82490fe5 0x1c824c9c2910a25 0x5540cc4995853a) (w 0xd8e1b184aa932f 0x65a4ccc1010481 0x4aa40bc4b5102e 0x1ae2095c129012a))))) (q (q (q (q (w 0x2d4088499b898a 0x43608686128223 0x1b82433c8670859 0x218c216445b88b6) (w 0x8f4455823e90c7 0x255e15089569157 0x10fc12282b90edd 0x106c48c84188edf)) (q (w 0x10e02187d09233 0x24aa3e8c1010251 0x1c041c7492b8492 0x267605a898e871f) (w 0x8124cfc2a103c5 0xf0427049a1831e 0x3c435844c7898e 0x269638083949347))) (q (q (w 0x48a4d3c05f0331 0x1b82448c3911122 0x149c2ac49a988ea 0x177420449ab9236) (w 0x122c14b86b8935b 0x1bfc2f385f50c56 0x26be262847108a6 0x1b5e27086d70e7d)) (q (w 0x20a238bc7170f51 0x17944af49af935e 0x1ea438b8629092e 0xb422f2c2bf08e2) (w 0x56c20440418082 0xf04430415b881a 0x7d40cc47178542 0xa2442b415182a2)))) (q (q (q (w 0xc3c457837692bf 0x45402a8526915f 0x26ce0fe848e9363 0x6ba4dac51b0a19) (w 0xa8441d49b788f2 0x6f4244483b87fa 0xa7c16d41bd891a 0x26e617b848e853f)) (q (w 0x26ee14682890ad5 0xba23ebc7d70d71 0x5dc21649bd862e 0x124421449bf8486) (w 0x1ea623887a91383 0x270e0e981d70851 0x148a481c2531205 0xdc0cb49c5817a))) (q (q (w 0xc6c188848c938f 0x272613c89ba8637 0x1f8c1bb803512dd 0x12d430386b5067e) (w 0x273607886c89397 0x74c12e81bf0ad5 0x1bec0cb81990a4e 0xdea4e7c10b01e6)) (q (w 0x27464588529058e 0x2312430c3a910c1 0x5ec1638197005a 0x231625a86130ace) (w 0x102212fc25f0419 0x167c153835b122e 0x1aa41bd83150762 0x184c2b3833f139e)))))) (q (q (q (q (q (w 0x1ad430486ad0daa 0x29405984b50c0e 0x149c291825f0a66 0x181c35a833f13a2) (w 0x231405280b3096a 0x9bc2b5425f87fa 0xec605280b30a4e 0x15be2b785c7079d)) (q (w 0x22c41d785cb079d 0x181c35a837b06ee 0xcfc1ae835f05f6 0x211a2e3c6090daa) (w 0x182436a88c5867e 0x7f412f4917896a 0x271a12fc9170436 0x22c4294837b009e))) (q (q (w 0x5fc0d68282938f 0x6b60858151032e 0xa0e079804f0225 0x7b40fa80f30761) (w 0x1f8c0fe89ce8763 0x2cc25a86130ace 0x7f40d649d1814a 0x148c00185790aaa)) (q (w 0xea41e841ad81e6 0x20ac39f82c10bb2 0x166430486d5067e 0xdec18a80b30c22) (w 0x184c2b3833f035a 0x2cc25a86070d6a 0x97c05789d1014a 0x273a0d6c21b122e)))) (q (q (q (w 0x2cc30985670762 0xba212fc4b5014a 0x159c19f89c70e2e 0x181c35a86d50c26) (w 0x182441a80a50166 0xdec18a81fd096a 0x1ad419f81ad04be 0x245c4e884b50c0e)) (q (w 0x73c0bf41ad8cbe 0x148212fc1950332 0xf3c2e385c3062a 0xd741af82fb075e) (w 0xc5630486d5067e 0x8321d8c0370329 0x97c299815f0356 0x174c2aa85530756))) (q (q (w 0x149c2d0805f0576 0x3cc07688b10006 0x20e417d86b506ee 0x86c1ae835f057e) (w 0x1b5430985670a92 0x1ad419f83770c12 0x6ae3f184b50c0e 0x65c1e8c1a902fd)) (q (w 0x6ee12f81bb02be 0x149c2aa8553057e 0x6ac059810b0006 0x184c2b381ad0436) (w 0xddc3f180f301da 0x12d430386b5067e 0x1cec18882e88357 0xbec41c83751162))))) (q (q (q (q (w 0xebc309854906ba 0xd7c30885990356 0x12d430486d5067e 0x7f40cc41ab8d92) (w 0x15542a981ba8623 0xb042bcc0030a4e 0xba22e1c05f057e 0x170c1bd45c7853a)) (q (w 0x181c35a80b3014a 0xcfc25a86130ace 0x86c0d681ab01e2 0x6b602f89788357) (w 0x123a2e1c0110229 0x6ac32f45d38402 0x21744e486fa8357 0x109427c45d9908a))) (q (q (w 0x21fc18b86e08e2f 0x184c2a485ac906b 0x149c10645ad896a 0x184c2a481ac841b) (w 0xeac4de4839896a 0x149c4dd84f709f2 0x1a9c0eb8834937b 0x2d44e646a790fe)) (q (w 0x6ae0d588390cb2 0x2a3b7c18b0edd 0x8ac0c58835818e 0x92410782411246) (w 0x155c0dd49238d12 0x271e290859f0a9e 0xc4600880170621 0x1c220ddc55b0375)))) (q (q (q (w 0x2726069855b8492 0xffc2d0854f0375 0x14cc1d589c68377 0xafc2bc80910376) (w 0xbec19f82bb05aa 0x9241204091806a 0x1f8c18880908377 0x1ad41bb86130ace)) (q (w 0x24619f84b50c0e 0xc4615182bb0e41 0x1b541ae809106bd 0x245c19f84b50c12) (w 0xffe29489bc8123 0xb1616281790dc1 0x228248bc913035d 0x10ea3d4c7a90ff2))) (q (q (w 0xf2439047f98316 0x21421e4c0b90786 0x4c0cc4851801a 0x272c0fe89bd801a) (w 0x97c1478716938f 0x7b40fa81af0aae 0x3400989bd032a 0x83c0dd41f5806a)) (q (w 0x184c2b389c68377 0xaec1e44717896a 0xddc01a808f0e2e 0xcfc25a86070d6a) (w 0xa5c3b447178fc6 0x4400b82250332 0x64c0ea81ae8ed3 0xa3c27c822304e6))))))) (q (q (q (q (q (q (w 0x2a4291852710ba 0x1da41ff41d5817a 0xffe1af827305f6 0x7d44b785270bb1) (w 0x244422808f006a 0x1b0c30985670356 0x12d430386b506ee 0xba20fac7e3067e)) (q (w 0x13e427b83170992 0x7b414b856d0bb3 0x132418b856e8ed3 0x65a18bc4f709f2) (w 0x155c16a82bf02fe 0x1da418b828d035e 0x21140ea476984ea 0x2634264853283ab))) (q (q (w 0xcfc150829d0622 0xa842bc49c78152 0xafc12f4579802a 0x21143b449cb85aa) (w 0x1ad41bb80350ace 0xd741af82fb0fc6 0x1b0c30486d5067e 0x1da625a86130c0e)) (q (w 0x1da41e082710d4d 0xbec35a8377029e 0x1b5419f835d06be 0x12d430386c30c12) (w 0x89410583fe829f 0x184c2988567029e 0x1ad41bb80350d86 0xcfc1ae87e30c0e)))) (q (q (q (w 0x53e25a86090daa 0x159c0a7803503a9 0xcfc35a83770c26 0x12d430386c30fc6) (w 0x155c12f414f83ea 0x7560ca81af058a 0xeac0fac21d0a65 0x149c15f83110b46)) (q (w 0xbec19f815302aa 0x15544e54153806a 0x1ea10ec0350006 0x75429b82e7075a) (w 0x73c42e81fb052e 0x87400881950332 0x9cc0a982250412 0x15342b3803505f6))) (q (q (w 0xd741af86130a62 0x1ad41bb86090daa 0x1f8c19f84b50c0e 0x1ee04887e301ea) (w 0x14cc13583ab0999 0x7dc0f781ae8123 0xf1c1e0859e82a7 0xa1c14581ae83ab)) (q (w 0xafc16a857883df 0xcfc10f809083ef 0x12bc303898d123e 0x1d52048c277006a) (w 0x9ac0d782d712e6 0x5540f1825f04e6 0x184c2b383590122 0x183c2fd86090d5a))))) (q (q (q (q (w 0xc2aa8523095e 0x2460478035017a 0xc2aa82231395 0xd6c01a808f017a) (w 0x184c2b3833f0122 0x53c25786090daa 0x181c35a837700f6 0x2463f1833f095e)) (q (w 0xcfc0fb871706b5 0x159c03d808f0356 0xd430486d50c26 0x12bc30386b506ee) (w 0x1ee04887e3067e 0xc42048c5c706b5 0x247a0a7c29d0582 0x53c174837b01ee))) (q (q (w 0xf9c054833f053a 0xc41d841e387da 0xcc016819483ef 0x15ba016c1f706f6) (w 0xd7c1d782fb04ea 0x7de0fe831b06ba 0x8762b782fd1371 0xcfc1f381e306b6)) (q (w 0x245210fc0bb0636 0xea410e42258042 0x1ad410f421d8636 0x1ec19f81f703fa) (w 0x17ec30386090daa 0xdea03dc4b50c1e 0x9dc03d41f781ee 0x87e07e800a80f7)))) (q (q (q (w 0x154a0fbc2c103ed 0x29c1e442718b1a 0xb0600682e0850f 0xb02162c46502e1) (w 0x7040af42c185ee 0x25a404780be85cf 0x2fe00a82e90a7a 0xd7a188c453081d)) (q (w 0x3f449a431b850e 0x31c06b800b03fa 0x19042ad820f0492 0x63c03d86691072) (w 0xeae4a8812080f7 0x6ae03d81ab0c71 0x246a1d7c6cb12d1 0x91c0d543b18ad2))) (q (q (w 0x110c47343c98492 0x9ac139856a87ff 0x83c1e4822a881f 0x19a2266c6fd013e) (w 0x19b229bc641016a 0x23c05f837b128e 0x167c0fb8523014e 0xa743358015067e)) (q (w 0x7de1fe840c817f 0x2fa29ec5370df9 0xfb41f38747080a 0x14f4084807b0cb2) (w 0x181c35a86fd099a 0x12bc30486d506b6 0x1ad40f140bf867e 0xd6c05f84af0c0e)))))) (q (q (q (q (q (w 0x12bc37e86090daa 0x180c31a40bf867e 0xffe0b483fe83c7 0x1336496809f1399) (w 0x14f603d865f0c82 0x5840b3870d0ffd 0x197c29e8569926e 0x174229ec3c900f6)) (q (w 0x19a22bcc2b9123a 0x3c4087453d8a7a 0x171e07e86d88b47 0x19b606280d10015) (w 0xc52353c2770a79 0x1b5419f835f0b86 0x12d430985490c12 0xc5407888c2862b))) (q (q (w 0x14dc25a86130a92 0x1a9c29e821b0c82 0x18d4100821c862b 0x183c2fd8651028e) (w 0x2fc18a86a7095e 0x18d43d98992862b 0x874244820108de 0x17ec1af809f062a)) (q (w 0x12bc304860f0daa 0xbf426783bf067e 0xfb42b782fb05ee 0x194405f83a907c6) (w 0x14f413a86a70d1a 0x8761fe891a817f 0xfda05fc0bf0d1d 0xc563df8779065e)))) (q (q (q (w 0x1a1a1fbc2910e65 0x19021a9c66906a6 0x18da29ec7e301e2 0x2fc29e45c3914e) (w 0x15a612985688a7b 0x1c2231bc07b0cbe 0x18dc29e46a78dda 0xaec0a7831a8c6f)) (q (w 0x19a218dc3c3067e 0x247434346378c6e 0x1b2e15f82a10d12 0x148c0f7814703c5) (w 0x2ec05e89250ca2 0xdcc1ab809f011e 0x3a41fb81b9095a 0xfde03d865f049a))) (q (q (w 0x197c1fb86cb06bd 0xae430486d500f6 0x181c35a8377006a 0x2fc3f1833f096a) (w 0x241a05fc6370a7a 0x7c420743f7842e 0x18de15487208a7b 0x1a3a365c20f120d)) (q (w 0x9a40db40bf817e 0xa1c29480908db3 0x2652048c0b9014e 0xfbc05f40a78546) (w 0xf0c07a814e8173 0x34c37e835f0c96 0x1f8c1bb86a7013e 0x1ec19f81ab0172))))) (q (q (q (q (w 0x181c35a86090daa 0x1b0c3de41ab895e 0x2fc143c4af0c0e 0x1a9e17b82e08787) (w 0xd6c4b782c1062d 0xa3c26480a70122 0x1b0c30486d50f26 0xddc01a86110b32)) (q (w 0xfac3f1808f0786 0x12bc30386b5067e 0x24605c8109017e 0xa3c07a831b062d) (w 0xd7c17d80350f7a 0x182436a80910dfa 0x1ad419f83770d86 0x2e43f184af0c0e))) (q (q (w 0x1f941af4091817e 0xcfc30486d50792 0x190c1e486ca81eb 0x3d607a84ae8583) (w 0x22c410685a11299 0x3b415182a1029e 0x182415f82c101ea 0x3a436188450356)) (q (w 0x1ad419f8377006a 0x2e43f184af0c0e 0x260a048c091017e 0x13da07ac91d0f92) (w 0x90c20682850922 0x25bc0c3866b0026 0x1ab418d85d10af2 0x3a404886590d86)))) (q (q (q (w 0x181c35a8377006a 0xcfc1af808f06b6 0x1f8c25786090daa 0x1bb408480bf0172) (w 0x1aac31d414f80f6 0x53e05f8091029e 0xcfc1bb85790e8d 0x196425786070d6a)) (q (w 0x2e40a7809100f6 0x53e14289be8123 0x1a9a0d5c4790915 0xa3c29e85d900c2) (w 0xc29385290a6a 0x2d405480bd006a 0x1b0c2cc835f06ee 0x18442c386d50d6a))) (q (q (w 0x1f8c30986090c0e 0x2fc03d833f095e 0xc5a030c0b90122 0x2fc13a82fb051e) (w 0x181c35a83770d86 0x24405c833f095e 0xeca030c0610786 0x29c2ec8495027a)) (q (w 0xd6c14e83eb138e 0xd448f86c30152 0xcfc1ae86b506ee 0x1b5404880bf00c2) (w 0x1f8c25a86070c12 0xbdc16d40358172 0x11144a1843a80c3 0x10ec3e4843880f7))))))))) (q (q (q (q (q (q (q (q (w 0x194c05786448123 0x2fe38486688173 0x190209ec7e50cd1 0x1f22106c651015e) (w 0x3c438a429d83ce 0xbde17d856e8583 0x8a217dc0350d15 0xc5e11e829102c2)) (q (w 0x1c52073c00701cd 0xbda18dc0e9067e 0xd7c27c83ad063a 0x1b543168141028a) (w 0x16fc2db85bd0a9a 0xcfc1f7860d0d52 0xc6c0838787050a 0xdcc07487090196))) (q (q (w 0xbec4818135027a 0x61445387088283 0x50610781410482 0x10ec1fd85f10de9) (w 0x1a54459869b088a 0x1e1c0c287c30522 0x24cc0a68161020e 0x83c19f83730ebe)) (q (w 0x181412041458196 0x1c2406580dd028a 0x83c09e89030282 0x35c005413d85f6) (w 0x254073809501fa 0x4f41b983570e12 0x6dc403800a81cf 0x1d7c49981610806)))) (q (q (q (w 0x9040c2822b0ae2 0x39c36587610b72 0x39e334820f05f6 0x111435b829d0b99) (w 0x4f612084a70486 0x12f20a0c2670f79 0x5943b14145888a 0x93c123866e84cf)) (q (w 0x15ba073c03501ce 0xebc39f429d854e 0xaec45a431b867e 0x1d8c0db431d8632) (w 0x69c0ec88c70fd6 0x14bc39f41d98346 0x16bc24889ac875b 0xeb6229873f075a))) (q (q (w 0x107420d830508d9 0xece15f8828875f 0x7621e1c5f511d1 0x9c49f41d982d2) (w 0x6da1e4c41d0836 0x8ac118821102c2 0x116622c845a87d7 0xd6a22dc6f306b5)) (q (w 0x165c16f452f909a 0x116e150845a8a6b 0x1f742db86d51191 0xff4150833f12d2) (w 0xd7c110840c8a7b 0x88636a86ad093a 0x6aa24ec27701cd 0xae41bb41ab83e6))))) (q (q (q (q (w 0x15e60c3813c8a9b 0xd7c37a81f50b51 0x1a74160869e83eb 0x9dc34e42c18c8a) (w 0x1ee0c3807a8b43 0x140435b45b98802 0x17460c389070486 0x2a1d6c2a10759)) (q (w 0x11142e845f18f86 0x127624e868c8c0b 0x18361e383c10dc1 0xc7a203c40706bd) (w 0x179415f86a30922 0x18ee29181ee863f 0x253a32cc8cd12d1 0x3e4120466b888e))) (q (q (w 0x1a9e12781448d2b 0x1e4a365c7ab1141 0x1ab4316840d0922 0x23d42db85bd029a) (w 0xa84074811b0d52 0x118c17846f387de 0xa741ae46fd89d6 0xa7636a827506be)) (q (w 0x7d231bc2a70c6d 0x18dc0fac499092a 0x11540d5420b8416 0x14a429182e9035e) (w 0x9cc1358531128a 0x125631b835f0b66 0x14a61af82f706b9 0x1af231bc5271375)))) (q (q (q (w 0x125235ec0e7016a 0x82e105829d0bee 0x22c42e58275079d 0xcfc1af835d0552) (w 0xa5c246429d816a 0x1b0c2fd88af130a 0xa742d485af0d6a 0x3cc105847705c6)) (q (w 0x136c05a86bd01da 0x82e19f80e7093a 0x13da14ec0b51189 0x1b0c13989450c6e) (w 0xa742d985a90a62 0x132407980ed016a 0xb8e23c8622853b 0x9cc2b589bb03e6))) (q (q (w 0x8240fa82a90a4e 0x3b4079820b053a 0x39c05a833f0d7a 0x82614788a083eb) (w 0x11941eb82910629 0x82e26786db09d2 0x21ba14ec3ef131d 0x43c3b9854105ee)) (q (w 0x14541f7868e85ef 0x1a1a18ac2fb093a 0x23ac37980fd0b72 0x223434484450af2) (w 0x1a3c19f8373051e 0xa743204495849e 0x39c10d84950a6e 0xbec24e85150d1e)))))) (q (q (q (q (q (w 0xcdc2b74315862a 0x164416d835b092b 0x11c418f435b8b52 0x95c0a28688863f) (w 0x5143538642828b 0x15e619f8658828b 0x19ac35381f50d21 0xc7c0a2831505f6)) (q (w 0xc5417d833f07de 0x1b54356852e83eb 0x25a429e85b70986 0x14f61fe82a1067e) (w 0x1ab411084c30a5d 0x11d44bf42218daa 0x8842f188030d8e 0xcfc15083fd0a7a))) (q (q (w 0x1a1a297c0bd057e 0x63c297853d8cd6 0x121c363452f828a 0x8842c985e30ea2) (w 0x14f415083fd116e 0xcfc0a282bf0a5e 0xf9c46182f6828b 0x2d426d833f01e2)) (q (w 0xd7c18685b30a92 0x1a6c15084cf10f6 0xcfc33586a70d22 0x15e217bc3e3016a) (w 0x51417b80b501e2 0x127417d831503ea 0x39c0a2899d01ce 0x51618a849d05f6)))) (q (q (q (w 0x7d61fe82a10441 0x15d2110c14d0ecd 0x170217bc1550542 0xefc1ac84ed08a2) (w 0xc5602e87ec85f7 0x133c286832f0f7d 0x121e24c86f486b3 0xbde0aa82a105ee)) (q (w 0x107224ec6f90b4d 0x10e2162c419058a 0x77c3e5450d88fe 0x14f623584ea8a5f) (w 0x60e0db81830a19 0x143648c81c30835 0x12f425d82510741 0xefc0aa85888977))) (q (q (w 0x133c43a84e908a2 0x162612884be8af3 0x8122d3c7d50815 0x776045808503ba) (w 0xb202cc0590ed9 0xb2102c55f0b6e 0x18bc31485670e26 0x118c1ef84e4805b)) (q (w 0x172e17c85ec8b73 0x178e36a87030d81 0x1a1a31bc45110e9 0xbc2321c33f05ee) (w 0x11f426785b912a6 0x10ce22084010866 0x11041b983570975 0x16e63a7876c8977))))) (q (q (q (q (w 0x1a1a321c4bb0c85 0x194232cc33f0af2 0x190c05d86590866 0x5ec0cb44338d1e) (w 0x178c2db464380a6 0x196623282908bc7 0xf8c468866b90ea 0x1a2415f85e306ee)) (q (w 0xcfc17b84cf0d0e 0x1a4613a86508bc7 0x16dc0fa820b0d0d 0x1a1a0fac33f06e6) (w 0x23442bc88750cb2 0x1a240fa86a307c6 0x178c05d8651067e 0x7d632f84330d1e))) (q (q (w 0xc7a105c4bb0d0d 0x82c219c68907de 0x82e19f82f703ea 0x15e60db846909d9) (w 0x1ec42f1c1770f49 0x1d6c2d982b90ace 0x176232cc05f06be 0x148c22b845503de)) (q (w 0x8141bb85c1123e 0x1b5435a86c30bba 0x55419f85a90b5e 0x81605480bd0542) (w 0xaec19a83190f11 0xbee35682fa8577 0x18d407481470241 0x66418a86a90096)))) (q (q (q (w 0xbec2af85930b6e 0xcfc12882050e7e 0xa840aa81fd013e 0x12ec32883ef0d0e) (w 0x7d410580bb0a6e 0x197c0fa833f0866 0x82e28a868e83eb 0x7f402f85b90cb1)) (q (w 0xbdc34384010882 0xc644ba852885f7 0x17dc2fa86d50d86 0x1d242d944bb867e) (w 0x534045835f0096 0x14340a380750536 0x18d4451841b1232 0x122c474833308a2))) (q (q (w 0xcfc09a84bb11da 0x100422081fd09b6 0xcfc17b86870d22 0x1b54110819280eb) (w 0x8862df85b70ace 0x5dc11083ef06ed 0x11bc21b84390572 0x100417d864100ea)) (q (w 0x82c34381fd0882 0xcfc219833f05ee 0x1f5442140758416 0xb5c476422188aa) (w 0x1c4c2fd819906ee 0x18bc314862b0ace 0x7f4110856f12ea 0x210c35789b28443))))))) (q (q (q (q (q (q (w 0x1e4a17bc455066e 0x5542078527005a 0x11e417b856f0992 0xcfc102873f0442) (w 0x55405480bd09b6 0xb61f780bb0576 0xcd418c84770f9d 0x17b40dc8918840b)) (q (w 0x23b4245833708a2 0xa3c27c422183fa 0x136c11085f50d86 0x29a110c1fd040a) (w 0x159c1ad819700a6 0x5dc1bb85bf0d6a 0x11bc21b84390572 0x2ec26d833f0442))) (q (q (w 0x10040fe82050152 0xb5c47787b08177 0x17ec1bb88ed0572 0x18a431585670e26) (w 0x8160fe89750c5e 0xddc2de862d0f25 0x81423784370572 0x110420080bb0992)) (q (w 0x1a1c19f831f0d12 0x82c03a802d07de 0xa6c162402d83ea 0x2ee0f9840e80eb) (w 0xb6334802d0cbd 0x7ba0fac47f0f95 0x26a2102c28b1226 0xbc102420b88e6)))) (q (q (q (w 0xa643aa819904e6 0x5540fe85870ace 0xaee068875c8443 0x26e04d83b906a9) (w 0xb1610a872f04d2 0x25b217bc053032d 0xe643bd42fb87e6 0xd6e10789908633)) (q (w 0x259a1bbc24d0b8d 0xd144bb43b9849a 0x11de127860488ab 0x236a18ec3350639) (w 0x12a41b784170392 0xf7411584a309d6 0x1d4a20bc0e10462 0x17c3b64479904e))) (q (q (w 0x192438689228947 0x53443581fd0946 0x83c12586170e9a 0x1bdc34744a38846) (w 0x128e12584a30882 0x199437b844110d5 0x128e016824b0946 0x21aa25dc5850dd1)) (q (w 0x14542da88ab0cd6 0xb4347820f0496 0x3a409b44a38946 0x272427786510c32) (w 0x4de343829d0c82 0x11bc35a854d086d 0xa3c14c86230afa 0x110420081fd07de))))) (q (q (q (q (w 0xcfc2198137067e 0xa762e5848c826f 0xb425181370cbd 0x16c08a4137828a) (w 0x128e1d089488867 0x23e2286c3ef0411 0x4dc345452982ee 0x153626486e0826f)) (q (w 0x4dc016809f0f01 0x1a4091402d8d16 0x4de003817280d3 0xb22dac9c10d71) (w 0x7cc2b6402d828a 0xd4016414583f2 0x16e6253823e805b 0x8f425382150305))) (q (q (w 0x3d22dec1870522 0x1ab424e40f583ce 0x1afc087449d8de2 0x26ec171856a8b7f) (w 0xd1c07685be85c7 0x9ac13982e28b7f 0x5543b642e38176 0x197c34381fd00be)) (q (w 0xbc0bf45c78cd2 0x171e2e386408b97 0x10742ecc2b910d9 0x5dc0a685970f62) (w 0x4543cd876d0a8a 0x7f402f84410802 0x103a2e3c68b0b8e 0x171c32f46058a4e)))) (q (q (q (w 0xd3437545c78c82 0x27342e34619819a 0x18a60c481b68b8f 0x26ec05dc0bb0531) (w 0x118c156841e8c57 0x196640a86488c5b 0x1902335c2850e1d 0xfbc44a45c78b8e)) (q (w 0x111425146a98f26 0x128e01683730cee 0x61c12784770279 0x1ec02285cc8d5f) (w 0x7240ba407b888a 0xbc235ec1a1130e 0x1af21eac3d507b2 0x194414c88cb03d6))) (q (q (w 0x43c2a382750b0a 0x129c200823d050a 0x4f403d80e9093e 0x1a2c222824f0dee) (w 0x171c0c383730946 0x14d42a2413d8cd2 0x16e219805b0672 0x5ae200816b0ef9)) (q (w 0x260a09ec9cd0279 0x11416740f581ea 0x9b413c856a8867 0x251415286e68947) (w 0x4420642a582b2 0x18ac0d4840e881b 0xa7a2e3c5270a6b 0xdd41f2859d066e)))))) (q (q (q (q (q (w 0x4f609e8640853f 0xb3c16e800500e9 0x1ec421c82b90656 0x1d634384010882) (w 0xe8c1ee85cf0dd5 0x1aac345437586e6 0x167615682f087cb 0x28c058804f0b8d)) (q (w 0x2c407985c68b9f 0x1ad435440f38146 0x1abc4a745c78d86 0x171c074862b888a) (w 0x23d4003897c8d5f 0x129c200804b047a 0x61c315807b0226 0x11142778373049e))) (q (q (w 0x14fc31580e907ca 0x23ea357c3e50d5e 0x1afe08985450a3e 0x6640bb815500e9) (w 0x158403ac65f0f4a 0x42c07985810e36 0x7f41f2813d06e6 0x173c03a40f38cbe)) (q (w 0x171c2be855d0b22 0xdcc32f81fd01e6 0x1d635783e5027a 0x19a2079c1fd0d7d) (w 0x2384244407580ea 0x197c0c3843f08de 0x44c15c82d700be 0x152435a85fb06f6)))) (q (q (q (w 0x181c307833d094a 0x133c25786eb0c26 0xdd428c868b0746 0x2b404f83730ca2) (w 0xb433980f1027a 0xdd6267894a8217 0x3ca1dec3bd05e1 0x1d434740f380be)) (q (w 0x2b41ba865087cb 0x42c09e83e50a2a 0x1a9c079865a86eb 0x19ec09e80f10a2a) (w 0xdd4016810b00ea 0x14e406040758cd2 0x11744db40c18a3a 0x54c19b848f091a))) (q (q (w 0x1d432040f38b3e 0x4f606a86908217 0x8c09d41538216 0x93407c83f686eb) (w 0x51c14281e287cb 0x1aa20f1c91106ee 0x1eb446d43f781d2 0x1c044c480f506de)) (q (w 0x61c12689070486 0x205432f40f587ba 0x1b0c1fb865101ea 0x1a3c25986070d6a) (w 0x42c345851904ea 0xcc402440f582a6 0x2a024c2cb087e 0x19a20a9c0c901b2))))) (q (q (q (q (w 0x1eb40ed40f581ea 0xfde04f861483b7 0xdc409283750e19 0x9d432880d507ba) (w 0x23aa1bac39d04a2 0xa6c18a445d84ae 0x8841b886350b36 0x194406a83dd028e)) (q (w 0x1e3c220868704ea 0xe7422e865f0846 0x42c07a866906ea 0xc56016867301eb) (w 0xdd604f833d0dd5 0x9a21fbc3f70b81 0xd2c25542698262 0x2304443836888bb))) (q (q (w 0x1d6416f44e589ca 0x15761ce85888a73 0xa622c8c3ef1345 0x24ac32041ed83da) (w 0x24122e0c20f0d56 0x16fc4d845c780ba 0x128c055c2830156 0x16fe25986130a92)) (q (w 0x1e4a0f6c28d03d9 0x130c25886070d86 0x173e2e58192851b 0xfde35683f70939) (w 0xc7e2f28493063d 0x17b224ec18b0479 0x25d424682f904fe 0x181c36184710ff6)))) (q (q (q (w 0x9fe258860f0bf6 0xd622f2c0f50d11 0x161c0fe8299050a 0xf5432f84b10c26) (w 0xd6634784cf09d2 0x18561ac84ef01e9 0x13a422884a107ed 0x9d432883dd09da)) (q (w 0xfde25886090cbe 0x190414c84f10b7d 0x11440d5848b0492 0x7f41ac84ed1016) (w 0x17ec30985870cbe 0x11e432884b10c1e 0x1a9e34383f70cd2 0x13c412485bf0c81))) (q (q (w 0x122c0e482990e9a 0x7f4228846b0356 0x183c2fd86130b0e 0x130c3c945bf8962) (w 0x1a9c1ec85bf09ce 0xfdc33484790ca2 0x1a1c25886070d86 0x17921fbc65f06b2)) (q (w 0xd6427784510ff6 0x17ec10d865f03fa 0x1a222dfc4b10c1e 0xf54186861504fe) (w 0x136c10d85bf09da 0x101432f81fd06b2 0x13c4055427f87ee 0xa640f6848b0946)))))))) (q (q (q (q (q (q (q (w 0x183c2c385490bf6 0x242c32084b70c26 0x139a055c1fd08a2 0x9fc33480ab051a) (w 0x19a2055c65f06b2 0xf7423c84ed0b7e 0x232a055c0ab0ca2 0x204a0e5c3dd0396)) (q (w 0x51c0e5405580aa 0x100422641cb81aa 0x11440a6841f0842 0x1fbc24781990536) (w 0xdf20ffc1ff00ba 0x1a8c15f84970762 0x2de05b82a484ff 0x1032146c1f302f9))) (q (q (w 0xc5a0acc78302b2 0xbfc20c42a5841e 0x12aa17fc33b0602 0x133c0c182110d76) (w 0x84615f87448307 0x1e4c1f784930d45 0x16b218bc6c30d6a 0xf9c351433b813e)) (q (w 0x122c19b820b068a 0x9cc27584511366 0x181c35a81fd04d6 0x133c25b860f0bf6) (w 0xf7434843598d12 0x197c334835906fb 0xd6625680ab0a32 0xcf435183e311ed)))) (q (q (q (w 0x2584237820f12c6 0x133c34484030d0e 0xf9e48586408763 0x5341b884e30841) (w 0x8441d181990536 0xf9c084805f0676 0x1bfc2cc83590762 0x18442c385670d6a)) (q (w 0x146425b86130c0e 0x1a24055865f03fa 0x2ae256844d06e6 0xa108c29f0945) (w 0xd1c4248555016e 0x1a8c3ef827f0ca2 0x11bc28583e31296 0x1ab4309853112c2))) (q (q (w 0x181c37f86b50c12 0x15a433484cf095e 0x14343474003831e 0x1b0c05586410006) (w 0xe34384af0c0e 0x144c07483e30fbd 0x71435e40b78486 0x9d432883dd09d6)) (q (w 0x11bc0bb80b70522 0x12b422489611006 0x19a426786870156 0xc28c824d0ad2) (w 0x12b425786070dfe 0x2592001c0ab0c82 0x25744d540b7868e 0x1bfc35a818f057e))))) (q (q (q (q (w 0x5641fe84b70c0e 0x182435686130a92 0x25e20acc4b707fa 0x5641638801005e) (w 0x181c37f86130a92 0x13343344159896e 0x1a1c00180ab02b2 0x123c19b85d48007)) (q (w 0x232c2ab845104fe 0x9cc207865103de 0x63c145829704ea 0x17ec30386ff0d6a) (w 0x56626784b10c1e 0x51c09082bb0e15 0xf74301863500de 0xddc0a982750ca2))) (q (q (w 0x232c3284153849a 0x54c148846504ea 0x190434784cf02b2 0x181c18b80ab0006) (w 0x36c1a941538962 0x54c20286410cd2 0x25a20a9c0ab0006 0x1ad407889cd06ea)) (q (w 0xdcc1d184b70c0e 0x9d43288109095a 0x716355868e82b3 0x56413fc9330cd1) (w 0xe05581530006 0x6a40f9829d0355 0xe00186888157 0x19a20a9c2210d0d)))) (q (q (q (w 0x19040a981599216 0xc25886130846 0x6e409b41538cbe 0x64c0bb8205048a) (w 0x27c1428833029a 0x25e42d18299009e 0x1d4107810906e6 0x108c0fe81530212)) (q (w 0x15242c3865f0006 0x13e25886130ace 0x19a203ac4ef0629 0x182c31a413784ea) (w 0x54e46581cb08a2 0x6431a81470275 0x2c0a981eb0402 0x9340c383e503c6))) (q (q (w 0x4dc32883dd01aa 0x42c027868f099e 0x6600180750006 0x1a3c12381870549) (w 0x170400c804f0006 0x7f44d340198032 0xaec0c5800a809f 0x11bc31a8439028e)) (q (w 0x13ac228848b0c16 0x12cc30785fb0802 0xf8c3b7800a80eb 0x12a428981470576) (w 0xa441b7846f0c6a 0x1194208848b0c16 0x10043c284eb08a2 0x1d426780030032)))))) (q (q (q (q (q (w 0x181c35a81370ca2 0x1e14259860f0bf6 0x100432f810b03fa 0xc07a84cf0032) (w 0x35409b865080eb 0x42c334837d00ea 0x190203ac90b0006 0x184c2a48075035a)) (q (w 0x16f203ac65f096e 0x99c08580f5049a 0xc00c84010886 0x764033800a826f) (w 0x71209dc25311ca 0x106c09d86410306 0x99c09b816907fe 0x100403a844302d6))) (q (q (w 0x107a001c0030032 0x1a2a00cc16f0566 0x112c3c780758006 0x9d44a58650826f) (w 0x1e440cc413b899e 0x16420a9c1fd0766 0x1a3c32082bf00be 0x4dc09d86890cbe)) (q (w 0x14540a9868e8277 0x1a2c320815500be 0x4ec34486870cbe 0x4de33481370006) (w 0x4dc225872700e9 0x54e1ce87988277 0x16640f682110225 0x17a432885870a92)))) (q (q (q (w 0xc7c18e84170bd6 0x1a1c347824b0766 0x197c0a9864100be 0x4ec22580750a2a) (w 0x42a09bc689026e 0x4ee09b80750aba 0x92c25f820f12b1 0x208209dc0750276)) (q (w 0x95425487e70606 0x3d406d839d0462 0x1d409d8515026e 0x150a07ac07504a2) (w 0x17c125820f051e 0x7f407a810b0c82 0x145409b865f0d1e 0x1f1a03ac0750276))) (q (q (w 0x150c14286a5093a 0x14a43d240f5841e 0x15142a3851f0b0a 0x11dc4a7413783fa) (w 0x126c37a413b888a 0x54e0aa82a10ae6 0x1c020b5c9010485 0x38c3f941838702)) (q (w 0x208c209876a8353 0x6ae393875f10ea 0x13e20dcc39b11f9 0x90c1c7828507c6) (w 0x7541e280c0838b 0x122a060c5230b3e 0x8e421c41cb88a6 0x44c43b82de83ab))))) (q (q (q (q (w 0x184c30885490b32 0x78e356884083b3 0x10fa100c2a11081 0x20f2108c4010c52) (w 0xedc1fc42218c66 0x43a129c3930722 0x1462006c113001a 0x95627684eb099e)) (q (w 0xcfc100879f0d45 0xa5e254830284cf 0x44c01780310855 0x40c04e402f9092) (w 0x7fa018c351042e 0x17bc23041ff8672 0x110420e429d8ada 0x15ec0f38980853f))) (q (q (w 0x23d2152c1b10312 0x2a163c24f088a 0x61c0d183b900da 0x19ca18ac3e5049a) (w 0x211a18bc02d0006 0xbc218ec153092e 0x242219dc3f507e6 0x226c1c843538492)) (q (w 0xe641a481010632 0x222415e82da86b3 0xdd6231841e86e3 0xe521bbc0a91389) (w 0x133c289437d85a2 0xc721c7c5110a36 0x176c100431d816a 0xe6c2c443b18c42)))) (q (q (q (w 0x10fa1dbc5150767 0xb4c20443b98bc6 0x2940598526878b 0x10dc0f28484814b) (w 0xe5c1b641e58876 0x44602f811087cf 0x10fc21b8187089d 0x12ac1dd82f087ef)) (q (w 0x20ca1ffc4010592 0xd2c37e440d82de 0x89c1ea836f0942 0x103e016810b0cee) (w 0x1046490834d04c9 0x844240859d081d 0x105e26984d1036e 0x103c273847d0a31))) (q (q (w 0x10fc21d84150826 0x105c3c2800b0316 0x103e0b6816f0802 0x17c2a281fd10c9) (w 0x135422e4415835a 0x19bc08585a0882f 0x106612386810212 0x10740d6829b10e1)) (q (w 0x1a0420084190cc2 0xb9c24544198572 0x154c2f9801708f6 0x17ec2ea87a505ba) (w 0x164419a851f0b2e 0x15140fe83370d62 0x105410d805f0a72 0x110c3308259035a))))))) (q (q (q (q (q (q (w 0x42421184050832 0x6b615c868101e2 0x153c2ac83d102bd 0x4c076851d0a4e) (w 0x66408a81130066 0x3b60fe805f0f4a 0x1384249849108b5 0xff44e1883684b3)) (q (w 0xc0c15b836c85cf 0x16042b089a6856f 0xf4621a819886db 0xc9e04583270105) (w 0xf9a20cc34907cd 0x961a48029004a 0xa6195832f0725 0xce02880330225))) (q (q (w 0x26604a80990271 0x4e63098567134d 0xbd415543e78966 0xbd619a84948557) (w 0x1a3214fc401053d 0x7bc14c442191fa 0x102424b86d68857 0x13143a086210bb6)) (q (w 0x10d613d860c8813 0xe1c15287c91301 0x113602f8524854b 0x1b1a227c5951365) (w 0x188437f85db078a 0xb821e2c3fd0c36 0xb3445c445b80ae 0x22f409f887e88bb)))) (q (q (q (w 0x27610c809c827f 0x86644588d905a1 0xb4602b80510a45 0x11de16182bd014d) (w 0x11c437f86c30fad 0xe3415c842688f7 0x24321c6c33d092e 0xb341c8442785d6)) (q (w 0x85c0818240891f 0xf601e88b8892b 0x2a0f1c1e30bed 0x50c467849d812a) (w 0x128e26a887a8287 0x21ca266c2b31095 0xd241cb88c10286 0x2240a380788287))) (q (q (w 0x79c2424079810e 0x11c40f1848a89c7 0x8c18382b483c7 0xa84229872c8047) (w 0x20a2183c6ad0daa 0x1ca2276c2090f56 0x61c12384451272 0x2b432744f182ce)) (q (w 0x18ea056c6670c7e 0x148a27cc0eb01de 0xf32286c0eb01de 0x10e2172c3d305ca) (w 0x8ac11a829109c6 0x14aa1e6c20f058a 0xf4e107822b0472 0x1f2c288c1e70489))))) (q (q (q (q (w 0xcac1e645258312 0x12840d984010876 0xf3604b8351069a 0x8d610782350455) (w 0xd3425084010589 0xf3421c42c586a2 0x100404b82c5046a 0x12ac38e8090846b)) (q (w 0x6d4200820f046a 0x89c1d740918366 0x2441e980950d4a 0x12ac13284d304c6) (w 0x83c20081b3046a 0x8d613e864c8123 0x5b411780cf0791 0x83c2008189036e))) (q (q (w 0x141c27142658122 0x25404b82450956 0x10e421d832b041e 0x8ba04bc40104ca) (w 0x40c16742c582da 0x25c16281b70a4a 0x99421d84390656 0x83c20080090122)) (q (w 0xb2c29284848123 0x62c21d8439008a 0x2440058401041e 0x5bc1e4822e812f) (w 0x83c200809704cb 0x62c132800a812f 0x24410784010872 0xa4404d86d884cb)))) (q (q (q (w 0x25c4b184cf08fe 0x9941078401127a 0x106c0b782b4812f 0xd54176846d0e4a) (w 0x83c200871d0956 0xb1204dc0970122 0x83c200816d0792 0x62c3e4843a8597)) (q (w 0x24400582650802 0x11b204dc2cb0136 0x5bc20e841b0562 0xb2c04b84010136) (w 0x1494219843a812f 0x100404b81890902 0x2a04bc265041e 0x26e005816f0efa))) (q (q (w 0x24420084390316 0x5bc0054265812e 0xb141b2841c8597 0x141c14884ab02da) (w 0x11429282450f92 0x100404d818b0876 0x99404b8091041e 0x26e02f8852812f)) (q (w 0x8ba132c2cd0ff1 0xd560058027109e 0x83c1aa82cb0839 0x100404b82650122) (w 0x118c14884d88123 0x25e176826308ce 0x1cda018c2270061 0xac41ba4355869e)))))) (q (q (q (q (q (w 0x19621b2c16f05e2 0x21842cf43758136 0x18e433282d109ee 0xb7416d833506ea) (w 0x181c36186090daa 0xb6e25b86110b32 0x17c16e88250b35 0x1a7c322866103fa)) (q (w 0xdd6046829b05b6 0x19840fe836d0e31 0x18c21b6c69f0c8a 0x9520ffc63903fe) (w 0x89c295813307be 0x130c1318375083e 0x258c1798463050a 0xbc412482450956))) (q (q (w 0x2c24a810306a2 0x83c200835506ca 0x10c415c84430882 0xdd616482cd0122) (w 0x4b426c82c50521 0x32c29582450956 0x83c200810306a2 0x5bc06e822e875f)) (q (w 0x10c410783af0016 0xebe17682cd0122 0x170a1e4c8310d39 0x43c32383cd84fa) (w 0x12dc3098549013e 0x2c0b7822f0792 0x83c12280e90206 0xb3404884310882)))) (q (q (q (w 0x7fa087c375075e 0x27c00d81dd0442 0x18442cc86130ace 0x8bc25b860f0bf6) (w 0x12ac1a8800b0292 0x119c18080970792 0x83c20084130616 0xb3404884430882)) (q (w 0x6e0878375075e 0x25e0b782b1083d 0x7340f586fb0791 0x107c0118291050a) (w 0x98c26c829102da 0x25c00583510956 0x110410784010036 0xebc17682cd0122))) (q (q (w 0x17c200dc10f06ea 0x10c410784950c2e 0x9c11740978122 0x83c200816f083e) (w 0xffc018841e821f 0x43c00582b506a2 0x25c166820f0802 0x1841b040318036)) (q (w 0x166430486d505b6 0x1382030c4b70c22 0x198c32580978796 0x18416c873a821f) (w 0x18442cc86130a92 0x25c2e14061896e 0x43c03080978c8e 0x135425b86090c3a))))) (q (q (q (q (w 0x12ac1e482850986 0xd4417880cb048a 0x27c107808d0206 0x43c2d6809680c3) (w 0x12dc26186090c3a 0x3741a783c90956 0x27c030800b05e2 0xc42288413045e)) (q (w 0x110410784010036 0x24421882b90886 0x6e1ba82c9059a 0x924018c4950015) (w 0x9c4155406186b6 0x1cec00b81bf02be 0x18442b38599134e 0x26c046c4b70c26))) (q (q (w 0x18f433b821b03fa 0xb34030801b0cb6 0xae42218441080a 0xdea00dc0910862) (w 0x163c29088b1068a 0xaac19b83350b16 0x16644d3873b002e 0x181c30885670d6a)) (q (w 0x7f404d84b70c26 0x5e33882b90c7a 0xd6c124870d0481 0x101432d8677002e) (w 0x10c42218441041e 0x17c200bc01b0122 0x83c1ad82490d2a 0x1f0c3e2824080c3)))) (w 0x25e0488431041e 0xd432e85ad0c7d 0x197 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,139102516093015),(3,117657945956485),(6,153933305790469),(11,8523427202930069381204),(12,8707894651364685815941),(13,8523427204580209385653),(15,7969880750134456926341),(17,14228693133),(18,1121514519010779269),(20,1076479072627450006),(22,16979255381),(23,108209191496116882018344967),(24,968375086095581316),(25,153934245339143),(26,8120885333),(30,972895731307323527),(32,126457663250575),(33,7969822193993922060423),(35,999917878961823879),(36,69823804943402543954854023),(39,162730472669209),(42,1261030437598470149),(44,1771072098453726330897),(45,38484584857617),(48,1031433728222871705),(52,65287897906426778783719557),(58,1139536064345866327),(60,4219246330294658315468693994274948),(61,9187519004480455909527),(62,13825794191),(70,2454419175439734264207094048956441),(72,127558852845749),(73,12544200348019135275027),(75,1040457421360136373),(76,720662262176702604),(77,544974042382540825),(78,7748474768760792842387),(82,1824004580007124998),(83,3320796782121629925382),(85,911162256884100628022653730863),(86,7896017197252722999317),(91,1540282755445891091),(92,9150287705672744869909),(93,222122824155189),(95,12349243444),(96,2535531480880623379406947543465988),(101,7895963151856090914836),(115,92914571714612),(118,732945131827904345614242357273),(121,119697233517493174460170281),(122,69822255299741883539070984),(133,1139537711398584407),(134,1697870804890583048),(136,10330559516385485201430),(149,7969822190145161552008),(151,8080475631340185878675),(155,1265609361892646937),(156,1697883450549501977),(157,1148554809680666774),(158,117108257234997),(159,14093884498194371297303),(160,572025877991931974),(161,1121518367771648213),(162,27448000561),(167,108205649932928860409086015),(168,1333121018059104264),(169,3726683702385613021204),(172,14295441460),(173,881501563282706316697627066372),(181,8486430124843791220886),(190,2140029502325107515398),(193,977399330800861350),(200,886464203846024866999950450725),(212,8449568153646822473861),(213,1153061709319970997),(214,5030609579222663386545031333478425),(215,217707194990636),(220,9408979025201223631001),(221,99516943638678),(222,202317522141229),(226,945851479941218425294440882286),(229,1657393389731881008),(234,8781695141208057651351),(236,113949449821436900731461640),(237,139650795970704),(241,4685959440113609506864),(242,9371990951566763475142),(246,175930383654953),(247,26575626284),(248,21475221521),(250,1148545463832322223),(251,1603338098971279396),(256,1603340847884836949),(258,459401799561175046),(259,1148519071996018838),(260,210015244574814),(261,4095641104608263618604),(262,85772108210197),(264,8781690636507039613100),(268,77077507502626044578029774),(270,108209708004950944006864902),(271,84122774159492),(274,98967322140813),(282,116558702551124),(285,631424986680919950936589779111),(297,9371918885175290282134),(298,139104865845468),(300,14020088505353087189077),(303,89471357796387604540751878),(306,1044962122311327879),(307,3984960646214528458837),(308,75565907362117206267887762),(319,15369314356),(321,1261055727171215367),(323,69827377963095),(326,2140043013123989626886),(328,17114325164),(331,972894631259168916),(334,37480722248663321169739820),(335,1121523316177797284),(338,628943666177883989524696465574),(341,11953940565911451246596),(347,8597155632980245651604),(349,8117288054694513614981),(352,76776087821518380733227090),(354,1031423832416952468),(355,1121523312151003272),(357,1031423831544316038),(360,218254735982601),(369,222109872406581),(370,1567320846287667228),(371,1612464595372122159),(372,224306412503116),(378,558497487125094428),(379,1333091880732508167),(381,1148538315932745878),(383,1044961022799651022),(385,972894631594926228),(387,1878069770868924436),(392,1603350193599184932),(394,1044962118485704857),(395,16979533911),(396,122060220833945),(397,3800484193329906098198),(398,12544240880417660805145),(399,69825901346903),(403,7637744768020833730696),(404,972895731106570390),(413,140202699579596),(425,959366238378950809),(426,1139534965237276850),(428,1035946126090641542),(429,125906229338245),(433,9224389969681868800149),(434,76473007717344430653874309),(438,9372062974521218367524),(440,13209345994085242626116),(443,1787975784867209222),(446,69521425950599287017750662),(453,14966907031),(454,108207052182773762571952211),(455,1148554260395049150),(469,812144282262558970079211028548),(470,563005484933226578),(472,1715930838569099349),(473,140754200223897),(475,1148557009912258713),(476,732932442866625877600647847961),(478,75566055071188231870718099),(481,27649753105),(482,14056914439506230026321),(486,6678405983748827881496),(488,1771072098453726347272),(490,139103053717710),(498,127004935659667),(499,544961945942655001),(501,828761848916811924),(507,9150657044280147460294),(511,571997517086064444304044474523),(515,102762421355449467036540948),(516,38388006945227194952753220),(517,1603340847884836900),(518,125906229297285),(519,2821381866108212975871011481478573606885589079),(520,8338887690853832376467),(522,47831507566617),(523,1148542164492001458),(524,1121514519011033236),(528,1148554808674156668),(531,17047478477),(533,217724777529388),(538,4612104899927212507182),(542,1071984270166769833),(550,187469484204052),(551,180876911181865),(554,188022595969049),(556,4612176960270029504558),(557,1477224662806241285),(558,1040450275608535175),(559,14021128846212858519629),(571,3800434649884640452626),(572,1153060607123431581),(573,1860056472005165118),(579,30528513261094473547677716),(583,8523368657784918950023),(586,118209849376915),(590,83023128215684),(593,9445881510103007060174),(605,28724158512),(611,1711436585126027349),(614,8449599695888791535749),(623,102763306844201001100148742),(625,139654017433791),(626,633901773896604304574244364498),(630,572013784303648838),(632,1121523312956350597),(636,283750967458062340),(646,218254736023556),(648,1076458179221831830),(654,213856219611140),(655,3481897),(657,218254266122244),(659,222652312633348),(662,15384967400829044949012),(663,1044962122512343215),(664,3547445),(665,1860053722890649650),(666,222122824687669),(667,98966247743509),(669,3252501),(670,9335178526562966929580),(675,3514649),(676,3547417),(677,131403989008559),(678,38387933023129165116063788),(680,3252517),(683,3252519),(685,12147957908),(688,3449129),(689,2064437),(690,163282174902280),(691,3547433),(693,222105241501740),(695,4575211414528572620828),(696,16711590021),(698,25692699239112873404039188),(699,31131979875570177766735876),(700,9445872497405053059246),(707,3547457),(708,140754200232089),(710,3318085),(715,3481929),(716,3514697),(718,1031444175731146949),(719,217709342736460),(722,3318109),(723,4058770141607484588068),(725,2941269),(726,66523205148692),(728,1720506462113882237),(730,115465624213971494951698470),(732,124807321944214),(737,6678405983748827086872),(739,162730472669201),(740,16912711733),(741,1324114368627269641),(742,1044962122311188649),(743,732949363068038787095003955209),(744,77682892794679635838574742),(745,202317387923473),(746,222657480679500),(748,180333263233032),(750,3481957),(752,31133566489239492101455880),(755,3481959),(758,37480722248671019093557292),(760,896317492863058052),(765,3481969),(766,7969822190145161576581),(768,1148557009912398040),(769,8120680465),(770,238716070226083844),(779,101167217918085),(780,1139529467276009619),(782,3416445),(783,3136320334185749331972),(785,572017632124321840),(786,3394583752915957235732),(789,136904701190294),(790,9335083949870810767524),(795,140204713123949),(801,1333122117772058631),(810,3394583752915957219336),(821,860279341270245384),(822,86321931657350),(840,1278005),(850,104465954152598),(853,69827109249049),(854,3416421),(857,9408812373322977894598),(858,3383639),(859,1071984270166614182),(860,1720444884832018494),(865,3383679),(866,4686036004056188289104),(867,1612349146651205702),(868,66522131382292),(869,1616862092127354942),(870,140754603188444),(871,1544781406935744532),(872,1603350193733673028),(873,13135613059885548470292),(874,3416405),(878,25703202864),(879,1139515171880190106),(880,3320765255823988736044),(881,101167217746067),(882,117110337872019),(884,21476401200),(886,101715093651496),(887,105015844151461),(891,1148557009912398008),(892,140754468700269),(893,8120680496),(895,3383655),(896,116010826121366),(898,1531270607113969684),(899,959367887847833757),(900,12349513876),(902,10268893316),(904,136904768684213),(908,21475876912),(909,3449161),(910,140204578291884),(911,1153061709319880926),(913,125906430894253),(915,140754200363189),(916,136901345706132),(917,2793801),(919,137454121795771),(920,10920927384338698674214),(922,101167217746053),(924,162730472685576),(925,1477224662940590105),(926,153941761531912),(927,1531279404817883218),(928,1711436586065633372),(929,9445881505702410076332),(933,1531305793096949828),(934,12349513892),(936,1477236208819634246),(939,11363577184513824161817),(943,16711590052),(944,136901949825174),(946,1531332180906229780),(952,15975263202941212065817),(954,2629913),(955,279249566853939220),(959,176473294159880),(962,137454121820307),(963,136901949825159),(965,576949881743031782161312530582),(966,62870046267194771252543621),(967,136904768659609),(970,136904768684185),(971,136904768675993),(973,216195324652494868),(974,1474685),(976,1153058408234655928),(977,1121523864994226360),(978,1333091880732508185),(979,1612349146651058246),(980,115465624470698665555320926),(982,17047216301),(983,1044962122512515238),(984,1121523316177813670),(986,77077544414117043620905126),(987,187472101801992),(988,118761685827731),(989,14429642884),(990,210015244755031),(992,1121523316177961144),(993,109413756452999),(996,139654017376430),(997,1071984270167023791),(998,101166211055679),(1000,7969961814928219381896),(1001,65288783476258500376731781),(1004,828761848245624985),(1005,138001058799764),(1008,631424986680775784063212077078),(1012,1071983720276738214),(1014,180324470497288),(1016,1040432680938946695),(1018,9335183005970720981142),(1019,1612349146651205670),(1021,1657394489109307440),(1022,101167016493119),(1023,1148519072197345430),(1024,1612345298226036774),(1025,1612345298226176038),(1026,97318457376933),(1028,8523817008),(1030,139104060407987),(1031,9335079442972044320940),(1032,1130522268155822230),(1034,8523817001),(1035,544961945942671368),(1036,544961945942654984),(1037,153937332346899),(1038,130307430523052),(1039,99517748903973),(1041,140204713124045),(1044,1612358492500041798),(1045,12101519022650443505689),(1046,1788082989398564889),(1047,153934379556886),(1049,12148048020),(1050,815235655193903236),(1052,66526292287513),(1053,563016480787832917),(1054,66522131365896),(1055,66522131382280),(1059,1531279404348096532),(1061,990910129817288852),(1063,108312969494662),(1064,1333088032240345093),(1066,21475229743),(1067,1720444884026376251),(1068,544992186337902630),(1069,104465551245351),(1071,999917329072046230),(1073,33249260383959851418828825),(1075,886432171481282684980134993958),(1076,8412688192243149996164),(1081,1121517267924459668),(1084,117110136283270),(1086,8523395679932774531204),(1088,8117490718327281189009),(1089,69826371108912),(1090,139654017458350),(1095,1477236208819552264),(1096,4665489063924366846413394807013524),(1097,7969822200040766210183),(1099,999917878962176153),(1100,7969961814927749488775),(1102,1035946675980648595),(1103,196819494387791),(1104,1720444883556876350),(1105,1121526065091354820),(1106,972895731307823254),(1107,99516339626118),(1108,140204713124060),(1110,202322018680940),(1116,972895731307823239),(1117,1531279404817883156),(1118,572025880273862718),(1119,1126026915805282482),(1120,990910679573217413),(1125,1139548160517644445),(1127,1121518367436087446),(1129,9408960992110882447510),(1130,175926021529617),(1131,1153058409308528856),(1134,4058770140507771895876),(1135,1139528917520195737),(1137,968373436022988947),(1140,24696963089),(1142,202317522141225),(1144,999919528296767638),(1145,101166211055763),(1148,1441249748434731056),(1150,1148557009912266936),(1151,126035018141776923609833493),(1152,126457663250599),(1155,1040432680939102358),(1159,139105000063069),(1163,3763397025106856566790),(1164,71335183677961894102401192),(1166,127008962560169),(1167,1842018980395655174),(1168,959366236768223379),(1171,8449626711987856973988),(1172,16040902799),(1174,12148088980),(1175,83021248274452),(1176,6789203551126372425748),(1181,81921736646678),(1184,1720497661725851751),(1186,11363649242107861958661),(1188,136904768684201),(1191,140754200363177),(1194,1126026365982359730),(1195,3800484193329906098217),(1197,1540278906014343187),(1199,210015244632123),(1204,1540287703248683030),(1205,1603336999258398788),(1208,9482775003198496850098),(1212,153937466564616),(1213,136904567357609),(1216,8781695141205238923414),(1219,8560118009301034123397),(1221,99517547618454),(1225,1148555359906676908),(1227,10920927384338698674184),(1228,968375086901149849),(1229,1720444885033345086),(1231,13134545706773861802025),(1232,97318457409577),(1234,8191322751510926114966),(1235,1333091880732491801),(1239,572025879065829446),(1241,202317387923497),(1242,9408974522153567109310),(1245,222109872152620),(1246,1333091880732368901),(1252,12147990681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752305,get4 s2752305 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752305 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc32e81390c7d 0x105433040dd806a 0x110c22086810c8a 0x19740fe80dc821f) (w 0x4e6221810f006a 0x11040a4c1ad0c89 0x32c048843100c2 0x6c00b8097013e)) (q (w 0x244221843100c2 0x18fc04d8680812f 0x25c11740cb8cba 0x53409c4097841e) (w 0x10c40308017012e 0xb4200bc01b0122 0x3c44bc837b068e 0x18e415c826f035e))) (q (q (w 0x1524001866300c2 0x12dc30386b50c26 0x7f40fc81f30cc2 0x24421884430882) (w 0xe8c15b401b802e 0x21e419e8097845e 0x83c074804506f6 0x181c35a82b90882)) (q (w 0x10c400b8061096e 0x184c2c388f90122 0x244218820f096e 0x534087401b8036) (w 0x24421880610273 0x4de09b8114835b 0x6c0d681490e99 0x24421880610882)))) (q (q (q (w 0x32c0fe808c8037 0x6c32e863f0d02 0x110c220821b080a 0x18400b83570572) (w 0xbc200dc0910862 0x133400c83b50612 0xdbc1ed81328033 0xffc1dd8061855a)) (q (w 0x2c08189210822 0xd2443c84ab0032 0x5c00d82cd0592 0x18200bc20f0802) (w 0x95200cc3bb0692 0x1364099846507ba 0xbc419783f50422 0x10441ca83bb0032))) (q (q (w 0x24422081031242 0x83c1a484ab002e 0x5bc11740198802 0xcbc28284e28037) (w 0x62c1ca843f048a 0x38c00d4061820a 0x2c06780188037 0xd2425580610036)) (q (w 0x6600b820f0802 0x6dc10881890a21 0xb1400dc017041e 0x1004067820f0822) (w 0x1104107809680c3 0x18407c834d0032 0x25a030c0cf0122 0x83c00c80910882))))) (q (q (q (q (w 0x25e165822e811b 0x8ba046c2490119 0x23411540cb8272 0xf64275408d841e) (w 0x1a0c35586468267 0x4cc09cc28f117a 0x104c34782f1021e 0x1204124822f029a)) (q (w 0x6dc237847f0a96 0x5c048820f0422 0x2341a584a10032 0x3a416b837a821f) (w 0xa44237824511da 0x1ef40bb8649087e 0x1b0c2fd88190326 0x181c30785670d6a))) (q (q (w 0x12d40fe86470c26 0x4ce31f86390006 0x122424681f308b1 0xfb416b87e108de) (w 0x19941bc837b0522 0x25e422a80f10cc6 0x13c32e80030d56 0x15242b386b50bf6)) (q (w 0x12dc30986070c1e 0x83c200881f0266 0x6400b80910886 0x96c046833d0942) (w 0x24410780cb021e 0x3b4331404f8032 0x32e39c865c811b 0x13a099c16d124d)))) (q (q (q (w 0x1214148824501fa 0x5c107818b087e 0x4cc08781b505d6 0x13a0a4c401055a) (w 0x1840a4800b06b6 0x13e20082ad0266 0x121426b829104d1 0x19220a4c20f036a)) (q (w 0x1a0209cc6c90272 0x12ac19e81390582 0x152c113862d09b2 0x1ed400d81b701d2) (w 0x62c21f846f0292 0x38c06d80e10016 0x1104107804f013e 0x18400c80170122))) (q (q (w 0xab409982ed05d6 0xa44271404f8802 0xbc420b84e28273 0x1a1407686648293) (w 0x12dc30985670a92 0x1524046868281db 0x3b445e86130ace 0x5fc065408d896e)) (q (w 0x3cc02f80ab0aae 0x132404680030cba 0x3b445e895f09ea 0x183c2b386c30bf6) (w 0x23625b86130c0e 0x8dc117809f026d 0x5c10780f5081e 0x7f402f80190d02)))))) (q (q (q (q (q (w 0x24422084430cc2 0x32e36e84f48157 0x7f4055869d098a 0x11f404686610d3e) (w 0x10141428149061a 0x110c107821b0846 0x10fc237802b009e 0x6400b84010316)) (q (w 0x188a055c0910882 0x1a7c0fe828f07de 0x232079c6810cc2 0x121418680ed051e) (w 0x23623780f30436 0x6c40da893b021d 0x108c20280f3011a 0x10fc237802b0886))) (q (q (w 0x110400c80170802 0x2ac12280e90122 0xbc2046c20f0316 0x13ca055c47d082e) (w 0x181c26286c307de 0x192400184b50c8e 0x110404686450c7e 0x2ac23780190122)) (q (w 0x13c00b818b087e 0x1fc200cc401041e 0x64124804f81fa 0x38c2064019841e) (w 0x6603080190016 0x372030c3a50f71 0x7f41078061103e 0x2ae417863e811b)))) (q (q (q (w 0x110c220855b0119 0x23600c80170122 0xd6c124804f0015 0x41405540dd841e) (w 0xd4107809701d2 0x37425786130a92 0x4e412240ab811a 0x12c0bb8049087e)) (q (w 0x5b40cc81930016 0x83c200814d02de 0x2340558833002e 0x7f425786130ace) (w 0x11042ad8060811b 0x2ae00c80170122 0x135c122842f1369 0x1104107801b0522))) (q (q (w 0x16c412240ed8122 0x3b40c58665087e 0x8bc0b7816d0016 0x198c00b820f0802) (w 0xd4221865d0156 0x41404b40f38122 0x181c36180ab01e6 0xd4046865d095e)) (q (w 0x2360488443041e 0x159c04bc81f134d 0x92431e84af0c26 0x23432d81fd0e12) (w 0x2442218019041e 0x2ae2d6863c811b 0x23b4245833509bd 0xac0c5843f08de))))) (q (q (q (q (w 0x16b4323827d0b86 0x182436a81fd013e 0x2ac25b860f0bf6 0x31c06e402b813e) (w 0x4cc19e87648157 0x11f428382f10956 0x22f433282fb01da 0x10fc122846f050a)) (q (w 0x9f432588a70316 0x12bc32e86090daa 0xac32d8663006a 0x6400b820f0802) (w 0x2ac04f80910886 0x1b2431c402b811a 0x4141e640ed81d2 0xd4497863f0c8e))) (q (q (w 0x43425740f3813e 0x3b4079863d00be 0x27c055802b01d2 0x640488443011a) (w 0x92405587088057 0x914148836c811b 0x5bc0b6800b0316 0x110c046820f029a)) (q (w 0x1c62055c0910882 0xac34540ed8efe 0x4da015c0910882 0x83c04f80f380be) (w 0x23432284430cc2 0x2aa07ac0910882 0x134c11784ab06a2 0x100407a82c50036)))) (q (q (q (w 0x19dc0168681041e 0x244220802b0032 0x11f428f83b88037 0x3b4089869f0a8a) (w 0x40c082800b06ca 0x17c1aa801b01d2 0xb40fe86450d02 0x100433b8661011a)) (q (w 0x2442218441041e 0x6e0158019002e 0x6da055c2390e99 0x4c420f84650dbe) (w 0x8a44538027046e 0x2ac21f8481045e 0x414005816f06ca 0x5c107840106aa))) (q (q (w 0xb431f40278056 0x7f404b40ab8c7a 0x83c4978097813e 0x2ac25b86130ace) (w 0x196c016865c81eb 0x9c07ac0f5021b 0x64048844301ba 0x3d2013c01b0056)) (q (w 0x110c013810301f2 0x6c01580190122 0x2ac04b80f2804f 0x12dc3098567041e) (w 0x2340308097821a 0x5c00c801b004e 0xac04884410886 0x10fc271824480c3))))))) (q (q (q (q (q (q (w 0xd541b2800b0316 0x6c013808d012e 0x24422180170032 0x184200820f0056) (w 0x5bc453822e8157 0x62c274800b07c2 0xe944088029087e 0xd5405582eb0a32)) (q (w 0x6c013808d012e 0x110422180170032 0x1004107802b0122 0x142412240ab80c2) (w 0xd94005818b087e 0x23404b835507ea 0x5c00c801b004e 0x83c01580910886))) (q (q (w 0x18605580610802 0x25c03083a50725 0xac00d8027011a 0x110422180170032) (w 0x23b432f40178122 0x6e10a86ee8033 0x14740528343108d 0x14402b854f0aa6)) (q (w 0xae0a382ba804f 0x6aa030c3df0af1 0x7ec02c408d8a2a 0x246194889080b3) (w 0xdf204bc217025d 0x1d02052c0090206 0xc33a40ab898a 0x75c21640dd805a)))) (q (q (q (w 0xaac16e40f583a6 0x1b3c4b4410d85be 0x113c415410f867e 0x16cc24c8770825f) (w 0x2d40aa831d02a6 0x1b5435686d28263 0x4de0a6874c8267 0x15d209cc1770f35)) (q (w 0x151c25d4149890e 0x35c06385f082db 0xae423d416f841e 0x29a0bfc3e30726) (w 0xd841ae83410686 0x6ae10782408333 0xd8442382fd0c3d 0x20b421541ad8542))) (q (q (w 0x11d40bc8428836b 0x1ec42ec829e83bb 0x65c4d38177029a 0x65e02f871b0ac2) (w 0x24720fdc3b104b1 0x56a09dc13b070e 0x211c02b8027092e 0xe241224027822a)) (q (w 0x6dc38e872e82b7 0x1a6068806883ff 0x1bec0e781d10859 0x12dc30386ff01ea) (w 0x3d617784a281a3 0x21a020c32d0081 0x123c005407180e2 0x3fe07f848e839f))))) (q (q (q (q (w 0xd4a0e8c7db0cd1 0x20d41154211841e 0x3d61f980f48443 0x33606f80cd0015) (w 0x23c2049c0930aed 0xd4339422787e6 0x37606e867e84ab 0xd8212cc3170cf9)) (q (w 0x1ec315425b8e56 0x98e236891880f7 0xdfc11f84b90a1d 0x1c7414884a90702) (w 0x110420081f503fe 0x1ec09d82a484d3 0x93c0c3897b123a 0x22fa09dc4410802))) (q (q (w 0x994427821706a2 0x19a2138c4410802 0xaae00b82a58ac6 0x2d4043805b0c69) (w 0x7a4320867305fe 0x1cbc0db852f0f96 0x118c17884d1069e 0x89433487970802)) (q (w 0x7240b8801d004a 0x110414f80171146 0x56a02dc2c90572 0x16c155415b8952) (w 0x13fc11c839280b7 0x10ec13488d70f82 0x7a62008441086e 0x19cc31a80b500b1)))) (q (q (q (w 0xcc4043865f0c82 0x20140f481e5110a 0x16c21d84370312 0x7240b88025003a) (w 0x228c14f814d044a 0x1e5c00b86690802 0x6c4131401d8882 0xbc44b883550f92)) (q (w 0x8e43d882c90712 0x100446b87c10466 0x4e202cc0170882 0x19cc21d81fd016a) (w 0x16e1c3865f0c82 0x16c3e0805903a9 0x10043dd82b30562 0x11043cb80170cd2))) (q (q (w 0x15943d24059803a 0x197c32081fd00be 0x10e421b81770572 0xa6c22087970802) (w 0xbd400c405b803a 0xd7c1b082770682 0x2d42c986d504ea 0xae409c843a8033)) (q (w 0x65c2fc801905ba 0x19cc0fe80b500be 0x10041cb865f0c82 0x13ec3e440198882) (w 0x246413881b11022 0x5c22084010836 0xf8c441413991ae 0xbc411388f10d1e)))))) (q (q (q (q (q (w 0x4e4182865f03fa 0x16c23780190052 0x1e5c00e829b00b2 0x6600b86690882) (w 0x7633e810b0a2d 0x19f202cc10b0cf9 0x1e3c02dc673005a 0x110400c82ab00b2)) (q (w 0x1ea00cc13b002e 0x16625385cd070e 0x93c2e88501047a 0x11144a78949030e) (w 0x8f402c824280f7 0x11144a48187049e 0x14dc150862480b3 0xefc34386410ce6))) (q (q (w 0x1eb428b846b09d6 0x1e5c1cb87bb09e2 0x138c175894f1292 0x129c48380e9093e) (w 0x1640f387c90b9a 0x93c222801900f6 0xd9c0e1853c8273 0x145c00e83eb0452)) (q (w 0x25244a7824f0742 0x129c24f84e305d6 0x1640f387c90b9a 0x4e4222801900f6) (w 0x1eb41f58174803b 0x69401c800b012a 0x61c00e89870342 0x1f242e684a7120e)))) (q (q (q (w 0x6403d805903ce 0x1e3200ec24f088a 0x69400581db0042 0xf9408c811b01fa) (w 0x129c483801d062a 0x1f2444283310b9a 0x93c03d81e709c6 0x1642228949030e)) (q (w 0x8404281da803b 0x46408d85f1034a 0x860c3831507ca 0x42c31f80ad0eed) (w 0x7ac02c82850a2e 0x1fc04c8445129e 0x24b40ba82c70102 0x41c0ed87ad012a))) (q (q (w 0x8402c80e9000e 0xe1c1678321065a 0x93c4a48059008a 0x8ac0ba4021888a) (w 0x68400580950f5a 0x61c1278021130e 0x86022844500b2 0x1e00381630629)) (q (w 0x2c04a822b0549 0x844c986f7000e 0xe2c0228387093e 0x10f421c89810d6e) (w 0x93c0c38949003a 0x10d2003c4450032 0x324005401d84de 0x1062010c34910d2))))) (q (q (q (q (w 0x123c010801f01b2 0x7e1a4839d0032 0xc4404f814d0e51 0x8615086ad060e) (w 0x73a01cc66b0481 0x40400f40458f76 0x18644608044803f 0x85c3c5405987ba)) (q (w 0x21ca03dc7bb008a 0xe5c02c407f87ba 0x62c38040598692 0x1ea022c0450016) (w 0x522022c04506a2 0x88203dc153092e 0x206107804f0ae2 0x9f433987070ca1))) (q (q (w 0x83c4d3855f0042 0x204320813703fa 0x882010c65f0d0e 0x19ca027c20f009e) (w 0x84346802d00ea 0x3cc32040218cfa 0x1eec115804f013e 0x84107865f0ae2)) (q (w 0x265a027c79d0043 0xa6402e85810ac2 0x19440a3828f0c6a 0x1140fe85fd04ea) (w 0xe6c08087970d1e 0x19f409886410372 0x1a1c027868d005a 0x11601086690cbe)))) (q (q (q (w 0x7c33e80750ac5 0x11433980210cd2 0x13a00fc019000e 0x1a42027c019000e) (w 0x1a34085867d00b2 0x114339801f009e 0x1c00c80210cd2 0x1640988672803f)) (q (w 0x42c33e82750ca2 0x190433482770d1a 0x197c00f82510496 0x1e00c80070d0e) (w 0x1ea00cc1470ca1 0x72a00fc2a102aa 0x18c005402183fa 0xda2022c12300d2))) (q (q (w 0x2a027c349072e 0x16603f861901be 0x17615084530811 0x1d61eb83df05e1) (w 0x169a03dc0370519 0x1fe0fc845702ae 0x13e1ea859d009d 0xfd4359832b0e3d)) (q (w 0x21630b86688103 0x126424b84070ead 0x182436a86130a62 0x3843344095816a) (w 0x2b611586688133 0x19a2064c0d30cd1 0xfcc10c40d38ec2 0x83c33440d985de)))))))) (q (q (q (q (q (q (q (w 0x3ce109866881c3 0x19a2083c2511125 0x584334410b8ae2 0x46e11486688233) (w 0x19a2098c22d0cd1 0x92c33441378d4a 0x36e06d86688273 0x19a209dc22f0cd1)) (q (w 0x86c07241498462 0x31e063866881cb 0x19a2067c0cf0cd1 0x38c33440d781ae) (w 0x54e0b3866881c7 0x19a20abc2470cd1 0x5a433441618492 0x5a63a6866882cf))) (q (q (w 0x19a20b8c75f0cd1 0x1ca433441758e6a 0x65e39386688313 0x19a20d0c7ff0cd1) (w 0x21e433441c38fa6 0x72e3c386688393 0x19a20e7c7230cd1 0x11e433441d591c6)) (q (w 0x7964c5866883b7 0x19a20f3c35b0cd1 0x272433441e98fea 0x6ee0dd8668841f) (w 0x19a2109c21b0a6d 0x1b8c33442198fb2 0x23604686688437 0x19a2110c6e50cd1)))) (q (q (q (w 0x6a43344225914e 0x5e00b86688353 0x19a20d5c1ab0cd1 0x844334416f82de) (w 0x89e38886688423 0x8a615487051289 0x3c1af849b0ead 0x6740c6400f8022)) (q (w 0x4609482410086 0x75c189845f0dc1 0x10e22980211366 0x1a3209bc161026d) (w 0x215c2a641d7805a 0xcd419b86c30d72 0x23742eb81f303f2 0xff4150820103c6))) (q (q (w 0x114c0fd41f988e2 0x8ae067800a83f7 0x8b6267850309d1 0x5f2027c081009d) (w 0xb5c068417d806e 0x8be14081d681a3 0x8c61a881030729 0xe32119c3770331)) (q (w 0x8e623884931282 0x223a114c0bd0451 0x9a123c2e1061e 0xfbc2764027815e) (w 0xc8c192850a815f 0x139c40e84e88493 0x1bfc36185b48497 0x9fc32f426388e2))))) (q (q (q (q (w 0xbac17783e084d3 0x9fe19c85d284e3 0x197a01bc03705b9 0x129402441a7834e) (w 0x59e0b3865e8093 0x7ea0f2c10103c9 0x19c32f42818796 0x1c07d889c80cf)) (q (w 0x68c32f40fb8736 0xa3617c829c8347 0x55439885cb1031 0x173c40c429f8aae) (w 0x27c1ea836e854b 0x1a60a380688553 0x5ba052c3510149 0xe5c02c416f82c2))) (q (q (w 0xaae00383f680b3 0x112156c007071d 0x2cc0074045828e 0xbe1fe802e801f) (w 0x23fa059c2570cbd 0xff418d820109ba 0x165c0c8865f01ce 0x7dc08785bb0bce)) (q (w 0xcfc4b485b70d5a 0x197a073c2a103ae 0x58c32f410f8406 0x46608c865e82c7) (w 0x197a0c8c4470cbd 0x93c32f42038886 0x66e0cd865e849f 0x197a037c06f0cbd)))) (q (q (q (w 0x1ac32f406d80da 0x196032865e80d7 0x197a0a9c1530cbd 0x55c32f424d849a) (w 0x6760ce865e82af 0x197a0c0c1810cbd 0x59432f4187830e 0x6160c2865e82cb)) (q (w 0x197a0cfc19f0cbd 0x63c0c641a5834a 0x5ce0c78172831b 0x13020c7c18f0895) (w 0xac61cd82578166 0xc6126806d0061 0x22a159c24d1331 0x1ce039810f00d6))) (q (q (w 0x652045c1850015 0x164c2af8053006e 0x674479800a806f 0x14e126806d00ce) (w 0x4ae095821f0251 0x4ae09580670015 0x90a062c0c50015 0x5aa0cac185020a)) (q (w 0x5ae1a488a50652 0x4a409288990189 0x4962fe80c58202 0x12fa04ec12d0139) (w 0xe4448082430a06 0x1c080889704a2 0x632096c3290253 0x6441498503008e)))))) (q (q (q (q (q (w 0x16243cb8241047e 0x11e003810104a2 0x13020cec1910561 0x4040b5421f849e) (w 0xd34083800a8563 0xd2402741078952 0x95e0c88256809f 0x14ca15ac1530421)) (q (w 0x8e637f86c30472 0x7141f1817710cd 0x11c437f86c30f52 0xa3c46a8634838b) (w 0x1b0c0bf88a08577 0xb06336869082ff 0x3fc166804904a5 0x2be15f80ae8093))) (q (q (w 0x3fe06b81530291 0x36c1088107056d 0x22e40054107844e 0x940c442118be2) (w 0x1b2c414402581c6 0x229446782b907c6 0xc60c380308313 0x125411f81e10319)) (q (w 0x41a0c6c2170206 0x1784339410783ce 0x14c120878f02ee 0x1b400580f9042e) (w 0xafc059804b00ce 0x1b420f0c0070d12 0x211c129c5af0bba 0xa840748127013e)))) (q (q (q (w 0x1a240eb80e7067e 0x1a1c0f080b3000e 0x4f406d42b784ae 0x7840598127027b) (w 0xadc33982570d0e 0xb1613b842083c3 0x2c15a80af0d1e 0x19cc0f080fd01f2)) (q (w 0x1a2412b8687056e 0x79a057c0b3000e 0x39c343870d04ee 0x75c003868901d2) (w 0x3e6057839d0ce6 0x19cc0eb8277017d 0x78605980af073a 0x19b4134822f0ca1))) (q (q (w 0x78408f81a3030a 0x2bc1ce86730166 0x6c0d2411f8322 0x6da00dc2430482) (w 0xa4410a82430302 0x59408f41e1840e 0xcfc0a0868f03c2 0x2bc1ce867303ae)) (q (w 0x3e40038689057e 0x1bfc10e40f98166 0x175c1e385d50ab2 0x114c36883ad04ce) (w 0x1a1c07382a101ee 0x1c34482bf01f2 0xe74339833f03ae 0x63c3c740af815e))))) (q (q (q (q (w 0xdc406040f7800e 0x1ab401b86ff0b32 0x2a41e385d70bbe 0x255c4cf82a1017a) (w 0x3dc339801f03ae 0x1014057810902aa 0xde003868907fa 0xf2c32880c9017d)) (q (w 0x3dc346867312ae 0x2bc0038689011a 0xde01b8251080a 0x1942054c39d0589) (w 0x73c0d040af84fa 0x1a1c12881e70e1a 0x19cc0eb8277006e 0xe740548106817b))) (q (q (w 0xdc3438251017a 0x2a61f7831e806f 0x1a3c05ec0070d12 0x53c23d4037806e) (w 0x1a3a060c4710dfe 0x59c0a440a98152 0x964143868c8193 0x56412a40f786e6)) (q (w 0x1a3413b80370d16 0xdc345837304b2 0x3e612c8562806f 0x46400582910395) (w 0x234054410782a6 0x22a208fc0070d12 0x16c13a865107ba 0x1a24054811f06e6)))) (q (q (q (w 0x6c0d1405b800e 0x85c07282968037 0xd441fa823a8153 0x2c03e89290082) (w 0x61408780730112 0x65433686508083 0x18d4301828504ea 0x6141604073849a)) (q (w 0x594039810f033e 0x4040f080530242 0x9a42568449049a 0x2162029c4ad0892) (w 0x140c0bb83950572 0x12941fd85b90566 0x226080824d094e 0x39623281650835))) (q (q (w 0x19e033806d0015 0x71c193807d0105 0x1bc08781a7034a 0xa8419c83aa80db) (w 0x19cc343863500e6 0x39425786110b32 0x93408081e100da 0x12b428d808900a6)) (q (w 0x66c3e640538d12 0x51c31a81cd0c06 0x107c01182750ca2 0x146c224846502ca) (w 0x93408081e1095a 0x88c0d640238112 0x51c31a87ed009a 0x9d40fb889f0ca2))))))) (q (q (q (q (q (q (w 0xa841fe82010452 0x8c07286730d0e 0x1b5435686ff0b32 0x182430386110a62) (w 0x146c04484af0c26 0x93408081e1095a 0x146c12c80530d12 0x4640b44023895a)) (q (w 0x1bb408081a1009b 0x1b606380be80a7 0x38437681c30255 0x6ec06b808a80df) (w 0x1ce376806d017e 0x2c03ec1530261 0x1bc03980fd022e 0x384029839f00da))) (q (q (w 0x8e25680230dda 0x14e27c85270175 0x20f413980ef001e 0x1904109881b0d92) (w 0x14c42a485870ce6 0x12dc30486d50c26 0x6aa011c023001f 0x1b60ab8185020a)) (q (w 0x2b2037c1570099 0x8f40c28085093a 0x38403781e10522 0x102011c02302ae) (w 0x18d40338183028e 0xcac4748231072a 0x92438f846f0052 0x194403082f107ea)))) (q (q (q (w 0x17ec0d881b304ea 0x934080860f03c2 0x133c01180f5095e 0x19f2014c56304b2) (w 0x9a41254037806e 0x1ca020c4cf00de 0xdc01480618202 0x1343a1400f801e)) (q (w 0x1360a282e88053 0x1a3441d82690d0d 0x3c02086730d12 0x9343e8400f8046) (w 0x10623781bc8047 0x1eea039c0350cf9 0x55c0378207010a 0xa9c4b5408381c2))) (q (q (w 0x22e01b86408113 0x40412680310035 0x80c2008265030e 0xce401586348063) (w 0xb343a880750016 0x93424a82b90592 0x1424155402b830e 0x1a34328802b072a)) (q (w 0x184413b859904ea 0x1c0412184a70d0e 0x9341598031095e 0x3c0c386410202) (w 0xa440ad81fe8057 0x1ebc0fa840101ca 0x158c072c1870406 0xb4412340f5801e))))) (q (q (q (q (w 0xd041e7856f0b8a 0x211c04483610686 0x1a1c04a82770542 0x1b54356859904ea) (w 0x3d425b86090c22 0xae039802b016a 0x61c03782910479 0xac00780e102ae)) (q (w 0xa34245400f8ce6 0xa2c289846f11da 0xa64139826b050a 0xae0fe84cf09b6) (w 0xefc1ae82f7123d 0x13ac1a081790bde 0x11442f6829d08c2 0x23b42458337066a))) (q (q (w 0x17ec36a856709b6 0x1ab44cf81fd0c1e 0x184c13582730c12 0x243c1194073896e) (w 0x11cc4c981af08ca 0x1cc135846f08ea 0x182436a84cf04e6 0x184c2b381fd0c86)) (q (w 0x13aa039c00f096e 0xf7c3284095899e 0xbc4231809504ea 0x1a1c03983f507e6) (w 0x18243568689133e 0xb433e800f096e 0x9cc0da402d8ac6 0x7bc14f802a80e7)))) (q (q (q (w 0xa6413981fd0516 0x159c2c3802d0846 0x12dc30785fb0c26 0x122a015c00f03fa) (w 0x25623784ff0df2 0xb340c587e90d0d 0x7e04f866d003e 0xa7207ac1471101)) (q (w 0x171c13f81f102aa 0xbcc00f80f50c6a 0x9d43288075012a 0x161c016827304d6) (w 0x183c2fd86130ace 0xfd41f982f1096e 0x1a3400781fd0056 0x7f4039401f84ee))) (q (q (w 0x12dc30985490b0e 0x19f400f8641001e 0x1ba411f401f806a 0x7f407081610202) (w 0x3c25b86130b0e 0x6fc4d3401f803e 0x15240fe8641036a 0x12dc30985870ace)) (q (w 0x7ba007c01f001e 0x19f200fc6fb04f6 0x3e3398035001e 0xfb421284590915) (w 0x2dc4ad8193054a 0x15442ab852302be 0x7c145800d0086 0x1ab42b380f108aa)))))) (q (q (q (q (q (w 0x181c35a86090c3a 0x1524141860f0bf6 0x9bc13d81fd0532 0x3625886130b0e) (w 0x144a00fc101026d 0x1cf442f402b8082 0x2a016c2b905ae 0xac2020c06500d6)) (q (w 0x18b2021c399049a 0x129c22485c902ca 0x49c2f8801b01aa 0x22e401e818503c2) (w 0x4040308009000a 0x12b41ac8399049a 0x3c18c833b001e 0x22b403840058c82))) (q (q (w 0x232c02087bb08a2 0xd241958231072a 0x21a00dc46f099e 0x120c020807703be) (w 0x24a400d80a505e2 0x3ac02b86048037 0x344364883d01de 0x12dc3098549022a)) (q (w 0x1b240758052807b 0x12dc309858704e6 0xa1401581ee8083 0x28c16885270176) (w 0x76402880570082 0x184c2c3800f0692 0xae25b860f0bf6 0xe9c142801b0a25)))) (q (q (q (w 0xb44293859f0176 0x212c14d82dd00a2 0x18d404f80a30162 0xcdc19a802d007a) (w 0x161c01583330672 0x18442cc86130a92 0x133c25b860f0bf6 0x20c13a865107ba)) (q (w 0xa200dc00f0d12 0x1a3413b80e102ae 0x14256801b0a36 0x3bc02b80408037) (w 0x184c2a486c9022a 0xc144654029896e 0x9d432880290552 0x3c1a484cf0106))) (q (q (w 0x2fa01ec3f50676 0x9dc0ab806d0392 0x1400d803d0d1a 0x55c03e4005801e) (w 0x2a00dc7bb01c2 0xe5412282cd042e 0x190201ec1870f76 0xef2020c00f0632)) (q (w 0xb34465800b08d2 0x1eec01e83950522 0xf61ea84cf0692 0xb42cf82d105b9) (w 0xac0518335066e 0xabc17883a70052 0xf406f884b0536 0x133c1ea82750ca2))))) (q (q (q (q (w 0x184c2a48041000a 0x3c25b86110b32 0x12c0cf402b8d1a 0x161c14c811303d6) (w 0x58c25b86130a92 0xa4411b80e90f76 0xb241568395050a 0x10413b802b08fa)) (q (w 0x3c00281870692 0x2c071801a8057 0x55c03684950356 0x14015801b830e) (w 0xcc102402b801e 0x23c12e81bf0aee 0x1e944d38299137a 0x161c0fe85ad0226))) (q (q (w 0x12dc30985670a92 0xc64320802d80be 0x90a015c02b001e 0x9340808043030e) (w 0xaac27f86cc8067 0xe0c1c28245094e 0xfcc17883d9045a 0x2a4122403d87ea)) (q (w 0x230422e80cd0f76 0x61c072803d06d6 0xf641168033000a 0xfcc178800f0692) (w 0x20c346802b07ea 0x36c181403384ee 0x1201ec3490732 0x1600780330036)))) (q (q (q (w 0x9d434688df0ca1 0xfcc178803d04ee 0x1904015800f07ea 0x74c2bb89168037) (w 0xa644de825d037e 0x16b40fe87a5134e 0x14016801a8057 0xe54197843e800b)) (q (w 0x61c1598701094e 0x6e164824d0202 0xb612681010241 0xce0c8824f0f45) (w 0xf612781910979 0x4041cd82510249 0x11c254812c8083 0x220a023c39b0202))) (q (q (w 0x12e1f181fd08e2 0x1a240a188a90d1e 0x622029c673000e 0x11c403f89bb0f76) (w 0x22a401986870d1e 0x1a241a483971182 0x16940298673000e 0x4d41df84db05ca)) (q (w 0x1dd438c40338ac6 0x7f4320805f022a 0x22a434740538426 0x14e1df805300c3) (w 0x452032c191043d 0x6bc2a4881b05a2 0x9ac139862f03e6 0x84c14782090c46))))))))) (q (q (q (q (q (q (q (w 0x1c62035c4710c82 0x9cc23d826300f6 0x12242ff85f50b0e 0x9ac17a856f05fa) (w 0x1ac14783a907e2 0x14c26d8471026a 0xefc03080070d12 0x51c2be82ba80a7)) (q (w 0x4041288041038a 0x1a2403080418736 0xf0c31a4061800e 0x8c0808147038a) (w 0x1a3c07d806708e2 0xe6c03080b30372 0xcc003868900a6 0x240c64023877e))) (q (q (w 0x8c2b14009800e 0x124c35c40238d22 0x8e011868a8067 0x11da029c2a308b5) (w 0x14a030c3430682 0xd72029c2a304b6 0x14fc36a86c30066 0x29c29640338a82)) (q (w 0x5742bf83e907e2 0x149c2a9853505c6 0x45440d805100ae 0xf52028c273016a) (w 0x17d202bc4e50102 0x1ae238848d038a 0x11604883510089 0x1a24147803300a1)))) (q (q (q (w 0xe5c33980b5000e 0xb9c0be40338c82 0x11c436387f700fe 0x16a42c386ff04d6) (w 0xa841b080518b66 0x19cc34480b50066 0xe5c00380230c82 0xd82019c68f0d16)) (q (w 0x9ac04940718f6e 0x1b5408887a504e6 0x17fc2fb85490ace 0x2d402981fd11da) (w 0x1a2423883970ce6 0x1e9c1ae4053800e 0x150429f86d50dfe 0x1ce32a811505a6))) (q (q (w 0x190402f80b500a6 0x1a2423883970ce6 0x18439d4053800e 0x151436a859706ba) (w 0x18602f80710a82 0x664169817b10c5 0x1a3a038c33506c2 0x1a2c011803300a6)) (q (w 0xf628a803c8067 0x16bc2ee86370401 0xf434382a106c2 0x19cc10980070d12) (w 0x94c1b0403d872e 0xf42b140538542 0xf6019868b0046 0x1c7c237807300c1))))) (q (q (q (q (w 0x145408a88230676 0x158c030c0b500be 0xf432086730d12 0x1c01183970066) (w 0xd2402b40338d16 0x1454027403d899e 0x624142816a809f 0x93c47e4057800e)) (q (w 0x41402c869080e7 0x1a24347824f00ae 0x15e00380650d0e 0x36428a804f0079) (w 0x1a2201ec00700ae 0x84c45d4057800e 0x1a3c34380510ce6 0x8c01e806500ae))) (q (q (w 0x1a2c039868b0066 0xf14362403d8066 0x14622980ab08e2 0x3b201ec03d0ac5) (w 0x12c467405781d2 0x1a2434781fd00ae 0xf4345805f000e 0x8e42fa404b8c82)) (q (w 0x126c249849711da 0x7f4226835d00e2 0x19cc109868f08e2 0xf402580070d12) (w 0x190434580230066 0x13c03086728097 0x1a2406c8601031e 0x12c2b18641000e)))) (q (q (q (w 0x1a2c0118033007a 0x1eb4213880e8067 0x229419487c307aa 0x40402183590632) (w 0xe6c0ce80070692 0x16a43a5403d8166 0xa8408081c5024e 0x144346803d0ce6)) (q (w 0x8c34486870d1e 0x2cc0ce839b000e 0x1a2c01980fb00ce 0x4044698128807b) (w 0x7ec33983490736 0x23f434486870d1a 0xe6c0038023007a 0xcc34580b3033a))) (q (q (w 0x1a3c02086908047 0xcc01180070d12 0xedc2b140238d16 0x11c0c78794807b) (w 0x8a020c39b000e 0x8e3458033007a 0xce37f86c30f51 0x8c345805b0cf9)) (q (w 0x20fa011c2770d1a 0x28c0d782d10a1a 0x9cc13581f30162 0x1a3c01188090052) (w 0x37434c40298c82 0x8c00280f8807b 0x60411e40298052 0x8c007868e8087)))))) (q (q (q (q (q (w 0x19f4002868e8097 0xb0c017810c809f 0x6bc2c6852705a2 0x1bfc30985490ad6) (w 0x12bc30885990c0e 0x14618b868c805f 0x16632b80050c9d 0xa2030c00f0cf5)) (q (w 0x9d400c4065806e 0xb0401686030c6a 0xa1427182ab059a 0x125412184a700ce) (w 0x61c080801b0566 0x8c0028029049a 0x1a2200cc68900ca 0x6401480370062))) (q (q (w 0x8fc0c082948033 0x85c1a88495013a 0xf8c0bb89a48037 0x30401982630572) (w 0x8c2578607051e 0x640148101049a 0x13c011401980ca 0x64032802d86e6)) (q (w 0x25c16482f08033 0x21f400584270f72 0x14091804500c6 0x51c08080690046) (w 0x5fc30340318052 0x122019c0230962 0x47401986890316 0x51c06280310cda)))) (q (q (q (w 0x1a4446a863500d2 0xa40808005051e 0x6425886130b0e 0x12a016c02d0046) (w 0xe640118019102a 0xa401b8029005a 0x9a2011c1590033 0x76c32840298032)) (q (w 0x8aa016c0190a32 0x55c03680c90352 0x1902018c01901c2 0x9b401740338046) (w 0x7b402a8689011e 0x9e400b85ad0226 0x15242c3805f06ae 0xb400c84b70c26))) (q (q (w 0xa40198005095a 0x1a34001804f0d1a 0x4ec0a683e6805b 0xaa017c0190132) (w 0x2842c385670c86 0x7f425b85ad0c26 0x38401e802f0c9e 0xb431f81fd002e)) (q (w 0x1a3400180230052 0x2410840038032 0x960708139004a 0x92001c0030d15) (w 0x640188003072e 0x9405e867c804b 0x23434740258006 0x64001868d004a))))) (q (q (q (q (w 0x3cc06781308007 0x61449840258032 0x6a40b380250016 0x55c064809f01c2) (w 0x109409f40258032 0x4c428809b04be 0x155c0618001002a 0x20fc0d7808f0a76)) (q (w 0x16b413d81ed04de 0x1b0c30985670b0e 0x6402f84b70c0e 0x4d400183570003) (w 0x4e019804f004a 0x4c13e800100b1 0xcc012800306ae 0x1a2c01980251072))) (q (q (w 0x4e404c80be8003 0x5dc3fe40138032 0xc00980ae802b 0x6408d40018002) (w 0x4e00c81308007 0x522012c0190159 0x64063402b8032 0xbe00c80d6805b)) (q (w 0x382018c01901c5 0x640b4403d8032 0x12600c8170808b 0x5d2025c01901a5) (w 0x6408540558032 0x19600c819680c7 0x72a033c01903a1 0x6404240698032)))) (q (q (q (w 0x1ce00c81d480e3 0x7a203ac01903cd 0x6410740778032 0x1f600c81ba80f7) (w 0x86203fc019017d 0x6410d40818032 0x21600c808c8107 0x722043c0190441)) (q (w 0x6400b408d8032 0x23e00c81aa802f 0x89a048c01902dd 0x640b040938032) (w 0x25e00c8138812b 0x54a04cc0190449 0x640d0409b8032 0x28600c8156813b))) (q (q (w 0x9a051c0190231 0x640f240278032 0x2a600c80fe814f 0x41a037c01900dd) (w 0x6403640ab8032 0x3600c800c80db 0x19da00cc019003d 0x13c345401f80c2)) (q (w 0x1a04007868480c3 0x2be007868a815b 0x205401440b18d1e 0x7044d340b38d16) (w 0x1fec24682f90dc2 0x1bfc2b085fb03ba 0x124426484cb07e2 0x188c2be85810b06))))))) (q (q (q (q (q (q (w 0x7f414787190196 0x405840b588e2 0x21434740018166 0x109c03c40b18002) (w 0xec0a583331342 0x1ac3d68393007e 0x244005808f0022 0x1ec1cd8019014e)) (q (w 0x190403a87970e1a 0xf404280b10d12 0xa403f81fd0012 0x260008097002e) (w 0x428b83b30c81 0x11c32040098012 0x8f2004c0010012 0x17c0bb811502da))) (q (q (w 0x7f401e80090f36 0x25c03f809f0052 0x53402440098002 0x26004808a8023) (w 0x12a00bc01107a1 0x17c0fe803d0072 0x240148001012e 0xe407480168073)) (q (w 0xa40fe800900be 0x1c400540018002 0x26c0094009810e 0x21c00540138062) (w 0xf4050806d0026 0xa1442d8816802f 0x190437d805f00ae 0x1a2c00b8023007a)))) (q (q (q (w 0x19f4339801703fa 0x98405181b68047 0x2c01680730056 0x6405380298152) (w 0x1143d68172805b 0x25400c807f005e 0x1b4014402f8002 0x19040538019012a)) (q (w 0x2a017c641005e 0x28401cc08300aa 0xb54013403b80da 0x5dc0c386891002) (w 0x1b2408a80e9011e 0x28401d8651041a 0x184c2a481090d0e 0x1bfc30486ad0daa))) (q (q (w 0x205400084b30c0e 0x1a2c01184ef005e 0x26c01540238cfa 0x21c0058031004f) (w 0x93c0368038805f 0xf1c02681e28063 0xa8415e82890782 0x1e8433981f900ba)) (q (w 0x1a3428b8453135e 0x13bc343867d0d12 0x4011824f000e 0x53409986268073) (w 0x19c00186b9013e 0xee275880d0986 0x292016c06d0059 0xec005827107f2))))) (q (q (q (q (w 0x1b40fc845100c6 0x5c339803d06aa 0x1a1c34484ef0062 0x100c01c867d049e) (w 0xa3c0008023000e 0x1c0c78796802f 0x2d432040318002 0x1c34480170062)) (q (w 0xba00bc67d0046 0x1a32011c0a1030a 0x5c028868b00b6 0x5e07b8016805f) (w 0x1b0c3fb80151335 0x1a24238802f0dfe 0x25c01e8687000e 0x5600080170d16))) (q (q (w 0x542eb80110815 0x5c34580070d12 0x4343802f08a6 0x1dc0c389548023) (w 0x2c1a88103092a 0x284036806f00e2 0x2a00ac001007a 0x1a400440178036)) (q (w 0x92004c097007a 0x6e12080e91276 0x4431f80050c91 0x4c386807c800b) (w 0x8e050803d0046 0xbe01e813d0049 0x14011802d0159 0x1e12002c0110142)))) (q (q (q (w 0x2e046800b00ce 0x8e050802f0c81 0x140118035003d 0xa4c02140058022) (w 0x6a011c0a1007a 0x100c009800b030a 0x14050803d0846 0x1eec00b40058002)) (q (w 0x9c03680990142 0x1a8413e80590132 0xd4342806d002a 0x284002801f001e) (w 0x28c02240058022 0x2c0c2823d0522 0x2e050803d0026 0x1b432280290031))) (q (q (w 0x1434f80230142 0x1eec0f040138022 0x1a7c05080a30136 0x26401540178022) (w 0x2e402986928033 0x194c1e580130212 0x28403680170032 0x7c05680150d3a)) (q (w 0x100c002869f0016 0x4e00080110846 0xf2c40185ab0e7d 0x5dc05180810ca6) (w 0x284386807d013a 0x7c19f81d70d26 0x1a7c21184030016 0x191405480010022)))))) (q (q (q (q (w 0x5600280130142 0x7c34980e70025 0x108c201869f0016 0x3c40008011000a) (w 0x3a002c013002a 0x44201869b0016 0x44347400f8002 0xa4405180028027)) (q (w 0x3c0c3823d0026 0xe050803d000a 0x8f434f806f0521 0x28401e8697030e) (w 0xe00880050006 0x93c02480830155 0x8d433c40058006 0x4c042800b000a))) (q (q (w 0x400180070806 0x1a1c14086508017 0x1434680010d12 0x1c0058013010a) (w 0x4402740038006 0x182002c003001a 0x964345400b8022 0x2e00583730d1a)) (q (w 0x2c34780850d19 0x14345400b8022 0x92002c0330016 0x145c00484fd06c6) (w 0xf404b809300ca 0x140038403031e 0x4001800b09b6 0x182004c673000b)))) (q (q (q (w 0x44004869f006a 0x82005c005015e 0x9bc26381510416 0x18742b085fb0112) (w 0x15fc2c085830d5a 0x2400183fd08a6 0x7ec42a801c801b 0xcd402f81fd001a)) (q (w 0xc0048453025e 0x3602080028013 0x190434480090d19 0x3404280070d0e) (w 0x26009800b0002 0xe84049400d806e 0x1c0c78009001a 0x400280030016))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h27 h28 h30 h32 h36 h44 h48 h52 h56 h58 h59 h64 h79 h91 h112 h122 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have good : Claims4 f s2752305 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u56 (R u32 Z1202 32) 56),(R u121 Z2516 121),Z3833⟩,⟨Z396,(R u30 Z1519 30),Z2851,Z4130⟩,⟨(R u91 Z548 91),(R u101 Z1934 101),Z3246,(R u91 Z548 91)⟩,⟨(R u91 Z967 91),Z2200,Z3616,(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z67 65),Z1296,(R Z2593 u122 122),Z3876⟩,⟨Z460,(R u36 Z1726 36),(R u121 Z2940 121),Z4167⟩,⟨Z612,(R u101 Z1985 101),Z3319,Z612⟩,⟨Z1037,(R (R Z2271 u100 100) u112 112),Z3666,Z1037⟩⟩,⟨⟨(R u65 Z127 65),(R (R u91 Z1391 91) u123 123),Z2675,(R (R Z3931 u48 48) u112 112)⟩,⟨Z481,(R u36 Z1774 36),(R (R Z3102 u122 122) u123 123),Z481⟩,⟨(R (R u15 Z747 15) u16 16),(R u57 Z2070 57),Z3433,(R (R u15 Z747 15) u16 16)⟩,⟨(R u21 Z1083 21),Z2335,Z3733,(R u21 Z1083 21)⟩⟩,⟨⟨Z162,(R u85 Z1487 85),(R Z2778 u53 53),Z4031⟩,⟨Z504,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z3179 u58 58) u64 64),Z504⟩,⟨Z920,(R (R Z2143 u44 44) u58 58),Z3510,Z920⟩,⟨(R u85 Z1166 85),(R Z2377 u112 112),Z3784,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1242 57),(R (R Z2562 u52 52) u58 58),Z3859⟩,⟨Z404,(R u32 Z1557 32),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z4134 u48 48) u112 112)⟩,⟨Z565,(R u101 Z1939 101),Z3257,Z565⟩,⟨(R u91 Z980 91),Z2211,Z3620,(R u91 Z980 91)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1336 u94 94) u122 122),(R (R Z2616 u52 52) u59 59),Z3883⟩,⟨Z469,Z1732,(R u121 Z2944 121),Z469⟩,⟨Z616,(R u101 Z1995 101),Z3327,Z616⟩,⟨(R u21 Z1044 21),(R u37 Z2278 37),Z3707,(R u21 Z1044 21)⟩⟩,⟨⟨Z139,(R u91 Z1423 91),(R (R Z2694 u100 100) u120 120),Z3939⟩,⟨Z489,Z1808,(R u57 Z3117 57),Z489⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u121 Z2093 121),Z3439,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨(R u85 Z1109 85),Z2347,Z3747,(R u85 Z1109 85)⟩⟩,⟨⟨Z178,(R Z1496 u94 94),Z2799,(R (R Z4041 u48 48) u112 112)⟩,⟨Z512,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3207 u94 94) u122 122),Z512⟩,⟨Z924,(R Z2164 u122 122),Z3521,Z924⟩,⟨(R u85 Z1171 85),(R u15 Z2398 15),Z3791,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1268 121),Z2579,Z3863⟩,⟨(R u1 Z420 1),(R u91 Z1592 91),(R u57 Z2923 57),Z4141⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1960 37),(R Z3262 u123 123),(R (R Z589 u28 28) u44 44)⟩,⟨Z992,(R Z2220 u123 123),Z3652,Z992⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1340 u94 94) u122 122),Z2630,Z3895⟩,⟨Z473,Z1757,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z473⟩,⟨(R (R Z666 u69 69) u79 79),(R u101 Z2000 101),Z3339,(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1060 85),(R u37 Z2290 37),Z3713,(R u85 Z1060 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u91 Z1430 91),Z2753,(R (R Z3952 u48 48) u112 112)⟩,⟨Z496,(R (R Z1814 u97 97) u100 100),(R u121 Z3137 121),Z496⟩,⟨Z896,(R u121 Z2106 121),Z3491,Z896⟩,⟨(R u21 Z1133 21),Z2354,Z3765,(R u21 Z1133 21)⟩⟩,⟨⟨Z284,(R u30 Z1507 30),(R u56 Z2811 56),Z4114⟩,⟨(R u15 Z519 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3231,(R u15 Z519 15)⟩,⟨(R Z930 u81 81),(R Z2169 u122 122),Z3564,(R Z930 u81 81)⟩,⟨(R u32 Z1190 32),(R u15 Z2402 15),Z3823,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1280 121),(R Z2588 u122 122),Z3872⟩,⟨(R u65 Z443 65),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u57 Z2927 57),Z4152⟩,⟨Z598,(R u37 Z1971 37),(R (R (R Z3315 u96 96) u112 112) u120 120),Z598⟩,⟨(R (R Z1015 u28 28) u52 52),Z2253,Z3658,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1375 91),(R Z2642 u123 123),Z3922⟩,⟨Z477,Z1765,Z3097,Z477⟩,⟨(R Z718 u94 94),(R u56 (R u36 Z2030 36) 56),Z3412,(R Z718 u94 94)⟩,⟨Z1076,(R u101 Z2320 101),Z3719,Z1076⟩⟩,⟨⟨Z158,(R Z1446 u96 96),(R u56 Z2767 56),Z4017⟩,⟨Z500,(R u36 Z1831 36),(R Z3155 u117 117),Z500⟩,⟨Z903,Z2135,Z3505,Z903⟩,⟨(R u85 Z1156 85),Z2372,Z3776,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u32 (R u30 Z1514 30) 32),(R u56 Z2815 56),Z4122⟩,⟨(R u91 Z541 91),(R u37 Z1908 37),(R (R Z3236 u59 59) u64 64),(R u91 Z541 91)⟩,⟨Z943,(R (R Z2193 u44 44) u59 59),Z3601,Z943⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2432 u79 79) u112 112),Z3828,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1220,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3835⟩,⟨Z400,(R u30 Z1525 30),(R (R Z2855 u117 117) u120 120),Z4131⟩,⟨(R u91 Z554 91),(R u101 Z1936 101),Z3247,(R u91 Z554 91)⟩,⟨Z969,Z2201,Z3617,Z969⟩⟩,⟨⟨(R u65 Z68 65),(R u30 Z1305 30),Z2594,Z3880⟩,⟨Z462,(R u36 Z1727 36),(R u121 Z2941 121),Z462⟩,⟨Z613,(R u101 Z1986 101),Z3321,Z613⟩,⟨Z1039,(R (R Z2274 u100 100) u112 112),Z3668,Z1039⟩⟩,⟨⟨(R u65 Z128 65),(R (R u91 Z1392 91) u123 123),Z2677,Z3933⟩,⟨Z484,(R u36 Z1775 36),Z3105,Z484⟩,⟨(R (R u15 Z748 15) u16 16),(R u57 Z2074 57),Z3434,(R (R u15 Z748 15) u16 16)⟩,⟨(R u85 Z1103 85),Z2336,Z3742,(R u85 Z1103 85)⟩⟩,⟨⟨Z172,(R u85 Z1488 85),Z2796,Z4032⟩,⟨Z505,(R u37 Z1873 37),Z3198,Z505⟩,⟨Z921,Z2147,Z3512,Z921⟩,⟨(R u85 Z1167 85),Z2382,Z3786,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1245 57),(R (R Z2563 u52 52) u58 58),Z3860⟩,⟨Z405,(R u32 (R u15 Z1561 15) 32),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z4138 u48 48) u112 112)⟩,⟨Z567,(R u101 Z1941 101),(R Z3258 u123 123),Z567⟩,⟨(R u91 Z982 91),Z2214,Z3632,(R u91 Z982 91)⟩⟩,⟨⟨Z88,(R (R Z1337 u94 94) u122 122),(R (R Z2618 u52 52) u59 59),Z3884⟩,⟨Z470,(R Z1737 u33 33),(R (R (R u121 Z2945 121) u122 122) u123 123),Z470⟩,⟨Z617,(R u101 Z1996 101),Z3328,Z617⟩,⟨(R u21 Z1046 21),(R u37 Z2284 37),Z3708,(R u21 Z1046 21)⟩⟩,⟨⟨Z141,(R u91 Z1424 91),(R (R Z2696 u100 100) u120 120),Z3943⟩,⟨Z491,Z1810,(R u57 Z3118 57),Z491⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u121 Z2096 121),Z3463,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u85 Z1112 85),Z2348,Z3749,(R u85 Z1112 85)⟩⟩,⟨⟨Z179,(R u32 (R u30 Z1501 30) 32),(R (R Z2802 u117 117) u120 120),Z4042⟩,⟨(R u15 Z513 15),(R u101 Z1889 101),(R (R Z3209 u94 94) u122 122),(R u15 Z513 15)⟩,⟨Z925,(R Z2166 u122 122),Z3524,Z925⟩,⟨Z1182,Z2399,Z3792,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1271 121),Z2580,Z3864⟩,⟨(R u1 Z421 1),(R u91 Z1597 91),(R u57 Z2924 57),Z4145⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1961 37),(R Z3263 u123 123),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z2221 u123 123),Z3653,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 Z1370 91),Z2636,Z3900⟩,⟨Z474,Z1758,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z474⟩,⟨(R (R Z668 u69 69) u79 79),Z2011,Z3341,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1062 85),Z2299,Z3715,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z151 36),Z1434,(R u56 Z2764 56),Z3958⟩,⟨Z497,(R u36 Z1819 36),(R u121 Z3138 121),Z497⟩,⟨Z897,(R u121 Z2109 121),Z3495,Z897⟩,⟨(R u21 Z1140 21),(R Z2355 u48 48),Z3773,(R u21 Z1140 21)⟩⟩,⟨⟨Z285,(R u32 (R u30 Z1511 30) 32),(R u56 Z2812 56),(R (R Z4115 u48 48) u112 112)⟩,⟨Z521,Z1905,(R (R Z3232 u59 59) u64 64),Z521⟩,⟨(R Z932 u81 81),Z2170,Z3568,(R Z932 u81 81)⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2420,Z3824,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1288,(R Z2589 u122 122),Z3873⟩,⟨(R u65 Z450 65),Z1712,(R u57 Z2928 57),Z4153⟩,⟨Z600,(R u37 Z1972 37),(R (R (R Z3316 u96 96) u112 112) u120 120),Z600⟩,⟨Z1022,Z2259,Z3660,Z1022⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1384 91),(R Z2644 u123 123),Z3923⟩,⟨Z478,(R u36 Z1770 36),(R (R Z3099 u122 122) u123 123),Z478⟩,⟨(R Z723 u94 94),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3415,(R Z723 u94 94)⟩,⟨(R u21 Z1077 21),(R u101 Z2322 101),Z3721,(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z159 36),Z1447,(R u56 Z2768 56),Z4023⟩,⟨Z501,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3158,Z501⟩,⟨(R Z904 u17 17),(R (R Z2138 u44 44) u58 58),Z3506,(R Z904 u17 17)⟩,⟨(R u85 Z1157 85),Z2373,Z3778,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z323 u5 5),(R u32 (R u30 Z1515 30) 32),(R Z2832 u53 53),Z4123⟩,⟨Z542,(R u37 Z1910 37),Z3239,Z542⟩,⟨Z946,(R (R Z2194 u44 44) u59 59),Z3613,Z946⟩,⟨(R u32 Z1199 32),Z2488,Z3829,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1230 u96 96) u120 120),Z2541,Z3854⟩,⟨Z401,Z1553,(R (R Z2856 u117 117) u120 120),Z4132⟩,⟨(R u91 Z558 91),(R u101 Z1937 101),Z3251,(R u91 Z558 91)⟩,⟨(R u91 Z970 91),Z2203,Z3618,(R u91 Z970 91)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1312 u28 28) u58 58),Z2613,Z3881⟩,⟨Z463,(R u36 Z1728 36),(R u121 Z2942 121),Z463⟩,⟨Z614,(R u101 Z1987 101),Z3322,Z614⟩,⟨Z1040,(R (R Z2275 u100 100) u112 112),Z3670,Z1040⟩⟩,⟨⟨(R u65 Z129 65),(R (R u91 Z1393 91) u123 123),Z2682,Z3937⟩,⟨Z486,Z1782,(R u57 Z3106 57),Z486⟩,⟨(R (R u15 Z749 15) u16 16),(R u57 Z2076 57),Z3436,(R (R u15 Z749 15) u16 16)⟩,⟨(R u85 Z1106 85),Z2339,Z3745,(R u85 Z1106 85)⟩⟩,⟨⟨Z173,(R u85 Z1490 85),Z2797,Z4033⟩,⟨Z506,(R u37 Z1875 37),(R Z3205 u122 122),Z506⟩,⟨Z922,Z2152,Z3514,Z922⟩,⟨(R u85 Z1168 85),Z2394,Z3787,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1256 u17 17) u27 27),(R (R Z2565 u52 52) u58 58),Z3861⟩,⟨Z406,(R u32 Z1562 32),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R (R Z4139 u48 48) u112 112)⟩,⟨(R (R Z587 u16 16) u44 44),Z1958,(R Z3259 u123 123),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z985 u81 81),(R Z2217 u123 123),Z3639,(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1338 u122 122),(R (R Z2619 u52 52) u59 59),Z3885⟩,⟨Z471,Z1755,Z3052,Z471⟩,⟨Z650,(R u101 Z1997 101),Z3331,Z650⟩,⟨(R u21 Z1050 21),(R u37 Z2285 37),Z3710,(R u21 Z1050 21)⟩⟩,⟨⟨(R u36 Z148 36),(R u91 Z1428 91),(R (R Z2698 u100 100) u120 120),Z3950⟩,⟨Z492,Z1811,(R Z3129 u53 53),Z492⟩,⟨Z883,(R u121 Z2100 121),Z3467,Z883⟩,⟨(R Z1128 u94 94),(R Z2352 u48 48),Z3756,(R Z1128 u94 94)⟩⟩,⟨⟨Z181,(R u32 (R u30 Z1503 30) 32),(R (R Z2803 u117 117) u120 120),Z4043⟩,⟨Z516,(R u101 Z1891 101),(R (R Z3210 u94 94) u122 122),Z516⟩,⟨Z927,(R Z2167 u122 122),Z3525,Z927⟩,⟨(R u32 Z1187 32),(R u15 Z2400 15),Z3816,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 (R u91 Z1274 91) 121),Z2583,Z3866⟩,⟨(R u65 Z434 65),(R (R Z1603 u79 79) u96 96),(R u57 Z2925 57),Z4147⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u37 Z1969 37),Z3291,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1013 u28 28) u52 52),(R Z2222 u123 123),Z3654,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z103 1),(R u91 Z1372 91),Z2639,(R (R Z3909 u48 48) u112 112)⟩,⟨Z475,(R (R Z1760 u97 97) u100 100),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z475⟩,⟨Z671,(R u56 (R u36 Z2017 36) 56),Z3352,Z671⟩,⟨(R u85 Z1066 85),(R u101 Z2310 101),Z3716,(R u85 Z1066 85)⟩⟩,⟨⟨Z155,Z1436,(R u56 Z2765 56),Z3959⟩,⟨Z498,(R u36 Z1822 36),(R u121 Z3143 121),Z498⟩,⟨Z898,(R Z2112 u97 97),Z3500,Z898⟩,⟨(R u21 Z1142 21),Z2361,Z3774,(R u21 Z1142 21)⟩⟩,⟨⟨Z287,(R u32 (R u30 Z1512 30) 32),(R u56 Z2813 56),Z4117⟩,⟨(R u15 Z525 15),(R u37 Z1906 37),(R (R Z3233 u59 59) u64 64),(R u15 Z525 15)⟩,⟨(R Z934 u81 81),Z2188,Z3569,(R Z934 u81 81)⟩,⟨(R u32 Z1193 32),Z2425,Z3826,(R u32 Z1193 32)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u30 Z1293 30),(R Z2591 u122 122),Z3874⟩,⟨Z455,(R u36 Z1723 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4165⟩,⟨Z605,(R u37 Z1974 37),Z3317,Z605⟩,⟨Z1025,Z2265,Z3661,Z1025⟩⟩,⟨⟨(R u65 Z118 65),(R (R u91 Z1389 91) u123 123),(R Z2645 u123 123),Z3929⟩,⟨Z479,(R u36 Z1771 36),(R (R Z3100 u122 122) u123 123),Z479⟩,⟨(R u15 Z736 15),Z2064,Z3420,(R u15 Z736 15)⟩,⟨(R u21 Z1080 21),Z2325,Z3722,(R u21 Z1080 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u30 (R u21 Z1449 21) 30),(R u56 Z2769 56),Z4024⟩,⟨Z502,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3166,Z502⟩,⟨(R Z906 u17 17),(R (R Z2140 u44 44) u58 58),Z3508,(R Z906 u17 17)⟩,⟨(R u85 Z1158 85),Z2374,Z3780,(R u85 Z1158 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u32 (R u30 Z1516 30) 32),Z2849,(R (R Z4124 u48 48) u112 112)⟩,⟨(R u91 Z546 91),(R u37 Z1913 37),Z3241,(R u91 Z546 91)⟩,⟨(R (R Z957 u17 17) u27 27),(R (R Z2195 u44 44) u59 59),Z3614,(R (R Z957 u17 17) u27 27)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u57 Z2490 57),Z3830,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1232 u96 96) u120 120),Z2551,Z3858⟩,⟨Z402,(R u32 (R u15 Z1556 15) 32),(R u56 Z2862 56),(R (R Z4133 u48 48) u112 112)⟩,⟨(R Z560 u79 79),(R u101 Z1938 101),Z3252,(R Z560 u79 79)⟩,⟨(R u91 Z971 91),Z2205,Z3619,(R u91 Z971 91)⟩⟩,⟨⟨(R u65 Z70 65),Z1328,(R (R Z2615 u52 52) u59 59),Z3882⟩,⟨Z466,Z1729,(R u121 Z2943 121),Z466⟩,⟨Z615,(R u101 Z1988 101),Z3325,Z615⟩,⟨Z1041,Z2276,Z3680,Z1041⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1422 91),Z2688,Z3938⟩,⟨Z488,Z1785,(R u57 Z3111 57),Z488⟩,⟨Z814,(R u57 Z2080 57),Z3437,Z814⟩,⟨(R u85 Z1108 85),Z2346,Z3746,(R u85 Z1108 85)⟩⟩,⟨⟨Z175,(R u85 Z1493 85),Z2798,Z4040⟩,⟨Z507,(R u37 Z1879 37),(R (R Z3206 u94 94) u122 122),Z507⟩,⟨Z923,Z2156,Z3515,Z923⟩,⟨(R u85 Z1170 85),(R u15 Z2395 15),Z3789,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 (R u91 Z1265 91) 121),(R (R Z2567 u52 52) u58 58),Z3862⟩,⟨(R u1 Z408 1),(R u32 (R u15 Z1563 15) 32),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R (R Z4140 u48 48) u112 112)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u37 Z1959 37),(R Z3260 u123 123),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z989,(R Z2219 u123 123),Z3641,Z989⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1339 u94 94) u122 122),Z2627,Z3886⟩,⟨Z472,Z1756,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z472⟩,⟨Z651,(R u101 Z1998 101),Z3333,Z651⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z2287 37),Z3712,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z149,(R u91 Z1429 91),(R (R Z2699 u100 100) u120 120),Z3951⟩,⟨Z495,(R (R Z1813 u97 97) u100 100),(R u121 Z3132 121),Z495⟩,⟨Z894,(R u121 Z2102 121),Z3488,Z894⟩,⟨(R u21 Z1130 21),(R Z2353 u48 48),Z3763,(R u21 Z1130 21)⟩⟩,⟨⟨Z184,(R u32 (R u30 Z1504 30) 32),Z2806,Z4047⟩,⟨(R u15 Z517 15),(R u101 Z1895 101),Z3211,(R u15 Z517 15)⟩,⟨Z929,(R Z2168 u122 122),Z3560,Z929⟩,⟨(R u56 Z1189 56),(R u15 Z2401 15),Z3817,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 (R u91 Z1277 91) 121),Z2586,Z3868⟩,⟨(R u65 Z441 65),(R u32 (R u30 Z1608 30) 32),(R u57 Z2926 57),Z4151⟩,⟨Z592,(R u37 Z1970 37),(R (R (R Z3314 u96 96) u112 112) u120 120),Z592⟩,⟨(R (R Z1014 u28 28) u52 52),Z2252,Z3656,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1373 91),(R Z2641 u123 123),Z3918⟩,⟨Z476,(R (R Z1761 u97 97) u100 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z476⟩,⟨Z678,(R u56 (R u36 Z2023 36) 56),Z3388,Z678⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z2313 101),Z3718,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u36 Z156 36),Z1440,(R u56 Z2766 56),Z3960⟩,⟨Z499,(R u36 Z1825 36),(R u121 Z3144 121),Z499⟩,⟨Z901,Z2117,Z3501,Z901⟩,⟨(R u21 Z1144 21),Z2365,Z3775,(R u21 Z1144 21)⟩⟩,⟨⟨Z288,(R u32 (R u30 Z1513 30) 32),(R u56 Z2814 56),Z4121⟩,⟨(R u15 Z530 15),(R u37 Z1907 37),(R (R Z3234 u59 59) u64 64),(R u15 Z530 15)⟩,⟨Z936,(R (R Z2191 u44 44) u59 59),Z3570,Z936⟩,⟨(R u56 Z1195 56),(R (R Z2430 u79 79) u112 112),Z3827,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u30 Z1294 30),(R Z2592 u122 122),Z3875⟩,⟨Z459,(R u36 Z1724 36),(R u121 Z2939 121),Z4166⟩,⟨Z606,Z1983,Z3318,Z606⟩,⟨Z1036,(R (R Z2270 u100 100) u112 112),Z3665,Z1036⟩⟩,⟨⟨(R u65 Z126 65),(R (R u91 Z1390 91) u123 123),(R Z2646 u123 123),Z3930⟩,⟨Z480,(R u36 Z1773 36),(R (R Z3101 u122 122) u123 123),Z480⟩,⟨(R u15 Z743 15),(R u57 Z2067 57),Z3432,(R u15 Z743 15)⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2329,Z3724,(R u30 (R u21 Z1081 21) 30)⟩⟩,⟨⟨(R u36 Z161 36),(R u30 (R u21 Z1452 21) 30),Z2770,(R (R Z4025 u48 48) u112 112)⟩,⟨Z503,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u30 Z3178 30),Z503⟩,⟨(R Z908 u17 17),(R (R Z2141 u44 44) u58 58),Z3509,(R Z908 u17 17)⟩,⟨(R u85 Z1159 85),Z2375,Z3782,(R u85 Z1159 85)⟩⟩,⟨⟨Z391,(R u30 Z1517 30),Z2850,Z4126⟩,⟨Z547,(R u101 Z1932 101),Z3245,Z547⟩,⟨(R (R Z962 u17 17) u27 27),Z2197,Z3615,(R (R Z962 u17 17) u27 27)⟩,⟨(R u56 Z1201 56),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3832,(R u56 Z1201 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
