import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2739506 : Store4 := (node (node (node (node (node (lf 57349) (lf 1728707) (lf 17114783975) (lf 11275624488)) (node (lf 10537312403) (lf 6510223439) (lf 3187075) (lf 139653010145376)) (node (lf 127005338443943) (lf 53332690034719) (lf 3424585) (lf 127005338443943)) (node (lf 12148170899) (lf 128108541542568) (lf 3219847) (lf 12148170899))) (node (node (lf 2483200005) (lf 56630687883271) (lf 8389615707) (lf 16644333688)) (node (lf 12416393365) (lf 1810643) (lf 3408153) (lf 17046683755)) (node (lf 8560118009301034107016) (lf 140202699579599) (lf 3490135) (lf 8560118009301034107016)) (node (lf 846777897163456660) (lf 8389500973) (lf 123154966773776) (lf 846777897163456660))) (node (node (lf 13356032135) (lf 1794253) (lf 141304224768189) (lf 13087703092)) (node (lf 319523) (lf 9076798001593970114710) (lf 3506473) (lf 319523)) (node (lf 90673421238059478307602444) (lf 59930162274341) (lf 3424613) (lf 90673421238059478307602444)) (node (lf 12819325083) (lf 110621361574202983892762670) (lf 136349643374616) (lf 12819325083))) (node (node (lf 10035389090457605734408) (lf 1695823) (lf 141304358953199) (lf 16913031292)) (node (lf 125905692598437) (lf 53332555702301) (lf 3473719) (lf 125905692598437)) (node (lf 3288719401) (lf 1612349146651181094) (lf 3408241) (lf 3288719401)) (node (lf 139100906021045) (lf 811059) (lf 138548935098396) (lf 139100906021045)))) (node (node (node (lf 1204357) (lf 6778560517) (lf 3080313) (lf 14362001443)) (node (lf 12147957909) (lf 794705) (lf 3293443) (lf 136354743648356)) (node (lf 1384489) (lf 69825498701903) (lf 3162443) (lf 1384489)) (node (lf 33538661834789) (lf 909419) (lf 3441021) (lf 33538661834789))) (node (node (lf 13221568645) (lf 963883583311200390) (lf 17114833147) (lf 17046986878)) (node (lf 15944730714125) (lf 1810581) (lf 3522841) (lf 139654889193596)) (node (lf 1433773) (lf 1585320401457348688) (lf 3342685) (lf 1433773)) (node (lf 2539558) (lf 110016824868412175078228012) (lf 10200793112) (lf 2539558))) (node (node (lf 2751537159) (lf 1925327) (lf 141304224522429) (lf 126455917625396)) (node (lf 1368227) (lf 16711950551) (lf 3244331) (lf 1368227)) (node (lf 15906218149) (lf 1603336999258325028) (lf 3359079) (lf 15906218149)) (node (lf 4094124061) (lf 1076488969238724782) (lf 10469269532) (lf 4094124061))) (node (node (lf 7674638256168252833928) (lf 6375989319) (lf 9445881521099734106302) (lf 126458199326806)) (node (lf 125906229436549) (lf 12839492372788972978204) (lf 3375425) (lf 125906229436549)) (node (lf 3288703017) (lf 127008828350631) (lf 3539313) (lf 3288703017)) (node (lf 851282596235411612) (lf 2023651) (lf 12080021534) (lf 851282596235411612)))) (node (node (node (lf 1335431) (lf 1026932878448541828) (lf 3080313) (lf 15301640227)) (node (lf 12147925125) (lf 123709085573265) (lf 3449251) (lf 15772467302)) (node (lf 101716168335525) (lf 52232909938719) (lf 3293515) (lf 101716168335525)) (node (lf 1387137825643986964) (lf 1958123) (lf 3383707) (lf 1387137825643986964))) (node (node (lf 1105927) (lf 180325276237892) (lf 17114816699) (lf 123156577386536)) (node (lf 51131384569869) (lf 52232641470535) (lf 3309861) (lf 51131384569869)) (node (lf 1925295) (lf 193520556802128) (lf 3440993) (lf 1925295)) (node (lf 101716906541208) (lf 1135037413930401964) (lf 98966247473176) (lf 101716906541208))) (node (node (lf 1677860873) (lf 6241755205) (lf 1139548160517701820) (lf 138550545711156)) (node (lf 55528357437477) (lf 136354475983000) (lf 3391789) (lf 55528357437477)) (node (lf 7449485359) (lf 130307497435301) (lf 3506535) (lf 7449485359)) (node (lf 8389107765) (lf 202317522370608) (lf 13087506460) (lf 8389107765))) (node (node (lf 15944596496403) (lf 100949364644900102929432590) (lf 141304359002361) (lf 138552827412566)) (node (lf 3154452519) (lf 139103322218653) (lf 3506497) (lf 3154452519)) (node (lf 97318524493969) (lf 8781695141208057757862) (lf 3375481) (lf 97318524493969)) (node (lf 17047216302) (lf 2056371) (lf 15301640222) (lf 17047216302)))) (node (node (node (lf 873787397950718084) (lf 6912925767) (lf 16712016057) (lf 1925155)) (node (lf 18790686740) (lf 5839151123) (lf 3383707) (lf 16643981419)) (node (lf 8560118009301034123428) (lf 140202833862875) (lf 3359063) (lf 8560118009301034123428)) (node (lf 846777897163571364) (lf 8389501029) (lf 3506559) (lf 846777897163571364))) (node (node (lf 4765048839) (lf 180325276221448) (lf 1711436586065690716) (lf 15771959336)) (node (lf 157236471259150) (lf 188022797295686) (lf 3375401) (lf 157236471259150)) (node (lf 7315267629) (lf 13060772241828668530722) (lf 3539297) (lf 7315267629)) (node (lf 4094124083) (lf 7449927727) (lf 125354526933016) (lf 4094124083))) (node (node (lf 92918464454789) (lf 15906480325) (lf 210015244730478) (lf 15302418532)) (node (lf 55528894275589) (lf 1810525) (lf 3522869) (lf 55528894275589)) (node (lf 12819226791) (lf 1062975421309026468) (lf 3211631) (lf 12819226791)) (node (lf 68723570810909) (lf 1007715) (lf 126454307012636) (lf 68723570810909))) (node (node (lf 29138736029701) (lf 16040714439) (lf 141304291885280) (lf 15033262176)) (node (lf 6912598055) (lf 9298167940976811278492) (lf 3227973) (lf 6912598055)) (node (lf 434227) (lf 136904835916005) (lf 3473785) (lf 434227)) (node (lf 2621488) (lf 1126035161941164210) (lf 16643981342) (lf 2621488))))) (node (node (node (node (lf 155655) (lf 1859779) (lf 17114783959) (lf 12080021539)) (node (lf 12147925139) (lf 6510223437) (lf 3227907) (lf 126459138850916)) (node (lf 127004935774343) (lf 53332690001999) (lf 3457353) (lf 127004935774343)) (node (lf 12550824083) (lf 136355080077480) (lf 3375485) (lf 12550824083))) (node (node (lf 4630683653) (lf 12027736550504854511622) (lf 8389615675) (lf 16912449571)) (node (lf 32437673631771) (lf 1728709) (lf 3424537) (lf 17047576702)) (node (lf 385069) (lf 1008928926708973774) (lf 3539287) (lf 385069)) (node (lf 20804157478) (lf 7315497005) (lf 136349106503696) (lf 20804157478))) (node (node (lf 1122313) (lf 1925325) (lf 139105067180221) (lf 117659824472116)) (node (lf 417827) (lf 1843415) (lf 3522857) (lf 417827)) (node (lf 12685025453) (lf 1603340847750594628) (lf 3457381) (lf 12685025453)) (node (lf 12550824091) (lf 140203773452495) (lf 138548666662936) (lf 12550824091))) (node (node (lf 6493974569610265067656) (lf 5436465223) (lf 141304358887615) (lf 17047249022)) (node (lf 99517145063557) (lf 68725987057693) (lf 3506487) (lf 99517145063557)) (node (lf 3288719401) (lf 1612345298024710182) (lf 3441009) (lf 3288719401)) (node (lf 103915996946589) (lf 679987) (lf 139648446742556) (lf 103915996946589)))) (node (node (node (lf 1335429) (lf 1459221259950268420) (lf 3080313) (lf 14362632278)) (node (lf 99516339626117) (lf 6510223377) (lf 3326211) (lf 138553766936676)) (node (lf 1333091880732508196) (lf 53332689936415) (lf 3195211) (lf 1333091880732508196)) (node (lf 33538661720085) (lf 876643) (lf 3473789) (lf 33538661720085))) (node (node (lf 13221601413) (lf 5436399685) (lf 16980599003) (lf 98967321215016)) (node (lf 51131384569883) (lf 1613973) (lf 3490079) (lf 51131384569883)) (node (lf 1532077) (lf 1585320401457348688) (lf 3318163) (lf 1532077)) (node (lf 20804157478) (lf 139104127590605) (lf 10200834072) (lf 20804157478))) (node (node (lf 22541666164741) (lf 1794243) (lf 1153060609606910172) (lf 12080472116)) (node (lf 1466531) (lf 2040033) (lf 3260715) (lf 1466531)) (node (lf 15906349229) (lf 13134568224772871192612) (lf 3408231) (lf 15906349229)) (node (lf 8389107771) (lf 1144045712696787118) (lf 10940022812) (lf 8389107771))) (node (node (lf 1812111379) (lf 5302181903) (lf 9445881521099733975230) (lf 14362173526)) (node (lf 6641602578041397330052) (lf 16980353243) (lf 3408193) (lf 6641602578041397330052)) (node (lf 401453) (lf 131407143297191) (lf 3359091) (lf 401453)) (node (lf 1135011022429847708) (lf 2023603) (lf 1597470) (lf 1135011022429847708)))) (node (node (node (lf 1597575) (lf 1630279) (lf 141303956299961) (lf 15302156388)) (node (lf 83573018345606) (lf 123709085556881) (lf 3482023) (lf 136354877866086)) (node (lf 101716705222821) (lf 69825364418639) (lf 3342667) (lf 101716705222821)) (node (lf 1387141674136010772) (lf 1925347) (lf 3408255) (lf 1387141674136010772))) (node (node (lf 1006706695) (lf 1477224662940811272) (lf 2072701) (lf 125355600674856)) (node (lf 8117414155484147122316) (lf 1540282755446358086) (lf 3211559) (lf 8117414155484147122316)) (node (lf 1925307) (lf 15101321437) (lf 3473761) (lf 1925307)) (node (lf 136351858458776) (lf 1957999) (lf 13087473688) (lf 136351858458776))) (node (node (lf 2751668233) (lf 7315497029) (lf 1153060608667254972) (lf 139650057355316)) (node (lf 55528894308389) (lf 6376104027) (lf 3375413) (lf 55528894308389)) (node (lf 7449468967) (lf 1062977070778040516) (lf 3539303) (lf 7449468967)) (node (lf 4094009373) (lf 1657385143260282928) (lf 117658213859356) (lf 4094009373))) (node (node (lf 29138736029715) (lf 16040730831) (lf 141304359002337) (lf 139652339056726)) (node (lf 2751782919) (lf 16980353229) (lf 3522881) (lf 2751782919)) (node (lf 97318390276241) (lf 9076843046387410583718) (lf 3408249) (lf 97318390276241)) (node (lf 21475328048) (lf 1859795) (lf 15435874334) (lf 21475328048)))) (node (node (node (lf 1409359877) (lf 5839052807) (lf 1153058410315186360) (lf 1335403)) (node (lf 153933305774088) (lf 1761491) (lf 3457297) (lf 16644923512)) (node (lf 8560081976655523119240) (lf 140202833862871) (lf 3408215) (lf 8560081976655523119240)) (node (lf 846777897163571348) (lf 7315693645) (lf 3539327) (lf 846777897163571348))) (node (node (lf 9597689991) (lf 1486246157188972620) (lf 1711436586065690684) (lf 136350717116456)) (node (lf 123705863938193) (lf 14430134471) (lf 3408169) (lf 123705863938193)) (node (lf 4094009381) (lf 15504023779) (lf 3309923) (lf 4094009381)) (node (lf 12819341499) (lf 8523735119) (lf 126454038577176) (lf 12819341499))) (node (node (lf 86321394720901) (lf 13758931085) (lf 210015244730462) (lf 15436636262)) (node (lf 88253503491431971867082756) (lf 68725987057755) (lf 3359031) (lf 88253503491431971867082756)) (node (lf 16040452263) (lf 1892455) (lf 3285391) (lf 16040452263)) (node (lf 68723570745373) (lf 1007699) (lf 10469859356) (lf 68723570745373))) (node (node (lf 10182836931262867980292) (lf 16040714383) (lf 141304291852512) (lf 15772418144)) (node (lf 6912532487) (lf 1826911) (lf 3293511) (lf 6912532487)) (node (lf 483379) (lf 128108608659625) (lf 3506553) (lf 483379)) (node (lf 21475328048) (lf 17114800375) (lf 16912449566) (lf 21475328048))))) (node (node (node (node (lf 1161947396767268868) (lf 1613893) (lf 16577781975) (lf 12080930868)) (node (lf 10537345173) (lf 663629) (lf 3252619) (lf 15301697636)) (node (lf 783718705347707014) (lf 69825498701911) (lf 3490121) (lf 783718705347707014)) (node (lf 837768498751226002) (lf 1925227) (lf 3391869) (lf 837768498751226002))) (node (node (lf 4630814725) (lf 127008023109831) (lf 8523833435) (lf 16912769148)) (node (lf 50029859676187) (lf 14161584277) (lf 3473689) (lf 138555109113976)) (node (lf 876589) (lf 1843297) (lf 3277149) (lf 876589)) (node (lf 2539570) (lf 68726792429645) (lf 139647641436176) (lf 2539570))) (node (node (lf 22541666164743) (lf 1695939) (lf 141304224653533) (lf 123157382692916)) (node (lf 811043) (lf 2040023) (lf 3162411) (lf 811043)) (node (lf 15906250925) (lf 1603340847750594596) (lf 3506533) (lf 15906250925)) (node (lf 1548349) (lf 140203773452463) (lf 139648178307096) (lf 1548349))) (node (node (lf 7674638256168252850316) (lf 6376005711) (lf 140204578824383) (lf 123159664394326)) (node (lf 125906229469349) (lf 12839492374438441861196) (lf 3522871) (lf 125906229469349)) (node (lf 401455) (lf 13208364209366475784230) (lf 3457393) (lf 401455)) (node (lf 139100905971885) (lf 1666398938913718322) (lf 1335326) (lf 139100905971885)))) (node (node (node (lf 1597573) (lf 15369609413) (lf 3080313) (lf 15033172003)) (node (lf 10537312389) (lf 663569) (lf 3350935) (lf 139653278580836)) (node (lf 1333091880732508168) (lf 69825498701855) (lf 3244363) (lf 1333091880732508168)) (node (lf 1387141674136125476) (lf 1007723) (lf 3539325) (lf 1387141674136125476))) (node (node (lf 11074183301) (lf 4765294601) (lf 16980598971) (lf 13087604776)) (node (lf 51129237020685) (lf 120960373522580) (lf 3522847) (lf 51129237020685)) (node (lf 1925293) (lf 193520556818524) (lf 3375457) (lf 1925293)) (node (lf 101716973658265) (lf 139104127590573) (lf 10939990040) (lf 101716973658265))) (node (node (lf 1677795333) (lf 1053962173398220994) (lf 1153060609606910140) (lf 15772057652)) (node (lf 1859747) (lf 1843353) (lf 3309867) (lf 1859747)) (node (lf 1433647) (lf 1603340847750348836) (lf 3424615) (lf 1433647)) (node (lf 4094074925) (lf 7449976881) (lf 92369446043676) (lf 4094074925))) (node (node (lf 12013756563) (lf 7449862223) (lf 9445881518900173848766) (lf 15772336214)) (node (lf 8412490009117514285188) (lf 16980386013) (lf 3440961) (lf 8412490009117514285188)) (node (lf 401449) (lf 9076870068535266394310) (lf 3391859) (lf 401449)) (node (lf 12819316910) (lf 2056419) (lf 14362001438) (lf 12819316910)))) (node (node (node (lf 1335443) (lf 5839118407) (lf 17249018089) (lf 15435874339)) (node (lf 1253401) (lf 1728595) (lf 3514795) (lf 138553901154406)) (node (lf 128105521160357) (lf 52232641437727) (lf 3391821) (lf 128105521160357)) (node (lf 103916265447589) (lf 2056427) (lf 3441023) (lf 103916265447589))) (node (node (lf 2617319431) (lf 180324605132808) (lf 68727731888189) (lf 126455112319016)) (node (lf 8117414157133615890572) (lf 188022797295698) (lf 3227943) (lf 8117414157133615890572)) (node (lf 1053944579064430754) (lf 1859683) (lf 3490145) (lf 1053944579064430754)) (node (lf 136351858360472) (lf 8523735143) (lf 117657945423896) (lf 136351858360472))) (node (node (lf 92918464454791) (lf 7315628109) (lf 2089087) (lf 14362894422)) (node (lf 55528894341157) (lf 14967087323) (lf 3391797) (lf 55528894341157)) (node (lf 12819243183) (lf 1062977070778040484) (lf 3309933) (lf 12819243183)) (node (lf 8389107757) (lf 202317522141232) (lf 123155772080156) (lf 8389107757))) (node (node (lf 15944596496389) (lf 14027448463) (lf 141304358969569) (lf 125359358771296)) (node (lf 6912548903) (lf 14832738461) (lf 3547567) (lf 6912548903)) (node (lf 97318457409704) (lf 9076870068535266164902) (lf 3424633) (lf 97318457409704)) (node (lf 2621500) (lf 1859763) (lf 876574) (lf 2621500)))) (node (node (node (lf 2483101701) (lf 6912794631) (lf 2056315) (lf 1925283)) (node (lf 18790686728) (lf 1794259) (lf 3277077) (lf 16912449643)) (node (lf 8560118005452542083208) (lf 140202833862863) (lf 3424599) (lf 8560118005452542083208)) (node (lf 828761849185206420) (lf 7315693613) (lf 83572547584016) (lf 828761849185206420))) (node (node (lf 11208302727) (lf 1695949) (lf 1711436586065559612) (lf 138549740404776)) (node (lf 123156108116120) (lf 14967038151) (lf 3424553) (lf 123156108116120)) (node (lf 7315234853) (lf 8634112179769926238370) (lf 3375461) (lf 7315234853)) (node (lf 12685107379) (lf 8523735087) (lf 10201423896) (lf 12685107379))) (node (node (lf 112710479126669) (lf 15906611405) (lf 210015244632158) (lf 1597547)) (node (lf 88255274414891845003001860) (lf 53332555816989) (lf 3408183) (lf 88255274414891845003001860)) (node (lf 16040583343) (lf 61029808136231) (lf 3342703) (lf 16040583343)) (node (lf 95509714816837451367415836) (lf 1007667) (lf 15771861020) (lf 95509714816837451367415836))) (node (node (lf 99516071190675) (lf 6510223439) (lf 141304157634784) (lf 136354475212896)) (node (lf 88859811084653856798556166) (lf 53332690034775) (lf 3375433) (lf 88859811084653856798556166)) (node (lf 417811) (lf 136904835915945) (lf 3539321) (lf 417811)) (node (lf 1614019) (lf 16712130791) (lf 17046683678) (lf 1614019))))) (node (node (node (node (lf 1106053) (lf 6778626117) (lf 2039929) (lf 1597603)) (node (lf 99516071190661) (lf 6510223437) (lf 3260675) (lf 15772450916)) (node (lf 1035923583015338118) (lf 53332690001951) (lf 3539273) (lf 1035923583015338118)) (node (lf 1482805) (lf 893035) (lf 3416479) (lf 1482805))) (node (node (lf 11074084997) (lf 127008023044231) (lf 8523833403) (lf 17046683683)) (node (lf 1286173) (lf 1810629) (lf 3490073) (lf 139654620758136)) (node (lf 10994736881380318609442) (lf 53332690051153) (lf 3293533) (lf 10994736881380318609442)) (node (lf 20804157478) (lf 68726792429613) (lf 85772107743256) (lf 20804157478))) (node (node (lf 1677795335) (lf 1794255) (lf 141304224653501) (lf 125356405981236)) (node (lf 1351843) (lf 1761433) (lf 3195179) (lf 1351843)) (node (lf 12684992677) (lf 13134568224772871192612) (lf 3539301) (lf 12684992677)) (node (lf 4094124085) (lf 131407143362735) (lf 10469228572) (lf 4094124085))) (node (node (lf 7674638256168252850312) (lf 7449747535) (lf 9445881521099734106334) (lf 125358687682646)) (node (lf 125905424130181) (lf 12839366271999406604316) (lf 3277117) (lf 125905424130181)) (node (lf 3288703017) (lf 128108608413863) (lf 3482023) (lf 3288703017)) (node (lf 139100905971869) (lf 2056439) (lf 11274616862) (lf 139100905971869)))) (node (node (node (lf 1204359) (lf 15369543813) (lf 3080313) (lf 15033720928)) (node (lf 12147990677) (lf 6510223377) (lf 3416479) (lf 15435915366)) (node (lf 1333091880732491784) (lf 69825364451415) (lf 3260747) (lf 1333091880732491784)) (node (lf 1387141674136125460) (lf 1941739) (lf 3359103) (lf 1387141674136125460))) (node (node (lf 13221798021) (lf 5436383241) (lf 17114816731) (lf 117659019165736)) (node (lf 51131384569877) (lf 1761367) (lf 3178789) (lf 51131384569877)) (node (lf 1532079) (lf 193520556818512) (lf 3408225) (lf 1532079)) (node (lf 136901614280873) (lf 1067481769849749676) (lf 92369177608216) (lf 136901614280873))) (node (node (lf 2751537157) (lf 6241787981) (lf 1153060609606779068) (lf 136351522422836)) (node (lf 1351717) (lf 2039961) (lf 3326251) (lf 1351717)) (node (lf 3288719399) (lf 130307766132933) (lf 3457383) (lf 3288719399)) (node (lf 4094074909) (lf 202317522370640) (lf 98966515908636) (lf 4094074909))) (node (node (lf 1220629) (lf 7449731087) (lf 9408965512754617893054) (lf 136353804124246)) (node (lf 1368103) (lf 15101304989) (lf 3473729) (lf 1368103)) (node (lf 401425) (lf 9076870068535266394278) (lf 3252619) (lf 401425)) (node (lf 17047216314) (lf 2056403) (lf 15033171998) (lf 17047216314)))) (node (node (node (lf 1597587) (lf 6912860231) (lf 17249018041) (lf 15436374118)) (node (lf 153933305774088) (lf 6107619411) (lf 3547567) (lf 139653412798566)) (node (lf 6789194545579406164104) (lf 69825364418591) (lf 3359055) (lf 6789194545579406164104)) (node (lf 103915996881045) (lf 1941613) (lf 3473791) (lf 103915996881045))) (node (node (lf 4764803079) (lf 180325276237832) (lf 68726792364093) (lf 11275165736)) (node (lf 157236471259162) (lf 188022327492678) (lf 3309863) (lf 157236471259162)) (node (lf 4094042157) (lf 6913040483) (lf 3514795) (lf 4094042157)) (node (lf 1531963) (lf 7449927759) (lf 123155503644696) (lf 1531963))) (node (node (lf 92919001325703) (lf 100344827939109294114897932) (lf 1720444884832075870) (lf 15033983072)) (node (lf 55528357404677) (lf 9224371956933029675162) (lf 3506485) (lf 55528357404677)) (node (lf 16040468655) (lf 1044961022799544484) (lf 3342701) (lf 16040468655)) (node (lf 8389107741) (lf 202317387923504) (lf 125354795368476) (lf 8389107741))) (node (node (lf 29139004497941) (lf 14966972615) (lf 141304224751841) (lf 126458870415456)) (node (lf 3154436103) (lf 16980353181) (lf 3178821) (lf 3154436103)) (node (lf 1466419) (lf 9076870067985174806694) (lf 3449251) (lf 1466419)) (node (lf 21475328048) (lf 1728691) (lf 1925150) (lf 21475328048)))) (node (node (node (lf 4630585349) (lf 56630687948871) (lf 8523849851) (lf 16643981347)) (node (lf 153933305774088) (lf 1728659) (lf 3375385) (lf 16913358972)) (node (lf 8560118009301034123400) (lf 140202699612375) (lf 3473751) (lf 8560118009301034123400)) (node (lf 846776247694688404) (lf 8389501005) (lf 9663922192) (lf 846776247694688404))) (node (node (lf 13355786375) (lf 1679555) (lf 1711436585126035516) (lf 139649252048936)) (node (lf 303139) (lf 16577650887) (lf 3457321) (lf 303139)) (node (lf 7315365933) (lf 1876069) (lf 3391845) (lf 7315365933)) (node (lf 16845873339) (lf 69826438291503) (lf 15771828248) (lf 16845873339))) (node (node (lf 113809185431687) (lf 15906480269) (lf 141304358985967) (lf 16644595832)) (node (lf 99517413531813) (lf 68725987057741) (lf 3424567) (lf 99517413531813)) (node (lf 1450033) (lf 1612349146651181126) (lf 3375473) (lf 1450033)) (node (lf 103916399665309) (lf 811091) (lf 136349911810076) (lf 103916399665309))) (node (node (lf 99516339626131) (lf 663631) (lf 3162371) (lf 138553498501216)) (node (lf 96218610196615) (lf 69825498701915) (lf 3408201) (lf 96218610196615)) (node (lf 12550840499) (lf 136904835899561) (lf 3187075) (lf 12550840499)) (node (lf 1630403) (lf 16712130775) (lf 11274616867) (lf 1630403))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c2355c2190565 0x682356c4a30aee 0x116a045c08b01c6 0xf6c22d46af883e) (w 0x14fe2c3853e8d63 0x146415c46b38ac2 0x1ad604e849f0932 0xc1c15c46b7860e)) (q (w 0x1aee2c885188d73 0xd8c35ec3e1034d 0x124c24a854f09c6 0x3d415c851f0a42) (w 0x164426d44938432 0x694360c49f0d7f 0x1612361c1790132 0x1b1e29786c58b0e))) (q (q (w 0xfd41b746c98872 0xed422c46cb87d6 0x39406f83ae8d9b 0xfdc1528259033e) (w 0x1b3e35d849e854b 0x1b4622d83dd0349 0x124424a859509c6 0xad2369c51d0a42)) (q (w 0x5e40d246d587c6 0x1b66214844a8daf 0x160c36dc5910b1d 0x107c18b843d08b6) (w 0x10e436285608dbb 0x1dc0c746df879e 0x1b62370c3e3039e 0xcdc1af46e388e2)))) (q (q (q (w 0x163c2c885708dcb 0x161c27546e7881a 0x1bae214844e8dd3 0x163c376c5910a59) (w 0xf92378c32f0ddf 0x147a2b5c4990ad6 0x1462379c54f0ace 0x14dc29a46f58dda)) (q (w 0xcbc37cc4f10def 0x1ba426a46fb83ee 0x1bfe1ed84568dfb 0x10a422647018566) (w 0x39434381348e07 0x13a2382c0c701be 0x11cc37547078b22 0x1c2e35f84e88e13))) (q (q (w 0x4d2386c1f90346 0x136c0d1470f81be 0xb641cb84508e23 0x1c562c8855e8e27) (w 0x194a38bc70b03f1 0x1acc1eb47198112 0x103424a857a8e37 0x14b4197471d8a6a)) (q (w 0x133429585108e3f 0x66a390c1270476 0x1c9604187238302 0x1c02393c0830031) (w 0x113a135c26b04de 0x1234267426f838a 0x161c2b944cf824e 0x1ca6206870189aa))))) (q (q (q (q (w 0x113a395c6b10565 0x1be40fc472d83ce 0x161c26a472f865e 0x188432f80188e63) (w 0x1cce29b84d68cbf 0x106a383c7070b1d 0x106a39ac3fb08e2 0x15dc2ba4737835e)) (q (w 0x102c39dc4ed0e73 0x152239fc1f90e7b 0x1d0e29e87418b22 0xb5a3a2c42508b5) (w 0x133409342d78856 0x1d1e1768708899b 0x116438ac7150b1d 0x1d2e081811e8e93))) (q (q (w 0xad23a6c2f10e59 0x17ac00c474f8d62 0x1c2c0fa45eb8bca 0x1d4624c87108e17) (w 0x1c9a3a9c5770b11 0xe6421f47278122 0x1d5e23784788eab 0x7ea3acc16d03f5)) (q (w 0x13a40fa475b82be 0x1ba637485848ebb 0x15dc276475f83ea 0x1d8608581fb097a) (w 0x1d623b1c2590761 0x16a23b2c49909d2 0x14843954767860e 0x138c24884950b2a)))) (q (q (q (w 0x1cae18281a309be 0x165428ec5770a39 0xf8c22d87698566 0x1cae182872b07ba) (w 0x14c43b5c5770a01 0x1dbe19782370edb 0x137a3b8c42908cd 0x1dce2ca84df8aee)) (q (w 0xd4c1ab81490761 0x111c15581a08eeb 0x111e072835506ae 0xab20f2c1e50269) (w 0x6740d083f70892 0x3bc109872a8eef 0x12f62bb84bc8ef3 0x7923bdc2d90559))) (q (q (w 0x1b2419441e583c2 0x1df6363843c8d93 0x1bb426d477f8662 0x6ae18381ab065e) (w 0x1bb61f180ef0b52 0x16d2387c70f0339 0x1c42376c2890dda 0x138c0d4471182f2)) (q (w 0xadc3c0c521092a 0x1e161ec83448f07 0x16d437680ef0f05 0x4d2376c213058a) (w 0x7140cd478382fe 0x1e260bc81a28f0f 0x140424884ed03f1 0x1bbe377845a8923)))))) (q (q (q (q (q (w 0x1d8a245c48d0915 0xd540908357028a 0x68a246c1af01ca 0x14dc290476387c6) (w 0xcb23c6c4e30f17 0x1fc391478f8a5a 0x1c8e069810a80ff 0x8a23c8c41f0871)) (q (w 0xa241974793857a 0x1b1e36383308f2b 0x56423682770f25 0x10406481ff020a) (w 0x1be637c81f48f27 0x7440c74797865a 0x1bf637e81f48f33 0x1264388479b831e))) (q (q (w 0x1e7614483308e23 0x1e7e2c2848f0a5e 0x1e8624c84db0351 0x13a23bec77d0659) (w 0x1c460e881f50e22 0x7e23d1c78d0571 0x1ba421d47a582da 0x4323d3c1d103f6)) (q (w 0x141424a84c102da 0x1ea60298289046e 0x1e340d347ab8c5e 0x1ebe0bc82b90f5b) (w 0x1304282c5370a09 0x1ec618385fc8983 0x1ece39586530f5e 0x27c254c4970951)))) (q (q (q (w 0x5b41cc87a68f6b 0x1ede02982368f4f 0x12147c28f065d 0x10e2241c4850906) (w 0xe641a144858732 0x1eee18685ec8f73 0x125c26147bd860a 0x139624b84e48987)) (q (w 0x22c3dfc1810031 0x40409a47c18336 0x1f1614482368f87 0x125c26c47c780a6) (w 0x1db63b6833089b3 0x68a264c4c9024d 0xf641a147c987ba 0x1436286823a8f97))) (q (q (w 0x1f360f181df0269 0x1efa3e0c1af0f82 0x1efe0d0819b01c6 0x1c3a374c6e9087d) (w 0x6fe1ca83f1037e 0x14cc2b2c5670ac9 0x1f3e19883d70e1f 0xa243e8c76d0f89)) (q (w 0x4ae09581ec8fa7 0x1c8a27fc53f09fd 0x125c2b4472382da 0x66a24bc4f307ae) (w 0x159c28147d5828e 0x6123ebc4a50a07 0x1f5c04f406d80da 0x68c1ee845a8fb3))))) (q (q (q (q (w 0x14b424c84db0b1e 0x163e1448499865e 0x1f6e02987d90f89 0x1f7604f86ad0661) (w 0x13a23efc3ad06a9 0x2723f0c1f90f42 0x12360c1a90d82 0x12fa23fc48108fe)) (q (w 0x1b3c15b44818ace 0x1eb415b46cf8132 0x17a23f1c1790f5b 0x1f0408247e5860e) (w 0x15dc25147c18192 0x2643f3c4ed0947 0x2623f5c1f90fd3 0x10a423447ed80de))) (q (q (w 0x1fc60ff82288fdf 0x1fce10982250f55 0x1fcc3fac2c50fe1 0x1fde376804101de) (w 0x1de43d4c7a90c7d 0x1fdc3bcc0ef0426 0xdac0ac81010fde 0x27a3fbc3fd0dda)) (q (w 0x1fee03c87f9809a 0x10406487f70209 0x9dc3b887b28fef 0xabc10981ff0452) (w 0x10407787f7035e 0xd9c1fe841b06d6 0x19cc3dd84988f67 0x1fc413b82890ee2)))) (q (q (q (w 0xdac02080ef058a 0x1ef224cc3fd0f66 0x1ae42f347b3858a 0x1ef6395866c8f77) (w 0x163e07787b30b1d 0x1ebc3d9c2c50ce5 0x19ca3fbc0ef0426 0x194c3fb82c50f62)) (q (w 0x163e24c858f08e2 0x4040d781e50f7d 0x1a8c3d487b18192 0x1c9c23880ef0426) (w 0x1ea60ff80c90082 0x1eaa3fbc0c90209 0x84c3fa82250e56 0x1ef23fec04101de))) (q (q (w 0x1ea43fe87b1058a 0x7fc24c858f0e4e 0x10407780c90426 0xa400c44998dda) (w 0x4841fb8181055a 0x1efc06f8143033a 0xa7c00c458f8e4e 0x1c9c0ce83f901c6)) (q (w 0x1f0417c858f0f06 0x8a411e82470492 0x6bc3df81bf058a 0xda41b383fd0202) (w 0x7fc06480410e4e 0x84c3c087ba837f 0x6fc07782c50c5e 0xada123c499064a))))))) (q (q (q (q (q (q (w 0x83c1ab42f98ec6 0x1d5e1f887568b1f 0xbe23b1c3e3056d 0x1d9426dc4db0a32) (w 0x1bb407782130f56 0x91c1928499037e 0x1fca123c2c5038a 0xff420b846d0ef2)) (q (w 0x8a413b836b01de 0x11b6376804103fe 0x11b420d87570335 0x1c9c1b5836707fa) (w 0xc9424c81bf0192 0x8a413b824702b2 0x56602081ff058a 0x7ec123c7e70139))) (q (q (w 0x41228cc05308db 0x32419281bf02b2 0x1e72082c4990082 0x7d427884950a6a) (w 0x125617181d702b3 0x10ea376c45508f1 0x1d44296472783a2 0x1d7e3af843a8eaf)) (q (w 0x10f23b2c0410fe1 0x13542c2818f07ba 0x1d92247c52f091e 0x3bc38844d5858a) (w 0x129c399818e8b0b 0xc1c2fd47118132 0xb1433887af0e67 0x126407782130b0a)))) (q (q (q (w 0xae437a832e8933 0x1d963eb809c8b0b 0x1de631783050c7d 0x190c14487e50b09) (w 0x89408282130932 0x12663da8538820b 0xb3c02081050fe9 0x1e061448584820b)) (q (w 0x12fc2b384e10f11 0x1ea62c884b88f07 0x1df237ec6fd0319 0x13c40fd477d83b2) (w 0xcc429ac5350a6e 0x1be637c832e8f57 0x19d2114c2770451 0x10ec1cb839906aa))) (q (q (w 0x74426d85910b06 0xb2c13bc6650c8a 0xb2c33f47b18426 0x107421487b10f6b) (w 0x8a423347b181de 0x1e4c39b81110f62 0xff41b38369020a 0xb1402081ff06d6)) (q (w 0x8a61b383fd0836 0x8a41b5c2cb0d01 0x129404f4229820a 0x1e4e08684bf0ace) (w 0xd523d8c10506d5 0x130c08547bb84b2 0x1efe252809c8f7b 0x43425fc4bf0ace))))) (q (q (q (q (w 0x1f5e0b680530f83 0x41407782cf0b6e 0x1f9611487b108ea 0x9da3f4c7e903f5) (w 0x1f8c0c683db019e 0x134c32281d102f2 0x6fc33284db0b22 0xda41b3821301de)) (q (w 0x1f9431884710cfe 0x41411487b108ea 0x6fc11284d4837f 0x8a61f08344837f) (w 0xf4213bc0530f25 0xf7c1af43678e92 0xed422b4369856e 0x13562bb859489a7))) (q (q (w 0xff41bc833b06e5 0x1d263ec823689b7 0xf2a3c9c0cf0341 0x15dc2b147b184f2) (w 0xd842a683d10fb3 0x1f9618b86ae8fc7 0xf8429b855106c5 0x148615b87ad0a42)) (q (w 0x11322a0c5770a81 0x13542a647f3872e 0x153e2b3854e89ab 0x10ea2a4c7a90a91) (w 0x8bc1a647a98732 0x150e2b38542845f 0xf5c280c7d90a01 0x1d4c2ba47d98472)))) (q (q (q (w 0x1d4e204843d0aeb 0x1aba3fac6bb0ae1 0x8141a447fd8dce 0x200601f83728fff) (w 0x662401c3ed08d1 0x81411c480587ea 0x20261fa819c900f 0x12405c40506ed)) (q (w 0x4bc0f5448b8916 0x1c1e383845c83d7 0x672406c33706c1 0x7143c947d58faa) (w 0x13ce27a84f28f27 0x203e10c833706c5 0x7da2a6c5770a99 0x15de1cc81f78dd2))) (q (q (w 0x612256c4f50959 0xe441e441858196 0xcf6101833c8793 0x41a108c1fd0421) (w 0xe441e541078192 0xebe1c783ae8797 0x3b21d8c38f0761 0x31c07540ed818e)) (q (w 0x1b60e1806c81d7 0xea20e1c3910f61 0x30407e43a9870e 0x36e05f80da81fb) (w 0xce21e0c3890781 0x2fc06e43398716 0xa961c782a481bb 0x1df2135c31304d5)))))) (q (q (q (q (q (w 0x122400244f585c6 0x1624380048913 0x49a243c4c5024d 0x132c09344c5898e) (w 0x5062688140824f 0x8ea263c5090475 0x143c11d44cb8a16 0x1426288823a89a3)) (q (w 0x95a11dc5130475 0x145c13842578a2a 0xce629d833884e3 0x9c21f2c56d07c9) (w 0x161c0a042718b22 0x95e2c382568283 0x126a1f2c58707c9 0x14dc253449b8ace))) (q (q (w 0x12ae29b84aa894f 0x131a243c57f090d 0x160426244c78afe 0x132e2c084ca898b) (w 0x13e225ac56f0969 0x156c00244f98ade 0x49e2ad8126800b 0x13ea268c55b09a1)) (q (w 0x14ac29344fb8a56 0x122629584888a17 0x62284c52b0a11 0x80400c4245848a) (w 0x7f60fe80188403 0x62287c65d0031 0x80c00c41ff83fe 0x8fe11f80188407)))) (q (q (q (w 0x62125c24b0031 0x196400c45118c5a 0x145633080188a27 0x6228bc6630031) (w 0x196c00c45278caa 0x14de2d980188a57 0x6229dc6570031 0x174400c455b8c82)) (q (w 0x5e00b824c8033 0x9322b3c6070499 0x4c126400d801a 0x93630e85668027) (w 0x1b219ec0cd0679 0x186c287406d8196 0x80e06682028a1f 0x144219cc0c50671))) (q (q (w 0x184c28945118c02 0x145631285148a27 0x149a28bc6290a2d 0x185c29545278c16) (w 0x14de2d685368a57 0x156a29dc60f0a75 0x172c00c455b8c0a 0x12361bf848c8033)) (q (w 0x7ea2b3c39706b1 0x5c32f456d8e7a 0x15be34d800d0026 0xf64275853f0689) (w 0x34c1cc87a703f6 0x160627281a48aff 0x52c22745878b36 0x1c040c74591875e))))) (q (q (q (q (w 0x1cec0fa45b38816 0x7b22e8c40d0b97 0x10a43b8846b02ba 0xa6410d84828c0f) (w 0x112a309c2b50572 0x81415645918b22 0x5b40e8857e8c3b 0x18b6213845a8aff)) (q (w 0x10e2320c2130f8d 0x14fc362834507b2 0x195e14482388cab 0x1e7c21f465980a6) (w 0x19763b682388cb7 0x3b2330c4a90131 0x6640cd802d0292 0xb6229844f07e2))) (q (q (w 0x10442be84f30f49 0x198e17f874481db 0x1ba614082870475 0xf5a380c0f51019) (w 0xcb2389c3310e26 0xbec233473b8602 0xe241e8473d8766 0x2fc0854745870e)) (q (w 0x12a404e476d8182 0x14242aa83a88efb 0x12c022848a8aab 0x1e7e0bd81a4808b) (w 0x43406880f1099e 0x5f40d247a7821e 0x1ec402287a68f63 0x10442408578808b)))) (q (q (q (w 0x204617f832c8f4f 0x1c4a409c3e30349 0x13bc27885650dee 0x49c273481583f2) (w 0x1424e41dd83ba 0x139e16e8810800b 0x67c408c02f0421 0x114c15683f104b2)) (q (w 0xa6c17b808f089e 0x204612c8810902f 0x11240cc30d08b9 0xdb2022c4e50986) (w 0x11428386410706 0x139c389823b07da 0xe6c34c861f0212 0xeec1d9868907ae))) (q (q (w 0xf541da8693080a 0x198c022823a880b 0x101429c852d0db6 0xf5c1ea839b0776) (w 0x11634486990c3e 0x15a4202c0530ef9 0x205a022c289008a 0x1a9c02285df08f6)) (q (w 0x9742274045864a 0x10a4144881484bb 0x11639f866f008a 0xd7a320c0710911) (w 0xf5a389c337076a 0x8e43bec10f0682 0x15b240ac0530512 0x1a2240bc045038a)))))))) (q (q (q (q (q (q (q (w 0x12f43b58565102a 0x205c0fd84ed09de 0xf3a022c045038a 0x184240bc3870712) (w 0x206e05f80c5068a 0x27240ec26d079d 0x12b405b481f80a6 0x1b4636d86d09043)) (q (w 0x208e29c852d09ca 0x842022c16d0089 0x2d4156825b0056 0x6d40d0402b811e) (w 0xe6414487ce904b 0x11407686a50d12 0xa243ec482782da 0x23c156820500a6))) (q (q (w 0xb6417185df0536 0x1a941cc816d104e 0x11407686890cde 0x1f660a88458808b) (w 0x1162413c15108b9 0x1f62414c38d0712 0xd12415c14f0f92 0x53c0d4482d8716)) (q (w 0x16002807a905f 0x9b6134826d06bd 0x274418c4a90af9 0x9541a64833881e) (w 0x1c4174483584a2 0x143426884830a4a 0x67c1f8844e906f 0x20ee12a83429073)))) (q (q (q (w 0xab241ec8310821 0x7140fa483f8536 0x20b61c3882c9083 0x7d23e5c7cb0875) (w 0x1bc0cf48438396 0x5c0098512908b 0x129c04c4847801a 0x1e9e3d3810e9093)) (q (w 0x212e14d808f0559 0x272426c42708b1 0x59c266484f8d5a 0x4c293485182c2) (w 0x214e3368017001a 0x215627486db08b5 0x215e29c84e50351 0xb0242cc4f303e9))) (q (q (w 0x21540fa42c18536 0x128c27681f490ab 0x1f9e3f3809e90b7 0x1b42383c70703f1) (w 0x7e427486d18d7e 0x217e2a4810c90bb 0x218625285030471 0x154a11ac2050469)) (q (w 0x217c1b1486389ca 0x1c0a42fc33701ea 0x91c0fc470388e2 0x219e1cc83d690cb) (w 0x12f43b585651029 0x20560fc84ed09de 0xcba022c2c50089 0x21ae1448869909e))))) (q (q (q (q (w 0x21b61ca84670d45 0x21be06580c70331 0x62436c39110d9 0x692438c08f0122) (w 0xf74439c4e90d7e 0x108421c487583ea 0x7541d081f690ef 0x21c6041887083ef)) (q (w 0xdcc1b6815b0fed 0xcf61c9833c90f3 0x1c0a1e4c15d0791 0xebc381425d84ba) (w 0x1fce0e287f290f7 0x205205ac05d0169 0x114333881582da 0x21f61868706808b))) (q (q (w 0x15b243fc0470139 0x1c74198488183aa 0x81c1d283428e3b 0x220e12c8210874b) (w 0x8e411880470445 0x9b6136832e8447 0x69a442c0f90345 0x221e266848901f6)) (q (w 0x9b4133826306bd 0x2226185832e84db 0xdba09ec13d01b5 0xfec22a836d037e) (w 0x222e37b857a837f 0x1b7e1da841f0dbd 0x7be0f7812f03e1 0x7c61cc841f06cd)))) (q (q (q (w 0x1f2a1b3c59908b9 0xf440047cb8732 0x1f2e0e887ca9003 0x1bd619686f50569) (w 0x222e204888b065d 0x222a27ac41f09e9 0x85c1af488b8512 0xed422e4217876e)) (q (w 0xf543878330911b 0x1aac39e835e8e1f 0x1b1c21f473d8432 0x223e1d684508d8f) (w 0xdba448c3fd0835 0xd9a082c36d020a 0xd9e35583b50f16 0x1022449c307065d))) (q (q (w 0xcec1a948958ae2 0x22661cb889786f2 0x412377c6ef0659 0x226e1fe83790676) (w 0x22761fe83790835 0x9c244fc6130a19 0x1aec1dd821504d6 0xcdc3dc426b8db6)) (q (w 0x1c5638a83ce84e3 0xda635d874106d1 0x11623dcc2ed08a5 0xcdc1a244d589aa) (w 0x228e14b86f49143 0x196a452c2db05fa 0x116232dc2df073e 0x68a453c41f0dce)))))) (q (q (q (q (q (w 0x1032454c0c10186 0x1afc2b847f58fea 0x22b60d288ab881a 0xcec1fc48af82f2) (w 0x135e42484d69163 0x1b4a459c0770131 0x7440fa48b5860a 0x22e61a882ac916f)) (q (w 0x148a45dc2f708a1 0x1b143aa48bd8b02 0x7443aac79d0a5e 0x21ce43981f4917f) (w 0x230e0bc88c183a2 0x138a1d7c259075d 0x69405b84ab8956 0x119c1e4846a918b))) (q (q (w 0x13940d143c987f6 0x1caa464c553118f 0x1bc0c7472b81ea 0x23361ee88ac9197) (w 0x4560cd8115033d 0xd5a467c16d0ad9 0x52c1d848d18676 0x23560b683d491a7)) (q (w 0x63246bc56507a5 0x1bc422e48d983a2 0xd5c155819c91b7 0x10340e285ca91bb) (w 0x237e183832c8b97 0xbb4470c4730db1 0x2396044819c91c7 0x1cfa057c0af03e9)))) (q (q (q (w 0xc6c23348e782be 0x23ae155835691d3 0xf2a476c6d5034d 0x10041b648ef82ae) (w 0x954169823a91e3 0xbe01780ea91e7 0x1afc47ac6d50349 0x6ec09a48f78d76)) (q (w 0x6ee227844b0296 0xd1247cc3050e9d 0x1e8425c48fb8732 0x1db6060816d0eda) (w 0x1e8605f80c311b1 0x1ac246cc3071115 0xc5c3fa82b50dce 0x1fd641e80988d63))) (q (q (w 0x86440786f30571 0x20f642d80988de7 0x1ade02982190d6d 0x27e2068831013d) (w 0x68a37fc6ff0569 0x20c606180c11156 0xed4270854f06c1 0xfdc0ce485b8346)) (q (w 0x23f6418861e9157 0x187e41882cb0c3d 0x189c30a83050de5 0x20c606083fb07fa) (w 0x185447fc8c9101d 0x304418841b06fa 0xfac46e48318186 0xdfc072841b07d2))))) (q (q (q (q (w 0x18340d788310c22 0xb1430448318c3e 0x17fa418c8310c13 0x1db641885ff8eda) (w 0x23f2418c1090369 0x714228476d8eda 0xf5c2b682d9072e 0x11c447e456d8662)) (q (w 0x30442d476d8eda 0x182242dc0c50186 0x13942cd845d060a 0x183406180c10346) (w 0x30438648dd8c3e 0x226c40d83cd0186 0x187c30688dd0766 0x151c27288a88183))) (q (q (w 0x185447e80c10c3f 0x3063b6862710b6 0x1e7230ac1570d95 0x11d420d470d8eae) (w 0x187c1a2475787f6 0x188c05f80c50732 0x202424640c58182 0x26404e806f0086)) (q (w 0x186445484e3094e 0x16ac07281af0182 0x3060628611059e 0x31620f830508ad) (w 0x30647e80c10bfd 0xdbc246c2790fe1 0x180c39887a08bff 0x184645484dd0182)))) (q (q (q (w 0x63230cc4d90319 0x8643d7426f84de 0x10a4137461f860a 0x172417b88f90c4e) (w 0x1e2c2cd809900ee 0x138c2728731094e 0x2fc06188a909ba 0x184431180c10c06)) (q (w 0xb2c30682cf0b56 0x22d42cd88f8817f 0x189c45484e50183 0x184431180bf08e2) (w 0x113a05fc2cb0c1a 0x1ca40c640c385ee 0x2fe05f88fc84df 0x18222d5c24f05d1))) (q (q (w 0xb6419840bf817e 0x2fe05f88fc8b93 0x22c2082c3fd0209 0xe1c479460387fa) (w 0x976214825c8c13 0x7da2aac3870aa9 0xc4c13541f782d6 0xdc41f4837484d7)) (q (w 0x976238825c86e3 0x1902135c27f04d5 0x22e21bac0bf00ea 0x113c229883907de) (w 0xfa604781e705ee 0xfbc0a483af0559 0x79c396883908a6 0x231a0a4c2f7011e))))))) (q (q (q (q (q (q (w 0x1e0a306c0f502f2 0xf341a2461181ea 0x1844085860d0a8e 0x1c04069833701ea) (w 0x18362398770879b 0x184635f86bb11d9 0x188e10c8299056d 0x68a313c37f0231)) (q (w 0x1af41b046418372 0xd7a394c1510d7b 0x1db619b872d8432 0xacc11882950c39) (w 0x15ec28285710d76 0x1e0e34388468567 0xe643ce86550a5d 0x1ebe10c82b68f43))) (q (q (w 0xf7c103839b0685 0x211e0be81a69037 0x216e18683070ce5 0x216c2f683050bf9) (w 0x22a61e2837090b7 0x117e230845f07f1 0x1ea2230c3170e9d 0x11c43b847858f0a)) (q (w 0x53c0a983d4916b 0xf5409c8554918f 0x1bc426948dd879e 0x94c1ce87208de3) (w 0x94e05f8349068a 0x115e212830f08ad 0x1162476c3110569 0xfcc15648f3919a)))) (q (q (q (w 0xcbc127832c91fb 0x11fe05f847e9203 0x120a245c0bf0915 0x2fc2444483817e) (w 0x133605f84cc8913 0x1322267c0bf099d 0x2fc24344c9817e 0x131605f84c4890f)) (q (w 0x184a093c0bf024d 0x2fc3904613817e 0x214605f88508e43 0x20da0eec0bf03b9) (w 0x2fc0024837817e 0x221e05f8886800b 0x1c8205fc0bf113d 0xb1c337489f84fa))) (q (q (w 0xb3c2da49038b82 0x241e4818905858a 0x242639082070685 0x3f2485c2890df5) (w 0x149225bc489096e 0x14962d584d189a2 0x45a2d5c4890999 0x21642cd490d81de)) (q (w 0x243e1fd88b490b3 0xf52488c31308b9 0xff434b49138512 0x4c29d491587f6) (w 0x14ee33d8017001a 0x46248bc48b0475 0x1f0a013c11f004e 0x24661b887c38192))))) (q (q (q (q (w 0x246e18182fd0a19 0x165248ec0910559 0x3d422c810b097a 0x113248fc41f076a) (w 0x43a226c38f072a 0xfc3f844c18982 0xdbc020836c9243 0x248e1c983910083)) (q (w 0x1ef620587bd0af9 0x1b32492c0f511fd 0xed40f84927883e 0x24a61d0872083e3) (w 0xf32495c3e10e59 0x8c2496c4b90e82 0xb14102866d0432 0xe4c1c7837f06a6))) (q (q (w 0x24c61098370925f 0x24ce1c783950895 0x4b41aa802f06a5 0x1c72017c393071e) (w 0xc1c2fb493585b2 0x2176182885c926f 0x24e6098812d02e9 0xdf449dc4110d35)) (q (w 0x24f4082893a927b 0xe440fc84ed0e72 0x1ce649c815f0726 0x19ea49dc73f0d35) (w 0x1c141aa47398e72 0xe3c09981310d0e 0x204c15b47058726 0x1aec2be84e51027)))) (q (q (q (w 0xb243f8493d8ae2 0xff41be892306da 0x9241c888e70d36 0x1ce639c89390726) (w 0xe441ca831b08dd 0x250601080da927f 0x250e09d813f0689 0xe441ca840311d1)) (q (w 0x11c40f687ee91d3 0xfec09981310722 0x242e0af890a8fdf 0x33c1fb877b0f41) (w 0x66c19f82110f43 0x1c14047808b0342 0x75c32685dd035e 0x1a7c12181c503a2))) (q (q (w 0xc9c1eb49458fde 0x24ba2bbc3990aee 0x15942bb86870512 0x242c27684ef0ed6) (w 0x1a440af894503f6 0x1a6c3f7869f0e72 0x7b4234457791ce 0xe542bb867b08ea)) (q (w 0xfec09981310722 0x1a6a234c8e70d36 0x244a2bbc8e70596 0x7e42778565076a) (w 0x19ec39c869102be 0x11a623486a30aee 0x1c823f7c87d0bed 0x11a40ba487d83aa)))))) (q (q (q (q (q (w 0x5d2234c131025a 0x4b6098812d0212 0x1c0c1eb83990d3d 0x1bec29981c50aca) (w 0x119c17d8289065e 0x1a6c1bf83fb0d0e 0xe54096863911ce 0x11a40af838f0722)) (q (w 0x5d60af893a825b 0x4b6234812d082a 0x19ea37dc1770349 0x19ea096c12d0aee) (w 0xed40af82c90fde 0x1ce4348812d0d46 0x11dc17689328593 0xf4433d83990d3e))) (q (q (w 0x1cb43a0855f1226 0xdfc343833702be 0x1a8c2348939076a 0x4b639c8691025a) (w 0x4b609682c90cd9 0x5d2164c053021d 0x133c2ae412d825a 0x11a6067818c82eb)) (q (w 0x7ea2aec3b90e41 0xe3c1aa418b8316 0x248c3fb45778726 0x19ea381c3fd06de) (w 0x1bdc3ce873985da 0x11340e281f509e2 0xe541c7844b05b2 0x1d0c1e647ef8d3e)))) (q (q (q (w 0x1c0a1e6c0d31142 0x1c0e1c981310722 0x1932385c70b0dad 0x1d0e3f781af1186) (w 0x1fbe07a816d0fc1 0x1d0c31c87030d22 0x239e20f843a8e87 0x165428e82190571)) (q (w 0x19b41da8305018a 0x3161fd83ff0d46 0x1e5c35183050cd9 0x71416c83fb07fe) (w 0xe54226844b0836 0x106a1ffc743071e 0x1a441ff869f018a 0x1d0c1c88393020a))) (q (q (w 0xffe165867a818b 0x2240cd40c5818a 0xf643a0872c8a3b 0xa2419786f10a5a) (w 0x1a44378c305076a 0x1a8c1c98391020a 0x31423b867b08e2 0x242e0b587208e87)) (q (w 0x1d0c491c2c50cd9 0x24ce27286d68e87 0x1e2249cc9270b36 0xe4c1c8836f01de) (w 0x251635d87ae8f13 0x1d7c0fa83db09d2 0x6fc34882c50cda 0x1a7c1cc83930722))))) (q (q (q (q (w 0x3d43b049478e86 0x15dc31c80cf02da 0x1a444a386870e0a 0x1d861c98391037e) (w 0x8440cd87a10341 0x1d0c34f8243011e 0x31419f84750cf6 0x5dc49286388423)) (q (w 0x844336819b0116 0x6fc34882c5011e 0x17740e283930722 0x1d0c34f876103ae) (w 0x14c26087b68117 0xb1433682890432 0x33c0b682cf0b7e 0x1a1c38285770c72))) (q (q (w 0xe440df86910116 0x31423a867b0726 0x1d0410b80be8117 0x1dbc296804d0d76) (w 0x1d5416d8937065e 0x8641448385066e 0xe4c1c881bf0d22 0x1a7c23a867b0cb6)) (q (w 0xb3c2df80c50e86 0x141c0bb86188423 0xa8c49780cf07f2 0x1a1c1a9802f0aee) (w 0xb1433682890422 0xe54045864d03a2 0x1a443a1869f071e 0x19ec1c98391037e)))) (q (q (q (w 0x22e1fd80c508ea 0x1d0c06282cb08f1 0x1fbc31c408b8116 0x6fc348808b035e) (w 0x1c7a108c3930722 0x221444342438512 0x36406a80730d7e 0x1bf43cd842309d2)) (q (w 0x7440bc875f03ea 0xe141cc82110c9a 0x6fc34887430d3e 0xb3c2df83930722) (w 0x7440bc86fc81b3 0x33c108864d08eb 0x1a7c06c86870aee 0x5b40f840d98e86))) (q (q (w 0x6bc38186390d22 0x1a8c04587430d3e 0x24e434841f181b2 0x163427287890423) (w 0x7c432681d10f52 0x1a8c20f808b0826 0x3143a1869f01b2 0x1a440b6891e83e3)) (q (w 0x1a7c0d787030c72 0x364351808b0e86 0x7c43438577019e 0x4441b782108983) (w 0x15dc260864d005e 0x36435181f10d0e 0x1d0c34f808b0826 0xbe1c98391018a))))))))) (q (q (q (q (q (q (q (q (w 0x19ea045c2d90f39 0xf2417d83330f2e 0x714017837d0492 0xe3c22582d9089a) (w 0xc1419440c5872a 0x154437b87390512 0x248c1da82d90eda 0xe5422580c50d46)) (q (w 0x1a1c1be8691071e 0x2fa062c02f06fe 0xb14336873d052e 0xd0c1e78209076e) (w 0x1aec3a08565074a 0x14bc29685330a7e 0xcdc1c28289065e 0x31434f83990d22))) (q (q (w 0xbec1fd837f0d0e 0xbc1be83950792 0x1b3205fc3ff0492 0x36620f854f0b2e) (w 0xed406c876d1245 0x31434f80bf0d46 0xdf4348837f0d0e 0x13fc11840bf805e)) (q (w 0x105405f40c58686 0x17da05fc02f0c72 0x8ac1e741f1861a 0x92619183c88423) (w 0x1cba199c16d10b9 0xe4e14480bf02da 0xe4c17d841510d9 0xbe01783fb08aa)))) (q (q (q (w 0xbc35181f10e5d 0xbe05f816d0512 0x2fe1ce839b0e41 0x127a1c9c16d10c9) (w 0x1f9c0fd441386d2 0x113636a85868897 0x134a260c6af0da6 0x36438944ff8ed2)) (q (w 0xbe01783fe81b3 0x16541ef854d0e59 0x8641da84d309fe 0x134e069818c87ff) (w 0xae224cc4990f39 0xb6c19444ff860a 0xd2409e83428a0f 0x3440b3810e827b))) (q (q (w 0x8e412883308aef 0x20ec198458d8506 0x8e22cbc283040e 0x3cc24145dd80a6) (w 0x5b41eb40f38992 0x1936201893e8c33 0x1a1e21082d30871 0xcb419782db0dd1)) (q (w 0x5b4017893a8d23 0x23dc2b846398c72 0xbc34d86fd881a 0x1c161de84c88e07) (w 0x23a238fc2070189 0x233422d473988e6 0x1a6c20685710db6 0x19b439c86a3005e))))) (q (q (q (q (w 0x1c0e34f867b0e06 0xdc14c801b0009 0xad43fa81d103ae 0x13cc04e81fb0572) (w 0x15c435d857d0952 0xbc34d8703081a 0x6c24147398b7e 0xad43fa80370532)) (q (w 0x27442184c90572 0x15f425484f3070a 0x16fc20685710d76 0x5ac381802f0d36) (w 0x7ca1c2c73902ca 0x193239cc1d502d6 0x1b6c35786a303da 0x4cc098840d0ae2))) (q (q (w 0xe1433687030cf6 0x1a6c445802f0d36 0x21042284131805e 0x10442be84f305da) (w 0xbc34d838f072a 0xbe2099c67b0d3e 0x4c217cc037006a 0x22c2284385926e)) (q (w 0xe3c1ca81f5038a 0x15ec37b857d09e6 0x1a7c017869b0822 0x131425941338266) (w 0x1ec40eb8004871f 0x27400d82f903ea 0x12a427284f30132 0x10442b886bb0afa)))) (q (q (q (w 0xbc34d81330b7e 0x11a408b464d8cda 0x3bc02181b303a2 0x61c0bc81a7013a) (w 0x139425484d90c9a 0x16fc09684110afa 0xbc34d81330c72 0x45c161867a822f)) (q (w 0x4b61c780fc822f 0x6ce08b81f10261 0x119a0f8c385022d 0x7c4336840308fa) (w 0xe441ca81b30d46 0xc94219813105f6 0x45e0178133022e 0x45a098c0ef0351))) (q (q (w 0xd82099c67b059a 0x99c39041b387b2 0x99e18388f483e3 0x15c427286bb0bee) (w 0x1a6c09984110afa 0xb1c08b402f805e 0xf5a017c02f0cda 0x3442664117827e)) (q (w 0xe9c21d41338a12 0xd86211843a827f 0xe1620784050af9 0xe3e479835d0351) (w 0x4fa1c8c16f07ad 0x72c1b0413f83aa 0x10160b68744872b 0x11a600d8021021d)))))) (q (q (q (q (q (w 0x85410c85090671 0x5a40b184c88673 0x17de1ee84388b7f 0x18322b6c16d0ad9) (w 0x3aa31cc401078a 0xbc09a464d875a 0x19b601787cc826b 0x79233dc02f0ee9)) (q (w 0xbc00641e5805e 0x4e0178012801b 0x6ea00bc02f002d 0xbc48c41bb805e) (w 0xbe01787c28d37 0xf3c1e0816307ad 0x1a8e006855a8d3f 0x1c0e32a8793087d))) (q (q (w 0x1ef21a6c3990699 0x1b14381473d81e2 0x1c0e1cc84090ae6 0x99613482650461) (w 0x1a8a3a1c2890e39 0x672351c0170026 0x14423a2c0cb018e 0x181a3b0c00d002e)) (q (w 0x6323b4c3eb02fe 0xdec468418d87ba 0x71c0e684cc8edf 0x7360eb85cc838f) (w 0x1c220c6c18d0879 0x172c38447759082 0x1e4e0e585d08f13 0x194a3b7c0e50edd)))) (q (q (q (w 0x4c00c4797915e 0x114a3d0c00d002e 0x7942274147828e 0x1ef60b281f28f6f) (w 0x1cfa3b0c0130ec1 0xc5c2f747c382ca 0x1f9e1de84588f9b 0x1b3639683d90d99)) (q (w 0x8c2396c3bd07a1 0x17fc1b9483b849e 0xdba42ec37d0bff 0x17e20e1c3730386) (w 0x8c32b486d860e 0xc5c2fc48878036 0x1bae23886ea91a3 0x2242474c921023d))) (q (q (w 0x3843ef48f586fa 0x246607e81a881c3 0x6fa1b4c3690abd 0xec248fc37d078a) (w 0x864389492384b2 0x15a62798568924b 0x46243dc25d10f5 0x248a497c10102e2)) (q (w 0xf7422c49238296 0x24de27286db034a 0x24e61fd84710e6d 0x6840bf80df0269) (w 0x24fe336893b8336 0x16124a3c2f90139 0x87e1818281043e 0x2172494c39f1251))))) (q (q (q (q (w 0x15a40fc49499002 0x1440b788648ad3 0x25360b281f89297 0x218404e494f8e42) (w 0xf0c200860c90c3 0xc6418e856e8c1b 0x25460bf81348633 0x13942a7892b0349)) (q (w 0x148e3d785230a3e 0x22d61fd88b50766 0xdc2396c1650e59 0x1b540c7492b8766) (w 0x254e10d8916831f 0x203245ec1791179 0x81444c480d89aa 0x5bc2254899879e))) (q (q (w 0xdfc20d444b80a2 0x21761fe885c92ab 0x692495c2131255 0x125c0f947178e2e) (w 0x140628083ce892f 0x4d24abc56507ad 0x255a0b9c17302e2 0x123443c4957872e)) (q (w 0x25661408836891b 0x19361a9864d06ad 0x4d401783c506dd 0xbf4195495b8802) (w 0x257600380ea8657 0x1caa495c0ef1255 0xbc4384472b8432 0x257e18385e685e3)))) (q (q (q (w 0x71a4b0c4c30e45 0x1dcc44649638912 0xecc44d86468ee7 0xeb40a387de92cb) (w 0x1ace3598618828f 0x127a4b3c165038d 0xedc2ae496991ee 0x25ae0b687e88abb)) (q (w 0x24fa476c29711d9 0x21bc49d47458e8a 0x24a61c389289277 0x157205fc387017d) (w 0x3e4394455d8712 0x94e41682528e53 0x204203fc1e700fd 0x11441fb82ad06a2))) (q (q (w 0x68417b819b07e2 0x522408c1e7011e 0xe2c19c414987d2 0xd8e43183628673) (w 0xf021c5c751093d 0x57c486417582ea 0xde41e181be87d3 0xbec48747518676)) (q (w 0x24362b284e0905b 0x1afc35d84a3128d 0x25b627484ed127f 0x25be0b58165099d) (w 0x12da4b8c1e51275 0x135c0c8497382a6 0x1a2416586748323 0x18ec165863089af))))))) (q (q (q (q (q (q (w 0x8d6109823492eb 0x1d8617582f30ec1 0xcbc356c6ad0131 0x30c2d34977860e) (w 0x7d44b381f88187 0xeac106835892cf 0x25ee14283ce92f3 0x25f619d80e70b1d)) (q (w 0x25fe0e481d30999 0x115c11d839b12f5 0xa5c40d850c88af 0x9ac4bdc2b50c26) (w 0x24f24c0c6bb060a 0x23cc20683b31262 0x4c635f81310db6 0x13fc308892b0dfd))) (q (q (w 0x86c128823289ff 0x12d414180fd0662 0xbf418184c90e42 0x3f400082f90c26) (w 0x13fa119c4c9096a 0x12d618286bb0db6 0x20f40bd81370465 0x140c35d81a50352)) (q (w 0x20bc2548539094a 0x7e404c849f0d7e 0x191404c84a709e2 0x1b0c327864b0596) (w 0x8ce3fa835b0212 0x1b0c315816d0fd5 0x22bc2e042338466 0x30a27fc2330b62)))) (q (q (q (w 0x23e2061c1c5039e 0x161c36b84e30f16 0x16c42db858782f2 0x184611984ff0596) (w 0x16c40bc80c30f35 0x18442e284710852 0x1fc2119c23309fe 0xdcc1b782790026)) (q (w 0x10ac156802f041a 0xcec1f383ef085a 0x62c08743e786f6 0x12fe25f810e8317) (w 0x934009801703f9 0x254a27fc20f041a 0x8e611c8237040e 0x1846023821b0d69))) (q (q (w 0x17e2309c4f70415 0x166c271878b08c2 0x1e6e45786d709ca 0x2fc0118021068d) (w 0xf840bd84b70c8e 0x1ec43f3830f06f6 0x9ac10d81a50352 0x14fc36d86d10262)) (q (w 0x15cc2b8893d09ca 0x23341ad84090afa 0x3b431540218212 0x8cc3cd864f0042) (w 0x8e18288f68043 0x62a1a3c3050f1d 0x1294253848109e2 0x17ba3c7c16d013a))))) (q (q (q (q (w 0x13943c5859b08c2 0x8416586d709c6 0x221c00244618b0e 0x161415a821b0532) (w 0x14c43b5852d0d76 0x1e6e1828289065e 0x192c4c089650dfd 0x1bfe36d86bb060a)) (q (w 0x1e6e165879b0c89 0x14bc296853f0dfd 0x1d41828289065e 0x8416586450f36) (w 0x16aa010c4610466 0x6dc0b58165008e 0x7140f481fb013a 0x113c0a584f30952))) (q (q (w 0x238c17684730afa 0x176c2ea840d0852 0x1a9a0a5c5df0bc6 0x71438541b7915e) (w 0xb440db82f103d3 0x1dc01082af0296 0x52e119807300f2 0xb420dbc8af0cf9)) (q (w 0x118619282f1855e 0x14c3c7414b8296 0x240401b89588dff 0x23b446f809d065e) (w 0x1a8442d85fd0d72 0x21042274037855e 0x13cc261818a8d73 0x1e2c37b80368317)))) (q (q (q (w 0x138c0d24037894e 0x10cc3408179006e 0x52c16580790042 0x160429c40378466) (w 0x171c1838289065e 0xc8a2c0c5d502f2 0x113a11ec23d0482 0x11c42c082f703d2)) (q (w 0x1dc16580370852 0x1e2201bc14b0466 0x193c010865305da 0x1bf4327414b806e) (w 0x17a40a58645060e 0x10a435c414b806e 0x95a120c4f308e2 0x8e4286822d0736))) (q (q (w 0x2dc32380a9014a 0x1c403a87510906 0xbac17985cf0d46 0x1dac12082d905ee) (w 0x14e42978531095a 0x1614197821b042a 0xc1c329864b0512 0xb2c32280210bd2)) (q (w 0x8601b82330296 0x29618782970569 0x1c12054c8af0b61 0xa141eb83d50746) (w 0x2a20a5c50d0b7e 0x2a601085c10042 0x1712119c2990569 0x16c416585b70b0e)))))) (q (q (q (q (q (w 0x1c8211cc0a90042 0x8f4303424185c2 0x10a406186f884af 0x16dc14485b10ece) (w 0x2a411c84710596 0x2a616680218042 0x1c42061c22909a5 0x8e60bc822980ee)) (q (w 0x127c39886bb031d 0x6920c7c0990942 0x99a187c1790f46 0xfe2133c6bf0d76) (w 0x3341268323853a 0x1ac46243a38196 0x4a4095406b82fa 0xf343f984d28257))) (q (q (w 0x5e447f43cd82f2 0x134e30f868c87ab 0x8da2c0c219061d 0x73c11445bf8eca) (w 0xf7c1b141cf82f2 0x22d2114c7ad034e 0x124c11482fb07c6 0x8a21b1c21901ea)) (q (w 0x1642114c52107c6 0x3d44074493847a 0xbac179853a8a43 0x187e0bd85aa8b9f) (w 0x8a2323c0f50451 0x245a351c0f50432 0x1ebc3118217052e 0xf0c41688f68d73)))) (q (q (q (w 0xd8c04e8677093e 0x1e8a1b1c63100a6 0x5dc3b481a505f6 0x19dc19e821907f2) (w 0x19140d788f50542 0xfec1b18429039e 0xd8e2e782f70baa 0x262126c24d0401)) (q (w 0xc7430645cf92d2 0x6941f187ae8c1b 0x1aec10988128e0b 0x3bc24f83710d7e) (w 0x2142360c6c1013a 0x25fc0fa47118a12 0xa0c17083308ecb 0x1d940b081f88ed3))) (q (q (w 0x7141cb80c28f1f 0x10a4069844f0db2 0x1b4c226874e8187 0x99c29688de889b) (w 0x1b66133852c8da7 0x179a3a7c075106d 0x10a422782d911be 0x113c20e845a8f37)) (q (w 0x15ec37b832d05b2 0x1e8e20885710db6 0xd9e1ff83db06cd 0x222a1ffc86f0c09) (w 0x71446787e792be 0x1bdc3cd863e8fe7 0x1fcc07684110af6 0x1e6c18287a28f37))))) (q (q (q (q (w 0x224156479b8fe6 0x1fce07686308f47 0x99c2f3479b8f36 0x20b626882e8901f) (w 0x15942bd86f70ad9 0xa24214840d0af2 0xc943cd840708f6 0xa04197456d8fce)) (q (w 0x8c4027820a8f37 0x15523e2c2890f8a 0x86434f83c10246 0x132c27b85590f8a) (w 0xa2446e8389098e 0xf060d689708247 0x25fa265c2670bf9 0x13de28481f5129a))) (q (q (w 0xf022aac21512f5 0xf062f485e50112 0x171c3b485090ec9 0xf040d68811029a) (w 0x82a1e0c5e90bea 0x82e11b8231003e 0x15ec27986f70781 0x15b445784110afa)) (q (w 0x222c18382fd0606 0x15663b484f68783 0x15b61e782551059 0x1a7e03c80730915) (w 0xcc23e2c289102d 0x15942bd86f70ada 0x101c230456d8af2 0xac41af43c18782)))) (q (q (q (w 0x842dd435f87be 0x5fc15283f888c3 0x10a4200895b03c2 0x205e244897e854b) (w 0x864428c93d0819 0x221e10c893c90df 0x17ca366c3b50d99 0xdd44bf48c58d62)) (q (w 0x1c6638c85c4919f 0x1b4246ec6b10b51 0x24429b46d1862e 0x13941c7893c91bf) (w 0xe3e2b886db0afa 0x238e04c83750ec9 0x16a21c7c38f0821 0x1b6c36648f9859a))) (q (q (w 0x1e242e246cd8e82 0x101c178478985da 0x1c1635d870485e3 0x21bc33b82ed0ee9) (w 0x10242be84f30782 0x21bc462886f0d2e 0x23164a388e28eeb 0x19123f9c3c10fe5)) (q (w 0xae247fc3c1115e 0x5dc3c345558aaa 0x15f427281a50ba2 0x1e1e04481ad0816) (w 0x2743e182f911c5 0x1fcc33c87870b6e 0x15f425484e509e6 0x23fc20585710d76)))))))) (q (q (q (q (q (q (q (w 0x6b417847878782 0x23fc3c385d51022 0x1dd2178c3c10fe6 0xf0617880a98152) (w 0x16ba3c3c2cd05e1 0x10442be84f30f4a 0xb2247fc7870fe7 0x68431f80cf02da)) (q (w 0xbb40fa81c50e12 0x10442be84c309e6 0x1dd40da88ff0262 0x1e1c20885710782) (w 0xe0e203838305e2 0x1fe61ba87f90911 0xe0c3f9806f0cc1 0xe0e3c384110afa))) (q (q (w 0x198617887870f11 0x65608d8195023d 0x198435888f905e1 0x1a8446285e28cc3) (w 0x1f0c47180048d63 0x26417c804d0f62 0x172c38486a1013a 0xf040c382f105da)) (q (w 0x15f425484e509e6 0x198420885710d76 0x7cc0b584c48e13 0x45407e81c50966) (w 0x5dc0bd838902a6 0x6a40d288f30072 0xd6c384813110a2 0xe0c08483c10eea)))) (q (q (q (w 0x1b6c2be84e509e6 0x1fd207ec4110ae2 0x198407e811580de 0xfdc45c845081fb) (w 0xd440cf438387e2 0xe0c0cd435188a2 0x101c0da85cb104a 0xbc405482cd05da)) (q (w 0x45447f40a981fa 0x55c08d40a98152 0x4d440086cb0707 0x23742e24661805e) (w 0x12a435d86b08d97 0x15f42b884f309ca 0x4c43ae46b18812 0x79c0e286cb0d62))) (q (q (w 0x1ac60f2814d06f6 0x6040bf866103f9 0x1ac41a843eb87d6 0xb3417682af07ce) (w 0xfac1788355054a 0x3841e080e50ede 0xcec054837b12fa 0x24621a8c77501fa)) (q (w 0x74c0e484c50966 0x13942b2872d0ba2 0x169c208857d0af2 0x61c08485bd0e32) (w 0x1bc1ad87f50062 0xd44041808f03fa 0x1dbc070897d054a 0xcec0728355072e))))) (q (q (q (q (w 0x2a41e082cd06f6 0xa963ba80fd05e2 0x10a4200860d0745 0x10442b881310c52) (w 0x3944bc837b054a 0xbc405483c10676 0x1fa2054c77501fa 0x1cac32940fd82be)) (q (w 0x136421483cc8263 0x148439585530d4e 0x1a2431d86930c9e 0xb3c152c0a90cfa) (w 0xd464b0855285e3 0x1a4c327852101ea 0x18fa1d1c6890c76 0x18c431a877906ce))) (q (q (w 0xd4429043c1855e 0x1c8a1a8c0f50d1a 0xd443958675125a 0x161c34b435181ea) (w 0xd461a88677079b 0xd4432481310c89 0xbc41d184710782 0x1acc45041318152)) (q (w 0x1924351862a85e3 0x6c41c0873486a3 0x1602098c131054a 0x6c615786350ef2) (w 0xf3407a83d509a5 0x1a8c31841b18362 0x4c40d8c1b10cee 0xe8c23881b08263)))) (q (q (q (w 0x4c61a880a90262 0x43a0d8c6ff0fb5 0x1702152c9250a92 0x2a416683518596) (w 0xc944ba43818262 0x30c38986a68747 0x12e4398853f0e82 0x34c0b6810f0976)) (q (w 0x86417680a90d12 0x2a41d182cb00a6 0x34c02982a48187 0x1a2431d86a702da) (w 0xe04061847708e6 0x1a4a061c1310152 0x4c405480c30596 0x30c165864e8187))) (q (q (w 0x1222061c0a90262 0x13cc272878f108e 0x217c2a9804f0092 0x8640b680f50a42) (w 0x177c31d86890d32 0x692024c1490152 0x34e1f1835f10c6 0xbec48788b50766)) (q (w 0xf04087c2890b0a 0x12432382190c62 0x1862024c2190186 0x157c08582310682) (w 0x15443a084c30a0a 0x86407a85210aa6 0x1a2431d828902da 0xf02098c0a90cfa)))))) (q (q (q (q (q (w 0x12409884710c8e 0x13c427b40498432 0xbf425382070263 0x21a404e88610606) (w 0x17642dd80530512 0x1a4c0618149059e 0x1a0c33b868f0152 0x1a5a061c0490c6a)) (q (w 0x18d406184710666 0x2a402486930cee 0x13a424f88e28093 0x18ec35186928187) (w 0x12602482cb0152 0x30604e84a90181 0x17e4152c6d91125 0x19f41a0c2890152))) (q (q (w 0x1df432b435f8152 0x1a341c0c28902da 0xf062b285030902 0x159428184810701) (w 0x9a417e81228703 0xa243e38381065e 0x140c2b285390b1a 0x10cc04e84a50952)) (q (w 0x1d9c397412380a6 0x48e091828902da 0xb643ce880f0a59 0x113c0f08256879b) (w 0x10a41e682578b22 0xff415781230c7e 0x10a412b41238042 0x124091835e84af)))) (q (q (q (w 0x1a041b182568247 0xabc01081230b6e 0xb3c024835f07fa 0xb3c010412386be) (w 0xcbc011852c84af 0xd8e18282890047 0x14c43241238246 0xf36318816d0b6e)) (q (w 0x48e1af8123059e 0xe4a1eac2cf06bd 0xf541e6439380a6 0xccc1e087be879b) (w 0xf5620b88108783 0x3061e080c10c7d 0xcce2d783330b89 0xa2431f87790045))) (q (q (w 0xabc19980c100a6 0x48c1e682cf08e2 0x306165802386be 0x5b428c4123836a) (w 0x1704091802d038a 0x8c17680490042 0xb3406080a90c76 0xc5c226402d8046)) (q (w 0x13a436885f88093 0x5b423986a703f2 0x2a4060863b005a 0x15d420540238046) (w 0x30607880f2805b 0x1572079c2e30ea9 0x153c450876d01aa 0xadc28d851f0a7e))))) (q (q (q (q (w 0x10ec1b083db0842 0x14f41d282190732 0x3e440640d58b06 0x32c06683f88247) (w 0x24e0038092836b 0x117218bc053109d 0x23c2199c3090776 0x2621afc3c3044a)) (q (w 0x8a21b0c09d0036 0xd12110c0fb0442 0xd8424540d781ae 0xf0635f84a30f62) (w 0x6a21e6c4e909da 0xcc01a80b90956 0xd8404e80050067 0x99c2e7849f00d6))) (q (q (w 0x10a423d40b9860e 0x8ea1f3c45308a2 0xd42d543eb85b6 0x6a41b0809d02f6) (w 0x1ec425487c3034a 0xd6206857d09ca 0xea2226c6e71055 0xd5a1d4c4cf0aae)) (q (w 0x8643c044ab86f2 0x12e62ae83ce8967 0x1eba06ac33701a9 0x127c39886bb0dc2) (w 0x12ee03b80990942 0x18ba137c1d104dd 0x3341b944c5808a 0xed429544d38192)))) (q (q (q (w 0x334064880a8a3f 0x188416785ac8a43 0x15460b685108a93 0x14422abc29b0369) (w 0x442ff45758f4a 0x20ea2c0c0cd0192 0x10a42ab45ab84a2 0x17fe18685e48aaf)) (q (w 0x67a2abc4030aad 0x152406380cb0b96 0x2841ff460d8c0a 0x16b42a4860d0b96) (w 0xffa050c549115e 0xd21ffc1c503a2 0x15a4489454982d6 0x5b424887c68b5b))) (q (q (w 0x10dc40e87208923 0x174430d879305be 0x5ac2bc856505a6 0x15f427981f902ca) (w 0x1fb40cf460d8822 0x32c28481c70c0a 0x714050861b018e 0x14262ab8628838f)) (q (w 0x147c314462b8612 0x84c2ab83b30a42 0x71c17085ab0ada 0x189405485270c56) (w 0x14140fc81650c1a 0x15ec16984f30952 0x104444587430afa 0x4400580150ba2))))))) (q (q (q (q (q (q (w 0x16b20e3c2890c36 0xc1c2f2451f8aa2 0x148428485268a43 0x17fc008800b002a) (w 0x84c24885108a13 0x541b7837706fa 0x33406480110016 0xdf428f40c98142)) (q (w 0x336008800b002a 0x18a421482bb0369 0x33422e858109a6 0xaee1fe80c90766) (w 0xa5435585570a4d 0x18a41fd8429036a 0x1b6c15d852b111a 0x1424197852d0d76))) (q (q (w 0xa24008800b002a 0x15d20dac1c70c42 0x440058015035e 0xaec1ff81f48577) (w 0x14e427988b70c0a 0x6d431281c70c42 0x32c438819c8577 0x18921ffc0c70022)) (q (w 0x144222ec1b51186 0xb140d7860b0d46 0xb8c22e860507fe 0x6d431282bb0f3a) (w 0x188400880150016 0xb142c041b5838e 0xff406483b3019a 0x71c31081b50c2e)))) (q (q (q (w 0x33616d88768193 0x183a0dac57f0ab5 0x197a064c0c90596 0x5400580c90ba2) (w 0x1fd432f41c78022 0x4400a800b0192 0x71406380cb108a 0x156a050c0a1038e)) (q (w 0x32432f80a1115e 0x2e00880150016 0x20fa008c79f0e41 0x22c00581fd022a) (w 0x14ec208857b0dee 0x92c11f82450586 0xb142b740158016 0x9141638537002a))) (q (q (w 0x56005824b047e 0x187a045c22b0685 0xd843d881a5008e 0x28625184df013a) (w 0x13cc063c54903f1 0x56c1e540c98afa 0x1e0a065c37306da 0x21c415641158ace)) (q (w 0x1c340e3c2d905c6 0x117c28a853b02ee 0x224407787350eae 0xff41be836d0196) (w 0x7fc0fe820310ba 0x91400a81af0402 0xaee005824b047e 0x53c1ffc0a10a61))))) (q (q (q (q (w 0x8a43ce81f70f9e 0x14ec1cc81c70512 0x19ec3ab85370a26 0x8040fe8203059e) (w 0x14ac10c850f035e 0x91400a88530576 0x1454005824b047e 0x1aec3a086b888bb)) (q (w 0x1244296879c8923 0x31410482070442 0x8641cc83370512 0xb2c29d41c7838e) (w 0xdfc28981c709a7 0x214c15d852b08ba 0x92c11f8245002a 0x2c0fe82010a1e))) (q (q (w 0xdfc33d41c78a2a 0x145c37884d288bb 0x214c15d852b038e 0x92c11f8245002a) (w 0xbec1e441c78016 0x145c259842908e2 0xb2c29d84df8de2 0x214c15d852b038e)) (q (w 0x92c11f8245002a 0xe0425241c78016 0x21e41bc8513013a 0x144402981ff0406) (w 0x14ec1678537038e 0x92c11f82450596 0x14aa15dc3fd0016 0x5442982bb0d46)))) (q (q (q (w 0x2c125823f048a 0x17aa0e3c1c70a22 0x62421d42bb860e 0x14fc36283e51142) (w 0xe6420f89250a96 0x8443e54189866e 0x138429f86c50aca 0xecc0d387ad09ba)) (q (w 0xdf4077836d02f2 0x5442981ff10ba 0x71c2ad824b048a 0x10cc22e85130732) (w 0x80c00581fd047e 0x14ac4a280d48423 0x5442983fb0422 0x1174289824b048a))) (q (q (w 0x2c0fe823f0866 0x71c2ad81d10406 0x14ac1fe821081ab 0x144c06a85170312) (w 0x7f4101843308ba 0x8fc122801510a6 0x71c2ad800b0496 0x156c45e82b681ab)) (q (w 0x145412b852b0432 0x5442981c701aa 0x2c125823f048a 0x120c023874881ab) (w 0x82410382991236 0xe6425983df018a 0x1f420c4c2890432 0x122c156804705b2)))))) (q (q (q (q (q (w 0x87c0c4823b00de 0x81c10482cf0a6e 0xa641ef850f018a 0x214c10c8399052e) (w 0xb2c29d8289002a 0x1454101845d0a26 0x9140fe820101aa 0x316005824b047e)) (q (w 0xa240d3890d079d 0xdb41d982cb0a76 0xff442e837d01de 0x144c1cc80c50a56) (w 0x7f4101851508ba 0x8fc122801503fe 0x3541f1800b0496 0x95c26f852a818b))) (q (q (w 0x5442981c7018a 0x2c125823f048a 0x8fc122824b09a6 0x15fc28a40c58016) (w 0x32c1bc85130046 0x145c378852b07fa 0x71c2ad81ff0406 0x5442980c50a22)) (q (w 0x8fc12282cb0a76 0x6d206ac00b0496 0x6260628511038e 0x86416781b10a6d) (w 0x1e0c33d83790a56 0x7f410184330312 0x5442982cb0a76 0x71c2ad80c50a22)))) (q (q (q (w 0x2c1258245047e 0x19341bc82488313 0x1454011842908e2 0x31416580d50312) (w 0x214c0fe8203038e 0x92c11f8245002a 0x5416840c58016 0xf743a940d5818a)) (q (w 0x640ec80770b66 0x1c9a00cc2d905de 0xf7406787a9022a 0x1bc0e885b30326) (w 0x7f41018019055a 0x1b142be84d90402 0x2a428a84090ae6 0x8fc122801510a6))) (q (q (w 0x31432f800b0496 0x21c200cc0d50a6e 0x1ea416c82ad03ae 0x15cc3628201090a) (w 0x214c05485150812 0x92c11f8245002a 0x1dbc28980c50cbe 0x14ac466800b03fa)) (q (w 0x221c28880c50cbe 0x214c20480190ab6 0x92c11f8245002a 0x66062865f0016) (w 0x14c06288330cbd 0x14ea00cc5370032 0x45616d80d5859a 0x14ec0c4c2890655))))) (q (q (q (q (w 0x15ec37b8115059a 0x214c05485150812 0x92c11f8245002a 0x64062865f0016) (w 0x58c463810a822b 0xdec0dc85111252 0xac419c852b0ad6 0x13e4067820b0432)) (q (w 0xc0c48d867b06b2 0xca43c18397073e 0x80c242843d0872 0x130c2b881fd0a1e) (w 0x14142b986c50afa 0x15e42b2857b0dee 0x214c05485150812 0x92c11f8245002a))) (q (q (w 0x454062865f0016 0x214156410b8512 0x42c16c82e30f42 0x2a428a820103fa) (w 0x8fc122801510a6 0x31432f800b0496 0x8fc12280d50032 0x21600c800b0496)) (q (w 0x14ec14482bb0651 0x10242bd86f7059a 0x214c062865f0032 0x92c11f8245002a) (w 0x8043bd80d58016 0x156c465800b03fa 0x35416c84350f46 0x136400c808507ba)))) (q (q (q (w 0x2a428a84090afa 0x5442980c50cbe 0x7f4122823f0402 0xada00ac00b0496) (w 0x10bc191401987b6 0x1f40438526810b 0x1ec436b800480fb 0x1364362818c810f)) (q (w 0x1c7a062c5390a5e 0x11040cd40d58736 0x824248410b87e2 0x21242a28349040e) (w 0x127c33983370d42 0x171434680990442 0x16fa08ac2c50ce6 0x12420b1c2190512))) (q (q (w 0x35610c833701aa 0x1e7410388fb1059 0x14b429e85590462 0xbf406a84e909fa) (w 0x6c14484b3043e 0x1a8408a822102c6 0xcdc16586810b8a 0xb1433982190d1a)) (w 0x1ab 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1918587496001439842308),(5,163),(6,119860593524869),(8,93695662135244239982149676),(9,119860593524871),(10,9798992004),(11,119860593524883),(12,188024743452742),(16,1139537711398584407),(17,139103523110999),(19,8560118009301034123397),(21,68916889231285583149793437),(22,3121273),(23,1040433780048076967),(25,51679126953991),(26,66527567380505),(27,76473081297118850762317849),(32,9076870068535266394247),(34,8412530502476195242009),(36,8523538463),(53,51679127052307),(54,12081062043),(62,7896021699202881994838),(63,1139511872942481555),(66,1148553160078090418),(67,1396131279056977924),(69,13134568224772871299143),(73,83573018345605),(79,66522131365896),(80,1896073720326619161),(82,188025011920983),(84,16979533911),(87,175928101806101),(90,66498484090639526938181777),(92,3579060192056617173017),(95,4021845121114304888878),(96,32038674240281149647765508),(97,15200594523587885604870),(98,13023964316573926596644),(99,175929981485081),(100,207266062876697),(101,76775866388575340004491462),(102,1711436585126076507),(105,495452590235639891),(106,76775977050981946331291684),(107,13134568224772871004165),(108,572025879065829446),(109,10773132750418941878276),(110,10773348927599102173188),(112,9335097462319832473769),(117,810742502202318980),(118,991273),(121,563005485268566045),(126,97310805794836),(130,9187550532977523703905),(131,126455515504774),(133,9482766002593493065876),(135,77078356174386845494992966),(139,1657368647431487533),(145,4686022494356817879087),(147,1806001728584532012),(149,1564845),(150,262474118076930293647676858374),(152,15790890358139135819805),(153,2150185509078721687464053985058853),(154,102266259734690),(158,881501563282706316697627066372),(159,1711436586065633325),(160,126034501461787381667758092),(163,77380587552798587014054061),(164,140754468380829),(165,980559736975376149370164953129),(172,6510313532),(185,837766848812695697),(186,311994441502579288907440308268),(194,102266662445202),(196,1585320401323122775),(197,15975119085003753037832),(199,3468379732013882744852),(200,238718270457454612),(202,70124671222156655263531144),(213,3579060207451055112223),(217,1612356293946564646),(219,136354475016245),(221,77380587633858430155210914),(223,9408961004756541432034),(225,76775866388575340004229286),(230,756690507694317608),(231,3557007385),(238,307041168527758110209454997532),(242,1139514621721690274),(244,1548341),(245,1135011021691650204),(247,2080959),(248,274854728576352975323606138924),(251,8389361709),(254,887298196832829572),(267,196819494387791),(272,6912925703),(273,812187196989031197201966596121),(276,56630687875110),(279,13134568224771730079753),(281,188022797295635),(282,180333263233032),(284,32988905840665),(285,1837526928123871308),(286,123160269340877),(288,2150175606465544499997794957099037),(289,27649646686),(290,932334193106534532),(291,21542150152),(294,65894242622850078675615876),(297,881443836964103230413219414052),(299,1139547610426015831),(302,1148557009912176828),(306,180326282944580),(307,227055661408287),(309,227057674674255),(310,13209454080476299665487),(311,563016477431971876),(312,1603350193733673028),(315,216195324652494868),(327,193520556818449),(338,53332153073695),(345,113949375732655659655233606),(352,1108007568553853078),(356,1333091880732491801),(363,9335052421375286984858),(376,3984960646213588557860),(380,1540401502701559815),(391,51682885550133),(395,23689764889),(396,9408956494009484279928),(409,210015244525647),(414,15436906723),(416,139104864706647),(419,1855552871975321687),(422,1603350193599184932),(424,123705259655192),(431,9408884439714182652111),(432,18790686725),(433,8523620439),(435,69825901346903),(436,1661888742552166470),(437,139654687866976),(440,1071984270166769830),(442,1823973793681547270),(449,72241877799447149084442760),(450,8120508441),(453,18858000422),(455,69827109380183),(456,202317387923473),(457,335897),(458,208915598770235),(465,123706333397032),(466,1603350193599430733),(468,307042076882518952194490089516),(471,130307430326444),(472,138554371571884),(480,1896242519721844742),(484,77380661420850670529659086),(485,139654017433774),(486,224871670030342),(490,1157564209166721181),(499,9335169523762027266236),(500,6789163017631221293095),(501,123315045764145496264917068),(511,1589828945665425433),(514,24696938537),(521,1265571975343562822),(547,636377653311096785366513262761),(549,32987026718737),(550,1396185711593791535),(555,8276169015705756936495347660415054),(559,9482775003198496850098),(560,9334863232799689334808),(564,1333091880732368901),(566,32988570263560),(570,8389042212),(575,213856219611140),(576,3481897),(577,218254266122244),(578,1711436586065633372),(579,1751958533056086060),(580,222652312633348),(581,224851335888900),(582,609138741206458775317888958598),(583,13023964316573926596628),(585,633901773896604306773737439446),(586,8389402653),(587,59378997100592),(588,436899743067701256),(589,3481873),(593,3449113),(595,3514649),(596,3547417),(597,9187519006130528878756),(598,3547423),(601,56631359160407),(602,15238055566999756218455),(603,30829305680793252013326340),(604,911156513711604124449669333036),(605,463918593931976729),(606,3449129),(607,216195324518277128),(608,69827377741911),(609,3547433),(610,68916667739741308687400985),(611,1751958535203831884),(612,1783483730447679532),(613,1860126292537253975),(614,1819512527466643500),(615,1842030525603495980),(616,1571814550109012044),(618,197370861011054),(619,125352379449440),(621,1121523316177813670),(626,3547447),(627,1585336894333083677),(633,3547457),(634,4686035998008270037021),(635,11806393638217872670749),(637,3318087),(639,125908712800453),(640,180877045629008),(641,3481929),(642,3514697),(643,12987070831177568575568),(645,3318109),(646,1783483732595425356),(651,1143994578694602878),(652,32988570394649),(654,846777897163571353),(657,60480052453458),(658,307041169708493862060008505372),(666,23689920560),(671,3416421),(672,3449189),(673,3481957),(676,66527567421465),(678,3449191),(679,3481959),(682,107607015996085506029576196),(684,106397278519729434342834205),(686,4095641104608263618604),(690,3481969),(692,3022896),(699,1333121018059104264),(704,1108013067185864867),(706,436900846740570182),(707,69825498636341),(710,1585447395251560456),(711,1044961022799282309),(712,9445872513899271258316),(715,13135667103081949831245),(725,180326148710470),(726,7382769712),(735,43985162936328),(740,193528878342224),(741,1548409),(743,51682885181460),(744,991292),(750,1477224662806372377),(763,1711436585126035507),(769,9224493560170953719986),(771,9445881522749001416890),(772,1837528577726980174),(776,51682885181447),(777,1747451636101980164),(778,8560329680133324923046),(780,202317387923497),(782,120960373129285),(785,188023401275411),(787,75264081708555524902273188),(790,210015244501051),(796,9408979015306290380975),(800,170428396429350),(810,15385147566807594008612),(811,180326417072136),(812,1477234008655208473),(813,68725986926652),(814,436899746759081992),(815,1116972980930379896),(817,210015244525659),(822,851279847053607069),(835,1711436585126060123),(840,15054128499942419603550),(845,71939646596761015184359593),(847,1842001386330562566),(849,6912925737),(854,23689633812),(855,210015244755038),(858,423386198426460168),(859,3800466176179530096665),(861,3383639),(862,1612459098283761702),(863,3383607),(864,8781695141198728208392),(865,3556974612),(866,3416445),(867,4612172460519632535612),(868,37783433354953239219109968),(870,227057674805335),(871,391858252255797268),(873,53332488675359),(874,188022797295667),(875,2539573),(877,3383679),(878,4686035995259021262879),(879,4686036004056188289104),(881,1148557009912430812),(882,1612349146651205702),(884,1837526928593731665),(885,1148557009912299708),(886,141304157438079),(887,572024229395677276),(888,69825901371479),(889,463926293265309734),(890,436900847076171858),(891,3514721),(892,53332622835772),(893,2539699),(894,8120942679),(896,1612349146651205673),(897,55617266090229097342738524),(898,227069955727447),(899,69826371108912),(901,491573),(903,495449291499372592),(904,32039854985043497118474281),(906,210563859578960),(907,409648),(909,196270073970736),(910,66526963794000),(912,32039854985043497118449708),(914,103366442524819),(916,1612459097813557295),(920,3416373),(921,1134975282328625239),(923,9445854497302006636713),(924,21475860525),(925,1585320401323122719),(926,544961946345349156),(927,991280),(928,3383655),(929,8120967260),(930,6789217066326523355284),(931,140204712927420),(933,70126220762169645747732615),(934,9445872513899069612189),(935,20605184100368234123130373145616359430),(936,1148554809681158351),(940,21475328041),(941,21476286524),(942,3375164),(943,68727664902204),(944,1139532215585407016),(945,188022327394355),(946,1819630178432040989),(948,193520556679197),(949,3449161),(952,9445881522749001547998),(953,170982581788766),(955,77682818845547915690410132),(957,115461875466333),(959,4612235510914415722556),(962,114861087508179586625536036),(965,3514711),(966,2810167),(968,1711437685778645084),(969,8389599291),(970,23623114846),(971,139650057355385),(972,1387177408264028180),(973,193520556818511),(974,23623114844),(979,544961945942654984),(980,1711436586065633340),(981,436899746759016496),(982,391858252256002086),(984,2539539),(985,139654687866966),(986,138555176222816),(987,77380587633858429484122274),(988,1153060608667295932),(989,8560320698774472663204),(990,21475328047),(992,216195324652494856),(993,991279),(994,24696938593),(996,20804755494),(998,1008876141962584151),(999,486442092244631600),(1001,53332488536072),(1002,828761849185280148),(1003,2751774745),(1004,1720444884831576111),(1005,436887649513578516),(1006,3579082725447514095624),(1007,9335097462319832473764),(1008,393254),(1009,4058770141607283261478),(1010,1720444885033213983),(1011,756671264361996328),(1012,32988570263572),(1013,3221430292),(1015,843817),(1016,117661570228358),(1018,8120377364),(1019,95668787273862),(1020,14943123723544997019654),(1021,153935184863237),(1022,69827377963102),(1023,1603389776018030628),(1024,9076843046387410083975),(1025,9445881518900173889726),(1026,1022420481855627428),(1027,180333128056840),(1028,1022418282630906004),(1032,139100570427549),(1033,188037292810310),(1034,55531847098393),(1035,32038784929746192680665092),(1036,1720444884026662943),(1037,195719848419405),(1039,18790817817),(1040,238050575900698),(1041,23690469470),(1043,1720444882952527919),(1044,25636626539),(1045,1720545490481061935),(1046,37480611536681379444654108),(1047,20804149295),(1048,136351858229289),(1049,8120377352),(1050,1603336998922854436),(1051,20605184100368234123130370946324545540),(1052,77380587498732848476881044),(1054,4026736660),(1055,120960709066900),(1056,2621629),(1057,21475860539),(1061,990910128676315293),(1062,210015244632123),(1065,981902380337037398),(1066,69827176415292),(1067,2891814),(1068,3137596),(1069,139652338819167),(1070,75264155684703894810968198),(1072,43985028718600),(1075,1657393389127729200),(1076,436900846270357512),(1077,53332622385160),(1078,1116958684795887703),(1079,8121016407),(1081,491570),(1082,1007676),(1083,1711436585126035547),(1084,74357498236005667501834374),(1085,9408979025202096079020),(1086,309517049676330112222100930606),(1087,18790686727),(1088,68727597301805),(1089,130307430326404),(1090,170431214927919),(1092,1585320400517718047),(1093,8120967262),(1095,9335178527112722612397),(1096,1153058409375654072),(1097,1585320400987488287),(1098,3375225),(1099,1121526065091354820),(1100,111230362923552006816268357),(1101,1121527164602982497),(1102,1153058409308528824),(1103,262472608100405039658971807788),(1105,436900847076204631),(1106,68725987041367),(1107,69827377963118),(1108,9408884439712303276198),(1109,950360688592978068),(1110,991282),(1111,991285),(1112,9224480049372071608498),(1113,153935184896025),(1115,21475860533),(1117,1139548160517439645),(1119,563005485268828213),(1120,8389042226),(1121,1024053),(1122,6937376459776095602610326112280601),(1123,202315508604967),(1124,24092491814),(1126,1007737),(1127,32038784929746193150550022),(1128,1116962534630088791),(1129,138554371571901),(1130,202317522141225),(1131,1914090322020401200),(1132,66526963752991),(1133,572017632325910608),(1135,6678405983749633261592),(1136,1148557009039925468),(1137,96724396223258462540472326),(1138,828761849185206425),(1139,1711437685778645052),(1140,574468863360720706075104714918),(1141,1044961022799282325),(1142,188022595969055),(1143,139654017433777),(1145,210015244722286),(1146,1153058409308160169),(1147,27716730967),(1148,15099740184),(1150,124809335308436),(1152,193520556818509),(1153,136347495612440),(1154,16710811672),(1155,8053768216),(1156,59152836575139768046038293449271525420),(1157,32039854985043497118474286),(1159,1148557009912447198),(1160,1720444884026581071),(1162,136905774579814),(1166,990907379897245829),(1167,9408961000907847622825),(1168,117661570228361),(1169,138554371514557),(1171,210015244755047),(1172,4612176960270029504558),(1175,70126220762169095992148113),(1177,3547189),(1178,121504155836496),(1179,238071984414830),(1180,9408979025202364457129),(1181,6936804533563708219540),(1182,25300754502),(1183,1896242498112790535),(1184,10773132750418941878293),(1185,1603336999258267693),(1188,5050929127934815293999836757803145),(1189,204817),(1191,96717976684280812919013420),(1192,815249950523097250),(1194,9445854497301805334697),(1195,233662126358576),(1198,810742502202318983),(1201,32038784961280735921094660),(1203,222122824515637),(1205,32988100501524),(1206,176477454934023),(1207,224857241894961),(1208,76471347307691621823561876),(1209,33551454810262423126196228),(1211,3579060207449779937300),(1214,1044962122512277637)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739506,get4 s2739506 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739506 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26422889570949 0x784216806f0552 0x5c423c828912e2 0x18a408f815f02e6) (w 0x4561658681035e 0x18720b1c97108f1 0xa2423c88610892 0x1a9c0d788f50d02)) (q (w 0x63602a874a82e7 0x217402183f302e5 0x5c4080818d022a 0xb2c314819702c6) (w 0x6bc47a85c5058a 0x58e2d286a706fa 0x145c02a81030229 0x38c2d281630e4a))) (q (q (w 0xdf40d788f50b8a 0x185449d41158d4e 0x2c423641638336 0x126c29c80610662) (w 0x25c2f184a50952 0x57c0b1806f011e 0x1562030c1af06fa 0x14e414782fd0606)) (q (w 0x178c25384a909e2 0x1a84037808f012e 0x18408f409780a2 0x145c1fa81011002) (w 0x6bc392819b1276 0x5bc236406186fa 0x14404b8061038a 0x1a5c48a81150516)))) (q (q (q (w 0xb14340867301aa 0x33c07280e30596 0x1a9c16785c50ca6 0xc0c10a86b480c3) (w 0x2c616f8330812f 0x14c43540d58506 0x1a0442d86810c7e 0x1842e282cb058a)) (q (w 0x12fa030c6a7059e 0x18a08ac16d00a6 0x1e72031c06904ea 0x5b42d640c5818a) (w 0x5ce23a86a882c7 0x1a9a0c9c3070965 0x9f42c24197859e 0xe2c04e41b18606))) (q (q (w 0xd9207dc04701f6 0x1c5c1ef854f02a2 0x3e444287ad09c2 0x1cc03c896282a3) (w 0x86407d819102a2 0x8434b870b02f2 0x33c35082c50ce6 0x65c35385c5030e)) (q (w 0x18603080cf02e6 0x274253857b081a 0xb1c2e2807980a6 0x18fc072879681f7) (w 0xd207dc06101f6 0x6940fa83e11286 0x13cc16385c50d42 0x15cc29f857d09ca))))) (q (q (q (q (w 0x18407d868d081e 0x546023883281f7 0x5ce0ed83a1087d 0x1c820c8c17904dd) (w 0x9440ea81978f86 0x17dc21d834b0d0e 0x15cc362853f0d42 0x64432980e50d1a)) (q (w 0xf7403c863f019e 0xadc134817b07c2 0x15c435d86d507c6 0x19cc05486a9081a) (w 0x1820dac06101f6 0xe640da41c7915a 0x194c072868d038e 0x33c03c863f0322))) (q (q (w 0x3ec33980a90d52 0x132c340407980c2 0x19cc2068571059a 0x18407d80790b8a) (w 0x1e619d84aa80c3 0x1c0207dc317065d 0x21d43af419189aa 0x19140c985e8836b)) (q (w 0x95c32441c78596 0xb143218651038e 0x71417d86f8838f 0x78637b854483b7) (w 0x139407a87c90321 0x1af20c8c7010aa6 0x19120ffc4e50a9a 0xa3443042018596)))) (q (q (q (w 0x150404586e48407 0xcdc2c185890e82 0xfec40181048117 0x3060bd80c08417) (w 0x11642cd81ff0b29 0x5a60b483d683ff 0x1e42108c6ad0661 0x11c241421f805a)) (q (w 0xc34197423f809a 0x92e18087208493 0x95e2e8813703f1 0x20fa137c0c90821) (w 0x192c137420f841e 0x193a13ac2c70b62 0x1dc213ac275058a 0x10a423581bb02ba))) (q (q (w 0x9f613e88888377 0xa0e15e82bf08dd 0x38619d837b01c1 0xa2e2da80770ba5) (w 0x7f2147c7e50bdd 0x5214cc3570b1e 0x4a074c29901d2 0xd4a042c3c3010a)) (q (w 0x96c44b429989fe 0x20c46f425b84be 0x15f427282f884bf 0x21a158c5710d76) (w 0x2640d483610072 0x15f425484e5127a 0xcbc16d889e8577 0x10ea15ec901065a)))))) (q (q (q (q (q (w 0x4e60ea81f30272 0x97a15fc37b12f9 0xe1c1d4425f8112 0x6c610a81b085a3) (w 0x80a17cc24f0a49 0x3400a405180a2 0x7ae09481ea8407 0x1212191c8590fc9)) (q (w 0x6e40d2432b883e 0xcb642c84588373 0x1e72168c2d1079d 0x2a431e4317862e) (w 0x34e06985228673 0x6421a4c1c510e5 0x99c2fd4191876a 0xd4e3f888788697))) (q (q (w 0x19fa1acc1930bf5 0xb1c338834b059a 0xd2e16786a5112a 0x2c21b2c2f71095) (w 0xc0c17e823b0dd2 0x99c2f440b18d22 0xa1438d83a486db 0xc1426042858732)) (q (w 0x72c0bd88728703 0x1bdc1e680b0870f 0x1f8427880f70717 0x13c207bc16503f2) (w 0xffc058438b8716 0x3dc1c38739099e 0xe2a1cdc64b038e 0xea627484ed127e)))) (q (q (q (w 0x71e0e3864b0736 0x4001807b0131 0x69401c87628003 0x127c35f86bb0352) (w 0x75c093849d0002 0x1ce40fc81f502ca 0x204a000c38712da 0x802001c6bf0d76)) (q (w 0x1e203dc5b1038e 0x3bc06784db046a 0x1dac25e810d0592 0x7543f4410d80a6) (w 0x75c079412782d6 0x75c17187aa81e7 0x23540868562838f 0x5b4144889b0766))) (q (q (w 0xb1403d8642821b 0x4ec117407b859e 0x5ac1ce81fb07ae 0x80617183308277) (w 0x1434117c23f0139 0x7c01287a6846b 0x5a61d08168803f 0x193a164c3050ff9)) (q (w 0x1912198c07b112a 0x122a198c33106da 0x9d4321436d8f62 0x41a13ac2cd0662) (w 0x1ce401a403d807a 0xd6206857d09e6 0x103c2b886db11e5 0x9d406385b0820f))))) (q (q (q (q (w 0x103c2be84f30c96 0x132203dc07b0c9e 0x9d63d8823f0372 0x2404197813703e1) (w 0x206441386630c5a 0x13cc36d86f703ea 0x1cfc2be85710af6 0x52e241814a83e3)) (q (w 0xcc6200842f08d5 0x6821cdc30701f5 0x3021cec80511d6 0x20400a40c182fa) (w 0xf6c3774081811a 0x239a046c3050dea 0xd2c2e1402d805a 0xfc6054866487cb))) (q (q (w 0x195a1f9c0a90ccd 0x4141d982891132 0x11e21ffc3790676 0x1b6c14744018042) (w 0x103e08088a8851f 0x133a217c2050ef5 0x11403d443583aa 0x5b414481c68873)) (q (w 0x3cc2d3443f8bae 0x1e1221fc43f102a 0x11061cc853f0d8a 0x145a228c53f0ffd) (w 0x5e43cc445d9002 0x604041819e88eb 0x140c32c86808907 0x61c2004485894a)))) (q (q (q (w 0xa6014845c8803 0x4740908143005d 0x6840bf81810052 0x100403d8809033a) (w 0xdf41678061082e 0x2304354402987fa 0x1cdc03d802102f2 0xdf416780290287)) (q (w 0xb1433983fd0c7e 0x121404e40298556 0xa416785c500a6 0xdaa014c2cb040a) (w 0x1a3416785c5102a 0xdf416781428557 0x1e41fe82ab0c7e 0x50e3d980610052))) (q (q (w 0x14e43ce82dd0ab1 0x26425384a909e2 0xf543bb85e300de 0x10040d8807b08f2) (w 0x105c03080290d42 0x171416586810286 0xa61628673059e 0x23c3a28809123d)) (q (w 0x834469839c8287 0xaae19d835500f2 0xbe21b5c6090879 0xc3c44988ed04c6) (w 0x1bdc2fd86d3060e 0x1a7436b84e30f16 0x61c01b80771186 0xdc2fd4263812a))))))) (q (q (q (q (q (q (w 0x127c1338095030e 0x128439884750132 0x133a131c2630132 0x247a17cc0b101ee) (w 0x23c3a2819b07ea 0x176c17c430f835e 0x7140eb81cb061e 0x2642548539107a)) (q (w 0xdb40584127824e 0x6c35f86f70163 0x11b427484f112da 0x4940ea816b03f6) (w 0x3dc13a81f48037 0x1394254809d0752 0x4961c382f90a72 0x49424a80b90be9))) (q (q (w 0xfd40cd401b8036 0xdf449c891f03d6 0x6c09341fb835e 0x1ccc2c2401b80f6) (w 0x23c3a2840f0426 0xdf449c81af0512 0x7ec420893a824f 0x13cc254809900de)) (q (w 0x25b41e041fb835e 0x13dc11d84e909da 0x14e43ce876905ba 0x6c409385e103f6) (w 0x1ec49c801b0d3a 0x6e014837d04c6 0x49e14482a50b51 0x7ee2db82c50b6a)))) (q (q (q (w 0x180a13ac2cf0596 0xdba0c1c42d0306 0xdb601781350706 0x6a2004c0090125) (w 0x8a049c1a50182 0x250c48440c186f2 0xe0e02485a886df 0xea61e2895108bd)) (q (w 0x6fa1e0c7bb00f1 0xa921eac3fd091a 0xecc0b142a58512 0xa942fd41639136) (w 0x10b623881ba8803 0xf5c1a282870265 0x116c31680bf07b2 0x1b6c29f85650cc6))) (q (q (w 0x13bc1c483bd0776 0x7e438384e909d6 0xc274413382da 0x36006824c850f) (w 0xd1a0e6c1cd0c79 0x49431e424d896a 0x17ba1a3c6370c5e 0x14c360443d8092)) (q (w 0x80a22dc6330cce 0x20542f842038026 0xe4c318445d8bce 0x5e00b820288bf) (w 0x80e1bc833b0781 0x117a1e0c0cf097d 0xb2c03d8475835e 0x7141ce448584ea))))) (q (q (q (q (w 0x5b425f846d019e 0x18c401180c100a6 0x1ec24282c50cca 0x111a060c2750596) (w 0x40c0e144478676 0x2440418805002a 0x70e497897103ca 0x5c43f5806f12e1)) (q (w 0x1144275446d82be 0xfe40fa88fd066a 0x1c9408581c50892 0x540c0829f0106) (w 0x33c071846d031a 0x168422384d70386 0xdf439b89391296 0xff420384850182))) (q (q (w 0x9d4165860f00f6 0x1d7c10a836a8183 0xf7400188f70d8a 0x21cc27484eb079a) (w 0x60eb800103ea 0x7140eb830f0ba9 0x642c587a88217 0x11041a2851b0a86)) (q (w 0x19d419a82130732 0x33c072891f081e 0xb1433281430e8a 0xff439b84790216) (w 0xb2c06087b506fa 0x21fc471401980f6 0x17520a1c4eb0942 0x199433c80190002)))) (q (q (q (w 0x3043da8275058a 0x3f40c640018596 0x20c22580150b42 0x42c000806f0122) (w 0xff41be873708f2 0x1ed413a82cb00f6 0xea40df40018182 0x68440488ab03c6)) (q (w 0x422f40199122 0xb2c23a82cb04ea 0xa2000c07b04ea 0xad417d830508d6) (w 0x41fe83ef052a 0x1e7421786568107 0x1aec28185390106 0x27424f84a50952))) (q (q (w 0x2c2048c2750002 0x4ec09240b18d7e 0x14cc279853f0aca 0x1d72060c5390a5e) (w 0x30417c80b103aa 0x18dc31e8633070e 0x244029804d008e 0x24613a8001113a)) (q (w 0xecc0b583a107a5 0xa41058289068e 0x157c40f863d0702 0x9d41578001093e) (w 0x2e605c85e68183 0xab207ec0a700a6 0x14e43ce82d9100e 0x27425284a90a06)))))) (q (q (q (q (q (w 0x1ec047828901fa 0x106406086bb0106 0x9d40a4808f0122 0xbe2041c07b0002) (w 0x14e425384f10e72 0x12942b287c50952 0x5ac29a80b08123 0xd1c31b804703aa)) (q (w 0x24440f809d06c2 0x2044048c387055e 0x20c20b800104ea 0x45431e40b180f6) (w 0xa400c80cf0162 0x10542c0808f096a 0x20c20b881107fa 0x413a82af00f6))) (q (q (w 0x127c40f80b88033 0x413a80a70032 0xb6c21086c88033 0x105c0a4408385fa) (w 0x1bb400d40b19022 0x2c41fe837d0e6e 0x1ec000832504ea 0x43402240198032)) (q (w 0x2e6058807a808b 0x9d4000804500f5 0x114162862e808b 0x79c23c40458032) (w 0x89c03f80148183 0xdcc08f892108f2 0x55c1e383c5004e 0x9e04787450202)))) (q (q (q (w 0x1d140cd83c50181 0xc9401383f5011e 0xff403d8737035e 0x1fe000804506fa) (w 0x14ba060c08f00f5 0xbec144832f0882 0xa0c23786710cce 0x1a6c0e281e708f2)) (q (w 0x1f540cd812f019e 0xfd406087451012 0xc9403f810507da 0x1cdc0d780190002) (w 0x1141be83fd00f6 0xcec013889a8033 0x1cdc0d78001064a 0x1141be83fd00f6))) (q (q (w 0x118c0f740198032 0x7d40218246804f 0x4040aa81c5032a 0x3041fa87450336) (w 0x6bc39b8027020a 0x1ec13a83fd06fa 0xdba013c0190002 0x22941c381f50a7a)) (q (w 0xe2c07b80910732 0x14c02386370c7a 0x131422d86c10362 0x41419a82c50162) (w 0x9c000807b1136 0xa9422e404584ea 0x9c00082c5098a 0x2ca03fc07b04ea))))) (q (q (q (q (w 0x180c04282a104b6 0xf540f6817f0382 0x9c1fe82c5011e 0x2c03d815d0cda) (w 0x64232807f0676 0x6600c81ef008a 0x6600c837900fd 0x1782006c0130019)) (q (w 0x8c21f82fd09ee 0xffc07d87c50b1a 0x14c04b80950512 0x13c425285650a06) (w 0x207c2548539094e 0x4e00082750032 0x129c27886370ab1 0x8fc04e84a90a72))) (q (q (w 0x9d400086bf0f62 0x8fa013c0190b9a 0x127c04c809d00e2 0x18dc13a850d004e) (w 0x228a013c0190b9a 0x6ea022c2fd05ba 0x7343a884710ec2 0x8b409e81f50c66)) (q (w 0xf8c36a82b705f6 0x11fc25781a507c2 0x2741b08071008e 0x12a429f86bb0132) (w 0x14b401484f309ca 0x1da404685390a5e 0x6c4022802705c2 0xff400986010b9a)))) (q (q (q (w 0x4e00082750032 0x1314013c1630c5d 0x403d82750026 0xc141214013858a) (w 0x2bc04c407f896a 0x934046c4e9093e 0xc2427b408f896a 0x14b43b4832f09ce)) (q (w 0x8fc32e409189d2 0x72417082070992 0x7d427b816b02ca 0xccc35f87b103f2) (w 0xa2404886db0cc6 0x1bdc3b482348163 0x2c427684f10946 0x1b6c3d883330cc6))) (q (q (w 0x19ac14480910d7e 0x174a047c08f0cce 0xa4162808f00fe 0x400c801306fa) (w 0xc9423c844704ea 0x1ec39b81af0002 0x1fe009837d07fa 0x1ec0d780e50555)) (q (w 0x3cc333408f86fa 0xb14048c6710ba6 0x9d422a801b011e 0x4c1be807f1272) (w 0x6000801900f6 0x97422782d5002d 0x4b2009c42908e2 0x54c2d64019829e)))))))) (q (q (q (q (q (q (q (w 0x1b5c000401b829e 0xdc165866480ff 0x9d404a8001030e 0x20b41288222811f) (w 0x259c3ce833309f6 0xd6c0e786630512 0x61c01b866b0866 0x23c13a80950002)) (q (w 0x140c37b84e90b36 0x138427186bf09ca 0x73c2e9408f80fe 0x2540008187006e) (w 0x124c0dd40b184ea 0xff416580b105ee 0x40c380370c16 0x10a42388275012a))) (q (q (w 0x1fda014c08f0052 0x23e26d811112ba 0x111413c83c7113a 0x225c03c8853075a) (w 0x226c15382eb05e6 0x61c01b82cb0cca 0xa413a80950002 0x9e41e3808e8163)) (q (w 0xd4a047c001030e 0x1e19d8007057e 0x4c1d581bd0109 0x4d41e586e30376) (w 0xde419d814707fa 0xa7421588b0810b 0xa641d588528167 0x21409781850166)))) (q (q (q (w 0x3ac088885d001e 0x22740a3808f000e 0x61c01b860b07fa 0xcec13a80950002) (w 0x56c474400786f2 0x3e1e588ef0196 0x40c122829f0305 0x9e41e384db026a)) (q (w 0x18bc07080e7001e 0x1c20b8471021a 0xde419d860b07fa 0xa416586651136) (w 0x2540008187006e 0x18ba003c0b104ea 0x138408185030bba 0x4d40c186d703fa))) (q (q (w 0x182c13c83c709b6 0xb2c33282891136 0x2540008187006e 0xde43ef858f04ea) (w 0x1e415182050676 0x9a007c029000e 0x2540008187006e 0x4c1e5402784ea)) (q (w 0xdb2042c12f037a 0x9c042802f1292 0x214c059806d05ae 0x1e43ef82a3001e) (w 0x226c05880070406 0xcec1bc82cb0cca 0xdc1fe860b0052 0x9d404a8001030e))))) (q (q (q (q (w 0xbcc00b4007858a 0x208c124400f85d6 0xa61628664804f 0xbe04e8073047d) (w 0x22dc27486bf00fd 0x1c33880378002 0x131c309406d858a 0x1b4131800080f3)) (q (w 0x1c01b87b504ea 0x1e0d7807a8003 0xca201bc7730dad 0x7c2036c2810606) (w 0x24dc2b8407f861a 0xb1c31740858afa 0x2c6181879a811f 0x1a72059c18100f5))) (q (q (w 0x37c03d40cb8152 0x3860cc807a81bf 0x1ea075c19d00f5 0x22403d40f38336) (w 0x3de0cf807a8113 0x1ea07dc1a100f5 0x38c03d40fd835a 0x4060bf807a81c7)) (q (w 0x1ea082c1df00f5 0x79c03d40e581ca 0x4360f2807a8217 0x1ea088c80900f5) (w 0xac03d41159096 0x47e41c807a8057 0x1ea092c74d00f5 0x52403d413b91ca)))) (q (q (q (w 0x52648e807a828f 0x1ea0aac70300f5 0x25c403d41579022 0x5760c3846082b7) (w 0x820b1c7b700f5 0x147403d4021830e 0x606392807a82ff 0x1ea074c0e900f5)) (q (w 0xd9403d418384be 0x1f603e807a830b 0x1ea0c3c39d00f5 0x11343b2407b8906) (w 0x41c337418d83f2 0x65633283b50596 0x666218810107f1 0x416080810501ed))) (q (q (w 0xb020cdc11106ad 0x72c21a419d8806 0x41e1da8106833f 0x6ca0d0c3070de5) (w 0x7fa0d6c3dd1192 0x5620d7c3b501ea 0x25448241bb83a2 0x6fe2e881bd8cde)) (q (w 0x15f427286fb01e5 0x1cfa0e0c1bd081a 0x3840bb81a307d2 0x15f427280e500ae) (w 0x70403e81bd081a 0x18bc07681bc80af 0x103202bc1c500ae 0x15c0df407d80fe)))))) (q (q (q (q (q (w 0x74436e85f880af 0x6fe16e824081c3 0x3614f829d0019 0x19ac208807f0bd9) (w 0x7060ec823880ff 0xd20e1c2a50bcd 0xce416685af0c6e 0x18c20e6c2c30c5e)) (q (w 0x23c0efc1cd0fce 0x2d617a80b4811f 0x18dc04780350b5d 0x9542a483d6811f) (w 0xab41028265105a 0x14142b287f500de 0x1d0c2bd857905a6 0x18dc44582890812))) (q (q (w 0x29c0e686310536 0x18f416385af05ee 0x23e0ef862f011e 0x222c185830109ed) (w 0x13cc37b87690bce 0x18dc208857d0af6 0x23c2e681cd0c62 0x73614488da811f)) (q (w 0x77e04782c50c75 0x18ba047c08f0745 0x23c31881df0386 0x70e1fd842c811f) (w 0x6320efc27f079d 0x231c0d9418d8ff2 0x1f640a781b283c7 0x7960bb80f6829f)))) (q (q (q (w 0xb342da80a90b81 0x20bc40b41e78596 0x197c3f5883d0062 0x47c03d814900de) (w 0xd0c0678025040a 0x1ec40d283e1068a 0x177c34c844f07de 0x11c4674025828e)) (q (w 0x2740fa81f90fb2 0x129c274859b0132 0x47e27186bf09ca 0x26443f882b119d) (w 0x12a436d81f503f2 0x942a3853d09e6 0x1a2435385df023e 0x10740a380a90d32))) (q (q (w 0x1ec40c64025889e 0x54427984e50952 0x19cc2e984090afa 0xe5c012866b0cde) (w 0xbb43dc8747028e 0x16d2012c1e70596 0x10242be84f3018e 0x25ca08fc66b0cde)) (q (w 0x6a43d8845706c2 0x9ac36684a30aca 0x25b41e686bf0db6 0x52627484ed09de) (w 0x1a9c0a8c0490bf1 0xb3408f80a9031b 0x96012847708e6 0x1a24353814903e9))))) (q (q (q (q (w 0x177a08fc5c10d32 0xbec31c41498596 0x1c141b086930aaa 0x13b435f86bb0946) (w 0x14fc0fa869909d2 0x1a64344811f0286 0x4260a681090596 0x43208fc28703e9)) (q (w 0x5241a8800b0212 0x9408581c50b96 0xb2c2e8866e8213 0xb3401281c50212) (w 0x4260f48746804b 0x19ba0a4c2cb031a 0x940a4818d8596 0x632012c025115e))) (q (q (w 0x23a011c0250046 0x8e011802501da 0x34e1da80d306cd 0x23c02c80550cbd) (w 0xaf413e824a8293 0x19a43f7808e831b 0xd2400941e78002 0x1e54332401382f2)) (q (w 0x1bdc17d8013063a 0x1992009c6d709c6 0x70c16c879d05da 0x1b5c27186f70026) (w 0xaa40ad40138c16 0xb640ac415b82c6 0x181c11e81c50b22 0x56c094812f10f6)))) (q (q (q (w 0x1c4aa80250cca 0x10a41fd84710026 0x189a009c1e70c16 0x2fc077866701ca) (w 0x21340a783cf0366 0x1d0436d856508b2 0xbfc296853302be 0xa2446d879d0e1e)) (q (w 0xb2c007866504c2 0x19a40098673076a 0xb640f380070002 0xc24170890a804b) (w 0x109421381590b5a 0x4340a6832d039a 0x182c1da866b038a 0x55c2e980130ce6))) (q (q (w 0xb2c33280010cd2 0x1162094c1e7000e 0x10741cb812f8e2a 0xed4012844f08a6) (w 0x199414480130ce6 0x4a400086690596 0x19cc42d81cc804b 0x43348673076a)) (q (w 0x4c33981950026 0xe42009c0010cd2 0x4840474129851a 0x396072808e8243) (w 0x1dfa08ec11d011d 0x4334414f85c6 0xc7c190801682b7 0x65600083c882c7))))))) (q (q (q (q (q (q (w 0x48a0bac38902e9 0x2c0744123877e 0x37e06f808e81d3 0x23a0d9c37f011d) (w 0x5c404741cd86f6 0x16602c808e82e3 0x23a02ac055011d 0x3fc04740e381c6)) (q (w 0x40e081808e81ff 0x23a073c0e7011d 0x3f404741138226 0x1e003808e81fb) (w 0x23a08cc119011d 0xb6c39d408f8236 0x79e07283568237 0x7b634c80010d1d))) (q (q (w 0x1920efc3b703bd 0x170a01dc0690076 0x39c2c740658152 0x4b2034c1cd0676) (w 0x1f341b340e782a6 0xa3c2b841538cee 0xabc1f8867f081a 0x68a0f7c2cf0cfa)) (q (w 0x3ec07e80f103ca 0x37c0b0873c83cb 0x3f40bf41f1819e 0x4d408081a901e2) (w 0x15f427281e503e2 0x19f40a6860f081a 0x102433e4101859e 0x13cc3de41e5859e)))) (q (q (q (w 0x4040e281e50afa 0x7443de41018112 0x404206857d09e6 0x19f415783f10cfe) (w 0xb3c0db4101859e 0x7960bb88ac836f 0x39407e80eb81d6 0x6dc04482cf0cfa)) (q (w 0xb3c33e80ed0cea 0xb3c2e8867c836f 0x3ec07680fc83e3 0x1a1c104855483fb) (w 0xd3432a825105ce 0x22429481fd019e 0x7140e881d7033e 0x14fc080867903e2))) (q (q (w 0x15cc36285710d76 0x19fc0db83990812 0xb3c33e82af07e2 0x6de311823e8203) (w 0x259a0f8c6a30d29 0x40433241fd8912 0x80e4b7823a83ff 0x1c8208bc137022d)) (q (w 0x19e4063413784da 0x15a105c5b7040f 0x17c00b405781fa 0xee01d806700ba) (w 0xec1498291002d 0xee10b8928802f 0xb6c16f84370971 0x17e214812480bb))))) (q (q (q (q (w 0x102092c1ff0b6d 0x7540c64041878a 0x17443e1884301aa 0x15ec37b857d09e6) (w 0x157416842238812 0x8d606385c2844f 0x8d211cc3ab11c1 0x10442be84f30d3a)) (q (w 0x17e239805e847b 0xf420c6c0d50319 0x9a418881751252 0x1bf40bd80f101ea) (w 0x6940d487390006 0x15f427284f30ae2 0x5b420585790aca 0x12c234809a8483))) (q (q (w 0x26e0b388808097 0x210c04d81610319 0xd74320409b83f2 0x156441681dd0b56) (w 0xf9c1cb81df079e 0x95c0fc81c502ca 0x1c7416c82d30ba2 0x13cc21984071116)) (q (w 0x1bdc282857d09ca 0x10442bc85650af6 0x15943e288af0512 0xb1c2dd84110af2) (w 0x15402c801482c3 0x59e11185a880b3 0x15943e281610b86 0x58616384110af2)))) (q (q (q (w 0x15940eec7c504dd 0x82c0b084110af2 0xb1c208857d09e6 0x16f40b341618586) (w 0x6e40ba41df8b6e 0x5941f38397079e 0x7e413e81c5022e 0xa2420385a90ba2)) (q (w 0x15f427284f30b6e 0x15e42b2857b0dee 0xb1c00781178812 0x3e0b0835b08aa) (w 0x3c1f282c703bd 0xa2449a8116801f 0xfb4233847d0b6e 0x13940d480ef06ee))) (q (q (w 0x3c2be83c3044a 0x115420382c70822 0x3e0b0835b0806 0x77408bc4f3040d) (w 0x10442bc85650afa 0x45a007c2c3001e 0xbec206857d1116 0x16da0b0c00f0636)) (q (w 0xbec18d82c71116 0x9a007c161001e 0x259a013c5f9061a 0x17e413e853909e6) (w 0x10cc41682e90a16 0x7f2053c699014e 0x1b0c35f807309d2 0x11c0268179034a)))))) (q (q (q (q (q (w 0xb1c2e0869910c2 0x13614480a704a2 0xcbc039c9330a71 0xb1402682d30512) (w 0xabc0e78906809b 0x136162804d0bbe 0x20f2053c2af120d 0x1bdc13e850d005e)) (q (w 0x22dc27684f10946 0xbe053869903a2 0x17e2053c1cd06a9 0x1a9416f82db005e) (w 0x6cc20d402f809a 0xbe162802e809b 0x19f20b0c18b0a71 0xb1401781798586))) (q (q (w 0x5c02d8014805f 0x4ba00bc0bb00c6 0x83c00a405b876a 0x78c39040638102) (w 0x1d042b282170aba 0xf6421084230742 0x1dfc363852d0a66 0x1a64144879d0cb6)) (q (w 0x4be109819c8103 0xbc33e80730f39 0x1ce0298498805f 0x1cc02981610f39) (w 0x2c09a407382da 0x436005810c826b 0xba005c00b0385 0x7640a7402f8586)))) (q (q (q (w 0xbe162802e829f 0xcac1da808b0dbd 0xc34099408b8732 0xf409041338be6) (w 0x14042d5403d8232 0xb9208cc255049e 0x464169831309a2 0x1a64378821906ce)) (q (w 0x8434983b50cde 0x1a9c017866f0d4a 0x74419185f88233 0x464017866f0d4e) (w 0x1a9c46880368233 0xbc33780210d26 0x1a9c08c80e10d4a 0x17e201bc02f0cde))) (q (q (w 0x1a7c0c740e18326 0x21b430881b10476 0xbc337869905b6 0x29a08cc1d10cb6) (w 0x33c1cb80a78676 0x22fc06286c70d12 0x744144811900e6 0xbc33780210d4a)) (q (w 0x19ba010c6930b82 0x86010802f01c2 0xdc08488c30d49 0x17e2010c0210cfa) (w 0x5443374037854a 0x31617181ba80e7 0xbc067c0370cdd 0x19f4166802081c3))))) (q (q (q (q (w 0x1bc42f1402181c2 0x13d42e940e18bb2 0x12ec34b41098ce6 0x38607085870b8a) (w 0x4c07081530d01 0x4660108001005e 0x107c2e98289029d 0x19cc3388109060a)) (q (w 0x84000802f01c2 0xed420988b281c3 0x46407041098432 0x4084867681c3) (w 0x49434086650baa 0x386010802f01c2 0x384084c2cf0041 0x1dc4bb85f281c3))) (q (q (w 0xbc009800102ba 0x19c2cf40778042 0x1f4c0af816f0086 0xb6405e82730e1e) (w 0x2c0ca83b304f6 0x11c417d8307121e 0x86425982890852 0x84009828900ee)) (q (w 0x43a033c0e1005e 0x42ec80778432 0x19c010802f0026 0x19e01082cf01c2) (w 0x19da05ec2a50b8d 0x3862ea80010976 0xbc0098067024a 0xb8c24740678042)))) (q (q (q (w 0x19c4144820103b2 0x43e01781bd0516 0x4662dd81c10d29 0x46425d80c50b85) (w 0x43c01081090002 0x2f42e9406780ce 0x1992033c02f00ce 0x84017812501c2)) (q (w 0xb2c010406780ce 0x4c338406780ce 0x8cc3fd84888027 0x13cc25486bb12ce) (w 0x184419785390a5a 0x2a05ec289060a 0x2f434b86eb03b6 0x2e000868f0512))) (q (q (w 0xbdc00582cf0b75 0x2e00086770d2a 0x5c404740bd81a6 0xa9403b85fc818b) (w 0xbc009800b017a 0x1baa069c02100ce 0x2f4069868103d2 0x84009806705ee)) (q (w 0xd6400540bd805e 0x1ed4033802f0026 0x841658021017a 0x8da005c8af1186) (w 0x16a2010c21d008e 0x622017c5bd00fa 0x1164350406785b6 0x17f203ec38d0712))))))))) (q (q (q (q (q (q (q (q (w 0x1a0205ec5ed001e 0x1a82069c665001e 0x199a070c66b001e 0x174a084c68d001e) (w 0xfaa087c5e3001e 0xbf4283411985be 0x1c8408c88768243 0xb34332414f899e)) (q (w 0x2c08588ba82a3 0x58616681fe82bb 0xd2c05480ed00ad 0x6f20b8c00b058e) (w 0x5c40b082cf006e 0x5c611e8161858e 0xeec0dc80390295 0x29449e87b10352))) (q (q (w 0x1394279808503e6 0x15e42b285710d76 0x12a40b684c30096 0x169a025c4110afa) (w 0xccc33181470ab2 0x16f420385b708f6 0x2a42da800f0b8a 0x2a42da82c30016)) (q (w 0x15c436d857d09e6 0x5c4204857b0dee 0x110c458414782c2 0x9ba059c0b300f6) (w 0x10442b886db1052 0x2ce00580b28297 0x52c0c4c0e1018d 0x15f427980a90317)))) (q (q (q (w 0x51e0a381710822 0x5c60a382c50d49 0x63e1578147120d 0xb14013c289004d) (w 0x10c0624195828e 0x14407f88610b46 0x223c102834f026a 0x614082815d00c6)) (q (w 0x1ec16282f70182 0x1e72028c00b01ca 0x1bdc2748099015e 0x69427186bf094e) (w 0x39407b817700c7 0xa2421480510bbe 0x89a062c00b058a 0xb8416e84a50aca))) (q (q (w 0x2640bd816b02ca 0xa2403187eb0422 0x177c062806f01ff 0x10a4144833f00a2) (w 0x63c34981950d4e 0x1460a382c502e2 0x1dac10b8021106d 0x13b417082dd0e82)) (q (w 0x5641f0807509d2 0xa2403180ff03ea 0x1440e2810b0bbe 0x63c34c833f0d26) (w 0x2c0b882c5028e 0x4d4020865e8043 0x1a40cc87df0166 0x8419d81cd014e))))) (q (q (q (q (w 0x51c0ca86a70806 0xb1407281710536 0x51c16281790016 0x2c41881568043) (w 0x2c1e080fa8083 0x9a407881be80a3 0x9dc3ee81c903a6 0x21a40b6896b0fb6)) (q (w 0x1462034c28900a6 0x1a40378051038a 0x5b402085df1062 0x14c34c817102c2) (w 0x5e40c78021028e 0x1cc010c2c5028e 0xb840984041828e 0x14604c8211094e))) (q (q (w 0x1a60a38021019d 0x86411080030185 0xc640a686390d26 0x17c11c810d0bbe) (w 0x1a433e82ed0e8e 0x170434c80410d4e 0x1a94010866f02c2 0x472020c00b028e)) (q (w 0x8a42df80ef0086 0x1a54144821900bf 0x1c07287b50002 0x84009800b0366) (w 0x1a602081610b86 0x8400986b70bf5 0x1a543da81610b86 0x1a603480410002)))) (q (q (q (w 0x4c0b081270249 0x1ce02082cb0042 0x4c000836302a5 0x2ce02082cb0042) (w 0x17a061c39b0be5 0x39400381b30512 0x1cc00582190d46 0x17e02080210026)) (q (w 0x1a8c026c0070099 0x17c34083fb08e2 0x4c03480b30596 0x17e00580410042) (w 0xa24061800b0099 0x1a5c48a867708e2 0xb2c03980b300be 0x104000801300d2))) (q (q (w 0x59c2e040218042 0x10616380210b7a 0x13600580570b69 0xb1c02082c30b6d) (w 0x107c42a4041809a 0x3f407d81c5060a 0x2c07280210112 0x13416485c0809b)) (q (w 0xe0a026c0410042 0xabc0268125059a 0x1fc0de40418082 0xb1c0a8404d858e) (w 0xb242fc404d809a 0x7ba02fc0210092 0x136026805f059a 0x10402680ed0b81)))))) (q (q (q (q (q (w 0x29c49183568083 0x3940108433039a 0x394075404d8016 0xdc00580fd0112) (w 0xb1c166805703fe 0x26c05e40378016 0x1bdc2be84f301c2 0x15e010840b0af6)) (q (w 0x15c02fc2cd01a5 0x195c027809280af 0x85416c82b2809f 0x7c03c830300da) (w 0x5a430c839f009e 0xcfc0b6828900ce 0x14142be84e50112 0x15943e2857b0dee))) (q (q (w 0xdc02b840d0af2 0x1a600580210082 0x15c03482cd0201 0x7e202bc041006e) (w 0x240442180b10e22 0xc1c45284e90a5a 0x1a615781ff04ce 0x17e40108699059a)) (q (w 0xde01b8057120e 0x1714007886f0b69 0x40c02a808e80af 0x4a40a280e90b3a) (w 0xe5c12c83b100f6 0x734053804d03ce 0x10cc02b85bb0676 0x10342bc856501ca)))) (q (q (q (w 0x1704020800b0042 0x9042d44055806e 0x17042e2800f0b6a 0x104010803700aa) (w 0x5ec10d80e6806f 0xc09c81a90712 0x107c1c78459034a 0x1b142be84e509e6)) (q (w 0x10342b886db0ae6 0x62441480c68083 0x15c436d857d09e6 0xaec20640558812) (w 0x7d2039c05500af 0x15f4279807303ae 0x1ce01b8021081a 0x46c13e80f910f9))) (q (q (w 0x17e406a81a903ea 0x12a435f84f10a72 0x19f2049c49f094e 0x1e7204dc073004e) (w 0x7542b286f700ba 0x69443984e109c6 0x140be805d8512 0x27404c8361008e)) (q (w 0x8433e8037070e 0x24c00580730d26 0x19f434c8693070e 0xcc2049c0730042) (w 0x13fc0b183b10256 0x29c1af81e704b2 0x84219833b039a 0x202058c00b01ca))))) (q (q (q (q (w 0x24c040c2e303ae 0x26c35380b10d26 0x19f4010843308fa 0x1cc33782c300e6) (w 0x21c3c681b68127 0x2741b080990992 0xc08f849f03aa 0x84043c219070e)) (q (w 0x8a407c82210d32 0x1a4c04980370432 0xec21d409b80e6 0xf6c1ef82970e82) (w 0xe1c04c86cf093e 0x50201dc1d70432 0x5ac0b983a1015a 0xdd425884cd01ba))) (q (q (w 0x50c362803b00ea 0x8a407c809b03ae 0xcfc34982210432 0x8403983870d32) (w 0xee00580370126 0xa340b783b311ad 0x2742d18371094a 0x23c0218059007e)) (q (w 0x1ec0a280e90206 0x79c1cb82590762 0xcec0e680a7009a 0x39401084330076) (w 0xee0058073006e 0x81429c85c90229 0x2c04e88610952 0xec1c98036807f)))) (q (q (q (w 0xda01dc905006f 0x8344694043858a 0x10cc0cd811106aa 0xf2026c00b0042) (w 0x1660f581c702be 0xa2402680c10ba6 0x39400381b3030e 0x199400080210866)) (q (w 0x2c02180370596 0x1cc07a87d680e7 0xdc00080430cd2 0x1642d3403b8076) (w 0x49402682890182 0xabc00080210866 0x3940c382cf0076 0xdc16580070366))) (q (q (w 0x13c43ad40438016 0x2640f584a7007a 0x10cc026806f0182 0x10c0e280010042) (w 0x1c0d980e5030e 0x16ea01ec00b006e 0x401d82cf0d46 0x125a021c03d006e)) (q (w 0x1361938119033e 0x16601d86a30079 0x21a421b80f10099 0xa2428c81b10f82) (w 0xb2c33b8053062e 0x10c02c81ed02da 0x401d84070042 0x6b2010c03d006e))))))) (q (q (q (q (q (q (w 0xde1da81af01ea 0x3da01dc00b01e5 0x2c07d403d8016 0x16600580c08087) (w 0x42a039c00b01b5 0x2c08640758016 0xae005802a80f7 0x10e2002c00b0009)) (q (w 0x2c09d408f8016 0x26e00581548127 0x5fa053c00b0171 0x2c0c040ad8016) (w 0x2ce005813c8163 0x61205cc00b0305 0x2c0ab40c18016 0x22600580888187))) (q (q (w 0x1a062c00b0331 0x2c07e40078016 0x960058024819f 0x37a06dc00b01c5) (w 0x2c4a040dd8016 0x37e0a681348017 0x19f2071c15b0cdd 0x16dc08080d381a6)) (q (w 0x52c163802e81cb 0x1fc3374027804e 0xb1c2db4027804e 0x1994206857d022e) (w 0x17c2013c0270cfa 0x36c021402f8042 0x5605880b9002a 0x1fe1d281e101a9)))) (q (q (q (w 0x13a41d386bf0021 0x8ec0cf81f50ebe 0xaf2008c07f0246 0x1bdc01d8177110a) (w 0x7140e581d509ca 0x1abc42a859b0b32 0x4c20f866b000e 0x42058c40701c6)) (q (w 0x16405882ff0612 0xcdc009841f0cd6 0x84203866701c6 0xb8c0454011858a) (w 0x4c07186670ba6 0x9c2038011058a 0x4601380290042 0x401b81330d05))) (q (q (w 0xde01380110042 0x19dc33a81910021 0x840138001006e 0x9e03285c08023) (w 0x1a2a01bc3630021 0x196010868907e6 0x127c07c88cf0131 0xc114811f0442)) (q (w 0x10f400840038432 0xde1618011806e 0x75c01d80590bbd 0x2a41f2408b838a) (w 0x2e601080228163 0x36e00882c30b69 0x42073c40b0b81 0x32206dc0db059a))))) (q (q (q (q (w 0x102c2b886db00fa 0x19ac06380da80fb 0x19bc205857d09e6 0x27a063c0370026) (w 0x12bc039801d0016 0x1c8429f8487106a 0xeec2b981cb03aa 0x102c01682d3077a)) (q (w 0x19bc3fe88a7043e 0x31c1cc866b01b6 0x2e01080370cce 0x164c29f822b04e1) (w 0x19a406c892700b6 0x107c1cc800b0002 0x8401b8667018e 0x64439f80e28017))) (q (q (w 0xdc333800b02da 0xb6058800b8042 0xde00583bb1221 0x4b425b80bf01ad) (w 0xe41de83e102f6 0x29404281a50352 0x14fc08380cb127a 0x13943d886bb0ae6)) (q (w 0x15c436d80370afa 0x2c15780650816 0x12c0164037880e 0xb600580cb006e) (w 0x3b401680410015 0x1c06785c0805b 0xe616685c0806f 0xb42fc80490015)))) (q (q (q (w 0x2c16580108017 0x236416686748017 0x17c400580210212 0x842dc80210d12) (w 0x8434280348023 0x1a3400780650022 0x4600580210d12 0xb62da800f0b89)) (q (w 0x10600580cf006e 0x85c38e82d309ed 0x394144888b0b2e 0x15f427980e1066e) (w 0x15c43a085730a7e 0x44205857b0dee 0xb0c33940498016 0x17440e280490e8e))) (q (q (w 0x2c02080c3021e 0x64c07240499206 0x2c02480a90bf2 0xf940248027059a) (w 0xb6005802c804f 0x62c05480cb0469 0x102c2be84f3012a 0x240974049804e)) (q (w 0x81444182fb0462 0x1bdc060815d065e 0x138427185df0a06 0x10a404a81a500c6) (w 0x2c01086a70512 0xfe4069800982ee 0xd6c19e829b0586 0x100c3528429004e)))))) (q (q (q (q (q (w 0x2c02486a70cde 0x13a4057404b8042 0xc1c36982670b9e 0x1ac1b0800480b7) (w 0x16c13385cf093e 0x19f42fc8005860e 0x12c15780230442 0x8401380490d4a)) (q (w 0x95c3948136804f 0x2f40fc811b0f26 0x3840138337074a 0x14fc2be84e509e6) (w 0x1bdc2b887410ae6 0x2c008840b0af6 0x241c005802d00be 0x12401a80268093))) (q (q (w 0x1322025c00b01c2 0xf411f80dd01be 0x7140ea817702fa 0xfc1c381b500ba) (w 0xa6c06280590512 0x9c1ad833d0732 0x1a9c33784030d32 0x2c02480110096)) (q (w 0x2042ef40498042 0x12602580270092 0x19bc02482c301a5 0x21bc024c00b0096) (w 0x16e1cc81b48097 0x14f421b80f906dd 0x22941c3811f0362 0xcdc13386d30342)))) (q (q (q (w 0x9c00885f90432 0x4602580490d32 0x4402fc2cd01c9 0x46005804b0b82) (w 0x3e41108003010d 0x9c031c2190452 0x12c02480110d32 0x68c01880188023)) (q (w 0x19cc163802c8033 0x24a013c07d0016 0x1714067806103ca 0xd4354402d8016) (w 0x1a84013802d0152 0x5dc00c40278016 0x7140e480ad002a 0x13cc2e881f904ae))) (q (q (w 0x43c205857d09ca 0x10400880e10186 0x2c013800f0b6a 0x2c0708222802b) (w 0x19c416680e5017a 0x9c00785b5002a 0x85415c400f8016 0x219c16f82030606)) (q (w 0xa24033809b072a 0x1f1406785f10732 0x236404483e50042 0x15c435d85730d8a) (w 0x15e42b2857b0dee 0x17c00780a9081a 0xe940cb40158016 0x5ec18a8311027e))))) (q (q (q (q (w 0x69437e88cd07c2 0x16f42dc80a907ca 0x14fc36285a90042 0x39c2be857309ca) (w 0x154007c00f002a 0x660078057002b 0x8b4059868511c5 0x69c1f083e3056e)) (q (w 0xac41ba84b70962 0x2743e1836100e2 0x13cc00880190132 0x14fc2be84a909ca) (w 0x10342b886bb0ae6 0x3e010800f002a 0x2401e4015920e 0x57403a83af01ba))) (q (q (w 0x16400a84290182 0x1a9c33782c301a6 0x260058021001e 0x5940c6812d10ad) (w 0x6642181f90e72 0x219c06a827d0405 0x159437b8395019a 0x13ac27784f10d8a)) (q (w 0xa2401f80470032 0x2435285f90732 0x1a2434c82c301a6 0x3c00a866f0022) (w 0x14e2004c00b0042 0x2ac13e830b1042 0x12a41174019837e 0x1e74108853900e2)))) (q (q (q (w 0x7240b284c90032 0xa240fa81f903a6 0x6c03884b68033 0x6a404c836110fe) (w 0x13a427686bf0946 0xb0c06985f90032 0x242ef80110d32 0x2c007866f002a)) (q (w 0x219c40d82028013 0x1aec2b28395056a 0x14b4299853f0d8a 0xc1c44981b10a5e) (w 0x17e414483990106 0x1a2434c80c30d4a 0x840078009006e 0x231c00e82528023))) (q (q (w 0x8240d583df0cae 0x155436a82b50146 0x1aec3b58565016e 0x14c429984ad0a7e) (w 0x11429c852f0a5a 0xa2418388930362 0x177c34486990bf2 0x8400780090022)) (q (w 0x127c019809c8023 0x16183800504ce 0x231200ac8f70119 0x13cc27284a90d76) (w 0x1d3a00cc5390a5a 0xc0c27b805112da 0x1141708015064e 0x6e00285f8802b)))))))) (q (q (q (q (q (w 0x4600780090022 0x7dc3e781650141 0x1e7429882890732 0x4401c867c803b) (w 0x44c00b4027801e 0x3401e808b0292 0xac1fb829f053a 0x7142d180bb016a)) (q (w 0x9c344805b1296 0x2415780230d4a 0x4433e82ef00b2 0x6d2006c021001e) (w 0xe6400685df03ae 0x2415780230d4a 0x3c34480110cfa 0x7ec16780098042))) (q (q (w 0x3600482cb0012 0x53400a80190f39 0x10c162807b0ce6 0x1a0406185e30d42) (w 0x3e00586a90596 0x4600587b30011 0x1bc00880150421 0x1a042f18289001e)) (q (w 0x1c35482cb0186 0x2c350800d0012 0x46101804c801f 0x1a8416280630ce5) (w 0x240008697001a 0x2c030800f0016 0xb142008012801f 0x142f940138012)))) (q (q (q (w 0xb14012800100ee 0x34007801308e2 0xc2ea400f8012 0x29c33286770cf2) (w 0x3c3da82c50596 0xe004800d0002 0xea007c2c50011 0x6d402e81c502ee)) (q (w 0x2441cc8059070e 0x421986670cd2 0x3c00480070006 0x4400e40078042) (w 0x1f12007c399070e 0x3e4007838906d2 0x864259807f0452 0xc45281b1066e))) (q (q (w 0x401785f3001a 0x3400380050012 0xb140318664800b 0x1416586770cf2) (w 0xc004800d0002 0x1600d808e8007 0x14e42bb858d129d 0x12a4240850309e2)) (q (w 0x7b434184a5094e 0x207c04b8387114a 0xc04780530d46 0xe1400140078042) (w 0x8408486888013 0x3b4001400d8016 0xa008c907001f 0x3c40ba40138d46))))) (q (q (q (q (w 0xc0b685ad0fc2 0x7240e981b10016 0xd0400840138026 0x9d400583e501ca) (w 0x24002867c8023 0xa2002c0210006 0x260018021011e 0x19dc28c80130bb1)) (q (w 0x29c001816d0d46 0x14000800903e2 0x219a004c0030022 0xa240b6800d0ad2) (w 0x36005800301ca 0x7c21b806d00f1 0xf5c1cf804f0eb2 0x484202816910ce))) (q (q (w 0x139428286f70aca 0x15f42bd857909e6 0xc144816d0812 0x1a6403485f88023) (w 0x2400680110b82 0x36005800301ca 0xedc1dc8395029d 0xa143f180d10d8a)) (q (w 0xcdc07a82f10ac2 0x16f42dd839910ce 0xc144816d0b72 0x416785b70042) (w 0x14006c009001a 0x19dc3518028800b 0xc2038001000e 0x6004800d000a)))) (q (w 0x161f282c30171 0x23e2003c00f1205 0x2c00180050482 0xe4c00080070072) (w 0xb2c00040038006 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h11 h16 h27 h28 h31 h32 h33 h36 h44 h52 h56 h58 h59 h64 h79 h106 h108 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2739506 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u101 (R u65 Z1703 65) 101),(R u121 Z3036 121),Z3982⟩,⟨(R u106 Z492 106),(R u56 Z2019 56),Z3318,Z4140⟩,⟨Z969,Z2386,Z3654,Z969⟩,⟨(R u121 Z1271 121),(R (R Z2696 u100 100) u120 120),Z3868,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z43 1),Z1785,(R u57 Z3111 57),Z4012⟩,⟨(R u108 Z607 108),(R u108 (R u106 Z2144 106) 108),Z3433,Z4160⟩,⟨Z1041,Z2425,Z3722,Z1041⟩,⟨(R Z1340 u122 122),(R u56 Z2768 56),Z3909,(R Z1340 u122 122)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1891 101),Z3188,Z4037⟩,⟨(R u21 (R u1 Z842 1) 21),Z2222,Z3514,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1102,Z2560,Z3778,Z1102⟩,⟨(R u85 Z1487 85),Z2832,Z3937,(R u85 Z1487 85)⟩⟩,⟨⟨(R Z379 u16 16),Z1958,Z3242,Z4100⟩,⟨Z922,Z2344,Z3577,Z922⟩,⟨(R u32 Z1187 32),(R (R Z2616 u52 52) u59 59),Z3827,(R u32 Z1187 32)⟩,⟨Z1533,(R u57 Z2927 57),Z3959,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u36 Z1728 36),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3997⟩,⟨(R u106 Z501 106),(R u56 (R u36 Z2028 36) 56),Z3325,Z4145⟩,⟨Z989,Z2390,Z3661,Z989⟩,⟨Z1293,(R u37 (R u21 Z2716 21) 37),Z3876,Z1293⟩⟩,⟨⟨(R u65 Z65 65),(R Z1813 u100 100),(R u121 Z3132 121),Z4016⟩,⟨Z676,(R u108 (R u106 Z2156 106) 108),Z3439,Z4167⟩,⟨(R u85 Z1060 85),(R (R Z2456 u44 44) u64 64),Z3749,(R u85 Z1060 85)⟩,⟨(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59),Z2778,(R Z3919 u79 79),(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨(R u36 Z151 36),(R u101 Z1896 101),Z3200,Z4043⟩,⟨(R u85 (R u65 Z868 65) 85),(R u108 Z2255 108),Z3521,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1109 85),(R (R Z2565 u52 52) u58 58),Z3784,(R u85 Z1109 85)⟩,⟨(R u32 Z1503 32),(R Z2855 u120 120),Z3941,(R u32 Z1503 32)⟩⟩,⟨⟨Z405,(R u37 Z1969 37),Z3259,Z4126⟩,⟨Z929,(R Z2354 u42 42),Z3614,Z929⟩,⟨(R u56 Z1195 56),Z2636,Z3832,(R u56 Z1195 56)⟩,⟨(R Z1547 u96 96),(R u121 Z2936 121),(R Z3964 u79 79),(R Z1547 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1761 u100 100),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4001⟩,⟨(R u106 Z505 106),Z2046,Z3333,Z4149⟩,⟨Z1017,Z2395,Z3668,Z1017⟩,⟨(R (R Z1312 u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),Z3881,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z88,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z3144 121),Z4025⟩,⟨Z691,Z2181,Z3495,Z691⟩,⟨(R u85 Z1068 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3760,(R u85 Z1068 85)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z2803 u120 120),Z3923,(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R u36 Z159 36),(R u37 Z1910 37),(R Z3209 u122 122),Z4048⟩,⟨Z896,(R u108 (R Z2274 u100 100) 108),Z3528,Z896⟩,⟨(R u21 Z1133 21),Z2586,Z3791,(R u21 Z1133 21)⟩,⟨(R u32 Z1513 32),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3948,(R u32 Z1513 32)⟩⟩,⟨⟨Z460,Z1983,Z3291,Z4131⟩,⟨(R u27 Z941 27),Z2371,Z3618,(R u27 Z941 27)⟩,⟨Z1214,Z2643,Z3858,Z1214⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R u121 Z2941 121),(R Z3973 u79 79),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u36 Z1773 36),(R u108 Z3098 108),Z4006⟩,⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R u57 Z2080 57),Z3341,Z4156⟩,⟨Z1037,Z2411,Z3716,Z1037⟩,⟨(R Z1336 u122 122),(R u56 Z2764 56),Z3885,(R Z1336 u122 122)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R Z3179 u58 58) u64 64),Z4029⟩,⟨(R (R (R Z749 u11 11) u16 16) u31 31),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3508,(R (R (R Z749 u11 11) u16 16) u31 31)⟩,⟨(R u21 Z1080 21),(R Z2511 u33 33),Z3764,(R u21 Z1080 21)⟩,⟨(R u21 Z1452 21),(R u56 Z2813 56),Z3932,(R u21 Z1452 21)⟩⟩,⟨⟨Z179,(R u101 Z1937 101),(R (R (R Z3233 u31 31) u59 59) u64 64),Z4088⟩,⟨Z903,Z2329,Z3570,Z903⟩,⟨(R u85 Z1166 85),(R Z2592 u122 122),Z3820,(R u85 Z1166 85)⟩,⟨Z1519,(R u57 Z2923 57),Z3954,Z1519⟩⟩,⟨⟨Z473,(R u101 Z1996 101),(R (R Z3314 u96 96) u120 120),Z4135⟩,⟨(R u27 Z954 27),Z2379,Z3635,(R u27 Z954 27)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2675,Z3862,(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R (R u121 Z2945 121) u122 122),(R Z3978 u79 79),(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u101 (R u65 Z1704 65) 101),(R u121 Z3037 121),Z3983⟩,⟨(R u106 Z495 106),(R u36 Z2022 36),Z3321,Z4141⟩,⟨Z972,Z2387,Z3656,Z972⟩,⟨(R u121 Z1280 121),(R (R Z2699 u100 100) u120 120),Z3873,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z44 1),(R Z1791 u33 33),(R u57 Z3112 57),Z4013⟩,⟨Z621,(R u108 (R u106 Z2145 106) 108),Z3434,Z4161⟩,⟨(R u21 Z1044 21),(R Z2430 u79 79),Z3724,(R u21 Z1044 21)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R u56 Z2769 56),Z3915,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z141,(R u101 Z1892 101),Z3193,Z4040⟩,⟨(R u21 (R u1 Z847 1) 21),(R u108 (R u106 Z2250 106) 108),Z3515,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1104 85),(R (R Z2562 u52 52) u58 58),Z3780,(R u85 Z1104 85)⟩,⟨(R u85 Z1490 85),Z2849,Z3938,(R u85 Z1490 85)⟩⟩,⟨⟨Z400,(R u37 Z1959 37),Z3246,Z4102⟩,⟨Z923,Z2345,Z3578,Z923⟩,⟨(R u56 Z1189 56),(R (R Z2618 u52 52) u59 59),Z3828,(R u56 Z1189 56)⟩,⟨Z1543,(R u57 Z2928 57),Z3960,Z1543⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1737 u33 33) u42 42),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3998⟩,⟨Z502,(R u36 Z2029 36),Z3327,Z4146⟩,⟨(R (R Z1011 u28 28) u52 52),Z2391,Z3663,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1305,(R u37 (R u21 Z2719 21) 37),Z3877,Z1305⟩⟩,⟨⟨(R u65 Z68 65),(R u36 Z1819 36),(R u121 Z3137 121),Z4017⟩,⟨Z681,(R u108 (R u106 Z2158 106) 108),Z3465,Z681⟩,⟨(R u85 Z1062 85),(R (R Z2457 u16 16) u44 44),Z3756,(R u85 Z1062 85)⟩,⟨(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59),Z2796,Z3920,(R (R (R u27 (R Z1367 u11 11) 27) u31 31) u59 59)⟩⟩,⟨⟨Z155,(R u101 Z1898 101),(R Z3205 u122 122),Z4044⟩,⟨(R u85 (R u65 Z873 65) 85),(R u108 (R u106 Z2261 106) 108),Z3522,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1111 85),(R Z2566 u58 58),Z3786,(R u85 Z1111 85)⟩,⟨(R u32 Z1504 32),(R Z2856 u120 120),Z3942,(R u32 Z1504 32)⟩⟩,⟨⟨(R u1 Z411 1),(R u37 Z1971 37),Z3260,Z4127⟩,⟨Z930,(R u106 Z2361 106),Z3615,Z930⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2639,Z3833,(R u56 (R u32 Z1197 32) 56)⟩,⟨(R Z1550 u96 96),(R u121 Z2938 121),(R Z3968 u79 79),(R Z1550 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1765,Z3085,Z4002⟩,⟨(R (R Z559 u79 79) u91 91),Z2052,Z3335,Z4151⟩,⟨Z1026,Z2399,Z3670,Z1026⟩,⟨(R (R Z1314 u28 28) u58 58),(R u101 (R u85 Z2745 85) 101),Z3882,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z89 1),(R (R u36 Z1840 36) u44 44),Z3158,Z4026⟩,⟨Z722,(R (R Z2191 u44 44) u59 59),Z3500,Z722⟩,⟨(R u85 Z1073 85),(R u108 Z2462 108),Z3761,(R u85 Z1073 85)⟩,⟨(R (R Z1443 u91 91) u96 96),Z2806,Z3927,(R (R Z1443 u91 91) u96 96)⟩⟩,⟨⟨(R u36 Z161 36),(R u37 Z1911 37),(R Z3210 u122 122),Z4049⟩,⟨Z898,(R u37 Z2278 37),Z3563,Z898⟩,⟨(R u21 Z1142 21),(R Z2588 u122 122),Z3792,(R u21 Z1142 21)⟩,⟨(R u32 Z1514 32),(R (R u56 Z2883 56) u64 64),Z3951,(R u32 Z1514 32)⟩⟩,⟨⟨Z462,(R u101 Z1987 101),Z3293,Z4132⟩,⟨(R u27 Z944 27),(R u106 Z2372 106),Z3619,(R u27 Z944 27)⟩,⟨Z1220,Z2644,Z3859,Z1220⟩,⟨(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R u121 Z2942 121),(R Z3974 u79 79),(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u36 Z1774 36),(R Z3100 u122 122),Z4007⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R u121 (R u106 Z2093 106) 121),Z3395,Z4157⟩,⟨Z1038,Z2414,Z3718,Z1038⟩,⟨(R Z1337 u122 122),(R u56 Z2765 56),Z3886,(R Z1337 u122 122)⟩⟩,⟨⟨(R u65 Z115 65),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z3180 u58 58) u64 64),Z4031⟩,⟨Z818,(R u108 Z2198 108),Z3509,Z818⟩,⟨(R u21 Z1081 21),(R u121 Z2516 121),Z3773,(R u21 Z1081 21)⟩,⟨(R u85 Z1475 85),(R u56 Z2814 56),Z3933,(R u85 Z1475 85)⟩⟩,⟨⟨Z284,(R u101 Z1938 101),(R (R (R Z3234 u31 31) u59 59) u64 64),Z4090⟩,⟨Z904,Z2332,Z3572,Z904⟩,⟨(R u85 Z1168 85),Z2594,Z3823,(R u85 Z1168 85)⟩,⟨Z1520,(R u57 Z2924 57),Z3955,Z1520⟩⟩,⟨⟨(R Z484 u42 42),(R u101 Z2000 101),(R (R Z3315 u96 96) u120 120),Z4136⟩,⟨(R u27 Z956 27),Z2382,Z3649,(R u27 Z956 27)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2677,Z3863,(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u121 Z3026 121),(R Z3979 u79 79),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1712,(R u121 Z3039 121),Z3984⟩,⟨(R u106 Z498 106),(R u56 (R u36 Z2023 36) 56),Z3322,Z4142⟩,⟨(R Z983 u91 91),Z2388,Z3658,(R Z983 u91 91)⟩,⟨(R Z1282 u91 91),Z2700,Z3874,(R Z1282 u91 91)⟩⟩,⟨⟨(R u1 Z45 1),Z1808,(R u57 Z3117 57),Z4014⟩,⟨Z622,(R u106 Z2152 106),Z3436,Z4165⟩,⟨(R u21 Z1048 21),Z2435,Z3746,(R u21 Z1048 21)⟩,⟨(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59),Z2770,Z3917,(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u31 31) u59 59)⟩⟩,⟨⟨Z149,(R u101 Z1894 101),Z3198,Z4041⟩,⟨(R u21 (R u1 Z849 1) 21),(R u108 (R u106 Z2252 106) 108),Z3517,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1106 85),(R (R Z2563 u52 52) u58 58),Z3782,(R u85 Z1106 85)⟩,⟨Z1500,Z2850,Z3939,Z1500⟩⟩,⟨⟨Z403,(R u37 Z1960 37),Z3252,Z4124⟩,⟨Z924,(R Z2350 u42 42),Z3579,Z924⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2620 u59 59),Z3829,(R u56 (R u32 Z1191 32) 56)⟩,⟨Z1544,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3962 u79 79),Z1544⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u106 Z1755 106),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3999⟩,⟨(R u106 Z503 106),(R u56 (R u36 Z2030 36) 56),Z3328,Z4147⟩,⟨(R (R Z1014 u28 28) u52 52),Z2392,Z3665,(R (R Z1014 u28 28) u52 52)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u37 (R u21 Z2720 21) 37),Z3879,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z69 65),(R u36 Z1822 36),(R u121 Z3138 121),Z4021⟩,⟨Z689,(R (R u106 Z2168 106) u122 122),Z3467,Z689⟩,⟨(R u85 Z1064 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3758,(R u85 Z1064 85)⟩,⟨Z1434,Z2797,Z3921,Z1434⟩⟩,⟨⟨(R u36 Z156 36),(R u101 (R Z1904 u69 69) 101),(R Z3206 u122 122),Z4045⟩,⟨(R u85 (R u65 Z875 65) 85),(R u108 (R u106 Z2262 106) 108),Z3524,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1129,(R (R Z2567 u52 52) u58 58),Z3787,Z1129⟩,⟨(R u32 Z1511 32),(R u56 Z2863 56),Z3943,(R u32 Z1511 32)⟩⟩,⟨⟨(R u65 Z449 65),(R u37 Z1972 37),Z3262,Z4128⟩,⟨Z932,(R u106 Z2367 106),Z3616,Z932⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2641,Z3835,(R u56 (R u32 Z1200 32) 56)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R u121 Z2939 121),(R Z3971 u79 79),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u36 Z1770 36),(R u108 Z3095 108),Z4003⟩,⟨Z565,Z2064,Z3337,Z4152⟩,⟨Z1030,Z2400,Z3672,Z1030⟩,⟨Z1325,(R u101 (R u85 Z2746 85) 101),Z3883,Z1325⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3168,Z4027⟩,⟨Z723,(R (R (R Z2193 u11 11) u44 44) u59 59),Z3501,Z723⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2488,Z3762,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1445 u91 91) u96 96),(R u56 Z2811 56),Z3930,(R (R Z1445 u91 91) u96 96)⟩⟩,⟨⟨Z173,(R u37 Z1913 37),Z3211,Z4084⟩,⟨Z901,(R u101 Z2304 101),Z3564,Z901⟩,⟨(R u85 Z1157 85),(R Z2589 u122 122),Z3816,(R u85 Z1157 85)⟩,⟨(R u32 Z1515 32),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3952,(R u32 Z1515 32)⟩⟩,⟨⟨Z470,(R u101 Z1988 101),Z3296,Z4133⟩,⟨(R u27 Z945 27),(R u106 Z2373 106),Z3620,(R u27 Z945 27)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2645,Z3860,(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R u121 Z2943 121),(R Z3975 u79 79),(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u36 Z1775 36),Z3105,Z4008⟩,⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),(R u121 (R u106 Z2096 106) 121),Z3417,Z4158⟩,⟨Z1039,Z2416,Z3719,Z1039⟩,⟨(R Z1338 u122 122),(R u56 Z2766 56),Z3895,(R Z1338 u122 122)⟩⟩,⟨⟨(R u65 Z117 65),(R u101 Z1889 101),(R (R Z3181 u58 58) u64 64),Z4032⟩,⟨(R (R Z826 u79 79) u96 96),(R u108 Z2201 108),Z3510,(R (R Z826 u79 79) u96 96)⟩,⟨(R u21 Z1083 21),Z2537,Z3775,(R u21 Z1083 21)⟩,⟨(R u85 Z1478 85),(R u56 Z2815 56),Z3934,(R u85 Z1478 85)⟩⟩,⟨⟨Z288,(R u101 Z1939 101),(R (R (R Z3236 u31 31) u59 59) u64 64),Z4093⟩,⟨Z907,Z2333,Z3574,Z907⟩,⟨(R u85 Z1170 85),Z2613,Z3825,(R u85 Z1170 85)⟩,⟨Z1525,(R u57 Z2925 57),Z3956,Z1525⟩⟩,⟨⟨Z488,(R u36 Z2016 36),(R (R Z3316 u96 96) u120 120),Z4138⟩,⟨Z959,Z2383,Z3652,Z959⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2682,Z3864,(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u121 Z3027 121),(R Z3980 u79 79),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u36 Z1724 36),Z3052,Z3992⟩,⟨Z499,(R u56 Z2025 56),Z3323,Z4143⟩,⟨(R Z988 u91 91),Z2389,Z3660,(R Z988 u91 91)⟩,⟨Z1288,(R u37 (R u21 Z2710 21) 37),Z3875,Z1288⟩⟩,⟨⟨(R u65 Z64 65),Z1811,(R u57 Z3118 57),Z4015⟩,⟨Z671,(R u108 (R u106 Z2154 106) 108),Z3437,Z4166⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2437,Z3747,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2771,Z3918,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u36 Z150 36),(R u101 Z1895 101),Z3199,Z4042⟩,⟨(R u85 (R u65 Z862 65) 85),(R u108 (R u106 Z2253 106) 108),Z3519,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1107 85),(R Z2564 u52 52),Z3783,(R u85 Z1107 85)⟩,⟨(R u32 Z1501 32),Z2851,(R Z3940 u79 79),(R u32 Z1501 32)⟩⟩,⟨⟨Z404,(R u37 Z1961 37),Z3258,Z4125⟩,⟨Z925,(R Z2351 u42 42),Z3602,Z925⟩,⟨(R u32 Z1193 32),Z2630,Z3830,(R u32 Z1193 32)⟩,⟨Z1545,(R u121 Z2935 121),(R Z3963 u79 79),Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u106 Z1758 106),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4000⟩,⟨(R u106 Z504 106),(R u56 Z2031 56),Z3331,Z4148⟩,⟨(R (R Z1015 u28 28) u52 52),Z2394,Z3666,(R (R Z1015 u28 28) u52 52)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u101 (R u85 Z2736 85) 101),Z3880,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z71 65),(R u36 Z1831 36),(R u121 Z3143 121),Z4024⟩,⟨Z690,Z2170,Z3488,Z690⟩,⟨(R u85 Z1066 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3759,(R u85 Z1066 85)⟩,⟨Z1435,(R Z2802 u120 120),Z3922,Z1435⟩⟩,⟨⟨(R u36 Z157 36),(R u37 Z1907 37),(R Z3207 u122 122),Z4047⟩,⟨Z883,(R u108 (R u106 Z2265 106) 108),Z3525,Z883⟩,⟨(R u21 Z1130 21),Z2579,Z3789,(R u21 Z1130 21)⟩,⟨(R u32 Z1512 32),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3944,(R u32 Z1512 32)⟩⟩,⟨⟨Z459,(R u37 Z1974 37),Z3263,Z4130⟩,⟨Z936,(R u106 Z2368 106),Z3617,Z936⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2642,Z3854,(R u56 (R u32 Z1202 32) 56)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R u121 Z2940 121),(R Z3972 u79 79),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u36 Z1771 36),(R u108 Z3097 108),Z4004⟩,⟨(R (R (R Z587 u11 11) u16 16) u44 44),(R u57 Z2076 57),Z3339,Z4153⟩,⟨Z1036,Z2401,Z3680,Z1036⟩,⟨Z1331,Z2753,Z3884,Z1331⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3178,Z4028⟩,⟨(R (R (R Z747 u11 11) u16 16) u31 31),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3505,(R (R (R Z747 u11 11) u16 16) u31 31)⟩,⟨(R u21 Z1078 21),(R u57 Z2490 57),Z3763,(R u21 Z1078 21)⟩,⟨Z1447,(R u56 Z2812 56),Z3931,Z1447⟩⟩,⟨⟨Z175,Z1931,(R (R Z3232 u59 59) u64 64),Z4086⟩,⟨Z902,Z2325,Z3569,Z902⟩,⟨(R u85 Z1159 85),(R Z2591 u122 122),Z3817,(R u85 Z1159 85)⟩,⟨(R u32 Z1516 32),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3953,(R u32 Z1516 32)⟩⟩,⟨⟨Z471,(R u101 Z1995 101),Z3302,Z4134⟩,⟨(R u27 Z953 27),(R u106 Z2374 106),Z3632,(R u27 Z953 27)⟩,⟨Z1235,Z2646,Z3861,Z1235⟩,⟨(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R u121 Z2944 121),(R Z3976 u79 79),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1782,(R u57 Z3106 57),Z4011⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u121 (R u106 Z2100 106) 121),Z3432,Z4159⟩,⟨Z1040,Z2420,Z3721,Z1040⟩,⟨(R Z1339 u122 122),(R u56 Z2767 56),(R Z3897 u79 79),(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1890 101),(R (R Z3184 u58 58) u64 64),Z4033⟩,⟨(R u21 (R u1 Z836 1) 21),(R u108 Z2204 108),Z3512,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1085 21),Z2541,Z3776,(R u21 Z1085 21)⟩,⟨(R u85 Z1482 85),Z2824,Z3935,(R u85 Z1482 85)⟩⟩,⟨⟨Z333,(R u101 Z1941 101),Z3239,Z4098⟩,⟨Z920,Z2343,Z3575,Z920⟩,⟨Z1182,(R (R Z2615 u52 52) u59 59),Z3826,Z1182⟩,⟨Z1532,(R u57 Z2926 57),Z3958,Z1532⟩⟩,⟨⟨Z491,(R u56 (R u36 Z2017 36) 56),Z3317,Z4139⟩,⟨Z968,Z2385,Z3653,Z968⟩,⟨(R u121 Z1268 121),Z2688,Z3866,(R u121 Z1268 121)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u121 Z3028 121),Z3981,(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
