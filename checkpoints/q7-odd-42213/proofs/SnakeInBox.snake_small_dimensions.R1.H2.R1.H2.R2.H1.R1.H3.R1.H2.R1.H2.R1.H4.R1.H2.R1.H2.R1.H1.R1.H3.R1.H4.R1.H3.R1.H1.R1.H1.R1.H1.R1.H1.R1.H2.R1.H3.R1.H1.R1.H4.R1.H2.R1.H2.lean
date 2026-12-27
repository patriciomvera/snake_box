import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s2510930 : Store4 := (node (node (node (node (node (lf 155655) (lf 104465954128038) (lf 14832853149) (lf 3211529)) (node (lf 12147990677) (lf 516145) (lf 60480052543558) (lf 3178833)) (node (lf 56627600613383) (lf 745551) (lf 130307497500845) (lf 138548935098396)) (node (lf 7449485359) (lf 14027432081) (lf 2056315) (lf 16912449603))) (node (node (lf 882795696851353736) (lf 4094124083) (lf 52232909938719) (lf 3293473)) (node (lf 14631256219) (lf 13758963909) (lf 132506789404873) (lf 3178861)) (node (lf 97318121824421) (lf 6241755205) (lf 110621361574202983892762670) (lf 17046683678)) (node (lf 7583703087) (lf 1744981) (lf 68727732019261) (lf 15772319828))) (node (node (lf 13490266249) (lf 4094074925) (lf 1144036915530088654) (lf 3244331)) (node (lf 6375858207) (lf 56630687883271) (lf 8855486620552901755048) (lf 3309947)) (node (lf 385059) (lf 1695823) (lf 132507192107217) (lf 109962437656616)) (node (lf 132503030800529) (lf 47834259308566) (lf 69827243532351) (lf 131956697071716))) (node (node (lf 1812111379) (lf 1135011022429913260) (lf 55531981545509) (lf 3227973)) (node (lf 10773132750418941878306) (lf 43985364631620) (lf 62129722662957) (lf 138548129792016)) (node (lf 7315267629) (lf 16040845519) (lf 67076786634802) (lf 126455917625396)) (node (lf 32988906012708) (lf 16846135515) (lf 141304224751857) (lf 17046683755)))) (node (node (node (lf 548883) (lf 104465551376534) (lf 14832804045) (lf 3178773)) (node (lf 1237015) (lf 581699) (lf 131407277777063) (lf 3277149)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 12080021534)) (node (lf 4058562945784431820814) (lf 16174948497) (lf 8523833435) (lf 125357748158536))) (node (node (lf 2617434119) (lf 4501284810151336230938) (lf 69825364418591) (lf 3227941)) (node (lf 6241624093) (lf 125908377247941) (lf 128108608430249) (lf 3309933)) (node (lf 128104984289447) (lf 6241755149) (lf 140203907735727) (lf 13422362659)) (node (lf 62125695672361) (lf 50583239802900) (lf 68727664902204) (lf 139652204838996))) (node (node (lf 10537279629) (lf 8389107741) (lf 14899970256) (lf 3227955)) (node (lf 253969) (lf 118211393167559) (lf 1925227) (lf 9663963152)) (node (lf 876603) (lf 6375989319) (lf 9445818464107210014928) (lf 126455112319016)) (node (lf 1466419) (lf 122060220809366) (lf 69827176415294) (lf 15435915366))) (node (node (lf 1220629) (lf 8523341883) (lf 55531914428452) (lf 3162439)) (node (lf 11611218085) (lf 110514274869385) (lf 68726792429613) (lf 92369446043676)) (node (lf 7315234829) (lf 44535523123217) (lf 1859795) (lf 136351522422836)) (node (lf 846777897163571364) (lf 68725718605909) (lf 1157564759124410608) (lf 139654083887216)))) (node (node (node (lf 1351817) (lf 1515689) (lf 14832738461) (lf 3326229)) (node (lf 1761431) (lf 46734412161093) (lf 1044962122311188646) (lf 3244383)) (node (lf 1384489) (lf 1794255) (lf 62129856897071) (lf 14362001438)) (node (lf 16040468655) (lf 6107603027) (lf 17114833147) (lf 131954818023496))) (node (node (lf 40134925950983) (lf 12550824091) (lf 12913288357382577569822) (lf 3162407)) (node (lf 990895282651873428) (lf 1630279) (lf 136904835899593) (lf 3244399)) (node (lf 6789194545579406164104) (lf 14027432077) (lf 9372026984762365821102) (lf 15435874339)) (node (lf 7583703081) (lf 120960574963860) (lf 139104127525053) (lf 15772336214))) (node (node (lf 112711552966797) (lf 103916399665309) (lf 17181671632) (lf 3162431)) (node (lf 319523) (lf 117661570236615) (lf 1007723) (lf 109960827043856)) (node (lf 1925293) (lf 7449731087) (lf 9445818464106941382832) (lf 136350717116456)) (node (lf 11289668610479358230546) (lf 1794139) (lf 1153061709118554302) (lf 138553901154406))) (node (node (lf 1243022086335799314) (lf 69823216705567) (lf 1062977070778040484) (lf 3293511)) (node (lf 15369314469) (lf 1044945627757707400) (lf 139104396091621) (lf 116558702215196)) (node (lf 15906250925) (lf 12396716465226540220432) (lf 2039929) (lf 14227767363)) (node (lf 846777897163456660) (lf 51132995575837) (lf 3227907) (lf 846777897163456660)))) (node (node (node (lf 1613965) (lf 16711622837) (lf 139103053652125) (lf 3277079)) (node (lf 12349259924) (lf 11953868503918762827842) (lf 136904835916005) (lf 3162467)) (node (lf 26391030841380) (lf 1679437) (lf 69826438291503) (lf 1925150)) (node (lf 1450033) (lf 14430150867) (lf 17114816699) (lf 117661971955796))) (node (node (lf 1187977) (lf 4094124061) (lf 17114587351) (lf 3309863)) (node (lf 6375596059) (lf 56630687899719) (lf 136905372803241) (lf 3252619)) (node (lf 385069) (lf 15906611405) (lf 62129789829200) (lf 16912449571)) (node (lf 132503030849681) (lf 1761367) (lf 1139548160517701820) (lf 139652339056726))) (node (node (lf 936828446616682632) (lf 139100905971885) (lf 15504023779) (lf 3326271)) (node (lf 29140078370853) (lf 44535120453701) (lf 2056427) (lf 126453501706256)) (node (lf 128655344124076) (lf 16040730831) (lf 1007667) (lf 109963242962996)) (node (lf 33538661834789) (lf 6376087635) (lf 141304359002353) (lf 16643981419))) (node (node (lf 14295474325) (lf 17114325167) (lf 1892455) (lf 3244363)) (node (lf 15369412773) (lf 630851) (lf 139104396091565) (lf 10469859356)) (node (lf 15906218125) (lf 14027448465) (lf 17181909176) (lf 876611)) (node (lf 12819308695) (lf 12839352759550854397980) (lf 3318163) (lf 12819308695))))) (node (node (node (node (lf 286727) (lf 104465954128022) (lf 139103053766869) (lf 3227913)) (node (lf 14295474325) (lf 499761) (lf 60480052543526) (lf 3211601)) (node (lf 10846892702916925472774) (lf 876623) (lf 139104127393965) (lf 139648446742556)) (node (lf 4228243495) (lf 16174948553) (lf 8523849851) (lf 17046683715))) (node (node (lf 1543577607) (lf 8254890043) (lf 69825364451359) (lf 3326241)) (node (lf 1286173) (lf 125908377215173) (lf 132506789404841) (lf 3195245)) (node (lf 128104447402149) (lf 7315497029) (lf 140203907735783) (lf 11274616867)) (node (lf 62125695688721) (lf 51132995624981) (lf 68727731888189) (lf 131955623329876))) (node (node (lf 11342585993) (lf 4094074909) (lf 17248805085) (lf 3260715)) (node (lf 34636696870935) (lf 98530627489893313900199942) (lf 9150634525732254580904) (lf 3342715)) (node (lf 483375) (lf 5436465223) (lf 132507192074449) (lf 116559507521576)) (node (lf 797232803100295312) (lf 51682885550102) (lf 69826438225983) (lf 136354743648356))) (node (node (lf 3422724115) (lf 1135011022429847708) (lf 59930162274341) (lf 3260741)) (node (lf 10773348923201055662114) (lf 40136872591368) (lf 68727060930637) (lf 139647641436176)) (node (lf 4094009381) (lf 14966972559) (lf 2056419) (lf 12080472116)) (node (lf 32988906012692) (lf 14698569883) (lf 17249050873) (lf 17047576702)))) (node (node (node (lf 1161964990027153414) (lf 12416622761) (lf 16980353237) (lf 3227925)) (node (lf 47830836371475) (lf 680003) (lf 131407143297191) (lf 3293533)) (node (lf 15503532199) (lf 1695949) (lf 1957999) (lf 548894)) (node (lf 11879702695) (lf 8855378520966094717072) (lf 8523833403) (lf 126457259802696))) (node (node (lf 4764917767) (lf 12819341499) (lf 69825364353055) (lf 3260709)) (node (lf 3394471141484863324172) (lf 14295867589) (lf 136905372803301) (lf 3342701)) (node (lf 128104984289445) (lf 14027432133) (lf 140203773452495) (lf 14227767331)) (node (lf 7583703085) (lf 46734747664404) (lf 68727664771132) (lf 125358687682646))) (node (node (lf 95118293082253) (lf 68723570810925) (lf 17181688028) (lf 3277107)) (node (lf 237585) (lf 127007486189767) (lf 893035) (lf 92368640737296)) (node (lf 10994736881380318609442) (lf 7449731143) (lf 9445818464107210014896) (lf 11275165736)) (node (lf 3959857203) (lf 118211594469526) (lf 69826371108926) (lf 15772467302))) (node (node (lf 46731190509587) (lf 4228243487) (lf 59380406452260) (lf 3211591)) (node (lf 125905692598437) (lf 128107132035209) (lf 110016382146554406048989228) (lf 98966515908636)) (node (lf 3984766962290204639244) (lf 62127843418185) (lf 1859763) (lf 138550545711156)) (node (lf 846777897163571348) (lf 51133398294557) (lf 3162371) (lf 138555109113976)))) (node (node (node (lf 1613961) (lf 16711622825) (lf 16980353181) (lf 3162391)) (node (lf 12416376969) (lf 55530505183301) (lf 1071984270166769830) (lf 3277151)) (node (lf 26940786663461) (lf 1925327) (lf 69826572574799) (lf 15301640222)) (node (lf 12819226791) (lf 5704933395) (lf 16980599003) (lf 136352864600136))) (node (node (lf 40134926016521) (lf 16845856923) (lf 14967070935) (lf 3211559)) (node (lf 990895282651873420) (lf 47834058006599) (lf 136904835899561) (lf 3285391)) (node (lf 8560118009301034123428) (lf 14832738501) (lf 9372022478413690945710) (lf 876579)) (node (lf 62125695639569) (lf 117112082825364) (lf 1153060609606910172) (lf 131955757547606))) (node (node (lf 13825851535) (lf 139100906021045) (lf 1859683) (lf 3211583)) (node (lf 417827) (lf 126457663258823) (lf 1941739) (lf 116557896908816)) (node (lf 1532079) (lf 4058707078566841466894) (lf 9445818463007429755056) (lf 138549740404776)) (node (lf 1482931) (lf 6376104027) (lf 1153061709118423230) (lf 139653412798566))) (node (node (lf 1243039678521843730) (lf 69823216607263) (lf 1044961022799544484) (lf 3342663)) (node (lf 12148121765) (lf 1044949476249747592) (lf 132507057823949) (lf 117658213859356)) (node (lf 12684992677) (lf 14027448521) (lf 141303956185273) (lf 14362001475)) (node (lf 12819308723) (lf 68725718556701) (lf 3252619) (lf 12819308723)))) (node (node (node (lf 1351829) (lf 16711622825) (lf 9298154428528259072156) (lf 3293463)) (node (lf 101165137297544) (lf 11953940561512800755778) (lf 128108608659657) (lf 3228003)) (node (lf 22542538801160) (lf 5436448837) (lf 110621361578709332567834702) (lf 16107044894)) (node (lf 3288719401) (lf 14698586323) (lf 16846119099) (lf 125358553464916))) (node (node (lf 13490069641) (lf 8389107771) (lf 17114587343) (lf 3326247)) (node (lf 4228112407) (lf 47833655336967) (lf 132506789159081) (lf 3162491)) (node (lf 368675) (lf 14832738445) (lf 62129789829168) (lf 17046683683)) (node (lf 97318390276241) (lf 52232641372183) (lf 1153060608667254972) (lf 126459138850916))) (node (node (lf 936845489248256140) (lf 139100905971869) (lf 1876069) (lf 3350935)) (node (lf 55528357437477) (lf 40136939708425) (lf 1941613) (lf 15771762704)) (node (lf 1417261) (lf 14966972615) (lf 811091) (lf 116560312827956)) (node (lf 33538661834773) (lf 8255168603) (lf 17249067261) (lf 16644923512))) (node (node (lf 1482901) (lf 139650796044462) (lf 61029808365639) (lf 3260747)) (node (lf 1368103) (lf 745549) (lf 132507057627309) (lf 15771861020)) (node (lf 1433647) (lf 14027432137) (lf 16712007864) (lf 1925187)) (node (lf 12416508055) (lf 12839492372788972978204) (lf 3326211) (lf 12416508055))))) (node (node (node (node (lf 548871) (lf 101167016493206) (lf 121510733455517) (lf 3293449)) (node (lf 117110136348821) (lf 4161241136) (lf 56631426072614) (lf 3178845)) (node (lf 10847144907794593103878) (lf 745539) (lf 8855504637150434525356) (lf 286750)) (node (lf 7449468967) (lf 14027399313) (lf 8389615707) (lf 116561655005256))) (node (node (lf 2617319431) (lf 4228341811) (lf 69825364418639) (lf 3178789)) (node (lf 4093878293) (lf 14295834821) (lf 136904835915977) (lf 3244397)) (node (lf 101716705222823) (lf 5167947789) (lf 132507192058063) (lf 12080021539)) (node (lf 3288703017) (lf 51132995510293) (lf 68726792364093) (lf 136353669906516))) (node (node (lf 13490069641) (lf 8389107765) (lf 17248788689) (lf 3309867)) (node (lf 2080612369) (lf 98531217785703672605851654) (lf 9150666052579047833768) (lf 85771570872336)) (node (lf 876591) (lf 6376005711) (lf 141303419363537) (lf 117659019165736)) (node (lf 1080961229026328744) (lf 122609976533143) (lf 69827176546398) (lf 138553766936676))) (node (node (lf 1812127763) (lf 1564735) (lf 59380406698052) (lf 3293509)) (node (lf 10773348927599370608674) (lf 43985364631560) (lf 68727060930605) (lf 10469228572)) (node (lf 7315234853) (lf 1712209) (lf 2056403) (lf 15772057652)) (node (lf 29140413874196) (lf 9224371956933029675162) (lf 17249050865) (lf 136355548954736)))) (node (node (node (lf 1155209) (lf 1515701) (lf 14832803997) (lf 3277077)) (node (lf 47830836371463) (lf 811075) (lf 1071984270166999238) (lf 3342685)) (node (lf 15503581351) (lf 1794253) (lf 69826572574823) (lf 13422362654)) (node (lf 12819243183) (lf 1728595) (lf 8255135803) (lf 13422649416))) (node (node (lf 4765048839) (lf 12685107355) (lf 12913288357382577635406) (lf 3309861)) (node (lf 121508719730837) (lf 15369609413) (lf 132506789388489) (lf 3162479)) (node (lf 128105521225897) (lf 14832771277) (lf 140203773452463) (lf 14362001443)) (node (lf 62125695672337) (lf 50583239688212) (lf 563017030879117372) (lf 126458199326806))) (node (node (lf 112710479126669) (lf 68723570810909) (lf 140752388325584) (lf 3309875)) (node (lf 158331687895056) (lf 127008023060679) (lf 909419) (lf 98965710602256)) (node (lf 1433773) (lf 5302181903) (lf 8892402629997261095088) (lf 15771959336)) (node (lf 3557187603) (lf 122060220711062) (lf 141304358985967) (lf 131956831289446))) (node (node (lf 46732801122323) (lf 8523341871) (lf 130307766132933) (lf 3227975)) (node (lf 12148088997) (lf 1044949476249747652) (lf 110016824881924623630434348) (lf 10469531676)) (node (lf 11879686309) (lf 62127843385361) (lf 1728691) (lf 139650057355316)) (node (lf 828761849185206420) (lf 68725718605853) (lf 3187075) (lf 139654620758136)))) (node (node (node (lf 1220749) (lf 2039993) (lf 121510330736797) (lf 3211543)) (node (lf 101165137297544) (lf 55531042054213) (lf 1071983720075411622) (lf 3293535)) (node (lf 22542605918217) (lf 1925339) (lf 69826572574767) (lf 15435874334)) (node (lf 16040452263) (lf 6107619411) (lf 16980598971) (lf 138551887888456))) (node (node (lf 1188972292932182022) (lf 1548349) (lf 17114587355) (lf 3227943)) (node (lf 990895282651824268) (lf 56630151028807) (lf 128108474212521) (lf 3309935)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 1974385) (lf 1925155)) (node (lf 7583703057) (lf 990909030104334484) (lf 1153060609606910140) (lf 136353804124246))) (node (node (lf 1187857) (lf 139100906021021) (lf 6913040483) (lf 3277119)) (node (lf 811043) (lf 126458200178887) (lf 1958123) (lf 117657408552976)) (node (lf 1925295) (lf 14027448519) (lf 1007715) (lf 139649252048936)) (node (lf 1532083) (lf 8255152219) (lf 1153061708313116862) (lf 16107044971))) (node (node (lf 1286293) (lf 11732696719070832476190) (lf 1062975421309026468) (lf 3162443)) (node (lf 125906229502117) (lf 1044949476249731208) (lf 132507057823917) (lf 125354795368476)) (node (lf 15906218149) (lf 114912858284177) (lf 17181909224) (lf 15301640259)) (node (lf 12416606359) (lf 68725718491165) (lf 3260675) (lf 12416606359)))) (node (node (node (lf 1613973) (lf 1531963) (lf 1826911) (lf 3326231)) (node (lf 12349259912) (lf 117111747322053) (lf 128108608659625) (lf 3309923)) (node (lf 26391030841352) (lf 6241787981) (lf 110620845065368920025317422) (lf 16643981342)) (node (lf 26941189333009) (lf 14698602707) (lf 2072701) (lf 126458065109076))) (node (node (lf 1384585) (lf 68723570860085) (lf 140202699612375) (lf 3162411)) (node (lf 6375596055) (lf 56629748359175) (lf 136904835670185) (lf 3187075)) (node (lf 483373) (lf 15906480269) (lf 62129789599792) (lf 98967321215016)) (node (lf 132503030833321) (lf 51682885648454) (lf 2089087) (lf 15301697636))) (node (node (lf 936845489248239752) (lf 139100905906333) (lf 59930162520133) (lf 3178821)) (node (lf 55528894308389) (lf 44535120453641) (lf 68727060930661) (lf 131951059927056)) (node (lf 3288703013) (lf 16040714439) (lf 811059) (lf 117659824472116)) (node (lf 29140480991253) (lf 4501428942933745877018) (lf 17249067257) (lf 16912449643))) (node (node (lf 1745045) (lf 4228358193) (lf 56631493189671) (lf 3293515)) (node (lf 25841275035655) (lf 876621) (lf 139104127590605) (lf 131951865233436)) (node (lf 3288719399) (lf 114912724066449) (lf 140754200363192) (lf 16107044931)) (node (lf 12013854871) (lf 14832853205) (lf 3350935) (lf 12013854871))))) (node (node (node (node (lf 286739) (lf 104465954029718) (lf 139103053766813) (lf 3326217)) (node (lf 14295670933) (lf 565315) (lf 60480052314150) (lf 3244381)) (node (lf 11745435815) (lf 876635) (lf 9298240007368015970476) (lf 11274616862)) (node (lf 7449600047) (lf 132505178546321) (lf 8389615675) (lf 117661166649416))) (node (node (lf 4764803079) (lf 8254906427) (lf 52232641437727) (lf 3195173)) (node (lf 6241361941) (lf 15369576645) (lf 136904835915945) (lf 3260781)) (node (lf 97318121824393) (lf 7315628109) (lf 140203907735759) (lf 548899)) (node (lf 26941055115281) (lf 50583239802948) (lf 68727664902236) (lf 138552693194836))) (node (node (lf 13490266249) (lf 8389107757) (lf 140752388325584) (lf 3326251)) (node (lf 253981) (lf 98531217821735768159698950) (lf 9150666052578913616040) (lf 9663922192)) (node (lf 483363) (lf 7449747535) (lf 141303419314353) (lf 125355600674856)) (node (lf 1080961229026328720) (lf 122060220809414) (lf 69827176546366) (lf 139653278580836))) (node (node (lf 3422740499) (lf 4228341791) (lf 59380406698020) (lf 3342661)) (node (lf 99517413531813) (lf 43985364615176) (lf 68726792429645) (lf 10469269532)) (node (lf 7315365933) (lf 62127843434569) (lf 2056371) (lf 131953475846196)) (node (lf 32988905898004) (lf 1810525) (lf 17249018097) (lf 138554572243056)))) (node (node (node (lf 1220745) (lf 16711622837) (lf 16980353229) (lf 3293461)) (node (lf 1252017190627065862) (lf 1613893) (lf 1071984270166999206) (lf 3211615)) (node (lf 126455515512999) (lf 1925325) (lf 62129856897103) (lf 14227767326)) (node (lf 11879702671) (lf 5839167571) (lf 114248139091603012690067514) (lf 15772221512))) (node (node (lf 1122313) (lf 12819325083) (lf 12913148743045081579550) (lf 3326245)) (node (lf 990878240020267148) (lf 15369674949) (lf 132506789388457) (lf 3211631)) (node (lf 128104984289417) (lf 15906513101) (lf 8855513644349823500462) (lf 15301640227)) (node (lf 3288670225) (lf 120960574963908) (lf 68726725247036) (lf 14362173526))) (node (node (lf 13758603405) (lf 95509714816837451367415836) (lf 17181688016) (lf 3195197)) (node (lf 303139) (lf 127008023109831) (lf 876643) (lf 9664225296)) (node (lf 1532077) (lf 7449862223) (lf 9445818464107209818288) (lf 131952670539816)) (node (lf 3959840787) (lf 999917328870719638) (lf 1153061709118554334) (lf 136354877866086))) (node (node (lf 46732801187861) (lf 8523341855) (lf 1062977070778040516) (lf 3260743)) (node (lf 125906229469349) (lf 936859236700815496) (lf 110016824868412175078228012) (lf 109961632350236)) (node (lf 12685025453) (lf 12396576851988690042896) (lf 137454121795762) (lf 13422362691)) (node (lf 846776247694688404) (lf 68725718556749) (lf 3195139) (lf 139654889193596)))) (node (node (node (lf 1351821) (lf 12416622761) (lf 139103053717661) (lf 3227927)) (node (lf 10067542152) (lf 55531042086981) (lf 132506789404901) (lf 3318163)) (node (lf 26940786647049) (lf 128657491869900) (lf 69826438291535) (lf 876574)) (node (lf 16040583343) (lf 5839151123) (lf 17114816731) (lf 139651399532616))) (node (node (lf 1188989885118226438) (lf 4094124085) (lf 14967038159) (lf 3260711)) (node (lf 2080595991) (lf 43435608825863) (lf 136905372803273) (lf 3342703)) (node (lf 8560118009301034123400) (lf 13758931085) (lf 62129856946225) (lf 16107044899)) (node (lf 132503030849705) (lf 120960574849172) (lf 1153060609606779068) (lf 138552827412566))) (node (node (lf 5435957257) (lf 103915996946589) (lf 106993846205060452603936802) (lf 3309887)) (node (lf 1351717) (lf 1646665) (lf 1925347) (lf 125353990062096)) (node (lf 1925307) (lf 14966989007) (lf 1007699) (lf 12080144436)) (node (lf 1482805) (lf 6241869851) (lf 1148555359906676926) (lf 16108052592))) (node (node (lf 12147990677) (lf 17114325179) (lf 1062977070777794724) (lf 3195211)) (node (lf 15369347237) (lf 647245) (lf 139104396091597) (lf 126454307012636)) (node (lf 15906349229) (lf 16174948559) (lf 140754200363192) (lf 15435874371)) (node (lf 12819308711) (lf 12839492372788973043788) (lf 3293443) (lf 12819308711)))) (node (node (node (lf 1613989) (lf 4228358203) (lf 69825364451415) (lf 3244321)) (node (lf 12349243528) (lf 125907840344261) (lf 136905372803303) (lf 3342691)) (node (lf 26391030824968) (lf 7315529805) (lf 110621361578709332567638062) (lf 16912449566)) (node (lf 62125695688745) (lf 119861130461395) (lf 68727732019293) (lf 14227955796))) (node (node (lf 1646729) (lf 68723570860061) (lf 140202699579599) (lf 3195179)) (node (lf 6375596047) (lf 56630687948871) (lf 9150666052579048063144) (lf 3219847)) (node (lf 876589) (lf 8707854109071898083468) (lf 62129655382064) (lf 11274838056)) (node (lf 132503030833297) (lf 51682885648406) (lf 69827243663455) (lf 15772450916))) (node (node (lf 1543675923) (lf 851282596235411612) (lf 59930162520101) (lf 3195205)) (node (lf 55528894341157) (lf 44535120437257) (lf 62129722662989) (lf 136349106503696)) (node (lf 4094042157) (lf 13893165199) (lf 679987) (lf 125356405981236)) (node (lf 33538661720085) (lf 14967087323) (lf 17249067249) (lf 16913358972))) (node (node (lf 14295670933) (lf 516157) (lf 61029808136231) (lf 3342667)) (node (lf 56628003282983) (lf 647235) (lf 139104127590573) (lf 136349911810076)) (node (lf 4228259887) (lf 16174948557) (lf 140754200363192) (lf 16643981379)) (node (lf 12819161239) (lf 16980353243) (lf 3178761) (lf 12819161239))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef22c7c4d10b1d 0x95c0f847f18572 0x80a079c08101e6 0x3b40f847f383a6) (w 0x160c2e447f58102 0x1fe61c783be8fef 0x1fee2d38557074d 0xf1a3fec5570b91)) (q (w 0xae41e147ff887e 0x200e2b5848e9003 0x173a402c50d0b8d 0x741d848078aca) (w 0x202e1cd8809875e 0x2bc05a822d0141 0x203e2af83be901b 0x20462d985650761))) (q (q (w 0xea2409c5910b65 0x160c2d54815871e 0x10dc16483cc902f 0x18de35986369033) (w 0x1d9c3b584f10ebd 0x207622a84809037 0x204a40fc07f0761 0x1afc33b482189e2)) (q (w 0x1a9e35986a69047 0x16da412c383088d 0x8643a848278b22 0x9642db4829842e) (w 0x11a2415c5db0b22 0xb341e5482d8ab6 0x20c62ab85c4905f 0x86c3b44833877a)))) (q (q (q (w 0x16d2414c8290e7a 0x1efc0ac48358b22 0x209a41bc0e701de 0x185404748398bb6) (w 0x20ee25b857e8c2b 0x20f6375807f0de1 0x114241fc29d076d 0x13c42dd48418706)) (q (w 0x17e62fc861a9087 0xc2432286970cf9 0x14a40ac461b8296 0xd341a88832908b) (w 0xd4607381f0869b 0x191e0a585fd0c8d 0x11a2419c3990761 0x96c2db48478aba))) (q (q (w 0x1dc03c875a9093 0x105c1d8483d907a 0x21360e981ea9097 0x213e10682110e79) (w 0x185e30b86b90d21 0x56230ec5fd0c39 0x8443a5469182da 0x214e27b85ba90a3)) (q (w 0x96c0f548558832 0x216613b815890af 0x172242dc4db0b75 0x15b4102485d8b12) (w 0x21862c983e490bf 0x52a431c55f0755 0x104c42446458c8a 0x14ce1ae853290cb))))) (q (q (q (q (w 0xd6c1ef8333062d 0xefa199c44f08a2 0x74c42b48678ffa 0x20fe20a883e90af) (w 0x1bcc434c0c70e21 0x21b6022809690d7 0xeca437c02f013d 0x91440b4871855e)) (q (w 0x21d606e81e090e7 0x27a43bc0690135 0x157c0f1487980ea 0xc2441186ae90f7) (w 0x173a43fc51d10fb 0x1ae42f848818b22 0x221600586411107 0x11bc23981750a0d))) (q (q (w 0x94c12c815882eb 0x2c441867884a7 0x1ae433c48838612 0x22262aa8466910f) (w 0x11ba445c1d303d9 0x8d40f5488d89fa 0x95412e8158911f 0x224e06e84689123)) (q (w 0x11922fdc5fd0bf5 0x22561d385fd8ab6 0x15ba44bc17302b1 0xe742cd889983aa) (w 0x226e01d82f48b37 0x56244ec0dd0231 0x160c2d3489f83aa 0x228e03783a89143)))) (q (q (q (w 0x5c62a881710a91 0x562452c5490a12 0x13942d448a78b32 0xe9a455c2451153) (w 0x17c400548ad852a 0x13743c845f18be6 0xa543af45f38f12 0x191c35b48af8eb2)) (q (w 0x22ce19185a69163 0x56245ac1d303d1 0x22140a541098212 0x3d607a88b4910b) (w 0x78a45bc20f1115 0x19040a548b98ab2 0x22ee2aa84648c83 0x56233cc6790611))) (q (q (w 0x16aa128c25704a2 0x22fe1d388bd8aae 0x7aa460c1b11139 0x5cc0f548c38036) (w 0x231e02480b4918b 0x11c2464c20f1169 0x15642e448cb89fe 0x17b42f5800a919b)) (q (w 0x17b626c88a68bd7 0x1c22453c26f0e21 0x16442e848cf84de 0x147413488b091a3) (w 0x22c62e285c9030e 0x1c3a469c26f0e19 0xabc23948d584de 0x236612285a891af)))))) (q (q (q (q (q (w 0x16aa02dc04b00b5 0x23760f188db8ab2 0x1c2246fc2af076d 0x8542bd48e1818e) (w 0x2396034809891c7 0x78a473c03900b1 0x9bc2e448e980de 0x23b626e85a691d7)) (q (w 0xf22477c21b0af5 0x8c42b748f18732 0x9bc3fb42318466 0xc24411868e8467) (w 0x23ce02488e69047 0x27a47ac22d04c1 0x2241e048f7808e 0x175c2c085aa91f3))) (q (q (w 0x23f601e809e91f7 0x98a47fc2190af5 0x8542be490182e6 0x240e14783b68afb) (w 0x23aa482c3550891 0x157423348eb8852 0xfcc40a490783ca 0x1202485c06f1213)) (q (w 0x1712486c3c10ab6 0xfcc1d4490f8a1a 0x12fe1c184be9223 0x127c2bbc5e70aed) (w 0x5340a7827a9227 0x245622c8490829f 0xf1a48bc52d02b1 0x230c4644919886e)))) (q (q (q (w 0x10cc1e348c983a6 0x148c3b3491b873a 0x247e1478474923b 0x120a490c36d0d99) (w 0x1afc32f492388aa 0x249606b81f08cbf 0x249e28b85190c35 0x15ea494c459091d)) (q (w 0x64c087492b894a 0x24b604882050406 0x7b2497c50d0905 0x24c604f80118022) (w 0x1554240493380f6 0x103c1bd8450926b 0x24e616c83a6926f 0xeaa49dc5830b89))) (q (q (w 0x24f616b838f115e 0x113a49fc377089d 0x11424a0c377086e 0x100422549438822) (w 0xfc43c49458866 0x252626e85a8928f 0x1c7a4a5c4dd08d5 0x1edc4a6c7ef0852)) (q (w 0x2740078098929f 0x254e24c857a92a3 0x7b40f5822b1201 0x255603b81f09203) (w 0xcc4abc36d05cd 0x256e158849092b3 0x16d24aec0691249 0x14343ce495f89e2))))) (q (q (q (q (w 0xae41e049618f46 0x1a460c6869092c7 0x1fe24b2c07f0765 0xe644b249678852) (w 0x25ae197845092d3 0xf322fdc5fb0015 0xcc173496d8872 0x1c644b387b092df)) (q (w 0x258a4b3c0890122 0x8ac13d4971871e 0x14a4291810e92e7 0x21624bac5d10402) (w 0x3e40f6485984f2 0x25e61b2844e92ef 0x17444bdc1950401 0x8124bec59104f2))) (q (q (w 0x64e0e987f30326 0x25ca4bfc59502b2 0x7b24b9c7f30326 0x10e41e448c5918a) (w 0x3ec13282069303 0x143429d49838b96 0x249611a8924930b 0x261e0d881af0db9)) (q (w 0x262612483f3102d 0x1fca4c5c36d0a7d 0x1154242498d90b2 0x23aa4c8c2b9131f) (w 0x25cc0f549938b06 0x25f4129497383a6 0x102c1d8499583a6 0x266620e844a932f)))) (q (q (q (w 0x12324cdc06f1221 0x4c1d9499d88b2 0x26862c185c6933f 0x17542e985290bd9) (w 0x1f4412486f69347 0xc244438660934b 0x7c0f648878536 0x102c40f83b70ada)) (q (w 0x158c23a49a780fe 0xa543e249a98b66 0x135429749ab8f2a 0x14c626a85308a5f) (w 0x141a282c4d30a09 0x134c284450789a6 0x14ce26a85328a13 0x13ba41dc5e71075))) (q (q (w 0x132c27644ef8996 0x13ae26584ea89db 0x412081c0d10205 0x34c0e8410581a2) (w 0xa6e143829a83a3 0xb1a161c2890585 0xa2416242c78512 0x38606780e0858b)) (q (w 0xa6228fc4cd0a3d 0x13342904299850e 0x146e266851a8a43 0x115a28ec4cd0a39) (w 0x33c0714457899e 0x39606780e481c7 0xd32464c20f1191 0x1334493434d884a))))))) (q (q (q (q (q (q (w 0x17de2fb800a924f 0x2a2f7c5ef0015 0x18f40a5400b8bea 0x18f631f814a8beb) (w 0x7420a5c6430295 0x192c0e8463f8c92 0x74632681d08c87 0xc22324c6750611)) (q (w 0x19ec184464b8cee 0x19d633e83088c9b 0x115a184c67f0611 0x1a7c22b46778d36) (w 0x19f634e84568cf7 0x163a22bc69908ad 0x1b042c7467f8d86 0x163e35d858e8d33))) (q (q (w 0x184a328c6bd0ca1 0x1af431846138d7a 0x19a635e86688c63 0x17d234dc6bd0d59) (w 0x1af432445f58d7a 0x115e35e84568c93 0x189a2c7c6bd0b1d 0x1afc32746278d7e)) (q (w 0x1a7635f86a28c9f 0x18f22f7c6bf0bdd 0x1afc325463d8d7e 0x180e35c86028c97) (w 0x18a2305c6b90c15 0x1ae431a46298d72 0x198635c86608c6b 0x18fa336c6b90cd9)))) (q (q (q (w 0x1ae433b463f8d72 0x18ae359862a8cef 0x19ba331c6b30cc5 0x1acc005466f8d66) (w 0x52e359814a8017 0x1812326c6b30c99 0x1a5c30746058d2e 0x188634b86208c1f)) (q (w 0x19c2332c6970cc9 0x1a5c34546718d2e 0x1a5634b86948d17 0x19d22fbc6970bed) (w 0x196c32c46758d2e 0x18be32d862e8cb3 0x181a31dc65b0c75 0x196c30846078cb6))) (q (q (w 0x188e32d86228c23 0x19f232dc0d50cf5 0x35422b467b81aa 0x19de06a867688af) (w 0x11d233ec0dd120d 0x374235469789b6 0x1a8e42381e08d3f 0xa941db46ad81ba)) (q (w 0x1c0235cc40b0d67 0x221235dc243048a 0x1af60f181cd0396 0xe0c25682a305e9) (w 0x1b063ed83168d7f 0x12b41c182a705e9 0x211e08584908d87 0x1522480c9010401))))) (q (q (q (q (w 0x248a483c4f306fe 0x16da4c1c50d1306 0x26be28289ad82ee 0xec41db83350aca) (w 0x71a4d8c40b1022 0x98c0f549b3831a 0x98e2b38599118a 0xeaa4dac8590405)) (q (w 0x13744c549b780de 0xbca4ddc1b51373 0x1d824dec3830976 0x17c24dfc7590572) (w 0xefc1e183970576 0x109c21086749383 0x1d9c28687609387 0x1f1c14a8796938b))) (q (q (w 0x272607681ec938f 0x92437549cb83a6 0x26bc2d949cd848a 0x273e1bb8446935f) (w 0x9dc34849d18876 0x200c09b81350402 0x274e08585230946 0x21d24eac10b091d)) (q (w 0xa624ebc9490ab2 0x5c05a49d98cba 0x15542d349db83e2 0xe4444149dd88ce) (w 0x35c23448838726 0xe9c034855b03e2 0x218c0f149df875a 0x3fc080888493c3)))) (q (q (q (w 0x27962c885d293c7 0x159c0f4c8c303d1 0x10742e748c38b6e 0x133429d49e78a16) (w 0x33c08c49e98996 0x1aa427749eb81a2 0x1a41d549ed8cea 0x1184082811893df)) (q (w 0x27ce1f3885a93e3 0x15824fac3390a09 0x10742e449f788ba 0x27ee286848093f3) (w 0x1f8c18b49fd88aa 0x28061f383a893ff 0x1722501c4db0a71 0x119c3974a0584e2))) (q (q (w 0x2ca503c0cf01aa 0x137423240b38142 0x13442d487dc9413 0x160c4a44a0b8996) (w 0x283e26885a6941b 0x8fc508c5870b55 0x5fc0c085c6847f 0xa2c14383a69427)) (q (w 0x5fc0c085ca942b 0x192435084ec82ff 0x28660b08a178996 0x13b2340c6490d01) (w 0x17644404a1b82c2 0x287e2678466943b 0x1582507c4cb141d 0x33c08d4a2188aa)))))) (q (q (q (q (q (w 0xa5c44a4a2381a2 0x8ec5084a2589ce 0xc6c45d85a6944f 0xac2424a2989ce) (w 0x6040be89229457 0x28be22a8466945b 0xea41d682971105 0xd3c2404a31942a)) (q (w 0x28ae0148a2a9467 0x119251ac5230aa1 0xc9c2354a3788aa 0x159c2db4a398642) (w 0x191c3554a3b83de 0x171251ec4cb1436 0x172251fc4d1099a 0x1192520c2690b16))) (q (q (w 0xe1c2a64a43864e 0x2916166848c8a9b 0x1c6a523c5230942 0x96c3724a498bb2) (w 0x287e2658a1e9497 0x29362cf845f0ac1 0x1582527c8bb0b51 0x2141da4a518746)) (q (w 0x10741e640858732 0xc6c18f889494a7 0x294e1588a5294ab 0x1192358c6b10a39) (w 0x171a52bc4cb099e 0x149c4404a598b16 0x96427c883494b7 0x297607d8208906b)))) (q (q (q (w 0x1fea52fc26f0e25 0x13aa530c31b063e 0x2212531c6750d52 0x6943224885848e) (w 0x1ec418b4a658336 0x195632a827494cf 0x176441a88590ba5 0xe441d348358b22)) (q (w 0x29ae13d820094d3 0x28ea536c0fd0239 0x8d445f4a3b84b6 0xec17949df93be) (w 0x4c1764387870e 0x65c2974a6f85e6 0x29ce4f2888114e3 0xec150837d05dd))) (q (q (w 0xa8629388a48077 0x1192519c2b51465 0x1dc253ac29309ce 0xb41614a77942a) (w 0x29e6063871c8587 0x29ee1a383430901 0xf1a53ec0d703d9 0x5940704a7f887a)) (q (w 0x2a0e28584829503 0xf161ad83c505a1 0x2a162fa86a109d5 0x2a1e0058619011d) (w 0x113a544c089040d 0x143429c4a8b86e6 0x2a3e286893a951b 0x15e2548c5e30af1))))) (q (q (q (q (w 0x137429d4a938bba 0xfc03d809e952b 0x2a662f28548952f 0xef254dc5e50b65) (w 0x102c1db4a9d883a 0x2a8627885b2953f 0x277a551c46d135d 0x137452749df852a)) (q (w 0x2a9e14a82e2954b 0xf22552c2451549 0xe404f4aa98122 0x143c15a84809557) (w 0x2abe28685ca955b 0x2ac62f5865d0535 0xd2c28a858b0c35 0x2ace1de85cb0b92))) (q (q (w 0x25ea55ac45908e1 0x144c2e2497b832e 0xd361a68352956f 0xeba1a9c5130566) (w 0xe641d74ab9851e 0x174c4bd85ec9577 0x11a24bdc8590baa 0xa8c1d74abd852a)) (q (w 0x2b061c18552957f 0x3d2561c0691189 0x2044bb40f584ae 0x2b162fe83aa8103) (w 0xea2563c383089d 0x275a1ecc3d307b2 0xf443c4ac9848a 0x2b361d587709597)))) (q (q (q (w 0x1132359c0830d65 0x2b462f28acf8712 0x2b4e29582cb0919 0x112256ac5230b9d) (w 0x10dc4824ad786ca 0x2b66027880c920b 0x112256dc02f05c5 0xf0256ec43706e6)) (q (w 0x2b6a56fc28b0512 0xc5a56dc2870512 0x10ec2ea4ae186ee 0x2b6c3b74ae38a4e) (w 0xa241714ae5807e 0xa1c4494ae7850e 0x160c2b04ae9851a 0x2bb6023809a95d7))) (q (q (w 0x25a577c37f15c1 0x3603a80b5001a 0xf22578c379089d 0x10c04a4af393f2) (w 0x2bbe3bd8aee95eb 0x15d257bc49f0ae9 0x10241db4af98932 0x2bf6017809695f7)) (q (w 0x15d22d0c5a108c9 0x2ba439f4aff8bce 0x2a7c23685749603 0x29c42e9446d9022) (w 0x90c0f14b038b9e 0x212e03c884a960b 0x27bc04b4b078732 0x16da4f7c2870516)))))))) (q (q (q (q (q (q (q (w 0x104c2254b098aca 0x2c361bd84489617 0x16cc228859315dd 0xeda577c5e509e2) (w 0x1dec18b4b0f8546 0x1b0e01f86c29623 0x2b7a589c1790a0d 0x22404b4b158112)) (q (w 0x21862198860962f 0x2b3258cc43b1621 0x2c42566c06900fe 0xf9258dc433086e) (w 0x2baa1f2c4350b2e 0x114258ec28d0516 0x15942d94b1f8656 0x2c86195832f075e))) (q (q (w 0x22a2591c03f05dd 0xdb429e48a9848e 0xa242404b25836a 0x15e2593c50d051a) (w 0x6c429e4b298436 0x2cb612285ae9657 0x262597c24503c1 0x96c421409980ee)) (q (w 0x2cce06b84769663 0xbca59ac1110985 0xb4c1e342cb8596 0xe7458d83c8966f) (w 0x2cee07d811c9673 0x2c4259ec39d0791 0xbc41aa837b1672 0x2cfe048803f05ea)))) (q (q (q (w 0xf3259cc0911671 0x2ce4588835506ae 0x23cc3764b398122 0x2b9c01989b70d9e) (w 0x3c407c873f0eae 0xe641af84730ee2 0xa2c1e483cd0ad2 0x2cfc3b78091050e)) (q (w 0xebc3b849b79636 0xe741e483df13de 0x24459c89b71622 0x2c6e20483ae936f) (w 0x27bc3b84b398732 0x2b6c04889b71672 0x1c2a4dbcb3f0ede 0xa241e083bd017a))) (q (q (w 0x26de4db87730516 0x2c5a56dc38305e9 0xa2c5664b1780d2 0x23941d54acd850e) (w 0x2cfe03e83b29673 0x1dca5a0c7710732 0xa2404480910782 0x9bc3854b438516)) (q (w 0x16e426d853e8e17 0x2d0457289ee968b 0x2b9603e809693df 0x9941424b41807e) (w 0x2b9c0178ae4968f 0x1122572cb410ede 0xbc573876f05d6 0xf9c034841d012e))))) (q (q (q (q (w 0x1dc453b83ab077a 0xa244f7877315ca 0x2d0c4db82870516 0x10c430b808e85d7) (w 0xc14004800505fe 0xbfe2f288428013 0x164427885d90b65 0x84458087568c2f)) (q (w 0x6bc08f49b7841a 0x29de2b6820293df 0x272572c2450d59 0x2ba439f8211007a) (w 0x244573c2eb0eea 0xebe20583ae95d3 0x102c580c5db1025 0x2d26108809c9683))) (q (q (w 0x2ba43b98b1515cd 0x2ba6085820495cf 0x11a258ac07f03d9 0xa341438acd14fa) (w 0x8340e982eb0eea 0x2c52175cae70eae 0x7404d4acd803e 0x6641424ae78026)) (q (w 0x10742244b4b84ca 0xcd421a8b18969b 0x164417588130ba6 0xabc4db87749633) (w 0x1f4009809f05d6 0x12c44714b4f85d6 0x2d4e023809c96a3 0xbac009801d013d)))) (q (q (q (w 0x2d5e008809a96ab 0x2d525acc4390b9d 0x10ec52d49b7936e 0xe9c1f38aee94b7) (w 0x2d3c3b8828b050e 0xa123bac9b70eea 0x77c2fa8561044e 0x41408c80d903ba)) (q (w 0xa3400287790e4e 0xa1c1d582110e7e 0x1dc45aa820d0eae 0x2bbe318828b169e) (w 0x4e428a84ef0a75 0x26dc17c8b2715de 0x2d54108873f0362 0x2c6412e885895df))) (q (q (w 0x2bbc3c185db1072 0x1a2435387750efa 0x1dec3c083fb0d0a 0xe9c1f3830505f2) (w 0xa1c1d5806f0dda 0x2d5410687570516 0x2c42182cb4f0ee2 0x2414224839d0656)) (q (w 0xbac4b684391302 0xef405d800885d7 0x1e0c175877315be 0xa1c1d383e70512) (w 0x2d3c3b88b430516 0x1d5c1828245050a 0x412004cb55041a 0x190408c86a78c6a)))))) (q (q (q (q (q (w 0x9a459381dd1152 0x2458e858304da 0x1de439381b1050a 0xeac108873f000a) (w 0xa2c5a78771050e 0x8343ab8305048a 0x694542400596aa 0x16a438582850336)) (q (w 0x1c9c58e85830396 0x84439f82f90ef2 0x1d5c1828245136e 0xbe60028b55041a) (w 0xef41c4841d0899 0xbac0d787730d9e 0xbe43c180090bbe 0xf9c5a180050efa))) (q (q (w 0xa1c1458289074e 0x1dc45aa82110e7e 0x82c0f54005969e 0x82c077888a8013) (w 0x12a4020813485d7 0xc2c1bb82a08083 0x1e8418b42a18bbe 0xc16437811c85f3)) (q (w 0xf02367c1910a61 0xf4c18446ed871e 0x148c249470b864e 0x1de600f846e8eeb) (w 0x120424281850205 0x21be22c88468efb 0x2182482c06d0bf5 0x2342430c3ff073a)))) (q (q (q (w 0x8ac0ac496d90b2 0x26de2db85b302ee 0x4c256fc7d7062d 0x29fa577c01b001e) (w 0x92c2d54a7f873a 0x78c0e68a869623 0x2441e64a87874a 0x2c7628084749633)) (q (w 0x2a12437c49d10dd 0x16a41938a4d02ca 0x5942d74a858b56 0x982593c24b03c2) (w 0x12125a1c14d02a6 0x34c5974b4f8572 0x19d434c4b2f819e 0x2d6e0d889ea96ab))) (q (q (w 0x2d760e9807b12ed 0xea25afc16f0261 0x3445a74ac39586 0x83c5494b4f81aa) (w 0x129c5ad872296c3 0x24be497873096c7 0x15e42f3873716c6 0x83c06a80d111fe)) (q (w 0x1caa5b1cb610e76 0x2d96147829512ca 0xf2a5b3c4dd140d 0x24bc39b4b698122) (w 0x35406884ad0936 0x24b41c7872c925f 0x259425d84a10e56 0x11a426e828f0e6e))))) (q (q (q (q (w 0x33c497872f140e 0x15841c6820d03a6 0x24b606980d50b06 0x3540678b6508d1) (w 0x25965ae872e925f 0xe344968729125e 0x160c06a80d30ac2 0xf9c40b492d841a)) (q (w 0x272604389c8925f 0x231409188590401 0x82c0e9873503da 0xa6432f860096cb) (w 0x46c23484e7006e 0xf9c18289dd035e 0x33c00180d1076e 0x1cec5b2872301aa))) (q (q (w 0x1cbc15282d7125a 0x21c0e9820d12ee 0x177c4ba42998e56 0x130c100810d0bda) (w 0x23144bb8859098e 0x2d945b181d30e6a 0x24b439d872b010e 0x17fa043c20d0532)) (q (w 0xd2c01b851f0d36 0x46c2418485035e 0x14d4250873113d6 0x354067800301a2) (w 0x1cda0a0c2d70282 0x24b40a0829996b6 0xc1621c8b188283 0x12ec3978b670e6d)))) (q (q (q (w 0x5060a08723096a 0x1a6e06a80cf1579 0x21c0a0872912ca 0x1a743004087841a) (w 0x1a6c191803709da 0x5063978a0708d2 0x1a763988a830a9d 0x35406780030281)) (q (w 0x125c34e413b8276 0x269c395813b09e2 0x6640d786c90712 0x14d42f289eb0236) (w 0x1ce406a80cf01a2 0x21e1068299010e 0x4ee105807b1395 0x219a043c0870e46))) (q (q (w 0xefa0a0c42904de 0x24a214cc5d7083a 0x1534394469d821a 0xbc03d80948a9b) (w 0x1c8c06780d10236 0x153239ac20d0276 0x3442418b4f0a16 0x177c2a540d181aa)) (q (w 0x1cec06887310a46 0x6bc0a087370d92 0x119c26d81990362 0x24439787050e5a) (w 0x83439a808916ba 0x27ac04380d5019e 0xefa043c13b0e46 0x15b40f640d19062))))))) (q (q (q (q (q (q (w 0x1b2629188d08a9b 0x2912382c2350b71 0xc8c170473588b2 0x20c620e890e8e77) (w 0xb42433c4eb0b51 0x24b6247892986ba 0x25960438b2f0e49 0x21ba4bac2b111f1)) (q (w 0x1a6c39449a78562 0x179455088410e5e 0xea403786e693d7 0x21c39283e70826) (w 0x216e11a885a940f 0x34c067806f03c9 0x23a522c0870e4a 0x10942e580d104de))) (q (q (w 0x184c2c786490a26 0xf5419083fb0d0a 0x1c00183a90756 0x1cdc3998727028e) (w 0x15842c08a0713d6 0x1ce41c780d501a6 0x1412001ca4512ca 0x24b2003c33d02f2)) (q (w 0x42c4378459093a 0x2d3c34d87310e5e 0x1c8c10888f70e52 0x1cdc001806916b6) (w 0x1ce41dc8a0713d6 0x34c2b0858112ca 0x792001c38f01aa 0x21c39280cf01a6)))) (q (q (q (w 0x51e10a857881ab 0x240a282c2151521 0x11c04b458f80d2 0x102c58489968c27) (w 0x1c9e1ab84508d37 0x1a6c03c82430dcd 0x7840438725046a 0x259439c80cf01a6)) (q (w 0x21c39280030e56 0x35403488fc8007 0x2d6c39180d58422 0x259439c85e50e6e) (w 0x16242b040038006 0x1b9e21c844a8d37 0x1cb2394c23513e5 0x25b2001c0030122))) (q (q (w 0x16ea395c4f90a46 0xe24227472d89f2 0x1cc61bf84508e5f 0x1cce28584db0a91) (w 0x7940348afd1445 0x1c9406980d50e46 0xe00180cf010e 0x19da043c28d0cf5)) (q (w 0xa3432d40cf851a 0x356146845681a7 0x1b22146c33d1625 0x82c4e544578bb2) (w 0x19de2ef89d08cb7 0x1c2a33dc32d1641 0x100c40546c98996 0x98e2c882628e17))))) (q (q (q (q (w 0xa82391c3ef1449 0x132c4f642a18626 0xd4e21283528e4b 0x28a239bc31d14a9) (w 0xfbc5304739863a 0xd4e1b383529017 0x2cc2481c4551125 0x1ca434f492d8826)) (q (w 0x2d24b2c6ad115a 0x462003c5bb000e 0xe3c4564997945a 0x27ae0018ab093a3) (w 0x2b3a4f6c5db1101 0x101c42449f38bbe 0x83c2bc48498b26 0x288e15c8480940f))) (q (q (w 0x1efc18b4a2588aa 0x13e412c85ba9453 0xffc2078a28948b 0x5dc4db89a294ab) (w 0x28a421a88810a52 0x295441c85b309ee 0x13de2c887bf14b6 0x1a52ac4390e5d)) (q (w 0x940814a618826 0x2ac634784309507 0xe741e74acf8c96 0xc241f483a695fb) (w 0x2c2600185fb13d6 0x22ce1f788b3074d 0x221600188850b55 0x1c2589c1850a41)))) (q (q (q (w 0x2c8600185eb0c12 0x2aaa597c15d01c9 0x14b42494b3180f6 0x17362e6856e969f) (w 0x245a444c8891291 0x2d6e24a891789aa 0x112a5aec6db062d 0x104c2dc47278e4e)) (q (w 0xf3e21c83ce96c7 0x2d961bf84110899 0x2d9e0be81850a79 0x113255bc557156d) (w 0x1c925b5c3730876 0x2db629c853d02c2 0x16aa004c1d30011 0x138430d4b6f848e))) (q (q (w 0xc23484670646 0x246e166891a96e3 0x2dce2c4841f0b89 0x11225bac6730589) (w 0x109430d4a019402 0xc5a5bbc003083e 0x22c25bcc38106f2 0xc49348b18006)) (q (w 0x1af600186bc924f 0x17aa4f1c00313c5 0xc00545eb8006 0x17be00185ee8017) (w 0x17ea441c0031105 0xc2f845fb8006 0x17de00185f68be3 0x191a322c0030c89)))))) (q (q (q (q (q (w 0xc32046478006 0x17d600185f48c83 0x52a31ec0030c79 0xc4e0414b8006) (w 0x28c60018a309383 0x299230dc0030c35 0xc51e4a658006 0x2ace0018ab2947b)) (q (w 0x2a12543c003150d 0xc4824a858006 0x144c28b87cc8007 0x1cd624d8734920b) (w 0x19125bdc4bd11dd 0xaf42424b7d8bee 0x2e0625388ee96ff 0x123a495c2151255))) (q (q (w 0x2e0e22c810b093a 0x2e163d580dd0e89 0x40a5c3c5eb0bfd 0x172a5c4c6410c6a) (w 0x12cc4714b8b884a 0x28c41ea8b54971b 0x17ec1844a318ac2 0x2e3e06e81e496ab)) (q (w 0x2d25c8c5670b65 0x64a0bbc17902ee 0x2444784b93841a 0x192434283f891e3) (w 0x17141a2853887f3 0xacc1de4b958a26 0xc0694b97884a 0x18525ccc2b90576)))) (q (q (q (w 0x54c12f46158bde 0x82c45a4153829a 0x2e7602f8b209737 0x227a5cfc1810a39) (w 0x227e10389b5020e 0x26d61f9806f11b9 0x2e8603d820d12ed 0x23a25d1c8590bad)) (q (w 0xa445aa48e98486 0x2e9e03e83b6974b 0x82c4e44ba9854a 0x2eae2c188049393) (w 0x1bea5d6c10b0929 0x16d25d7c06f128e 0x1efa5d8c4d309b2 0x125c2474bb388ee))) (q (q (w 0x2ede06e811e976b 0x2ee633c866d0589 0x1f7a5ddc0910409 0x35c48f4bbd9762) (w 0x135c269811f05ce 0xc7c340836e923f 0x34429e8b73084a 0x1dec264850d130a)) (q (w 0x135426c85d0977f 0x2f0e272861a9783 0x2dd25e2c07d013d 0x3743b24b758bf6) (w 0x134c26c85b2978f 0x28a40198bb69793 0xc3c25084970f1e 0x1efa187c3150626))))) (q (q (q (q (w 0x1de42384bcb88e2 0x2f3e26b84d3179b 0x7125e8c0750129 0x5540a884a10952) (w 0xbcc1c281c697a7 0x2f5e137871897ab 0x1d941228bd9850a 0xe342b74bdb8332)) (q (w 0x2f6a5eec4d709b2 0x1f8c2f287df041a 0x134c1c485490bbe 0x5540a881c3038a) (w 0x24404e4bdb89aa 0x2f8608e802f17bf 0x1ec45f1c9930e31 0x123c07d8bdb17c2))) (q (q (w 0x1f7c3a6819909ae 0x15242ef87e30bca 0x71426a84d30712 0x2f6e0aa81510386) (w 0x134c14782951765 0x2f8610681ec9767 0x1c625f2c075012d 0xe45f24be7818e)) (q (w 0x2445f386fb17d3 0x2fae0aa81510386 0x2ef611a82451779 0x29325f6c31305a1) (w 0x1a40f64bef80c6 0x2c543d082950756 0x1d940e98bdd041a 0x3ec08c80d701ba)))) (q (q (q (w 0x13545f58bed092a 0x1e3c3a6819909ae 0x2f6c24b87bf17a6 0x2c560aa8151038a) (w 0x11c25edc077012d 0x55c0aa87bf106e 0x275241bc4d709a6 0x1bea4eac4d709aa)) (q (w 0x90c3ef8bdd96c6 0x2f9c37d4beb848a 0x2fae5f5876497cf 0x20225f6c399075d) (w 0xf225f8c40b0732 0x42c048885f90be 0xb4458a89d5025a 0x42c4ea849517a6))) (q (q (w 0x2c5426b831309aa 0x4bc096809c97e7 0x2fcc58a83c513aa 0x135c26a8bac97e7) (w 0x27525facb15175b 0x2c545fa8bf317a6 0x16e422185b493ab 0xa143fb82350fbe)) (q (w 0x10740cc84d309b2 0x2f4e4de8bd4962b 0x2f563ef82450ec9 0x288c24083bb177d) (w 0x143440285cb0aaa 0x66436d81c10fae 0x2efa5f9c9d50f96 0x14340cc890d0572))))))))) (q (q (q (q (q (q (q (q (w 0x8025dfc9d50f96 0x10e42f44bf58392 0x134c078847097ef 0x2d8c3ef4bf989ae) (w 0x136411a84d3048a 0x175a5fdc2430df6 0x2ff626a84d90872 0x9945fe8bd70fc5)) (q (w 0x2fee0cc8bfb050a 0x25242ab80bb077d 0x10743ef8719048a 0x177c2eb85db0fae) (w 0x9945eb87e30ba2 0x2fca5ffc4d509b2 0x17943f181c700aa 0x1f7c20985bb0bb6))) (q (q (w 0x8d412182450df6 0x5540a88bff050a 0x2fec3d8819909a6 0x8025fccbf90f7e) (w 0x1d945a5820b03a6 0x74c0f44b4b97f2 0x1d945a582350416 0x59c23341e997f2)) (q (w 0x32438c4b4b82c6 0x20325fcc1c10db6 0x2d6200ec019003a 0x15fa5acc4d509b2) (w 0x7344f1457f8bc6 0x25a45e34bfb8396 0x2ecc23b87a10f7e 0x47c17180d7051e)))) (q (q (q (w 0x9140f3496989a6 0x2f2a5d9c20d0eca 0x2ecc06b8115131e 0xbc04e809700d2) (w 0x66426b84d312d2 0x25a63c789d50f96 0x2ece20e8bd70fed 0x2444b482b1079a)) (q (w 0x2f1e475871892d3 0x1f7c2c189690f62 0x134c1c485490bca 0x5440e181c509aa) (w 0x2f2e0f4874d02aa 0xc4c0aa805300b1 0x70c1c482e90032 0x226c0aa8151038a))) (q (q (w 0x70c1c48bcb070e 0x7a40aa8151038a 0x8ec123861a8033 0xe1e14a890285d3) (w 0x13541c485df0a91 0x71400c87e309a6 0x5540a881e90386 0x7a65c380368033)) (q (w 0x226e2c283e90b4d 0x27c0348bf503c5 0x1d94122828504ca 0x1f7c097812d1662) (w 0x151c2ed81c7038a 0x640cc815502a2 0x2f2e13285d0970f 0x135426c8245050a))))) (q (q (q (q (w 0x2b42d94bf58332 0x2fd43ef8bb104be 0x54404f807b0eca 0x4b4269815709b2) (w 0x2b65c38019025e 0x1bec03b820d03e1 0x1f7c12282490eca 0x66414282351762)) (q (w 0x135426c8bca825f 0x15bc0f989509763 0xf0c1de8089071a 0x173c20e84d709b2) (w 0x2f0415c84d509b2 0x27543e58b590f62 0x2b40e284ad0f1e 0x2e1c00c815502a2))) (q (q (w 0x1fe458b83a8815b 0x31c37d41f3871e 0x7cc3d0840d162f 0x1cbc1f3841d0e32) (w 0x2d643d880451082 0x5440e181c50986 0x7ce2b889d502aa 0x9243b289550df5)) (q (w 0x6641428235048a 0x7cc096812b1762 0x2b60568b870032 0x136414282350b69) (w 0x2e1c5d8819909a6 0x1f6a056c0ad0fbe 0x2b65c380ad028e 0x2f52095c4290e31)))) (q (q (q (w 0x136442f820d0b6a 0x24458a823509a6 0x2b43f18199050a 0x5540a881c50a8e) (w 0x2b43f18bd70032 0x13640e98bea83e7 0xa14535823509a6 0x5540f9812d17ae)) (q (w 0x1f8c00c819902ae 0x2a440a41f3815a 0x1dc03f86fb0f42 0xa1411a81eb00d2) (w 0x2f5c0f987b10332 0x462535c0ad0fc6 0x8345354b1593c6 0x151c5de8bd894d7))) (q (q (w 0x6453587650332 0x2a22535c0ad0fc6 0x2fcc544cbbf04ca 0x71c0e28055025a) (w 0x5540a88a6b0fae 0x1ec405687e30032 0x2fcc3d84a6b83e6 0x71c02a81c503e6)) (q (w 0x2b43f1815102aa 0x170c02f8800970f 0x45401884870be2 0x1e3c14782b905c6) (w 0x1efc32084ad08ea 0x37406c826904da 0x7840f1828501ae 0x151c0e98765177a)))))) (q (q (q (q (q (w 0x5540a8874d038a 0x1dec26b84d30992 0x27543e580190332 0x7cc3d880ad0fc6) (w 0x2fe4264ca6b0392 0x2e1c02a8a888a8f 0x5442a387d7038e 0x1ec405687e302aa)) (q (w 0x64264812d03e6 0x2b6093810e8033 0x275418982d316d1 0x48423841278732) (w 0x6426b84d30252 0x7142ef85ce8243 0x156c1de841d0242 0x5444c884850f7e))) (q (q (w 0x3ec0aa84d509b2 0x27543e582b90032 0x4b63c781270f62 0xae42428555178d) (w 0x4b43f1801901f6 0x4b64ea87cb0f1e 0x49e09681270f61 0x275400c8155021d)) (q (w 0x263c1588bd2825b 0x55405680fb02a2 0x1f2c00c8129024e 0x4b409087bf13aa) (w 0xac44de810e824f 0x2b407d87cb131e 0x4b60aa89d50032 0x20dc1d58baf0ec9)))) (q (q (q (w 0x1214087855b024a 0x2b6c179828f0562 0xe0c09687bf095a 0x55400c80ad01f6) (w 0x49c3d089d50f96 0x1efc090810e824f 0x7ce4ea801902aa 0x2441e5827b14ed)) (q (w 0x55400c8157024a 0xe2454c87de824b 0x1d340e184c312d2 0x116c4c887b1024a) (w 0x49c3c782d303e6 0xc4c0aa84d502a2 0x3ec4ea87cb09a6 0x4962de85710032))) (q (q (w 0x143449181210f7d 0x54409287d7038a 0x1f2c00c80fb02aa 0x2ec4097412593aa) (w 0x4640e280d70bbe 0x6640aa81510222 0x4943f1801901f6 0x49c090874c824f)) (q (w 0x4a417941218f7e 0x4b40e381c5070a 0xac40aa80ad02a2 0x3ec4ea87cb131e) (w 0xc143d840ad8032 0xac4056878f0572 0x6407d8121131e 0x4943f189d50f96))))) (q (q (q (q (w 0x486288861a815b 0x1f6c00c812911dd 0x179c0e24019815a 0x1f6c0aa801902a2) (w 0x2b43ed8147015a 0x2b620986fa8033 0x15fa092c5830b51 0x28343f14127842a)) (q (w 0x23fc3b282450bba 0x49c3ef85e70fae 0x2f3c3df41298afa 0x17dc31c41298252) (w 0x4be06b81e6825b 0x1d920e1c50d1449 0x71e11a82451192 0x7ce3eb85e70af1))) (q (q (w 0xf2e27084df0c35 0x1efc0f981c71291 0x1f8c54887df0b06 0x4ac48741c79526) (w 0x7ca095c5830f96 0x4a424c87cb121e 0x2a443ef8583038e 0x2c62264ca930fc6)) (q (w 0xc4c264841d05a6 0x4a40e384990962 0xc4c09587b08627 0x1f8c0f98a910fbe) (w 0x4a40e384991526 0x6c41424129842a 0xeaa0e3c7d70257 0x2a0423241f3852a)))) (q (q (q (w 0x72c0f0431388d2 0x13261f48a688933 0x107c1de44d7852a 0x1a822a3c2b9072a) (w 0x69408f457d8bea 0x1a041b8457f81b6 0x404160898e8d03 0x1efe1348a588ef7)) (q (w 0x1f6e26f87370a7d 0xef241bc63f0ac1 0x2d8a464c343156e 0x23be26984d904b6) (w 0x14fa4b4c3850891 0x99409549d58362 0x16141e985a694d7 0x161c11e85a894ef))) (q (q (w 0x2a262ed8bb09503 0x2d6254cc40b1791 0x57c30d4b598bb6 0x115414a8a0896c7) (w 0x2da60d582849413 0x135426c85db0b9d 0x2ebe18e853e970f 0x138c2d3831d0a71)) (q (w 0x9b41348644977b 0x24d649a8804977f 0x1fca477c8ef17cd 0x2f063d8809104f6) (w 0x2f045f188ef0fbd 0x16f40ab8155041a 0x23be1c788b282ab 0xc3c17282b90f95))))))) (q (q (q (q (q (q (w 0x1e3c36d81af0066 0x153c1b283830712 0x134c26a85e50a96 0x90c5ee4bc18032) (w 0x6c45eb8285046a 0x1d345e087d7178f 0x1d9426984d90422 0x27a5e4c7df02aa)) (q (w 0x1f41db8bcb8026 0x25444b387a10816 0x1d324b3c7df1792 0x134c26c8211178e) (w 0x2444a881550eca 0xcc48f84c2978f 0x4a43a681af061e 0x2444a8430f8f1e))) (q (q (w 0xc3c5e4c211123f 0xd941c183890db6 0x1f5c2f2854b0a9e 0x6426984d5178e) (w 0x259c3d881550eca 0x3645df430f8fbe 0x6bc0198285023e 0x259e5f1830e8a97)) (q (w 0x1b6c3a681af0509 0x17a41c4821117ae 0x2ecc225844912a2 0x16f44b387b10122) (w 0x91440b83e70b3a 0xc3c09481550eca 0x5561a583088253 0x24ca187c08311bd)))) (q (q (q (w 0x16ea46fc1d3041a 0x134c11a8243015a 0x71e5e081c6815b 0x1f2c15c8b530f1d) (w 0x71c3a68211175a 0x2241de82b1015a 0x10743d087f9071e 0x176c5448b871532)) (q (w 0x99405d8298815b 0xe3c26a84d9050a 0x177c1c4854e838f 0x6c40d787d70db6) (w 0x6600c84d309aa 0x110c03c80a10161 0x31c3d085d70df6 0xa140e382651762))) (q (q (w 0x55c26a84d90032 0x2861228719062a 0x2c5c0e3c2111595 0x1f7c13080a10e9a) (w 0x55c0a88719015a 0x237c09487e30eca 0x2b6106891e8143 0x6612280190509)) (q (w 0x1d9400c8bc90e99 0x1f7c5fe8265015a 0x1f8c05087b116b2 0x155424140198252) (w 0x4a601982e48143 0x2dfa0a8c03d17a1 0xa5441641578202 0xa661a5853c84c3))))) (q (q (q (q (w 0xc5633a80db0c89 0xb14013802d0239 0xd3c1a2853c8887 0xef40158b9c89a7) (w 0x1356002838f0ff2 0x14ec39b84e116ed 0x9a413685c30a7a 0x14544f844d993d2)) (q (w 0x19c2c48b730ac2 0x19cc2f7864b0c76 0xac14384430cd6 0x1b6c46482988db7) (w 0xf0214cc3bd13d2 0x29414246db9772 0x1c661a483c08df7 0x29a23a6c5db13c9))) (q (q (w 0x199c184829b07a6 0x47401186ec8ecb 0xa12376c1010582 0x1e3e0e882250442) (w 0x1e8614b8a43074d 0x13440a486430ac1 0x1f1427b87c68f63 0x263c1a5851e89ef)) (q (w 0x286c51781131246 0x1f2e51686ab0d6e 0x1f5e2f284131475 0xfea3efc34b1275) (w 0xfea3f1c64d0d12 0x2e7c52c482d8602 0x1ec246fcbbf084a 0x16142d5491f899e)))) (q (q (q (w 0x16a24f8c3e912cf 0xa5c1d34a1b89d2 0x89611281d0945b 0x46c08f817d0209) (w 0x290e016811a9477 0x742544c68507f5 0x171254cc0e5027a 0x24b258bc5b90b02)) (q (w 0x24b63e387e90bca 0x186c350858710cd 0x16a2433c3e90c92 0x4e40824b598b0e) (w 0x28ec59780e5023a 0x2e1e29c87d496ff 0x46c2c5847f0b8d 0x18b45978a650502))) (q (q (w 0x58c2e0828488ff 0x1e3c23e80e50ac2 0x18b423f811d023e 0x58e1a485f716ea) (w 0x2dfa23fc6990ac1 0x17bc2fb86330c5a 0x1fbc49687028b83 0x46c597811c8d33)) (q (w 0x2eb616d89ea925b 0x23625d8c1b50a7d 0x79a5d9c4cb09a2 0xfea5e0c0dd0486) (w 0xd2c30d4307860e 0x2f1e144893b147e 0xc220e8c5f703a1 0x107c212858311de)))))) (q (q (q (q (q (w 0x90406f81e69793 0x172c1ea8154979f 0x5562fb8bbf0b92 0x24ec3fb8187178d) (w 0x299414c851c978f 0x115416286710d6a 0x9b430a80670ac2 0x29042e48b7311d6)) (q (w 0xc041de802b000a 0xc843fc838f07aa 0x15fc5df4299852a 0x32c0548037050a) (w 0xc2433a860714ca 0x286a28eca41000a 0x14745444a1b848e 0x1fca28ec0050c92))) (q (q (w 0x17944204a89841a 0x2e2c1328a8897a7 0xc84044851d0696 0x1fe41c783bd0056) (w 0x28841624bd5852a 0x19e42fd866d00ce 0x24ec2c1834b0612 0x233c5c54a218056)) (q (w 0x28845ea851d0696 0xea419080050532 0xa543fc83bd0056 0x1f2a14cc38f0756) (w 0x17dc2fd878f0362 0x147622a856100ce 0x4e40c1824f0509 0x6bc08c81050286)))) (q (q (q (w 0x181c2308a3b006e 0x19cc2b0864f0c76 0x2dd416280670cd6 0xef401580050a3a) (w 0xf541f583e90642 0xa543fc838f0602 0x28bc0898922849f 0x6c450c851f0a3b)) (q (w 0x50c11c8227050a 0xfec22a85611462 0x1a143578067058a 0x192432585fb0cda) (w 0xc8400283090cf2 0xeac14a802b0752 0x94c4614227871e 0x8e600c820d1726))) (q (q (w 0x94e00c820d1319 0x193e250838305d9 0x2623c7c82b04a5 0x1e3c3904099841a) (w 0xfec34285eb0116 0x1fa23e5c3e70112 0x1e3c11c882b8bca 0xfea3c7cb2b0473)) (q (w 0x17ac34288c3818e 0x143c7871f0116 0xac19083e70112 0x93c3fc838f077a) (w 0x93c113834b0686 0x1fe414c83a90756 0x1d9a113c38f077a 0x1d84327878f9656))))) (q (q (q (q (w 0xac41a1834b057e 0x17ec04587089443 0x28864578a210612 0xc841478005044e) (w 0x116c3fc83bd0056 0xea41d58299049e 0x61c4914227871e 0x2994142827501fe)) (q (w 0x22c2b085870b46 0x19d432c85fb00ce 0xac22a82bf0612 0x1f4c32787e88cb3) (w 0x28c622d828f138e 0x1dc12bc25713b5 0x1bbc106825384a6 0x2f562ef88409717))) (q (q (w 0x2e2c5ea80990df9 0xd0c1a58b2b1462 0x141c786591772 0xac419083e70112) (w 0xe3c1de82950056 0xa3c0028a210ff2 0xe3c1de802b0642 0x2424127845b0ff2)) (q (w 0xeac1d48299044e 0x2c3d84099871e 0x1344267856100ce 0xef401580050132) (w 0x158204cc7f9071e 0xf545b982c508f6 0x32c01b42278602 0x221c1fd82bf16fe)))) (q (q (q (w 0x18bc3038687044e 0x199c33086310cd2 0x27ac14d80670cba 0xef40158321000a) (w 0x189431a8b7e849f 0x2dfa14cc6490cf2 0xae414c46598c76 0x2dfa343c2b305b6)) (q (w 0x18bc44382db0572 0x24ec1a583090c76 0x83442b47b187d2 0x189432c485780ee) (w 0x158432cc0d501a6 0x93c03382db0572 0xac00288eb0c2a 0x1a1c1274a21877a))) (q (q (w 0xc840028a2107aa 0xe3c3fc83bd0056 0xac19080050f62 0x93e3fc838f077a) (w 0xfac3908a4b1071 0xc841f382bf110e 0xdc06587ca8d0f 0x1a1c1628b7f0602)) (q (w 0x27ac045871f0e12 0x19a431880050056 0x199c303862f0cba 0xa62318c3210536) (w 0x19c32c856107aa 0xacc16d82b90b82 0x141c786310533 0x812318c02b0642)))))))) (q (q (q (q (q (q (q (w 0x185c3b34669841a 0x1a1e3b5876d0ebe 0xb142b08671010d 0x1fe23d8c30107aa) (w 0x93c1c783bd0c62 0x60c07281188c63 0x299414282750272 0x18bc2b085870b46)) (q (w 0x199c332865101aa 0xafc033808b0cba 0xc8444389eb0536 0x8ec5ac46518056) (w 0xe3c14c86508f97 0xa661f4802b0642 0x18c2328c2b316a9 0xeac002824f0532))) (q (q (w 0x1fe41c783bd0752 0x6c44f4424f8132 0x18c610681ea8533 0x28c603b8a21846a) (w 0x1f7448486f90b52 0xa643ea85df1042 0xea41f38a3f0fc2 0x133c2b081c90996)) (q (w 0x1d8c3de84d1071e 0x55204cc099049e 0x3fc30d41558bf6 0x1a9c320424f857e) (w 0x292e42b87028d4f 0x25fa5c5c2230ac1 0xfc45aa497f8032 0x74c3344bd587d6)))) (q (q (q (w 0xacc34082e697af 0x1344267856097b3 0xd0c1a5853897bb 0xac063861497c7) (w 0x2e7402f8005077a 0xe3c1de802b000a 0x19025f3c0990ff2 0x9040f3419d833a)) (q (w 0x6143204beb81b2 0x172c0ef82410232 0x1854532826f050a 0x1403685f10bee) (w 0x2fac190815497e7 0x57c0f341558756 0x162c502415f81b2 0x57c0bf8640940b))) (q (q (w 0xd2c2c4830882bf 0x2eb20bfc5cb0b92 0x79c08f855d1696 0x9cc32080d903ca) (w 0x57e502815f02fe 0x5fa139c161023d 0x9f60cd827d0c8e 0x172c2c4834b0fc5)) (q (w 0x41408e4bad8b92 0x18d414d82db0572 0x9b45df86410cca 0x23a413ec27d175a) (w 0x23a406e827c97eb 0x5540e681e503c6 0xac0028a4117d6 0x28fc2ce87f9077a))))) (q (q (q (q (w 0xe3c1d483ab0642 0x2fe65208bf284fb 0xa443288b990d35 0x1a6e036838f052a) (w 0x2f9c51f8bf904f9 0x1fe41c783bd0056 0x170614a85c084fb 0x2fe61c184ad05d9)) (q (w 0xea41d5832102bd 0xef401585fb0be2 0x1430a87f9071e 0x1fe41c783bd0056) (w 0x1a7c39486ac82bf 0x14542e54729874e 0xb6c15c8a3a97fb 0xac5208bf497ff))) (q (q (w 0xeac19087f9077a 0x78c51f838f0752 0xfa411e8bc697eb 0x57c0e681e317ea) (w 0xef400280dd01b2 0xe3c1d483ab0642 0x7340aa415f947e 0x1451f815f03ca)) (q (w 0xea43fc83bd0056 0x24ec3ee4155871e 0x28145f9415f899a 0xac036861502be) (w 0xe3c1de8155000a 0x5565f3827d0ff2 0x1714112834b0ce9 0x57e51f8559119a)))) (q (q (q (w 0x1722112c6351475 0x204a13ec58b043e 0x1f1c3dd87c10e56 0x224441c458b8032) (w 0x26a427887e90dfa 0x162e00c828f0b16 0x1904532826b0509 0xf542b081cb03b2)) (q (w 0x27ac15c8651010e 0x37430a85f10bee 0xac1908005071e 0x2ffc0f4811e83b3) (w 0x17dc3198a650192 0xac00286150bde 0x7640f281cb0e57 0xef41d483ab17d6))) (q (q (w 0x1fa20ecc7f9071e 0xb6429f858b0bb6 0x20e43f4458b8572 0x162c3d8847b0a76) (w 0x1c4c23a84db09e2 0x1584229828f07ce 0x35c38f838f07aa 0x5ec122823501ba)) (q (w 0xacc14d458b8336 0x1a1434486490cc6 0xa6a331c32107f6 0x190406786610572) (w 0x198c1ea858b0ac2 0xe3c4748237048a 0x36406e8321000a 0x1a1633a80868b17)))))) (q (q (q (q (q (w 0x3523d8c2b30572 0xa6c443865d057e 0x198c2d185610f62 0x19d423f4bc78642) (w 0x158223fc2b30f62 0x162c0f14bf3810e 0x7640e6808b03ca 0xef401583a90756)) (q (w 0x1f720ecc7f9071e 0x20842c5ca0b048a 0x1ef414c87d50bbe 0x76426587e10cfa) (w 0xe3c04c83a907ce 0x3240f4409982aa 0x17dc532811d03b3 0x99c1144bf5800a))) (q (q (w 0x2e64043847d17ea 0xe3c1ea83d70ac2 0x374002806d0bee 0x2fd2600c1df03ba) (w 0x1f025fac00513c6 0x1142601c78917a6 0x301636e8791070a 0x158411b83d50cfd)) (q (w 0xbf41834c0783c2 0x6a40cf8640860f 0x6a619384ee833f 0x30261f783e90cf1) (w 0x1bd20cec1a70339 0x224437b41a78826 0x13c44af847508b2 0x104c3774c0b8032)))) (q (q (q (w 0x13c42568476981b 0x304620986fc981f 0x76c532816b17e9 0x5ae00285f70396) (w 0x304e12082371629 0x6740be81e90235 0x5f600285f10c82 0x19020cec23d0931)) (q (w 0x170224cc26704d6 0x7aa2e0c2b905b6 0x45c17341eb932a 0x12641fd8285063a) (w 0x1bc06c81df1802 0xe9400280030d1a 0xa141358104982b 0x72c0ed8a650232))) (q (q (w 0xe3c60a8c07182f 0x2e6415c80050006 0x14001868d060e 0x2841144c0780de) (w 0x2dc5ba8c158a3e 0xbdc089819b14ca 0x300424c83fb050a 0x17c406c81dd03be)) (q (w 0xc1c35b805f0bee 0xac00280030d1a 0xbdc4164c0180de 0x140ec811e905b) (w 0x8dc0e5822883b3 0x7640d28a650932 0x17dc2f883d507ae 0x299458a43d7800a))))) (q (q (q (q (w 0x5ac0f08241046e 0xf5c1fd8329064e 0x20b45ba83070bee 0x12640954329800a) (w 0xca406c81df1802 0x18540378307180e 0xc34685f70be2 0x17c01585ef0c66)) (q (w 0x2d645324307800a 0x282c24c84eb050a 0x305c0f043d78b3a 0xafc59583d701b2) (w 0x282c18483430696 0x167412289f107de 0x17dc2f88615060e 0x17bc31980030d56))) (q (q (w 0xc1e002805f0056 0x190416e8b671181 0x90411b832909da 0x1ab451c8a3b048a) (w 0x37452b869f1206 0x185403783a5060e 0xc355868d0be2 0x17c01585ef0c66)) (q (w 0x29941424307800a 0x158432884990b1a 0x3640ee81df17ba 0xe3c5cc829117fe) (w 0x17bc31985f70be2 0x6c405b8c148653 0x2fd414281430226 0x3640ee81df0932)))) (q (q (q (w 0x44e002805f0be2 0x7840a1c2370e55 0xc945ba811302d6 0x27ac17b82fd0646) (w 0x1adc02f86150652 0x44e01580050006 0x7840e58a6503b1 0x3744568a1f0286)) (q (w 0xe3c18383a70226 0x17c01585f70c2a 0x2dc1144113800a 0x5f408c40b78176) (w 0x44a0a1c00513c6 0xe3c1de809902aa 0x41204ccbe70ff2 0xacc15c83090c76))) (q (q (w 0xeac19089ea8227 0x88c33f41558752 0x104c372416b87aa 0x2e2c0f141d98e3e) (w 0x1ec432881cd08fe 0x2345aa4223871e 0x1ef438984270116 0x13fc42c89e485fb)) (q (w 0xc1e00c85910b66 0x107417e83258bb6 0xd9409442fd87ce 0x210422686e10f2a) (w 0xbf43f385df13e6 0xf9c20e80050776 0xbf60e58a648253 0x1c4c32686891185))))))) (q (q (q (q (q (q (w 0xca61f383250f7a 0x2fe43ca82bb0445 0xca43ee87c50fce 0x4a41e082b10692) (w 0xc841ec841d000a 0xe3c1d5828f0752 0x1c4c52483068253 0x8d409789a88447)) (q (w 0x4be27882ff0bca 0x1fa217fc2e50535 0x4a43f787c7025e 0xea41d583e7051e) (w 0x27cc36b4129871e 0x1f0460182e70066 0xca418e85db060e 0xe941e98223084e))) (q (q (w 0x88e20e800507ce 0x14a42a088910b75 0x1bd40d389ed089a 0x69e00c85db0f82) (w 0x1942194c4130df1 0x21121ebc2910576 0x5cc4d188810456 0x642c8895f181e)) (q (w 0x2f41eb83c088ff 0x1506036838f0842 0x302a2c6c06f0652 0x114c28585290902) (w 0x35c1b284750a9e 0x47408d82e50332 0xeec30a80290046 0x19462788591000a)))) (q (q (q (w 0x158431981dd17fd 0x2e6415d83db0bde 0x163432883c107ae 0x141c7847f181a) (w 0xca4147806d083a 0x69c1838c1100de 0xe9c037841d0bb6 0x25ba111c38f0446)) (q (w 0x27cc22686e106ca 0x1c7c2a083a707ce 0xe3c2ef8ac70f2a 0x11fe3f387dd083a) (w 0x26409480050446 0x16362c989fe8447 0x2d942268a9b06ee 0x1c0c27884130bca))) (q (q (w 0x88c3f787c70fd2 0x26420e812900de 0x1aa4345882c8253 0x28e42768a170486) (w 0x19f41ec8beb03ce 0x88e06e838f0752 0x1b94276c4131081 0x9c52146518e1a)) (q (w 0xc04683c10cff 0xe3c21384210612 0xa5414b86510d6f 0x194603780dd000a) (w 0xa5c32886b70e35 0x141c785db0e52 0x46a328c0dd143e 0x194423f472b8046))))) (q (q (q (q (w 0x11fe00280990446 0x179439484ed138d 0xa4395465188b6 0x1c0a33fc67f0782) (w 0x11fc3f787e90ca2 0xe3c094822300de 0xa12094c099000a 0xfec12188e905fa)) (q (w 0x19d43268bbf0d12 0x1f5409787dc85fb 0xa3c19082fd0f7a 0xea41d58beb07ce) (w 0x77c2a58370825f 0xf5c018867f05ca 0x192c44380030d06 0x1b41c783090cea))) (q (q (w 0x152e0d780cc88ff 0x3640ef8bbf050a 0x11342c98ae08ca3 0x2b1c3c48c0d1542) (w 0xa44394c0190bca 0x1bc002847f0632 0x2a842c98b5c88ff 0x2b4422686d706ee)) (q (w 0x25bc394472b8bca 0xf9c04c841d0e56 0xc6418e838f074e 0x1c5c23f83a70fc6) (w 0x4bc0378429083a 0x4a404c841f084a 0x10a438d838f000a 0xee44a781290132)))) (q (q (q (w 0x4be09480990b7a 0x17ec1848a391459 0x88c50f867f00da 0x107c212812f01ba) (w 0x264002838f0252 0x1f0418387e88253 0xc1c0d3412f8fce 0x88e0608284834f)) (q (w 0x1f8c17e82430862 0x2fac190864b0d1e 0xa641d483ab07b2 0x14fa17ec1b109a6) (w 0x221c183c31b0646 0x1084269854108ff 0x1f8c1938bae8e53 0x108439483a7108b))) (q (q (w 0x1ca603784d3071e 0x20e42e98235168d 0x7640d887210b22 0x28b600b84749187) (w 0x107446185db0e41 0xf4c42248c380de 0x230c38f484589a6 0x230e0d880050e52)) (q (w 0x1c94521c2410509 0x2cac29f85c30646 0x19fa524c1b109a6 0x19d431180030ca2) (w 0x107c524831b0612 0x1ca442288c3074e 0xa6426982fd00de 0x264002838f0362)))))) (q (q (q (q (q (w 0x2341e042fd8252 0x1ca64f184828ca3 0x17ea461c03105c9 0x79436489e3839a) (w 0x292606e83a90cfa 0xd2421386150781 0xe3c0f28a49039a 0x50a524c0dd000a)) (q (w 0x158427081438396 0xc2422a8a2f07b6 0x18541e0834916ea 0x287c14a82970d6e) (w 0x14524800300da 0x2a6e1c780dd0cfe 0xe9c51c83d307f5 0x1bc001868d1536))) (q (q (w 0xbf406e867f1492 0x264002838f0252 0xbf629185d08253 0xfee18484d309d5) (w 0x17ac2fd819b0d42 0x78c0e68beb0d7a 0xc45328a6c8d1b 0x29b644386750c36)) (q (w 0x474350819b0be9 0x2cac011802909d6 0xd241a2834f0782 0x16a43468a6d94da) (w 0x78c50585590396 0x1a362ce824517d6 0x3fc2188927090d 0x17ec067868f0116)))) (q (q (q (w 0xc2433c864b0c36 0x45c08a81889537 0xf641f7868c8313 0xe3c00283a90756) (w 0x18545ff83c08d1b 0x132c19186b713d6 0x76c2ac83a50b5a 0x77433f85ef0c66)) (q (w 0x16b6002806d071e 0x1adc60486150e31 0x1b41c7867f0be2 0x282c570c3ef000a) (w 0x7740ed85ad074e 0x76e346838f0b3a 0x2c9c2d7832307f5 0x9145138a6513e2))) (q (q (w 0xfee355838f17ba 0x16b622c85231769 0x1400185f707f5 0x1a341d281db00da) (w 0x16bc1918a6c87f7 0x29b61c78a2713e2 0x221c32585411561 0x3640ef8a6c9563)) (q (w 0x2f741d283fb0cfe 0x4a4346838f03b6 0xf021fdc0050132 0x18641a48427011e) (w 0xe3c001800b0612 0xb8a005c06d000a 0x219a30cc2bb0062 0x219e1f7819b0362))))) (q (q (q (w 0xa145df80c10861 0x19d4325868f10ce 0x332433c3ef07a6 0x1a92536c6450c42) (w 0x1584352c4eb019e 0x66c536858716b2 0xa408e8487035e 0x109c1e08b2b0046)) (q (w 0x219c1a48345069e 0xfbc1c78bdd000a 0x158435285a8962b 0x77c58a800a8d4b) (w 0xf4c1f78ae101b2 0x76c5ee83fb074e 0x4a44cd80990d1a 0x13a40a141db871e))) (q (q (w 0x2dd422a8a2f0ac2 0x22b418083db0782 0x1adc570800b0c2a 0x287c33f8a4900da) (w 0xe3c0ed80dd0e46 0x4a60948099000a 0xf044b182db16fd 0xa6c2fd80670287)) (q (w 0xc065fc876683b7 0x18b431c865d03b5 0x1433a86490612 0xea41d5832107b2) (w 0x3fb871e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(3,633901773527669423098173825172),(4,103366241099924),(5,2150170653798582344836374688079878),(6,120958896808086),(8,828761849185075337),(12,235),(14,120960910401693),(29,112713432350865),(32,8523301086745326829732),(45,7674638263315883761806),(64,1031425481885761693),(66,8117535783463230546077),(67,222108194734179),(76,51682885673001),(80,67627347927078),(86,1761461),(89,8117549280517546025100),(91,4501275802401721540631),(103,218259904036963),(104,572017632124526614),(105,224307217989731),(106,213861857525859),(112,1315079681447624741),(113,1315106069726691365),(114,1315106070263595045),(121,101167217877149),(122,1031425481885720733),(129,1324083581899038726),(130,1324114368627269638),(132,8634116660276118233255),(137,17614096576439003086086871210206224390),(144,18777597050402363529304283675741339692),(146,69827377856572),(147,16980582632),(148,47834460495913),(149,62126568210473),(150,162182394429446),(151,633897843854636808421451366500),(157,1482921),(160,69824827088918),(161,400220582349326169179965063371641244008454),(163,2097401),(165,1806001728584532012),(167,17047216301),(168,101166412439702),(169,103915929854108),(170,247613700556333189396550533126),(171,463924642588205063),(175,2576098779594782961553203148513298),(177,11601851321938297050429453340057094623606306045958),(181,15053110685878018875453),(184,9445818464106941382829),(186,623994323983129723818510745796),(187,1067474069576982676),(190,2150113698883966523210266688241670),(191,1010197459362776192571587182654),(196,33247747647359167246745609),(201,101167217893526),(206,68723436593188),(207,14610330271413866733609),(211,633902378470167554726344556572),(212,13429788191944442880044),(225,4685981958111746515017),(227,1384605),(232,2435231455098773323782),(236,121504356614172),(237,306079733556952679684970835990494392879510041435381766),(244,2656628394086260350982),(245,633902378470221578135294853268),(249,454910297112125460),(273,52230829244447),(274,14647174184229780127750),(275,54168616924539339162553746534389137414),(280,124258908332187),(281,69827377741855),(284,9335043392730924302448),(287,68725651234845),(295,144296839210555928168030771995941166981159),(296,1053946228801650845),(297,9408830370677110579350),(299,8117396154281052315796),(304,454910297179234340),(305,9408969982265559056532),(313,490917101146767368),(318,69825297096763),(326,138554573168781),(332,7584178217),(333,1459221259950293061),(336,9408974517204690960591),(353,12027664488512367419431),(354,12027736546106405347334),(355,12027736550504854511622),(357,8560329696078257004680),(372,309517049676330112222436499502),(373,125906229469332),(380,981901280825409620),(382,9445881521099398504638),(383,97926681097929461391204360),(384,69218419655875641931071540),(386,17114521798),(387,62127574917168),(388,15053020595190753755202),(391,125908847075485),(393,10773353456489376153640),(394,17614319690372888063741565640026431525),(402,1148557008570138844),(404,139103052849180),(409,1153050161427570885),(422,38387453479846891496267846),(424,6936804533563641110676),(425,572019280922140745),(451,3800484189480675614761),(471,139102516822212),(482,122608969900183),(485,2292182188181463838263381710028846),(487,1148536116573946006),(491,2150158273491421285300415744196626),(492,52232909922324),(498,1148538865957093530),(508,262471399174598936929398964252),(509,144296340851469559563178070683734119710726),(545,98531217785703672605704233),(555,1148557009375518910),(566,77380587629359780276641940),(575,2292174758727433514143673081151536),(588,1783483730783207455),(607,74961998034798630131015848),(612,68725584339012),(617,62128782958640),(618,3468379745757711007765),(619,563005484866117705),(620,2576145824641522858286720846651440),(629,13429734148748914294828),(630,1153060609002643613),(631,13429788191944442740780),(635,9445818458602269016164),(642,2072825),(643,1135039063399170220),(644,1135037413527748780),(653,13503584177088541540430),(654,4058770141607484596265),(655,13503584177088541343790),(656,13503584176538181550126),(663,1080995317645164718),(664,1144046262788145326),(665,1144045712428294318),(672,17614197988489741427524116663320698901),(675,572013783632502857),(677,1297063633469292572),(678,950360688592978068),(699,136905372795064),(702,1643872141999194156),(703,55528357437448),(709,16912310325),(710,9372085538152712339582),(711,120960573808661),(717,124259512541371),(720,4612240016713468903485),(726,1148550411634647206),(736,14457078639737977224726565437409738758),(742,9482775003198496850098),(757,213859440934918),(758,140204578291884),(759,216058464190470),(760,218257487446022),(761,8855464086055177527368),(762,1751958533056086060),(763,222655533957126),(764,3318039),(765,224854557212678),(766,59380406575172),(769,3252489),(770,3318025),(771,3350793),(773,3252501),(775,3318037),(776,3350805),(777,110512261218452),(778,297254069624520710),(779,1148557009375502556),(780,391853304319385607),(781,262470492037476332793191841836),(782,3350807),(784,3318049),(785,3350817),(787,3219749),(788,3252517),(789,3285285),(791,3350821),(792,103366241173652),(794,3252519),(795,3285287),(797,3350823),(798,1769972931565568044),(799,1787960941393371154),(800,1783483730447679532),(801,1801471740275482642),(802,1819512527466643500),(803,1842030525603495980),(804,14352044320389790793794),(805,14499618272979467206722),(806,14794766178158820032578),(807,1085494517279801540),(808,391858252255846407),(810,14757962747159198941214),(812,30831298194872739028860934),(813,12148088980),(815,3219781),(816,3252549),(817,20605184117700301810261828423712784412),(818,3318085),(820,99517749051542),(822,3252551),(823,3285319),(824,3318087),(826,14942340130748496445506),(827,140203907580111),(828,14610298737421724516418),(829,1153060607123661005),(830,486444288650321940),(831,391858250309730311),(832,277330608654923736974124138512),(834,262474119626695511910847709250),(835,66497561474192870334038068),(837,3318109),(840,1053947328648847525),(842,3318111),(843,1031448572636463213),(844,76773467834405365738143772),(845,1416241614287347687134003805873288013120970758),(846,1071984270167023791),(847,486444289657053225),(849,454900949786730532),(850,20771662165440356115957213199719612460),(851,32040297616812779986280454),(854,454900949786730537),(856,14610325770565971460142),(857,120960574890141),(860,139102516748436),(861,138548934582325),(862,262463237818372264577114210310),(863,1085493418573504648),(864,1117012568181407864),(865,16175112393),(868,15053034108739421585474),(871,1144046262788145329),(877,144296673057056456867193687902728659058694),(883,140754602918103),(886,3800421139084214607879),(893,34088081924117),(898,1139548160517701693),(901,16980336853),(908,427889798859579414),(913,68726255427661),(914,307042076661112988414421516332),(915,17181671631),(916,2231327530823467961437088773382162),(917,76473450421188900550377488),(918,9445872508950931800237),(919,140753663410321),(920,140753663393997),(921,9445818460806795092077),(922,1071983720276877513),(923,55531042119757),(924,68726255394893),(925,490936345016475718),(934,140204712902846),(946,8275485591804860788177345702330434),(954,9408924972660920205478),(956,1062977070778040485),(957,463926292795170823),(958,10847149439983603220486),(967,8855247863792020127785),(976,454917444139106381),(984,2150183035919168982243682177048642),(991,8523726907),(997,8389492795),(1003,9335137968324038860948),(1005,508962288934953008),(1007,572025878461669447),(1009,307041169708493860410606764060),(1016,463922444504809545),(1017,104465954152598),(1018,846777897163497629),(1019,69827377741886),(1020,51682885672982),(1021,563009333223923780),(1022,69825297276990),(1023,1148536116574019782),(1024,463922444504735766),(1025,1071984270166614182),(1026,572024230469492798),(1027,1153061708313116883),(1028,14765695186),(1029,68725181653069),(1030,990911775326240908),(1031,51682885394454),(1032,9445872506202152935572),(1033,1153061709319864540),(1034,50583374045204),(1035,69827377725500),(1036,118211393167510),(1037,8744567407048492089396),(1038,60480052568134),(1039,120960574963893),(1040,9445881522748665929948),(1041,12950091770787864870978),(1042,1153054010657964233),(1043,1153061709319733436),(1044,101712879058984),(1045,1157564759190519920),(1046,1567320846287626268),(1047,1040449725517078678),(1048,1004372544080191591),(1049,120960709206164),(1050,9408979020804452499637),(1051,119990389043703778071969810),(1052,140204712886460),(1053,136905372541112),(1054,81919253839900),(1055,959379434061930644),(1056,140753663393993),(1057,9445872508951536042172),(1058,307043285808316058171913666588),(1059,1044962122311188649),(1060,1153060607526084765),(1061,139102516822173),(1062,103366442524820),(1063,12415565864),(1064,12416016424),(1065,9445872508950931939516),(1066,9445872508949925167261),(1067,16980025501),(1068,140203437580460),(1069,1153060607592603709),(1070,69825297342526),(1071,999917327125627030),(1072,139102919516314),(1073,46733808001044),(1074,1153060609606459549),(1075,170158797759889578950296147656106563698729),(1076,14362001437),(1077,14362574934),(1078,110510986133649),(1079,127008962560169),(1080,125908377288852),(1081,69827377725493),(1082,454896551270432809),(1083,101165137199125),(1084,12349317256),(1085,45633759518740),(1086,13540387581146570522690),(1087,2271904730338006202848682145497134),(1088,1153061709319880926),(1089,32039670540121858879537158),(1090,2535603289865973153747181815087110),(1091,262473514794756239832910438466),(1092,4612194984565687156772),(1093,101167217803412),(1094,9335097462319832735940),(1095,828761849185075261),(1096,1139539361270186141),(1097,454917442998018089),(1098,486444291267928132),(1099,1053946229137195173),(1100,137454121795771),(1101,68726725238869),(1102,454892702644117542),(1103,77077654932444201771933846),(1104,69827377856604),(1105,414377900465627165),(1106,5192920853161189796119410466488524),(1107,117656267702335),(1108,68727664943149),(1109,563017031214342189),(1110,454914145604223049),(1111,8412616116498780954676),(1112,314473646348532946167048814636),(1113,563017029335531597),(1114,103366442524836),(1115,136901345706132),(1116,67623992074260),(1117,67627213692996),(1118,68725651431484),(1119,563000536661000252),(1120,508962286787174438),(1121,360328107062009863),(1122,828761849185280148),(1123,990895282651824273),(1124,4685981953163004616783),(1125,9335097462319832473764),(1126,69825297104947),(1127,98964569841716),(1128,1153061709319880894),(1129,109959686193215),(1130,116556756058175),(1131,1044961022799683748),(1132,68727664902197),(1133,68725651243059),(1134,563000534983155732),(1135,549957119701187067130858567274130766700588),(1136,12080021533),(1137,2040040),(1138,12349259797),(1139,114358941237388),(1140,46732801359901),(1141,69827176357919),(1142,563017031214735452),(1143,563017029469773901),(1144,14899929301),(1145,114359746568334),(1146,1135011022027194523),(1147,110513268007060),(1148,83018967040070),(1149,77077802650515274904338492),(1150,12349415572),(1151,16712007861),(1152,76169115852790163351765140),(1153,463926291520200745),(1154,1080990362929848399),(1155,9445818464106941554893),(1156,562997787881611284),(1157,562997787881807901),(1158,495452589698629654),(1159,572024230469492830),(1160,562996688168656916),(1161,136905372786872),(1162,1044962122512515238),(1163,1148549312122667180),(1164,118211594543302),(1165,127008291610825),(1166,9408915964908486393908),(1167,1801498680323637266),(1168,6641476447009623318580),(1169,60480052568102),(1170,828761847171096613),(1171,314470321470415540720478142508),(1172,131406002454727),(1173,16711999689),(1174,10773348927599169290248),(1175,121504558719036),(1176,101167217918100),(1177,12349513906),(1178,4685981961960171290686),(1179,140754468577481),(1180,3394583760616297144391),(1181,69827377872990),(1182,68915412937760300121620500),(1183,140753663410383),(1184,140753663353039),(1185,140751448678557),(1186,140752186957981),(1187,13490389149),(1188,563017031214735420),(1189,563012082606833700),(1190,1144052852139483223),(1191,1144052858179518559),(1192,1507478),(1193,136904701681848),(1194,846777897163456669),(1195,508946894630821896),(1196,508946894631018513),(1197,1044962122310926407),(1198,846777897162416149),(1199,9445872513900143747260),(1200,8855473099851636269140),(1201,463918595878494230),(1202,5192923286723219292046818753814569),(1203,68725651497020),(1204,122060556279953),(1205,140753394958541),(1206,9445881522748464644268),(1207,360328106927792145),(1208,463918596079820822),(1209,1144015472569794708),(1210,109411541114962),(1211,1031425481885761684),(1212,17181687889),(1213,77380661348778229997387948),(1214,9445881522744840306863),(1215,9335183005970720981142),(1216,140202162667670),(1217,55616122297514336898031710),(1218,572019282331623472),(1219,131951059410985),(1220,69827377668125),(1221,508966136420106257),(1222,9408893421071893889174),(1223,56631627399206),(1224,463926292795432998),(1225,69827377684511),(1226,77380661434353220322787509),(1227,3800484168587807080484),(1228,17181671519),(1229,562996688168853533),(1230,1071984270167023814),(1231,117112082432137),(1232,69827377872958),(1233,9445881516150320775340),(1234,1135033560404377661),(1235,127008962322503),(1236,77380587570812985120686244),(1237,9298185943824139460677),(1238,9445872513899875238061),(1239,77380587633869427754893516),(1240,9445872508401713062036),(1241,1080968925809049744),(1242,562996686692458525),(1243,77380587633866128682901678),(1244,4612194980715517313041),(1245,563012082606874641),(1246,1085478024403820680),(1247,8486403092793753395252),(1248,14647138180724012105750),(1249,122407650373614628820762655),(1250,8855473082259450224692),(1251,9371972920119111884869),(1252,117110136520873),(1253,101167217844372),(1254,98966516506685),(1255,1153054010657964239),(1256,454914145738465353),(1257,77077913385045456638517384),(1258,62129655382057),(1259,4612194980714644938793),(1260,1747442840008982597),(1261,8117414170329366110356),(1262,563009333827960868),(1263,55617265986633109827395657),(1264,382843355748802580),(1265,1842008535035437062),(1266,1153061709319749822),(1267,1153061709117513823),(1268,7584178224),(1269,30225949719762043970666502),(1270,140204713033950),(1271,22542404427784),(1272,68725584339004),(1273,1148550411030593681),(1274,1080994217999442092),(1275,4501496501875354673202),(1276,122604070322238),(1277,572019281996038214),(1278,572019281996062790),(1279,1144034165945630846),(1280,999913472190464020),(1281,130299712094288),(1282,69825297080351),(1283,17181909173),(1284,4612194981816908292169),(1285,16912310332),(1286,572025879736918076),(1287,8389484636),(1288,68725651243067),(1289,69827176046639),(1290,6174711875),(1291,307042983687519092713074475052),(1292,307042983687519092713074475057),(1293,68727664844845),(1294,1148557009375576286),(1295,7181475876),(1296,99517748903997),(1297,495452590436966473),(1298,495452590638293065),(1299,8389361723),(1300,1026940575633997924),(1301,56631425687559),(1302,1062975421309026445),(1303,59380540940324),(1304,99517748977725),(1305,463924644064911433),(1306,77380661380308928101482672),(1307,59380540940356),(1308,55531578957860),(1309,10847144905045612494854),(1310,307042983687456031321362907180),(1311,8523702366),(1312,8523595835),(1313,34088417624109),(1314,9445872508950931742893),(1315,9408924972110828986569),(1317,1144053405720756252),(1318,37782953708079925550268453),(1319,563009333827764284),(1320,4501446957881608257557),(1321,118207567093831),(1322,1153061708514386065),(1323,7181475908),(1324,69826370846779),(1325,1153061709319905487),(1326,104465551245351),(1327,125352849211455),(1328,77380587588826831726551188),(1329,2271899778577775274351287710793772),(1330,1819512527466668073),(1331,981902380337037398),(1332,50583642480708),(1333,105010944245801),(1334,32038674249289997566050320),(1335,127557309112518),(1336,1080995317645164735),(1337,77380661434356521609445582),(1338,563005485335814217),(1339,68726725271643),(1340,16643981341),(1341,56631426162767),(1342,828761849185075237),(1343,140202431144134),(1344,68726724976693),(1345,1324083581899038729),(1346,20771662165441564377594952087272538149),(1347,1886474563802689492889026859032582),(1348,12752167062),(1349,140752388219081),(1350,572019282331623504),(1351,572025879736934494),(1352,16980582584),(1353,17114800312),(1354,563012083211083824),(1355,13490389173),(1356,122112281130005146485694482),(1357,649852947255069007071352207367833952966336906442649559046),(1358,122601385640006),(1359,139102516707476),(1360,9445872513900143747292),(1361,5192923331761425261500518847054021),(1362,563012082606833717),(1363,454910296508121096),(1364,14899929298),(1365,12349243537),(1366,508963389319012425),(1367,572019281996005438),(1368,11510507469605115780338142300087450345461376262165),(1369,172882219891445379294602827415091591757868),(1370,1062977070912282788),(1371,572019281391935567),(1372,120960574963781),(1373,120960709206212),(1374,454917444139032612),(1375,1031445275242807497),(1376,9445818463007429697712),(1377,55617266225363472496631890),(1378,486444290798026772),(1379,140753663410377),(1380,563012082606710825),(1381,12349415581),(1382,959375034874765490),(1383,311992929939422357805041467422),(1384,1139543211775852689),(1385,9408884439714182586569),(1386,9445881521099398504670),(1387,14899970129),(1388,990911778547540116),(1389,1085495067035598984),(1390,120960709157065),(1391,1080983771162443888),(1393,1153061708514320574),(1394,563005483322351657),(1395,13221953686),(1396,1040432680939102358),(1397,572025878730129458),(1398,905324691513852052),(1399,828759099802173589),(1400,140752388219025),(1401,7933045790088750907454),(1402,828755250236260497),(1403,140754200436967),(1404,140754200355045),(1405,117111747281044),(1406,999919528229519510),(1407,16712081640),(1408,140204713017564),(1409,77380661420845722727334094),(1410,29140413816852),(1411,139102651064477),(1412,170158797759864816824706172689446099632134),(1413,140754468716701),(1414,122060556312777),(1415,1031445275242733716),(1416,563017029805056045),(1417,13503584176538181550119),(1419,76473265944723366846775390),(1420,14899929286),(1421,117112082899140),(1422,8449626711987856973988),(1423,140752253984965),(1424,2435204420304856301574),(1425,114362699792580),(1426,62129789542417),(1427,563000534513369133),(1428,17181909161),(1429,62129789599785),(1430,68726725247029),(1431,1315106070263636005),(1432,12349513873),(1433,1062977070777794597),(1434,9150634525732254580777),(1435,8486502191235264528584),(1436,828744800513179716),(1437,91812442480648),(1438,122060489285782),(1439,14295908548),(1440,140204713017557),(1441,138551150149807),(1442,76473782453557429774450736),(1444,11342626952),(1445,55531914371117),(1446,14765654111),(1447,9408884439712303276198),(1448,16711983305),(1449,110513268007062),(1450,32039854985043497655091206),(1451,828761849185091732),(1452,68726724984891),(1453,77077544414117043620905126),(1455,57128534157826009028919432),(1456,17114800309),(1457,2150158270771006118243477641109550),(1458,1153054010657841309),(1459,62127776063527),(1460,62126568210477),(1461,1153061707105034441),(1462,2515298598550835422096582739853378),(1463,68727664771117),(1464,18777495625973433720823837405930176548),(1465,69826371084375),(1466,30830486416546752907853830),(1467,2576128491667288936085707345477676),(1468,128657491894417),(1469,16711753897),(1470,32038969451239472898392070),(1471,727996998448221649159978024966),(1472,16711999657),(1473,130857387729065),(1474,8412679160296561352741),(1475,1080924390957080656),(1476,32038674249289998237229062),(1478,16711983273),(1479,454892702778335252),(1480,1153060608667254963),(1481,12148138134),(1482,572024230469533775),(1483,572004986935435337),(1485,103366241099940),(1486,2435204420304990543878),(1487,13503521126143398363185),(1488,15369412786),(1489,9408965508356302946476),(1490,2150158272886700121074969509773318),(1491,14765695172),(1492,14765695177),(1493,572025879736934462),(1494,21104009714348093806178778924079104028),(1496,62129655382033),(1497,8389484597),(1499,454892702644117512),(1500,2150187984958800258232302042628102),(1501,118209849475238),(1502,563017031214809165),(1503,1819524075560099884),(1504,454892702174257172),(1505,20771479616327491572077834781940203566),(1506,14295695496),(1507,1182075623922992485177106525844959055028043804),(1508,1010197460063806521014512951362),(1509,13221953684),(1510,129757943210210),(1511,55528894341140),(1512,101165607075976),(1513,139104395952329),(1514,262471398990104467994314948614),(1515,12148064406),(1516,152464114477156870634677911001743218573320),(1517,99516339634312),(1518,7181320242),(1519,14429913224),(1520,99517749035156),(1521,62129655373895),(1522,10537320584),(1524,10537320593),(1525,29140078370836),(1526,139102651064516),(1527,309517956776590750106926620691),(1528,16980304085),(1529,14905518706793661481010),(1531,9482761497348356694231),(1532,1085493417768173764),(1533,262474420603564631530274103335),(1534,572019281391763503),(1535,727935039929924648096275660806),(1538,9445813950603655184400),(1540,119688268305299409180672066),(1542,1139532215181967388),(1545,2150190453584696618410583085318162)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510930,get4 s2510930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109c1e080670c29 0xe3c00283fb0692 0x1a363168a9887f7 0xa6c1a483451185) (w 0x19fc34686650cea 0xf6419083fb0002 0x141c783a90756 0x1c5a1fdc1290132)) (q (w 0x20d43f0868d8852 0x1f5235bc019083a 0x1f7435b88c38532 0x1f5441a87e09493) (w 0x26452487629533 0x10c21fdc3fb0252 0x192c3f1868f018e 0x8344bf4a498642))) (q (q (w 0x4be0978a451542 0x2cac09785db1055 0x1c2438f80890e26 0xd141a784270782) (w 0x10740028a490692 0x165444b412f87ce 0x16ec2d989a902a6 0x206e00c875f1036)) (q (w 0x35c4bf8bff11f1 0x13c45228aa11352 0xf9c106871b051e 0xa3c1f3881b0e26) (w 0x17943b3481b8146 0x225e2f2871a9057 0x18e43f1881b110d 0x225c00283210cea)))) (q (q (q (w 0x10941c784290252 0x14345f9481b8132 0x59408f45bf8b7e 0x2cac29d82df0e4a) (w 0x2f7433a81b10b7e 0x16fc40d871e8b7f 0x4bc2148425110e 0xfec5ee8129000a)) (q (w 0xeac190809907b2 0x10c2097c38f0752 0x221c34782bb0ca2 0x199431645bf8c96) (w 0xa4172892d0536 0xd241a283c10046 0x24b401483c08ca3 0x221c31682bb0062))) (q (q (w 0x4bc40dc6510cea 0xea41d583d90642 0x264002838f17ba 0x1bea097c3fb0252) (w 0x279442283fb84ca 0x1d8c34385db0362 0x25fe1f3841d0eda 0x2cbc1e082c10885)) (q (w 0x2f5433f8619011a 0x1f8c316866b00d6 0xe941c786750c96 0x1a642ed81a6948b) (w 0x1a6635b87d4834f 0x140d383f1148a 0x109c1e983e7083a 0x29141f888448d6f))))) (q (q (q (q (w 0x109c35b82990362 0x1ade002897f07a6 0x1adc38983250e41 0x25da35bc3e7083a) (w 0x1dac3e2820d03a6 0x103c52d831692ff 0x176c343876707fe 0x1c92343c0190eda)) (q (w 0xa1429d831b02ce 0x142c34381b11656 0x176c2e985cf04ca 0x2d52343c76d0b22) (w 0x291621084271036 0x1f02524c0191531 0xc9619285db09ee 0x1fa43cb85e51049))) (q (q (w 0x1ac5228291064a 0x2924002838f034e 0x69e20e806912fe 0x17c31686390285) (w 0x270c40d88870287 0xc962108427148a 0x7aa27bc0191069 0x642ed81d3041a)) (q (w 0x27fc1ae854883d7 0x1794256838317f2 0x1fa43cb83ff09e2 0xc6414881eb0f8e) (w 0xe3c52481a7064a 0x1a44bf841d000a 0xc1c19241a7851e 0x1a1c0d382990362)))) (q (q (q (w 0x107400284270842 0x1a44bf86b7074e 0x20d438d41a7871e 0x17041e043078032) (w 0x1526002838f0c2a 0x1a44bf83070e11 0xfec37243078e42 0xfee2ed85910ba6)) (q (w 0xfea2e0c54913d5 0x1c842c885db10ca 0x69c38483070362 0x69e034897f083a) (w 0x206c33a81430a91 0x50e002838f0522 0x2112183c00508fe 0x6c418383a7014e))) (q (q (w 0xfee2148708860f 0x50c443447f834e 0x35c33f4687800a 0x18c0e8888b0d6f) (w 0x140a48bdd041a 0x1cac602414980d2 0x74642b86e50196 0x32c1e0803702c5)) (q (w 0x19fc2f586150bfe 0x1b940f6806b01ae 0x10a40348005041a 0x104c1c7814903a6) (w 0xc640a1841d03a2 0x10941c781490d0e 0x10a444b8429083e 0x58e0358bd48287)))))) (q (q (q (q (q (w 0x7b406b867f0dca 0x1a41c7820d10ae 0xe3c1d3800503a6 0x109421481430d32) (w 0xc1a0a1c47f034e 0x141c781430532 0x69c212841f0852 0x74653e867e8287)) (q (w 0x69c21481430e3d 0x4be09781290132 0x27b20a1c5ad0fa9 0x125c23741a78a5a) (w 0x1f840a187c8860f 0x1ac37241438f7a 0xc1e22c830688ff 0xcca0acc01902b1))) (q (q (w 0x6444843338032 0x94600c82508b5b 0x22920bac01902e9 0x6434845eb8032) (w 0x1a4600c88588bff 0x263234cc0191329 0x644e9472b8032 0xc5e00c8316906b)) (q (w 0x26da42cc01912f5 0x644b648658032 0x224600c8b789117 0x422452c0191745) (w 0x6444f41098032 0x14860c085208033 0x39244fc59d025d 0x3924b6c60d0c56)))) (q (q (q (w 0x884321497b82ca 0x189431580d50ac2 0xf6c53b89f112f6 0xe940978a0f0d0e) (w 0x4a4328867f0002 0x1962110c38f0132 0x18c1e0856105b6 0x4a41c7854900be)) (q (w 0x197406a856085b7 0xb6c584829b00c6 0x2641c7868707b6 0x88409780050252) (w 0x1402f861481ab 0x5260a4876285b7 0x88406a82db0e31 0xe3c09481490132))) (q (q (w 0xa4011892c81ab 0x2cbc22182218782 0xb141e045498cfe 0x189c337854905b6) (w 0x2284218868f0d26 0xbdc17d82910646 0x4a404c838f01aa 0x88206ac3a5025e)) (q (w 0x1834324862b0692 0x403881490c12 0x2bac5674221800a 0x18c1a48bb90f62) (w 0x1416d8b210782 0x17c03845498442 0xc24443861112c6 0x18ac5974611800a))))) (q (q (q (q (w 0x2c84306867f0dda 0x14094838f00e2 0x194416d83c08c1b 0x2b1a312c2f70692) (w 0x206c2e046438bbe 0x27c42d78323064a 0xfcc1248149074e 0x4a404c838f00d6)) (q (w 0x3fc08c45c1800a 0x16bc123863d01ca 0x1a54191862714ca 0x3542188acf0d1e) (w 0x289c00281290132 0x2e72218c38f074e 0x18c2328c005011a 0x32401b463183a6))) (q (q (w 0x189c31d860716fe 0x1976162866b0ce6 0x433f896d00e1 0x18c603486308d0f) (w 0x18c44df83010ebd 0x1a1c32e847913aa 0x91c32883c10562 0xa4419185af046a)) (q (w 0x4a404c83250636 0xe9c14785c1000a 0x66c08c4301871e 0x11f4317864712f6) (w 0xf044b185610eca 0x29dc02f806316de 0x10c430682fb07b6 0x4a404c830101aa)))) (q (q (q (w 0xe9c51385c1000a 0x109c31240d5871e 0x2641c783a701aa 0x74c5d040d58252) (w 0x88a180c6f505f7 0x21a111c867034a 0x3942b0811908fa 0x8ec12385a314ca)) (q (w 0x2b3c33a86290446 0x18c1e083491812 0x4a41c78b21173a 0xfbc04c83d3000a) (w 0x3541e983ef0442 0x17040948099071e 0x282c0e48a2081ab 0xe3c06a876317ba))) (q (q (w 0x356034889f0252 0x33e32080cf0ac1 0x91c4548a850231 0x9b41348bbf035e) (w 0x11ec49689a1006e 0xf044b1856108fa 0x8843068b9d00c6 0x10a42a484250cea)) (q (w 0x107c2e0858311de 0x181c317838f0252 0x26400280d51792 0x356094838f0292) (w 0xa6c0a4c0330199 0x21c31182218cca 0x168c2b0865901a6 0xa6c0a482e481a7))))))) (q (q (q (q (q (q (w 0x199c18dc6210537 0x121c07f86470c8a 0xf0430a806701a6 0x2b3c1a48345069e) (w 0x91c11d80051036 0x76c5e383c081a7 0x18b431c808b0cc2 0x270c52286790612)) (q (w 0x1440d80d3084e 0x66c0d78a6c81a7 0x18b43108220864b 0x39608c811d01ca) (w 0xa1407281830d4d 0x3963528587064a 0x1aa431186650535 0x15542d484eb0d56))) (q (q (w 0xc6a072c0e50902 0x9d432986570cbe 0x4f409c81a5050a 0x2cac30a806701ca) (w 0xd241a2834f0782 0x396002881b159e 0x34c07284270445 0xf641d580050252)) (q (w 0xea41f789090132 0x2a6a069c38f01aa 0x47a072c23b048e 0x16a40d281650292) (w 0x1ec41e080e510ce 0x188c33081db0ac2 0x19e4443862f0c76 0x10a421285831792)))) (q (q (q (w 0x14094881b01a6 0x242404c83d90756 0xe3c06a83a907de 0x1be40e48a3081a7) (w 0x34c3b18bdd1416 0x242444f8129071e 0xf02069c12f01aa 0x16ba06ac11d0046)) (q (w 0x265a072c9dd124a 0x2ee430d812f849e 0x19fc5ce83c10692 0x16bc2c3846309d2) (w 0x4a404c89f10b56 0xe9c4568723000a 0x2c8209cc0d3071e 0x117433f856100c6))) (q (q (w 0x141ed8a7708c6 0x6140c189a0827b 0x76e2c18a130232 0x88608e82dd0a7d) (w 0x15840e7812f0c89 0x1154233859f09d2 0x88e2cf89f6825f 0x9d606480370239)) (q (w 0x19d4567860314ca 0xd245dc824f0cf2 0x14000805f0782 0xd2407e80d48537) (w 0x183c32485f514ca 0x140388b210c12 0x160c4fb88a081ab 0x4f406a80630536))))) (q (q (q (q (w 0xe9c5138139048e 0x2641c78815115a 0x35606987230252 0x19d4532824f04e9) (w 0x145dc86790c06 0x4bc06d84630f96 0x2b3c04583c11772 0x41e980050cea)) (q (w 0x1c245ed86e481fb 0x18e451d8139805e 0x4e609c811e827b 0x6bc32080370449) (w 0x4f430281390336 0x15542d4823b048e 0x1c2201bc29508ce 0xc9414282651512))) (q (q (w 0x11842b085870b46 0x88c40e803701b6 0x109c1e0808900ce 0x407e8349069e) (w 0x1c8c04c8129071e 0xde069829501aa 0x118c22187cb14c9 0x2343bd867f0782)) (q (w 0x19d4567866d0be2 0x2d6419240fd8cf2 0x168c41b86408273 0x118c0cd81390476) (w 0x19fc2bf811d08c2 0xf0430a80290046 0xdc07e8349084e 0x14094838f052a)))) (q (q (q (w 0x3541e980d30e46 0x293423240378132 0x44a07ec455025e 0x44e08c82850306) (w 0x44c53280c10451 0x19d4235859f0b4a 0x4e61e983491772 0x4540c482210a35)) (q (w 0x2f64589853a822b 0x32405f8115023a 0x8ec30d8a6504d6 0x4e406d8a4d149e) (w 0x2b3c35a80fd1772 0x1841e083490cea 0xf4c000805f00c6 0x2fe305807080c3))) (q (q (w 0xa4011854b0239 0xd2421383c11642 0x18405f861f1812 0x4a41c780370756) (w 0x3540698723000a 0x4bc5dc40378132 0x16a2030c0010cea 0xf04033822305d2)) (q (w 0x1862c181db00c2 0x73c03389270db5 0x11845df85610b8e 0xe3c14a806101b6) (w 0x1c8c21286750b06 0x1404c83d301a6 0x237c08940618002 0x13a426e85a516ee)))))) (q (q (q (q (q (w 0x19d435a846b03b6 0x44e1e984251772 0x29940c281490239 0x293c2e3823b0c36) (w 0x44c06d8a4d177e 0x18c1e080fd1772 0x403083ab00be 0x19d42c18429071e)) (q (w 0xf4c0698723084a 0xdc5e4862301aa 0x18fa030c099000a 0x118c2b085a90476) (w 0xeac2f8867f08c2 0x160c33c8061017e 0x3541e98037084a 0x140948099071e))) (q (q (w 0x190201bc0d30e46 0x17c437d81190306 0x118c274867f02fa 0x22b41d385af00d6) (w 0xfcc124823f1212 0x34c002838f006e 0x8d44aa86f8806f 0x282c10680d707e6)) (q (w 0xdc3b18a1f141e 0xde2ce80d30252 0xeaa030c1d317c1 0x251c38040bf82c6) (w 0x1f9a06ac76b041a 0xac4221864f0362 0x1dec04687d10782 0x35403585fb01b7)))) (q (q (q (w 0x108433c83090cda 0x26438f8795084e 0x22b401b80050252 0xe9c14b828f0752) (w 0x1c8206ac0d3071e 0x231442c40fd83d6 0x10742ed81d3041a 0xe3c1d480690132)) (q (w 0x7b435b85f08227 0x292c0e9820d00d6 0x109c21086790226 0x1a404c800501fa) (w 0xe3c1d382970752 0x1e3a07ec0d501a6 0x113c089c3650706 0x1d642ed89ed0a16))) (q (q (w 0x4a406a80fd0eda 0xe3c4568099083a 0x11fc2f840d581a6 0x8340f680d70cfe) (w 0x19e421481d310ae 0x107c1d38297084a 0x3542de894f000a 0x34c1c783a900d2)) (q (w 0x1c241dc8099006e 0x4a404c80d50852 0x251c053870081ab 0x1f9a07ec0370f2a) (w 0x45c37089f30fb6 0x28e439b82e712de 0x3f430c81630fc6 0x34c20e8005074a))))) (q (q (q (q (w 0x109c01b83d307ce 0x11e425f40fd8132 0xac45dc82ef05e2 0x22c1e0803f022b) (w 0x19b406d86790be2 0xa5414b89ab0cf2 0x109c07e83ab051e 0xe3c38f87ef041a)) (q (w 0x34c22d80050ae2 0x26401b80d507a6 0x22411c40db8222 0xd141a783c11656) (w 0x176c22540fd8692 0x1a40e881628233 0x452097c005071e 0x22406b83c10cfe))) (q (q (w 0x4445ab81ed0022 0xa3c14a879700f6 0x292c1f8812f0756 0x74c10680fd0232) (w 0x142b8838f01b6 0xf9c1e980d308b6 0x4604c841d01aa 0x1154595891d0ec1)) (q (w 0x36e28587a10e6e 0x24f207ec113088d 0x1d64457861902c6 0x142c06d87e301fa) (w 0x1c242ed842713da 0xe3c008876b0eda 0x116c20e80050252 0xf4c1f3803701a6)))) (q (q (q (w 0x2532008c09901aa 0x4404c85bd006e 0x1364054828481b7 0x1a403040a98362) (w 0x28e414b80d70756 0x2a404c40618fc6 0x1b42054c0d3000a 0xa5438d8ad117a6)) (q (w 0x74c106812f0756 0xe3c03080cb0152 0xdc069841d000a 0x10a406a83d307ce) (w 0x36c0088099084a 0x4a400884290e12 0xa6452440118132 0x4a43b18099083a))) (q (q (w 0x1a3401b80110fba 0xbb2008c0990022 0xb042f840378952 0xea433c83c100d6) (w 0x1dd2030c38f0e46 0x39204cc10b0946 0xd1417040a989ba 0x12ec56d40d38692)) (q (w 0x25d404d40d5808e 0x2206dc047137a 0x28ac3be40098d32 0x3f6024802081cb) (w 0x782089c46301c5 0x10c36841158ab2 0x1d04321874e8253 0x1c22097c8ad0152)))))))) (q (q (q (q (q (q (q (w 0x9043224139884e 0x25dc3a3413d846e 0x441c78755025e 0x74c40a8069083a) (w 0x3cc42c412f841a 0x1e2a0a4c1d30dde 0x28c030826315aa 0x23dc3c885df0292)) (q (w 0x285420e83490776 0x2a41c788ad025e 0x18640a8069041a 0x263c3c580db0f99) (w 0x224574866901f6 0x4bc0e980610782 0x834054838f115a 0x1fa2030c81500d2))) (q (q (w 0x2a4030879701b6 0x2054034838f115a 0x1a42030c12f041a 0x1eec085820101e6) (w 0x17c403583010c22 0x1c4c21386790b7e 0x4bc17580610f8e 0xe3c1d38a1500d2)) (q (w 0x8340e981d7102a 0xc8c44785ae80c3 0xe9c40a806900c2 0x18610681d3071e) (w 0x1841ed888f0b55 0x205403481d3041a 0x2a608a85aa80c3 0x36e596824508c6)))) (q (q (q (w 0x23dc45741158e7a 0x45410880db08b6 0x126c172874081b7 0x120423b80230e92) (w 0xd141a780d70782 0x155455881e10692 0x16ac4f8800b0ab2 0x2cb412284db0646)) (q (w 0xa3c50a873d0e8e 0xe3c1d3806101b6 0x456008881500d2 0x18441e089a70ec1) (w 0x16fc2f8806b00be 0x1ae3af838f0cf2 0x1ac14888f70eb1 0x285438484270842))) (q (q (w 0xe3c1d3806101b6 0x844008881500d2 0x199417f4115822a 0x38c1e0862d0046) (w 0x2c9c0f08349068a 0x27c400585591562 0x2cb412283230b56 0x285403080db022a)) (q (w 0xe3c40a8069074e 0x1a440a40618022 0x1d4c4d588f701b7 0x1f4208ac20d0022) (w 0x26615882b90132 0xe9a097c0471379 0x1841c7845b022a 0x1f1406d82ea822b))))) (q (q (q (q (w 0x440308753022a 0x1c7c2a08794822b 0xe9c034821111ee 0x1e0408a876b0752) (w 0x441c780610ea6 0x45615d83c080c3 0x11a20a4c8f70e19 0x31c383416388aa)) (q (w 0x1c4a0c4c6e902fb 0x2b0c42c41cf818e 0x441c787550bb6 0x220e8c20d03a6) (w 0x4ec0e840098bb6 0x2c2a09dc061083a 0x16b441341d18bb6 0x7ae25d8ac083b7))) (q (q (w 0x1d6422d829100d5 0x109c21088f7115e 0x4439e8709109e 0x2054034813b000a) (w 0x76a035c38f074e 0x9e42ce86e503b2 0x1ba20f6c5db13ca 0x76c377422183a2)) (q (w 0x88410888f7181a 0x279413c81ed0a82 0xe9c035806f0bb6 0xe3c002881500d2) (w 0x186030841d0022 0x23dc3cb85410e41 0x8441d483a700d2 0x1843aa87830eda)))) (q (q (q (w 0x186008838f0276 0x1d4c3ca821711ed 0x4ee06386e880d7 0x944504810d0e91) (w 0x2043a7874713b6 0x1a4442c82010bbe 0x1dc54b874104ae 0x8340e980110dd2)) (q (w 0x1a4412883508103 0x9443fa41ed84f2 0x74c0f68201020e 0x7c20f6c20d00ee) (w 0x1a44073803d16be 0x1bda10bc1d30402 0x85c07d810b1322 0xbac47b86f50dde))) (q (q (w 0xfcc04081ed00f6 0x83403083e7083a 0x4408c87528103 0x42c4c887d08447) (w 0x1ac10b822581f6 0x1ec106801112fe 0x107404082230232 0x1b32035c06107ce)) (q (w 0x176c0ed40818192 0x11ac12380e083b7 0x21bc3af84dd149e 0x2241e082b1137e) (w 0x248417342178e7a 0x85c04a802f0086 0x85e3ac873d0422 0xb9c4df802f1069)))))) (q (q (q (q (q (w 0x177c226836505c2 0x23dc3ac82170ece 0x26fa10bc73d0422 0xf04111c2b110de) (w 0x22bc2df85fb0116 0x23dc3ac8217052a 0x8441f3841d071e 0x2b3c18480110e7a)) (q (w 0x302431483ef07a6 0x4e4035875700c2 0x1841f986eb00ea 0x4643b5413980d6) (w 0xf9c20e806b0272 0x6d4422406b80c2 0x184c069870c8273 0x1c5210bc069074a))) (q (q (w 0x7242ae8ae90902 0x1c1c108821703c6 0xd241a783c10112 0xf4c008838f159e) (w 0x91403083ef000a 0x23408a421780d6 0x2c4f181e2822b 0x109c184838f022a)) (q (w 0x25a43a04239800a 0x21bc3c4423f8d96 0xb043c8878b154a 0x1b441e089f30562) (w 0xe9400588f7011a 0x8fc108838f00d2 0x3241f782450472 0x4420e83e707a6)))) (q (q (q (w 0x16a4231888684af 0xeac0f181e70ab2 0x85c213823904ae 0xf4c1c783ef048a) (w 0x85e030806b000a 0x76a131c1190e3d 0x1d4c2ed89e504f2 0x9e608c879484eb)) (q (w 0x46404c81390fcd 0xb9c2f78601006a 0x23dc13c811505c2 0x1a403682750422) (w 0x1f8c18e83210756 0xe3c10b8263084e 0xf4c1f3841d0022 0x266030806b000a))) (q (q (w 0x1bbc36283851401 0x1b9412b82390192 0x10741c783ef048a 0x464380413987a6) (w 0xf9c20e80990272 0x5f204cc06b00c2 0x2ba438a41398022 0xd3c1e084810112)) (q (w 0x8440638acf0692 0x23a40e4855d0272 0xe3c002809907e2 0x186035806107a6) (w 0x1f4a035c0ef1735 0x71c3aa409990de 0x1c0a09cc7030022 0x71e108817d9596))))) (q (q (q (q (w 0x1c8406380610271 0x31c0e3406180c2 0x71e47288148273 0x204a00cc6910031) (w 0x2240e3421789f2 0x5ac2b041c78ff2 0x7940f185fb08c2 0x176410b416b8756)) (q (w 0x248c0ea8a5c842f 0x142c294874902b2 0x1d1c348888b08ae 0x85e2ec8821042e) (w 0xe3c1d480c705b5 0xef401583a909aa 0x1bda11cc7f9071e 0x7b457486ef0572))) (q (q (w 0x1ba20f6caed03a6 0x1ec00881ed04a6 0xf9c0448011109e 0x1fe41c783bd07e6) (w 0xf404a41ed8472 0x1cf4427815084a7 0xfcc0f686eb02a3 0x443fc80890472)) (q (w 0x74c462872a83db 0x36c008884f0112 0x177c3f342398ff2 0x22b438942578bb6) (w 0x18411c42638e1a 0x11644df83bc8473 0x22bc07584ff08ea 0x1cf41c783a7051e)))) (q (q (q (w 0x1cf400c876b0022 0x36c57642758022 0x213c3fc808904ea 0x7b411c80110e7a) (w 0x21943f940db80c2 0x16442ed80890326 0x64e00887530ff2 0x25fc5eb82250f29)) (q (w 0xf9c0c98aed0012 0x7b406d87f90112 0x1ec008884f00c2 0xacc1eb80be8013) (w 0x1d6205fc3eb071e 0x54437580bf16a6 0x1cf4002838f077a 0x2340458011109e))) (q (q (w 0x243fc80890e12 0x552004c06101b6 0x7341eb85a908c6 0x78c0f383ab0ab2) (w 0x55206dc9f1071e 0x1f420a8c3a902d6 0x76a0aac9ab10de 0x30241d3416b834e)) (q (w 0x64e1c782b307ae 0x69e3a0886d0d95 0x184c368821115e9 0x22416d80c9034e) (w 0x1b42f8819300d2 0x4412289f101b6 0x1d2206dc02b000a 0x191415c821d122e))))))) (q (q (q (q (q (q (w 0x6d40d081ab034e 0x1d3c445850b0a76 0x204c10b84db02ee 0x1d4c37485db0826) (w 0x7b606486e08327 0x64c112c21104a5 0x1a406d80890022 0x1b401585f700de)) (q (w 0x104c0b54193800a 0xe3c0c983bc82d7 0x64e00480610ff2 0x1d0421d8937062d) (w 0x1482110c5db0442 0x17bc29c853f0d5e 0xf4411082b905b2 0x1d3c26d8be30fc6))) (q (q (w 0x22400282171026 0xea419083e70056 0x1d4c2ed81930756 0xe3c1de80db0022) (w 0x31c00480610ff2 0x1fe400887070116 0x11c5a4421780c2 0x8e6044870d0443)) (q (w 0x9d61088b530f29 0x9740bc84350165 0x80c13b88130232 0x8e404581510392) (w 0x84400c85db000a 0xe3c1d483e704ea 0x22411086ef0112 0x2a1c11a88388167)))) (q (q (q (w 0x21920a8c3e7000a 0x1644108820312fa 0x17dc04385610392 0x5542ed81510116) (w 0xacc14a87e307aa 0x1405982d70572 0xf9c01582b10112 0xe3c1d583a90642)) (q (w 0x844574878a810f 0x17c41108679057e 0xfac0e481cd07ae 0x1410b808711d2) (w 0xef406d802b0112 0xea419080610ff2 0x241c781930756 0x21e5a987968013))) (q (q (w 0xb5c15c8099138d 0x74c57440998562 0x1d5403482248167 0x243fc80890022) (w 0x15ac423415180c2 0x64e254815595d2 0x443aa8211010d 0x2403087f90112)) (q (w 0xef40a883ab0132 0xe3c03080090eaa 0x42c10040098022 0x21e214870680c3) (w 0x1c1a04cc0110012 0x213c4b941519326 0x1dc0c442038b7a 0x2643fc80890406))))) (q (q (q (q (w 0x171a04cc0090022 0x8c17142038a2a 0x26210bc2bb0782 0xb9a04cc07b0cb6) (w 0xe944424221863a 0x19c0af422580be 0xfa45dc847b0ac2 0x9b41a58225102a)) (q (w 0x160c3fb893b11de 0xef401582891482 0x19e00487f9071e 0xafc48785890fc5) (w 0x2641fd800882bf 0x1d5c05f8b9c844b 0xe9c1de802b0132 0x1fe41c783ab00be))) (q (q (w 0x2bb43ac40bf844a 0x4439e884f017e 0x1fe41d580690112 0x2fe04c8225071e) (w 0x71a111c223115d 0xd945b641c7874a 0x2714177898316e6 0x11c3ab812f0ece)) (q (w 0x205419081930ec2 0x64c3b082bf038e 0x1fe41588089109e 0x88c16b8067051e) (w 0x1cf4004838f077a 0x89405f80990022 0x664422871a80cf 0x35c09a81310946)))) (q (q (q (w 0x42c43787131472 0xb9c158802f0e2a 0x2f2418e83c112c6 0x1bc001800b05b6) (w 0x19c1c782170756 0x844004841f0852 0x2e1c783a7000a 0xeac03482110291)) (q (w 0x240058429071e 0x2660b281e08017 0x2fe2e38b9f0509 0x1c1a0a4c5e5139d) (w 0x2421480110016 0x16a40b280e28017 0xdc20c9c24503ce 0x32c2e182e50a76))) (q (q (w 0x5741e082850046 0x38c5d283d702ca 0x90c47481e7039a 0xe940338011071e) (w 0xc24317864b0d06 0x24212841f0642 0x8e3f18295050e 0x258c158886f0e29)) (q (w 0xa540c940e38782 0x242c180670022 0x5744a3870c82bb 0x84421483f30dca) (w 0xc84184862f074a 0xa1c0048425083e 0xc84212802282bb 0x240ae8287083e)))))) (q (q (q (q (q (w 0x64e50982848047 0x221c5e78bbf16ee 0x90c47485590396 0x19d40ae87e30046) (w 0x107c03383a50642 0x2c1438009084a 0x19c43980088047 0x38e04480e282bb)) (q (w 0xd941b688970899 0xbc02182e50d8e 0x1bc43b83d703b2 0xa1c033881500da) (w 0x98c38680e30e3e 0x57440a806911ee 0x10a420e838f0046 0x8440058009083e))) (q (q (w 0x79c0b281128017 0x14ea011c2450b52 0x2c38340e38a2a 0x2e00480110852) (w 0xe9c03685f11811 0x18a401141138756 0x44c2c183a51812 0xef4015893b0696)) (q (w 0x2df2011c38f000a 0xea4588827d00da 0xac0c38023102e 0x143fc83bd1276) (w 0x441c785830fee 0x8e00580670012 0x2ce2089c4a302a9 0x2c1c787f90112)))) (q (q (q (w 0xd411041558422 0x734067403582fe 0x162454386150482 0x2eb4331826f04da) (w 0xac1908287071e 0x33e15c82951482 0xa1c0638243150d 0x23c0e6822682bb)) (q (w 0xafc2fc86710cea 0x2d4c120878b177e 0x9bc1038a870216 0x5745d680cf04ca) (w 0x2241088321050e 0x1fe41c783bd0056 0x8c00580670012 0xac0ae402382aa))) (q (q (w 0xe3c1de8009019e 0x33e033800b0ff2 0xf720aac82d0589 0x2e940bf85590186) (w 0xe9c1488b970d36 0xef4015800300da 0x4a2061c38f0752 0xb6c06180950192)) (q (w 0x22457683bd0056 0x1400580090ff2 0xe3c1d480690422 0xd2011c0670046) (w 0x17bc13780c90c02 0xeac036800305b6 0x19c00480db019e 0xe3c1de802b0e7e))))) (q (q (q (q (w 0x2c00880230ff2 0x33e06481a6806b 0x2241d5806905b6 0x19c434581548253) (w 0x9043a78bbf02be 0x2eb41378a8717a6 0x1d4c094832102ba 0x1cfc033800901b6)) (q (w 0x1fe41c783bd0056 0xd43a083e70016 0x33a01ac0230022 0xea403482db0186) (w 0x1cfc0338009006a 0xe3c1de802b0112 0x2c00880230ff2 0x2e18e82e08013))) (q (q (w 0x171c3e4826500c1 0x133c26684d11446 0x1be411a87f48047 0x134426583f30b52) (w 0x21bc3e440358ec6 0x287c15882c10f7a 0x1a342e240678782 0x30e00484cd09a2)) (q (w 0x3ec08584830f91 0x1192067c4cf099a 0x1f2443787bd052a 0x133c26684cb1446) (w 0x36e00880090e96 0x19bc08184830589 0xd43ee41298c6e 0x18c40a83e70232)))) (q (q (q (w 0xac406d8129123e 0x33c10280890782 0xc0c268838f0ac2 0x1d2c26784cd028a) (w 0x74c06187e10022 0x10740048763041a 0x3840448066806b 0x247c067862b040a)) (q (w 0x4fc1c780350002 0x8340e980110e96 0x81201ac0090ec6 0x1d2c3fc8089019e) (w 0xd4031c0110012 0x243b181d3041a 0x3bc50f87bc806b 0x8c3c6406781ae))) (q (q (w 0xca408c88f70fc2 0x2ecc3ee806900de 0x15840e480110e96 0xe3c01a84cf09a2) (w 0x812011c41d0012 0x33c0e480db12ea 0x133c1c784d10ac2 0x30e00480110e96)) (q (w 0xd943f085db088d 0x1f5438b85390852 0x107426684cb01aa 0xeac1f3828f0e96) (w 0x2ecc3ee8023102a 0x1e341c780350022 0x72403180090186 0x133c1c784d10ac2))))))))) (q (q (q (q (q (q (q (q (w 0x4400488510012 0x48c0e989008013 0x8e282876a8023 0x804098816f0d21) (w 0x18e07688b6806b 0x1db40048a930ed1 0x141400888fe8187 0x10a438e4011916e)) (q (w 0x36e19087e2819f 0x29e2070c0771395 0x38400486ff0012 0x38403b806281c3) (w 0x4603d80e10022 0x1c22031c07b12e5 0x1dac00880e19326 0x2400887690a0a))) (q (q (w 0x232a008c0110186 0x82c3b440c381d6 0x4600480110426 0x1b02091c9630f9d) (w 0xe0436041298802 0x25c43e7413f86f2 0x252414a88ba828b 0x1044360415589ba)) (q (w 0x1bfa0aec43b086a 0xe24228417f94f2 0x23aa0e3c5e5034f 0x31c37f41d98b02) (w 0x88612d8954842f 0x15da111c5e51541 0x31c38f42258972 0x22ec47642278e02)))) (q (q (q (w 0xae44fe871a8473 0x31c38642638e1a 0x138c5e142758dde 0x9f62aa8b7084f3) (w 0xa6629f83470a75 0x15d214dc9930e39 0x65c2d642b38bba 0xafc21283bc8577)) (q (w 0xb1629589ec8583 0x11da094c4110251 0x1b0216cc4f3053e 0xc5a174c4350876) (w 0x103c18b42eb8802 0xa6c3f642ed87fe 0x44c494880285e3 0x64a089c10b15d2))) (q (q (w 0x2b2c37f419384da 0xe3c008899b05ff 0xe940f143018012 0x8441804303965a) (w 0x1c6a180c0090fd6 0x23ac38d431b9326 0x684071431d8fd2 0x9144a4831c864b)) (q (w 0x266c0be431d8022 0x441c7831d0b06 0x5f610d85e70bba 0xc760378acb0e01) (w 0xca63f788eb0e3d 0xca42ac831d03c5 0x2b2c35d431d8022 0x17740be8011063a))))) (q (q (q (q (w 0x46180821b0602 0x5f62c188eb0e25 0x1f142ee831d8f8e 0x1b7a008c3010022) (w 0x2244b143018192 0x1c7406382fe8653 0x14ac16842ff8012 0xbfe10882fe86a3)) (q (w 0x4617f8b8d0021 0x186a1ddc35f05dd 0x13aa1ebc3ef07d2 0xccc06a43db8afa) (w 0x1b0206ac383025e 0x86c112412f886a 0x84e1098a92844b 0x4617f80111651))) (q (q (w 0xf7620f8589121d 0x8040ea89171005 0xeac06d83a887e3 0xffc20786c081b7) (w 0x108605e871c87f7 0x1e4a213c0c90e39 0x104c0ed4431926e 0x110e1378aae83b7)) (q (w 0xf9c20988a30dfd 0x117611a80b488af 0x118620988e90dfd 0x4617f85e30021) (w 0xbfe0088b2905fd 0x1a7a13dc1d504f5 0x279223dc5bb09b6 0x11f62c885d106c2)))) (q (q (q (w 0x28ec08f8635033d 0x79c42d867c833f 0x12e6258857488ff 0x172428a851304f9) (w 0x123a13eca050b96 0x4260ac81090a5a 0x5fa25fc29f1119 0x14a444544d589da)) (q (w 0x1e4a26cc5ad04ba 0x135628285e509aa 0x249a274c3e71029 0x146e2e485c504d2) (w 0x20e2290c2950d59 0x8d429045418826 0x104c2f2829508f6 0xe3c0f9806f0dfe))) (q (q (w 0xe3c22b884288f7 0x115e2f2847b0f86 0x1f3c15c80cf0779 0x1fb42b18bcd092e) (w 0xe3c20988211542 0x179423d87c309e2 0x135428287690ea2 0x148624b8ab4819f)) (q (w 0x5cc4d4828f13c1 0x13a4550859504be 0x179423d87c309e2 0x1bfc0378457046a) (w 0x14143a880cf0ed2 0x14b42d640cf89aa 0x14b444544579116 0x115e12e845688f7)))))) (q (q (q (q (q (w 0x13562d9896b135d 0x16ca274c5f70279 0x2f322a4c4fd0832 0x1c922a5c5b30ac6) (w 0xac16d4577863e 0x15f610a8a928057 0x11ea2bfc32f135d 0x1c820edc1db029a)) (q (w 0x16ca23dc703018e 0x15dc595457f8afe 0x109420f80da8aef 0x169616e8b2a8b47) (w 0xcfa090c50f0241 0xa7c20c837d009a 0x2dac097437d89fa 0x1e4c209844b0862))) (q (q (w 0x1c7410b87ed0bb6 0x4bc22544198a0a 0x170606c81e08b7f 0x231a2f7c1df1825) (w 0x32436f85f980ea 0x104c300c71d046a 0x3740f382430dfe 0x180e28287690ea2)) (q (w 0x35c00b845d03cd 0x104c153807508e6 0x85c24d84590ed2 0x1e4c30187c30e3a) (w 0x1efc12742178a0a 0x138426f89fd16e6 0x1f6406e889d145e 0x1d443b481b10efe)))) (q (q (q (w 0x1f9410b87cf0a1a 0x93e20c80cf0a0a 0x11762ce838f0b45 0xea4190815f0779) (w 0x16741c7845d0756 0xfac160888682bf 0xe3c1d583a90642 0x93c0af877f0fb2)) (q (w 0x1dfc3ec82170f9e 0x33c28287e50832 0x1bc30086fe82bf 0x57c03786ff0826) (w 0xa120afc5050ed2 0x57c10bc71d04de 0x1f9420c87510362 0x1bfa0afc505019e))) (q (q (w 0x1da411a82430a82 0x76a127c5050fda 0x11f409742c18bb6 0x54c27e88650ba6) (w 0x176c2c888390b66 0x54e2958806825f 0x724360856f0876 0x4bc23083ff081e)) (q (w 0x1f0c22c85db0582 0xe3c0af876903e6 0x4be28287ed0b22 0xe3c4b184210fe1) (w 0x14140af812f0f9e 0xb061f1839e825f 0x36c1cfc58911d5 0x1dfc3ec859d071e))))) (q (q (q (q (w 0x4bc121871d06a6 0x1da406787e502be 0x6c410b40db8a0a 0x4bc06d82178fca) (w 0x36e28280cf0ea2 0x2982097c0310239 0x1bfc034845b0bb6 0xe7c3f1441980de)) (q (w 0x1f0c38e88ad1472 0x1dfc3ec859d071e 0x1bc3f2835303be 0x4f408a85f6873f) (w 0x16e427f815902f6 0xb041188235071e 0x1c740ec83a10772 0x1dfc3ec839f08b2))) (q (q (w 0x104c11a80b100da 0x2c603786ff00d2 0x93c05885ef0f9d 0x57c0d8877f0fb2) (w 0x1b406787e50ea2 0x2c6282876901b6 0x175c40183c50411 0x1a44296810d169e)) (q (w 0x1f0c20c825d0b5a 0x164403786ff098e 0x2d6c1ad82d0822b 0x1a44296810d0bae) (w 0x164412e82550b5a 0xee408a84590a82 0x1fb403786ff05ae 0x33c3b4815f01b6)))) (q (q (q (w 0x10743f841158a0a 0x97434889e5027b 0x1bfc1c785db0a82 0x1fb408a87cf00de) (w 0x14143b480db02be 0x2c410b875081b7 0x2c628280db019e 0x2722067c43d15f9)) (q (w 0x82c05940db83a6 0x45625682d88167 0x13b20afc5df14a9 0xa2c441417b8bca) (w 0x85e0b08a3c83b3 0x2dd20f4c00503d1 0x176426c42318512 0x9561438886849f))) (q (q (w 0xf2a12ec4cb04f1 0x133409042798996 0x44e25181128243 0x22c2143c3451191) (w 0x27a442242d9947e 0xf2e50f8b70873f 0x259220cc24d1369 0xde418b4421852a)) (q (w 0x1186214844288bb 0x5fa23ec5670411 0xdcc18b44d990ae 0x16fa276c37b09bf) (w 0x10ec54545418e4e 0x10c42a083fb0b47 0x25a218c5db0f26 0x141426c45418072))))))) (q (q (q (q (q (q (w 0x28440240b18162 0x16fe2f08af689b3 0x10ec2f0c435062d 0x2c617f80b08bdf) (w 0xbfe22c87790a41 0x172a058c0090161 0x7540844521919e 0x42c34882010ad6)) (q (w 0x11fe06e847e8213 0x4122fbc26f0e0d 0x164c4d74105804a 0x125c27882fe8c03) (w 0x67e33f819e85ff 0x235c301c01b076d 0x26b44094605855e 0x20c05a46078b22))) (q (q (w 0xd2411840838092 0x157c0e6880f0782 0xffc20782f88463 0x52e0a586548c1b) (w 0x119a308c18d02b1 0x104c3784217842e 0x80c27446138816 0x79413f8559039a)) (q (w 0xa0c5a241e583ce 0x72c0f14203846a 0xa2414583bc8507 0x27041a586b08513) (w 0x1ff2145c3c301a2 0xa2c06883bf030e 0x178c57c89b081a3 0xd2e4ad83c08517)))) (q (q (q (w 0xa2a274c1410e1d 0x105c041428b8b7e 0x185612788548b7f 0xef2116c22d04bd) (w 0x107c1ca80d10056 0x2344e0402b800a 0xd944ea40d18be2 0x97e2d9845109b6)) (q (w 0x17243fe85891565 0x1866101827f06d6 0xd2a30fc21111f9 0x27c04b808903f6) (w 0x6c40da86ca83f7 0x4c26381fa836b 0x187c1c683b7055e 0x102c1d882d70ad2))) (q (q (w 0x1604120861883f7 0x10a413788eb050a 0x7ee03e81fa8697 0x186654f8013012d) (w 0x2ea43cb81410e19 0x7ec20586190112 0x31c38d41fb80fa 0x187e38282848c33)) (q (w 0xc5a0a7c14f1365 0x1c9c385862186fe 0x18962f2840b08a2 0xfc04e41fb83f6) (w 0x2d52089c2110226 0xa4c0158b970cfe 0x1ab40f3855f039a 0xae00280dd10ea))))) (q (q (q (q (w 0x374356858f03cd 0x7ec03e828a8b1f 0xa2e04484e883f7 0x1bc411a87a9001a) (w 0x13a605882430c26 0x7240f1806904a5 0xa120e4c21115d2 0x7243a181b111aa)) (q (w 0x1d6c14587a309d2 0x72605881fb0f52 0x119c2aa88eb0e1d 0x16ec3cd84db01ba) (w 0x8d412186131086 0x8c2129c5e50162 0x23ac33f802b05b6 0x3742ac855f03ce))) (q (q (w 0xbfc3cd402b90ea 0x44c3a182530056 0xee414581c90a6a 0x1ea43ad879f08f2) (w 0x21d2015c0b103f6 0x15b41004113846a 0x5241b0854e8393 0x6c1da414986ee)) (q (w 0x10d456a423188ea 0x8345668a9e84a7 0x2022145c07f03a6 0x212c11644e98816) (w 0x20e41cd83e5103e 0x1c9c56f422d8816 0xf962058607045a 0x102c2bf856509d1)))) (q (q (q (w 0x11b6205846c89d3 0x28bc1498b4b142d 0x115406e890310ea 0xb1621d82c48aff) (w 0x157c1ca85170afd 0xb622bfc7f1144a 0xcc4f742d9972e 0x6e60dc81588c57)) (q (w 0x243c318c5570fe1 0x18e60c3814a8c6f 0x159426282a30461 0x136c2d9854b0ac6) (w 0x8c62b88479130a 0x115407f8b730795 0x22c06840ff8a1a 0xafc40e40d19382))) (q (q (w 0x116426243cb8a1e 0x136c06b847508ee 0x25bc29f811f051e 0x152e16b81b30066) (w 0x1e422d9cba90f11 0x12d417a463b9752 0x2e1a25ac2a3008e 0xb2a31fc4cb099a)) (q (w 0x280c23742cb86ea 0xcbc195846e8c87 0x23ac2148630865f 0x102c27484508c63) (w 0x8b418b44e98c4a 0x2d0430384fd0e4e 0x266431b422d8816 0x102c3a7822d0eaa)))))) (q (q (q (q (q (w 0x2d0427e83e4845b 0x181e318871a87cb 0x97a1f2c3e50fd2 0x19ec2c646458b22) (w 0x102c393845104be 0x6c4322823104bf 0x8b6116840b07ca 0x6c432282310f2d)) (q (w 0x102c11687410f22 0x97a116c4e90c4a 0x2a7a118c40b0c8a 0xf9603f825f855e) (w 0x1d3c3a389fd0ea9 0x28645218a1689d3 0xa4c482841f0b86 0x240c512857f145e))) (q (q (w 0x1d9c3e087e901ba 0x2fec0348b8e8527 0x28bc14784e1153e 0x1db446080dd1206) (w 0x1c4a2bfc0050f8e 0xa4c2bf86310386 0x13a4461859d000a 0x189411685db0572)) (q (w 0x3fc28687be8527 0x6c444e80dd0796 0x1e443ac87890f2e 0x189414987410ede) (w 0x3fe145822d0bb6 0x261429e831f0c95 0x2e2408181ab0c66 0xa4402826904da)))) (q (q (q (w 0x24342438b730aaa 0x1d541a9850d1446 0xae439f874b0e9e 0xd945a687f08053) (w 0x40e5118b2b0ab6 0xa3c2378569075d 0xa4e4ea82e109b6 0xe541cb8a2b16a9)) (q (w 0x10743f888010ab6 0xa4c1b2836b0892 0xae420581030a1e 0x40e00288c30fd2) (w 0xa4e2ed80290c0e 0x17c03280ab0199 0x59c0b4808f07ee 0x1c9430e86230d12))) (q (q (w 0xc7c08083090c9a 0x24342438b731656 0xd4c2868985164a 0x40c31882930362) (w 0xae401488c3000a 0x116c2ed80b10b3a 0xdbc02b811e80bf 0x192c392868302ca)) (q (w 0x2614595831f050e 0x1e5c28681b116e6 0x1d043b787910f1a 0x176c07f845b00be) (w 0x1894262859d045a 0x176c118405f8ae2 0x16fc37b40658fa6 0x1eec35682350486))))) (q (q (q (q (w 0x2a7c03481e4811f 0xc436c808f051e 0x1ddc06e811f0066 0x1eec03281b10f92) (w 0x1d82032c7cd0f16 0x17c3a480650516 0x176c32240658c4a 0xd2c38a408f8816)) (q (w 0x1f243bb840b0ec2 0x1e2c04787d30362 0x17c31287490f9a 0x135202fc06507ca) (w 0x19620585910bb6 0x17e02f840b1751 0x2002047c0c70e29 0x4e439040ab883a))) (q (q (w 0x196312805f00ca 0x33623086310c75 0x102c0668ba904c5 0x18dc2148712819b) (w 0x102c06687c10b66 0x3fe0d58984819b 0x19631280cd00c9 0x97a066c12d01c9)) (q (w 0x19603280e580fa 0x6ac12080991309 0x84456586f68133 0x17e032805f011e) (w 0x16442ed862509a9 0x17e02f840b03f6 0x11d2032c26d0509 0x39402f4103855e)))) (q (q (q (w 0x39607c810280bf 0x20ba081c85d04f9 0x2143cf412d8122 0x21652b828f052a) (w 0x1ef40a181f701e9 0x1d8c1f386f9010a 0x236450782490f1a 0x1f745058691148e)) (q (w 0x2b544f685d50ac6 0x132c29a85230bbe 0x1f8421c87c909a2 0x19c1058132810b) (w 0x30c34889e480cf 0x1d8c46c87dd0bb6 0x132c22c849d00ce 0x19e085843909a2))) (q (q (w 0x1d2c061c0851185 0x2ce3d787c90166 0x2af2061c0c30f5d 0x66403340f581ba) (w 0x1d2c085814313d2 0x1f843e487bd0186 0xb3401b40678f5e 0x2fb43cf82950f1a)) (q (w 0x236431f87dd06ca 0x1f2426884cb010a 0x30c3a58a57051e 0x2ca01bc0670f5e) (w 0x1ebc01b87630122 0x19e1cc83c6806f 0x133424082b10609 0x1ebc3f08037099e)))))))) (q (q (q (q (q (q (w 0x171c1378716806f 0x2672042c4cd09a2 0x21401b40b38a4a 0x21643d83a8806f) (w 0x1c02061c8e10dd5 0x179c3f34133818e 0x50e05388168273 0x59e38d80c70df9)) (q (w 0x1e520b4c0910411 0x7963d387c50d7e 0x23620fbc32309d5 0x176c53941fb8b06) (w 0x8b61ff844a8417 0x1d7a118c0c70e1d 0x1d7212fc8af158a 0x28da131c75b0162))) (q (q (w 0x10dc545427d852a 0xf1c2b48494850f 0xa4e1aa82d28517 0x8b2191c43715e1) (w 0xb3c246434b8866 0x63413d43af8a56 0x1d320c6c207040a 0x1143ac427b8872)) (q (w 0xabc58d43cb8d9a 0xfde12585c087cb 0x13362b2858115e5 0x13ba267c36d0a95) (w 0x2eaa268c6470d56 0x264c38744d584de 0x1e9c54987a909d3 0x18a277c2150a0a)))) (q (q (q (w 0x2a4c27787990122 0x2e043a14063842a 0x1e9c4a9879b1592 0x18c3ad82150a0a) (w 0x18c48987a280c7 0x179c0a34063842a 0x152e122828489df 0x85454984d50f51)) (q (w 0x13bc3d180630f3a 0x18e28287a70e1e 0x135648689e70785 0x4d22bfca750c35) (w 0x1636108810b007a 0x3d607a855b03e5 0x98e3ae805f04c5 0x2a2d9c0c70dd5))) (q (q (w 0xc9c1fc400b8642 0x10be411842e8643 0x11222dfc43913d9 0xf9c2d745c18702) (w 0x181e1478463076e 0x187653d82b505c1 0x17c2311c4111619 0xaf42f8463b80da)) (q (w 0xea645e83a88c7f 0x138e14884e30ff5 0xb0e24182c30901 0xeda241c6970b4d) (w 0xe0422845a7881a 0xfcc45e89108c8b 0x138e1f784e28c9b 0x11d2327c58311d9))))) (q (q (q (q (w 0x77c52746518a0e 0x194e14a81f308d6 0xef232ac50d1445 0x8b232bc39514ee) (w 0x144c49d422d8bb6 0x1bc43144d389a6 0xdec18b465991d2 0x112c3938451086a)) (q (w 0x236c43a465b8bba 0x11b623689b08cbb 0x159419a8aa30ae9 0xcd61d883b71022) (w 0x180a059c2cf0165 0x6c42a54575803e 0x197e2ac89488c07 0xd861ae83610799))) (q (q (w 0x105620a8405062d 0x1cc2330c2cf1231 0x10342ba46638812 0x2d223dc47b0f52) (w 0x2cf22bac0af11ea 0xa9459f46658866 0x101620283b08ccf 0x169a2d0c5550b41)) (q (w 0x103422445a780f2 0x27c01c81ec8cd3 0x19c635d82848cdf 0x89c33acbcb0b4d) (w 0x19f6548807d044f 0xcfa33fc5df1469 0x11bc2a180170812 0x1d7c22984f308ea)))) (q (q (q (w 0x150e2858a251446 0x12be27984af0aa5 0x1a1e4df881d0ebd 0x153c28581eb095e) (w 0x150a0f5c76106fe 0x1d843ac84c3055e 0x243ad85710a46 0x12dc2558686895f)) (q (w 0x148c3b085530a16 0x2102261c37f0a9e 0x7ac3ad84af0812 0x154c26187690012) (w 0x7ae1bf854f0a46 0xc5a164c2c9062d 0xd5e1ef8357065a 0xeda257c0790b65))) (q (q (w 0xc5c20484af163e 0xe6c2ee843b0e12 0x130e070876c895f 0x12be1cc875d095e) (w 0x1c22154c2a915f5 0x264c3ae45438192 0x233c5d545538eda 0x17743b685e70ece)) (q (w 0x1a1e0a385e30ed6 0x1a26186841115b1 0x1d84345c21512a5 0x1cbc04046878d0e) (w 0x1a4e06586cc8d1b 0x228434aca930ed9 0xf9c3af84dd042a 0x1c2234bc6870046)))))) (q (q (q (q (q (w 0x9bc4fc85e70d1a 0x1a5438480230b06 0x1a5610a86970ece 0x112c3758573128d) (w 0x2a3c476841d07e6 0x1d6c32d876d0b06 0x12945d487670ec2 0x1d7c01188e3096e)) (q (w 0x262a252c6950d0e 0x137401c86cd0366 0x2d4027838a8d2f 0x114439382350bf2) (w 0x1a5c04f8573141a 0x8c47186870ebe 0x14d425287590d2a 0x1a242f0404f80ea))) (q (q (w 0x1db42ee844b0e4e 0x13e34a8075009e 0xc5c26185dd02a5 0xe6c25782ab0eba) (w 0x202403e83b70732 0x44426086950046 0x14d425288e30d0e 0x1a1c327875e82a7)) (q (w 0x8c0a9875b07e6 0x1d72155c04f0dd6 0x1774225843913a2 0x1d6c1f982ab0eda) (w 0x1a5402786eb02a6 0x1a1c3af84a50eb2 0x9f43ad404f8046 0x70c158875d00ce)))) (q (q (q (w 0x1374252875913fa 0x1d8401186870ebe 0x84c3b688e3094e 0x160c418804f0e7a) (w 0x129c3b082130eda 0x8c471804f0e7a 0x8c27787668047 0x13e39883168047)) (q (w 0x1d82033c40d0185 0x150c1e5415393fa 0xdd41dd88f28387 0xec36642ab807e) (w 0x2504176804e8077 0xddc310404f8696 0x1144219889086eb 0x104418b43bb8896))) (q (q (w 0xeee1dd84010646 0x25045b282eb0895 0xac416681528797 0xf961f2831682a7) (w 0x29fa1f9c2491079 0x8cc38444a585a6 0x129e01187688467 0xde4257c6930dd5)) (q (w 0xc5a2a1c2ed0826 0x137a2b9c3731236 0x1d7226fc3fd065a 0x137c3ad80090ae6) (w 0x100406144df865a 0x1a4e19683170d0f 0x14fc23184cf0ebd 0x6cc019811f12ae))))) (q (q (w 0x6ce3b385710e7a 0x161c0d181ad0afd 0x23b429f85550b0a 0x2e0c3af41a389ba) (w 0xd943b187570346 0xde436683590682 0x1a4c1bc86cd0366 0x1dac3b383e706ca)) (w 0x68e26f87590a86 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(3,633901773527669423098173825172),(4,8120885333),(5,51132458672198),(6,120958896808086),(8,141298586280021),(12,1148519071593341078),(14,120960910401693),(17,16711581748),(20,76775644739345701264760872),(21,1144053409076641879),(26,631406548569724284205719126152),(27,876630),(29,7564070402609748803600),(32,8523301086745326829732),(39,140754468872407),(45,7674638263315883761806),(47,139102516093015),(48,1040435979876712617),(49,16711843924),(50,69823015288879),(51,121510330531892),(53,125906699329705),(64,98965710602271),(65,990909028627619985),(66,414377898989232148),(67,756674562762661928),(71,15435874333),(76,4685981958108524986413),(80,67627347927078),(84,563000534983155748),(85,1004359347591520278),(86,1761461),(88,16979255381),(89,8892375605650516533455),(91,4501275802401721540631),(95,906210496653181138926179958844),(97,12080873524),(102,255045269358210324930519777286),(103,1148538315932745878),(104,14647138180724012105759),(105,52232104517700),(106,140753663238313),(109,14295670953),(112,810717760304373812),(113,572019282331172911),(114,1062975421309165749),(121,101167217877149),(122,3726625148993387438100),(126,7231862353554629075080),(127,572019282331623469),(129,2576145826152901525248643592126495),(130,1324114368627269641),(132,9408884439711363727529),(137,851235858467405865),(138,1085493418036633764),(140,140204712902876),(144,279808000370424893023302664236),(145,74961886858860704769318934),(146,69827377856572),(147,16980582632),(148,1117014217448464504),(149,62126568210473),(150,127008023134409),(151,328789163828887559),(153,138548935098399),(156,1157563659410440304),(157,92369446043679),(158,1004359347591594057),(159,1117012568382251128),(160,69824827088918),(161,572025876179558421),(162,74961886858860704970645526),(163,2097401),(164,77380587593334831548326064),(165,38085074311363110877102110),(167,1144046259566682256),(168,756674564775927848),(169,532374972757764012418553126964),(170,4612194980716322824252),(171,463924642588205063),(172,12483674284),(174,9408956492909838049400),(175,140203907539089),(177,56631627382820),(179,16107405424),(180,118210252128422),(181,1148557008704356509),(184,9445818464106941382829),(186,76171182117838041390874820),(187,1067474069576982676),(189,139104395796637),(190,1026890542418264151),(191,16644276344),(196,11275567144),(198,1144015472301490326),(201,69827176136751),(206,68723436593188),(207,2292174759331785761493245459988488),(209,72544072568050232989786164),(211,140753663393937),(212,13429788191944442880044),(218,92368641335345),(220,1085469776657350801),(225,98965241004084),(227,139104395952273),(228,116011228922022),(231,15301640221),(232,140204712902813),(236,3911092595229719101446),(237,1153061709319823517),(242,76171218578922891765252168),(244,324269069849141254),(245,5192928280801351590791785036308532),(246,138548129792031),(249,454910297112125460),(251,13429734148748914237484),(253,69827377856565),(257,9335178522157738754109),(261,9408979020254428250318),(265,17114800297),(267,2515296119950599907164331102814244),(272,1139511872942538909),(273,1139548160853319900),(274,16712081577),(275,1135024216434966652),(278,140204712902875),(280,14227767325),(281,810717760304431156),(284,4612194984565687418948),(287,8191345253008871325712),(295,1148557009375174813),(296,103915996954781),(297,9445881521099398504667),(298,32040223973969267557728325),(299,141304357945456),(302,309519165997544756919495245870),(303,68916151226370659038167060),(304,454910297179234340),(305,1139528365549494324),(313,490917101146767368),(314,13423050824),(316,279807395833728110513388732462),(317,140204712845502),(318,486445391383535689),(321,32989308690452),(323,140751918457033),(324,6308945987),(325,8781690632659889864870),(326,138554573168781),(329,126457864585415),(332,62129655373872),(333,1116962534965837911),(336,9408974517204690960591),(340,125908377247892),(341,932355636938907793),(345,17114800360),(349,1139542110183596189),(352,117661972979867),(353,98531513046213137300832328),(354,140204712976591),(355,12027736550504854511622),(356,981902929958609095),(357,8560329695528098078856),(364,2576168110887034285015229172097068),(365,16494218092550),(372,1148554259388268664),(373,121509860966557),(374,16980353230),(376,1144050653183541335),(380,981901280825409620),(381,1876149),(382,9445881521099398504638),(383,139104396042469),(384,136349106503711),(385,37782916742520988477333554),(386,17114521798),(387,1085497268072390852),(388,15053020595190753755202),(391,125908847075485),(393,10773353456489376153640),(394,17614319690372888063741565640026431525),(395,14631420108),(397,1080933737946808407),(398,1144039658067099735),(400,269902968529932455462302138396),(401,140751918456977),(402,69826572550191),(404,680100174420918345),(407,1044961022799651021),(409,140751448629445),(410,77380587629365827590594708),(421,140754468692183),(422,38387453479846891496267846),(424,9408915964910768816327),(425,572019280922140745),(427,14967087313),(432,131406069620886),(442,16175022289),(446,9335083938325132976273),(451,3800484189480675614761),(463,37480869800107259095023644),(468,563000536660934676),(471,9408884439714182652111),(477,140751918047377),(482,122608969900183),(485,1153054010657923229),(487,1148536116573946006),(491,2535563671855448907461402672087084),(492,52232909922324),(493,277331515939669825596911108140),(494,572019281995980887),(498,1031444175731179726),(504,77077581330118790996132006),(505,671105069592584244),(507,562979093835259945),(508,262471399174598936929398964252),(509,1139547059999326328),(514,986405430476644500),(522,121510330744989),(524,68725181423645),(528,633901768398830479986183807017),(531,16643981329),(535,262472003637517751443241058334),(536,1148557009844371528),(545,572019281996005407),(555,9445881522747994513565),(558,119860794851473),(560,572019281995948063),(566,9445872513350320693396),(573,139649050722388),(574,138001461330070),(575,77380587498685011130130452),(577,69219341984054532276961372),(588,1783483730783207455),(594,9408875425917119873224),(595,12080578612),(599,98966516662324),(602,1031441426616492201),(604,140754200338633),(607,9335097462319832735945),(609,1144013269787926580),(612,68725584339012),(614,1130521714037350462),(615,614090803484090946724127121425),(616,307042076882518952194490089516),(617,572025879736737840),(618,77380661420770396583018518),(619,563005484866117705),(620,4685981961960171225126),(625,563012081533165641),(628,954832948380229716),(629,13429734148748914294828),(630,14631444681),(631,2040049),(635,1148557009375445173),(642,2072825),(643,1135039063399170220),(644,1135037413527748780),(653,314473646016437503046470615084),(654,4058770141607484596265),(655,13503584177088541343790),(656,810717759297798196),(663,1080995317645164718),(664,1144046262788145326),(665,1144045712428294318),(672,10067542161),(673,1139532215786831924),(675,572013783632502857),(676,9445872513899338244253),(677,68723637919792),(678,950360688592978068),(681,9371909858729145040927),(697,1040449725449994441),(698,76170444013856571673182348),(699,20605326119331164229889256190315429929),(702,2089209),(709,16912310325),(710,127558852354212),(711,8117526714682196795433),(717,124259512541371),(720,563017580164972605),(721,140754602811593),(722,4169459596754308898825),(723,14295793821),(726,139100905914525),(729,98966515908639),(735,140204713033943),(736,122060556312721),(742,9482775003198496850098),(752,140202699505868),(757,633901471333153050184327495884),(758,140204578291884),(759,17114587340),(760,218257487446022),(761,8855464086055177527368),(762,1751958533056086060),(763,92367500075048),(764,120958896808081),(765,224854557212678),(766,59380406575172),(767,105015844151461),(768,77380587588826833874542796),(769,563012079989465129),(770,1044961022799741141),(771,64380760693730304969900069),(773,3252501),(774,1139532215988371540),(775,3318037),(776,105015844151468),(777,139103052660764),(778,9445881522748665733277),(779,1148557009375502556),(780,16107044893),(781,262470492037476332793191841836),(782,463924642991120452),(783,9335178530961012277296),(784,132505782591694),(785,122059549647005),(786,16980517077),(787,3219749),(788,3252517),(789,40134926172177),(791,3350821),(792,572013783363952671),(794,3252519),(795,4685981958111276752969),(796,38085258972461381533925406),(797,14647097636781151133702),(798,1769972931565568044),(799,14647178705423942828050),(800,1783483730447679532),(801,70126147164355526617055312),(802,140752253984913),(803,1842030525603495980),(804,14352044320389790793794),(805,14499618272979467206722),(806,562996686692261908),(807,572025879736918108),(808,623994323798635247737742131364),(809,37782916814587380084842549),(810,4685981958111545188425),(811,563009333156831302),(812,46733808017437),(813,140204444451017),(814,4612140932571314167849),(815,563012082606768179),(816,127008023134415),(817,140753663336653),(818,14698602646),(819,14295908553),(820,122060086575261),(822,3252551),(823,1135008271100248095),(824,1134992872165515312),(826,117110337675412),(827,140203907580111),(828,14610298737421724516418),(829,1153060607123661005),(830,136903493353596),(831,9408924972660920287408),(832,277330608654923736974124138512),(834,262474119626695511910847709250),(835,121510733185076),(836,13758603412),(837,16711999717),(838,9445818455307357421599),(840,17114325164),(844,9445881522745175900341),(846,1071984270167023791),(847,486444289657053225),(849,454900949786730532),(854,454900949786730537),(857,120960574890141),(860,139102516748436),(861,138548934582325),(862,262463237818372264577114210310),(864,1117012568181407864),(865,16175112393),(868,15053034108739421585474),(871,1144046262788145329),(883,140754602918103),(913,68726255427661),(915,17181671631),(916,2231327530823467961437088773382162),(918,9445872508950931800237),(919,140753663410321),(921,9445818460806795092077),(922,1071983720276877513),(923,55531042119757),(924,68726255394893),(925,490936345016475718),(991,8523726907),(997,8389492795),(1003,9335137968324038860948),(1007,572025878461669447),(1009,307041169708493860410606764060),(1016,463922444504809545),(1019,69827377741886),(1022,69825297276990),(1023,1148536116574019782),(1024,463922444504735766),(1025,1071984270166614182),(1026,572024230469492798),(1027,1153061708313116883),(1028,14765695186),(1029,68725181653069),(1030,990911775326240908),(1031,51682885394454),(1035,69827377725500),(1036,118211393167510),(1038,60480052568134),(1042,1153054010657964233),(1044,101712879058984),(1045,1157564204535644212),(1048,1004372544080191591),(1049,120960709206164),(1050,9408924972108010037384),(1052,140204712886460),(1053,136905372541112),(1054,81919253839900),(1055,959379434061930644),(1056,140753663393993),(1060,1153060607526084765),(1062,103366442524820),(1063,12415565864),(1065,9445872508950931939516),(1067,16980025501),(1070,69825297342526),(1071,999917327125627030),(1072,139102919516314),(1074,9445872513898734149806),(1076,14362001437),(1077,14362574934),(1080,125908377288852),(1081,69827377725493),(1082,454896551270432809),(1084,12349317256),(1086,13540387581146570522690),(1087,2271904730338006202848682145497134),(1088,1153061709319880926),(1092,4612194984565687156772),(1096,14631444625),(1097,454917442998018089),(1098,486444291267928132),(1100,137454121795771),(1101,68726725238869),(1102,454892702644117542),(1104,69827377856604),(1106,1148555359906676908),(1107,117656267702335),(1108,68727664943149),(1109,563017031214342189),(1110,454914145604223049),(1111,8412616116498780954676),(1113,563017029335531597),(1114,103366442524836),(1115,136901345706132),(1116,67623992074260),(1117,67627213692996),(1118,68725651431484),(1119,563000536661000252),(1120,508962286787174438),(1126,69825297104947),(1127,98964569841716),(1128,1153061709319880894),(1129,109959686193215),(1131,1044961022799683748),(1132,68727664902197),(1134,563000534983155732),(1136,12080021533),(1137,2040040),(1139,114358941237388),(1140,46732801359901),(1142,563017031214735452),(1143,563017029469773901),(1144,14899929301),(1148,83018967040070),(1149,77077802650515274904338492),(1153,463926291520200745),(1154,1080990362929848399),(1155,9445818464106941554893),(1157,562997787881807901),(1158,495452589698629654),(1159,572024230469492830),(1162,1044962122512515238),(1165,127008291610825),(1171,314470321470415540720478142508),(1172,131406002454727),(1173,16711999689),(1175,121504558719036),(1176,101167217918100),(1177,12349513906),(1178,4685981961960171290686),(1180,3394583760616297144391),(1181,69827377872990),(1183,140753663410383),(1184,140753663353039),(1185,140751448678557),(1186,140752186957981),(1187,13490389149),(1188,563017031214735420),(1189,563012082606833700),(1192,1507478),(1193,136904701681848),(1196,508946894631018513),(1198,846777897162416149),(1199,9445872513900143747260),(1200,8855473099851636269140),(1201,463918595878494230),(1203,68725651497020),(1204,122060556279953),(1212,17181687889),(1216,140202162667670),(1218,572019282331623472),(1219,131951059410985),(1220,69827377668125),(1221,508966136420106257),(1225,69827377684511),(1231,117112082432137),(1232,69827377872958),(1233,9445881516150320775340),(1234,1135033560404377661),(1244,4612194980715517313041),(1245,563012082606874641),(1247,8486403092793753395252),(1250,8855473082259450224692),(1254,98966516506685),(1258,62129655382057),(1259,4612194980714644938793),(1260,1747442840008982597),(1263,55617265986633109827395657),(1264,382843355748802580),(1266,1153061709319749822),(1268,7584178224),(1270,140204713033950),(1272,68725584339004),(1273,1148550411030593681),(1274,1080994217999442092),(1277,572019281996038214),(1278,572019281996062790),(1282,69825297080351),(1283,17181909173),(1284,4612194981816908292169),(1285,16912310332),(1286,572025879736918076),(1287,8389484636),(1288,68725651243067),(1289,69827176046639),(1291,307042983687519092713074475052),(1293,68727664844845),(1294,1148557009375576286),(1295,7181475876),(1297,495452590436966473),(1298,495452590638293065),(1299,8389361723),(1300,1026940575633997924),(1301,56631425687559),(1302,1062975421309026445),(1303,59380540940324),(1305,463924644064911433),(1307,59380540940356),(1312,8523595835),(1318,37782953708079925550268453),(1319,563009333827764284),(1320,4501446957881608257557),(1321,118207567093831),(1324,69826370846779),(1327,125352849211455),(1329,2271899778577775274351287710793772),(1331,981902380337037398),(1332,50583642480708),(1333,105010944245801),(1335,127557309112518),(1336,1080995317645164735),(1339,68726725271643),(1343,140202431144134),(1344,68726724976693),(1345,1324083581899038729),(1350,572019282331623504),(1351,572025879736934494),(1352,16980582584),(1353,17114800312),(1354,563012083211083824),(1358,122601385640006),(1360,9445872513900143747292),(1362,563012082606833717),(1363,454910296508121096),(1364,14899929298),(1365,12349243537),(1366,508963389319012425),(1367,572019281996005438),(1371,572019281391935567),(1372,120960574963781),(1373,120960709206212),(1375,1031445275242807497),(1376,9445818463007429697712),(1379,140753663410377),(1380,563012082606710825),(1381,12349415581),(1383,311992929939422357805041467422),(1385,9408884439714182586569),(1386,9445881521099398504670),(1387,14899970129),(1389,1085495067035598984),(1390,120960709157065),(1393,1153061708514320574),(1394,563005483322351657),(1395,13221953686),(1399,828759099802173589),(1407,16712081640),(1408,140204713017564),(1409,77380661420845722727334094),(1410,29140413816852),(1411,139102651064477),(1415,1031445275242733716),(1419,76473265944723366846775390),(1420,14899929286),(1422,8449626711987856973988),(1425,114362699792580),(1426,62129789542417),(1429,62129789599785),(1430,68726725247029),(1432,12349513873),(1433,1062977070777794597),(1434,9150634525732254580777),(1435,8486502191235264528584),(1437,91812442480648),(1438,122060489285782),(1441,138551150149807),(1448,16711983305),(1451,828761849185091732),(1452,68726724984891),(1453,77077544414117043620905126),(1456,17114800309),(1457,2150158270771006118243477641109550),(1458,1153054010657841309),(1459,62127776063527),(1460,62126568210477),(1467,2576128491667288936085707345477676),(1469,16711753897),(1472,16711999657),(1474,8412679160296561352741),(1476,32038674249289998237229062),(1478,16711983273),(1480,1153060608667254963),(1481,12148138134),(1482,572024230469533775),(1491,14765695172),(1492,14765695177),(1493,572025879736934462),(1496,62129655382033),(1497,8389484597),(1499,454892702644117512),(1501,118209849475238),(1502,563017031214809165),(1504,454892702174257172),(1506,14295695496),(1510,129757943210210),(1512,101165607075976),(1515,12148064406),(1518,7181320242),(1519,14429913224),(1522,10537320584),(1524,10537320593),(1525,29140078370836),(1527,309517956776590750106926620691),(1528,16980304085),(1531,9482761497348356694231),(1533,262474420603564631530274103335),(1534,572019281391763503),(1540,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2510930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b63b689cd102d 0xdd41f0840115aa 0x1dac1ab83e7088a 0xb220d1c1a30a86) (w 0xd5c58c832d0d0e 0xd5c1e580c28367 0x29fc0d643cb888a 0x6cc1f384010526)) (q (w 0x6b62a1876b0346 0x2c921f0c8070ffd 0x1b341f0876d138a 0xc5c448829306b2) (w 0xcb41ab8445035a 0x6cc3ac83cb0ece 0x224425741a38346 0x243ad840d07fa))) (q (q (w 0x68e25381a30eba 0x6b61ac835507c1 0x2ec20d9c7cb0241 0xe143af86cd09ba) (w 0xd560d18365157e 0x13a1abc50d1269 0x1cd44e243cb9056 0x7f42b744458a16)) (q (w 0x12fc18b839d019e 0x116424d84910a56 0x1da413182cd0e6a 0x1db2067c5910046) (w 0x98c28584450b7e 0x7f601187690d86 0x9ec2ed828714e1 0x33c36182630b7e)))) (q (q (q (w 0xd5a067c0230ed2 0xac41668761119e 0x1db4290841d1632 0x1b0c3b381fd019e) (w 0x33e011876904c6 0x8c3b48b1904c5 0x1d7c1318153083a 0x14840118769019e)) (q (w 0xc5c064803a819f 0x1da413188190e12 0xb34096839d0046 0x14d413180cf138a) (w 0x98c04880230ed2 0xeea01dc0230ed2 0x32437586cd0bb6 0x8c3b48263018e))) (q (q (w 0x4b621c820a819f 0xec3b680cf0e11 0xec1e587668077 0xee011876904c6) (w 0x2872067c8bb0b91 0x2ca0a9c527087e 0xf2c13140b3892e 0x7f629a80230ed2)) (q (w 0xb841738027058d 0x113c0d1844a8417 0xeee03e899e850f 0x169c2d943cb8732) (w 0x25a009c0130e12 0xf2c38485b300f2 0x10dc18b43cb8122 0x165c58144458866))))) (q (q (q (q (w 0x21940cb888088c7 0x1a220cbc5910ba6 0x1dc37744af80ea 0x17f40f944bf8eb2) (w 0x1d4a26fc29509ba 0x159c10045218436 0x5bc30845438bae 0x8ae098816f8456)) (q (w 0xfde454855907ed 0x1f9a2b7ca2d067d 0x99c2fa41e583ca 0x264c3aa457f84d6) (w 0x2d6a2d9c7070b0f 0x74c5ab45998b32 0x1d0c05887448bfb 0x1a1e180871c8c23))) (q (q (w 0x1da4349c0090eb9 0x2c43da46958eb6 0xcc42b746978f4a 0xcc619d833d066e) (w 0x21fa19ec2951129 0x60429b834f07a6 0x282c14285c90b8e 0x160c46c83270b3a)) (q (w 0xc5a0c0c245102e 0x15be1fe84098812 0x21f22ffc1d50bfd 0x205c2d480bf064e) (w 0x160c2d583d30b06 0x2fe4d087f7069e 0x150234dc43913e5 0x104c06146a58122)))) (q (q (q (w 0x13f430f40c38892 0x1d7c13c80ce8c3f 0x186c0d5861f115e 0x145428985810b12) (w 0xc6413785cb0b92 0x1114520870905da 0x1d5c3b1841d086e 0x2242067c3cb0eb6)) (q (w 0x33c06184458cca 0x5842d440c38076 0x1cea30fc247050a 0x1a9e00588a1063e) (w 0x8b2306c40b0c19 0x178c236422d886a 0x6b621f81ac88db 0x15ca268c4cb09a1))) (q (q (w 0x10fc1f0457386f6 0x16662b1859887c3 0x3420a4c5e50291 0x287c08140d18512) (w 0xa2608884ce8207 0x17402c818f00a5 0x133e1c1867e80a7 0x2cb405484db1665)) (q (w 0x1aa6122828f074a 0x5c2ba81730169 0xa340bb8574802f 0xe9c507825482e7) (w 0x177c2cb825282ef 0x95634889a284a7 0x123a0bbc8ef02ed 0x62e2b185ed0316)))))) (q (q (q (q (q (w 0xa365ee86850ac1 0x1a162c283d30b55 0x11ca358c0b10f35 0x2132239c49b054e) (w 0x86411a8249097e 0x12fe2f187950eb2 0x8644a985f30b51 0x234c5d546b58b06)) (q (w 0x1e4425f86b50f16 0x1e5c2f185e70f2a 0x281c3ac82191526 0x10e408c44bf8eb2) (w 0x12ae2558afe8d6b 0xc5a156c2ad060d 0x251419184510702 0x2c403c879c860f))) (q (q (w 0x104c2f183070f5a 0x2c402f879c8647 0xc1e20983068d6f 0x1adc3d68b070f39) (w 0x21841f18aa88d7f 0xf8e05887ad0866 0x1eec14784fd067d 0x24143f188ad074e)) (q (w 0x17242e587fd0b12 0xc642ce87c90eee 0x14fa36dc78b04de 0x9e434181ab06de) (w 0x1454482864b0c36 0x29042e485cb0b12 0x1f3402a87c90eee 0xb5c3e9871504de)))) (q (q (q (w 0x13436d837d0f76 0x10dc18b87150632 0xf8c4488449083a 0x28c0e386b50fa6) (w 0x15605887ad0826 0xdbe1bc84370891 0xc1c2f186bf0f9d 0xc8c19a430780aa)) (q (w 0x17c3e785e3038e 0x1543ce83070f5a 0x32438a40558826 0x15602a83078db2) (w 0x111c1e3837b05a5 0x1f7a191c5650616 0x2940a143358692 0xd1c1a2893a814b))) (q (q (w 0x1d4c02f874286fb 0x60c0c3848687c7 0x1b6e0d6844e8d7f 0xcb6225832d089d) (w 0x1d4c38f8acb0265 0x32438f45218a42 0x8544a846ed8dc2 0x8640e989328df3)) (q (w 0x1d433742198046 0x85438f826f0ce2 0x4e40d885dd0fde 0x4e610c8521028e) (w 0x2b6a290c03f17c9 0x103435943338666 0x188e31182c88cdf 0x19c609c80090fd5))))) (q (q (q (q (w 0xeee1dd856d1265 0x89e106807f044d 0x1e9c33880ad0f6d 0xc9c0ec40ad844e) (w 0x76614a83ad03e6 0x89e1f483ef0d01 0x177c33185ef050d 0x17be2ef8824875b)) (q (w 0x76237dc5831151 0xbc018809700d2 0xc14067876c8e0b 0x1da4131803b1632) (w 0x97a067c76b0046 0xbc382809700d2 0xac41708aa706ce 0x1d8c14a8091019e))) (q (q (w 0x98c01d875908b6 0x97e01187690ed6 0x98c12f83cb0eb5 0x97e3b580230ed2) (w 0x16142d0864913b1 0x16be26e88ed0b5e 0x119a1f9c3f304bd 0x15542c28187062a)) (q (w 0xd1c5ac8949050a 0x275439c81b1152a 0x10ec334418789ba 0xd941f9883f062e) (w 0xfe41e88759139a 0xd1c2d781870492 0x275439c81b1152a 0x1d8c12f84dd0eb6)))) (q (q (q (w 0x2cec24943158eae 0x4721e8c2b105ba 0x23b40c285a105be 0xf4432b83f90c36) (w 0x91c18a82d7098e 0x1ce40c382490476 0x2a544ea850b068e 0x1d8c3ad83cb0eba)) (q (w 0x14d4088845b0eae 0x6c412f876109ba 0x17e436642df8ae2 0xcf411a895907ce) (w 0x1bac26e8155052a 0x112218ac25f11c2 0x1a541f384390ae6 0xa2a19ec5710742))) (q (q (w 0xbbc285802f1676 0x137444a828f152a 0x10e42b982cd0362 0xcf42b883a10d2a) (w 0xb7c12f83150eb2 0x29dc119428b8ec2 0x275407187390c36 0x160c37d87cb172a)) (q (w 0x1d5c3b1828b0eda 0x129c0d8825f09ba 0x137428e8a9481c7 0x226c2d3875a8517) (w 0x275414587390242 0xa3c4e6823b048e 0x1d5c3b18a37030e 0x38e12f80e309ba))))))) (q (q (q (q (q (q (w 0x1d9a0c3c1bf0371 0x3a402041b981c6 0xb3c21b8b188083 0x1d7c0fe81b884bf) (w 0xa2406186cc8373 0x98c01d87590ece 0x6e417f80230ed2 0x8c3b482630122)) (q (w 0x1074119403b8eda 0xc5c27982ac8187 0x6e6048866504be 0x6e406185e9050d) (w 0xec3b580230eda 0xec261876a8373 0x154a0dcc1b90eba 0x4c04b42338796))) (q (q (w 0x8cc384401380fa 0x1a02119c03b0ed6 0xb8426b803306fa 0xc643ac88af154e) (w 0xf3418b82b1059a 0x24412f80c30cca 0x38c119875b0d2a 0xec3b581b90ebe)) (q (w 0x8c3b687570ec6 0x98c070876a8067 0x2bbc04d403b8eba 0x213c048818d007a) (w 0x386019873d0216 0x38434a803d1789 0xcc427873d0046 0x1274075858c8067)))) (q (q (q (w 0x4c40dd808081c3 0x42c0748709007a 0x42200cc0330032 0x1daa070c49d01c2) (w 0x1b3404882631372 0x4c43b381990376 0x3843af810b106a 0x8c3b480330032)) (q (w 0x3860748759007a 0x2d6c29683c50bad 0x159c2b581d502b2 0xcc070869100c2) (w 0x42200cc0190216 0xcc00c84a90082 0x44442740198216 0x175a00cc0190083))) (q (q (w 0x2a742eb406188fa 0x1d9a070c565071a 0x1cf434a80e3075a 0x38e01980230032) (w 0x3a61578b1d062d 0x226410e838d033d 0x46c07d859916b6 0x116423c80d701ee)) (q (w 0x177c483831681d7 0x5d2084c52304a6 0xa8c5d3846f0672 0x8c3b482630d2a) (w 0xcc24d8ad30212 0x46e071875f08b2 0xac4070807d10e1 0x8c071875f0d2a))))) (q (q (q (q (w 0x3a2070c0330eba 0x3a62cb85ed01ee 0x1a5403e82a9062d 0x5d6071875f0046) (w 0x5d41cd83df0769 0x1f415780e90bae 0x43401186950066 0x1d7c22c80e1092a)) (q (w 0xf9c24140e981c6 0x16042f683b501ee 0xabc21d85d70aca 0x125408680e900fa) (w 0x98c3b5803301c2 0x8c3b4869508b2 0x1812070c0e30ebe 0x3a6157846f0672))) (q (q (w 0xf0401085a501d5 0x82410080890126 0xc5c19880e90912 0x1d8c2b6838d0736) (w 0x1d9c28584590e7a 0x1f43ae87590a46 0x38c3af8695055e 0x14ac16880230032)) (q (w 0xecc08d803301c2 0x1d7c34a807d055e 0x5a2049c02301c6 0x15942b685d70916) (w 0x24421c83051302 0x1a32049c0930066 0x20f405a40e18bbe 0x9244e6840d0096)))) (q (q (q (w 0x32414286cd046a 0x202025c75b0362 0xc5c27d81eb037e 0x94c2ef80e10876) (w 0x1dac3ae804b0ece 0xf2c011876904c6 0xc5a040c73d0eb6 0x97c33280e1895e)) (q (w 0x1d7406386eb0122 0x1a4438480810012 0x24c13280230ed2 0xa1a00cc0330032) (w 0x22cc49340338bbe 0x187c22483e7144e 0x1d5c4d087f70846 0x643b0858304de))) (q (q (w 0x19941ba80330eda 0xce04883c9071a 0xcc3b5882b050d 0x7f43b540338a6a) (w 0xcc21c876d0186 0xce01187690d26 0x1bac040c0910a41 0x8c1d0869511c2)) (q (w 0x213c14486cc8127 0x1d9c03a89510d4a 0x1d7c04887590046 0x1d8404987591412) (w 0x238437583a10d2a 0x8c00c80330ece 0x33c1ae812c8127 0x1dac00c87670b7e)))))) (q (q (q (q (q (w 0x24c1d080330d2a 0x107458c40938046 0x1d841ab8aaf0562 0x24c3b6826f0032) (w 0xe8401987670d2a 0xea019c7090046 0x8c3b4875b0796 0x2ae4170403b8066)) (q (w 0x1d7415c844906ca 0x1074019875b0796 0x1d6c03380190ec2 0x102c08c40938066) (w 0xcc033875a8187 0x1d9c1aa8448819f 0x24c3ac80cf0bde 0x1db420e80c30ed6))) (q (q (w 0x24e019875b0076 0x1d640198ba90eb5 0x19e019875b00ce 0x121428580fb00c1) (w 0x70c17740618902 0x26fc15c829d06f6 0x1d7400c87610562 0x30e019875b0796)) (q (w 0xeb43b384dd0365 0x20742ab83951436 0xc643af80c3077a 0x10d421d831707ca) (w 0x1db400c87610eae 0x1dac3ae80930076 0xcc3ad83cb04c6 0x2da061c0230ed2)))) (q (q (q (w 0x1c240258b890476 0x18428882650d22 0x28ac4548a23090a 0x157c2ab855b0112) (w 0x19c15c87f11002 0xec3b687630ece 0x1d84061875d0126 0xf2c131876b0032)) (q (w 0x8c3b480330eb6 0x1d6c01d876d075a 0x22400940238066 0xe643ae838d0782) (w 0x4e019875b0046 0x2ea415281a305dd 0x4c15889bf007e 0x8c1cc875d0032))) (q (q (w 0x118a009c0330eb6 0xd7c16940198622 0xce21d893e8047 0xddc2ea816f0a9d) (w 0x103c533843b0a4e 0x88c278895f07fe 0x10ec533403b8b22 0x8342fe404b886a)) (q (w 0x19e02f86b080c3 0x24e3db86710f4d 0x2cf200cc43d0031 0x12402940b7887a) (w 0x33e21c82548187 0x1ea2071c24d0249 0x3ae3dc80e98012 0x43637980090de1))))) (q (q (q (q (w 0xbe208cc4ad1581 0x1e7208dca670012 0x16320b7c7ad0012 0x2a0430d41758946) (w 0x67e0b281e6831b 0x1eb20d1c24b024a 0x19c3d541b38d6e 0x6e62838bcc80cf)) (q (w 0x23620ddc5e30695 0x104c2dd41c38ab2 0x7f61c0894283d7 0x1d5210ec0790ce9) (w 0x8ce10a8a93141a 0x8ca124c0c90e0d 0x8ce1228ac91702 0x74c131c9330025))) (q (q (w 0x91c32342878026 0x86611982188517 0x8540be8a930f8d 0x31c25786f482fb) (w 0x24438986651452 0x5f43d5423384be 0x1dc498417d8466 0x1a2c10c817c8467)) (q (w 0x70e0e181e282fb 0x1bd210cc4450891 0x2c4379429d9592 0x141409c42a98de2) (w 0x1d3a0bec17d055b 0x4c3c8829515ca 0x24ac28281390f82 0xf9c32e42d38f46)))) (q (q (q (w 0x9143a782df8b1e 0x4c282813905a6 0x2cc436e42d38f82 0x74c11986fd0196) (w 0x1a2c0be82d3041e 0x2b243db417d9702 0x8ce26e8888841f 0xcca169c49f11c5)) (q (w 0xb4c0be42f98706 0xb4e405861a82fb 0x63211cc4dd0471 0x2c4388418d9156) (w 0x137c1d18652862b 0x1b5a198c4dd0472 0xce638983338192 0x101219ec2451419))) (q (q (w 0x181c11943478736 0x1d0a1a5c4dd149e 0x1bca1aac741052a 0x13b45374375882e) (w 0xbae20882ea86f7 0x137c4a5823512b9 0x22021c6c29502aa 0x17821d6c52b087e)) (q (w 0xece322844b0e4e 0x177432d85a305d5 0x1e445478796876b 0x1074109817d0f16) (w 0x293a1dec13916f6 0x86c54843038606 0x142456043bd877a 0x17ac2998191029a)))))))) (q (q (q (q (q (q (q (w 0xef20c8c38314de 0x19b460443bd844a 0x193c54783490586 0x1e4409c89fd0a1a) (w 0x1e343b785e70bc6 0x15e40be878b08aa 0x444bc8a8c8587 0x1e4409c85f30586)) (q (w 0x116c10d82251522 0x1e5c0be878b077a 0x1e22008c7850426 0x7ea008c011171a) (w 0x8945c6867d0be6 0x1e5c008821b097e 0xc0a008cb7b0426 0x1d520fdc4dd0cbe))) (q (q (w 0x179c01442138566 0x5f43a481470bba 0x89620b86b28053 0xace201830d0c01) (w 0x15ba161c2af1575 0xc0e22784510876 0x15bc18b84350895 0xc0e331830306ee)) (q (w 0x8e011829300b5 0x1d0c02dc0090e89 0xf1600483e2877b 0x133a011c1990045) (w 0x10340c443c98942 0x103409d43cb9066 0xf2c03c813a879b 0x5f43a4413b8e0e)))) (q (q (q (w 0x1d543a785e90a1a 0x1de03b80128797 0x12921e8c24511b9 0x177c18143df8622) (w 0x284c29e43038eaa 0x39c00943e38a2a 0x3ce079801281cf 0x4a03fc07f0025)) (q (w 0x7c400941ef83de 0x1ee03d801283e3 0x4a076c0ed0025 0x74c009420d841a) (w 0x3be077801283a7 0x4a07cc0f90025 0x964009425b84b6 0xf9645a801284b3))) (q (q (w 0x4a128c2510025 0x1a6400943f3916e 0xffe27b801287f3 0x4a201c1d71685) (w 0x2cc400944059092 0x10fe4ef8012882f 0x4a06dc0db0025 0xbec00944459726)) (q (w 0x118e42b801285f7 0x4a237c7d70025 0x1ac009448397ae 0x886110801280d7) (w 0x4a015c1d70055 0x75c2ba40e581ca 0x124e5b080128913 0x5ca00bc1d7002d))))) (q (q (q (q (w 0x2b4009417383ae 0x75e2a68012815b 0x4a1ddc3bb0025 0xe34009406180c2) (w 0x1e940be879c8027 0x11ce22c8472871b 0x171c3fb834f085d 0x15c4144442f8b06)) (q (w 0x1d407e42898a6a 0x226c5ca818c81fb 0x3640f3418d8b06 0x87c5098b62893f) (w 0x4945ca853b14ee 0x160c5de893b1342 0xc5618a870e843f 0xe361c680b10f59))) (q (q (w 0xf5c30d82970471 0xa2a11cc4dd1136 0x1040f8428b8476 0x2c433844a180f6) (w 0x1860488060894b 0x10b2253c4390db5 0x1bfa216c64b0d1e 0x36413944bf821a)) (q (w 0xc4420d872681b3 0xfec22842738616 0xdd43db43fb9282 0x1c421bac2450486) (w 0x1eda261c6d50192 0x90c12286f303d6 0x229c5d541eb846a 0x179c3db87b90f66)))) (q (q (q (w 0x1eb40a385e30bba 0x135e3da84cf82fa 0x8226fc5b10a0d 0x8607b847502f2) (w 0x1d143aa88730789 0x1f442ae89fa81ef 0x35c05481e103ca 0x116c02f850708ea)) (q (w 0x26426840a98742 0x15744c2826d063e 0x4ac40b8b2b0f7e 0x1ecc28684810362) (w 0x26622d80a90f5a 0xdd402f840d0d75 0x194204cc3e70132 0x2643dc847b00be))) (q (q (w 0x2661f383a101ee 0x1ae41f388730fd5 0x12b416b80990fda 0x2294587830b0562) (w 0xd6c03e85690042 0xbd4258849b06ba 0xfc25a82a305de 0x7ba04cc5650732)) (q (w 0x26407c80e509be 0xc2c03e8b0f0042 0xbd425685690ada 0x126c16a82a3007e) (w 0xe6415182f505de 0x199c1cd84ed007e 0xfe1cd83168043 0xf1204cc6910ba1)))))) (q (q (q (q (q (w 0x10ec2d940a982a2 0x1d141e281890cd2 0x2b8a072c3790276 0x32c37440f78bbe) (w 0x1d1a0bcc0e50d96 0xd9429f84dd061e 0x19dc3a781b50892 0x10340a887550876)) (q (w 0x1d141e280e502f2 0x2a43a240e58276 0xec2054c3030276 0x1f41db832b007e) (w 0xd2a01fc0e50ade 0xcdc3a380b5046a 0x17a421a8317055e 0x1e42d384510892))) (q (q (w 0x3942b7805f0ae2 0x1d141e280a90e9e 0xfe0c4803f0276 0x1d4a054c0270bf5) (w 0x112c2f185dd0b0e 0xfc3a8813b0e8a 0x2d638383cd0e0e 0x102c15984ed08a1)) (q (w 0xfc282875081cb 0xfc0a387508277 0x179c1e5893a828f 0x10740a385dd0eaa) (w 0x1d4409d8753016a 0x1d4555403f807e 0x1c1a09dc215016b 0x59429d41478886)))) (q (q (q (w 0x54612081ab03c2 0xa0a016c02d1711 0x17dc3fb4179846e 0x13e2f2804e8357) (w 0x6ac25287530e8a 0x51c3a7803f0e86 0xfc35a8610828f 0x2c0c191831683c3)) (q (w 0x12ac00c8447035a 0xdbc18b40198872 0x10e44b483df035b 0x32c0f2c6cb0b82) (w 0x259a0f7c4390dd2 0x1b2a11bc61b07ae 0x9240f242a38492 0x51c3aa84790872))) (q (q (w 0x24014875083cb 0x1d04014c03f0e86 0xace2ee84b90493 0x7943a280090ea2) (w 0xfc3a181470eaa 0x7961368bfc828f 0x422177c5e50899 0x243a280b3092e)) (q (w 0x5f43a8803f0e86 0x6ac17f87528167 0x1d52084c1470e92 0x51c3a481090166) (w 0x19145fb85c08167 0x5f40488665062e 0x2cc1de836f0b3a 0x51c3a4817d0ea2))))) (q (q (q (q (w 0xa32084c2a3007e 0x16e458b85810a26 0x186c11a8b688357 0x23343fe85130356) (w 0x17242c481e50b96 0x290418c84fd0bee 0x97c3aa8665062e 0x116c39f874b03c2)) (q (w 0x24408487530e9e 0x5f43a880b3077a 0x2ce01f81470e92 0xb3424d891b06f5) (w 0x87c28a818c8213 0x166c18b41478d4e 0x116427f84fd02b2 0xd3c1b38538831b))) (q (q (w 0x226c2718147085a 0xbec34e818d0ea6 0x2cc39f874b0e9e 0x1d0c08487410772) (w 0x123416782b1007e 0x5620a3c4db08b2 0xc5c22c869d0b36 0xb3c0a384f509e6)) (q (w 0x11645e68459091a 0x5cc00b8470828f 0x11643aa852300ea 0x1064374859d028e) (w 0x6e200bc03f0e86 0xcbc2a28531029a 0x16f4224844b06b2 0x2cc20e859d002e)))) (q (q (q (w 0x2f3200bc14708b2 0x11241b2853909b6 0x5c3a982ff0e9e 0x142c22c80b3083a) (w 0x1d4a00bc2fb028e 0xfc3a1841903c2 0x97c05b80e0828f 0xbec0a386e90122)) (q (w 0x80c3a940e18eaa 0x2440c08285099a 0x6d41b68b250b86 0x8620a3c73f0d96) (w 0x10ac383414d8122 0x10740a6814682e7 0x4243a084790166 0x38400b84970e9e))) (q (q (w 0x2b5c29e401785f6 0x18fa070c50d02c2 0xe9c17081098726 0x1344364829106d6) (w 0x97407086410c8e 0x1d0c20e873f0e96 0x3fc30d40e1807e 0x1d2c070853906d6)) (q (w 0x1c1a070c50d0e7e 0x2cc07080b30846 0x38600b874908b6 0xd9c14784530c85) (w 0x131407080d31466 0x143429a82d70166 0x111a070c0170e92 0xc642f181bb08ba))))))) (q (q (q (q (q (q (w 0x108c12e861b0ea6 0x14e436581610e0e 0x1cfc3a58b250a7a 0x3840b98ad7083a) (w 0x1d2428680b3083a 0x143452c40e1802e 0x28207fc2690e92 0x28628683e316ce)) (q (w 0x284059841d15ad 0x5c3a480ff01c2 0x1d4c2c0822281c3 0x1d3c13689a10b8e) (w 0x5c3a4851901c2 0x51e037808481ff 0x15941e38293088d 0x2cc20e85e50446))) (q (q (w 0x5c070874f05ae 0xe9c08486a6829b 0x42645081f709d6 0xd142438a8305c9) (w 0xf4c1eb89270692 0x1aac319810907de 0x91c145863d0c82 0x17dc30f41098476)) (q (w 0xd3c3df41618b06 0xfbc0b08a6307b6 0x4240928685102e 0x38407f814d0ea6) (w 0xfc3a1873f0e96 0x5c3a480b308b6 0x108c215830881c3 0x25a406486ca81ff)))) (q (q (q (w 0x1d040598707083a 0x12bc0f740e181c2 0x3843aa839d0592 0xa9c2768b23002e) (w 0x10745544109873a 0x190a084c1090166 0x1b9c2ef874f098a 0x15c41a280e10eaa)) (q (w 0xd241a7848108a6 0x1d2405980d3051e 0x5360848741002e 0x1d5400b85dd0031) (w 0x1b9c3aa401981c2 0x3e423b416181c2 0x1aa414784db01f3 0xf4c1ec8a691136))) (q (q (w 0x1d3c26284e3085a 0x1d440a681610bbe 0x1d040f087530032 0x5c07087550212) (w 0x1d0c39f874b0772 0x16c00bc0b3007e 0x1d1200cc03f0e86 0x5c00c87510566)) (q (w 0x6404387548033 0x5e05980170e8a 0x129200cc9890949 0x914030405b9216) (w 0x1d400b83e7102e 0x62400b84130ea6 0x91414780f88167 0x139412e823714d2))))) (q (q (q (q (w 0x2c944c5851109b6 0x1cfc3a586cb036a 0x138c00b83e7144e 0x2fa2070c03f0e86) (w 0x1d2426280e10122 0x1d3c1a084130ea6 0xc5c25385dd0bbe 0x1d5400b84110802)) (q (w 0x62401487450166 0xa43a2825f0e82 0x104420083170e82 0x1d22014c0170312) (w 0x84c2c1817d121e 0x243a880290962 0x2ce01f8743094a 0x116c252838f02ed))) (q (q (w 0x160c16b801707ce 0x2cc212841f094a 0x1d4401484b10426 0x2ce01f87430012) (w 0x1d3c41d88731051 0x1d4425882130166 0xfc3a184a50012 0x2ce014801707ce)) (q (w 0x2c8a070c2eb002d 0x3841648373054e 0x1d140c484110802 0x5e00b80290166) (w 0xc5c014c0911031 0x8fa059c4110802 0x1a2418b84330192 0x2cc56e82d70e0e)))) (q (q (q (w 0x149c1f040b380ea 0x193c3a940e18592 0x5c3a383e70826 0xc945ca823881f3) (w 0x13742c188a90f96 0x7cc31d84628213 0x79455b80270c82 0x34c3df82e705c2)) (q (w 0x1d4c1aa851306ce 0x5c3a387410212 0x1d2c39f803f0e86 0x29a41e985c481a7) (w 0x14f40d082790b12 0xc4a0a6c7bf0a72 0x114c23281d90006 0x19ac339848d0c4e))) (q (q (w 0x142c28687490416 0xb8401382b1029a 0x1d0c39f874b05ce 0x5c3a383b9007e) (w 0x186c137885c829b 0x107452081e50e0e 0xd941b580f90892 0x1cfc3a580d3029a)) (q (w 0x14d42b884c706aa 0x1d1c0598741007e 0x213c11040d3802e 0x138423580d701be) (w 0x1d2c084875301a6 0xfc3a183550e7e 0x34e00b87470166 0x16fc13d82bb0b75)))))) (q (q (q (q (q (w 0x13743a984130bb6 0x1d5400b874709b6 0x10e40b540df81a6 0x34c3aa83310ea6) (w 0xd5406f827d0e92 0x2cc3a0803f0e86 0x182069c0170e8e 0x11942ad81f300d2)) (q (w 0xfc3a1835501be 0x5c3a380b30e82 0x4ec36540d381a6 0x1d0409387531376) (w 0x14d40be84c10e8e 0x34c3a880b3002e 0x13e027875281a7 0x1d3c00b874709ce))) (q (q (w 0xc0f940df81a6 0x9c105855b0ce6 0xb84173827d08ca 0x1d0c39f80df0e6e) (w 0x2cc1aa87410772 0xbdc00b8747007e 0x10143938316804f 0x1c8c3a985e50826)) (q (w 0x5c3a3803f0e86 0x9c18c80d30e9e 0x9141c88a16804f 0x285a06fc9e10756) (w 0x3e61c883a3117a 0x29342b083d5142d 0x77c0ee80f9074e 0xc4a06fc16501be)))) (q (q (q (w 0x132407cc3090c5e 0x37c03b846f0ea6 0x28dc0b1861d01ae 0x1d0c39f874b08aa) (w 0x1d1c01f83550e82 0x2cc069874f002e 0xe4407c40df804e 0xd0c55340f98ab6)) (q (w 0x213c04f410985ce 0x3e4084802f00ee 0x1d043a1873f0e96 0x5c3a3803f06aa) (w 0x1c207cc0b3004e 0xc4c316860f17de 0xd541d380a308ca 0x1a406b846f0ea6))) (q (q (w 0x1d0c00b874703e6 0x1d3c0598741007e 0x213c0f8410981a6 0x42422f8a4f046a) (w 0x35c237875306aa 0x1d1c07c81f300d2 0x1d0401f8743002e 0x426069874f0166)) (q (w 0x19b4163800100e1 0x16ea038cc090c16 0x2a9a093c5e504b6 0x82c1b8805700e2) (w 0x3024325866d0d06 0x7fc1e740718992 0x148c40385d5092a 0xcd43aa84390bbe))))) (q (q (q (q (w 0x1a6c3aa414d8562 0xb841b4837d0d96 0x49c3a98071029a 0x11a4235845309b6) (w 0x7cc1d383e70212 0x1d0c39f874b01f2 0xd543a083b90146 0x1d3c00b8747007e)) (q (w 0x37c3a4802701a6 0x77452840278166 0x278445f845f0b3e 0x1d0c1228a4f0d46) (w 0x5c3a3803f06aa 0x1d3c02780270166 0xa840c8402781a6 0x13e0be85e7096e))) (q (q (w 0x644038c435088d 0x28e1c1830d0802 0x13e00b804f062d 0x28c02784111081) (w 0x5f43088017096e 0x1d0c00487510bce 0x5e0138745007e 0x13e01382490e89)) (q (w 0x1d540438a8f0949 0x13c00b874f076a 0x243a8817d0e92 0xfc3a180270e8a) (w 0x103c42940178312 0xfe3128696804f 0xc52027c4330d81 0x183441c4087818e)))) (q (q (q (w 0x27d42db40a3858a 0x8ac10040b38b6a 0x145c212834c81a7 0x143426c40df86fa) (w 0x42612281fa81f3 0xa0a035c06b002d 0x49e11d8a27074a 0x2a617380a905c1)) (q (w 0x5363d480b10f71 0x58624783510921 0x1ed43f686370f9d 0x1b4c05886d482c7) (w 0x5ae1b68bb082cb 0x6cc00b80d702e9 0x5ce13e869f08d6 0x2a842c088a70b91))) (q (q (w 0xee2f2803b0f72 0xec0bac41310d5 0xee1bf82ef083a 0x299c0a481870985) (w 0x2a842c985950076 0xee0ba84f10bca 0x2e1406a81f30f0d 0x90c47481e70abe)) (q (w 0x18943cc806f0f56 0x21aa06ac03b0bca 0xf4069414988c6 0x35c5c28211020e) (w 0x16ec5c886a30b5a 0x34e20987ab03d6 0x1bcc06984db02e5 0xa542f2814901aa))))))))) (q (q (q (q (q (q (q (q (w 0x1eac3c386250f32 0x21aa06ac4d70076 0x5a06ac0d502f6 0x105c36f40ef81de) (w 0x444eb80168293 0x5ce27a854e8023 0x1e4a09ac135002d 0x9420bac7870012)) (q (w 0x1040e98201020e 0x41e10684168083 0x2440ff8041097d 0x128404a83f3006a) (w 0x1ec07680db007a 0x1b1a01ac20d03a6 0xd4020c0cb018e 0x43c2414035820e))) (q (q (w 0x105c3634095888a 0x36e10680cb018e 0x1b1c01781af0239 0x80407d8417013e) (w 0x1b9403b80f30d22 0x3ce00b820d03a6 0x27c20b83bb0da5 0x1b52083c20d107a)) (q (w 0x5240838009082e 0x324048820d0926 0x36e01a80db01e6 0x1b4a01ac035012a) (w 0x25636a86df0012 0x432079c20d050d 0x9a083c6f300be 0x12ec00b40278bca)))) (q (q (q (w 0x12e21c804a8293 0x3f20bbc1b30719 0x177c06740398072 0x3f626583da819f) (w 0x70a0c3c4cb14c5 0x160c0c94189848a 0x37e15f80de831b 0x5a0c8c21b002d)) (q (w 0x39c00b4193837a 0x6ae259801681cf 0x5a0dac4bd002d 0x128c00b41b9893a) (w 0x6f625480168377 0x5a0e0c1c1002d 0x10c00b41b7836e 0x11e02380168087))) (q (q (w 0x5a01ec03d002d 0x84400b40ed81da 0x42e085801683b3 0x5a078c0f1002d) (w 0x4dc00b41318262 0x43e088810e802f 0x130209bc1110389 0x36409241118222)) (q (w 0x6442bd40d98496 0x77612282de838b 0x4d20efc047002d 0x2eea0f0c1d9008e) (w 0x122c58c41e583b2 0x6dc0ac41ef8bae 0x52417941b78326 0x10dc02741f3808e))))) (q (q (q (q (w 0x7de2ec8614809f 0x1e120fdc3ed04b9 0x9045b4420380be 0x836021809c8417) (w 0x712108c4150d65 0x22e403f41ab8356 0x1fe1a5894900d2 0x235a04fc03d013d)) (q (w 0x3c60dc845901e2 0x79400b81d5036d 0x294c1ab41c583b2 0x3b40f841d5955e) (w 0x17fc00b40ed80f6 0x238a0f2c207040a 0x6ec00b41b5836a 0x8f414141f18216))) (q (q (w 0x2ae05585428427 0x192c31e800b144d 0x147c34886af02b6 0x142c1ca834f0156) (w 0xae448689631002 0x258c05e87f08017 0x42c0dc89148157 0x7960f28134817b)) (q (w 0x86606e82610841 0x65a030c07b00c1 0x10e41d6807b85da 0x86e3968254832f) (w 0x51e38086bb028d 0xc5a10fc439166d 0x1bc49f870116ca 0x1be3d380f50f4e)))) (q (q (q (w 0x148c33f81710315 0x15440b98b3481eb 0x1c20b8c3770a4e 0x13ec2a7407187fa) (w 0x39c1f2417386fe 0x74c427826281cf 0x213c12c80e68317 0x39c03580b281cf)) (q (w 0x1ae427859107f2 0x2a603683a50151 0x2ce2ed84a70259 0xf4073c1d917bd) (w 0x7442a4804a8443 0x34a115c5910bb6 0x19c14a827d09b6 0x1c44063810d0456))) (q (q (w 0x2411080930bb6 0x19c110816e80cf 0x32405a809480cf 0x242b881d90e22) (w 0x19c1108419021a 0x104c1ac844c80cf 0x10e42ed812d0b7e 0x15602a86f6816b)) (q (w 0x19c00482210f0d 0x34e05980ac80cf 0x34c04985db00d5 0x1dc04f406b80ce) (w 0x17040d64077909e 0x34e37280c90d8a 0xc2c03481d7043d 0x34c1f3841b0752)))))) (q (q (q (q (q (w 0xf7c2ce86f501de 0x34e21c8077109e 0x34c3268069013d 0x8d4076409f909e) (w 0x34e4278a09013e 0x4c06989a5013d 0x19c427807702ce 0x1eaa009c06b0b3a)) (q (w 0x243d98a0905f6 0x19c035801302de 0x19c03b82748027 0x156c06640138026) (w 0x1c3c045808d0156 0x1dc42ed859109aa 0x972035c7990572 0x156c1ca88d9155a))) (q (q (w 0x1afc05582670aae 0x14dc51140778572 0x155c2ad854b11b2 0x1e9c38780ab00ee) (w 0x1e743cc877100d6 0x88407987850f46 0x35404940138026 0x13e417685ba80ef)) (q (w 0x2182045c5df02a6 0x14a418b8159045e 0x16fc0a980270116 0xcb418b402784f6) (w 0x10e42ef83df127e 0x302431483128117 0xa5422a843f0c3a 0xbec06a87ab0126)))) (q (q (q (w 0x243b987af109e 0x19c110816f0f0e 0x332033c0130012 0x3ec0c2800b011a) (w 0x156c1cb8a23090a 0x1c3c03587a70156 0x1e7c29a85bd03b2 0x8843cc82b90ee2)) (q (w 0x4c03387850f3a 0x2c02380e68017 0x10f4203821a8027 0x54c0fb824f062e) (w 0x54c17640678bb2 0x236064870e80d7 0x27e10980fd0311 0x12fa055c1d9128d))) (q (q (w 0x15c405580cd818e 0x2400580d38e22 0x8c425f40ed8026 0x2c077c5710156) (w 0x14fa005c01301da 0x4e44d829905a6 0x104420080e1062d 0x38621c85df104a)) (q (w 0x42c22c81b902c1 0x4b62ed819681db 0x10e404881d910bd 0x566005810b02a7) (w 0x41a0b0c0ed0015 0x24c32c85db03b6 0x5843d58109052a 0x240ac87870f66))))) (q (q (q (q (w 0x1a441f841098016 0x7640f0801702da 0x5e08581bd008e 0x7c2084c00b0212) (w 0x80413b803d036e 0x6ec085880303b2 0x42400581598a46 0x3d41d786208213)) (q (w 0x177c21c8ad50ac6 0x64c0b940f584a6 0x158c2e780990096 0x6ec291810b091e) (w 0x243d940998bbe 0x10e42ed807a82c3 0x426084818a80f7 0x3342ed84570145))) (q (q (w 0x42c0a985710e1e 0xe2051c1090016 0x8cc14786d301ae 0xe61228aa51376) (w 0x62459680a7097d 0x3b43cd84dd0072 0x1e140a980a30f4e 0x4243d18571002e)) (q (w 0x46a00bc00b0216 0x56400b4039886a 0x36c10240178016 0x2c0e9884f0216) (w 0x2fa43704017802e 0x1c043e282890147 0x3363ca80c7070e 0xb2406dc4af0265)))) (q (q (q (w 0x2441ce871f019a 0x2cc21c83051552 0x65408740cd802e 0x180a084c5d70412) (w 0x15b4084810f84ca 0x10e455480910aca 0x33600b80cd0267 0x188c14280230db9)) (q (w 0x99434882450192 0x106438d81090dfa 0x1f9c2b2856d073a 0x2cc1828aa90122) (w 0x8e00b80cd0872 0x4ac3e8824300a9 0x15b408482650c06 0x10e455480910aca))) (q (q (w 0x8e01180170f9a 0x14ec09584db03d5 0x27b44f2850b04ca 0x2c02059c5db0362) (w 0x2344285853b09b6 0x10ec17685db0362 0x3363d980170166 0x1a44095850303d5)) (q (w 0x2cc02580cd04ca 0x33600b87b30bb6 0x2cac4b483670f0d 0x9741a0850f05d6) (w 0x9ac13380950026 0x1ebc3b985710192 0x27c400487b30362 0x2400b816f0e22))))))) (q (q (q (q (q (q (w 0xcfc14f817482a7 0xe0402684db06ce 0x254009825d1656 0x32413582670242) (w 0x12c17587110632 0x4344f881530876 0x9141fb86030f56 0x334049820f0832)) (q (w 0x5bc3d787730ae2 0x8c00487b30362 0xd0412e4023802e 0x25a41f382eb165a) (w 0x9ac13380c9012a 0x1af2066c6030ae2 0xadc17241218c76 0xc5a018c3670062))) (q (q (w 0x97c04880b701b6 0x54e0f7816881b7 0x99455485650ada 0x5c06d84390c06) (w 0x12bc20c86e481b7 0x97c04880b7062e 0x8c09680db0e3e 0x12bc20c86fc81b7)) (q (w 0x97c04880b7062e 0x8c06d812d0fce 0x36e27e8b00816f 0x9403680c903d1) (w 0x230410c847f023e 0x12c06d87ab01ba 0x176c0d880090166 0x5c00482ed0e22)))) (q (q (q (w 0x1340294025858a 0xe1406680450096 0x4841a080310f0e 0x126404a801304ba) (w 0x3244f8826b04ce 0x10641fb810d0a96 0x6c43d787730ae2 0x8c0128093048a)) (q (w 0x1c4405b80170012 0x2dc0b080b70012 0x198418b401381e6 0x4da011c5650b2e) (w 0x422012c059031e 0xc621c89810aca 0x1662df836100f5 0x180c13281530061))) (q (q (w 0x15942b680590f4e 0x1e8c03080911552 0xc600980170872 0x7442a4843b0071) (w 0xe62c885db0062 0x13845fd81130b75 0x37422a846709b6 0x1c22b879c80b3)) (q (w 0x230423f806900b2 0x1bc430980390f36 0x176c3b8879f018e 0x4c38780170f46) (w 0x1e00987a701e6 0x18240f1839700e5 0x3042bf880f077e 0x180c1fb82450176))))) (q (q (q (q (w 0xc43cc879f0e1e 0x5c00380130f46 0x1e07980130462 0x1262009c60301e5) (w 0x412018c26b0242 0x37444e811f0306 0x16a41f780fc8073 0x159455440598b56)) (q (w 0x1c2ef84390ba6 0x1c03b806184ca 0x142c394406d8012 0xbf42e8800102de) (w 0x3cc2c085550242 0x177c132853500b2 0x5c0048773000e 0x9fc24c826b04ce))) (q (q (w 0xc2000c0090e22 0x3cc44e80390202 0xdc24c863504fe 0x400b87110ee6) (w 0x2401b806d00c2 0x177c21c89a28003 0x13403484888063 0x2540868beb0822)) (q (w 0x35406480c701e6 0x1c4402580170ae2 0x56c01885df04aa 0x1c13280090002) (w 0xa1412280f28003 0x3240af86e08063 0xa1411a80270e3e 0x2403b8001000e)))) (q (q (q (w 0x60008031000e 0x2b5421c832d0045 0xb8a011c4390bbe 0xc9c0c38117056a) (w 0x1f2c5138127033a 0x9144f88005034a 0x4842aa81568063 0x66c018864100b2)) (q (w 0xc61228005034a 0x1bd201cc23d1421 0x85a030c7c500ce 0x1ab42ae81cb052e) (w 0x79a033c0dd10ea 0x37432e86ad074a 0x27cc370406d848a 0x51a039c4390c2e))) (q (q (w 0x1cc1f3806b05d6 0x177c0cc857102e2 0x33c0008017035e 0x1ae00386c3000e) (w 0x1c03581cf00c1 0x125c3e24061806a 0x18429180f50b7e 0xec0494061800e)) (q (w 0x2400380610f56 0x3841c387948077 0x90c01387010fa2 0x66c29a8067046a) (w 0x9c1ff80ac804f 0xec0008017000e 0x1bc07940278872 0x94c1e485bf0f2a)))))) (q (q (q (q (q (w 0x66421c80270a46 0x400b80070bbe 0x2400380770076 0x1c0af86d0804f) (w 0xc40af86d88077 0x6bc00385350076 0xc601380170002 0x38437a84f50231)) (q (w 0x66420c80cf0062 0x9c00385df0002 0xc601a8009006e 0x5c013806d0069) (w 0x8c00340278062 0x7f40254023804e 0x177c004886b089e 0x6bc2b880950712))) (q (q (w 0x8c0038001002e 0x3240af86d28003 0x43878001000e 0x1c2ef872e802f) (w 0x8e00080c90da6 0x46c06381fd0de1 0x1b4c011843b086a 0x400385df0192)) (q (w 0x600080170e1e 0x2003c24500fd 0x71200bc43911e2 0x8e0dd810b007a) (w 0x9e59586390c05 0x238a018c26f0e29 0x1be201ac17d0222 0x10c180403b8122)))) (q (q (q (w 0x11241c483008097 0x112c1bf804e80c3 0x13a035c5e507f6 0x1c74030804f895e) (w 0x13e01d804e80c3 0xc0409f839d1551 0xec02784490e3a 0x10c073404f87ce)) (q (w 0x5fa037c71d0602 0x127a027c03b009e 0x199418b40738496 0x6c09840779032) (w 0x6e01e814f0136 0x27203dc0c50e39 0x104c035407f807a 0x1c7413781d480d7))) (q (q (w 0x1f943e787ed0122 0x2d409987ea8137 0x1bc0bf87e50136 0x91440b87ec80df) (w 0x1bc03587eb0116 0x4a2027c17f009e 0x13c03780610052 0x12bc360402982fe)) (q (w 0xa4048825f0cca 0x1024161402982fe 0xa2027c8f1086e 0x140419f40298076) (w 0x6e4247403b80a2 0x16a2028c4590216 0x1862c188170642 0x6ec085803d03c9))))) (q (q (q (q (w 0x7645e2406b83b2 0xe2a045c04700df 0x1144393867b027e 0xf45e2409b8816) (w 0x16c04ec1d90f4a 0x1292056c0290f6a 0x2ce01487b505e2 0x12e02581d917a1)) (q (w 0x1e4c1c780ed0245 0x1f0a05ac0890f6a 0x1c7402580b502aa 0x91405686ff0166) (w 0x1ed43c9809d094a 0x239a025c7e50052 0x5fa04ec05306be 0x1ba025c04b0156))) (q (q (w 0x2f4437f406f807a 0x2b60ec871d018e 0x264c3f681590289 0x12c05680890e3a) (w 0x1e4c03787a5094a 0x2b601e80290f6a 0x11c56d81d915cd 0x2d602580ad0292)) (q (w 0x7fc3f680f705a9 0x1e9409a80190216 0x1bfc05a82a5003e 0x5240558adb03e6) (w 0x12c0568383008e 0x6601487b503b2 0x154424b88ad0f85 0xa43da838f0a4a)))) (q (q (q (w 0xac3f5401f82e2 0x9bc21481630026 0x1ed43f687930032 0x11e3f2871d0052) (w 0x12e2ed822d0135 0x1fac564830f0f85 0x11c0bf840d0096 0x12e3f280190f4a)) (q (w 0x1ed204dc10f0949 0x14ba056c029027a 0x165c2fc85d70806 0x2b422483791122) (w 0x1b7c04d80b1071e 0x1bfc38e87cf0192 0x1ed4025804700b6 0x643c987e50052))) (q (q (w 0x1a419485408137 0x1b7c04d83e707a2 0x1e4c1c787cf0192 0xa43da804b094a) (w 0x2fa436f409b8e3a 0x16c37f871d0192 0x2b601487b50096 0xb042cb85cd0bad)) (q (w 0x2bc40681f903ea 0x1d402482e91556 0xe841d980ad095e 0x1f0c22c80c90dbe) (w 0x129438e809b1592 0x12c023805b0dfe 0x643f280290f6a 0x14ac53588fa8093)))))))) (q (q (q (q (q (q (w 0x1241f382eb0876 0x16c37f82450136 0x1f9402584a5008e 0x11e00c80290f6a) (w 0x177c33182e90e5d 0x12e05987a48093 0x26e2d383110039 0x1e404d83470881)) (q (w 0xe24014817f0cd2 0x109c36f804b008e 0xfc3f58245125e 0x12e3f680470052) (w 0x177c21381a70dbd 0x7a04dc0470096 0x95421386df037e 0x4a43d282e906ee))) (q (q (w 0x26c1f3840d0822 0x11c0bf804b0bbe 0x1a5a00fc0190f26 0x1ec37f4047844a) (w 0xa402387ea8097 0x9bc0094047803e 0x1f940bf80470e3a 0x1faa009c7ed0032)) (q (w 0x1fb4009803f0536 0xaaa009c0290f6a 0x17201fc2eb054e 0x13414f803b004a) (w 0x11401f896905d2 0x2b243e18687070a 0x643f2817f008e 0x14a00cc013003e)))) (q (q (q (w 0x10c413982e90676 0x11402488410e5e 0xe0c16b804b0dbe 0x4c00c85df003e) (w 0x21040ae8ac6804b 0x4c00c85df004a 0x2d443e34013803e 0x7e0be808e8033)) (q (w 0x14341ee85771309 0xab400940258362 0x2a4c50687d28077 0x5f40d587bb042a) (w 0x2f1201fc2430026 0x32436b80438086 0x1b8a023c9fd0e26 0x1f1c26e804302d6))) (q (q (w 0x8540d58a93008e 0x16c03140478572 0x135c009803f008e 0x6ac3c4403f8052) (w 0x4c01f80118022 0x2ddc547403f8486 0x50c46e807307ea 0x90c5d5826904da)) (q (w 0x1b8c03e8aaa808f 0x11c10a8a930196 0x16c031801f13d2 0x4c01484d7000a) (w 0x186401d803f0362 0x178c25c80e4803f 0x133c05880630026 0x7c00981390052))))) (q (q (q (q (w 0x11e01484d6807f 0x12600f81b50025 0x2b240638b510e25 0x12401f8013003e) (w 0x9bc372401f8c32 0x85454987031756 0xec0be86f70dfa 0x261200fc013003e)) (q (w 0x9a41a9841f04ba 0x6c431b8bab04da 0x4e403c846c8077 0xa426784a500c6) (w 0x1c4a01fc01f0026 0x64410e40498042 0xc3a025c01f0026 0x12c01a804d881a))) (q (q (w 0x1034359801f0026 0x2ddc4874035803e 0x4a025c58307de 0x1c5202dc03500c6) (w 0x5543dd405d9326 0x9140be878b0356 0x64447c807e80e7 0x16c03982b9071e)) (q (w 0x44009803f008e 0x2ac01f82450026 0x5f402e4011803e 0xa426b803f0026) (w 0x9bc01d870c808f 0x4401f80471756 0xee01484d7000a 0x1b8a023c57d0e41)))) (q (q (q (w 0x11c064857d0276 0xee00f80130076 0x2b240be8b510f75 0x14454804a808f) (w 0x2eac134826d0b06 0x18c02388171766 0xed400c4047848a 0x2b2401d84d7008e)) (q (w 0x7c00980290022 0x1eca008c035007e 0xfc00880290636 0x642be87e88033) (w 0xbca008c0130022 0x13bc008401985f2 0x6cc3e840118026 0x1c0402f86f28027))) (q (q (w 0x9c405c8228803f 0x160c11e81cb140a 0x3ac02f87ee8053 0x1afc4d040358772) (w 0x1a9c0d189270c36 0x84c15c80df0a8e 0xf0c1ca8ace8077 0x4bc16e82db0782)) (q (w 0xd9c1b58183023a 0xfdc00280270296 0x126201fc1b10c06 0x1eb2023c0c101a2) (w 0x1c82025c7d3002e 0x1c3a02dc711002e 0x67c0e1405d80be 0x29403040638496)))))) (q (q (q (q (q (w 0x2406f85470076 0x1f4201dc2450022 0x2f43cd405580aa 0x1e1c252878480c3) (w 0x1ee000814c80e7 0x1bca03ec2030f0d 0x1ea203fc703002e 0x18c04f408f8002)) (q (w 0x26e36182d080c7 0x2fa04fc0d50f6d 0x1404c87b9114e 0x9143d987ad0f5e) (w 0x1bf204cc7b3013e 0x1c6c18b80c7095e 0x8c12f80910cca 0x32c02a40238132))) (q (q (w 0x83436c80310302 0x12c00281d90122 0x26401180318022 0x76401e88788047) (w 0x297a025c8690de6 0x141228181141a 0x83400d820680ab 0x5c0ec810b0122)) (q (w 0x8c29a80310022 0x724404401b8096 0x9941f381d90216 0x141228181102e) (w 0x2240a0871e8047 0x6c02f802300d6 0x32438d40238022 0xc60ec80430dba)))) (q (q (q (w 0x32404a40238046 0xf438781f10382 0x15c401187a303b2 0x4400d80090772) (w 0x12e01580928047 0x1540ec80430dd9 0x8c008801b00be 0xee419e804a80ab)) (q (w 0x1543cd801b0b7a 0x4400d80090046 0x11ec01e81348047 0x6ec0ec810b02b2) (w 0x8c008808f0062 0xc6008801b0012 0x1c7c38989bb0e19 0x1c199403d8d8e))) (q (q (w 0x10c045803d03da 0x24047805f03b2 0x6c01180310022 0x2f2011c0f1000f) (w 0x26a018c0511252 0x77a01ec05106ba 0xd7401e80310d9e 0x1840ec810b00a2)) (q (w 0x4400081b908b6 0x4400480070046 0xc1a003c01b0772 0xee40b781d90086) (w 0x1e008801b000e 0x2c074401b88f2 0x8e008801b00de 0x1e7c002803b0f09))))) (q (q (q (w 0x44003800901de 0xc52003c02300de 0x8c3c280318c62 0x24c252801b0026) (w 0x4e008806f000e 0x4c05580870219 0x1bc00880070126 0xa430f8646800f)) (q (w 0x160c002826f01fe 0xfbc3d787110027 0x1e64122818d0b56 0x1bc00587b90b06) (w 0x8e008801b000e 0xaf4113805705c5 0xc2400183a50152 0x2a3c28d85170346))) (q (q (w 0x2ac3c380231276 0x10641f783e90de6 0x1eb43d780050b56 0x1ee42c18799048a) (w 0x4400d806f0016 0xc540494003800e 0x2841cf89388047 0x201401685570342)) (q (w 0x110c07c83570416 0x1401180c704de 0x14343df87af0f32 0x1eb4001809f0f66) (w 0x1bc00580070f72 0x5c0110036 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17114497145),(1,117656133214248),(2,67),(3,117653583077416),(4,8120885333),(5,117652643553320),(6,120958896808086),(8,983093),(9,314474552821487174362111262751),(11,17114521721),(12,9445818460806795829384),(14,120960910401693),(15,7896165816038547464220),(16,15369674953),(18,21104009731681974697572196164435279913),(19,20937876514619369821493974118084976670),(21,1144053409075879989),(24,76472454251921789892091977),(25,140754603090127),(26,1143983582907146327),(27,876630),(28,68725651234869),(31,171523084407761879693852245146110410342421),(32,1179677),(35,3911101596930408808479),(36,117111478059038),(38,15369674909),(39,125908712874197),(41,936861981922656392),(44,2535603291679657116643798167175212),(45,69277353426974),(46,1139477232017375262),(47,139102516093015),(49,37783064384031420385181716),(50,69823015288879),(51,2515296119950120219758071837474857),(54,563005484463202345),(55,1744936),(56,1153061707037974736),(57,963886881912619080),(59,118211191840918),(61,1139528367697019001),(62,9335016381576574042184),(63,702630819223224348),(64,14430052509),(65,990909028627619985),(66,414377898989232148),(67,139102583947293),(70,14227767313),(78,936858133631959176),(79,132505513459798),(81,1134993427827490832),(97,936861982728003720),(105,7896161337177730105384),(108,4686035973815725793288),(113,572025879400980509),(117,1144031967324389497),(121,52),(129,314470925859556380640910016543),(131,1139528363938881564),(138,1085493418036633764),(146,69827377856572),(149,62126568210473),(151,328789163828887559),(165,38085074311363110877102110),(168,508967234589573165),(178,1139528367697166352),(183,1035945576267456614),(187,1139537163924963430),(188,3959857172),(189,139104395796637),(198,69827377463343),(211,140753663393937),(212,13429788191944442880044),(227,139104395952273),(238,959335446885081129),(253,2535581007851997329148947311476765),(264,117111814430877),(272,1761320),(273,1139548160853319900),(299,141304357945456),(324,8449153783441192722449),(334,68914527665196939723743260),(340,1139528367697264668),(341,932355636938907793),(357,8560329695528098078856),(364,2576168110887034285015229172097068),(367,7858875980883054469161),(374,16980353230),(394,139102583947294),(395,14631420108),(398,1144039658067099735),(412,15302000740),(419,120410818715796),(425,572019280922140745),(491,2535563671855448907461402672087084),(507,563012079385419817),(524,68725181423645),(535,2576175536713438509982320368795678),(560,572019281995948063),(569,127008962584740),(574,138001461330070),(614,1130521714037350462),(617,572025879736737840),(628,954832948380229716),(709,16912310325),(711,8117526714682196795433),(723,14295793821),(736,122060556312721),(760,218257487446022),(762,1751958533056086060),(764,120958896808081),(769,563012079989465129),(781,262470492037476332793191841836),(789,40134926172177),(810,4685981958111545188425),(817,140753663336653),(818,14698602646),(820,122060086575261),(823,14295834781),(828,14610298737421724516418),(850,14429618321),(861,138548934582325),(921,9445818460806795092077),(1019,69827377741886),(1035,69827377725500),(1036,118211393167510),(1048,1004372544080191591),(1049,120960709206164),(1076,14362001437),(1096,14631444625),(1097,454917442998018089),(1132,68727664902197),(1134,563000534983155732),(1139,114358941237388),(1153,463926291520200745),(1196,508946894631018513),(1200,8855473099851636269140),(1219,131951059410985),(1264,382843355748802580),(1272,68725584339004),(1285,16912310332),(1298,495452590638293065),(1303,59380540940324),(1410,29140413816852),(1420,14899929286),(1434,9150634525732254580777),(1482,572024230469533775),(1499,454892702644117512),(1504,454892702174257172),(1524,10537320593),(1525,29140078370836),(1528,16980304085)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2510930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1c00580d300e5 0xe008800300de 0xc9c13780130fed 0x160c46c82450b56) (w 0x1bc40bd87a2800f 0xe11080028017 0x4e001819b00c9 0xa041eb84d300b1)) (q (w 0x205c193842f04d2 0x160c03689f1024a 0x6e0098003000a 0x32011c40d1065) (w 0x324051400d8826 0x3412280910e3e 0x28a006c091046a 0xee401b80c9000e))) (q (q (w 0xa600680130122 0x1c3c38f80d90035 0xbc1dc80370052 0x25c0118003001a) (w 0x88c36b401b8122 0xc369898700ce 0xa140958be90b3a 0x8c13780c9099a)) (q (w 0xc00680130122 0x1c6a011c01b0826 0x3ec144847d0446 0x2edc08e82650e26) (w 0x4400181af050a 0xa45f486c68053 0x6c20980230e1a 0x25c0178081001a)))) (q (q (q (w 0x2fa4371400d8122 0x5c1dc805b0192 0x1d400680910022 0x31c0038700801b) (w 0x13a00bc6bb0026 0x163c38980910cca 0x106440b870f07ce 0x1aec00b86e50e3e)) (q (w 0xee40018037001a 0x2741b18b188037 0x224400a88e700a6 0x1b1435280910cca) (w 0x1a9400780c70192 0x3406380c90d8a 0x1c54418871a801f 0x11cc08a82ed0b82))) (q (q (w 0x1c6a00ac81900ee 0x6a40e3861b172a 0x21414883e707d6 0x1c3c00a870d13c2) (w 0x156406b8bf10d42 0x2c140f387130bea 0x1a45e0817917d6 0x4c06586c70d4a)) (q (w 0x24400786e50486 0x1401b801b0b3a 0x3e00683b90006 0x3c02d80c700fd) (w 0x3600680110772 0x44388805f0e3d 0x124386400f801a 0x3404f87b28027))))) (q (q (q (q (w 0x6e064800e802b 0x1e42d383470039 0x343cc87b70816 0x3e063800e803b) (w 0x343cc801d0de6 0x59411a85f8803b 0x1ec13780c90256 0x104c00a80030022)) (q (w 0x1edc00e83a10552 0x741d08315001a 0xe84043800d0f6e 0x5600687b7003a) (w 0x7615282ab0421 0x1eaa011c1dd0005 0x542d38023055e 0x1c42011c00d0de6))) (q (q (w 0x54122818d000e 0x8c00080eb0f5e 0x34434800d0022 0x17c00d86e0800f) (w 0xb6200ac011000e 0x240c12085550ab6 0xabc3e2858f1126 0x1e5412b841d006a)) (q (w 0xe2400e81a70cd2 0x169c206828f002a 0x1c02f80030fce 0x56008800d003e) (w 0x44006866f003d 0x6c4ac87948037 0xa3c003805f0006 0x44006801f0b4e)))) (q (q (q (w 0x163c11a80828037 0x6c37082af0f8a 0x7c00a85a7081a 0x1c02f8003001a) (w 0x32437240158022 0x1c418b401b809a 0x762ef80330cc6 0x7438180170dc9)) (q (w 0x1bf400d86c50712 0x1c02f858b009a 0x77419c80178022 0xc7200dc0150006) (w 0x1f0400d8389003a 0xc00381dd002e 0xfdc0234017802a 0x6e00380030c06))) (q (q (w 0x13433787890e26 0x5c0ee805f0b16 0xc00a8011000e 0x1bbc00d86e4803f) (w 0x5c00f829d0042 0x17c001858b002a 0x3c00ac011000e 0xfd40538062801f)) (q (w 0x5e1268817031a 0x93416f80c70025 0x4e0018015001e 0x634269826903f5) (w 0x93400280e3102e 0x7e00181b10c06 0x1c84010c0c70029 0xc12682df002e)))))) (q (q (q (q (w 0x5200bc015001e 0xe2400e40238082 0x1c6a00bc0170046 0xfa00bc0170042) (w 0x282c00d88dd0072 0x1c02f8003049a 0x3c00f80130022 0x17c200ec015002e)) (q (w 0xd9c0c18679025e 0x2c14013814b039a 0xfb41fa80a702f2 0x180c0d8801f003a) (w 0xfdc00980050036 0x3c1268a0b002e 0x1c02f8003002a 0x11400c400f8022))) (q (q (w 0x12b41c180cb02ca 0x1794006807d0016 0x1c004800f0f46 0xc40b740138022) (w 0x1ea400680130056 0x2400787a70002 0x2a009c011000e 0x3c006807d010e)) (q (w 0x2e00880070012 0x289451783890e65 0x18ac0b78b3502ca 0x37400582d70056) (w 0x1e8c2f280130f36 0x4001800d0ae2 0x1c004800f0f4e 0x3c046400b8022)))) (q (q (q (w 0x4e00880070012 0x5dc24d82cb0185 0x1741c2804508c2 0x1ea4083801302ca) (w 0x3403e800b0002 0x1c004800f0f4e 0x1e9c00680870022 0x440038009001e)) (q (w 0x942ae81508027 0xd4c0b789610caa 0x1422d80130056 0x43d48003001a) (w 0x1c004800f0f4e 0x4e00585350022 0x14214826f0205 0x37400580010f52))) (q (q (w 0x1c00480130f36 0xc54001800f0022 0x2400787a7001a 0x1ea42748011000e) (w 0x1c004800f0002 0xf30022 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h64 h66 h76 h79 h91 h108 h112 h122 h123 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510930 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u91 Z1389 91) u123 123),(R u112 Z2359 112),Z3352⟩,⟨(R u66 Z502 66),(R u32 (R u16 Z1614 16) 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3689⟩,⟨Z946,(R u37 Z1879 37),Z2798,Z3959⟩,⟨(R u21 Z1133 21),(R u112 Z2052 112),Z3105,Z4099⟩⟩,⟨⟨(R u66 Z87 66),(R u21 Z1452 21),Z2395,Z3473⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u66 Z1751 66),Z2679,Z3810⟩,⟨Z1016,(R u37 Z1910 37),Z2832,(R Z3980 u79 79)⟩,⟨(R u32 Z1191 32),Z2117,Z3167,Z4119⟩⟩,⟨⟨(R u66 Z183 66),(R u32 Z1511 32),(R Z2434 u79 79),Z3521⟩,⟨(R u16 Z734 16),Z1785,Z2696,Z3871⟩,⟨(R u21 Z1049 21),Z1958,Z2888,Z4022⟩,⟨Z1227,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3227,Z4144⟩⟩,⟨⟨(R u1 Z411 1),(R Z1548 u96 96),Z2551,Z3635⟩,⟨(R Z904 u2 2),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2766,Z3916⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4043⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2310 101),Z3301,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R u91 Z1393 91) u123 123),(R u112 Z2366 112),Z3412⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),Z2627,Z3746⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),Z2804,(R Z3964 u79 79)⟩,⟨(R Z1154 u151 151),(R u112 Z2057 112),(R u57 Z3117 57),Z4106⟩⟩,⟨⟨(R u1 Z102 1),(R Z1470 u157 157),Z2401,Z3491⟩,⟨(R u16 Z687 16),Z1755,Z2683,Z3816⟩,⟨Z1022,(R u37 Z1914 37),Z2841,Z3993⟩,⟨Z1195,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4123⟩⟩,⟨⟨(R u66 Z284 66),(R u32 Z1516 32),(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3557⟩,⟨(R u32 (R u16 Z785 16) 32),Z1796,Z2700,Z3898⟩,⟨(R u21 Z1057 21),(R u37 Z1969 37),Z2906,Z4027⟩,⟨Z1235,(R (R Z2219 u108 108) u123 123),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4148⟩⟩,⟨⟨Z459,(R u32 Z1557 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3642⟩,⟨(R u66 Z921 66),Z1848,Z2771,Z3943⟩,⟨(R u21 Z1086 21),Z2018,(R u121 Z2942 121),Z4047⟩,⟨(R Z1336 u122 122),Z2335,(R Z3312 u96 96),Z4164⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z64 65) 66),(R u91 (R u76 Z1428 76) 91),(R u112 Z2370 112),Z3420⟩,⟨(R u91 (R u76 Z548 76) 91),Z1723,(R Z2644 u123 123),Z3753⟩,⟨Z989,(R u101 Z1895 101),Z2813,(R Z3971 u79 79)⟩,⟨(R u85 Z1159 85),(R u57 Z2070 57),(R u121 Z3132 121),Z4110⟩⟩,⟨⟨Z151,(R u85 Z1490 85),(R Z2406 u48 48),Z3498⟩,⟨(R Z720 u80 80),Z1765,Z2687,Z3821⟩,⟨Z1036,(R u101 Z1935 101),Z2856,Z4003⟩,⟨(R u32 Z1200 32),(R (R Z2166 u108 108) u122 122),Z3204,Z4128⟩⟩,⟨⟨Z293,Z1532,(R u112 (R (R Z2487 u80 80) u108 108) 112),Z3606⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1813 u67 67) u97 97),(R u37 (R u21 Z2720 21) 37),Z3906⟩,⟨(R u85 Z1064 85),(R u37 Z1974 37),Z2910,Z4031⟩,⟨(R Z1256 u27 27),Z2276,(R Z3259 u123 123),Z4152⟩⟩,⟨⟨(R (R Z480 u2 2) u12 12),Z1569,(R Z2589 u122 122),Z3649⟩,⟨(R u66 Z925 66),(R Z1868 u108 108),Z2790,Z3950⟩,⟨(R u85 Z1106 85),(R Z2035 u48 48),Z3052,Z4081⟩,⟨(R Z1340 u122 122),Z2347,Z3321,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),(R u76 Z1436 76),Z2375,Z3427⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R Z1734 u2 2),Z2675,Z3765⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1905,Z2824,(R Z3976 u79 79)⟩,⟨Z1182,(R u121 Z2093 121),(R u121 Z3144 121),Z4114⟩⟩,⟨⟨(R u76 (R u66 Z178 66) 76),(R u32 Z1503 32),(R u112 Z2414 112),Z3505⟩,⟨(R u16 Z728 16),Z1773,Z2691,Z3854⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4013⟩,⟨Z1218,Z2170,(R Z3209 u122 122),Z4132⟩⟩,⟨⟨(R Z401 u80 80),Z1544,(R u121 Z2516 121),Z3612⟩,⟨Z894,Z1819,(R u101 (R u85 Z2746 85) 101),Z3911⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1987 101),(R u57 Z2925 57),Z4038⟩,⟨Z1293,(R u37 Z2287 37),Z3292,Z4156⟩⟩,⟨⟨(R u76 Z498 76),(R u91 Z1597 91),Z2594,Z3665⟩,⟨(R u66 Z929 66),(R u37 Z1874 37),Z2794,Z3955⟩,⟨(R u85 Z1112 85),(R u112 Z2046 112),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4091⟩,⟨(R u91 Z1373 91),(R Z2351 u48 48),Z3326,(R u91 Z1373 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R u91 Z1390 91) u123 123),Z2361,Z3353⟩,⟨(R u66 Z503 66),(R u32 (R u16 Z1620 16) 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3690⟩,⟨(R Z957 u27 27),(R u37 Z1880 37),Z2799,Z3960⟩,⟨(R u21 Z1140 21),(R u112 Z2054 112),(R u57 Z3106 57),Z4101⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1456 21),Z2398,Z3475⟩,⟨Z671,Z1752,Z2680,Z3811⟩,⟨Z1019,(R u37 Z1911 37),Z2837,Z3981⟩,⟨Z1192,Z2124,Z3168,Z4120⟩⟩,⟨⟨(R u76 Z184 76),(R u32 Z1512 32),(R u112 Z2464 112),Z3522⟩,⟨Z736,Z1787,Z2697,Z3872⟩,⟨(R u21 Z1050 21),(R u37 Z1959 37),Z2891,Z4023⟩,⟨(R Z1229 u96 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3231,Z4145⟩⟩,⟨⟨(R u1 Z414 1),(R Z1550 u96 96),Z2560,Z3637⟩,⟨(R Z906 u2 2),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2767,Z3917⟩,⟨(R u21 Z1081 21),(R u101 Z1999 101),(R u121 Z2939 121),Z4044⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2320 101),(R u112 Z3302 112),Z4161⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u91 Z1422 91),(R u112 Z2367 112),Z3415⟩,⟨Z525,(R u37 (R u1 Z1677 1) 37),Z2639,Z3747⟩,⟨(R u91 Z971 91),(R u101 Z1889 101),Z2806,(R Z3967 u79 79)⟩,⟨(R u85 Z1156 85),Z2060,(R u57 Z3118 57),Z4107⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1475 85),Z2402,Z3493⟩,⟨(R Z696 u142 142),(R u66 Z1756 66),Z2684,Z3817⟩,⟨Z1028,(R u101 Z1932 101),Z2849,Z3995⟩,⟨(R u32 Z1197 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4125⟩⟩,⟨⟨Z287,Z1518,(R u112 (R (R Z2484 u80 80) u108 108) 112),Z3559⟩,⟨(R u32 (R u16 Z791 16) 32),Z1797,(R u37 (R u21 Z2710 21) 37),Z3900⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),Z2907,Z4028⟩,⟨(R u57 Z1242 57),(R (R Z2220 u108 108) u123 123),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4149⟩⟩,⟨⟨Z466,(R u32 Z1561 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3644⟩,⟨Z922,Z1863,Z2776,Z3944⟩,⟨(R Z1102 u150 150),Z2023,(R u121 Z2943 121),Z4048⟩,⟨(R Z1337 u122 122),Z2336,Z3317,Z4165⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R u91 Z1429 91),(R u112 Z2371 112),Z3422⟩,⟨(R u76 Z599 76),Z1724,(R Z2645 u123 123),Z3754⟩,⟨Z990,(R u101 Z1896 101),Z2814,(R Z3973 u79 79)⟩,⟨(R u85 Z1166 85),(R u57 Z2074 57),(R u121 Z3137 121),Z4111⟩⟩,⟨⟨Z160,(R u85 Z1493 85),(R u112 Z2409 112),Z3500⟩,⟨(R Z721 u80 80),Z1770,Z2688,Z3823⟩,⟨Z1037,(R u101 Z1936 101),Z2858,Z4005⟩,⟨Z1201,(R (R Z2167 u108 108) u122 122),(R Z3205 u122 122),Z4129⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z1533,Z2488,Z3608⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1814 u67 67) u97 97),(R u101 (R u85 Z2736 85) 101),Z3907⟩,⟨(R u85 Z1066 85),(R Z1983 u167 167),Z2911,Z4032⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u37 Z2278 37),(R Z3260 u123 123),Z4153⟩⟩,⟨⟨(R (R Z481 u2 2) u12 12),Z1573,(R Z2591 u122 122),Z3651⟩,⟨(R u66 Z926 66),(R Z1869 u108 108),Z2791,Z3951⟩,⟨(R u85 Z1107 85),(R u112 Z2042 112),Z3096,Z4083⟩,⟨(R u91 Z1368 91),Z2348,Z3322,(R u91 Z1368 91)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R u76 Z1440 76),Z2380,Z3428⟩,⟨(R (R u76 Z615 76) u108 108),(R Z1735 u2 2),Z2676,Z3769⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1906 37),Z2827,(R Z3977 u79 79)⟩,⟨(R u32 Z1187 32),(R u121 Z2096 121),(R u121 Z3150 121),Z4116⟩⟩,⟨⟨(R u66 Z180 66),(R u32 Z1504 32),(R u112 Z2416 112),Z3506⟩,⟨(R u16 Z730 16),Z1774,Z2692,Z3865⟩,⟨(R u21 Z1045 21),(R u101 Z1940 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4015⟩,⟨Z1220,Z2188,(R Z3210 u122 122),Z4141⟩⟩,⟨⟨(R Z403 u80 80),Z1545,Z2541,Z3613⟩,⟨Z896,Z1822,Z2753,Z3913⟩,⟨Z1076,(R u101 Z1995 101),(R u57 Z2926 57),Z4039⟩,⟨Z1294,(R u37 Z2290 37),(R u112 Z3293 112),Z4157⟩⟩,⟨⟨(R u76 (R u66 Z499 66) 76),(R (R Z1603 u79 79) u96 96),Z2606,Z3666⟩,⟨Z936,(R u37 Z1875 37),Z2795,Z3956⟩,⟨Z1129,(R u112 Z2048 112),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4092⟩,⟨(R u91 Z1375 91),(R Z2353 u48 48),Z3327,(R u91 Z1375 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R u91 Z1391 91) u123 123),Z2362,Z3357⟩,⟨Z504,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3742⟩,⟨(R Z962 u27 27),(R u37 Z1882 37),Z2802,(R Z3961 u79 79)⟩,⟨(R u21 Z1142 21),(R u112 Z2055 112),(R u57 Z3111 57),Z4103⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1458 21),Z2399,Z3488⟩,⟨(R u16 Z683 16),(R u66 Z1753 66),Z2681,Z3813⟩,⟨Z1020,(R u37 Z1912 37),Z2838,Z3983⟩,⟨(R u32 Z1193 32),Z2135,Z3178,Z4121⟩⟩,⟨⟨(R u76 Z185 76),(R u32 Z1513 32),(R u112 Z2475 112),Z3524⟩,⟨(R u16 Z779 16),Z1788,Z2698,Z3896⟩,⟨(R u21 Z1052 21),(R u37 Z1960 37),Z2893,Z4024⟩,⟨(R Z1230 u96 96),Z2214,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4146⟩⟩,⟨⟨(R u1 Z417 1),Z1553,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3639⟩,⟨(R Z908 u2 2),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2768,(R Z3940 u79 79)⟩,⟨(R u21 Z1083 21),Z2011,(R u121 Z2940 121),Z4045⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,(R u112 Z3304 112),Z4162⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R u91 (R u76 Z1423 76) 91),(R u112 Z2368 112),Z3417⟩,⟨Z530,(R u37 (R u1 Z1678 1) 37),(R Z2641 u123 123),Z3749⟩,⟨(R u91 Z980 91),(R u101 Z1891 101),Z2811,(R Z3969 u79 79)⟩,⟨(R u85 Z1157 85),Z2064,(R u57 Z3124 57),Z4108⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1481 85),(R Z2403 u48 48),Z3495⟩,⟨Z716,(R u66 Z1757 66),Z2685,Z3818⟩,⟨Z1033,(R u101 Z1933 101),Z2850,Z3997⟩,⟨Z1198,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190),Z4126⟩⟩,⟨⟨Z288,Z1519,(R u112 (R Z2485 u80 80) 112),Z3560⟩,⟨(R (R u16 (R Z799 u12 12) 16) u48 48),Z1799,(R u37 (R u21 Z2716 21) 37),Z3901⟩,⟨(R u85 Z1060 85),(R u37 Z1971 37),Z2908,Z4029⟩,⟨(R u57 Z1245 57),(R (R Z2221 u108 108) u123 123),Z3239,Z4150⟩⟩,⟨⟨Z469,(R u32 Z1562 32),Z2579,Z3645⟩,⟨(R u66 Z923 66),(R Z1865 u108 108),Z2777,Z3947⟩,⟨(R u85 Z1103 85),Z2030,(R u121 Z2944 121),Z4049⟩,⟨(R Z1338 u122 122),Z2339,Z3318,Z4166⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R u91 (R u76 Z1430 76) 91),Z2373,Z3424⟩,⟨(R (R u76 Z612 76) u80 80),Z1726,(R Z2646 u123 123),Z3755⟩,⟨Z992,(R u101 Z1901 101),Z2815,(R Z3974 u79 79)⟩,⟨(R u85 Z1168 85),(R u57 Z2076 57),(R u121 Z3138 121),Z4112⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),Z1500,(R u112 Z2411 112),Z3501⟩,⟨(R Z723 u80 80),Z1771,Z2689,Z3824⟩,⟨Z1039,(R u101 Z1937 101),Z2859,Z4006⟩,⟨(R u32 Z1202 32),(R Z2168 u122 122),(R Z3206 u122 122),Z4130⟩⟩,⟨⟨Z353,Z1536,(R u57 Z2490 57),Z3610⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1817 u67 67) u97 97),(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨(R u85 Z1068 85),(R u101 Z1985 101),(R u57 Z2923 57),Z4033⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u37 Z2284 37),(R Z3262 u123 123),Z4154⟩⟩,⟨⟨(R u76 (R u66 Z496 66) 76),(R Z1579 u27 27),(R Z2592 u122 122),Z3661⟩,⟨Z927,(R Z1870 u108 108),Z2792,Z3953⟩,⟨(R u85 Z1109 85),Z2044,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4087⟩,⟨(R u91 Z1370 91),Z2349,Z3323,(R u91 Z1370 91)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1447,Z2382,Z3430⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),Z1749,Z2677,Z3773⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1907 37),Z2829,(R Z3978 u79 79)⟩,⟨Z1188,(R u121 Z2102 121),Z3158,Z4117⟩⟩,⟨⟨(R u76 (R u66 Z181 66) 76),Z1507,Z2420,Z3517⟩,⟨(R u16 Z731 16),Z1775,Z2693,Z3866⟩,⟨(R u21 Z1046 21),(R u101 Z1941 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4017⟩,⟨Z1221,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211,Z4142⟩⟩,⟨⟨(R Z405 u80 80),Z1546,Z2547,Z3632⟩,⟨Z898,Z1825,Z2764,Z3914⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),(R u57 Z2927 57),Z4040⟩,⟨Z1296,(R Z2299 u173 173),(R u112 Z3296 112),Z4158⟩⟩,⟨⟨(R u76 (R u66 Z500 66) 76),(R u32 Z1608 32),Z2610,Z3668⟩,⟨Z942,(R u37 Z1876 37),Z2796,Z3957⟩,⟨(R u21 Z1130 21),Z2050,(R (R Z3103 u108 108) u123 123),Z4095⟩,⟨(R u91 Z1381 91),(R u112 Z2356 112),Z3328,(R u91 Z1381 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u91 Z1392 91) u123 123),Z2365,Z3359⟩,⟨(R u66 Z505 66),(R u37 (R u1 Z1666 1) 37),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3745⟩,⟨(R u91 Z967 91),(R u37 Z1885 37),Z2803,(R Z3963 u79 79)⟩,⟨(R u21 Z1144 21),Z2056,(R u57 Z3112 57),Z4104⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1462 21),Z2400,Z3489⟩,⟨(R u16 Z684 16),(R u66 Z1754 66),Z2682,Z3814⟩,⟨Z1021,(R u37 Z1913 37),Z2840,Z3989⟩,⟨Z1194,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4122⟩⟩,⟨⟨(R u76 Z187 76),(R u32 Z1515 32),(R u112 (R Z2482 u108 108) 112),Z3525⟩,⟨(R u32 (R u16 Z780 16) 32),Z1791,Z2699,(R Z3897 u79 79)⟩,⟨(R u21 Z1053 21),(R u37 Z1961 37),Z2903,Z4026⟩,⟨(R Z1232 u96 96),(R (R Z2217 u108 108) u123 123),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4147⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1556 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3641⟩,⟨Z920,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2770,Z3941⟩,⟨(R u21 Z1085 21),Z2017,(R u121 Z2941 121),Z4046⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2329,(R u112 Z3307 112),Z4163⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z63 65) 66),(R u91 Z1424 91),(R u112 Z2369 112),Z3418⟩,⟨(R (R Z533 u12 12) u27 27),Z1712,(R Z2642 u123 123),Z3752⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 Z1892 101),Z2812,(R Z3970 u79 79)⟩,⟨(R u85 Z1158 85),(R u57 Z2067 57),Z3129,Z4109⟩⟩,⟨⟨Z141,(R u85 Z1487 85),(R Z2404 u48 48),Z3496⟩,⟨(R Z719 u80 80),(R u66 Z1758 66),Z2686,Z3820⟩,⟨Z1034,(R u101 Z1934 101),Z2855,Z4001⟩,⟨(R u32 Z1199 32),(R (R Z2164 u108 108) u122 122),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4127⟩⟩,⟨⟨(R u66 Z291 66),Z1525,(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3599⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,(R u37 (R u21 Z2719 21) 37),Z3904⟩,⟨(R u85 Z1062 85),(R u37 Z1972 37),Z2909,Z4030⟩,⟨(R u57 Z1254 57),(R Z2222 u123 123),(R Z3258 u123 123),Z4151⟩⟩,⟨⟨Z478,(R u32 Z1563 32),(R Z2588 u122 122),Z3647⟩,⟨Z924,(R Z1866 u108 108),Z2778,Z3949⟩,⟨(R u85 Z1104 85),(R Z2033 u48 48),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4079⟩,⟨(R Z1339 u122 122),Z2346,Z3319,Z4167⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R u76 Z1434 76),Z2374,Z3425⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z1729,Z2674,Z3756⟩,⟨Z1001,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2823,(R Z3975 u79 79)⟩,⟨(R u85 Z1170 85),(R u57 Z2080 57),(R u121 Z3143 121),Z4113⟩⟩,⟨⟨(R (R Z163 u2 2) u12 12),(R u32 Z1501 32),(R u112 Z2413 112),Z3503⟩,⟨(R u16 Z725 16),Z1772,Z2690,Z3825⟩,⟨Z1040,(R u101 Z1938 101),Z2863,Z4009⟩,⟨Z1215,(R (R Z2169 u108 108) u122 122),(R Z3207 u122 122),Z4131⟩⟩,⟨⟨(R u16 Z371 16),Z1543,Z2511,Z3611⟩,⟨Z883,Z1818,(R u101 (R u85 Z2745 85) 101),Z3910⟩,⟨(R u85 Z1073 85),(R u101 Z1986 101),(R u57 Z2924 57),Z4036⟩,⟨Z1288,(R u37 Z2285 37),(R Z3263 u123 123),Z4155⟩⟩,⟨⟨(R u76 Z497 76),(R u91 Z1592 91),(R Z2593 u122 122),Z3663⟩,⟨(R u66 Z928 66),(R u37 Z1873 37),Z2793,Z3954⟩,⟨(R u85 Z1111 85),(R u112 Z2045 112),(R (R Z3100 u122 122) u123 123),Z4089⟩,⟨(R u91 Z1372 91),(R Z2350 u48 48),Z3325,(R u91 Z1372 91)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R u21 Z1449 21),Z2394,Z3471⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z1750,Z2678,Z3774⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2830,(R Z3979 u79 79)⟩,⟨Z1189,(R (R Z2112 u73 73) u97 97),Z3166,Z4118⟩⟩,⟨⟨(R u76 (R u66 Z182 66) 76),Z1510,Z2425,Z3519⟩,⟨(R u16 Z733 16),Z1782,Z2695,Z3868⟩,⟨(R u21 Z1048 21),Z1957,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4020⟩,⟨Z1224,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3225,Z4143⟩⟩,⟨⟨(R u1 Z408 1),(R Z1547 u96 96),Z2548,Z3633⟩,⟨Z901,Z1831,Z2765,Z3915⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),(R u57 Z2928 57),Z4042⟩,⟨Z1305,(R u101 Z2304 101),(R u112 Z3298 112),Z4159⟩⟩,⟨⟨(R u76 Z501 76),(R u32 (R u16 Z1609 16) 32),Z2613,Z3670⟩,⟨Z943,(R u37 Z1878 37),Z2797,Z3958⟩,⟨(R u21 Z1131 21),(R u112 Z2051 112),(R (R Z3104 u108 108) u122 122),Z4097⟩,⟨(R u91 Z1384 91),(R u112 Z2358 112),Z3351,(R u91 Z1384 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
