import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2730338 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 15436636262) (lf 548869) (lf 548869)) (lf 7315365933) (lf 679955) (lf 141304359002337)) (node (lf 11745239183) (lf 12148056213) (lf 69825498701911) (lf 3227955)) (node (lf 153933775536136) (lf 8523341883) (lf 61029808136231) (lf 3178861)) (node (lf 1351717) (lf 663561) (lf 140753462198448) (lf 12215148598))) (node (node (node (lf 2483101701) (lf 138552827412566) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 1540278906820018198) (lf 3326211)) (node (lf 5570224147) (lf 16711606441) (lf 140202699612375) (lf 3375425)) (node (lf 121506572230797) (lf 175926021685296) (lf 991333) (lf 3449251)) (node (lf 125905692565637) (lf 7315529805) (lf 137454121795762) (lf 16644333688))) (node (node (node (lf 4765048839) (lf 15772467302) (lf 4765048839) (lf 4765048839)) (lf 3288702993) (lf 16644833497) (lf 3522841)) (node (lf 3556941829) (lf 12819325083) (lf 123710025179345) (lf 3293515)) (node (lf 14966546583) (lf 6778626117) (lf 16980484325) (lf 3539327)) (node (lf 100617059360903) (lf 6376005711) (lf 16846119099) (lf 138549740404776))) (node (node (lf 73733) (lf 12282405043) (lf 123709890977949) (lf 3326247)) (node (lf 12282159251) (lf 68723570810925) (lf 1876069) (lf 3391835)) (node (lf 6509830161) (lf 56630687883271) (lf 16040911055) (lf 98966515908636)) (node (lf 483373) (lf 53331750412305) (lf 1153060608667254972) (lf 117659958689846)))) (node (node (node (node (lf 1106053) (lf 16643981379) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 14698569875) (lf 17249050873)) (node (lf 114909770817679) (lf 34638307680279) (lf 12913153249393756520526) (lf 3506485)) (node (lf 1270064576834265106) (lf 69823216705591) (lf 131407143297191) (lf 3211631)) (node (lf 29140078338053) (lf 12175328519692063703106) (lf 140753327751344) (lf 14362001443))) (node (node (node (lf 4630814725) (lf 15033262176) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 122610110881991) (lf 3482023)) (node (lf 12013723795) (lf 16644473000) (lf 14967038159) (lf 3522881)) (node (lf 121508719730829) (lf 175925887369248) (lf 893035) (lf 3219847)) (node (lf 1368103) (lf 12249124497688531337228) (lf 17181909208) (lf 17046986878))) (node (node (node (lf 11208351879) (lf 16643981419) (lf 11208351879) (lf 11208351879)) (lf 11879702673) (lf 6107586587) (lf 3293467)) (node (lf 3556941829) (lf 9224227824150620029082) (lf 141302345474257) (lf 3375445)) (node (lf 999887088542466190) (lf 6778626117) (lf 16980484269) (lf 9664225296)) (node (lf 6715398561535624495238) (lf 14027448519) (lf 1711436586065690684) (lf 13087703092))) (node (node (lf 92918464454791) (lf 12282388627) (lf 139103322218653) (lf 3506473)) (node (lf 14429642887) (lf 139100906021045) (lf 130307497681061) (lf 3342687)) (node (lf 15100813469) (lf 127007486173319) (lf 16040714415) (lf 123155772080156)) (node (lf 1417379) (lf 12396644407632502292496) (lf 1720444884832075838) (lf 12214689846)))) (node (node (node (node (lf 1204359) (lf 17046683715) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 22817685524) (lf 1157564759124410592)) (node (lf 7674638247921714299016) (lf 1396149973036613654) (lf 140202833862875) (lf 3424567)) (node (lf 120407060603027) (lf 17114325179) (lf 130857387475110) (lf 3482023)) (node (lf 88255274414894044026257412) (lf 1925325) (lf 679987) (lf 15301640227))) (node (node (node (lf 11074117765) (lf 139653010145376) (lf 11074117765) (lf 11074117765)) (lf 11745419407) (lf 999917878962176198) (lf 3383707)) (node (lf 1220629) (lf 8254890043) (lf 53332689952801) (lf 3408201)) (node (lf 8117414157133615939724) (lf 680003) (lf 1941739) (lf 3441021)) (node (lf 30239724199943) (lf 14832738501) (lf 8389615675) (lf 13087604776))) (node (node (node (lf 13356032135) (lf 17046683755) (lf 13356032135) (lf 13356032135)) (lf 797232803100295312) (lf 16846135515) (lf 3522845)) (node (lf 3691175955) (lf 8389107771) (lf 9445746397716005191840) (lf 3490133)) (node (lf 999903581216882830) (lf 125357547602052) (lf 130307497500845) (lf 126453501706256)) (node (lf 22542605918217) (lf 14966972615) (lf 139105067049149) (lf 126455917625396))) (node (node (lf 42333143965709) (lf 33538661834773) (lf 1135030266232520860) (lf 3244331)) (node (lf 1543675913) (lf 139100905971869) (lf 1062975421309026468) (lf 3473761)) (node (lf 303139) (lf 5436399685) (lf 140203773255855) (lf 136349911810076)) (node (lf 1925295) (lf 15101206733) (lf 141304358985967) (lf 139650191573046)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 1761367) (lf 3227907)) (node (lf 1204243) (lf 105015642742935) (lf 15101321431) (lf 3440955)) (node (lf 10478020867438799962132) (lf 17114325167) (lf 6913040425) (lf 3252619)) (node (lf 125906229469349) (lf 1794243) (lf 2056371) (lf 1925155))) (node (node (node (lf 1105927) (lf 136354743648356) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 999917328870719638) (lf 3408153)) (node (lf 3556941843) (lf 12819341499) (lf 1585320401457250336) (lf 3162443)) (node (lf 14966595739) (lf 1728707) (lf 1941613) (lf 3383707)) (node (lf 127005338443943) (lf 15906480269) (lf 16980599003) (lf 126455112319016))) (node (node (node (lf 2751537159) (lf 139654889193596) (lf 2751537159) (lf 2751537159)) (lf 3557187603) (lf 14698569883) (lf 3162407)) (node (lf 5838921751) (lf 8389107765) (lf 6913040483) (lf 3424599)) (node (lf 6509830173) (lf 6912925767) (lf 69826438291535) (lf 139647641436176)) (node (lf 11342766245) (lf 16040714383) (lf 1153060609606910172) (lf 138550545711156))) (node (node (lf 112710479126669) (lf 1387141674136010772) (lf 1826911) (lf 3178801)) (node (lf 1261025489326342152) (lf 1135011022429913244) (lf 7449927751) (lf 3309923)) (node (lf 1351843) (lf 581641) (lf 16040960177) (lf 11275624488)) (node (lf 4094042157) (lf 1008921229322190992) (lf 1153061708313116862) (lf 15033983072))))) (node (node (node (node (node (lf 155655) (lf 876611) (lf 155655) (lf 155655)) (lf 7315234829) (lf 6107619411) (lf 17249067257)) (node (lf 13892722831) (lf 846776247694688404) (lf 69825498701903) (lf 3375413)) (node (lf 1269787) (lf 4228309039) (lf 13208364209366475784230) (lf 3244397)) (node (lf 29140078370853) (lf 1477224662940811272) (lf 130857723101360) (lf 548899))) (node (node (node (lf 4630585349) (lf 139652339056726) (lf 4630585349) (lf 4630585349)) (lf 4228243471) (lf 1540282755446259734) (lf 3350935)) (node (lf 10134659219) (lf 16711590057) (lf 14967070935) (lf 3408193)) (node (lf 121508719730843) (lf 175926021685280) (lf 8120999977) (lf 3506553)) (node (lf 125906229436549) (lf 5436448781) (lf 2039929) (lf 16912449571))) (node (node (node (lf 79187223900077411688054791) (lf 136354877866086) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288670225) (lf 1794139) (lf 3162395)) (node (lf 172037) (lf 16845889723) (lf 123710025179297) (lf 3342667)) (node (lf 12819062927) (lf 827461) (lf 15906676941) (lf 92368640737296)) (node (lf 127005875364007) (lf 7449747535) (lf 9372081034554964132026) (lf 139649252048936))) (node (node (lf 2751602697) (lf 12550840499) (lf 139103053766813) (lf 3408169)) (node (lf 14429642899) (lf 68723570810909) (lf 7315693637) (lf 3211615)) (node (lf 794657) (lf 98531217821735768159698950) (lf 16040911023) (lf 100066027552796)) (node (lf 483375) (lf 6510223437) (lf 2089087) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 16644595832) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 981902380672499858) (lf 141304224751841)) (node (lf 114908697043081) (lf 1396149973036711974) (lf 12913288357932669026382) (lf 3522869)) (node (lf 10537361555) (lf 69823216672815) (lf 130857387704518) (lf 3285391)) (node (lf 55528894341157) (lf 1695949) (lf 1007699) (lf 14362632278))) (node (node (node (lf 9463472261) (lf 15772418144) (lf 9463472261) (lf 9463472261)) (lf 11879702671) (lf 122610110881943) (lf 3514795)) (node (lf 12013756563) (lf 1531963) (lf 17114587351) (lf 3547567)) (node (lf 6936696433977169445004) (lf 1597507) (lf 909419) (lf 3375485)) (node (lf 30239724216359) (lf 14027432133) (lf 2056315) (lf 98967321215016))) (node (node (node (lf 13355835527) (lf 16644923512) (lf 13355835527) (lf 13355835527)) (lf 11879686313) (lf 12765696389844703002650) (lf 3391773)) (node (lf 99516339626131) (lf 1548349) (lf 123709622460577) (lf 3391829)) (node (lf 999903581619568790) (lf 6778560517) (lf 15906480301) (lf 117657408552976)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 208915598884924) (lf 117659824472116))) (node (node (lf 92918464454789) (lf 12550824083) (lf 139103053652125) (lf 3522857)) (node (lf 14429905047) (lf 139100906021021) (lf 129757741859012) (lf 3375457)) (node (lf 15100813457) (lf 127008023044231) (lf 140203773452495) (lf 125354795368476)) (node (lf 1532077) (lf 15101206735) (lf 1720444884831944766) (lf 15772074038)))) (node (node (node (node (lf 1335431) (lf 17047249022) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 186922480205844) (lf 3162371)) (node (lf 7674638256168252850316) (lf 12282388647) (lf 15101321435) (lf 3506487)) (node (lf 14698111123) (lf 12819292335) (lf 1071983720075411622) (lf 3359091)) (node (lf 99517413531813) (lf 1695939) (lf 1666398938913718322) (lf 15302156388))) (node (node (node (lf 13221601413) (lf 126459138850916) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 999917878962176150) (lf 3244301)) (node (lf 1946329107) (lf 4228341811) (lf 193520556818512) (lf 3424585)) (node (lf 8117414155484147122316) (lf 811075) (lf 1958123) (lf 3506557)) (node (lf 56628540203047) (lf 15906480325) (lf 8523833435) (lf 117659019165736))) (node (node (node (lf 7305658333200028598407) (lf 17047576702) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 14832853147) (lf 3178789)) (node (lf 5838659603) (lf 68723570860085) (lf 9445746397716005126304) (lf 3539285)) (node (lf 1318945) (lf 1630279) (lf 139104127393965) (lf 9664552976)) (node (lf 26940786663433) (lf 16040714439) (lf 141304224653533) (lf 12080472116))) (node (node (lf 9887797121270329483268) (lf 1387141674136125476) (lf 9298167940976811278492) (lf 3260715)) (node (lf 2214780937) (lf 139100905906333) (lf 129757741613220) (lf 3490145)) (node (lf 319523) (lf 581701) (lf 9372022478413690945710) (lf 138548935098396)) (node (lf 1053944579064430754) (lf 123709085556881) (lf 1153061709118554334) (lf 14362001475)))) (node (node (node (node (lf 873787397950718084) (lf 14362173526) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 52232641372183) (lf 3252619)) (node (lf 1543675923) (lf 855784546461073558) (lf 140202833862863) (lf 3178813)) (node (lf 10478020867438799912972) (lf 1144019321196298414) (lf 991335) (lf 3375481)) (node (lf 125905424130181) (lf 1053962173398220994) (lf 1859795) (lf 1335403))) (node (node (node (lf 1543577607) (lf 138553766936676) (lf 1543577607) (lf 1543577607)) (lf 3288719401) (lf 136904298930391) (lf 3424537)) (node (lf 1946329093) (lf 12685107355) (lf 1585320401457250336) (lf 3195211)) (node (lf 10805764239) (lf 1859779) (lf 68726792429645) (lf 3408255)) (node (lf 100616656707719) (lf 8707854109071898083468) (lf 16980598971) (lf 11275165736))) (node (node (lf 73735) (lf 3959873587) (lf 16846119067) (lf 3211559)) (node (lf 47832446984211) (lf 4094009373) (lf 106993846205060452603936802) (lf 3473751)) (node (lf 2214830097) (lf 5839052807) (lf 69826438291503) (lf 10469269532)) (node (lf 11879653543) (lf 8781650092566125265038) (lf 1153060609606910140) (lf 139650057355316))) (node (node (lf 95118293049477) (lf 12685058227) (lf 53332690034775) (lf 3211569)) (node (lf 153933775552532) (lf 1135011022027194524) (lf 7449927719) (lf 3342691)) (node (lf 1368227) (lf 663621) (lf 17248919761) (lf 12080021539)) (node (lf 3288702989) (lf 1728595) (lf 1148555359906676926) (lf 15301640259))))) (node (node (node (node (node (lf 548871) (lf 1925187) (lf 548871) (lf 548871)) (lf 11879686309) (lf 14698602707) (lf 141304358969569)) (node (lf 1187857) (lf 1499191) (lf 69825364451415) (lf 3391797)) (node (lf 1270046982634954770) (lf 8523341879) (lf 131407143526599) (lf 3309933)) (node (lf 29139809902597) (lf 745549) (lf 1153052362329948336) (lf 1335363))) (node (node (node (lf 2483200005) (lf 125359358771296) (lf 2483200005) (lf 2483200005)) (lf 7449600047) (lf 122610110882003) (lf 3416479)) (node (lf 10403094675) (lf 12215287976) (lf 17114587355) (lf 3440961)) (node (lf 121508719763613) (lf 1441185969645944864) (lf 827433) (lf 3539321)) (node (lf 6641602578041397330052) (lf 7315497029) (lf 3080313) (lf 16912769148))) (node (node (node (lf 10134560903) (lf 138553901154406) (lf 10134560903) (lf 10134560903)) (lf 11215841098488869093392) (lf 6376087635) (lf 3244315)) (node (lf 434197) (lf 12550824091) (lf 123709890961617) (lf 3391821)) (node (lf 14966546575) (lf 565253) (lf 15906676909) (lf 98965710602256)) (node (lf 127005338427527) (lf 7449731143) (lf 2072701) (lf 100067638165556))) (node (node (lf 139273) (lf 12148170899) (lf 139103322218701) (lf 3424553)) (node (lf 118209782145171) (lf 95509714816837451367415836) (lf 7315693605) (lf 3293535)) (node (lf 6509830161) (lf 127008023109831) (lf 17114718415) (lf 10469531676)) (node (lf 10994736881380318609442) (lf 53331750395921) (lf 69827243532351) (lf 125356540198966)))) (node (node (node (node (lf 1335429) (lf 16912449603) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 5570600981) (lf 17249050849)) (node (lf 114910844559501) (lf 1396149973036711958) (lf 12913288357382577635406) (lf 3359031)) (node (lf 12550643867) (lf 12819325111) (lf 130857387704486) (lf 3309935)) (node (lf 55528894275589) (lf 1679555) (lf 1007667) (lf 15033172003))) (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 119311441649815) (lf 3547567)) (node (lf 14161240211) (lf 4228358203) (lf 17114587343) (lf 3211591)) (node (lf 8117288054694580748428) (lf 565315) (lf 876643) (lf 3391869)) (node (lf 30239321546759) (lf 14832771277) (lf 8523849851) (lf 100066832859176))) (node (node (node (lf 11208417415) (lf 16912449643) (lf 11208417415) (lf 11208417415)) (lf 11879686289) (lf 14967087323) (lf 3440925)) (node (lf 99516339626117) (lf 4094124085) (lf 9445746397716005191888) (lf 3424597)) (node (lf 999903581619568782) (lf 125907840311429) (lf 139104127590605) (lf 123154966773776)) (node (lf 8486322024707295297670) (lf 16040730831) (lf 1711436586065690684) (lf 123157382692916))) (node (node (lf 92368171745412) (lf 6863008549520194945170) (lf 1135030266232520908) (lf 3162411)) (node (lf 118209782145159) (lf 103915996946589) (lf 129757741858980) (lf 3408225)) (node (lf 123705863938193) (lf 963883583311200390) (lf 140203773452463) (lf 126454307012636)) (node (lf 1925293) (lf 123709085573265) (lf 1720444884026638398) (lf 136351656640566)))) (node (node (node (node (lf 1597575) (lf 123159664394326) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 186922480205844) (lf 3187075)) (node (lf 7674638256168252850312) (lf 12819292327) (lf 123710025162959) (lf 3522871)) (node (lf 981886983818403986) (lf 140200551833775) (lf 8121016421) (lf 3391859)) (node (lf 125905692598437) (lf 1794255) (lf 2056419) (lf 15435874339))) (node (node (node (lf 13221666949) (lf 15301697636) (lf 13221666949) (lf 13221666949)) (lf 16040583343) (lf 972895731106496662) (lf 3277079)) (node (lf 3556941843) (lf 4228341787) (lf 1585320401457250336) (lf 3457353)) (node (lf 8117414157133615890572) (lf 1614019) (lf 1925347) (lf 3539325)) (node (lf 56628540137479) (lf 13758931085) (lf 8523833403) (lf 123156577386536))) (node (node (node (lf 1122313) (lf 138555109113976) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 14967070931) (lf 3227941)) (node (lf 3691175943) (lf 4094074925) (lf 9445746397715736690848) (lf 3359063)) (node (lf 2214830097) (lf 5839118407) (lf 9298226494919463764140) (lf 136349106503696)) (node (lf 3288670247) (lf 13893165199) (lf 141304224522429) (lf 15772057652))) (node (node (lf 86321394720901) (lf 1387141674136125460) (lf 1135028616763637916) (lf 3309867)) (node (lf 2214764553) (lf 851282596235411612) (lf 1892455) (lf 3514795)) (node (lf 417827) (lf 4765294601) (lf 17248936173) (lf 139648446742556)) (node (lf 1417261) (lf 14027432081) (lf 1153061709118554302) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 15772336214) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 1540282755446358086) (lf 3260675)) (node (lf 1812111379) (lf 12282405033) (lf 15101321423) (lf 3277117)) (node (lf 121506840682651) (lf 4228358177) (lf 8121016361) (lf 3408249)) (node (lf 99517413499013) (lf 1679437) (lf 1859763) (lf 1925283))) (node (node (node (lf 2617319431) (lf 139653278580836) (lf 2617319431) (lf 2617319431)) (lf 3288719377) (lf 15034163414) (lf 3473689)) (node (lf 3557007381) (lf 16845873339) (lf 193520556703776) (lf 3244363)) (node (lf 12819112087) (lf 1613893) (lf 68726792429613) (lf 3441023)) (node (lf 127005875314855) (lf 1695823) (lf 17114816731) (lf 15771959336))) (node (node (lf 1140924421) (lf 3691405331) (lf 9224371956933029675162) (lf 3227943)) (node (lf 47832446984199) (lf 8389107757) (lf 15504023779) (lf 3490135)) (node (lf 6509830173) (lf 6912794631) (lf 13503516619794991923246) (lf 10940022812)) (node (lf 11342749833) (lf 1712209) (lf 1153060609606779068) (lf 12214362166))) (node (node (lf 918828892453707908) (lf 12148170917) (lf 69825498701915) (lf 3244337)) (node (lf 153933104447496) (lf 1564735) (lf 6912794663) (lf 3359079)) (node (lf 1466531) (lf 5436383241) (lf 17248919729) (lf 12080930868)) (node (lf 7315267629) (lf 712787) (lf 141304359002361) (lf 15302418532))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12685025453) (lf 14430134419) (lf 17249067233)) (node (lf 44533509398537) (lf 34638307680295) (lf 69825364418639) (lf 3424565)) (node (lf 1270064574820999186) (lf 8523341871) (lf 127008828350631) (lf 3342701)) (node (lf 55528894308389) (lf 647235) (lf 140753461969072) (lf 1597603))) (node (node (node (lf 4630683653) (lf 126458870415456) (lf 4630683653) (lf 4630683653)) (lf 11879702695) (lf 119311441748167) (lf 3449251)) (node (lf 10403111059) (lf 16644489384) (lf 140202699579599) (lf 3506497)) (node (lf 121506572181645) (lf 175926021586976) (lf 991273) (lf 3187075)) (node (lf 8412490009117514285188) (lf 7315496973) (lf 17249018073) (lf 17046683683))) (node (node (node (lf 13355786375) (lf 139653412798566) (lf 13355786375) (lf 13355786375)) (lf 11879702697) (lf 6376087579) (lf 3277083)) (node (lf 3557007381) (lf 16845856923) (lf 123709890961569) (lf 3178833)) (node (lf 12819030159) (lf 6778560517) (lf 16980484301) (lf 100065222246416)) (node (lf 127005875298439) (lf 7449862223) (lf 208915598884972) (lf 12080144436))) (node (node (lf 335881) (lf 12550856883) (lf 123709890863261) (lf 3457321)) (node (lf 12282159239) (lf 103916399665309) (lf 6778560549) (lf 3318163)) (node (lf 10805813393) (lf 118211393151111) (lf 17114718383) (lf 117658213859356)) (node (lf 1433773) (lf 6510223377) (lf 1720444884832075870) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 22817685572) (lf 17249018081)) (node (lf 7674566190327676371080) (lf 1396146124410372118) (lf 123710025195735) (lf 3408183)) (node (lf 14698127515) (lf 140200551866551) (lf 127008761233574) (lf 3342703)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 811059) (lf 15033720928))) (node (node (node (lf 13221568645) (lf 138553498501216) (lf 13221568645) (lf 13221568645)) (lf 12819226791) (lf 122609976533143) (lf 3358983)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 1843297) (lf 3375433)) (node (lf 8117414157133615939732) (lf 581699) (lf 1007723) (lf 3416479)) (node (lf 56628540153895) (lf 15906513101) (lf 8389615707) (lf 11274838056))) (node (node (node (lf 13355901063) (lf 16913358972) (lf 13355901063) (lf 13355901063)) (lf 11879653521) (lf 14832853203) (lf 3490077)) (node (lf 1237015) (lf 4094124061) (lf 8302034753247350751392) (lf 3473749)) (node (lf 999903581619536014) (lf 112163408068740) (lf 139104127590573) (lf 125353990062096)) (node (lf 1384489) (lf 14027448463) (lf 208915598770236) (lf 125356405981236))) (node (node (lf 1155085) (lf 1482805) (lf 1008927827197264028) (lf 3195179)) (node (lf 2214780949) (lf 139100905971885) (lf 125909249589412) (lf 3440993)) (node (lf 1335331) (lf 1035941177349128326) (lf 131407143362735) (lf 10469859356)) (node (lf 1532079) (lf 14027448465) (lf 14093884496544365527102) (lf 138550679928886)))) (node (node (node (node (lf 1335443) (lf 125358687682646) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 22817570836) (lf 3195139)) (node (lf 7674638256168252833928) (lf 12282290327) (lf 140202833862871) (lf 3359035)) (node (lf 1286173) (lf 17114325175) (lf 843877) (lf 3506547)) (node (lf 99517145063557) (lf 1925327) (lf 2056403) (lf 15436374118))) (node (node (node (lf 13221798021) (lf 15772450916) (lf 13221798021) (lf 13221798021)) (lf 8781505959783715618958) (lf 999917878962077846) (lf 3375385)) (node (lf 172051) (lf 94905178124558541550665754) (lf 193520556818464) (lf 3539273)) (node (lf 10805797015) (lf 1630403) (lf 2056427) (lf 3359103)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 17114833147) (lf 125355600674856))) (node (node (node (lf 1140924423) (lf 139654620758136) (lf 1140924423) (lf 1140924423)) (lf 3959857203) (lf 14967070875) (lf 3309861)) (node (lf 5838659591) (lf 4094074909) (lf 9445746396616225063072) (lf 3408215)) (node (lf 270365) (lf 6912860231) (lf 1957999) (lf 138548129792016)) (node (lf 10920688686960707141640) (lf 16040845519) (lf 139104127525053) (lf 136351522422836))) (node (node (lf 95118293082253) (lf 1387137825643986964) (lf 1135030266232406172) (lf 3326251)) (node (lf 1261025489326342152) (lf 1135011022429913260) (lf 6913024039) (lf 3539297)) (node (lf 811043) (lf 5436399625) (lf 16040960209) (lf 11274616867)) (node (lf 3288703013) (lf 15101206673) (lf 1153061709118423230) (lf 15033172035)))) (node (node (node (node (lf 1409359877) (lf 136353804124246) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 1540282755446358038) (lf 3293443)) (node (lf 1812127763) (lf 16711606453) (lf 17114603743) (lf 3350935)) (node (lf 121506572230805) (lf 1441185969645944864) (lf 843817) (lf 3424633)) (node (lf 125906229502117) (lf 5436448837) (lf 1728691) (lf 16643981347))) (node (node (node (lf 4764803079) (lf 15435915366) (lf 4764803079) (lf 4764803079)) (lf 3288703017) (lf 16644776150) (lf 3490073)) (node (lf 237589) (lf 12819325107) (lf 123710025212121) (lf 3260747)) (node (lf 12819062935) (lf 630853) (lf 13429720636300764741676) (lf 3506559)) (node (lf 127004935774343) (lf 5436465223) (lf 17114816699) (lf 136350717116456))) (node (node (lf 2751537157) (lf 92484965266054652776169490) (lf 139103322218715) (lf 3309863)) (node (lf 10256777044238822162438) (lf 8389107741) (lf 8634112179769926238370) (lf 3539287)) (node (lf 270353) (lf 56630687948871) (lf 17114718439) (lf 92369446043676)) (node (lf 792726454291169416) (lf 6510223439) (lf 1139548160517701820) (lf 13087719478))) (node (node (lf 9731956871) (lf 12685058213) (lf 53332690001999) (lf 3309873)) (node (lf 153933775552520) (lf 4228341815) (lf 61029808365639) (lf 3457383)) (node (lf 1859747) (lf 565257) (lf 140753462198480) (lf 12214255651)) (node (lf 4094009381) (lf 745555) (lf 17249067261) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bba42dc3590839 0x12dc42ec63b0e42 0x21862d685ea90bf 0x4aa431c3fd083d) (w 0x103a432c20b041a 0x17aa433c5c70b16 0x13c1ed48698b16 0x8a4116849d029e)) (q (w 0x21b6062827490d7 0x1ce436a486f84aa 0x21ce39c868c90e3 0x3ec14688758c6e) (w 0x1cb243bc0c504aa 0x21ee37688798e5e 0x4ca43ec4b70b8e 0x1a43fc3b50762))) (q (q (w 0x1432440c05900be 0x36407d48838b3a 0x221e2cb85f2910b 0xa32444c8710c6d) (w 0x1cf434985eb0b1a 0x1b6436e86270c56 0x22362c8841e9117 0x1042447c5b70bb1)) (q (w 0x1ce439b489187fa 0x3da44ac72b1127 0x9d207bc157017e 0xa540e64897817a) (w 0x17f44474899845e 0x1f5c3ec87db111f 0x1f642a087ce9137 0x192e397864a913b)))) (q (q (q (w 0x169439b87390e35 0x1b5439c86c8913f 0x1a1c390864c9143 0x229639786a29147) (w 0x1772453c7290d75 0x1ce437548a98b6e 0x12ec456c7371157 0x22c64508412915f)) (q (w 0x1c4e31887130b25 0x16a2459c31903e5 0x1c8434348b58bfa 0x22e639786ca916f) (w 0x150427548bb8dda 0x22ae45586d4917b 0x1bd437948bf883a 0x230e45286849183))) (q (q (w 0x1c8436648c5863e 0x46c20a864d118f 0x232624c84328c9b 0x176a465c72f0dd9) (w 0x20dc0f948cd8b6e 0x233e0bc81930332 0x1a82468c3050bd5 0x180445448d38e72)) (q (w 0x235e28a882491ab 0x9da46cc8730d41 0x15042f048db84aa 0x193e315864e91bb) (w 0x1bcc2d2862b0e45 0x19d437386c091bf 0x19da470c1e50712 0x1c7233bc1e50c46))))) (q (q (q (q (w 0x238e2d286850e5e 0xbc42ee48e591b6 0x23a617e832691cf 0x1a12475c20503e5) (w 0x202c00d48ed8e5e 0x151c2f0480b8f42 0x1bd434448ef88d6 0x9dc479c6d111e3)) (q (w 0x12f247ac2550826 0xc3c0f948f79176 0x23e64348412861f 0x105a469c8d30e6d) (w 0x1bd436848f791ee 0x23f6479841291f7 0x1a9447fc7210e3d 0x104c45c871c9203))) (q (q (w 0x24161fe89038b4a 0x17aa37ec7390df9 0x15042bf49078b66 0x242e231839a9213) (w 0x792486c5910825 0x11a447346758cea 0x24460878148921f 0x446204811108b9)) (q (w 0x244e2a4824b0b11 0xa3a46cc8d90645 0x1cc248ac6310d1a 0x1c8439848b7916e) (w 0x24663018822922f 0x246248dc323060a 0x1caa48cc5cb0b5a 0xc142e5828b10e6)))) (q (q (q (w 0xc14145491d8b5a 0xc1446c828a923f 0x248e452872c9243 0x1cbc33149258646) (w 0x1c8435246638d0a 0x17042d046658cca 0x24a62c88274924f 0x1c22495c6090b51)) (q (w 0x24b62ae8389114e 0x1b62497c6030b51 0x24ce39e89318e42 0x1bbc359c7210d65) (w 0x24de0ed8586926b 0x1a4249cc5b70be5 0x24f639e893b8e42 0x186249fc5eb0516))) (q (q (w 0x1c33889418e32 0xba417781f29287 0x1c4a086bc928b 0xb1c2e149418712) (w 0x251e13285a1015e 0x12f443dc87b0b95 0x252e240841c9293 0x2536365872f0d61)) (q (w 0x253e087846308b9 0x13b24a8c305064d 0x95414549538a9a 0xbac17981f292ab) (w 0x242e235890a92af 0xc6a4acc8ad0bd5 0x256e0a781490582 0x2ba310c6230c41)))))) (q (q (q (q (q (w 0x1644145462384ca 0x169c219495d881e 0x258613385a092bf 0x189c39e855d0bd1) (w 0x24fc14584830d22 0x1cfc46084b292c7 0x103c19e84ea92cb 0x25a637684b692cf)) (q (w 0x1a4c4b5c6f50db9 0x172c18e886092db 0x1bac395873d096e 0x1b5436c86310c4e) (w 0x1b662d683fd083a 0x171a04ec09d0209 0xc144aa41058b5a 0x25c62dc85a092df))) (q (q (w 0x7ca4b9c0c70821 0x16e42dd839b0aa6 0x242c4ab85e10bba 0x25de21e85a892eb) (w 0x161a4bcc5390b01 0x232c342497b87ba 0x22fc25b48cb897a 0x25f616c886e917f)) (q (w 0x25fe368862b0d12 0x10724c0c2d904e9 0x10a421e498387fa 0x261e25789858b52) (w 0xc8a4c4c9250b95 0x262e13a88c39186 0x16041e4854b0735 0x10f24c6c3370b0e)))) (q (q (q (w 0x76c4c6498f8832 0x16fc11781c903e6 0x17cc2fc85370b7a 0x1424028817b130e) (w 0x21ee43d84b6930f 0x12bc14a89850bf1 0x161c104857e930b 0x264645584b68413)) (q (w 0x26162848985130d 0x16a24c3c4290be5 0x15524c9c5f90852 0x7ca4cac57f0412) (w 0xf441b64997931a 0x89c0ed81c89333 0x26764cc85f89337 0x17224cfc5bf03e5))) (q (q (w 0x89c2c349a19246 0x26964b6828e9347 0x269e06c82550846 0x26a61b683c90b0d) (w 0x26ae3a481670ec9 0x404320c62d0c81 0x26be2518432935b 0x105a4d8c0cf01fd)) (q (w 0xd0c20749b38686 0x26de05f8760936b 0x1bb44dcc3dd0979 0x171c39686250b0e) (w 0x1f6c4bc85ad02c6 0x25e628482a303b6 0x105c4ddc8c70e61 0x13bc29c833d0b8e))))) (q (q (q (q (w 0x162c20849bd89da 0x1cc436889bf8b96 0x1a1c34486270c56 0x31416c886f0d0f) (w 0x23ec4d946d192f2 0x172c3f287331383 0x1fc42d682d9137a 0x6f428381d90da2)) (q (w 0x1f92368c979018a 0x186400349799366 0x26f441e49c38c36 0x9e42c68181030e) (w 0x271616c868704ea 0x164431386cd0821 0x1a1c2e582750e62 0x105c4a68382938f))) (q (q (w 0x272631c8100929b 0x1f0a4e5c62502a6 0x26143688507138a 0x17040f949c5818a) (w 0x16041d785450736 0x217c08049cd8b0e 0x31416c89c690bf 0x27164e285ad138f)) (q (w 0x189c39884e50b8d 0x1edc1a184170d9a 0x2ba4e7c181137a 0x7bc4e8c5c308b6) (w 0x68c0e485a10036 0x1eac14f827d0502 0x6a4e9c17b0f7a 0xa040d185a113a2)))) (q (q (q (w 0x27460f881ef04fa 0x17140bd81c9054a 0x8e433381d693ab 0x40431e89cd0c52) (w 0xa7c2d087d502c6 0x19c4ea81c30526 0x109c216836513a6 0xcdc4de85a9087a)) (q (w 0x1440d4817b095e 0x1b442e285070a12 0x18a62d689c5130a 0x1eac31ec5250f9d) (w 0x15524e6c29f0ccf 0x89c2c08587075e 0x7240f381f113a7 0x1440bd8629139a))) (q (q (w 0x261436885c50a12 0xf744a64629938a 0x27442778587067a 0x14940e4883d044e) (w 0x10f4213842d053e 0x1f0c3ed80670b52 0x12bc1a983370c52 0x141c284805102f6)) (q (w 0x27144c286d10b8a 0x27360b181008c53 0x27663e189d780ce 0x18e44ec85ad1379) (w 0xcf420b86cb0c4a 0x18e44e649bd89de 0x79c4e949db80ce 0x20dc4e9c29f0392))))))) (q (q (q (q (q (q (w 0x273a4eec17b0f9e 0x18e44ed89d90b5a 0xd0c20b86cb0c4a 0x18a40c089bd13ba) (w 0x1714283850900a2 0x18a64e289850da2 0x5ec3de89d30f55 0x17144ee85250b8a)) (q (w 0xe3c0f585c2937b 0xd3c2d087d5034a 0x275401b8293053e 0x171c29c84ed09d6) (w 0x273e2e2817b0b5a 0x14e44e9c33d10cd 0x7244e884ed09de 0x1cb44e787db053e))) (q (q (w 0x273e2e2817b0d96 0x13bc19e897b0705 0xcdc0e489d5044e 0x2756028817b06a6) (w 0x59c4ecc10d0295 0xf9c104874503e6 0x1d840b184bd07ba 0x70c14f82950faa)) (q (w 0x2fc0bd806713aa 0x189437686b10c52 0x109c214842d139e 0x26f425785a9087a) (w 0x141c4c286d1138a 0x276e19b80510a12 0x275418280f10521 0x1eac3e1829f0f5a)))) (q (q (q (w 0x189434786b113b6 0x10f4213842d139e 0x6a425783370b52 0x27144de86290a0e) (w 0x14428489850da2 0x1ac624086d88c53 0x1b462e3858d051d 0x189c34686cd12b9)) (q (w 0x1b6639587310c62 0x68c4aec3ab069d 0x171c29c84ed0b06 0x1b6619e86d9130b) (w 0x274434680cf0521 0xe6c39584050c62 0x13bc29c85430b8e 0x171418286d909d6))) (q (q (w 0x1b660f885ad0bc6 0x18944e886391361 0x171c1cd872d080a 0x13ac27785390a86) (w 0x7c42d685e30b8a 0x11e41fd84329363 0x3fc25b840f019e 0x189c31c86ed0d9a)) (q (w 0x26f639687310c4a 0x19c4d8833d130a 0x72415286d90f5a 0x58c2d681a902f6) (w 0x257601b895c8db3 0x249a4c2c4ed0b06 0x7cc1cd89b1880a 0x271629885450a86))))) (q (q (q (q (w 0x27144c2c98509d5 0x5ec36c81c30526 0x81401b81a48db3 0x72427684eb053e) (w 0x5ec36c82270afa 0xd0c3e746d98b4e 0x27464e38666939f 0xb7416886770e1d)) (q (w 0xc14490896392c6 0x16b43bb87bb0f5a 0x172c18289629243 0x26f43c888350fca) (w 0x16b449080670a4a 0x14e42c1492182c6 0x12f42e3896387ba 0x189c3768731137b))) (q (q (w 0x1b3636586cd0c4a 0x1b3420785911241 0x3ea490c5ad02c6 0x18c42198637019e) (w 0xa2c49f868d08f2 0x16442068979060a 0x1cac4de440d87f6 0x1ca430b49798dd6)) (q (w 0x14ac2ae80070e12 0x17a40ba80d50906 0x26f6145829111a2 0x26f24eac3430fc9) (w 0x1a3439b89d5060a 0x2dc06189790c62 0x2484196840d0822 0x72410b82270d9a)))) (q (q (q (w 0xcdc36c89d1053e 0x1440d4817b09ea 0xd942d685070a12 0x103631485a702c6) (w 0x103c19e84ef139d 0x18c4346828b0b22 0x1f143668979060a 0x6f415181d903b6)) (q (w 0x14240d489c7081a 0x10360b185ad0a0e 0xc9a36cc3a50b8d 0x248635089790472) (w 0x1eda4bcc37b0979 0x27464ea81bd0686 0x16824edc0b1082d 0x18b433549dd8586))) (q (q (w 0x277e31686948cd7 0x24d625e89350705 0x236a4f0c1b903e5 0x18b434549e3818a) (w 0x250e4a181e48d17 0x7224f2c5390b8d 0x16842e181ef053e 0xd3c2038265071e)) (q (w 0x13ac27680370036 0x180c028817b066e 0xdc0cc834f0722 0x170e19b84eb09da) (w 0x3fc05880cf015d 0xe6c0b1845b0202 0x180c3e180670a86 0x171c39686250c72)))))) (q (q (q (q (q (w 0x101c13285a10b56 0x5ec19b81a30036 0x279e29c853100a2 0x1d6449ac3e71269) (w 0x1f0c048816300ce 0x8c411386030af6 0xbc019829f0392 0x13bc19e83b3069e)) (q (w 0xcdc2e182a313ce 0x1714028817b06a6 0x1a1e34382748b87 0x271c16c80c50b1a) (w 0x1f6a4f3c7ab138f 0x170c4e389e98c06 0x18a41b28507081a 0x27ae33881e48b87))) (q (q (w 0x189431c83810201 0xd0c20b88f70d96 0x27be4dd841093db 0x162c2e349f18b8e) (w 0x54c08049f38822 0x1af635e838893eb 0x27de17682e703e5 0x1cb4207858b0b95)) (q (w 0x1f0a4fcc6250d96 0x27f641e89fb8a4a 0x10344f482a30c06 0x103631485c3138e) (w 0x1f641a180c511ed 0x182442c45c39076 0x261c2d449ff8c06 0x25ec2e149878b6e)))) (q (q (q (w 0xa8c0ed898702c6 0x264c14a822f0392 0x25822e1c05102f6 0x76c0f981c90b76) (w 0x5ec2c38209044e 0x1f6c15189fa92f7 0x28061a188f7018a 0x58c50083dd12f5)) (q (w 0x214c41e85a9084e 0x1444ff85c310b2 0x239c2cc82828b87 0x43c22e4a0185e2) (w 0x1f02501c5bd094a 0x19c3ec8a058546 0x281e07d80ff018a 0x170e28385090b85))) (q (q (w 0xe6c0f9855109d9 0x7242de85bf03b2 0x10a411782950be6 0x5ec19b85a91326) (w 0x213c42c89ff00a2 0x15461b285070a12 0x18e2504c54109d9 0x13aa505c6850e5e)) (q (w 0x28244bd854112ba 0x16a44c3842710a6 0xcdc2e1855113fe 0x1546283850900a2) (w 0x1b2c2e1c90d04ed 0x31413b46858d0a 0xdf423c88f892bb 0xf742c385a70866))))) (q (q (q (q (w 0x265a47cc59f097a 0x168429b85b90b76 0x23e430485a9084e 0x1cf408083270472) (w 0x18dc35086c90dd6 0x1a4406786310c4e 0x95448f88770d1a 0x23e60b180c5060a)) (q (w 0xf7447b854113a1 0x109c0ed897b0b02 0x23e43f586090b52 0x6a40bd80c502c6) (w 0x6f40dc81cf00a2 0x1424283840d0aa2 0x15044e788f691f3 0x1d842c083dd017e))) (q (q (w 0x25d421381db12f6 0x1f5430481630b52 0x1440bd833711f2 0x6e41b285070a12) (w 0x1c4435a48f98546 0x25d606289b68d6b 0x23424c3c0ab04d9 0x1a3439b891f0b1a)) (q (w 0x12ec3758631132f 0x1a9419349b782c6 0x283608682c893a3 0x283e03380650e85) (w 0x404508c85d0979 0x28562a784ec9427 0x1a5425e862d0ded 0x1782316c253123e)))) (q (q (q (w 0x25ec1d6898d040e 0xe6c0f9855300a2 0x168429b85b90b76 0x5ec19b85a70526) (w 0xd9428385090866 0x109c49545538386 0x10a421685528d2b 0x25322a9c6951256)) (q (w 0x18b44ea8763017e 0x19c31687ac942f 0x17744858163142e 0x16e42d082a504f6) (w 0xf742a385410736 0xcdc2d3897b0b02 0xd9428481a906a6 0x5ec0e4822703e2))) (q (q (w 0x154447c855300a2 0x17aa13dc507081a 0x18b648f85538b1a 0x265c31886eb096d) (w 0x3fa485c16311f3 0x24aa4bdc29110ea 0x251a13dc69504f6 0x6c2038113014a)) (q (w 0x8bc4de8151003a 0x178c0bd82170462 0x33c48f825d0b1a 0x44e18281a90522) (w 0x104c34ac8b90c71 0x30c0308101128f 0x1894365840e937b 0x286615181c8942f)))))))) (q (q (q (q (q (q (q (w 0x255423c87d90226 0x44e3468737132e 0x213c0d4817b09ea 0x1cde3f78305101a) (w 0x184e30a8613000d 0xb94503869b01aa 0x96c40687a3017e 0x281230ac25504ba)) (q (w 0x1854080869b80ce 0x54230ac2550fb2 0x3fc23c80cf021e 0x19c118822f1216) (w 0x150c3e081c90736 0x6a40bd89850546 0x242e3f78163109e 0x242c41d85251409))) (q (q (w 0x14419b80bf0ee6 0x11e44af490b882e 0x33c1fd886912bf 0x1f6406288770826) (w 0x189c39e89791216 0x58c0d4891f0d22 0x26f2348c7ef060a 0x1a442c88615068a)) (q (w 0xc9c191823903f2 0x18dc35086c90dd6 0x14419b87370c62 0x58c1b285070a12) (w 0x18562a887ef060a 0x8e4348c9b90b0d 0x58c35086eb064e 0x18c40894737860a)))) (q (q (q (w 0x1fbc18286150e6e 0x6a40bd84f5066e 0x213c283850900a2 0x13b2089c551101a) (w 0x1a1441d8181138a 0x154606283370a4a 0xd0c41d89c509d5 0x18e43128551067a)) (q (w 0xa4c3ec80c50202 0x19c0bd8337053e 0x1546292883a8527 0x6f40e182930f81) (w 0xd9428381630226 0x1042089c40d04f6 0x18e413dc6250d96 0x10360b180fe8527))) (q (q (w 0x108436a86310c6e 0xa7c3f7869b01b2 0x44c41083fd06a6 0x1a1643886828c2b) (w 0xff406c89e30842 0x21644ff85f88d37 0xd4c20e894b08f2 0x19c08047378a12)) (q (w 0x1b5431886371217 0xa543e081630e6e 0xd4c34d87ef037a 0x108234dc0c507fa) (w 0xff406c88851112 0x189431c890a8e6f 0x13bc19e84130d96 0x6f43e081871076))))) (q (q (q (q (w 0xd4c0b187370fde 0x60406283fd0a0e 0x208430a87d90d36 0x269421046158226) (w 0x261606c82550d37 0x172c294820111c1 0x163412d83030b8e 0x11fc23d839f02ea)) (q (w 0x12f41478291065a 0x1cac349840f096e 0x18c431586c90dd6 0x36421086d50dba) (w 0x267a315c16307fa 0xa7c3f846d58a6e 0xd4c31586030fb6 0x1a5407d462b8352))) (q (q (w 0x1ac431546dd8822 0x5d44ae462b86a6 0x271c315495d82e2 0x247c43989208c57) (w 0x1f2a490c823060a 0x18a431589c70546 0x10424cbc1130c2a 0x58c2c685910d9a)) (q (w 0x58c30189208d9b 0x189423c89689243 0x104441186cb0bf6 0x24842c585ab0b5a) (w 0x8bc11381630d9a 0x5ec3f089970392 0x18ac28480510352 0xa7c08986150c52)))) (q (q (q (w 0x18a431589c70f96 0x2862366c1130c2a 0x1cb448c492182f6 0x12f44b186d09233) (w 0x18c4313868d0dde 0x35407f86370c76 0x186c30c8881000e 0xb7416881e50ce2)) (q (w 0x1e243f9872d1232 0x3fa313c1631036 0x2204003863181aa 0x794338861b0c32) (w 0x1a8c48d82dd05a2 0x58c31386250c72 0x85c11381b90f66 0x30c14f87e11242))) (q (q (w 0x271c3e586cd016e 0x18ac3f987891036 0x44c28480510352 0x18ea30ac6150c52) (w 0x186e35286198e42 0x189e24089911295 0x12f2314c3fd0db9 0x18ae080841706fa)) (q (w 0x17d230ac6090c29 0x5ec4cd463b8b6e 0x1a361fe894a8ce3 0xa42366c8a50d95) (w 0x18544bb46d185fa 0xdb2089c4af0226 0x1840804615866e 0x2206257843c8e43)))))) (q (q (q (q (q (w 0x95414748a58832 0x246e03380fe9233 0x2622332c66503ad 0x171a490c5ad060a) (w 0x1722312c6250e5a 0x304080472d85b2 0x190e393864292c7 0x3ec31f88f104e9)) (q (w 0x25a6126809291e3 0x53a4c8c5250ed5 0x53a4cbc151023a 0x149440b499b819e) (w 0x26e6292883c933f 0x1f024dec3110bf5 0x18242c349c58aa2 0xb8c0638686940b))) (q (q (w 0x281e05281488d0f 0x1682461c8c304e5 0x266250cc2c7058a 0x12f2217c337085e) (w 0x1a9c37a83e70de6 0x286e12183291333 0x1b8e1c488a70dc5 0xaec17b448d891a)) (q (w 0x229e2df89bc85ef 0x1bcc37a86a70651 0x25b421046f3897a 0xbe40f582fa92db) (w 0xbee2d688d085f3 0x264c4ce48d18902 0x5ec0e4822f1327 0x26124cec051066e)))) (q (q (q (w 0x263436a49bd87fa 0x5ec29bc5370b7a 0x287e24f85f2943b 0x19c44ce81b9143a) (w 0x1f32510c0510a12 0x28843f18815134e 0x6a450e85f308f2 0xa8c028867106a6)) (q (w 0x1424089899d0372 0x12ac29b85f2934f 0x10ec2d4453782f6 0x6e429b89a6943b) (w 0x14240288671133a 0x14dc14a89928a6f 0x14de2848051066e 0x16a421d89bd1045))) (q (q (w 0x10ec4d4499386a6 0xa8c0e485a9044e 0xcdc0bd89930fb6 0x6a402888310fe2) (w 0x264e28481130a6e 0xcc36589cb011d 0xcf41a78413005e 0x9e433181d68d97)) (q (w 0xb6436584ef0302 0x8e4128854110b2 0x3142c382090afe 0x149441e87c300ce) (w 0xff41c583c907aa 0x16a421d882306da 0x70c3e1829f0fb6 0x14dc4188993037a))))) (q (q (q (q (w 0x141c02883370352 0x13b21b6c1130a12 0x14de27785078766 0x198e05f81570e6d) (w 0xdb4089860f1061 0xca21b6c36d0c06 0x172a365c2df02ae 0xb8c06388911376)) (q (w 0x161c1d785809327 0x269e1b2843c933b 0x1d8a4d4c4310f95 0x2fc44849bd817e) (w 0x288604080949397 0x1042511c4dd0a1d 0x289e4318a259142 0x3e2514c49f0bed))) (q (q (w 0x27bc2e540f98526 0x15642ad88e08527 0x28ae26e850c93df 0xd6444888a10841) (w 0x1c4437f48a187fa 0xfac24a84d48dff 0x1c4648b871e892b 0x21c438d471f8b96)) (q (w 0x28b6086812e922f 0x8bc14c804d0391 0x28be2a085da8533 0x17d2475c22911d5) (w 0x18840034a318b2a 0x28ce24b84368c43 0xc3a51ac081029d 0xaf42d0430f862a)))) (q (q (q (w 0x1aa635586a8946f 0x4d251cc3f7012d 0x16b42e54a3b8062 0x28fe04183da947b) (w 0x289a520c4dd0a15 0x16b42f44a2787fa 0x169448083269487 0x17dc2b386d4948b)) (q (w 0xbf42fb4a478bf2 0x29262c685ab051a 0x157c45388b3148d 0x7cc18885f69167) (w 0xd0c41d4a4b8daa 0xc410681a6949b 0x69e0bd82988063 0x9b2018c1790061))) (q (q (w 0x14cc2b9426d82fa 0xdbe19b836e8533 0x102a26fc33b09bd 0xcd41a7440b8672) (w 0xd4619a8350869f 0x7320e4c17b0391 0x5ec0e541cd82f6 0x155629885548397)) (q (w 0x22620d2c1790349 0xb144c3457382f6 0x23ae0bc88ea9133 0x6da29fc5290a7d) (w 0x5d412f41b782e6 0xd8e197836284bf 0x136a2aec52b0ab9 0x5c40c744db8a5a))))))) (q (q (q (q (q (q (w 0x6460b88190831f 0x27ba4c3c1ed1319 0x8ac435498d8a56 0x187e30f80068457) (w 0x1a30bc617000d 0x18bc02140078c3a 0x187633681e48087 0x792317c66f03c9)) (q (w 0x1a0412f41e58ce6 0x19b634b82b684bf 0xe2215bc699056d 0x1aec1c4466f8d72) (w 0x1a0635f83888ce7 0xe2234bc6c10711 0x1b141d443898d86 0x112e370844a8753))) (q (q (w 0x136a34cc6fb09b5 0x1c542c944db8df2 0x164e38b85928d73 0x19b2021c7390085) (w 0x1cbc1d4466d8e72 0x112e397844a8753 0x18fa35cc72f0d71 0x1aac328463f8dea)) (q (w 0x196639386588ca3 0x19ba30ec7270c39 0x1ca430b466f8e4e 0x18be394862e8c2f) (w 0x1952339c7290ce5 0x1c6432e46558e32 0x97e38c825e8cbb 0x792003c70b000d)))) (q (q (q (w 0x1c2c34041e58e16 0x192637386488d03 0x187a355c6e70dc9 0x1b9c34b461f8dce) (w 0x198634f86608d2f 0x6a1c9c3930035 0xcd400d43398672 0x1a7e403801a866b)) (q (w 0x6a195c32b0035 0xcec00d4337866e 0xe361c6801a8677 0x6a1ccc3990035) (w 0x1ff400d46bb8f62 0x1b06407801a8d7f 0x6a361c8130035 0x1f7c00d46c58fea))) (q (q (w 0x1b96400801a8dc3 0x6a373c7f90035 0x641cd401b8f92 0x1bd63c3839a8033) (w 0xe6a007c00f0735 0x1e7437a4015802a 0x137e0bf84de8737 0x1a7a0bec17d1131)) (q (w 0x1e14195469f8f36 0xcee0bf833a8657 0x136a34cc1770d31 0x1de435d44db82ee) (w 0x1afe3c986be8d77 0x1b0a360c7a50d81 0x1e2c36246c38f52 0x1b863c086e08d8b))))) (q (q (q (q (w 0x1b9a372c7970dc9 0x1df400d46e78f1e 0x96412b89428037 0x9e413a81850deb) (w 0x5400c880a830b 0x143a37cc84b001e 0x277c14646fb837a 0xbd238ac7410e17)) (q (w 0x17642c485bb0496 0x15fa38bc5410bc2 0x1f4238cc54307e2 0x157c2c0472786b2) (w 0x1cbe1a1883c8e53 0x1f9239cc5211079 0xb7c3b047878a42 0x14843e7479d85b2))) (q (q (w 0x1f26290883a8f63 0x218a3efc55f1105 0x24042d247f59116 0x1ff60de850c8ff3) (w 0x201e26e88018abe 0x24e2407c5570bd1 0xffc4a048138956 0x2fc20b486b8802)) (q (w 0x240605f88f69133 0x4044a0c695082d 0x9d24f7c0bf1287 0x293e47688b9121a) (w 0x270a528c5b70bed 0xf740494a5381a2 0x241e23e890694ab 0x40252bc09f020d)))) (q (q (q (w 0x18d406f4a598176 0x98c50640df800e 0x128c202894e8c6b 0x38c057494f8b72) (w 0x32c0858265080e 0x296e03a86bf04cb 0x30c05b80d50c41 0x3ea52ec10101fe)) (q (w 0x188252fc0d1016e 0x297c52e805f00b2 0x297e45684b694bb 0xa32530c47d120e) (w 0x29960688a6384ba 0x2942533c47d096d 0x21a42084a698956 0x1bb437588b91126))) (q (q (w 0x16441464869896e 0x29b625585fa94d7 0x1a72537c5bb0bb9 0x24e2172c2e503ca) (w 0xedc2ee469d88f2 0x29ce059861e94e3 0xa2a53ac075012d 0x543614a778b1a)) (q (w 0x294a361c853001e 0x224c31b4a5381aa 0x14bc2e4884c94f3 0xedc10a4a7b8a52) (w 0x3c0668135033a 0x43435f8a5b03e6 0x1fc0418081021e 0x20dc3c9814f0296)))))) (q (q (q (q (q (w 0x14bc2e34a5b84ca 0x29fe2d885ca94fb 0x2a0610d821d0bd1 0x2a0e198832d081d) (w 0x2a161418261054d 0x2a02543c3ff1369 0x29de10d821914ee 0x1b1a544c61d0cf1)) (q (w 0x17fc49c466f8cde 0x2a2e18b8a508d8f 0x27aa546c5ff14a1 0x251212fc2b304be) (w 0xace0bd85330466 0xa42547c55d0bd1 0x29f2548c21b0432 0x7e42e74a7d8a52))) (q (q (w 0x2a56543848c9527 0x40253fc2d114fd 0x21aa54bc05f0186 0x2a0c20884170692) (w 0x10e02186369533 0x19f254dc6410e49 0x157c2c3467d9386 0x2a7e1ef86bc953b)) (q (w 0x2a8614185990bb9 0x2a8e297852b0bcd 0x2a9618085b50bd5 0xc8a553c55f0bf1) (w 0xf0c2f34aa98596 0xc8a1e1c4830976 0x12ac3f84aab8602 0x2abe01b8334955b)))) (q (q (q (w 0x18c2558c0b10505 0x284208463180b2 0x5435f40a1816e 0x171a559c00f0032) (w 0x7f45494ab58a7e 0x2ade1cf840e9527 0x144255cc55f0bf5 0x5e45574abb8abe)) (q (w 0x2af6075829a955f 0x17aa55fc5ab0bf5 0x16d42f44ac18906 0x2b162b289389587) (w 0xbbc563c5491199 0x20c1f780929593 0x15841b283da9597 0x2b36254808307de))) (q (q (w 0x219a454c5ff1151 0x14fa567c39f0742 0x1572568c6970e0a 0x3c35f4ad38e1e) (w 0x12f41d088e095ab 0x16b416e83c30b8e 0xb445554ad794ce 0x8ec11f86749557)) (q (w 0x2b6e183832695b3 0x2b762b181c30a19 0x1b1256fc5ff1591 0x207400c800f002a) (w 0x10e42cd850a903b 0x29fc4918aaa95c3 0x3fc06881069247 0x1a84352866d0c32))))) (q (q (q (q (w 0x16c417f825b0646 0x149441c410785a2 0x17da571c5270cdb 0x16dc2ff8ac9061e) (w 0x2b9e354832295cb 0x103a574caa511c1 0x1a941914aeb87fe 0x186c0804aed8c32)) (q (w 0x11ac23186f88c37 0x2bc63208a9695df 0x242579c5bb0bbd 0x7ca048c0970276) (w 0x16ec287850b0466 0x17842ee85490b2a 0x2bd647786f88277 0x176a492c9251479))) (q (q (w 0x138c2e34af78b76 0x2be645c8879081e 0x12da57dca5f10c1 0x8d45254afd8782) (w 0x2b265648a511272 0x270c52e887514c9 0x144243ac6bd0712 0x15242ed4a5d8ac6)) (q (w 0x1f9257fc1f3128a 0x2b8c14f8b018a4a 0x2c162d6887a9607 0x1432557c015155d) (w 0x180c2af85f30b2a 0x17cc2ca850a960f 0x2c1c2af81131613 0xc645234b078c06)))) (q (q (q (w 0x262616f89889617 0x1a5a4d0c9a10645 0x1af2586c48308fa 0x21a2587c48308fa) (w 0x643614b11817e 0xd9428846c390a6 0x120c43a4b138ac2 0xdec1a2833f136e)) (q (w 0x199419349b7860a 0x187c3298ad90322 0x250c16e80c30c26 0x35406889211246) (w 0x2b52332c30512f6 0x2b82491c837002a 0x23bc491856106ca 0x20ec304894f05e2))) (q (q (w 0x27bc3b582650cca 0x25ec06780d5136e 0x2c1c41e830514c2 0x20d4137851f1066) (w 0x27e2332c7fb0f22 0xc14530810715ae 0x2c4c491410790f2 0x1824178894f11de)) (q (w 0x9944bc81071076 0x1c05f86470ed6 0x23045328101152e 0x1a9c43988930c32) (w 0xc9c35086a30d4a 0x2c1c41e830503aa 0x6bc0d581ad1066 0x1e443fd86650352))))))))) (q (q (q (q (q (q (q (q (w 0x19c5718525106a 0x224c31640079606 0x18b6255883c820f 0x18b2332c4ab1021) (w 0xf8c25a462d8a4a 0x23e623c88f8896b 0x12ec25a83df10e9 0x1a9c30c88c1152e)) (q (w 0x1fec0ea83270d4a 0x5cc0d68525106a 0x18b41828a6111f2 0xbc447741d588f2) (w 0x754003462d8c12 0x17f446640079606 0x21d61f284bc83ab 0x12ea47cc3530871))) (q (q (w 0x1a491c10110ba 0xc4095497982c6 0x92404949b78506 0x1a84439828c95ab) (w 0x142c11981c895af 0x18644e84ae18a1e 0x137e29a84de93a3 0x1042571c8730521)) (q (w 0x2c5625b8b039176 0xce258bca7103a9 0x22b42f34b19880e 0x16b42f348ad896e) (w 0x7cc18885f49637 0x2c7612682490daa 0x46258fc5651329 0x2040494b218ca2)))) (q (q (q (w 0xc642fa4b238492 0x25e44cf4b258ace 0x2c7658e858692f3 0x2c9e14e85210f7d) (w 0x1f92594c7870fd9 0x2c9a595c7b7053a 0x25e45958b2912f2 0x2ca605f8410964f)) (q (w 0x12f2596c8df096d 0x2cbe1ee88df91be 0x7ca598c37701fd 0x160c453824b048e) (w 0xb2408687709667 0x1f7c16582df05fa 0xca419381f30daa 0x8e4125824703b6))) (q (q (w 0x2a523efc84b0f42 0x2cd640488490bc6 0x64c10a80770ee1 0xc8c0f982cb05be) (w 0x16f42fd82fd0632 0x29b20c9c3f50df2 0x21ec19185ab05fa 0x160c29c886694db)) (q (w 0xf9c1bd8755049e 0x145c421855f07ba 0x2cde43c88b90a42 0xd8c03083470705) (w 0xc9c54880d514a6 0x19cc35e83030d5a 0x138c575434791c2 0xb741a385af10fa))))) (q (q (q (q (w 0x21243cf8b3514da 0x277c53f855f1012 0x1bdc35486ef0d66 0x148428b8843097a) (w 0x212c3d08192868f 0xd0c1c14193914e 0x160c0c9875500ca 0x64c1a984308327)) (q (w 0xd0c20783fb0956 0x1bbc35984af0882 0x1bdc35483bd0fbe 0x26d20c9c55f097a) (w 0x64c29c85c70b16 0x14ec43341939086 0x64c1a383418682 0x145c45c8879166e))) (q (q (w 0x231c54a41938a42 0x16bc29c85c70e62 0xf8c1ef848d0b06 0x1f7c25e84b707ba) (w 0x157c0c986a30dda 0x145c42488091086 0xa1415385e30a42 0x64e59384af0c22)) (q (w 0xc4408088cf1561 0xa2c52d806104a6 0x2a4410c80cf14a6 0x187410b8303148a) (w 0x1dac380870302ce 0x80416582df0a7e 0x16bc12785c70b96 0xf7c23c848d0e9e)))) (q (q (q (w 0x12f425b83e307ce 0x190443c88c114fe 0x1c9438e872313be 0x20d43c887fb0b4a) (w 0x18442f181931072 0x2c9c14282a7095e 0xd1e1a983828327 0xd021b1c55f1665)) (q (w 0x12f21a0c8791172 0x2a2412244e395fa 0x1ab62b981de8ce7 0x1c0e18181b30515) (w 0x1eda0c9c1630325 0xdf408047df8a42 0x254015809286fb 0x233e120832890cf))) (q (q (w 0x10c252dc37f0201 0x21e44df4a6d8942 0x1c742d24a899172 0x2ac65418a959172) (w 0x2bf61a580c3082d 0x142c1b6c36d0a19 0x13c2174b278bc6 0x11dc1c78470885f)) (q (w 0x11de380853e88e3 0x2cce0b083e70975 0x24c04a802b00f9 0x2cd60ae84b680fb) (w 0x176259bc6b90e75 0x15042ec4b398c1a 0x25ac39f85e89677 0x12dc455841e967b)))))) (q (q (q (q (q (w 0x10cc1e8836e9157 0x1ee259fc407086a 0x1dc04b4b418a36 0x15140cf84ec9687) (w 0x142c089850c968b 0x2d2626e84ec968f 0x1aea5a5c4dd09d5 0xd0c44c4b4d8196)) (q (w 0x25664ac84b6969f 0x4625a8c4dd168d 0x89c0e54b538206 0x2d360668b4c96ab) (w 0x100e23d84031155 0xb74549ca930651 0x16b444f85e896af 0x1116222841096b3))) (q (q (w 0x2d6e0b981750515 0x16925aec0d90841 0x3144814917922e 0x1c6a481c32d0662) (w 0x2d862d28b5f90e6 0x13742d04b63851a 0x2f40ab88f096cb 0x954087876505ae)) (q (w 0x115c21980cf0fba 0x177440648f188b2 0x1a2c43782cb05b2 0x169c06284130da6) (w 0x1f74478832d0662 0x250a22dc45308b6 0x55c05f832d00ce 0xa8c3d7810f0eca)))) (q (q (q (w 0x27ba22dc45b0f8e 0x250407d48f182b2 0x2d9e05f815913df 0x2a0a5b4cb0706dd) (w 0x2db636b8b6b9172 0x2dbe197833116ba 0x58c07d4b718fe6 0x3fc03387ae96e7)) (q (w 0xc144454b758546 0x17f44088b778902 0xcbc1988b5d01b2 0x1f7422d8b7096f3) (w 0x2dee301881088b7 0x20325bec55716a1 0xcbc5ae4b7f8c12 0x120459a4b818662))) (q (q (w 0x2e162b385f89707 0x133a5c3cb5d0fe5 0xfdc2694b8982d6 0x20225c6c60d1717) (w 0x116e22d8b8f9562 0xa0a48bc9170841 0x2e1457f4b918346 0x16dc40287850bfe)) (q (w 0x2e562af85f29727 0x15945cbc49b0bf1 0x64007832a9733 0xeb45cec3eb1737) (w 0x23f413a4b9f900a 0x169450b871c9743 0x2e9610781a49747 0x2e725d3c10b0ec9))))) (q (q (q (q (w 0x127c2fc4b9d87e2 0x159425685f89753 0x173c29c84f29757 0x2ebe2db890e975b) (w 0x1e1457f83191725 0x1b7a5c9c5b7100a 0x12b4007470b8e16 0x7bc15d8a4b162e)) (q (w 0x20143c2811503d6 0x222a5d8c5b70bfa 0xcbc06c894b0902 0x1b341914bb38662) (w 0xcc406382d7082a 0x19c4784415865a 0x1f1c15187af0d9b 0x20441828415176b))) (q (q (w 0xcb43b28bb102ba 0x2ecc0d18978882b 0x33415182830f5e 0x63a5d8c30505e2) (w 0x250c0e881b70a2e 0x196c32a80c513c6 0xb5453b862f13d6 0xc8c19389550b6a)) (q (w 0x277c34588930e26 0x103c36986c90d52 0x440187830662 0xc14199832d000a) (w 0x160b1800184aa 0x195620a8bb10f8e 0x25e42b2869d117d 0xa8c0d1800f0f5e)))) (q (q (q (w 0xbc40668283162e 0x17f41988805065e 0x15240f9469d8b6e 0xb2c18c88bf83aa) (w 0x1994437810d14a2 0x1cdc36987f30d16 0x1a743e380c5081e 0x195440885fd02c6)) (q (w 0xcc44028785065e 0x22fa20ac415065a 0x21bc0868b250596 0x1e1420786d30d16) (w 0x16dc1968331100a 0xcc42d587128cab 0x77c3d7469d8666 0xc9c0d481d10472))) (q (q (w 0x17f4408830512de 0x154165869d0bba 0x1904345810110de 0x1b240c086a913be) (w 0x31420988f50da6 0x954196833102c6 0x22fe2db8b248d3b 0x2ac440484150655)) (q (w 0x3a20ac7dd08b6 0x23d626b849d075e 0xcc406288fd10dd 0x45417887c7065a) (w 0x134215dc2cb0576 0x28ec14148f591ea 0x95420987c70162 0x1b5c4ef88b9051a))))))) (q (q (q (q (q (q (w 0x1fcc06c8b810dbe 0xc140b488f50876 0x11a446a85e11022 0x182c1968331100a) (w 0x2fc4f748f58576 0x1fcc47ec0d902ae 0x135251dc32d0876 0x2e7e51d849d173e)) (q (w 0x2fc5d9c0651285 0x2e7c0a9816b0e92 0xb1c2ee8465001e 0xaec47a8765022a) (w 0x201420a87f70c16 0x202422d87dd065a 0x243a15dc32b1562 0x19449a44158c16))) (q (q (w 0x295247ac32d065e 0x1bc419384bd0472 0x1ade35b86b50d52 0xf74049824915fd) (w 0x1eba378c8050f0a 0xe0c03389358546 0x1d2404186b70de2 0x58c196832f11ea)) (q (w 0x12b45c946b7860a 0x47400786b71022 0x2014473846b0242 0x1eba090c4150fee) (w 0x9f415184ed000e 0x174c0b18b790fe6 0x48420a87f70b3a 0x10ca003c599058a)))) (q (q (q (w 0xcc2548135026e 0x25e42a684ef001e 0x9f42d382a30f5e 0x16744028b790fe6) (w 0x48420a87f7019a 0x1c2ef859f058a 0xb1408a859905e2 0x116c3ee82bb02fa)) (q (w 0x1e1958ab11012 0x10d2090c3ed09a9 0x204215dc43307a2 0x58c2d389390002) (w 0x10e421d83d30fee 0x25e2000c4a90866 0x10ec2ed87f709d2 0x1ebc25484330b4e))) (q (q (w 0x43e382830546 0x2b405285a10832 0x201400c80ab014e 0x29630485dc8003) (w 0x58c25b88bb1131 0x119423587f70eca 0x257c2ed40ab865a 0x405283b70156)) (q (w 0x2042000c0a7015a 0x1d940ea815d0c4e 0x119423583b70fee 0x2ae0528331065e) (w 0x20442fe84ad0bed 0x2042162c2fd060a 0xcc41978627116a 0x13a60ae8ba6886b))))) (q (q (q (q (w 0x12740904435886a 0x4860a9815b0e92 0x4622e9c0bf0e6d 0x174a313c2751146) (w 0x182c23487650242 0x29419784350fee 0x9545ba87c6814b 0x36432089df051a)) (q (w 0x11bc2ee41218dbe 0x4844a588110bfa 0xcbc3fb84e90216 0x2ac00c82c50662) (w 0x28ec3b24121900a 0x48430585dd08d2 0x1fcc0558019014a 0x9d2000c8050002))) (q (q (w 0xb5c06387130d06 0x296199833104aa 0x2ae5d3832f0cc5 0x182c0558a1d0fe5) (w 0xcb40528bb48157 0x2ac3fb810b0eca 0x2ae21d88c8814b 0x600085ab0149)) (q (w 0x2262052c5fd14a1 0xc8c090c6a31172 0x1d940ab8665060a 0x2b4219810b065a) (w 0x1f1a162c2cb014e 0x48e17881230d3a 0x2fc44c8b210da5 0x1fdc27481230eca)))) (q (q (q (w 0x40c19682c50876 0x198c3b241038596 0x1a2c43787c705e2 0xb2c1978b810dbe) (w 0x1c00081030fe6 0x2ac4404845b0fba 0x16ac12a87128003 0x180c15185f30f8e)) (q (w 0x1ffc364851f0f5e 0x10e41e983651506 0x1e1998331094e 0x1ffc081c51f1269) (w 0x1f1c254843906ca 0x2a0c364871304aa 0x20442d683330662 0x5042184007800e))) (q (q (w 0x1f1c0b18b748247 0xcc42d6871304aa 0x15942fc41418666 0x4fc0a088110c06) (w 0x1b4c32080cf0856 0x20240038a830d92 0x20343fb87dd1562 0x4fc2fc42c58002)) (q (w 0x10ae55888090c06 0xf4c21581411021 0x19041628123085e 0x33c54186d30d92) (w 0x20343fb87dd000e 0x1e55888090002 0x221a091cad70645 0x50625386030aca)))))) (q (q (q (q (q (w 0x1d944bc80cd1721 0xb1615182df0f5e 0x9542e587c70596 0x1b2447d87130e66) (w 0x50440885ad1506 0x1c2cf84070672 0x1f7419983310f0a 0x20343fb8ab11012)) (q (w 0x2032003c7f30002 0x1d920a0c2cb058a 0x504195810b05be 0x172c12982550f8e) (w 0xccc19885ad0e26 0x23ec39986c9101a 0x2b45b484388283 0x7bc3018a4a858b))) (q (q (w 0x20143c2811503d6 0x68459281f28857 0x150c27584f30b2a 0x180c4028785069a) (w 0x10d6125899c885f 0x1ffc21785170ff5 0x10ae215810d160e 0xb14195800f0fee)) (q (w 0x3a162c7f7100a 0xb14053832b0856 0x1fcc40281411022 0x1992053c7f71506) (w 0x1fdc54180a70282 0x116c3ee80070fe6 0x1e0008ab11012 0x1a053cb070ffd)))) (q (q (q (w 0x2e72003c7dd16de 0xb042fb4141900a 0x1cfc17d42c5858e 0x18142d442c792d6) (w 0x16b459b82fa8657 0x10be16f89208857 0x13340a9811d0eca 0x17a208ec60f09aa)) (q (w 0x10ec5c344e9860a 0x16a4331c331065e 0xb1e23c860f058e 0xccc19882550b25) (w 0x50408e46b78b5a 0x20345b68663058e 0x1f74003845b0002 0x198a000cab11012))) (q (q (w 0x18142d4811d96da 0x202400380011022 0x10ca000c7dd1562 0x10da003c431009e) (w 0x1fda0a0c0e906ce 0x10ec3e38005800a 0x12163c5a90546 0xb1a002c2c70c16)) (q (w 0x195408a445b8c12 0x1f1c3fb869d08a6 0xb142d482a30876 0x4422d88110bfa) (w 0xb1428f87ae858b 0xa8c4be87c6858b 0x147c3d786d30d16 0x25fc209445b9506))))) (q (q (q (q (w 0x19561968331018a 0xb16162845b1019 0xcc412a842b0cc9 0x1f1a215c4790666) (w 0x1ebc21586638546 0x1992215c2c50a3e 0x1f1c28f87af000a 0x10ac40681030fba)) (q (w 0x1600087dd058a 0x255c081c8ef069d 0x15043b281c509d6 0x1fec4788a2309ba) (w 0xb1c3d7852500ce 0x20143c28b071022 0x1fdc1b58009065a 0x23ba162c5a90876))) (q (q (w 0xf5c08a801512ae 0x143c2858a19038a 0x115c00888050f0a 0xb1c55d8810822b) (w 0x1fec29287af037e 0x10941b5811509ba 0x45630485a9058a 0x155c2f48b6b0e75)) (q (w 0x1fdc18285ad16a2 0xb16301860f1022 0x1f1c258828916e9 0x1adc2f385e90706) (w 0x190444987130d6a 0x1b4c36486cf11f6 0x1fdc2d68a8300ce 0x155c2af843b1022)))) (q (q (q (w 0x1374162850b0b52 0x6fc3d785250ff6 0xccc1968331065e 0xb1608a880d06d6) (w 0x179c23c80e90871 0x16b41988af90e76 0x109630785a8858f 0xb1c408442b8876)) (q (w 0x2aec2cd87fb0aae 0xb142878a230a22 0x1ffc1b58115101a 0x600087dd000a) (w 0x25ac39f82fb16fd 0xcc4197894b0902 0x4560b484d0800b 0x954162c3050519))) (q (q (w 0xcc40628412858f 0x157c5a84457865a 0x17d42ca8b268d3b 0x1b3e17e86b58abe) (w 0x2dc2002c00516f5 0x13b2000c7dd0002 0x19407f46f184fe 0x228e33c8244910f)) (q (w 0x2e3a45ac58d16c5 0x8ac04a40018002 0x22ee12a86b88457 0x288a464c1570645) (w 0x169247ac36b037e 0x68c1a749358e46 0x25fe00a8b9a92bf 0x2bda3fcc7f90651)))))))) (q (q (q (q (q (q (q (w 0x20144bf4a1d8a82 0x25fe1148584900b 0x3ea51dc4dd09dd 0x28bc3fd4a5582ae) (w 0xcb41988ba095af 0x2be635c868e95ef 0x133a590c0790261 0x2022267c46702d2)) (q (w 0x20242d48ab10c1e 0x3641634b259562 0x2da606c82c496c7 0x16a25b5c405000d) (w 0x4743ee4b6d8c16 0x4765588809164a 0x9ca592c2d90b9d 0x22bc2f64b6f85b2))) (q (q (w 0xfd403c8096915f 0x12b4252880516e3 0x93c0ef8865148e 0x1943b287491356) (w 0x3fc05880bd00aa 0x2da4408816316e6 0x261414681a905fa 0xcbc15187c704aa)) (q (w 0x1400083310f0a 0x1b7c32089df01b2 0x1f7408e87f71702 0x1ebc033840c8003) (w 0x36436f86410002 0x4743fb87dd1702 0x1634a80fc8003 0x16ac2928ad71019)))) (q (q (q (w 0x23ec16587130d6e 0x31422b8af70d92 0x1036199833104aa 0x203235bc2f111b9) (w 0x1d2616582f1124a 0x1ffc449880f16a1 0x2a0c2d6845b0d92 0x116e3ee811d0fee)) (q (w 0x16642758bb1069d 0x15043168a2f0b2a 0x58c3a4845b101a 0x10343e38979060a) (w 0xcb400088f10eca 0x19c08e87f70fba 0x16dc1788a2e881b 0x199428f80a688b7))) (q (q (w 0x4743fb840d1022 0x1f1a053c0010fe6 0x1f74304880d0caa 0x17a45be87fe881b) (w 0x16b418287410a3e 0x180c4088609101a 0x1fdc053840d12f2 0x63ee8001023a)) (q (w 0x224c384851f151d 0xb7411d86c90c5e 0x2aac19183271506 0x58c2d680010d52) (w 0x180c4068811060a 0x1e0c1c380a70c12 0x1f7408e87f71006 0x190406289cc8003))))) (q (q (q (q (w 0x4743fb8a830da6 0x600087af0cc6 0x1bb40b183810979 0x1fdc0008a831172) (w 0xf342c04001823a 0x17fc45f40a78b12 0x200c3c18672823b 0xe1e2ff8ac88703)) (q (w 0x13ca206c0750255 0x15a42c046558302 0x19960ae83228cc7 0x2e3a339c5650b0d) (w 0x10144d740018002 0x1d2620284328e13 0x166c2778ba509d5 0x1e0e18b829a8ecb))) (q (q (w 0x17623c2c60d11b9 0x1f762db85410bfe 0xc82402c05106dd 0x94c13a480f8472) (w 0x21962ba84ec9023 0x13b245fc49b1589 0x26ae26e89858a8a 0x22124d7c2d90645)) (q (w 0xfac58f49cd818a 0x18d2541c6070716 0x1b544fb86358622 0x2a3e126824903e6) (w 0x10dc219836b1631 0x119c03c812c958b 0x158c12385809593 0x245a56bc5e112ae)))) (q (q (q (w 0x16b443e491787fa 0x2bde01b81a490fb 0x13b458cc4eb0416 0x150446e85d90b2a) (w 0x137437d4b1f8c12 0x2dd62d688ac96d3 0x2bce0f9895715e5 0x2e605c80c90c41)) (q (w 0x18ea064c0a3140d 0x22341464a07861e 0x2de6438887301b2 0x176410882b903e5) (w 0x1bd413a4b7b8bba 0x29b62028a6c8deb 0x21c414780410841 0x374392871b13be))) (q (q (w 0x5c40ba8b6e96fb 0x2dbe2af879482e3 0x21ea5bfc373081d 0x230425b4b8185be) (w 0x2bb657680fa970f 0x4025c7c51f0f29 0x2e462d28a9b9536 0x3ec49ac63f1269)) (q (w 0x28ae0e18a2a9727 0xa745cdc5270eed 0x247a5cec29f0f3e 0x15045a44b9f96c2) (w 0x1e443ca8199174b 0x2e9e5cd85210a36 0x1e9c17e849714a1 0x5d40b9891f16b6)))))) (q (q (q (q (q (w 0x2e9e5d3879e9763 0x18043cf8b9f0f4d 0x1dfc0ba81730c16 0x3643c44b9f973a) (w 0x5d40b98bb1051e 0x2e743bf8b9f16c2 0x13ac232895e96c3 0x137446e854109da)) (q (w 0x147c29287950f22 0x1e7c5cf82a30eee 0x2e943c84b9f96c2 0x9fc28f85250f2a) (w 0x1e7c1518777173e 0x364147479196c2 0xa8c5c7877696c3 0x13ac007834e971f))) (q (q (w 0x15043168561129e 0x18fc08080bf0eb6 0x2d4426e87990d26 0x1d6e03387910f1a) (w 0x292c5cfc19f1429 0x247c3d384ab0ada 0x25e426e8b510eb6 0x5bc0ba81730f12)) (q (w 0xa8c3bb81630f32 0x2e743bf87910f1a 0x18fc48d475b971e 0x1d6c06c828f0d26) (w 0x1dfc0ba817302c6 0x1ddc3c8878d173a 0x73c153475b8546 0x1e462af863a854f)))) (q (q (q (w 0x247a3ccc5a50f3d 0x2e9a5c7c17502e6 0x18243cc475b8eb6 0x5cc48f88730e36) (w 0x2e743bf875b02ea 0x1d6e3ad85ff0f4e 0x1e66151851f0eed 0x247c182893d0bd1)) (q (w 0x1dfc0ba81730b5a 0x2e9e3ad87a3173a 0x155c5d3855f0f4d 0x25e43cc879516a2) (w 0xa8c3bb842b0f1a 0xecc1a747998832 0x5d41fe86b8974f 0x1e8c2d68bb182ee))) (q (q (w 0x364147868f0eb6 0x2e743bf87990f12 0x17ca5dac17502e6 0x2d742d5835916de) (w 0x218c1fe8bb108f2 0x1a3c3078bb50f4e 0x364147869312d6 0x2e743bf87990f12)) (q (w 0x2d825b7c17502e6 0x179a5b0c17502e6 0x1dda5d8c5ad0902 0x18fc07f80670546) (w 0x3645b081630d26 0x1e643c48b6f0f1a 0x12f23cccb9d0efe 0x2ed60b28b6f87ce))))) (q (q (q (q (w 0x169439289df16c1 0x2e743bf87990f3e 0x181c553879496c3 0x165c47c8502954f) (w 0x17e451488f98aae 0x181c255817702e6 0x2d843c484ab154e 0x13b42a286d4954f)) (q (w 0x2e6c2ca81990372 0x17e42ca81930a1a 0x1e8c0b7855f0bf6 0x2d843c484ab0eb6) (w 0x2d6c17e8aa70f1a 0x5d40b9828f019e 0x1e7c4ef8b8f0f4e 0x1bf45ce877f0f32))) (q (q (w 0x17da0b7c7250e36 0x5dc0b985f911f2 0x1e6428d879e82eb 0x5dc0b7879482ef) (w 0x5be3cc879f0b4a 0x29720bbc543069d 0x33c21c41938372 0x1e661e986148eb7)) (q (w 0x5c43bd48f98a1a 0x157c593417182de 0x5c6345817094bb 0x1042553c4dd14b9) (w 0x25725adc68911f6 0x25723cfc79f11c6 0x1dec1fe80c516b6 0x11a42ee4b5b82de)))) (q (q (q (w 0x238e471827296c3 0x12ea5c7c5b30d71 0x5c439a4b9b87ba 0x1e9c16c85ad0b96) (w 0x5c630486030f46 0x5d23d1c16f0ef6 0x2c1c3ca895505fa 0x3ec3d380cf0956)) (q (w 0x21cc37e863f12de 0x58c3bf86830d12 0x1e8c15080c512ba 0x1dec0b9842b0f1a) (w 0x5ce5ad878902de 0x10ec3c680c513ad 0x5bc3bd8b5b0f12 0x1ddc344863f0b52))) (q (q (w 0x5bc3bd895d02e6 0x5c60b7877b02e2 0x16042c483cd0531 0x5d601b834e82e7) (w 0x5bc3bd81710f3d 0x151c1f8858882df 0xf361b28b6882e3 0x1a6226dc33309b5)) (q (w 0x17fc3c846998666 0x116e2ff845a8eef 0x2cfa3bdc16d1591 0x16dc58b477f8022) (w 0xe5e1cb8a828f13 0x24023c6c15d1311 0x564588479182b2 0x1e262fe87888f2b))))))) (q (q (q (q (q (q (w 0x1e7e1d883b50261 0x1e8e0b780bb14e5 0x2aba35bc4690d6d 0x149c5a047a78032) (w 0xc2c30e84769203 0x171c4308201055a 0x25ac43c873f14fa 0xd0c06c88630dae)) (q (w 0x1c4a23bc16f067e 0xa24310895d8d32 0x21841ad835901b6 0x21c4449841d083e) (w 0xa260b782850002 0xa2439584770b95 0xa261fe8343068a 0xc2c100867715a5))) (q (q (w 0x172c1aa8359055a 0x21842f38aa30b8e 0x21c44498733083a 0xa2420786c911f6) (w 0x9da144c16f07fa 0x180449c4477831a 0x275e3038b8a9313 0x1524539c24d0b11)) (q (w 0x2abe47982789507 0x2b262ed82cb0822 0xc601881690269 0x239e2dc846311cd) (w 0x2d72588c3b30bc1 0x19c1ac80fd1112 0xec40ba4b1781b2 0x13425adc4ed167f)))) (q (q (q (w 0xc5c2fb4b9d887e 0x3ec4448862976f 0x2ee606c88a09113 0xa4e2c685910525) (w 0x5bc12283810cf9 0xab4157828a8703 0x2eee06c80fc8cfb 0x1682559c8371565)) (q (w 0xbbc2f04bbd8b6e 0x119455942ef8a92 0x2dec5234bbf88be 0x124449c85670422) (w 0x23542ec85471566 0x1e4c41b88bf177e 0xd642104bbf8b6e 0x2f0e20284389783))) (q (q (w 0x2f1606d825d051d 0x21e445c86d9081d 0x17c62f885a08db3 0x24725e3c56d0bf5) (w 0x24e248ec25505b2 0x119c2694bc98bfa 0x1c7c2d24bcb87e2 0x2f3616e85ca8e3f)) (q (w 0x10da467c15f119d 0x10da5e7c04d00a2 0x2b125e8c045008e 0x5c005849901c6) (w 0x16cc24285e697a7 0x2f5e0b5814897ab 0x238245ac8b50bd1 0x2f660b78485090e))))) (q (q (q (q (w 0x2a2a5edc25710d9 0x5bc4c64bdd8c02 0x6160b78184931b 0x185a309c16f0c25) (w 0x5bc435461782de 0x18860b7862090d7 0x187a4e1c16f1385 0x5bc33a461f82de)) (q (w 0x19de0b786768ceb 0x18724f5c16f13d5 0x5bc317461d82de 0x7960b781e48c5f) (w 0x37a54cc16f1531 0x5bc57440df82de 0x23860b788e095d3 0x2b6212fc16f04bd))) (q (q (w 0x5bc1724ad982de 0x294e0b78a5285cb 0x2e237ac16f0de9 0xf742c440b982de) (w 0xb6451e416f8472 0x187c32f81b697bf 0x1f9428a87e697c3 0x2f9630f867497c7)) (q (w 0x140a3fec4dd0ff9 0x2b9c3a04be78b1e 0x83c102858295cf 0x63c30f865697d3) (w 0x2fb606c888897d7 0x6400780150dcd 0x18841c446e79056 0xca417f8ad897df)))) (q (q (q (w 0x3942194bf18646 0x4e409a4bf3880e 0xec458841398266 0x17842dc846e9623) (w 0x16642ec4bf58bb6 0x264c2c6868697ef 0x27860bd89e09327 0x945f54bf98a22)) (q (w 0x10725f5c27304ea 0xbd25fdc48706aa 0x143a5fec1e703de 0x1af25ffc1bf06d6) (w 0x1572600c47f08f6 0xb5c44b4c03843a 0x301e19f8bee980b 0x302612a80d90519))) (q (q (w 0xe44275817509d9 0x14321c8c5350a62 0x12041444c0b8352 0x31407e42898b5a) (w 0x303e32080fc981b 0xd3a608c3530a21 0x6042764c13806a 0xa3c2c88b5c982b)) (q (w 0x13b457b84ea982f 0x183c1fb857e95ef 0x14c42998b471056 0x149c3de4c198a6a) (w 0x7b41288c191096 0x54c4ad41ed83e2 0x13c025895a83e3 0x12045bb84229833)))))) (q (q (q (q (q (w 0x30761e08bee9837 0x1c9438d89df020d 0x7b60ed81ec820f 0x36460fca6b16b9) (w 0x1c6c438872513be 0x14cc0f6850c9843 0x145c42041ed8a6a 0xe4441b41ed83da)) (q (w 0x19da0f6c1ed0723 0x20aa41bc2cd05aa 0x21e451e482b8c1e 0x309616e88e09847) (w 0x309e17e80cf0535 0x171a614c163064d 0xc5c5144c2b8b5e 0x30be33b870e985b))) (q (q (w 0x14c429981ed0b01 0x14c646c8c0883db 0x17b246cc5ad0b91 0xc145bb888d0e2a) (w 0x7b2618c48101b2 0x180c0f64c338c12 0x2234280893e986b 0x30c42408b771836)) (q (w 0x1ef44bc80d9060a 0x16b414f82a30fd6 0x2d1c4208c33109e 0x30d442985350a66) (w 0x14cc4e387d48a67 0xe44619884f09c2 0x103a0f6c1ed1056 0x314527453387fa)))) (q (q (q (w 0x1ef630d83288a6b 0xbec445888d0e29 0x26d238ac30501b2 0x104a3eac5c71376) (w 0x34407d47eb8686 0x210612d828a9057 0x213e0628343149d 0xfa2429c61d0e01)) (q (w 0x185c33d43e98cde 0x19be122806100b6 0x7b442585210721 0xe461808ac283db) (w 0x37a425c2210ced 0x223601d888b8142 0x6b64f581ad1385 0x34e06980d70c41))) (q (q (w 0x241249fc04f0c29 0x58c4d749bb867a 0x289e06c8a26935f 0x306e0db862f0cb5) (w 0x30c618383010ce9 0xff436c4c33961a 0x30de0d48290986b 0xc9a61cc3e30979)) (q (w 0x16444b94c3b8606 0x1a2c45c8c3d980a 0x2f7624f8bdc987f 0x34c31083610841) (w 0x12411881ca9883 0x5a43c18317029e 0x243e306890e8397 0x1db44228baf108d))))) (q (q (q (w 0x11a45004baf904e 0x127c0e54a018c1a 0x10741e28b1a8397 0x32c05743c5890e) (w 0x31162af89389887 0x1dda623c3fd0fd5 0x14f42e44c49862e 0x312e1a4840e8a7b)) (q (w 0x3f2626c8b90fd5 0x16ac2f34c4f80b2 0x183435b4c518bbe 0x16c62d885c88d6f) (w 0x104c210837501f9 0x2adc25e4c5387fa 0x31562808290956f 0x14bc3964c57916a))) (w 0x6400d4c598a52 0x31760ab810098b7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(2,187468209094664),(3,999917878962176135),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,810728206269186100),(24,564568668108900889777277214868),(33,84929621543246900267909127),(62,515044718053547161499015979150),(72,7674638251220450508936),(78,1270046982634954773),(80,22817202195),(82,1148557009912316094),(83,140753327743152),(85,1121520016703504534),(92,1842008535035191302),(100,999887088206897294),(105,1842020080779714564),(111,25994340335139282386731012),(123,153933574225928),(124,369312763106983944),(129,9445872484759528251524),(130,208915733127276),(131,13909417040410885677094),(136,9224371956933029240979),(137,1121523314164293729),(138,9445746397716005191837),(142,17114833071),(144,21542502429),(145,2287666511357552099350),(156,8228238752157111845004),(157,633901773306322005013212659874),(160,999917878962151559),(183,140753326710833),(184,1153060607928934576),(185,9445877009802451091630),(186,13691822245),(187,130307497435268),(190,100067639189659),(194,51177427936563469212387987541813526534),(199,10773348923201055662084),(200,10773348927599370608644),(201,127006881996969),(210,810742502202318980),(211,105014636109975),(214,17613609726801645310645872814238875652),(219,10847144907794660253702),(228,819750800968704134),(229,631418941572030871145016434838),(230,1035927981531652230),(234,1148557009912430780),(242,1806001728584532012),(246,235),(248,76774980719648479395299361),(260,140753461969069),(277,4564057206446336809721012212007047),(303,262462330902642123870004674578),(306,118209647976595),(310,837769598330101906),(317,27985068052),(324,572025878663061559),(329,68723503685652),(332,1144045712428351662),(339,16644489257),(345,1139542110049312935),(347,126941712344346214680379418),(349,972895731106570390),(354,1396185707164614678),(355,1396185707164639254),(370,307041168527758110209454997532),(375,1153060607593193645),(379,1135011022027194523),(380,138551150149788),(381,1720444885033271351),(391,9408893424920318804130),(405,140204444491992),(410,887298196832829572),(411,896305396087570564),(412,950348591616016516),(413,124804368744580),(416,229256563826765),(419,1477290084553752584),(423,13691822212),(424,15302434948),(433,631420755293017883389604470946),(438,9187550532427432124542),(439,126457663250566),(446,1261052430515437588),(448,1176501089039917271056484411686916),(451,9408979016955356160162),(452,15053020595190753755202),(454,923326993851793540),(456,210015244632123),(457,932334193106534532),(459,1148556458747240655),(460,986377388634980484),(461,119860593524899),(468,15385070990219155111948),(481,115465402853049207104331808),(482,115465033918169381509677135),(486,8523427204579873710249),(500,262472305868950137102397882384),(513,436899197472735254),(517,119861130453138),(518,56825417187140972093513861),(522,9335178538108174377117),(530,16711950552),(533,16711950551),(535,572025875844038685),(538,1153052360249286825),(546,186923352809492),(549,15385134048311459332122),(555,22817562677),(557,1148557008569802909),(568,138553499295900),(571,11363649242107861958661),(582,311992929939422362203222278210),(586,9445746394417134690464),(602,1585320401457225760),(615,8302034751047790600349),(621,222108194734179),(623,15436906723),(625,193520556695584),(628,1720444884832075831),(643,1031448573240713380),(664,3210012724991399206944),(665,22817726532),(666,229252738285621),(667,125909249663140),(670,14020088513049668321325),(671,1639370194458083372),(680,138553766936617),(681,1720444882952634419),(682,1135037413527748780),(686,1648378493358686254),(697,126456656355462),(713,1927607717301207090),(728,1711436585125773371),(737,12545173116194677620756),(745,391851654179455005),(760,9482775003198496850098),(777,1751936540138848260),(778,117661570228358),(779,1769950938648330244),(780,3449113),(781,176473763905544),(782,1751958533056086060),(783,1823994134176776196),(784,1842008532686258180),(785,7748447747163028619411),(786,229256563998828),(787,18135842874288826334003220),(788,47830903472148),(789,12988039205702968016916),(790,1139547608681193629),(791,1769972931565568044),(792,1261038134985228295),(794,9408965480865357799581),(797,1153061709319880894),(798,125356405588009),(799,3514649),(800,3547417),(801,3186971),(804,3318043),(805,3416349),(806,24785488329527494355091468),(807,3514653),(808,3547421),(810,129757741613093),(812,3186983),(814,3252519),(816,3350823),(817,1153051260871901359),(818,1441205211233746973),(819,125356406538292),(821,3547433),(822,136354743648297),(823,163422896224259110650398244873),(824,100067437764742),(825,1153061706299728048),(826,1819512527466643500),(827,1842030525603495980),(830,1396149423549374502),(832,14794766178158820032578),(834,2810165),(835,68723033915421),(837,3547445),(838,1540300898059345990),(840,12987660880249826844704),(842,2793753),(843,14942340130748496445506),(844,224307217989731),(845,26297162157928486757777430),(846,1148554809681158241),(847,80273342496875),(852,3547457),(853,3318111),(854,69520282076803788751044742),(856,572025878663061574),(857,3449161),(858,1153061709051388094),(859,1139536614907093149),(860,1878068121400131634),(861,756685010740740136),(862,14610298737421724516418),(863,1026900988382969956),(864,1134987379439861884),(865,1144034165945630846),(866,963850593599782998),(867,140204713033950),(869,175930249445405),(870,53330877685789),(871,1153061709051387967),(872,1396220891536605206),(874,1148555905367113890),(876,1878069772278186061),(878,45082124402708),(880,819735405523927094),(881,12950091770787864870978),(882,1035908187637710950),(883,1008926177124515936),(888,1062975421308969141),(889,436893148346974240),(890,51177427936563469212387987540404125700),(892,1117012568181407864),(893,1040455772025577641),(894,3383655),(895,3481959),(897,1396172513025081391),(900,120411020517526),(901,1544768760739938326),(904,3121529),(905,1860053722890649650),(906,572025878461734967),(907,633901773121805018081938186396),(908,1153052361860325581),(911,68727665008700),(912,153933775536133),(915,1035926876180766772),(916,1153061708178972848),(918,1711436586065690677),(919,139653278580805),(923,391851654179454996),(924,139653278580857),(932,999919528296767638),(941,999917328870719511),(946,8449559153044570308740),(955,140204712976574),(957,8301958157414907936913),(959,1035946675980648595),(961,1148518522240155798),(962,1139536614907412668),(963,125356540370998),(964,1148557009912176828),(966,563017030140674077),(968,53331683213341),(970,572010485298741277),(972,131406002446470),(974,98966516506685),(975,7564052382712339865754),(977,1823994134915096582),(979,8634058124478226407589),(984,125356406153268),(990,270242368068943880),(996,138553766936697),(1002,563017030879191122),(1006,140204712960220),(1007,125355600846888),(1013,186923755388948),(1018,4685896380920115945494),(1020,66524480405536),(1022,1071983720276615337),(1024,1148544913740587177),(1026,126457663250599),(1027,1148544913941913769),(1029,1116972980930379896),(1031,175933739221052),(1032,1387207095547764756),(1033,1153061709319880919),(1038,981902380337037398),(1045,1261038134381150227),(1051,1842030525804879918),(1056,1396149973305188390),(1061,15089936610131060293671),(1063,229254952878133),(1065,1643872141999194156),(1069,1540287703718486098),(1070,2892057),(1071,436900843049091080),(1072,1720444885033271358),(1073,188022797295638),(1074,1157556511243518116),(1075,7674638256168252850309),(1076,4685909895567288565780),(1077,32039596730626465721270276),(1078,169328817643570),(1079,169328817659957),(1080,3383639),(1081,3383607),(1082,1585320400316006417),(1083,279253417023766550),(1084,3416445),(1085,4612235510914549776416),(1086,4686036004055785652256),(1087,7564052382712138514580),(1088,14564376673),(1089,130857387319462),(1090,1261055728110796820),(1091,153933775552529),(1092,423386195876298772),(1093,102761867804491421656858628),(1094,102761867804491421656883204),(1095,1148557009912430812),(1096,22817726484),(1097,3383679),(1098,3137917),(1099,1387141674136125469),(1100,22817570845),(1101,71334740735372763992096820),(1102,1067452076055625780),(1103,3137657),(1104,56630687481876),(1105,14314894102872073764880),(1106,14563418199),(1107,140203706269883),(1108,140204712886460),(1109,3579091736498884837398),(1110,4686022494356415168544),(1111,38387453493361538668937248),(1112,188571747647508),(1113,77380661348783180349800610),(1114,115457101791187840623108118),(1115,3121461),(1116,3416405),(1117,15385134050509878386741),(1118,139103590695108),(1119,1153061709319774415),(1120,3514721),(1121,2287666510258040504352),(1122,1391646373744869408),(1123,3449173),(1124,175926021685277),(1125,169881056706592),(1126,1153061709319864508),(1127,175925887344657),(1128,14093884498192760496183),(1129,3137857),(1130,1148557008301686972),(1131,1026943868463800416),(1132,1711437685778645052),(1133,1387138925356941332),(1134,1153060608197492924),(1135,66526963695648),(1136,262470492037476332793191841836),(1137,544968543817842724),(1138,544965795038658580),(1139,1153060607526084765),(1140,175934678630432),(1141,1053947328648847525),(1142,3416373),(1143,1153060606586618013),(1144,53330877587464),(1145,2793781),(1146,1040457422433755271),(1147,436893148883714068),(1148,8523413693230698774662),(1149,3514709),(1150,47833319661597),(1151,3449209),(1152,15436415097),(1153,8120721461),(1154,66526292508692),(1155,1720444883154198590),(1156,1153060608801546448),(1157,153934379614228),(1158,186921540542484),(1159,1139548159779184797),(1160,8191340745016902598798),(1161,1153060606787821737),(1162,1860016886029533206),(1163,66526292525078),(1164,1396146124611698710),(1165,153934379614230),(1166,572025875844210726),(1167,1396185707164614694),(1168,572025876179771424),(1169,3579091732647238598664),(1170,572025876314030112),(1171,1017933926403367090),(1172,1387154318989631508),(1173,16980582616),(1174,274854729019115366590001463342),(1175,17114800344),(1176,3449175),(1177,3137879),(1178,2302073),(1179,1153052360450580647),(1180,1153061709319880926),(1181,3449143),(1182,3137847),(1183,117661570228375),(1184,18858147860),(1185,37385542991880),(1186,9335106447525834768546),(1187,154486887186452),(1188,4612235510913610252320),(1189,12618144956902162448454),(1190,360326457660178440),(1191,139102919516317),(1192,1441221703438303264),(1193,1139536614974398628),(1194,1396149973036736550),(1195,9335106447525364908189),(1196,4686022487209387999264),(1197,76774980719648480066453646),(1198,124836643967869845626306610),(1199,1031436478075805861),(1200,1126024165750956215),(1201,1261037034869424133),(1202,210562987049040),(1203,1531353631047827538),(1204,7674624745369370738828),(1205,3514711),(1206,1400667318371532822),(1207,1396185707164639270),(1208,1139534965237235890),(1209,186922480082973),(1210,12080873493),(1211,140754200297686),(1212,1026920227353051177),(1213,2287643984012358369288),(1214,169333179736117),(1215,9445804952206936891567),(1216,1387177408264028180),(1217,188022797295686),(1218,125909249400996),(1219,9445804942310728138925),(1220,1148557009174143198),(1221,2287666510258040471572),(1222,314470321470415540720478142508),(1223,15034163287),(1224,125354794885148),(1225,68725315641373),(1226,77380550686334786272362700),(1227,8191349768708831756430),(1228,176478126080017),(1229,999903581619470359),(1230,140753461944496),(1231,125358687567913),(1232,4612235516959716245536),(1233,1153052360450629799),(1234,1544764912113598486),(1235,1040454673789214919),(1236,67103352927916547201744948),(1237,127008962355364),(1238,238046415061000),(1239,1441220606745362485),(1240,1017933926738911410),(1241,22817841172),(1242,22817841234),(1243,4624854909797813294788254985568404),(1244,139653278580777),(1245,108310016221204),(1246,100066027552789),(1247,1711554783766609940),(1248,28790530068),(1249,1787965337157812228),(1250,138553767297148),(1251,1024053),(1252,228700566224904),(1253,22817726493),(1254,1261055728110968864),(1255,125356405727284),(1256,154485544845344),(1257,1711554788598980716),(1258,125356539945014),(1259,9408852909568585629841),(1260,8191210155471317213334),(1261,22818234436),(1262,1017928977325973682),(1263,3547447),(1264,8634116660276118233255),(1265,169328482099236),(1266,208923115102330),(1267,98967321813032),(1268,1157562005512503348),(1269,1783483730447679532),(1270,55531847024660),(1271,37385543008276),(1272,563017030879035412),(1273,1711554783767003156),(1274,153942432579592),(1275,8633927506343123763357),(1276,229256563556412),(1277,139649252048997),(1278,139653278924926),(1279,141303955308668),(1280,9335065910730000933012),(1281,1148538865957093533),(1282,1139547610896007344),(1283,633902378470239620021729198242),(1284,139103590695076),(1285,2531609),(1286,9224227824150620029085),(1287,11275468809),(1288,154487893917728),(1289,436893146467696648),(1290,1139536614974136484),(1291,27985068100),(1292,124258908332187),(1293,436882151955496977),(1294,1153060608197230779),(1295,1153061709118554337),(1296,7674638264415596716168),(1297,127008962560166),(1298,23019012116),(1299,51682885427220),(1300,1153061709118447806),(1301,1071983720276615343),(1302,8117414171977224265876),(1303,1153060609606852796),(1304,1153061708313157822),(1305,9408852906269715513494),(1306,8191210148874247389329),(1307,1017928977191755954),(1308,8301827554674377588872),(1309,127008962543780),(1310,208915733127228),(1311,8781650092566125265041),(1312,130857387729094),(1313,1720444885033402430),(1314,66524614623264),(1315,9445881505702812680354),(1316,93701196901639459355156502),(1317,77380661348778229326250146),(1318,138553766936645),(1319,1878038432035807252),(1320,1153061709319749822),(1321,1787965339640979460),(1322,153933574225940),(1323,1270064574820999191),(1324,1261025489796005893),(1325,153936258662420),(1326,140204444541154),(1327,210562987048992),(1328,572010485097414688),(1329,1396149973036482579),(1330,170428463505427),(1331,1585336894333083680),(1332,1153061709319692478),(1333,1396161518378606614),(1334,1148538315999994054),(1335,1153060607593251003),(1336,9445872513899875115196),(1337,1153051260938985617),(1338,62870636594536924620849285),(1339,14094708658021262041135),(1340,3137817),(1341,208924121587772),(1342,25502392427),(1343,25502392379),(1344,1720444884831576111),(1345,1153060606787821713),(1346,9150431836806961201300),(1347,22817841243),(1348,229256563490836),(1349,1153061709319749815),(1350,140204712902846),(1351,77077654891907956163715217),(1352,1396146124343336982),(1353,14020966716623521423392),(1354,2793593),(1355,153934379614213),(1356,102762605831893550935097348),(1357,207260089483272),(1358,1153061707843240112),(1359,119687567288490562035482690),(1360,77380587498732848476881044),(1361,210015244607582),(1362,210015244501051),(1363,140204444541157),(1364,175934544527392),(1365,1441221708136013856),(1366,1004420926618452022),(1367,1535760461839237140),(1368,991299),(1369,1026940575633997924),(1370,114861382656092462492778540),(1371,12988039105096647811104),(1372,1148555359436914878),(1373,140203236311206),(1374,968378385771675814),(1375,1148548761762906235),(1376,14093884496543492988990),(1377,1720444884026376251),(1378,69823657410009289765077124),(1379,1153061709319471277),(1380,633901773896640257494020816916),(1381,932341890627543180),(1382,127008023109777),(1383,1711554783766782029),(1384,269902968788186869195566759980),(1385,1837529677708247086),(1386,7674633752568625479820),(1387,5192923327529963504891684208263325),(1388,1819512527466668073),(1389,1441221702968533024),(1390,127008761110703),(1391,140204712566957),(1392,8523413684433464918150),(1393,1860020734655774742),(1394,77078356106898277798420642),(1395,210560637960224),(1396,63473212927221098099327446318045315116),(1397,22817759300),(1398,279256164393467924),(1399,9335169515514481582200),(1400,238047019139077),(1401,626468995135826796303411855517),(1402,633901773822772284584671551608),(1403,8707894651362471149736),(1404,1400686560898859058),(1405,4686035998008270110752),(1406,22817841157),(1407,633901773896631307477961785506),(1408,125356539822121),(1409,23690100756),(1410,4686035998008270094368),(1411,1148554809681100897),(1412,9445881514501657575622),(1413,9445881505701806047394),(1414,122408425186410819356295234),(1415,119688342092277903713206338),(1416,1153060606586691772),(1417,127008023109798),(1418,436900846404632596),(1419,3800421137435416928276),(1420,71335072983966311997833381),(1421,1720444885033402462),(1422,77380661366799227187118225),(1423,9335174023513095176360),(1424,66498484090639526938230929),(1425,936844940499099788),(1426,208915598770229),(1427,1148554810150936802),(1428,22817685533),(1429,1026920227554115624),(1430,66526963810336),(1431,114907086069792),(1432,1261052430649655318),(1433,193520556818449),(1434,193520556818461),(1435,1724945734069534770),(1436,1139548160517742812),(1437,1153060609606852828),(1438,1544804499364626494),(1439,14832672933),(1440,126455112474664),(1441,62870636653085369849487496),(1442,125909249466541),(1443,1121527164602957921),(1444,129757876101284),(1445,129757876101316),(1446,6678478045741919027240),(1447,22817841181),(1448,1121527164602982497),(1449,10478448724796764299284),(1450,1035925232349929606),(1451,1711543788650209312),(1452,572025880273862718),(1453,1062975421309231301),(1454,1540278906820018231),(1455,3088695),(1456,9445872513899069669533),(1457,1396185709312139317),(1458,1126026915805282482),(1459,53330877587478),(1460,1040457421293019305),(1461,999919528296767623),(1462,139104932864216),(1463,193520556310545),(1464,7563957791726800871560),(1465,153938137628692),(1466,4686036005155297280032),(1467,12655038445049581330454),(1468,1860038328989499447),(1469,633901773896631326170330546338),(1470,13909236889828251287559),(1471,22817685575),(1472,4612235510914549547037),(1473,1585336894333050909),(1474,1153061707239112879),(1475,235851754487840),(1476,8302034753247350751377),(1477,9445746397716004733073),(1478,9335065933273747423377),(1479,15385156568508619440178),(1480,66522601127944),(1481,66522601144340),(1482,1153061709118496990),(1483,9445881514501254799550),(1484,1153061707440578750),(1485,1585381974309847072),(1486,77380403053828803833544864),(1487,1139536614974202029),(1488,3025572305851933671444),(1489,8120844356),(1490,139103724937380),(1491,15906414724),(1492,1153061708313141438),(1493,140754602811582),(1494,14020556928097073471548),(1495,633894820027031418338370387996),(1496,14093884498193632993367),(1497,37385542991889),(1498,23623114769),(1499,1153061709118423223),(1500,56630687752212),(1501,1261055728110698504),(1502,1148557008368713906),(1503,9445881522747793481828),(1504,1540287703248683030),(1505,999919528229519510),(1506,1396163716931960851),(1507,9408965504507206680751),(1508,1148557009912447198),(1509,9445746397714998100125),(1510,208915598884909),(1511,999917878961823879),(1512,999917878961578119),(1513,1040455223477985427),(1514,1720444884026613847),(1515,8302034716959037333646),(1516,2576128491667288936085707345477676),(1517,169328817692725),(1518,140204712927415),(1519,208915733127221),(1520,252559716987521837668862312452),(1521,1035953270835585078),(1522,262463237744553761983627837444),(1523,13208364209364596580390),(1524,130855843766437),(1525,51177306242105847302383458256748167174),(1526,423386197419884564),(1527,262470492037476332790507159556),(1528,122113314174699270299787296),(1529,999917878961954963),(1530,77380587570810235267809436),(1531,1153060608667254963),(1532,71939720383737310022566057),(1533,1540300897388216399),(1534,103915929854108),(1535,1040455773166313607),(1536,119687567288493311217205314),(1537,1648378493358686257),(1538,169328347856925),(1539,262470492037444807593115566084),(1540,1396163717401862197),(1541,130857387704359),(1542,153935184838664),(1543,238045743972360),(1544,130857387212871),(1545,13691822229),(1546,129757741858853),(1547,103374594950228148538884118),(1548,76774980796214072717869191),(1549,262474118076930293647676858374),(1550,2150170653798360943369593620054020),(1551,103374594950228149008785430),(1552,1697904892972613687),(1553,229256698241084),(1554,2535563670948496279326199804018734),(1555,824256599484260375),(1556,175928370511920),(1557,208915598770267),(1558,1153061709118447799),(1559,1652879341253935148),(1560,1819524075560099884),(1561,314468810091802611547632033836),(1562,1878069772278227021),(1563,1396207697866973206),(1564,193520556679200),(1565,1441182120549933088),(1566,186937646686237),(1567,238072252243997),(1568,1012738319093439253098075930628),(1569,63475284052849770200481939),(1570,1153061709319823582),(1571,186923755429908),(1572,140204712976567),(1573,186923755389005),(1574,229254953058324),(1575,1261030437128667143),(1576,945862663279975253389777682526),(1577,12619104324228105814036),(1578,93695846661227923003334678),(1579,7748648029807154386458399899836438),(1580,208915598762037),(1581,579421832443704357600170639412),(1582,153933574209544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730338,get4 s2730338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x316e007801518b5 0x9e262fc3550711 0x14f20c5c2d50316 0xc6431d453d85ba) (w 0x16dc59d4c618ada 0x1f643ed87cf0c02 0xb442d84c638f9a 0xd141aa8bee8b63)) (q (w 0x319e0e3850e98cb 0x1c4e297852d0e25 0x31a60c182d504f1 0x13c2635c5b30711) (w 0xab42f54c6d8a9e 0x157c5204c6f8b6a 0x31ce34b84da98e3 0x31d653d82d91099))) (q (q (w 0x31de41284690ed5 0x1dba63cc58d0b8d 0x319263dc82908d2 0x2572632c33f06b6) (w 0xa3c14681af0bca 0x25762af85f48bcb 0x31f626e855f0a19 0x117c23288bf18b5)) (q (w 0x1f343ed860118c6 0x16542754c5b83da 0x31fe2b6898898c7 0x2d2a06dc0db14c5) (w 0x298e3e787d1113a 0x255a0f9c1ed03e5 0x7b44fb495783da 0x26560f6899493ef)))) (q (q (q (w 0x23aa459c1ed1165 0x7b418748eb83da 0x25160f68944861f 0x3a525c1ed1495) (w 0x7b400a400f83da 0x660f68018802b 0xe1a572c1ed15c9 0x7b409d438783da)) (q (w 0x2bfe0f68afe8277 0x2c721b1c1ed06c5 0x7b45bd4b1d83da 0x281e0f68a0696f7) (w 0x2a3a56bc1ed15ad 0x7b45794a8f83da 0x1e9e0f687a695e7 0x27825fcc1ed17f1))) (q (q (w 0xe7c25e41ed83da 0x320653e884c93c3 0x1e4c3d48c7d0f2d 0x3c00d4c8382f6) (w 0x321e1818674990b 0x1b82644c8b91369 0x1b02645c00f0032 0x543724c8d8032)) (q (w 0x2df2647c00f0032 0x32125bec0b904aa 0x2612642c019002a 0x15142794c91832a) (w 0x6435d4c93832a 0xc645c24c95801e 0x7ca64bc945170b 0x3143e24c998632))))) (q (q (q (q (w 0x2df61fe8b7c9937 0x9ca01fc03f0841 0x546464c9d8b1a 0xb5433a4c8d801e) (w 0xb7c3af4c9f859a 0x328e06287cc9943 0x13ca64ecc9d0b95 0xd6c2104ca58a82)) (q (w 0xc642fc40dd81ba 0x325e64b8a2e994f 0x1f3a654c16909a5 0xc645e34cab818a) (w 0x32b623186e6978f 0x3fa657c1991475 0x92c0f9405780ae 0x2f743d64cb1848e))) (q (q (w 0xc340f94cb38f82 0x159c2c2430d8626 0xeb417489451962 0x16dc2a385d90bb6) (w 0x32de10585e0996b 0x23a2225c5af0895 0x12b437348e98472 0x92c2c04cb9894a)) (q (w 0x5464a4cbb8abe 0x322e00a8c8a992b 0x36c65ec21f036d 0xefc1c44bc5978a) (w 0x12ec53384b501a6 0xcbc24080ef0186 0x301e1a28c06877f 0x32fe05b80c30c41)))) (q (q (q (w 0x104c660c32d180d 0x2e3e34c8b8e9987 0x331630683eb09a5 0x276618689d903e5) (w 0x318e59d854118c5 0x2e3a0c7c1ff031d 0xd141a18c070c42 0x2e3e2438c0683ff)) (q (w 0x202a603c89309d1 0x143a663c0e701c2 0x2fc3b848f991f2 0x332e05f87749993) (w 0x230443183bf0839 0x2e0a1dfc3fd12d6 0x1932581c3fd1606 0x4aa038c34900e2))) (q (q (w 0x182c5b04b8380f6 0x33360ca8a1496c3 0x1432667c0650ea9 0x118437c4cd18ac6) (w 0x13445e583eb19a7 0x142094cd589aa 0x7cc36a8634800b 0x104c34a88848c6b)) (q (w 0x2cc425e4cd787fa 0x2cc606c816316ba 0x2bd2192c23d0649 0x1be257ac5b9093a) (w 0x2bd45ce4cd9893a 0x2154178890f0c1a 0x145c421490f82d2 0x336e24e8cc495eb)))))) (q (q (q (q (q (w 0x175c12385690b09 0x55c36e4cdd928a 0x33863b88cc919bf 0x218a671c4a50df1) (w 0x314a5bbc48116ee 0x22e431f8ce592d6 0x2cea673c68f0d26 0x153c0f94ce98c1a)) (q (w 0x33b61d8834e99d7 0x13b231ac9f70c69 0x33c62778cef974e 0x1432679c9c31801) (w 0x28a267ac5e90aae 0xe22514c28d05fa 0x303c36f4cf7997e 0x13b401a8ba6981f))) (q (q (w 0x2cdc561403589de 0x21822dac5b504b6 0xd4c5ae4b37860e 0x33e606c8b76974f) (w 0x8842f44cfb8f8a 0x6c60d88ae299fb 0x104a487c469121d 0x3fa571c0fd0046)) (q (w 0xfdc3a249d193a2 0x182c0a9815f09a6 0x66c1a74cff8fb2 0x13ac27683ab1a03) (w 0x1c9a681c5d90b2a 0x2d740d483531446 0x1b244ef88710522 0x452682c0d90da6)))) (q (q (q (w 0x2c2c525411588d2 0x33761f58cdc9617 0x334a683c56b1311 0x25145174cd388ce) (w 0x342e23c8b949a13 0x3342671c4ad19c5 0x16ec686c1f303da 0x11946424d0f8b2a)) (q (w 0x24cc4c14d1188be 0x24ce243835505f6 0x14424c1c05b01f9 0x339c6044d138aae) (w 0x314a68bc0d91a2b 0x1a24438863f11f6 0x34664378c538d06 0x346268dc1bd11f1))) (q (q (w 0x2c0a68cc0c501b2 0x23cc6024b03818e 0x6a41474d1d92e6 0x34864ef87029a3f) (w 0x302250bca170e75 0x214c29f4d2393be 0xc4e189829a90a7 0x1be466983f109ad)) (q (w 0x135e66a8493093a 0x1b4a30dc61b0645 0x9ec34749ad935a 0x1b4c18e8d2299ab) (w 0xd0c68c841319ae 0x2fba691c0c507fa 0x344a1afc36106be 0x1c2c431436186a6))))) (q (q (q (q (w 0x1b5c01f80fc8e17 0x18e201fc0d70c72 0xddc25d4bef989a 0x21c437681010d1a) (w 0x1b4c36488b90c82 0xff42ff88570822 0x1be2346c0c502c6 0x321a689c45f08ca)) (q (w 0xc1468a4c8785fe 0xc341ec814e9a2b 0x15041f589130afe 0x33a42ca8a089227) (w 0x255c65886629a4b 0x32c405342eb85d6 0x29e2a082eb143a 0x106423c843f0229))) (q (q (w 0x5a421f84d6822b 0x30c4192867685d7 0x23b4353818b17b6 0xb5c06286390c7e) (w 0x174069432582ae 0x1a5c19280fb0202 0x3141fe80710712 0x1214243815705ae)) (q (w 0x19445a98bd680e3 0x1be406786d30106 0x117c2328ce10822 0x1c43aa816b173a) (w 0x20241fe841908f2 0x1dc40ab82d7018a 0x14d403289c880e3 0x55c16b80c50686)))) (q (q (q (w 0x99c66881f2864b 0x135e186829b0b3a 0x16e41f583f10f4d 0x33a4692871718c6) (w 0x120454588568f4f 0x3141fe8b1508f2 0x4544164b5382c6 0x1b7c345886e822b)) (q (w 0x2fb4431870b063a 0x1c2e06c8255018a 0x55c6028a0b1399 0x45438549cd84aa) (w 0x1b7208ac9cd0ee2 0x255c09d4b9d82c6 0x2f5e15087e68277 0x193209dc4690275))) (q (q (w 0xfdc04b837500de 0x1943a3816b049e 0xb5c0ab810100aa 0xd4c0c9813b0ec6) (w 0x9ec31c86d7083a 0x2f5c15087e30f02 0x1fc2037c70b07fa 0x25e5eb82a1188a)) (q (w 0x4ee22f84651915 0xa843f8849f0fc5 0xcf466b4097812e 0x60418e859509de) (w 0xb2c4f18c090bba 0x346441e8c5319ce 0x1dd406284691a46 0x2e72326c0d9139a))))))) (q (q (q (q (q (q (w 0x2f5e06c80c507fa 0x19365eb864d1061 0xd3a622c1791411 0x254c47c8d278012) (w 0xa3c0c081a91476 0x3354604495393c6 0x26964d2841e99ab 0xf461e883c909a5)) (q (w 0x15bc1eb83d912b5 0x17d41eb8a509a53 0x1e645704d2b8b6e 0x345e0628d169a5b) (w 0x278c32081d101f9 0x218c62989a50dbe 0x3141fe80d904aa 0x34be6078862934b))) (q (q (w 0x34c61a981a91445 0x19dc07e85e50c6d 0xa3c4f1818303a2 0x339c62983090616) (w 0xff406c82551a2e 0x2f020c1c9a5018a 0x117c64a41d1981e 0x26962ab8b468bcb)) (q (w 0x4ca607c68b04f1 0x314c4a94d17826e 0x31426e841919ce 0x15842c3495384aa) (w 0x34ce2b0857e98a7 0x143a69ac44d0df1 0x15b42864d37809a 0x1f3c29187aa9a73)))) (q (q (q (w 0x2fd41d685889a77 0x21ba69ec54111ba 0x194c0c7c9e3031e 0x350645d87d29a7f) (w 0x16226a1cd190f9d 0x33c0a84d45849e 0x32ee2a48cba9a8f 0x7b60f981ed1a71)) (q (w 0x1c8a69cc5470b11 0x15843614d49877e 0x15240f94d4b8abe 0x16ec56e85e11a9b) (w 0x16026a7c5dd0b2a 0x28826a8c549040e 0x39c30a4a218492 0x70c66d851109ae))) (q (q (w 0x2c526a9c95702d2 0x268a6aac0c502c6 0x7cc186829b0466 0x209c5b0876c8467) (w 0x175c0628ac89347 0x15fa5b0c5d907fa 0x34d42fb4d578ad2 0x151c503830f0aca)) (q (w 0x1e8446685dd0a92 0x2a2a69ac5ff0b6e 0x8142c44a8b99c6 0x13745ad8b4a9ab3) (w 0x356e10584ec96b7 0x13b26aec1570ed1 0x13b26accaf71ab2 0xd826afcaf7040a))))) (q (q (q (q (w 0x10644bb4d618352 0x35962578d638c12 0x20ca64cc3111931 0x35a62928d678a3e) (w 0x16ec6b5cadd03e5 0x55c4d64d6d8b2a 0x7426b7cc771122 0x35b44198233019e)) (q (w 0xfac2dd85990f26 0x16e42a485471566 0x19c6b785dd0bc2 0xff429288251956) (w 0x158c6a942338c12 0x1dac10b89569aa7 0x4046348157030a 0x22e4320868b007e))) (q (q (w 0x1e4c41a82cb0da6 0xbcc6a941858ff6 0x35c5c74d5392ae 0x31941fe8421083a) (w 0x19c0c28410971f 0xff411985251956 0x8ce3048bbe830b 0x209411981831079)) (q (w 0x61429288350fca 0x34cc68841839aca 0x18f20c2c5d7098a 0x2c440ba41838306) (w 0x28bc2ca84eb09da 0x23a119c5410c12 0xcc017800f07b2 0x9440c084f3069e)))) (q (q (q (w 0x15fc2c48ac9040e 0x1314263897517fa 0x25dc232845f08d2 0x16a42a083fd0832) (w 0x2c7c11985d10c12 0x3446186814e977f 0x2efc699c51f0fa1 0x60c2a08b1f16b6)) (q (w 0xc34041899a8307 0x55c104874301f6 0x32543af8561064a 0x11a426284c7097e) (w 0x3143bc846508be 0xc7c10e85ee9337 0x5ac5c68c3108f2 0x6343a1861f0dea))) (q (q (w 0xc940ab858d04b2 0xb2c3af8ba104f2 0x10644cd8d4f1aa6 0x1aa43d787790f76) (w 0x1a2c0c586c91126 0x190465987c3007e 0x22e414285c50da6 0xff41a180c50826)) (q (w 0x1ed428b87b90b52 0x1ee201fc6091aca 0xfc152431f8a2e 0x2efc3db403f8f56) (w 0xfe0c187ab007e 0x82c01b81031a79 0x2bdc27584ed1abe 0x210a081c54109ba)))))) (q (q (q (q (q (w 0x20e408181838a3e 0x40e01f87bf0a4a 0x160c2ab8a1718a1 0xdc1a783ab08d6) (w 0x13b46af82f3067a 0xff426e8af709d6 0x1dc40c184810a82 0x40c2ff88571606)) (q (w 0x1efc2928839105a 0x9e2081c03f0fae 0x1044369868b182a 0x11a43b880c705ae) (w 0xff451788dd0b2a 0x183429288390a82 0x2cec2ca8af6864b 0x20e42a0846905e6))) (q (q (w 0x40c192860d0a4a 0x17be01f87d70f7e 0x2b240c08b490305 0x20e42a083fd0ba2) (w 0x1746192860d0a4a 0x16542dd8d5b05e9 0x20e42a085d11676 0x31c192860d0a4a)) (q (w 0x40c2f787d70ee2 0x33aa01fc03f0f7e 0x11ac2ec41038b76 0x58c5f643258a9a) (w 0x17be02c80fe8ba3 0x266e0b180671245 0x209212bc25711c1 0x40c2f04a178a4a)))) (q (q (q (w 0xbd2081c9570bba 0x70c18942f58572 0x19c0ab87bc8627 0x153c65b8a148f7b) (w 0x2b2612a8c04942b 0x102a081c4690205 0xb24056c0ad08b2 0x2f0a164c26712c2)) (q (w 0x180445f44598942 0x5c63068170917f 0x21aa4b0c17f1889 0x12ac1c3486b8662) (w 0x298e2e28a62870f 0x1f62581c5ff1969 0xcbc6324b5b98b6 0x2efe2b58d289743))) (q (q (w 0x2f121afc32f06bd 0xc242da40038006 0x2f0e3068cdc8b6b 0xfa0ffc32d03fd) (w 0x36466f432d853e 0x294463f8b7a978b 0x2eee0338bba97db 0x288c28582b30465)) (q (w 0x18dc4388b5d06a6 0x1fc44dc84dd1776 0x342c69742b387fa 0x2c042db806701b2) (w 0xace1598aa70bfa 0x2e5417e847916f1 0x1b242fe85b70eee 0x179260ac3fd0fd6))))) (q (q (q (q (w 0x10f44a288d50f12 0x16a4593856b0ada 0x17f460a87b709ba 0xacc3d687c30ef2) (w 0xace01f8419065a 0x15b6423851f0f85 0x3641fe8b9d104d 0x294443986d08bcb)) (q (w 0x17445b984790c6e 0x159c68446d181b2 0x16dc51384791792 0x17f40d786d10f1e) (w 0x6bc3688519104a 0x2c5228cc5fd0bca 0x13f439b45e587fa 0x2bfa513c1630da2))) (q (q (w 0x147c3f34aff8622 0x2ebc0ab80f8973b 0x36458b8519095e 0x17f41fe85c500ce) (w 0x1d7a07cc56d173a 0x1cdc3da8157082a 0xd642fe85b7144e 0x15b407c87b90f5a)) (q (w 0x3e601f82b3065a 0x1504119827f1691 0xa7c5ce8b010567 0x20d4511883e865b) (w 0x6a420983531742 0x1fac14880db16ba 0x121445c887310e2 0x2c5c69786390c6e)))) (q (q (q (w 0xcb418280d91776 0x1eb206dc3fd00ce 0x105606d832d853e 0x1ed428cc4810ba1) (w 0x32522b6c41501b6 0x18b423488e719b6 0x335c47e81530ebe 0x1eda2e8c60b0686)) (q (w 0x105406d85d10566 0x146420a456d8ada 0x17842a087b68a33 0x22e417884690fd6) (w 0x2d740ab86d70ebe 0xd6420a83fd0e6e 0x1ed4305856d0f72 0xfc07c80db0a32))) (q (q (w 0x3e632687da81b7 0x17f43ed8bd71061 0x1f4427e86d0882b 0x58c39b8bd70fb6) (w 0x294417e8cd48a33 0x1f34418870b08f2 0x105620a83fd0a32 0x17742f085bb1a99)) (q (w 0xd3c279451992ae 0x174606c8d148adb 0x1f7204bc517012d 0x25c3f288bf0276) (w 0x17f42d4843d095e 0x25e15084190fe2 0x16a45eb85fd0fb5 0x4ee20c84af087a)))))))) (q (q (q (q (q (q (q (w 0x19363e68d231049 0x1b24438837916b9 0xff41a187eb000a 0x31dc46a400581b2) (w 0x1f3c6a189cd0596 0x1052326c64d107a 0x4ec06c87cd12a6 0xb2c45089a2882b)) (q (w 0x36468c89cd12a6 0x3e42db85c516b6 0x4ec32684150c16 0x25e06d8097000a) (w 0x3e60af80650201 0x281422f85611915 0xfdc1278b8d02e2 0x11e407c874702d6))) (q (q (w 0x16a421e84af00de 0xa843e287e70c12 0x1b4c32085170832 0x1622037c3fd0fd6) (w 0x355209dcd03048e 0x351220ac3fd0902 0x3e43a3864d87ee 0x182c13d85410c72)) (q (w 0x1f143f284150fc6 0x1be03783fd0542 0x16a40c28ad70f4d 0x104a0c2c60b0efa) (w 0xff40e8827b86fe 0x61411941d181b2 0x1f443e785c5113a 0x1f3c3e68d0503a2)))) (q (q (q (w 0x1744002830519f6 0x25c1fe806f050a 0x1606d82a301b6 0x3362037c5990535) (w 0xec465240978926 0x34d45b08a8b0302 0x20e42a087dd0bfe 0x16dc62488430a2e)) (q (w 0x2d4a06dc7d710ae 0x20b406d84810d1a 0x135a06dc0050fae 0x2a0c0ab8889019e) (w 0x1d543b8807107ee 0x6f430680f905d6 0x145c36988430c82 0x1e841fe84190fd6))) (q (q (w 0x145ee88571092 0x5ac07c875480e3 0x33c36989130c82 0x338444880970df2) (w 0xbac3d3845f08ca 0x36c03888390c1a 0x1f5c3d083fd0832 0x20b2038c005007e)) (q (w 0x2f5c08a88570c02 0x1fb206dc0050ba2 0x143eb80db00e2 0xc3416481f280e3) (w 0xc4c5cf89451ada 0x1c206dc26109ba 0x17144874115853a 0x7460ab8771030b))))) (q (q (q (q (w 0x454175c5250f7d 0x36a08ac0050fda 0x210c5a481a3198e 0x1e8420c87bf0a3e) (w 0x20e42a087ed00e2 0x1c414e8005022a 0x276206dc0050fda 0x1fd208ac30d146a)) (q (w 0x36c42b80d9060a 0x215c2408313800a 0x335a20ac005105a 0x21cc4388a65171e) (w 0x74424288850c6e 0x202442484190626 0x215c06d830500e2 0x251206dc415000a))) (q (q (w 0xfc4588857f0ac6 0x2d2427581a3069e 0x7462a0860d09ba 0x16dc6308aff0eed) (w 0x289442d43138bfe 0x1e841fe83131086 0x1056002807101b6 0x210c28b8c971071)) (q (w 0x1e8420a8479172a 0x1c406d85ff0b6e 0x29c44664005800a 0x36e48a863680e3) (w 0x274220ac56903e5 0x209a2e8c06302be 0x1b46412868d8a2e 0xb92385c51f108d)))) (q (q (q (w 0xc8c11d823f18de 0x75a39bc1631852 0xa6c30f81a915b2 0x22ac06780f101ae) (w 0x1efc0b188091092 0xc043f682610302 0x2a1439b82fd060a 0x1a9c334873f05e2)) (q (w 0x2fc05b83bf0fae 0x171466480c3018a 0x212400280b107fa 0x20e2078c4810f7e) (w 0x3c442b42eb85d6 0x1d72078cd63105a 0x338c6534669817e 0x2bbc2b287a10c6a))) (q (q (w 0x1e8418981828e6f 0x358c3df80f1007e 0x13742b58b2681e3 0xbc40188aa08ebb) (w 0x2642018c60b08d2 0x1e9e0588031017e 0x1e9c3fac0bf0ebd 0x3c400280b10062)) (q (w 0x24f41484031807e 0x147c0e8876c8f4f 0x1adc3fa8669017e 0xc401f80f1000a) (w 0x60a175c2eb0063 0x1efc3d0803f03a2 0xc601880f105d6 0xfe6148b790d41)))))) (q (q (q (q (q (w 0x33fc3a28641110d 0x2d7426083f70dbe 0x64c2b18353140a 0x145c3e88519048e) (w 0xff42e28cab1256 0x3643be897508d2 0x182c01882a11936 0x3c600280c51ac6)) (q (w 0x11a42e2889d0275 0x25d43be810309c2 0xc406280f10c16 0x1f3a078c0051ac6) (w 0xa8c07841038a2e 0x2c0c39b40f18062 0x215c4548adf0bfe 0x33243f68cf905e2))) (q (q (w 0xc43d08005053a 0x3140024031905a 0x4ec01887d68277 0x151c56b403181e2) (w 0x3c409d87d683a3 0x10640c28cc88277 0x4ec01880f1000a 0xc645c8890800b)) (q (w 0x14078c5a50e3a 0x150426e89668277 0x149c48087b7152a 0x61600283fd0a42) (w 0x176a175c5270fbd 0x157c18785491aa2 0x1ade2db85ff0eee 0x252c0838d610bd9)))) (q (q (q (w 0x1c6c44988710902 0x1cde29387c2820f 0x2e8a3efc3ab069d 0x13742758889867a) (w 0x22a62a0800507fa 0x1ed2083c305020d 0x2c645a448cd8a4e 0x32ec18748d589ba)) (q (w 0x7b2487c5ff0eee 0x12940f6ccb1130e 0x157c5ca83110a16 0x244e2db85ff0eee) (w 0x157c489817b0a19 0x244e0c280050e72 0x32c40f985490e51 0x17fc3bb811d0622))) (q (q (w 0x5fc0c280050e72 0x5fc40043119226 0x14544234729921e 0x14840024777907a) (w 0x243e28d88329003 0x244e00283111002 0x17b246bc8d7104d 0x16742ab829b05fa)) (q (w 0xd4c067850f0a22 0x21c4449894b083e 0x148438d88250902 0x107e1fe81bd0b4a) (w 0x148441281070fc9 0x61420f83fd0b4a 0x1042083c0051226 0x1c7445c83fd018a))))) (q (q (q (q (w 0x1440087cf0b4a 0x296c482441f9152 0x22a628d88269003 0x1f42489c1811949) (w 0x146c3f349158a36 0x2454062813a927b 0x1ce220fc005083e 0x115464747298e52)) (q (w 0x2b945818a0707ae 0x1e5e56f85ff0f2e 0x281c1eb84551565 0x14543c98ae51606) (w 0x2ef42ff8adf0f2e 0x98439484df0eee 0x1c943208b308a2b 0x1c8c460871b10e2))) (q (q (w 0x2f8c394c3fd0b4a 0x1428a831111ae 0x2092188c41f030a 0xdd44a545158a42) (w 0x1c6c32088710202 0x58c2d289050e4a 0xa740c2437587fa 0x33e45f14777883e)) (q (w 0xc4408388d70eee 0x22246524107800a 0x107c1fe80050332 0x7ca083c185020e) (w 0x243a188c94514de 0x2e9c3c347978a42 0x22260f7856317f2 0x14257852118ed)))) (q (q (q (w 0x280433448d7817e 0xc42334c0b102f2 0xff446b82ef1112 0x169438d88710c1a) (w 0x19a40028777030a 0x1e5c20f81070276 0x14843c94005800a 0x64007833a8277)) (q (w 0x28bc5e18669802a 0x282422f84650b2a 0x140cc89611a4a 0x61420f81070c1a) (w 0x41e2ca85dc800b 0x62c13c818d0de9 0x63642e80fa8317 0x1eaa20fc2530535))) (q (q (w 0x8a40f947778a4e 0x2954613832290bb 0x204616b881102ae 0x1bee19d83370df5) (w 0x19d20c5cc9f0315 0x2fb2444c2cf05b6 0x235e2db8601093e 0x16942ab8c111841)) (q (w 0x30dc06c8893116a 0xca2487c0d910e6 0x254e16a827903ee 0x33d24b3c5190ec5) (w 0x2e324c8c5950b56 0x5b45c649a382d6 0x17be06b85ee939b 0xcbe19783311295))))))) (q (q (q (q (q (q (w 0x62198c15f110d 0x299c54f48878222 0x2b4a4a5c4b50976 0x150446a49d18cee) (w 0x280616b876293b3 0x143a502c595145d 0x12445ca4a079a3e 0x289e1f7874c944b)) (q (w 0x3334658866303e5 0x198e2a085950b76 0x1bc251ac25b17c9 0x2cec46e8b1f0b2a) (w 0xe6c19c46f18a82 0x296e24d8d068737 0xc3a177c2ef0621 0x13d448043118412))) (q (q (w 0x79c124807c94df 0x29c64448bf080fb 0xc0c11dc23b064d 0xc1c11d4a7194e2) (w 0xca40b784bc8477 0x92612481f282df 0x214252cc05f14b1 0x20403e4a8b9546)) (q (w 0x179c112855c80fb 0x2a561f183888abb 0x62e30f87030315 0x281e1a9841b140d) (w 0x1e5a289c5950a25 0xb2c0b74a9f89ea 0x17fc2db8541145e 0x1c8c46087250d52)))) (q (q (q (w 0x2a865cd858682df 0xebe1d783ab09d5 0x211a408c0bd1021 0x156c2f44aa38a36) (w 0x2b7e3d1888895a7 0x1c82572cc571841 0x196c32f86170f46 0x196e182890e8c2f)) (q (w 0x1eaa32fc3b30bbd 0x1e8e3e887218a3e 0x243e122861d0cf1 0x1eb257fc5250f69) (w 0x11b2581c7c3060a 0x149c3dd4b1188a6 0x134a403c807162f 0x2a9c41a4b1982da))) (q (q (w 0x1fa415087bb0a4a 0x10ec1954aa790a2 0x212440388348657 0x1fa4428883f154e) (w 0x2a9c2908848900f 0x1fa2403c807107e 0x21e43964aa781d6 0xbcc0ea4b1f8e3a)) (q (w 0x6434f4b278a9e 0x1284598c015001e 0x2c9c18780a51a56 0x22e461e876f064a) (w 0x20d4080863911da 0x180c3cd852500ce 0x21342db80c502c6 0xa7c3dd87d3138e))))) (q (q (q (q (w 0x146c4244b278542 0x206c4288b2716a7 0x1a7a593c8070fd2 0x2dec2328015001e) (w 0x16dc3cd8bf30e92 0x2d4a5adc49714a2 0x2d6a5a9c8290876 0x180452883d3062a)) (q (w 0xc5651984971312 0xa74424851d0f75 0xcac4244989853e 0x1cb439888ff0b4a) (w 0xc5442689890fa6 0x20a4297852916a6 0x206c5938aa70fd2 0x3ea18ac80710a2))) (q (q (w 0x190445c8101111a 0x200c2d287250e3a 0x201e2578c7b017e 0x201c1a280611285) (w 0x2fc4958849100f 0x54c2578c7b098e 0x1dbc05f80f8898f 0x19040b581690ea6)) (q (w 0x10ec42485a50e4a 0x183440d84c7099a 0x55c40344c787d6 0x10ec63d8849017e) (w 0x18342638495198a 0x2db224ac4af1036 0xf3441a44c78876 0x146c29087bb107e)))) (q (q (q (w 0x158452043cd8a4e 0x13340b484748ea7 0xe2c1f5860f09aa 0xf34424843b072a) (w 0xf363f4881b092a 0x11d629282a10f75 0xbf42f488950e59 0x167c14f829b0fa6)) (q (w 0x1a7c0768bcf000e 0x2fcc295852f0a52 0x9e40c084ee800f 0x1a2c14f87d3018a) (w 0x1f4c39682d90e6a 0x166c598834d053e 0x1c07580ab0e92 0x14a421d8475106a))) (q (q (w 0x2c5a003c84d0a5e 0x31643e980ab853a 0x1fa42d2871d10f2 0xc540038849109a) (w 0x1e1e687e91036 0x2cc2076c36f0871 0xbba23ac45f08ca 0xbf414d81c30c1a)) (q (w 0x169438d88930bd2 0x984295852f0f36 0x125428e883e892b 0x11d414e87bb01d6) (w 0x168c0e782a888eb 0xd1401d80de892b 0xc7420b80fb0202 0x94c35c82750802)))))) (q (q (q (q (q (w 0x22e434588030a5a 0x14ac29785e90e3a 0x1c6c44987250c82 0x11d43e980c50b4a) (w 0x206c18a83cd000e 0x146c41f44d58fd2 0x135414d869f837a 0x17a417e84950f76)) (q (w 0x3ac2d2871b1126 0xc54295852f08ea 0xf3400387e91036 0xf342638848879b) (w 0x206c24c881b000e 0xa7c0558848800f 0x167c22084328157 0xbf42d1869f0536))) (q (q (w 0x11e4295852f0bd2 0x1c6c4498a8b01d6 0x1c58b85e30b4a 0xc563f483151036) (w 0xb2c1e6c9290821 0x18e411988ed1172 0x19c2928101106a 0x1f4c06282a10f76)) (q (w 0x58c3e989c7109a 0x2ac18a84759092 0x1e3f480071052 0x1cb2055c1ab0359) (w 0x183c41741ab8a72 0x1ce1d38072835b 0x72218ac3a50a7d 0xe96286850b00a2)))) (q (q (q (w 0x31c13a88b70b99 0x23ec67243a785c6 0x148440b44958c7e 0xc6e11a831a89ab) (w 0x2bda34fc0050f95 0x2072106c4ed041a 0x541b7479b800a 0x8c20b48038792)) (q (w 0x1bdc32080c30202 0x142a403c6ed1172 0x1072446c56b06ca 0x3ea1b0cb1b06c2) (w 0x27aa00fc0ff003e 0x2a6245bcb5714fe 0x2bf407d81010076 0x13bc01781de9313))) (q (q (w 0x14463e4a338336 0x8c4354a5198e2 0x40420b84110076 0x29fc6124a8b81f6) (w 0x2a4254cc87913f2 0x2a9e52285a516be 0x96c57ec03d17c9 0xa34148801f01fe)) (q (w 0x277c5328641154e 0x291258bc5a50e4a 0x227c53b4b2782c6 0x2cc62cf8430913f) (w 0x2d4e19b83390861 0x2c6a5adc0050fc1 0x181461649a5934a 0x16340d584f296bf))))) (q (q (q (q (w 0xb6413c82750302 0x238e16c88e28357 0x143a5b0c9790f65 0x32125b6c17b02fe) (w 0xd3a5c7c4a70942 0x13bc27683b3001a 0xfcc26743b382f2 0x5ec00988f8899f)) (q (w 0x1b8c24448f982fe 0x2e6e18288b48dc7 0x2e9e2db85ff145d 0x5fc0bc854109e1) (w 0x2ebe1b7845889e3 0x17e42cb856501d9 0xf241b740ed8bee 0x5fc0bc8536977b))) (q (q (w 0xc261848ac282ff 0x1c7445c887913e5 0x1a145ae45378b4a 0x1e0e07587828d0b) (w 0x4521e8c3d10c29 0xb7464349f381d6 0x2f3e2fe8a689587 0x2994146805b1469)) (q (w 0x186449d80ff003e 0x2dc061861e803f 0x28d603b812a9277 0x2f761fe8bef1775) (w 0x142a5f1c5170dc9 0x16542de85bf03da 0x7b63038b950abe 0x2d1a2dfc58b0841)))) (q (q (q (w 0xec432f4bed8b36 0x31c486465f8b2a 0x243645c88ed180a 0x2fbe3ba8ccb14a9) (w 0x1a161fe868510dd 0x2fce47688791939 0x1d4a538c61f14e1 0x83c0b94bf986ca)) (q (w 0x13aa0b9c1e7040a 0x36c07f41e78a86 0x10c206dc05b036a 0x2b82102c50b07ae) (w 0x7f43fc4c119a6e 0x9544714c158402 0x35c02b8244984b 0x19d4317861f0cf6))) (q (q (w 0x15e19483230436 0x4b609682f70269 0xbde5d28d011695 0x9e40d584e71079) (w 0x1c7419e868b10f2 0x215c2d289050e4a 0x6aa273c2d9018a 0x1c9438e868b10f2)) (q (w 0x1bdc61f86ec8c5f 0x13741b68a408cf7 0x55c05e898a86db 0x181c54e4c2d84aa) (w 0x30de5e6853e953b 0x1f5a567cacf11bd 0x30fe37788ff0b4a 0xc5c06f803901d9))))))))) (q (q (q (q (q (q (q (q (w 0x180c58382a5050a 0x1f1c25580cf0832 0x214c2e34c45839e 0x31143ed85ad0476) (w 0x58c5ab8a7f0fa6 0x10f448d80a10a4a 0x201c3548641187e 0x22e40b184af0dee)) (q (w 0x2c3433a40a190f2 0xe542394c3f8476 0x120458244738716 0xf2c1d68c84960b) (w 0x155c5d443cb889a 0x311628b87d09753 0x2f3a624c3b109e5 0x315e34f87c5062e))) (q (q (w 0x1ab262cc1cf0549 0x23c41a780550012 0x13cc26e833d0762 0x81c62c87ab199a) (w 0x315c142811705ea 0x7542f185a31136 0x312464246ad8fb2 0x1ab40528d2b0942)) (q (w 0x168c44d869f0bfa 0x2f22356c7d90bc6 0x118c64284a70ae2 0x1ab43b0832512ae) (w 0x1df42d1889b03aa 0x1a7c2fe85b70bc6 0x8d452546ad8fb2 0x153c5c780a51792)))) (q (q (q (w 0x1a7c2fe877d0a9a 0x8d40f94c498fb2 0x2945e482b918af 0x11ac17a8bce814b) (w 0x1ab410580a5171e 0x1f6434f877d03aa 0x31242f185a31136 0x29419587cc814b)) (q (w 0x1a7a052c7d90d3e 0x31120eac7d90656 0x2943e784ab160e 0x7543e687d90d3e) (w 0x7562318c84814b 0x2c8a105c0050fb1 0x40a17ac07907ea 0x1f643be89570466))) (q (q (w 0x321405381028d5b 0x321244dc77d08d6 0x29c63185890756 0x226c28b87cf113a) (w 0x1df44a786ad048e 0x82c3e587d90c12 0x11bc38b8102814f 0xe2e257838b07de)) (q (w 0x3212356c3f51a71 0xe2e12786ad0716 0xa6238bc5171139 0xe545fa858117fa) (w 0x12bc12786ad0716 0x284407c429989ea 0xa643a2838b87ce 0x182405389750e2e))))) (q (q (q (q (w 0x29e05287d902c6 0x2b1407480e316a5 0x2b343568c848533 0x226e37b8b6e8e2f) (w 0x19f238bc24f0e2d 0x30c44ec0d517c2 0x3fc120823d05ca 0x30a41918a6501f2)) (q (w 0x226c35489df0c82 0x253c38b874500ca 0x1f643e987c7022e 0x298a120c7d1039e) (w 0x1c5e44c8b4f067a 0x12dc53b8b0d1111 0x1bb461483231872 0x22e435489df1126))) (q (q (w 0x1d8438b86d30d92 0xa843e283050482 0x1f1c05381630c12 0x2943ed87d90fa6) (w 0x1c5a052c20b0f96 0x1eac03387d9135a 0x1eac28f8159014a 0x29e3b08975014a)) (q (w 0x752105c0eb0f89 0x15842b1851908d6 0x29433341d58efa 0x29c30481d516a2) (w 0x3ac15240a78fb2 0x1eac0538d3283ab 0xfc464240a5814a 0x7e419140a787d6)))) (q (q (q (w 0x1f3426387d88483 0x2963ec869f014a 0x315a263c49909a1 0xae42c485870422) (w 0x1c5e5188b4689a3 0x26a244dc0ad1431 0xf424d4c4790902 0x1374520850d00a2)) (q (w 0x1434028867087a3 0x1a5444846718a16 0x2d2a448cbbb0d2b 0x63425e49ad8a86) (w 0x24d649a80fe831b 0x28465368b6b06dd 0x10e2518c0e30035 0x16c4e14a6d81d6))) (q (q (w 0xbdc3d54b2380c2 0x24543d885270a82 0x1f325a9c3ad05ef 0x2cbe3e68163165e) (w 0x2dbe6388a510c29 0x1e745e4c5ad0e3d 0x29c0f684610fb6 0xf2c3be85270f56)) (q (w 0x2cbc48a8b530fb2 0x2cbc2d487d6965f 0x131426485a896a7 0x132659787d70f9a) (w 0x1f1405b8a910701 0x33c07580fb1236 0x11661a9835d08b2 0x2f3e381821917cd)))))) (q (q (q (q (q (w 0x2f3c00f80d50701 0x1eac15087c514ca 0x147c3eb87d30f8e 0x2c1c04287d108b2) (w 0x201c45287cb07f2 0x12bc1ca85f30aae 0x1bf432089df075a 0x29fc19386ef0dd6)) (q (w 0xbf4376887916ae 0x1aa41e584510bee 0x2d4c1ee84bd0dee 0x2cbc3eb80a50992) (w 0x1f12042c4c902c6 0x155c27483818542 0x1f6c2d6824f0b02 0xd1c5364451814a))) (q (q (w 0x19c050833f054a 0x171c29c84510f56 0x1bbc43c88930d66 0x12f41fc86ed0dd6) (w 0x12bc1d683cb07ba 0x1f6c2d6844f072a 0x13240b180a5010a 0x2bf2050cb2f0fae)) (q (w 0xa4407f85e9043a 0x1904449832714ca 0x1bdc37586a913be 0x7416e82d1097a) (w 0x1f141cc83051242 0x1d2406780eb01c6 0x1f4c3e380a116d6 0x16b41e583dd0efa)))) (q (q (q (w 0x1f5c05280850fb6 0x28659784c902c6 0xfe2228c48110c5 0x33c0a581510112) (w 0x224c43082fd08a2 0x120425c86eb10e2 0xf740b180a10f96 0x132425783ad0796)) (q (w 0x2143ed8453072a 0x11b459787d7014a 0x17141d684c9095e 0x21659787d7014a) (w 0x2861e7899708e5 0x114c0a880890295 0xbf40508c8507f2 0x180c3ed848110c2))) (q (q (w 0xeb41e5891b019e 0x190404284af0b8a 0x12f437588930dee 0x294264816307ba) (w 0x1f42044cb2f0fae 0xa843d540a18206 0x1f1459787d70112 0x12044b288d08113)) (q (w 0x29426483dd13d2 0x2240428b2f0fae 0xeb41ca846c8113 0x59c20682988297) (w 0xdbc06780fb0162 0x169c5b584310e92 0x12f437b86410efa 0x7c10e832686df))))) (q (q (q (q (w 0x3ac3e2830509d2 0x16b43e987c7019e 0x224c37b86a90dde 0x87605284bd0dd6) (w 0x11c451e82cb06dd 0x1bb443c845307f2 0x21430187db097a 0x52c642844f07ba)) (q (w 0x2942e284c9095e 0x2cbc3eb83ad0796 0x1b62042c0890f96 0x13a4146898d0b22) (w 0x212044c5ad060a 0x1772042c4c902c6 0x32120a5c5df0aea 0x1f6a1b7c4a30952))) (q (q (w 0x129c36343cb8956 0x9420943cf8aca 0x103a012c191068a 0x15742f54191867e) (w 0x10363d887d687f3 0x27ca218c5c5014a 0xf7c259445182ce 0x1ac53a44538906)) (q (w 0x30c435840e88b3 0x12e6660840e88e7 0x252a264c0e91461 0x7e458b455d961e) (w 0x2dec11a89388d8f 0x116237ec5b70bee 0x1f6a22cc24f02ce 0x24a44b9486b925e)))) (q (q (q (w 0x22e437b868b018e 0xb0442e48a58dda 0x24a626e8ccc91a3 0xce01983b5069d) (w 0x81e15c820710b9 0x258c060802111c9 0x23960ae8b8090bb 0x188a493c409124d)) (q (w 0x8d414d4623852e 0x143a11ac1c31456 0x101c00884dd0f32 0xb2413f8cf08f33) (w 0x101c2cb800b09ba 0xa543cc850c8017 0x1852005c4dd0016 0x143414d83d301ca))) (q (q (w 0x168416180110a1e 0xa5626e82610016 0x188c164c2810069 0x13740058a19052a) (w 0x84401a82828017 0x261214ac19f09da 0x28c11a81f30502 0x1374005801704c2)) (q (w 0x13b410882828147 0x38411a4211833e 0x2c051821103e6 0x2e13084dd002e) (w 0xa0c0f9840b146d 0x185401a8545072a 0x28e00481a309da 0x35b40a58ced09d5))))))) (q (q (q (q (q (q (w 0x13c11a89450a82 0x9840e3850f0a1a 0x1b12070c4dd173e 0xa7400580e1030a) (w 0x52e0bc8ba481c3 0x1c6c4498bb11199 0x2dd20c2c29d0b4a 0x614416848102c6)) (q (w 0x21e456788e0830b 0x120c38e82dd1172 0xc04183871f08fa 0x58c5ac8b750b4a) (w 0x206c40f87f3102a 0x215a0c2c5ad030a 0xa740c287c30a4e 0x8460a587a4830b))) (q (q (w 0x28ac2b786150a1d 0xd414189450386 0x137407080090346 0x35241ba40e184c2) (w 0x20bc240884d0b4a 0x38442a88591042 0xcda070c1850422 0x28ac0bd81c70146)) (q (w 0x98426e850d0a16 0x6162af80a38016 0xa5613084dd0529 0x13ac2ba85770999) (w 0x1154227838f069e 0x38416185a10816 0x13c14f829b087e 0x98426e81c70a1e)))) (q (q (q (w 0xe3e05185570016 0x1aec14f85271015 0x2c1c786fb0817 0xe3e14a818503e6) (w 0x3c22a844f0999 0x15842ba85770b42 0xa0c070843f057a 0x13b401a829f069a)) (q (w 0x6141c781a309de 0x155c13084dd03e6 0x143a070c2950146 0x70c2b78235127e) (w 0x28c13084dd01c2 0x2d64613891681c3 0x8441a9829f0f42 0x5ec641878b16da))) (q (q (w 0x1384051855701c2 0x319a051c26109ea 0x158400740e186d6 0x4120bdc335069a) (w 0x102a0c2c5a50e22 0x26c40bd84ef0346 0x2db40e1829503e6 0x9842878b690a16)) (q (w 0x137405180e10016 0x3c4d88d6a82f7 0xcdc0d184ef069a 0x3840058261052a) (w 0x28c0bd836509ba 0x25c2005c4dd0766 0x143d940a3880a 0x5ee0cf8c6c81c3))))) (q (q (q (q (w 0x70e34380c70525 0x2d2a108c005103d 0x112a11ac3b9076a 0x984154429387fe) (w 0x21e45ef42958536 0xe8447042a98e3a 0xca419185cf0436 0x2e921c7cb5714fe)) (q (w 0xece2a08b4b167e 0xed6290851b1905 0x275a205c3f71631 0x85c4f5444b82da) (w 0x32f4147444f94a6 0x11cc20b4455851a 0x300c44f8c2e88e7 0xc840fe85c8899b))) (q (q (w 0x89458d41fd85ba 0xc865578412844b 0xff406c896d0521 0x1726086814c8a1f) (w 0x1ca311c49f1971 0x11a44e640738406 0x1b162ff8ac68d0f 0x812331c9610cc5)) (q (w 0x81c268420586ca 0x70e17181c289a3 0x45237dc52b13a1 0x90c2e8411582ce) (w 0x1c461818aa68ba3 0x18a20b0c1610715 0x35406d438b817e 0x18a60b28a1a81b7)))) (q (q (q (w 0xe3a38fca7d116d 0x146c422438f94fa 0x14b46a087e88f33 0x3143ec47f38a5e) (w 0x16944dd862e9037 0x2fcc29c86548c5f 0xb6443c833d164a 0x33c20f86b88cab)) (q (w 0x2d6448b871d05fa 0x107e1fe85a50b5a 0xcf40678c9309ad 0xd4c0de8905122e) (w 0x22de00287a516d2 0x30d4296833318e5 0x2f5438e85ad083e 0x21c420e84871126))) (q (q (w 0xcce1fe85a50e36 0x54007833718e1 0xe92296c6c30032 0x23362c1850d044e) (w 0x24fe30385bd1449 0x252e23084931951 0x1c724b0c51d1089 0xa7440d496593f2)) (q (w 0x233e16e88ce92db 0x14324b8c49f03d9 0x25ce2ca86d5044e 0xfc429685211565) (w 0x157c49f820907d6 0x7a60f486070bc6 0x12440ef85730bed 0x24007802f0b7a)))))) (q (q (q (q (q (w 0x16241f583f1069e 0x92c2a28c93032a 0x181c0f489010f2e 0x26161f583da83d3) (w 0x32624cbc51b0ed9 0x291c0f485e3076a 0x127c30385e3076a 0x12c48849bb83d2)) (q (w 0x1ae2025c615002a 0x33ba389c71318e6 0x244626e8caf0332 0x1ff41a98557083d) (w 0x2e4482441f96d2 0x107c3f983891982 0xd8461a83c5090a 0x9642c7858d07fa))) (q (q (w 0x224c438871d1206 0x22da4e6c5a50e36 0x27343f788b792da 0x24440df8039000a) (w 0x139c42c496d8012 0xccc45b44e7800a 0x2da43fe83530aae 0xcce27084f5000a)) (q (w 0x2fec1b084850d2d 0x1ae4438889309b6 0x1c7438d8c35116f 0x1fbc3f485ad0b4a) (w 0x139c4b683330002 0x13d41fe85a3000a 0x22da199c1bf09c2 0x1c7438d8c350fe6)))) (q (q (q (w 0x13d41fe85ad0b4a 0x7fc48244e78002 0x9543308b7d0006 0x277c38e82850002) (w 0x1c6c4388bfb0e4a 0xe22001c3fd0b4a 0x1a6445d85b30322 0x22e44388bfb0006)) (q (w 0xff42d2871d0e36 0x40e784e10072 0x139c002884d050a 0x24440df84e109ea) (w 0xccc14282550012 0x19544fc40039376 0x169438e81ff85b2 0x1400188590667))) (q (q (w 0x97425c40039376 0x1c4c26d841f0f8a 0xd845fd84850d2e 0x22e461a88711126) (w 0x16b42d2871d0e36 0x1f4c3ed87d90f8e 0x140df89110006 0x2427a89bb07fa)) (q (w 0x3062001c4e10072 0x144410b832702a6 0x155c29586fb099a 0x13d418284e903fa) (w 0x1c4c12d85ad050a 0xf1461a8479090a 0x13d41fe85ad06c2 0x21e435482850002))))) (q (q (q (q (w 0x1c6c44988710e3a 0x107e2d2872513be 0x107c26dc5270f81 0xc27089bb000a) (w 0x13340f88326883f 0x247c23c852b04b6 0xc1417d84e903fa 0x6a40268049038a)) (q (w 0x1aa427a89bb083e 0x1c7443c872513be 0x21c444983c50b5a 0xa141fe85a50e36) (w 0x126002800309b6 0x149c3d6800b0f55 0x1431784da83e3 0x29ec1c4441f83e2))) (q (q (w 0xfe435c848504e2 0x240c05c870f0d32 0xf1402481f1083e 0x21e461a88711126) (w 0x16b42d2871d0e36 0x138401c84f507fa 0x1cdc002800309b6 0x1ec2001c9bb0006)) (q (w 0x126175829d0552 0x33044e180c31209 0x1c4c024878704ba 0x148441a87fb0d7a) (w 0x1c7461a803909ea 0xd8424283c50b5a 0x169438d889310e2 0x6fc00287c907fa)))) (q (q (q (w 0xc4dd873905d6 0x26c24284b88007 0x20d41fe8917083a 0x1c7445c8b7f0a42) (w 0x1c6c4388893078a 0x1f244dd87390b4a 0xfe2024c3fd000a 0x26e3878389090a)) (q (w 0x169438e80490061 0xd6c06b89168063 0x1fa2018c0310093 0x26a05cc7bb1a36) (w 0x7c468d8001197e 0x106405c80f1018a 0xf1429384dd09ea 0xff438d889310e2))) (q (q (w 0x169438e85ad186a 0x12401880030cb6 0x2d72024c5a50e36 0x1f0c68d87f116fe) (w 0x22e443885270092 0x10642d2871d0e36 0x137400189bb07fa 0x31ac04d40498062)) (q (w 0x169432d871a8137 0x346c3f789bb10b2 0xc426e841909b6 0xe00280490006) (w 0x26c06e8cbf01e1 0x16b438e8c350ffe 0x21c444983c5107e 0x1e641fe85a50e36)))))))) (q (q (q (q (q (q (q (w 0x146c0018aa3000a 0xaa448a40319376 0x2404018893d053a 0x2a8c00287990b4a) (w 0x172a001c0031376 0x1440b40318b5e 0x16b40fe8ab48093 0x1cec43c87410d52)) (q (w 0x3fc06a8cbe8173 0xe2459180d78202 0x20aa078c483161e 0x18402d8621197e) (w 0x36445541bf81ae 0xb8c44b427182c6 0xabc156828c8553 0x541b48752855b))) (q (q (w 0x13a2157c4dd03ce 0xd860ab830515ce 0x68c0cc87df1199 0xda65a58b4909ba) (w 0x13f427d8b3d16b9 0x2fc45618326878b 0x17bc442893b15b2 0x3f21fcc6410d52)) (q (w 0x2aa02fc05f0186 0x96c2c6828703fa 0xfdc56a441f84ba 0x136e22286e28973) (w 0x2062273c4990d0d 0x5a426344fd800a 0x13f421d860b08d2 0xfc46628c8e898f)))) (q (q (q (w 0x33a43cb45b388d2 0x183426985b30b72 0x126423484c71086 0xa42263c4fd02d2) (w 0x4182828d083e 0x32440f9441f850a 0x99e2ce82670b67 0x532310ca3319e1)) (q (w 0x324085812b040e 0x1e6451187c88c5f 0xff44588bc08cab 0x19841bf80fc8cc3) (w 0x1b7c32082a31036 0x21621bfc3fd1782 0x21143498b6312e2 0x36440d837f092a))) (q (q (w 0x1f643f7842b1042 0x1e943e082a30542 0x6b60d685a886ff 0x514165880f0125) (w 0x1e43bd84670272 0x32343ab877307e6 0x2c40a9815f02ae 0x2eec07f8493093a)) (q (w 0x19c5bc86a10c6e 0x127c42c830501b2 0x21120a2c37f08f2 0x7144ad43f38a3e) (w 0x2b846088a2300fe 0x54c0af83530eae 0x18fc4b580ff16ba 0x1a6626e80d9050a))))) (q (q (q (q (w 0x6a4286855709d1 0x1cfc14682910b1a 0x178c26e86990d26 0x21142a880d9060a) (w 0x73c28f806707fa 0xdfa0a2c14506fe 0x1d745b746998a4a 0xdfc28f88450e1f)) (q (w 0x20ec0a288590832 0x1a6441d41458d32 0x51421588208d33 0x1a6400583f2828b) (w 0xdfc0a287ef014a 0x1c4e1f9837e8d33 0x252c64685431ab1 0xdfc0e7860f07ee))) (q (q (w 0x1a6438984dd04de 0x143414b81148e6f 0x127430785610412 0x1dcc39b829787da) (w 0x1e940af81570eae 0x1c4c26e81450fde 0x1a5634a8100828b 0x20841bf8067028a)) (q (w 0x154434c80c50876 0x51625781ad06fe 0x6b60a2800310a9 0x169439286411001) (w 0x12dc417437f90aa 0xde448b4699835a 0xe221bcc0d3126a 0x11fc23d8379156e)))) (q (q (q (w 0x23041bf80c30d32 0x169438e87231172 0x20bc1fe880d109a 0x20bc0b18855035a) (w 0x1a744174379835a 0x1f042a88379035a 0x1f021bfc7c107e6 0x2bc436946998a3e)) (q (w 0xdec4a3469d81a6 0x58c033899b0202 0xff441d800b1036 0x1a6442284810f82) (w 0x20bc1bf88590fde 0x1a663e08525035a 0x21640d68cf9105d 0x1c5a1bfc69906fe))) (q (q (w 0x17da34cc6030abe 0x1fba389c5bd094a 0x6b44178bd70542 0x2920d6c37f06f2) (w 0xde41bf81ad0546 0x10e45368c1086f3 0x33021bfc4050946 0x105c20883ff0802)) (q (w 0xdde1bb88f68e2f 0x217a39bc1571285 0x10c2f7475380ce 0x30c65f80d300b2) (w 0x104434e86dc8087 0x30a410f82230086 0xe2434b88e115b2 0x11ec23f83fd02c6)))))) (q (q (q (q (q (w 0x1f142d58bb68087 0xfe43ed85c70c06 0x11e424083a10fae 0x12dc25e85a514fe) (w 0x23ec376871d0e66 0x1f1c3e986d31172 0xde41fe819102c6 0x75a02cc7cb0d3e)) (q (w 0x87c03389b5004a 0x195c33a8ad91852 0x19ac5ab85ef1276 0x1f1c3e986a90c82) (w 0x29fc1fe841102c6 0x963e5869f06f2 0xe246208b070fa1 0x11fc23d87d70fb6))) (q (q (w 0x12dc2d284790902 0x9436f86f70e4a 0x1640b187c70fa6 0xff420880c3016e) (w 0x33cc25b40258f96 0x1ccc32088c10bde 0x2dc06180250e6a 0x58c3e387d30822)) (q (w 0x9602c87cb07fa 0x106c1c48cbf01f5 0x29fc021847f08f6 0x1ccc5ab85ef096e) (w 0x23ec35486410dda 0x16401286d31172 0x1f1c3e9869f06f2 0x21aa012c7cb02c6)))) (q (q (q (w 0x29fc39a86a91556 0xee42aa40438fae 0x120459b40598426 0x75e0b184bc81a7) (w 0x165405383110be9 0x1df452e855f127e 0x14ec3ea40a78c1e 0x155c2d684e88427)) (q (w 0x2aec28887db043f 0x1b5c39d842106a6 0x273c2074223814a 0x3640d482231172) (w 0x96c09142238f8a 0x13d4393431185a2 0x21cc4388c1e8773 0x25d43ce87bc87f3))) (q (q (w 0x2d7a20dc0a50ec2 0x1d04274447b8b32 0xa4428789df09f2 0xc1406c83fd078a) (w 0x17be65f8494878b 0x30d43a0809b06b6 0x16b4347869313be 0x6a451182228cd7)) (q (w 0x1f1c1a9866b0522 0x121c18280d907fa 0x16b41e287d10e2a 0x88e3e987c5014a) (w 0x26c274825b1095 0x30d439f81fd051a 0x25ac350872b13be 0xfe428786df0dae))))) (q (q (q (q (w 0x121c1e282230842 0x1f1c2d68715060a 0x3643e983fd014a 0x1df44b8409b8f8a) (w 0x2b8a111c09b0fb6 0x27ac33a89c31276 0x97412d828703fa 0x6d40d984f70d72)) (q (w 0x140a12ec8791172 0xa3c17e858f1752 0x16ac51442878522 0x1f44143825d0b1a) (w 0x277c32086ff0446 0x1b7c36b86db0d52 0x183c05287c716ba 0x1f1406c87d307fa))) (q (q (w 0x24da111c09b0fb6 0x24bc2af8abb0982 0xd4c1dc87d103da 0x1f6c111860f0efa) (w 0x92204dc2a10136 0xa5c64241ed849a 0x150c4f889751296 0xff426e877d0a72)) (q (w 0x1f6c05285ad0c1e 0xfdc6ac83f7014e 0x29e26e809b0c1e 0x150c1288c531909) (w 0x13744a58d590a8a 0x83460981348447 0xf442bb8b4b11aa 0x5a411183f1010a)))) (q (q (q (w 0x29c3a282430836 0x14943e784dd15ba 0x26c3d5860f0832 0x29c04d87a2814f) (w 0x26e04d87ab18b2 0x1f2a053c4610029 0x256204dc09b0856 0x224c044420d88f2)) (q (w 0x1bdc37686eb13be 0xf9c22c87448113 0x1d8416e821d07ba 0x11e4219878d124a) (w 0x1f6c2d6830512b2 0x58c20280a5125e 0x1d2210ec09b0f9a 0x16b418284c9041a))) (q (q (w 0x26c3e68163014a 0x1d12106c21d10d6 0x8e412783271332 0x87604d87cd02c6) (w 0xac15d8d170259 0x18840ef859b005a 0x113c148402b8336 0x1cd40d481cd13be)) (q (w 0x14e42a285c70056 0x7400482850b8a 0x4cc09b82ba8057 0xcc609859b026a) (w 0x11b401584f309da 0x17143e387d3190a 0x1e343b0819b041a 0x249416e82cb0086))))))) (q (q (q (w 0x29410e85ad02c6 0x168c182809b0f9a 0x150c1a684f28057 0x1f44081819b0056) (w 0x15845f689a88057 0x10e04d87cd06ca 0x40e3698641037d 0x4b63e383fb136a)) (q (w 0x18dc65f81b11531 0x33c0df89ef0c72 0x1f3c4e7812d0866 0x1f1c3e98389014a) (w 0x150c1a68b4a825b 0x10c007839d025a 0x29844ac84790906 0x2942d68305041a))) (q (q (w 0x58c015809b0f9a 0xe04435809b0f9a 0x2b4465f89f08057 0x541ce85170712) (w 0xfec19c83670072 0x10dc16e84830fa2 0x298456284330efe 0xc14264892112b2)) (w 0x1df449787db0b5a 0xac05287c70fa6 0x58c15087c5041a 0x15c09b0f9a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,15100485719),(2,2072663),(3,7181353014),(5,127008962437301),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,810728206269186100),(15,8539156906375245416729863998668822),(18,963869282813771817),(21,75263823598275122259370036),(24,208915598630972),(25,1613965),(26,125909249327253),(31,3579091736497542848560),(36,139103523487844),(37,549710062575035626820522451094),(43,3568500365629886830936668127471297031527612420),(44,138554371768461),(47,153934379532293),(55,1130507972356915350),(56,9445881522749269713084),(57,1207024624592855044),(62,7674764365205163180177),(66,121510062096436),(68,58654761489545219635935675994467565590),(72,7674638251220450508936),(75,1117016417612955768),(77,136904298627124),(78,1270046982634954773),(80,126459139489844),(81,1139534965237276850),(82,136901278269492),(83,8302030241950336262279),(85,2150098843603716459575852614696964),(86,14363025563),(92,115768077029812282895990846),(100,999887088206897294),(105,14093884498192760496175),(107,15090697696477651927048),(109,463901001544630279),(110,1540278906819895303),(111,25994340335139282386731012),(112,139102583586856),(118,633902377621617324592161013894),(120,381137354596059771688469309062971287404562),(123,153933574225928),(124,18790645777),(129,1842159718756704288),(130,208915733127276),(131,1153060608063275196),(136,9224371956933029240979),(137,1121523314164293729),(138,67102135271651103778979985),(142,17114833071),(144,21542502429),(145,2287666511357552099350),(156,8228238752157111845004),(157,15302156409),(160,999917878962151559),(162,138555177050236),(165,139103724937379),(176,6509723665),(183,13909993588585571033120),(184,139103322087600),(185,1153061158020030629),(186,13691822245),(187,130307497435268),(189,9335083949869669720237),(190,100067639189659),(191,15369609379),(193,136354877866025),(194,69827377963116),(197,28320028682343657189770624113516424199377566875652),(198,436893146467713044),(199,93098061459255695694430212),(200,22817685581),(201,127006881996969),(210,810742502202318980),(211,105014636109975),(213,114859317089171251877290004),(214,138546787311669),(219,10847144907794660253702),(223,1842126183652057120),(225,8389042205),(228,819750800968704134),(229,631418941572030871145016434838),(230,1035927981531652230),(232,633901773195591992726770696349),(234,118209580957847),(235,23623114832),(242,1806001728584532012),(243,125909249663172),(244,140202833453177),(246,102266460979345),(248,8523427178735578038324),(249,102266259734690),(254,14020966716627682312237),(255,229263543345205),(258,8523413694331284504783),(259,105016045478050),(260,140753461969069),(261,968372886065037364),(264,139104865665144),(265,563017030409273421),(270,9187289293958404358196),(271,1720506457818898487),(274,14093884498192558972975),(277,4564057206446336809721012212007047),(281,139104932896956),(282,127008962617485),(285,1441221702901375008),(288,1441185968907722784),(299,2150158270771006118239079124811820),(303,262462330902642123870004674578),(306,118209647976595),(307,8449433042908752453794),(310,837769598330101906),(312,436900846740586551),(317,186922479812617),(324,572025878663061559),(329,1878069770399211546),(330,9150440845105727586454),(332,8523395679932774629508),(339,16644489257),(340,1387177408264028189),(342,1396149423549374486),(343,1040457422635303047),(345,1139547610426417333),(347,126941712344346214680379418),(354,1396185707164614678),(355,1396185707164639254),(356,125909249466517),(370,307041168527758110209454997532),(373,15302197369),(375,9445872497403442348194),(378,923334141617086609),(379,1139522867991355444),(380,138551150149788),(381,1720444885033271351),(388,1720444884026351671),(390,105015642783906),(391,1148522920622260386),(392,4611965274043569143830),(393,1148557008704020642),(394,1639370194458026028),(397,1144045709810942134),(399,126455112310824),(400,3025572305851933556756),(402,9445872513899338244253),(405,140204444491991),(406,1121495824292298792),(407,1540300898059345987),(408,18790662161),(409,125902470979637),(410,887298196832829572),(411,896305396087570564),(412,950348591616016516),(413,124804368744580),(416,229256563826765),(419,1477290084553752584),(423,13691822212),(424,15302434948),(431,262474421489161483201370275844),(432,4686022494353931821085),(433,77077728904088974469177506),(436,8781713155606768435381),(438,1121527164602982526),(439,1004420928095289396),(442,572023679639805972),(443,3578988143258739310601),(444,16912449623),(446,1261052430515437588),(447,8523413695980551848104),(451,1148557007630278818),(452,15053020595190753755202),(453,47830903529494),(454,923326993851793540),(455,7708107968795030046200775557218336),(456,210015244632123),(457,932334193106534532),(459,1148556458747240655),(460,986377388634980484),(461,65894242622850078675615876),(466,8781690634856698331304),(467,4612235516959112183837),(468,15385070990219155111948),(471,125909249695949),(473,139103724937437),(474,10939777145),(479,129661980104098594337513493),(481,115465402853049207104331808),(482,572024229798273079),(485,1004420926484234292),(486,1531393202123612180),(487,140204712845519),(488,633897239723808981262551138464),(500,262472305868950137102397882384),(505,138553901154345),(508,15237402456538739040278),(513,436899197472735254),(517,9445746397716004708497),(518,136354744139828),(522,1076474122878681250),(525,9187289282405680414761),(527,63144820938417884861338463624692416516),(530,16711950552),(533,16711950551),(535,572025875844038685),(536,139103523209268),(538,1153052360249286825),(546,186923352809492),(549,9408852909568585605265),(552,67103315912816914985099409),(553,193522570109007),(554,767611684168060962188527058950),(555,22817562677),(557,1148557008569802909),(568,138553499295900),(569,12544263394569050685446),(570,824257695909240929),(571,11363649242107861958661),(573,1148554809278128307),(582,311992929939422362203222278210),(586,235851082809364),(602,1585320401457225760),(604,8301823051074750234764),(611,1139537164662710374),(614,421971238930843197004938043762489885597740),(615,8302034751047588880529),(616,1153035866635477154),(618,125358687854678),(619,8523220015354763034774),(621,6896281737547621384237903067496468),(623,15436906723),(625,193520556695584),(627,1139534415212552337),(628,1720444884832075831),(632,139103590449315),(638,139103657705574),(643,1031448573240713380),(647,391851654649405478),(649,1130534363857469606),(650,125359358943328),(652,9445872497402972487837),(662,69823915673428575969886334),(664,3210012724991399206944),(665,22817726532),(666,229252738285621),(667,68727597793300),(670,1711436586065633325),(671,1639370194458083372),(680,138553766936617),(681,1720444882952634419),(682,1135037413527748780),(686,980554901272097694701622673440),(694,1062975419832369284),(697,126456656355462),(713,1927607717301207090),(728,208915598770235),(729,8449626701541020082338),(730,4685968444562810036279),(735,1540298698364862486),(737,12545173116194677620756),(740,8191210155471317213326),(744,34087612104721),(745,391851654179455005),(754,436900846740176916),(759,15829148435323574992902),(760,9482775003198496850098),(777,1751936540138848260),(778,117661570228358),(779,89168609670515348522287110),(780,3449113),(781,279256164393451528),(782,1751958533056086060),(783,1823994134176776196),(785,140202699489376),(786,229256563998828),(787,18135842874288826334003220),(788,53330340814865),(789,12988039205702968016916),(790,1139547608681193629),(791,549698878387692531539994853516),(792,1261038134985228295),(794,9408654724793481052317),(797,1153061709319880894),(798,125356405588009),(799,3514649),(800,3547417),(801,3186971),(804,3318043),(805,3416349),(806,1153051262079803537),(807,3514653),(808,3547421),(810,1135015968889602169),(812,3186983),(813,15238051006225121468471),(814,3252519),(815,1139535514053419196),(816,463918594938552340),(817,9445872514449094074537),(818,1441205211233746973),(819,125356406538292),(820,124809201172684),(822,136354743648297),(823,163422896224259110650398244873),(824,1071983720075280561),(825,1153061706299728048),(826,1819512527466643500),(827,1842030525603495980),(829,23689863197),(830,1396149423549374502),(832,14794766178158820032578),(834,391851654515187765),(835,1139534415682314385),(837,3547445),(838,126458870407264),(840,12987660880249826844704),(842,47830903455752),(843,14942340130748496445506),(844,1148554809680838753),(845,26297162157928486757777430),(852,3547457),(853,3318111),(854,1153060606586519697),(856,572025878663061574),(857,3449161),(858,1153061709051388094),(859,1148557008704037026),(861,756685010740740136),(862,14610298737421724516418),(863,1026900988382969956),(864,1134987379439861884),(865,1144034165945630846),(866,140204712624301),(867,2454434025279744316572234514956310),(869,175930249445405),(870,53330877685789),(871,1153061709051387967),(872,126459139850336),(874,1148555905367113890),(876,1878069772278186061),(878,45082124402708),(880,819735405523927094),(881,262472306053458114634320543810),(882,1035908187637710950),(883,1008926177124515936),(888,9445872513349582553256),(889,436893148346974240),(890,51177427936563469212387987540404125700),(892,1117012568181407864),(893,4095636594410358423596),(894,9445881522747390787746),(897,1396172513025081391),(900,120411020517526),(901,139653412798505),(903,1148554809681158358),(904,544965794635972630),(905,140754602909886),(906,572025878461734967),(907,1531282152656896006),(908,1153052361860325581),(911,14611532850166615097376),(912,98967321632820),(916,66526963753015),(918,1711436586065690677),(919,139653278580805),(923,37385341665288),(924,139653278580857),(932,999919528296767638),(937,436900843653169172),(941,999917328870719511),(946,8449559153044570308740),(955,98967321780276),(961,1148536114761842854),(962,1139536614907412668),(963,125356540370998),(964,1148557009912176828),(968,53331683213341),(970,572010485298741277),(971,15436906617),(972,138553901154425),(973,1139530566855147724),(974,98966516506685),(975,7564052382712339865754),(979,1724912745834659862),(984,125356406153268),(996,138553766936697),(1002,563017030879191122),(1006,140204712960220),(1007,14027366532),(1013,186923755388948),(1018,92369446043669),(1020,66524480405536),(1022,1071983720276615337),(1025,1035947775090065607),(1026,126457663250599),(1027,23689691141),(1029,1116972980930379896),(1032,96725430024628251178475549),(1033,1153061709319880919),(1038,981902380337037398),(1051,1842030525804879918),(1056,1396149973305188390),(1063,229254952878133),(1065,32947139744644019507281964),(1069,1540287703718486098),(1070,10330721647072387530757),(1072,1720444885033271358),(1073,188022797295638),(1074,1157556511243518116),(1075,7674638256168252850309),(1076,4685909895567288565780),(1077,1121515066551681076),(1078,169328817643570),(1079,169328817659957),(1080,3383639),(1081,3383607),(1082,1585320400316006417),(1083,279253417023766550),(1084,3416445),(1085,4612235510914549776416),(1086,4686036004055785652256),(1087,7564052382712138514580),(1088,14564376673),(1089,130857387319462),(1091,75566055071188231870718099),(1092,1819512527667970077),(1093,102761867804491421656858628),(1094,1148544913740849359),(1095,1148557009912430812),(1096,47832447131668),(1097,3383679),(1098,3137917),(1100,22817570845),(1101,124259176767643),(1102,421967083977700032731452289480930447474692),(1103,11437553349376742924335),(1104,56630687481876),(1105,14314894102872073764880),(1106,194067829268509),(1107,140203706269883),(1108,126458870571104),(1109,3579091736498884837398),(1110,4686022494356415168544),(1111,38387453493361538668937248),(1113,9445881510652762488994),(1114,115457101791187840623108118),(1116,3416405),(1118,139103590695108),(1119,140204712927439),(1120,3514721),(1121,2287666510258040504352),(1122,1391646373744869408),(1123,3449173),(1124,175926021685277),(1125,169881056706592),(1126,71939794170728999500038312),(1127,175930249420817),(1128,860284847150874779),(1129,3137857),(1131,9408979015306290364578),(1132,1711437685778645052),(1133,1387138925356941332),(1134,1153060608197492924),(1135,66526963695648),(1136,262470492037476332793191841836),(1137,563016477431971876),(1138,563017030140936221),(1139,1153060607526084765),(1140,175934679687200),(1141,105015844151461),(1142,3416373),(1143,1153060606586618013),(1144,53330877587464),(1145,2793781),(1146,1040457422433755271),(1147,436893148883714068),(1148,15503900835),(1149,3514709),(1150,47833319661597),(1151,3449209),(1152,15436415097),(1153,8120721461),(1155,1720444883154198590),(1156,1153060608801546448),(1157,153934379614228),(1158,229252738228253),(1159,32038674262801896899411984),(1161,139103590449189),(1162,126455917781044),(1163,66526292525078),(1164,1396146124611698710),(1165,153934379614230),(1166,572025875844210726),(1167,1396185707164614694),(1168,572025876179771424),(1169,3579091732647238598664),(1170,572025876314030112),(1171,1017933924859789459),(1172,1139537714687090857),(1173,16980582616),(1174,274854729019115366590001463342),(1175,17114800344),(1176,3449175),(1177,572025877991907383),(1180,1153061709319880926),(1181,222655533981702),(1182,126456051998774),(1183,140203236532443),(1184,18858147860),(1185,37385542991880),(1186,1139514621721690274),(1188,4612235510913610252320),(1189,1153045214363517085),(1190,360326457660178440),(1191,139102919516317),(1192,1441221703438303264),(1193,11807303344999421444116),(1194,1396149973036736550),(1195,1139514621251829917),(1196,4686022487209387999264),(1197,76774980719648480066453646),(1198,1153061709118496958),(1199,1031436478075805861),(1200,1135033558257049641),(1201,1261037034869424133),(1202,207266331000892),(1203,633901772789592469276419604508),(1204,7674624745369370738828),(1205,3514711),(1207,1396185707164639270),(1208,1148544913673363618),(1209,77078282337941328869294242),(1210,12080873493),(1211,140754200297686),(1212,1026920227353051177),(1213,2287643984012358369288),(1214,169333179736117),(1215,9445804952206936891567),(1216,1387177408264028180),(1217,153933104447495),(1218,8781663611061588770958),(1219,9445804942310728138925),(1220,102769025321361848272158740),(1221,2287666510258040471572),(1222,314470321470415540720478142508),(1223,15034163287),(1224,14094443002825301549118),(1225,68725315641373),(1226,9445868003702574022860),(1227,126454307168284),(1229,436900846270488596),(1230,140753461944496),(1231,125358687567913),(1232,4612235516959716245536),(1233,1139534415682830481),(1234,945861454169715186086032711774),(1235,1040454673789214919),(1237,127008962355364),(1238,127008962617540),(1239,1441220606745362485),(1240,1017933926738911410),(1241,22817841172),(1242,22817841234),(1243,4624854909797813294788254985568404),(1244,139653278580777),(1246,100066027552789),(1247,1711554783766609940),(1248,28790530068),(1249,1787965337157812228),(1250,138553767297148),(1251,1024053),(1252,228700566224904),(1253,22817726493),(1255,125356405727284),(1257,1711554788598980716),(1258,125356539945014),(1260,9335092958717722132648),(1261,22818234436),(1262,1017928977325973682),(1263,3547447),(1264,1585320400316309536),(1265,169328482099236),(1266,208923115102330),(1267,98967321813032),(1269,1783483730447679532),(1270,55531847024660),(1271,37385543008276),(1272,563017030879035412),(1274,153942432579592),(1275,851279847053607069),(1276,229256563556412),(1277,139649252048997),(1278,139653278924926),(1279,141303955308668),(1280,819740898182479925),(1281,1148538865957093533),(1282,1153060608197550268),(1283,767592648161374726387134816306),(1284,139103590695076),(1285,2531609),(1286,9224227824150620029085),(1287,11275468809),(1288,77077507502626044578029774),(1289,436893146467696648),(1290,9445872502354264948909),(1291,125359358738473),(1292,124258908332187),(1294,1153060608197230779),(1295,1153061709118554337),(1296,936844940499099784),(1297,127008962560166),(1299,1008921229388414992),(1302,8117414171977224265876),(1303,1153060609606852796),(1305,8449626696043126374533),(1306,56825896815999337094086801),(1308,8301827554674377588872),(1309,127008962543780),(1310,208915733127228),(1311,8781650092566125265041),(1312,130857387729094),(1313,1720444885033402430),(1314,66524614623264),(1315,9445881505702812680354),(1316,93701196901639459355156502),(1317,9445881505701738938530),(1318,138553766936645),(1319,1878038432035807252),(1320,140203236565127),(1321,1787965339640979460),(1322,153933574225940),(1323,1270064574820999191),(1324,1261030437799829509),(1325,1148557008704381135),(1326,140204444541154),(1327,210562987048992),(1328,572010485097414688),(1329,9334935305786890158132),(1330,170428463505427),(1331,1585336894333083680),(1332,1153061709319692478),(1333,1396161518378606614),(1334,999917328870719671),(1335,11275280487),(1336,53171269930239331421684263434072408068),(1337,1153051260938985617),(1339,14094708658021262041135),(1340,3137817),(1341,208924121587772),(1342,25502392427),(1343,25502392379),(1344,1720444884831576111),(1345,1153060606787821713),(1346,9150431836806961201300),(1347,22817841243),(1348,229256563490836),(1349,102769025321349203754221588),(1350,140204712902846),(1351,9408654726442077364369),(1352,1396146124343336982),(1353,14020966716623521423392),(1354,123314344747334449559617602),(1355,153934379614213),(1356,8458074321772422896898226357026862),(1357,207260089483272),(1358,1148544913673683120),(1359,15301812327),(1360,106394917931006581512323104),(1361,139653412798585),(1362,210015244501051),(1364,175934544527392),(1365,1441221708136013856),(1366,1004420926618452022),(1368,991299),(1369,1026940575633997924),(1372,1148555359436914878),(1374,968378385771675814),(1375,1148548761762906235),(1376,14093884496543492988990),(1380,169328482099229),(1381,932341890627543180),(1382,127008023109777),(1383,114860497212376374477168672),(1384,269902968788186869195566759980),(1385,14093884496543895502895),(1387,633901773380108981306104496285),(1388,1819512527466668073),(1389,1441221702968533024),(1391,32038969464750270773895174),(1392,8523413684433464918150),(1394,63478284034711521827191134588122882070),(1396,63473212927221098099327446318045315116),(1397,22817759300),(1398,279256164393467924),(1399,9335169515514481582200),(1401,76473265944715673285705885),(1402,136354877866085),(1403,8707894651362471149736),(1404,1400686560898859058),(1405,4686035998008270110752),(1407,123156577427552),(1408,125356539822121),(1409,1144014372185038888),(1410,4686035998007800332320),(1411,1148554809681100897),(1412,9445881514501657575622),(1413,1153061707238965410),(1414,122408425186410819356295234),(1415,119688342092277903713206338),(1416,1135030266232406171),(1417,127008023109798),(1418,436900846404632596),(1419,299613528476531285344798375958),(1422,9445881514500113580177),(1423,1697925787183579189),(1424,66498484090639526938230929),(1425,218257487446025),(1427,66526963548208),(1428,22817685533),(1429,1026920227554115624),(1430,66526963810336),(1432,999917878962077875),(1433,193520556818449),(1434,193520556818461),(1436,1139548160517742812),(1437,1153060609606852828),(1440,126455112474664),(1441,62870636653085369849487496),(1442,125909249466541),(1443,1121527164602957921),(1444,129757876101284),(1445,129757876101316),(1446,6678478045741919027240),(1447,22817841181),(1448,1121527164602982497),(1450,1035925232349929606),(1451,1711543788650209312),(1452,572025880273862718),(1453,139102583701558),(1454,1540278906820018231),(1456,8412679167448890220630),(1457,1396185709312139317),(1458,1126026915805282482),(1459,53330877587478),(1463,1148544913942167758),(1464,7563957791726800871560),(1465,153938137628692),(1466,4686036005155297280032),(1467,572010484828921878),(1468,1860038328989499447),(1471,22817685575),(1473,56825896815999337094086789),(1474,140754602934447),(1475,235851754487840),(1476,8302034753247350751377),(1477,9445746397716004733073),(1478,9335065933273747423377),(1479,9408843898519966613556),(1480,66522601127944),(1481,66522601144340),(1482,1153061709118496990),(1483,9445881514501254799550),(1484,1153061707440578750),(1485,14093884495994609393686),(1486,126456051449897),(1488,3911115115426409390098),(1489,8120844356),(1490,139103724937380),(1491,140204712960188),(1493,140754602811582),(1494,14020556928097073471548),(1495,77077507489113046001041542),(1496,14093884498193632993367),(1497,37385542991889),(1498,23623114769),(1500,56630687752212),(1501,1261055728110870548),(1502,126457864577158),(1503,8818584112558756855958),(1504,1540287703248683030),(1505,626465670110148971608518500514),(1506,391858251249197076),(1507,1148555359436914863),(1508,69827377963068),(1509,9445746397714998100125),(1510,208915598884909),(1512,999917878961578119),(1513,1040455223477985427),(1516,2576128491667288936085707345477676),(1517,169328817692725),(1518,454911394811551764),(1520,252559716987521837668862312452),(1521,1035908187637710949),(1522,262463237744553761983627837444),(1524,130855843766437),(1525,51177306242105847302383458256748167174),(1527,1261147544110481430),(1531,1153060608667254963),(1532,127008962699471),(1535,1040455773166313607),(1536,119687567288493311217205314),(1537,1648378493358686257),(1538,169328347856925),(1539,1860056473280561207),(1540,1396163717401862197),(1541,130857387704359),(1542,153935184838664),(1543,1950091627557322772),(1544,8523413684433464918167),(1545,13691822229),(1546,66527768715296),(1547,103374594950228148538884118),(1548,76774980796214072717869191),(1549,262474118076930293647676858374),(1550,2150170653798360943369593620054020),(1552,1697904892972613687),(1553,229256698241084),(1554,563016477566214180),(1556,175928370511920),(1557,208915598770267),(1558,279256165937225757),(1560,1819524075560099884),(1561,314468810091802611547632033836),(1562,1878069772278227021),(1563,114861382656092463096954956),(1564,193520556679200),(1565,1441182120549933088),(1566,186937646686237),(1567,435582533303409925842092692377595275452448),(1569,63475284052849770200481939),(1571,186923755429908),(1573,186923755389005),(1574,229254953058324),(1575,1261030437128667143),(1576,945862663279975253389777682526),(1578,93695846661227923003334678),(1582,153933574209544),(1583,123314344715807602564980802),(1588,1387137825308483604),(1594,208924121587765),(1595,9335079443514820132892),(1596,208915598770227),(1598,140203236565158),(1600,25503432811),(1602,981897982156111924),(1603,1819512527802261548),(1604,27985223762),(1605,981897982156128310),(1606,1135026966690889852),(1607,1035947774888738918),(1608,125909249401001),(1609,125907236135081),(1610,981897982156013608),(1612,140200551743650),(1613,100067638165525),(1616,756690507694317608),(1617,123157382692885),(1621,125356405981205),(1622,76472823227379098217324640),(1624,102266461036706),(1631,224854557237254),(1632,3911115110478472429574),(1633,841831266569061645923993665542),(1634,9335065933273747808416),(1636,136349911810069),(1637,139648446742549),(1639,136349106503689),(1640,127008761045158),(1641,9150598491985956544632),(1645,1139534415548506272),(1649,1148554259388268664),(1651,170979896770580),(1652,1139548160047980764),(1659,32039854985043497655115782),(1660,69825498636343),(1662,14093884496541143916583),(1670,8523413677835724071074),(1671,9335183031808640229538),(1672,67102135271651103980306574),(1673,9335169517714511872120),(1678,45083533918237),(1680,1950115267191652399),(1683,13691822215),(1686,72241841135667322746634374),(1688,127008961519655),(1689,126455917215785),(1693,1026919682362253364),(1695,117277168147358637894205444),(1699,999903581216817175),(1701,1076487319165960318),(1707,1153051260939264175),(1710,123155772080161),(1712,127001042673703),(1715,126459138834473),(1716,15436906537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730338 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bac44982fb0795 0x58c0158479096e 0x1f1404d87cd014a 0x138431e402b8542) (w 0x1c041b7839d0a7e 0x1aa4168823b0c3a 0x21f437b887b0402 0x1f343e98163096e)) (q (w 0x11e401587ab0136 0x29425587db0b5a 0xa4c04e8b148087 0x30c44c6864907fe) (w 0x2dd437682d105ba 0x12dc43d88e512b2 0xac333409d8b5a 0x2d5c61f886a825b))) (q (q (w 0x1ccc25b8c3914fe 0x22e447d86a90dda 0x1f1c3e981630da6 0x1eac052809b0f9a) (w 0x44c69941338056 0x13bc0d0830d0536 0x4cc207833d0eca 0x10dc2cf83fb0b36)) (q (w 0x4b415281d50866 0x1df401587ab0086 0x1f6a015c09b0f9a 0xa8449787c50512) (w 0x1f2c04d87cd014a 0x943d540438056 0xac04d87cd0086 0x57416f86f2804b)))) (q (q (q (w 0x10e18286648057 0x2b6056817d0b41 0x12045a385571159 0x1f2c52e87db0b5a) (w 0x26c3e68163014a 0x1bac44989a48227 0x1f34096c163096e 0x30e2099c0a50136)) (q (w 0x6fc1c441378dda 0x1cec320834102fb 0x1f4c3e284e90e82 0x26c3e681630f8e) (w 0x199a0d8c0a50b5a 0x155c0d8820d8542 0x11f424184e1168e 0x88e04d87cd0266))) (q (q (w 0x2e443c8bcd1861 0x2e638285ad0e76 0xb7422886290e89 0x2b64618841b03ea) (w 0x2c3405c83910bd2 0x16b43e387d30efa 0x26c3e68479014a 0x1acc1a342438f56)) (q (w 0x30e464286ef06fe 0x1f341ce83e3067e 0x13a43e242498136 0x92458682430172) (w 0x1f1c3e987ab00ce 0x4cc05285ad02c6 0x26c3e68b510aae 0x90e11187cf17f2))))) (q (q (q (q (w 0x23045328c3901e1 0x1d0439f89df0c82 0x1f4c3e2830509d2 0x2942d681630f8e) (w 0x92604d87cd08fa 0x155c12482a10485 0x4cc04d87cd16a2 0x44c3ed82230f9e)) (q (w 0x1bac550411394ba 0xbf401f8b790472 0x2c1c2af869908f2 0x1f1414487db0c06) (w 0x58c05287cb041a 0x2c1a01fc09b0f9a 0x26c3e681338956 0x1f340b189588447))) (q (q (w 0x90e05285ad0136 0x2a644498a81064d 0x1bb437586a90682 0x16b43e387d30dee) (w 0x874152424d814a 0x1df41048587061a 0x29b40d8421d85fa 0x8740d8c5570a0a)) (q (w 0x11f412681d707ba 0xbf412184790906 0x166c04d87cd02c6 0x13743e782230fb6) (w 0x7b40d88586843b 0x75c1ee83e70e8a 0x120c23e824d141a 0x90c165879d08f2)))) (q (q (q (w 0x1f340b1877d124a 0x1f6c2cd859d0136 0x29426e87cf0446 0x8343e241b18b2a) (w 0x1f6c10e81b1060a 0x942d384dd0446 0x44c26e803f139e 0x44e1a08136807f)) (q (w 0xd7465f83771285 0x28601f80a0826f 0x9604d898f0049 0xc440448c391319) (w 0x2532044c30514c2 0x2c8c1f1833f1276 0x26344f5867501aa 0x156c04480d105a2))) (q (q (w 0x29844ac82dd0492 0xa843e283051242 0x1f1c3e987db0b5a 0x1f4404d87cd02c6) (w 0xbe2044c0a5007e 0x2141d588031406 0xcc2c48439042a 0x654649824b0b36)) (q (w 0x2e1452585451922 0x17143be80cf0956 0x1f2c30180a1007e 0x32120d8c0a5004a) (w 0x2141d589751406 0x16042c489ef0aca 0x324c125859b067a 0x2e1452585451922)))))) (q (q (q (q (q (w 0x7a042c77d0956 0x30a45488a49179a 0x1bbc35489df10f2 0x7e0b186f70dda) (w 0x58c30181b10109 0x943e5809b0f9a 0x1f4439080890142 0x2f345684085807e)) (q (w 0x11f447d87330b8e 0xf8c1b8809d08e6 0x16b41ab835d02c6 0x30c456986748113) (w 0x22e444987171276 0x1bb437582d105ba 0x16b40b181d71292 0x2261ab835d0112))) (q (q (w 0x1ccc6158b570a7d 0x23ec38383890d52 0xdc423981370da6 0xd5c1ae816307c6) (w 0xe2429f8c2a826f 0x82c21c41b18e0e 0x2e3c2c883fb0e06 0x19d40d8839d0322)) (q (w 0x29fc5ab8cbf1276 0x277c45c88790e2e 0x75c37b86ed0d52 0xd741a98163026e) (w 0x138404487db06ae 0x1f1c052809b0f9a 0x943e580850fa6 0x9601f87d10142)))) (q (q (q (w 0x236201fc479160d 0x2e1c3914085982a 0x120404dc5a502c6 0x1f6c01287d70143) (w 0x943bb87d6814b 0x9400187d6826f 0x836012840c8417 0x1f3210ec07712d1)) (q (w 0x832052c0a50416 0x277414d420b89c2 0x7cc20380e504d2 0x1df40cd81950036) (w 0xbf41338abc8037 0x6c5d287d916b2 0x1ff447a8cd10aae 0x6f410587cf09ba))) (q (q (w 0x1f6c05287cb0efa 0x7c200dc0250fae 0x1f3c01287d7050a 0x6c3d585230036) (w 0x34ea00dc0250fae 0x1ec2052c28503e2 0x6f401287d718fa 0x2943eb401b8036)) (q (w 0x85200dc01b004a 0x24543eb40a58066 0x6e00d80e5804a 0x171a0f8c38f0979) (w 0x245a105c4b30742 0x93c2c0420d81b2 0x4dc5da86110e8a 0x1c8c46087cd0bc6))))) (q (q (q (q (w 0x9408285390b8a 0x16942ab871d10f2 0x1f5c5ac80250fae 0x146c5314223804a) (w 0x1f5c4da840f067a 0x24b2121c7d9004a 0x1f4c17b851b073a 0x88401287d70f8e)) (q (w 0x16442c5828b0bd2 0x22e439289df0486 0x1c8c46084530e3a 0x169438d8893120e) (w 0x1f5c00d87c50f9a 0xc1411187d9004a 0x3432111c01b0f8a 0x157c64984ad114e))) (q (q (w 0x245419e8b6f09ba 0x22e41fe840f0f62 0x4dc3be85a50e3a 0x1f5c20c82230fb6) (w 0x2cb43eb4243804a 0x9263e68163004a 0x30ac29c83631229 0x75c1ee83c1091a)) (q (w 0x1f1c3e9877d159e 0x90c11187db026e 0x22e40b1824908f2 0x1c8c460871d10f2) (w 0x943eb87cd0b4a 0x1f6c0b784308487 0x1f5c3e685a50446 0x58c12187d9004a)))) (q (q (q (w 0x276446e416f8f9a 0x25440af87448447 0x6c3e28239049e 0x5c417b4243826e) (w 0x169439286a90486 0x90e01287d702de 0x164406a84451985 0x254448f829101de)) (q (w 0x299437d84cd0442 0x218453f83c7060a 0x22e443c889303fa 0x1c7438d86a913be) (w 0x16b42d28b590e4a 0x1f4c18282430fb2 0x943eb801b0f8a 0x1f6a00dc0e509ea))) (q (q (w 0x4dc072801b12e2 0x260a00dc16f0efa 0x1834484402581aa 0x17e4103858481cb) (w 0x207424d856507d6 0x1504517845f08ca 0x4de2db878b19d2 0x95416b88c504e9)) (q (w 0x117c232881c82df 0x124424d881c8487 0x93626e8b448493 0x2aca128c5a51071) (w 0x2aca12ec493093a 0xf6a133c4a90946 0xfb4115408b8116 0x8dc04683da8457))))))) (q (q (q (q (q (q (w 0x22a046c83d0ae2 0xff4138408b808e 0x23fc14f8250846f 0x271c25b801b0dde) (w 0x11e411b87e502c6 0x99c40b80051076 0x8de03c825d104a 0x44413581291419)) (q (w 0x2acc0f986bf0b82 0x1e4c041808100fe 0x8dc03a807900ee 0x20945bb808c8223) (w 0x1343f288170456 0x39c0748045009e 0x7cc0678ab30d7e 0x17240a7810f0216))) (q (q (w 0x59c3c98111029a 0x8dc03a807900ee 0x3a467c8816811b 0xf241f68053104a) (w 0x8bc114808b012a 0xc343f281f30636 0x14e3c98c99107a 0x1cfc36c85ef0711)) (q (w 0xf6c2ab85e90e76 0x16b438a83ed090a 0xff467c883b104a 0x33c0748817000a) (w 0x14c0f78c1912b6 0xbf43fd8835077a 0x326441e830d0fca 0x252a029c0390f26)))) (q (q (q (w 0x209400188390c1e 0x20941fb883d19f2 0x20f418687e519f2 0x1e4c03b808d1932) (w 0x3a440b80791566 0x14c559810f0292 0x23411b807902ce 0x16b41e2405380ee)) (q (w 0x39e002883b0117 0xfb430a8513110d 0xb9c103831b012a 0x69c03689b70252) (w 0xa8c054807500f2 0x1afc3c980e71066 0xc41c8cab00ea 0x20f43f28cf9104a))) (q (q (w 0x88437d40a9902e 0x1ccc39f81fd0bd2 0x96c07384950d4e 0x2a4673828d0522) (w 0x20ec2d68715090e 0x33c0718817000a 0x1afc064810b0292 0x8dc03a816700a6)) (q (w 0x20f418687e505fa 0x1e4c03b808d1932 0x2bc093845c80a7 0x1afc20482c3057e) (w 0x1fc0a18ab303e6 0x14c0a380830102 0x1e403a8237011a 0x6a029c79300ee))))) (q (q (q (q (w 0x151c1dd408d938e 0x10ec54240a987ea 0x2efc6b340af97a2 0x205c0018839053e) (w 0x23ac4e3801b015e 0x1edc103811f021a 0x1a40a7814907b6 0x9743c98045008e)) (q (w 0x20c1f68093011e 0x5a423084671566 0x24c2e481ec808b 0x5a41f6879304ba) (w 0x11842338ab30106 0x4340f640af80a6 0xb405782070256 0x24c317808f0d7e))) (q (q (w 0x2acc041805307da 0x5a4233825d08c2 0x20ec02980450f26 0xde4410402d88d2) (w 0x23e2af836c808b 0x1bea057ca53161d 0x12042f240c9931a 0x446250874881cf)) (q (w 0x307208fc9df14d5 0xffc011839f01aa 0x3ec25e81010802 0x2fc2088899096e) (w 0x22e4392864102b2 0x169439188c10e3a 0x4a62718988824f 0x2a6a0a1c3b70aa9)))) (q (q (q (w 0x1d2c2d280bf00c6 0x208a0a3c7b30ece 0xc3b341a78006 0x8a6001881883df) (w 0x137401a82810119 0x8de4e387ee8457 0x16a4151801b0c12 0x1f8c240812c84a3)) (q (w 0x1f84301860f0fe2 0x4b63f785a909ba 0x183c2ba8b470fc5 0x16a4276825d89ba) (w 0x9742d4426789ba 0x137412881a115ee 0x1b820d0c2670346 0x14343f181c517a6))) (q (q (w 0x4b426e8b47074a 0xa620e2c1a104a2 0x1d8c140827f0272 0x1eb43c086cd054a) (w 0xcf4019834f0762 0x15d43f184eb09da 0x4b40d081c50c1e 0x24ac12885a909ba)) (q (w 0x343c1d98b3a825b 0x1e0415281a19252 0xecc37841c58c12 0x71615981c484a3) (w 0x28b212ec0670d29 0x99e2b181f313ee 0x54c0ab83d10ec6 0x2d14115860f0f02)))))) (q (q (q (q (q (w 0x10ec0e287ef09ba 0x99c1e84269825a 0x9a412e89bd02d2 0x8ac30787ad0f02) (w 0x1fbc26e82a5168a 0x1f8c21d87e1038a 0x19c42c3422b825a 0x322c23089bc84bb)) (q (w 0x99e29c83b713e2 0x13ac27683b112bd 0x131412e856104ce 0x1f841fe82a50456) (w 0x1f8c307812d0876 0x137452e87f10b5a 0x972115c1c50fde 0xa8c04642678996))) (q (q (w 0x7143f7822b04d3 0x71413487ee8457 0x71404687ee850f 0xa4e086887e838b) (w 0x250c3b180b105ce 0x322c4d6833d0d9a 0x2d140f982631362 0x19c0b185610ac6)) (q (w 0x13741158b470f02 0x7160e282870f5a 0x8ac257843d0259 0xf7c4cd412d838a) (w 0x58c11d8c3f11c2 0x7141668bda838b 0x1bdc6348c3914ce 0x18fc32088ed0d4e)))) (q (q (q (w 0x71606281010c72 0x2034115c06702c6 0x137452e8859109a 0xa843e0800b0036) (w 0xa5e4938018850f 0xa1c159c00b0119 0x9d405a8bea850f 0x182415082508577)) (q (w 0xa1e0968287057f 0x1cb217bc34d001d 0x182c40a42f98b1a 0x514417430d800a) (w 0x4b415f82b30623 0x2754209412d850e 0x11a42f042879936 0xafe13782a48567))) (q (q (w 0x19da1a3c12d1601 0xbe413a434d85ba 0x1b4c47d868b0e66 0x143b342f985b2) (w 0xd764cf80e086af 0x317a1b1c0bf0e6d 0x25e400d4367997e 0xdc613789e686df)) (q (w 0x1ed21bbc12d142d 0xdde3f183770542 0x29742af8595143d 0xbe4272832086ff) (w 0x6c64d828705b2 0xa1e4ea83fd0fca 0x51217cc00506b9 0xa7c15082f9011a))))) (q (q (q (q (w 0xddc2158377025a 0x2d6c1438144811b 0x4b41bb842b0fc2 0x14943d64145811a) (w 0x4b43f281450546 0x58c582408d811a 0x9a43d6414585b2 0x143f74269868e)) (q (w 0x254c618428784d2 0x1a8c34b868b0646 0x24342298c390da6 0x1d8c500867b1132) (w 0x1fa400087f1129e 0x2c1a190c44302c6 0x1f941a183210942 0x1eb41518c9b0036))) (q (q (w 0x1f84096808d1602 0xc8613487ef050e 0xd1e28881db1339 0xdde12781610e8d) (w 0x1d1c1ee80651245 0x151c1bb86ad0b12 0x12a4645438182c6 0x27ba1c0c4790702)) (q (w 0x2d1c2cd8439019e 0x58c1a1856106ca 0xa8c64d83210702 0x4b43f28b010f5a) (w 0x1fbc30482870fc2 0x259a143c08d04d2 0xf741d685630f22 0x151c1bb8589133a)))) (q (q (q (w 0x326c19082871916 0xd0c58087ad0546 0x1f9413487ef0c12 0x9a6046812d0f02) (w 0x11443af42878542 0x12dc12c8479180a 0x1a2c3768a8301be 0x1d0c030805b07ba)) (q (w 0x250c47b86d31172 0x10644d989ef02c2 0x1de41a18163018a 0x27f2190c5250f5e) (w 0x1e4c3db86b70456 0x106400383210ff6 0xa7c00d8287011a 0xa1c4e2812d04d2))) (q (q (w 0x4b417c4321825a 0x4b42a842f9850e 0xe0614387c106ef 0x6c4e3832105f2) (w 0xdba17cc269053e 0xa7c4f34321938e 0xe461348525071f 0xa1c1c883210f6d)) (q (w 0xdda143c12d011a 0x1f02190c2f90c12 0x9a414383210542 0xe02143c2f90c12) (w 0xa1c0a282f90c12 0xa7c00d408d811a 0x236134808d028b 0x20f413482a113f5)))))))) (q (q (q (q (q (q (q (w 0xbe4301808d025a 0x144e38378811b 0xa8c411801b025b 0x226c43f895e84d3) (w 0x7cc4fb84eb09da 0x13745a285630aea 0x1ea40588ccb050f 0x1f0c2d489b906da)) (q (w 0x9a43e1889104d2 0xdb217cc08d1046 0xcf439789ad1a96 0x252c1bbc40f0643) (w 0xcc4307875907ee 0x2fbc36b88b9087a 0xff421086df0c82 0xbe4046882301b2))) (q (q (w 0x18e445c8b7e8703 0xff41bb439187fa 0x2ac14843779046 0x29fc0188bcd063a) (w 0x1b4c47d89df0e66 0x122c22185af06ee 0x2eec05b8cbf0dd2 0x41c8805f01fe)) (q (w 0x141bc8851050a 0x1f0c033808d01b2 0x208c1ad835504d2 0xbe41c0843d095e) (w 0xddc2218ba08157 0x22e45dd80b7081e 0x218c36f86d70c82 0x214406c83810156)))) (q (q (q (w 0x9a43e1882307fa 0x31444840ab811a 0x1f0c055801b1046 0x2602055c08d04d2) (w 0x2c44095426984aa 0xbe630482508257 0x73c4e3885913fa 0xcf45a5872e863b)) (q (w 0x253c56686c286ab 0xdde4a180650eb2 0xdda1c0c1b919a1 0xb2c16b877511de) (w 0x27043444377818a 0x20f4397837710de 0x58c42c89ff0342 0x2ac3d480c5138e))) (q (q (w 0xc76046831d0f86 0x2ac18e842b1061 0xdde21580aa863b 0x26b44a180b10525) (w 0x98c4d8852d0642 0x2fe42b189f703e6 0x19c3d48163168a 0x10644bc836d09ba)) (q (w 0x20c418e801b0156 0xa8c00d429386ee 0xa4c3e1831d0723 0xc844d881f28527) (w 0x28ec107827d0ac6 0x19c478833d06aa 0x13741b682a30f86 0xc7400d80ab0f52))))) (q (q (q (q (w 0xddc41882930eea 0x25e415187c2841f 0x6c1bb8831041e 0x2ae0558419063a) (w 0x15a107c2850549 0x9cc53d832903ee 0x23b443c863f0d42 0x58c347869310e6)) (q (w 0x15e16c80c1016a 0x21e443885bf0b95 0x10407f86390c6e 0x15c1478be1007a) (w 0xb64298830305fe 0x58c06c82850002 0xde406080b504aa 0x1427a808d039e))) (q (q (w 0x15e00283788083 0x2dcc31c88ed04d2 0x10604680d90082 0x18fc43c86a71525) (w 0xe4205ac2dd0c72 0x12ac14c40418082 0x97426283d083ef 0x16a426e808d050a)) (q (w 0x23418280aa84bb 0x9f62b58b9684e7 0x2aa139c6cf04e5 0xd3c51d403f807e) (w 0xc762838a3a8527 0x2aa190c4a5160d 0x12441d43558d32 0xede2fe86fc86ef)))) (q (q (q (w 0x53604083190299 0x53431a89f71469 0x107a065c0cb0216 0x18dc4ef805f80be) (w 0xfe436f86a10e56 0xff418280d916ba 0x5360ab838a8217 0xd8218ccc070c6d)) (q (w 0x3c1cd438b85be 0xee665087c08737 0xe2e2d6838b0ecd 0x1d9a1ddc0d90ba1) (w 0xeec3a743c585be 0x2d8440a43bb902e 0x20944bc87b68793 0x68c17b8a3a8797))) (q (q (w 0xe241ef88ae85ef 0xa1400081bf01e2 0x8fc61f40f194c2 0x1a9c18485ed1852) (w 0x431b863f1126 0xf6e0b18305050a 0xf6c48d80d101e1 0x33da1edc163060a)) (q (w 0x24cc109835b090a 0x2f741fe810b0e2a 0xa2441288290f6a 0x402283c90b5a) (w 0x1b8a109c2850036 0x2a4461443ed878e 0x18fc52988730d4e 0xa640df801d0c6e)))))) (q (q (q (q (q (w 0x120c58788e10712 0x256416e82d108f2 0x16b40898a611242 0x1eec3e08b0302c6) (w 0xf2c57f89790ef2 0x109400082130832 0x2ac14282a31256 0x23400d85a90c06)) (q (w 0x5e40d182988427 0x16a45a885751692 0x17443a6440988f2 0xcc01780cf0122) (w 0x28ec3a4857b0afa 0xa640d182f709da 0x1e3c23c8bf909ba 0x109420483050f6a))) (q (q (w 0x180c055808d0546 0x4e43b440918b52 0xcf4140827f06c6 0x8d44d683b11692) (w 0xbdc37382990a86 0x21e402f80cf0e12 0x1cec35489df0c82 0x1ed403382fb0e82)) (q (w 0x10943c783111052 0x2ac04682a31256 0x2445fc85a90c06 0x58c52f85ec80bf) (w 0x17c5a88557060a 0x16a430180ab0122 0xa04143405f811a 0x155c2ba838b1692)))) (q (q (q (w 0x2ac046828916a2 0x11447c85a90c06 0x24ac00d821300be 0x290416482868123) (w 0x42c0a683530ed2 0x205441487b501b2 0x17c47c80450122 0x180c055821309ba)) (q (w 0xa8c212892b0b52 0x2d7202fc01b011a 0x277c49882911a62 0xc1427487410e7a) (w 0x1d02048c08d01b2 0xc142748091023e 0x29a048c08d01b2 0x29e0b4812f08ce))) (q (q (w 0xe2a08fc0bf1121 0x7cc44d80a70122 0x155c2b085631a5a 0x93447c808d050a) (w 0x297405585ad0546 0x137402f843d0592 0x99c12e40918036 0x183c26e808d050a)) (q (w 0x13b40bb8a3a814f 0x34b4048800904fe 0xa8c1288311014e 0x6c04682850c1e) (w 0x2602f843d09ba 0x1da2048c4dd0639 0x268437382df021e 0x54c1b485390a86))))) (q (q (q (q (w 0x8bc118814f02a2 0x10b421485ad060a 0xdb428683a5134e 0x137404682851482) (w 0x17c21d801b0546 0x4c405889f4814f 0x1da44fb810d10fe 0xec4320833d06c6)) (q (w 0x1b9c3a08235135a 0x16b413189b109d2 0x2fe42b180ab03e6 0x29c2ab8a5d049a) (w 0x1e3c26e808d0622 0x6c15187b500ce 0xa8c17c805f0876 0x2bfa004c01b0012))) (q (q (w 0x24412801b0546 0x43602f843b014f 0x6a42cd875b12f5 0x2f92097c5110a16) (w 0x8ec5328631152e 0x1aa44ef86411556 0x4e618282850002 0x32520a6c43d00bd)) (q (w 0x2f2c23089950ac2 0x53e0b683f709a6 0x265426888d11641 0x157c35a8a9d0412) (w 0x11e425f87150156 0x2341fb816d029e 0xd9a0a7c60f0b8a 0x2a1c6238b5d01ba)))) (q (q (q (w 0x18dc45c834110e2 0xff414280010c72 0x1d7c0a7874281bb 0xcc429288f90546) (w 0x36402f801b01ba 0x376046834311fa 0x374294852f0fa9 0xa8c3d940dd87fa)) (q (w 0x6c06e814f8a4a 0xc44002814e81bb 0xdfa06ec01b01ba 0xb45c5414f8c1e) (w 0x1c540b483bb08f2 0x183c0a780ab060a 0x23445c89cb0ed6 0xe443db800506f2))) (q (q (w 0x20425c414f902e 0xb4029813513ee 0x1d3c05881530ed6 0xcc407e80ff01ee) (w 0x1edc033814f0c72 0x1e4c40b80d90722 0x6c04680a701ba 0x24e2004c10d0012)) (q (w 0x17a016c56b094e 0x14e00484af131e 0x283c0808a790bcd 0x11e40a980b102ce) (w 0x10e42d5879f10fe 0x27dc2ab85a11432 0x26c45fc8015055e 0x6c12681f304c6))))))) (q (q (q (q (q (q (w 0xdac6088b510ac6 0x24257805f087a 0x20626e808d050a 0x27dc04085971419) (w 0x6c12681f304c6 0x2060048b510ac6 0x10b419b8a191885 0xbdc0408ae1084e)) (q (w 0xa140f982631362 0x6c12684dd011a 0x12bc02f843d17f2 0x2060048b510ac6) (w 0x340bc817f0525 0x2a044a840818102 0x18dc31f88930d4e 0x120c4708389037e))) (q (q (w 0x24944ac82dd05a2 0x16b4053c11314c2 0x1eec3e08163060a 0x404089790f6e) (w 0x23414280090036 0x164448f408180a6 0x18dc45c8873081e 0x19f417240dd8c72)) (q (w 0x254419181fb14ee 0x1aa44ef83a91126 0xf8c37b86ed0dd6 0x3740df83891872) (w 0x6a42ca85db0a72 0x269c2b08b130a16 0x1eec5308343077a 0x25e418287b7192a)))) (q (q (q (w 0xbc431688e702c6 0x2042e282f90c12 0x17c00d8001087a 0x14c08b8009095e) (w 0x241aa808d050a 0x12ac1e440538722 0x12bc02f801b131e 0x2c1c2f1808f0722)) (q (w 0x58c00440818012 0x3de43f81e681bb 0xe6a086c4050879 0x54614b814f802a) (w 0x2c40b38a0f0201 0x5440f380f70f3e 0x17c26e8b65021a 0xe4406e8009095e))) (q (q (w 0xb0c15c801b04c6 0x3c207bc0530582 0x25e41e587bb0226 0x277c3208a6501ee) (w 0x158418d84e90e82 0xbf4257801b0aae 0xe4406e808d050a 0x2ac2d6800900a6)) (q (w 0x1eec05340f78102 0x3dc5a889790796 0x12bc00d80010b5a 0x374046828505fa) (w 0x20405580530722 0x5445b240a78012 0x98c16189b1073a 0x2d442ab831b07b6))))) (q (q (q (q (w 0x20844bc8bf909ba 0x14c00d87c1109a 0x2ac04682850722 0x20605380090102) (w 0x2b342548a0f025d 0x25e464a89a70ac2 0x18b412888e7087a 0x17c00d80810c12)) (q (w 0x23417e8009095e 0x263c029839101ba 0x14e00484af00be 0x17e00484af0299) (w 0xb7c1f1876f07b5 0x1aa44608323097a 0x16b427487410e7e 0xf6a040c30502c6))) (q (q (w 0x1dcc42688f1067e 0x2aa040c0670102 0x14c0468081011e 0xbe40048b510aae) (w 0x6c02f841912f2 0x16b41b040818012 0x155c3e083b90156 0x13745a882f914ba)) (q (w 0xfa047c75f011a 0x1bb435e84b714ce 0xf8c1ef806114a6 0x1e444788b671172) (w 0x23c1e58343169e 0x6c04682850002 0x1eec20c8163095e 0x20400480530ebe)))) (q (q (q (w 0x2dca004c39100be 0x564094403f81a2 0xa3c17e8d4680a7 0x27aa02fc25512aa) (w 0x74c60d4081847a 0x254408082d514ee 0xc1448f8323059a 0x30b2047c25502c6)) (q (w 0x185c0db40a785ae 0x5bc48682190c72 0x314142800102ae 0x2074249804a81bb) (w 0x146466d85470326 0xd5c234816915ae 0x299406780d501ba 0xd0c18282c7123e))) (q (q (w 0xc3440a835d133e 0x1e2c12a84f51102 0x2340048005102e 0x205c06289b28097) (w 0x1a3c45c8009000a 0x90c46b404b8096 0x12c055843d14b6 0x922025c0050f16)) (q (w 0x1e2c44786fd0a9a 0x16e467440f78c16 0xf441eb812f8f36 0x12c21e860b0986) (w 0x12c097843c829b 0xf4c605805e825f 0xf6402f415187aa 0x544511850b0352)))))) (q (q (q (q (q (w 0xb2c437868310e6 0x23414280ad0bba 0x17e004826f09ba 0x15bc28681b90549) (w 0x4bc02f85bb03e6 0x1e2c0468285029a 0x10f426e860b142a 0x2413780050096)) (q (w 0xc1439d899080bf 0x76419e82cb149e 0x2bdc5a585e10bb2 0x2ac02f854d0122) (w 0x13740468a1501ee 0x241378005018a 0xecc025843d0c16 0x684128404b8096))) (q (q (w 0x2eca02fc14b0c12 0x2b6566874d02be 0x1b9c07bc46b03a1 0x2b63c7894f015a) (w 0x34406a80dd123d 0x55c48688770d1e 0x13d418280ad0ed2 0x2b60e780c504aa)) (q (w 0x376062816313d9 0x12c21d8343015a 0x23414282a50c12 0x1d3a056c00904de) (w 0x3dc5598acd02c2 0xc14053876b129e 0xa940568793104a 0x23413782850c12)))) (q (q (q (w 0x31402f804b0876 0x282c23b40a78012 0x1a3a056c06112c6 0x270c22a8401189a) (w 0xa14000865d14a6 0x1a4c31f80fc81ef 0x294c07b82c700b6 0x31412a82850002)) (q (w 0x32b43b440f78a4a 0xb2c16b87890bba 0x105a07ec5b70bfa 0x21bc097c68911f6) (w 0x234412834301fa 0x17f4016805f0876 0x31402580a70156 0x4cc055402d8012))) (q (q (w 0xb6016804b014e 0x2f82025c0c10159 0x230c06880c1030e 0x418281231316) (w 0x24aa02fc255050a 0x306c4b7402d805a 0x18fc351808e814f 0x9bc107408f9126)) (q (w 0x3060468009015b 0x1eca07ec26b052d 0x230431541338d0a 0x30120a5c63f11f6) (w 0x9540ac814b0d12 0x52e00480bd011a 0x1a2431f80bd18b9 0xb40a583110552))))) (q (q (q (q (w 0x536046800904aa 0xad40318be112a9 0x1914084807303c6 0x294c08c811b0c66) (w 0xa1400080d501e6 0x1a0c43982e3017a 0x95415486890c9e 0x100401183a714aa)) (q (w 0x347420b858b07fe 0x23ec31f80bd09ea 0x2412a82a90d12 0x52c188814d011a) (w 0xc140784063805a 0x17c42d580ab0632 0x3f4135839d16ca 0x2d442ab84dd011a))) (q (q (w 0xe042d9809902c6 0x8140608bff0d82 0x1374016884d0f4a 0x23d406040738b52) (w 0x1e9403984070672 0x66c4324073805a 0x2d442d480730182 0x374004407389ba)) (q (w 0x1cc04cc02d1076 0x23b4439808e80e7 0x10e2047c6830d12 0x4342518a330a12) (w 0x13b41a78c8d0af2 0x278c0c08a3b0122 0x33c06a87c1011e 0x2ac18288770456)))) (q (q (q (w 0x427a8a5d0ac2 0x2134257808d050a 0x1cc004802d018a 0x2640b18b5109ba) (w 0x23e4e3800880e7 0x23c188407380e6 0x2aa039c073005a 0x183c387825d043e)) (q (w 0x1d2c0b686831126 0x21bc344863f01f2 0x234016882105b2 0x1cc3b38009018a) (w 0x17a4055406380c6 0x9cc2c38a9d0aae 0x162c307824f07ee 0x205c4cf87eb0f66))) (q (q (w 0x23ec07c874b00c6 0x1a0c34488930c7e 0xb6404680c510de 0xb403988210012) (w 0x13a446989ae80c7 0x2aa047c5ad060a 0x2d442ab808f0e1e 0x234004802d1042)) (q (w 0x2460398063102a 0x326415284350cd1 0x1a643018321095a 0xa1452e855f160e) (w 0x1e2c004826f011a 0x2660398063102a 0x48c11080d500bd 0xb64047891d060a))))))))) (q (q (q (q (q (q (q (q (w 0x264055825502c6 0x2084046800909ea 0x205c0318815005a 0x3fa02fc0730122) (w 0x10415240639646 0x234004826f050a 0xb4188804180be 0x2d8c611868e805b)) (q (w 0x2ac046800905b2 0x188a016c05f005a 0xd4c2af8041068e 0x3024349896b0846) (w 0x11e400486b505fa 0x180c52e8595172a 0xb402f808d01b2 0x241378285054a))) (q (q (w 0x126440b4009811a 0x10619e81aa805b 0x17e12a83051315 0x24067847b0395) (w 0x1ce00487b91142 0x1ce03980c50289 0x34fa046c3870035 0xd0c1a286890c3a)) (q (w 0x1a6c33084950366 0x6b406282d305c2 0x1eec070813307fa 0x1ecc1ac80d904aa) (w 0x12842538c94811f 0x2660d982908123 0x1fd444c89e11515 0xbaa055c7bb0ebe)))) (q (q (q (w 0x1b2060c90117f2 0x30c2036c09510ce 0x243df4085810a 0x2b2c64a40dd8f72) (w 0x2a3c4a58bcb00ee 0x5b424f8b850c6a 0x2ca43a1875f07ee 0x1b5c32088b90662)) (q (w 0x3645ae801b0dbe 0x1ee41ac8779011e 0x1de3d983fd0012 0x23e2b3897f0be9) (w 0x292a078c009063d 0xf7423c8b8514e6 0x2ed40eb84b70e86 0x3ce0b187790dda))) (q (q (w 0x67c29f89d309e5 0x12ac58540fd83ea 0x6fc38380fd021b 0x1edc0b187790f5e) (w 0x3f607988791172 0x6c411c8c3b0ced 0x12dc1ee83c10b12 0x2d435386f703ae)) (q (w 0x29fc07e863f0c82 0xa7c3d680f310f2 0x58c07887b70a86 0x1eec3d789c70036) (w 0x1f0205ac603073a 0x145c05c40f1938e 0xb74168898d0bd2 0x2e60b185ad124a))))) (q (q (q (q (w 0x2c3405c829f1605 0x6c0b1809d08fa 0x1ebc05a87c301e2 0x243dc87c10f76) (w 0x36419640b5873a 0x1b7c320806281e3 0x2dc1af8c010842 0x1b7420188ab0186)) (q (w 0x1ebc0b189e701e2 0x243dc839d0f76 0x2d43d987c107fa 0x1c7c381832c80c7) (w 0x243dc87af1646 0x2443e140b593ce 0x33c1a980890872 0xfec05a80ff0706))) (q (q (w 0x1acc05b81910b22 0x277c32088b910f2 0x1bb437788f70d52 0xcfc61c83e30dee) (w 0x1ee43dd87af0226 0x2263e080630012 0x31e428b8315081d 0x294c38f87030b22)) (q (w 0x277c3548807003e 0x1c1c37688791172 0x7e37b8641037e 0x2465d587131929) (w 0x2c7422185651929 0xf741ef848d0e86 0x7c0eb84b7176a 0x4340fa809105fa)))) (q (q (q (w 0x1ebc2f184ab0c06 0x106400487b90ef2 0x2c3405c401f8f76 0x1f0c5818a61013a) (w 0x1eec00487b90f5e 0x279c14f87ad003e 0x18c0b180890f82 0xe542508a10803f)) (q (w 0x2262548c9480c7 0x95c13a4091889a 0xc8c194821b12a6 0x33e449787c2813b) (w 0xe3c3d640b58f66 0x7c257843d016a 0x180c5d540b58f82 0x55c05e89528173))) (q (q (w 0x1b4c39a89be81e7 0x3f4328811a81fb 0x48e176801a81fb 0x9b2099c19d0035) (w 0xa0c00d414b84de 0x336066801a829b 0x6a0a8c1970035 0x98400d416f853a)) (q (w 0x5e6131801a82ef 0x6a0c3c2e70035 0x66400d419185d2 0x65e0cf801a8327) (w 0x6920ccc1a30035 0x9fc00d419d84de 0x686178801a833f 0x6a0d1c9f70035)))))) (q (q (q (q (q (w 0x99400d41a5928a 0x6b6595801a8357 0x6a0dbcb4d0035 0x2a3c00d41cb88b6) (w 0x74e1378ca283a3 0x6a0ecc26f12e9 0x2f0c00d41e38c6a 0x8161378af683cf)) (q (w 0x2762107c3130035 0xbbc00d421384de 0x8d61378474843f 0x6a0eac26f03a9) (w 0x5ec00d4251968a 0x2e005801a82f7 0x6a111c26f0445 0x93400d425786d2))) (q (q (w 0x32e065801a849b 0x170a00dc0f10035 0x313a011c0230042 0x5540a340f181aa) (w 0xfb443041558e96 0x13ca12ec5ad0bd2 0x9862a185890756 0x61e0bc81870299)) (q (w 0x112a131c2d10699 0x2f2a132c49108c2 0x12842f9426782d2 0x7bc3b8426b8b7a) (w 0x23b445c83cc83df 0xb1c15682e484db 0xc1435489df0646 0x1d9c159882084df)))) (q (q (q (w 0x9ce16582d705b2 0x207c00485171031 0x18ec103858084ff 0xa0628d8818840f) (w 0xa0e2a2819709e5 0x17d2143c8791759 0x355c0d2428f861e 0x24043df42938baa)) (q (w 0x1c7443c8084852f 0x169439286a90646 0xa763038b98810b 0x68c0a6819703c5) (w 0x48c099814c853f 0xa8e0cb814c8267 0x18745868225120d 0x114c380870515a2))) (q (q (w 0x128c04442258a7e 0xa9630486f08113 0x255c08a82f50111 0x1ecc3e0877905e6) (w 0x7c3da408980ae 0xff442d401f8856 0x1efc152801f0f66 0x45647f89310b4a)) (q (w 0x21843df838f1605 0x178c3d98a6f00ae 0x13d400f82968553 0xab608a873d0552) (w 0x2ccc3a1816700d9 0x2bcc11382310382 0x15043bc898d03ea 0x1d7c25a8a67154a))))) (q (q (q (q (w 0x58c25d83dd166a 0x1ebc07582950dde 0xaa42f18b0305fa 0xab415281150e7a) (w 0xb2c43681a080db 0x7062f38c510b1a 0x26340368241164d 0x299c25a875f0382)) (q (w 0x1a943d78163166a 0x1cf455285410dde 0x1694392868b022a 0x1b615682a50f7e) (w 0x1445de8b550b09 0x1264075829b0872 0x179c17e8b030aae 0x2fdc2cb85ab0bd6))) (q (q (w 0x1b43da860d1672 0x1cf415482ad0a82 0x1462f184f5022a 0x129c250854d1929) (w 0x2d41db80e1111e 0x1f0c3bc8a6f0f7e 0x125c37e406d80a2 0x4563bc80e10c02)) (q (w 0x70627a842b052d 0x1ed2113ca6f0f7d 0x3e20e0c06d0382 0x10429a4231818a) (w 0x10643c82d9018a 0x1d7c03980770f59 0x107436b88b91652 0xc3df860506b2)))) (q (q (q (w 0x1ed40e087b307fa 0x14602887c300da 0x12da036c60d09a5 0x1c8c46087b502c6) (w 0x1ee400487bf0b4a 0x88c116821e8383 0xebc306817101ca 0xdc1a781c109ba)) (q (w 0x1de42a08ba51696 0x1efa0e0c0510f72 0x2c0a04dc0090136 0x224c02088610016) (w 0x1c9438e871b0d16 0x243df85e30b4a 0x181c38c8c948083 0x1ecc5fc855f127e))) (q (q (w 0x87e00487bf0006 0x1ed410f80410f85 0x1ee40e087c10136 0xf040d8404180a2) (w 0x30e4028cb57037e 0x2d6204dc16303ae 0x157c0e0c7c31606 0x155c3e080090f7e)) (q (w 0x8b6199800a8447 0x1f0400487bf0446 0x2411687be8447 0x2afc3e1422d8f82) (w 0x95a120c1850b8e 0x21e40ff82410a72 0xe942d2822f0e3a 0x11e4111850d045a))))))) (q (q (q (q (q (q (w 0x243df84dd0082 0x157c3e142238f82 0xdc2208298845b 0x11e43bc84eb09da) (w 0x24257804109ba 0x1f0a111c2230a82 0x150410f87c1030a 0x1ed400487bf0a72)) (q (w 0x2fa410242418446 0xdc3ef88cd0016 0x137412084eb09da 0x9062f181c0840b) (w 0xa5600483330f7d 0x170a109c2130f09 0x13ac276833d0302 0x84c3e04297818a))) (q (q (w 0x84e11187b5052a 0x1f0c27485ab19d1 0x169438d8893022a 0x1ed400487bf0f5a) (w 0x2c10285570446 0x9043df41158426 0x2c10285570012 0x8b408a87c10426)) (q (w 0xa9400f4115840a 0x7e08a87b9044e 0x245a044c1670111 0x14e406c8c79140e) (w 0x137400584eb0f5a 0x7fc19e8a6f0f72 0x277c45c88790a66 0x1042d287250e3a)))) (q (q (q (w 0x45600f87b300ae 0x51403989930ebd 0x181402b80770f5a 0x1ce05a87b50f66) (w 0x1cc3df407781c2 0x1ce00f80e1022a 0x243dc808b00ad 0x1cc3e181150f7e)) (q (w 0x18e2045c01f0f66 0x5143a1823103fe 0x22c3d6860f0816 0x2d43da805708f2) (w 0x1ecc07081150f7e 0x272a020c041003e 0xee42e58731118e 0x1f0c2d680410ebe))) (q (q (w 0x1ecc070805700e6 0x5143d6401f803e 0x15c1ac89930ba6 0x1d7c0ab842b0f66) (w 0x702020c0090f72 0x2c12b821f0aae 0x14e43af81c31202 0x1fd402087bf0a6e)) (q (w 0x40401d871680e7 0x22e43fa815701f6 0x1694392871d0c82 0x1043df875f0f76) (w 0x119422f8c95077a 0x10600f80730f82 0x1efc0018bf90f65 0x7c2338461192a))))) (q (q (q (q (w 0x1c5a039c7bf1682 0x1eec05881b70072 0x1ce03980408073 0x33042d78c371855) (w 0x22e443c840f067e 0x2dc49d86d70e0a 0xd641fe8bb916ba 0x11a41c787c08117)) (q (w 0x2c0c14840e1803e 0x1eb404581b500ee 0x2f0436f89df01c2 0x1eec3d983fd0036) (w 0x32541de84e10f5e 0x243dc846708c2 0x11a43e0837100e6 0x1cc215801f0082))) (q (q (w 0xcc1d8812a8037 0x2b3c112404188e2 0x224c460816305a2 0x1c6c39188b910f2) (w 0x6142d282010e3a 0x13843d787bb1792 0x1ed42e280b50f7e 0x5dc14f40738036)) (q (w 0x26c33b87ad042e 0xe453f84b70362 0x22e443c88c116ae 0x1c7439186a90c82) (w 0x16941ef83e30e4a 0x1f0c1b8816311be 0x11c405a87bf00e6 0x1ebc3bc87bb0b8a)))) (q (q (q (w 0x6c3da801f09c2 0x1cc0e587c080e7 0x6942b3820680ef 0x1de42fe8a2f0a82) (w 0x22e03987c10b6e 0x28bc2a0808f0349 0x230425e83dd0bfe 0x22c3df85a50e46)) (q (w 0x1de403b875f02ba 0x1f042db801b0f6a 0xbf4546407780e6 0x1a8c23c86650117) (w 0xb5c33d826d096e 0x325204dc15d018e 0x1d7c231846b079e 0x1ed400f80770136))) (q (q (w 0x15c3d987c10036 0x3043df407780e6 0x7c231846b192a 0x1cc02b87b30f82) (w 0x1d0c0ea80888137 0x8cc15f80c502c2 0x1ecc00d87b50136 0x22603987c100ae)) (q (w 0x18e404e88f30155 0x114c5338c390d46 0x57416b867b04da 0x1d7c06387af0f76) (w 0x1f0c00d87b50112 0x2a04522408980ee 0x1eec0ae8c311112 0xb6c2d2871b1126)))))) (q (q (q (q (q (w 0x105c19f86970b16 0x1c7445c841107fe 0x1c8c46084530f76 0x6c3da87bf0b4a) (w 0x26e3d780770f86 0x784084815d0231 0x2746188664813b 0x1a0434b86470136)) (q (w 0x105c20083ff067e 0x1aa43d787bb0822 0x1c7445c87250ca2 0x169439188c108a6) (w 0x1dc3e1801b0f6a 0x26e3af87f50f7e 0x53459883651201 0x2440a086bb0332))) (q (q (w 0x15c3d984410356 0x22e404480390342 0x1c8c46084530e3a 0x6c3da87bf0b4a) (w 0x11ac64a80770f86 0x1f0400f809b08c6 0x484021401f80e6 0xe40d0875e8073)) (q (w 0x67c3d684f3067a 0x150411981450596 0x1dc3e18089003e 0x6c3da80730f82) (w 0x105c1cf8a8a8037 0x1ce4ed814c803f 0x53203bc08f12ad 0x255c36240898162)))) (q (q (q (w 0x372048c11d021a 0x6c3db82eb0a2e 0xff405f8bc48037 0x1be40048c8e8137) (w 0x2ae28b84fc813b 0x1bf205ac5210091 0x208c45f849f0486 0x2aa060c78b0c16)) (q (w 0x2d402482110012 0x224c67e89548093 0x202a055c30b10e6 0x2d600d806b00d2) (w 0x184a06ec16f0035 0x1152070c0d101aa 0x38448c8c0d007a 0xf60c786530cb2))) (q (q (w 0x2162070c0051045 0x10409a4115938e 0x1904345803c8083 0xf62d2872513be) (w 0x16942c586250e39 0xc3f0411d9746 0x95401e41218fc6 0x4ae2c886dc807b)) (q (w 0x182427685950bb5 0x73c05641358a82 0x90c1f58292815b 0x1e2c2a08135054a) (w 0x5060e780ad0092 0x5cc0728a1d0829 0x2b40a083eb0526 0x1242a082a50486))))) (q (q (q (q (w 0x73c304878b0bc6 0x1d2a056c0c10012 0x1a2431f82310c9a 0x15041c8827310de) (w 0x1824056801b0092 0x1d9c31c8c5c815b 0x19c165846904da 0x3141ae8233054a)) (q (w 0x1f84150801b028a 0x67c11940ad815a 0x184529855c8183 0x230408080fb1872) (w 0x18244bb40e58c7e 0xd2c05740ad815a 0x242a057caed0692 0xcf409741418c82))) (q (q (w 0x1692097c4f310de 0x1c6440e416f92ca 0x16e42f3855719b6 0x224c4118b3b0b56) (w 0x183409b85a50e36 0x69209bc0ad103e 0x22e42c28c3d0ad2 0x1c9438e82390d16)) (q (w 0x1d9c1f585a50ff2 0x15043c584690486 0x2b440f82cb0c1a 0x1b423c813682e7) (w 0x16e466d881d07e2 0x18340b9806d9676 0x1b6306806c826f 0x1694063826d0e39)))) (q (q (q (w 0x56c3a5807d034a 0x1194121876707d6 0x1e2c09b806d08d2 0x1b616580ad103e) (w 0x51c38e826d03cd 0x1e2c0b580bf0b4a 0x1d9c12181530596 0x1b4056881f024a)) (q (w 0x32c40b8881c818f 0x5ac0b481470cc6 0x31c59d85b90b76 0x18343c5806d02a6) (w 0x552036c0ad103e 0x1d9c056881f02d6 0x4960aa8766818f 0x7cc049803302f5))) (q (q (w 0x49403e808303da 0x1c7434588b9187a 0x1e2c06385a50e4a 0x1d9c2ca8465143a) (w 0x90c33183eb08d2 0x1b43068a2f0f0a 0x1354036c0ad103e 0x1c9435481f080fb)) (q (w 0x1c8c460871d10f2 0x98c5408ada8127 0x299c34b8389010a 0x1aa42d6816510ea) (w 0x230438d88930e4a 0x6a042c5a50e46 0x2d0c0f140c78326 0x305a092ca2103a2)))))))) (q (q (q (q (q (w 0x142c28683530352 0x23a44ce413781b2 0x8fc33b41478bea 0x20dc19183290602) (w 0xf1c37d41558476 0x56e2c6855309d2 0xc8c079821b0de9 0x1c9401d86a90d16)) (q (w 0x16945c88b930ff2 0x35720b2c0bd05ae 0x55c3b8417382c6 0x5ee1c2848882ef) (w 0x2f8a038c5b700e1 0xd3a0c2c7a10012 0x5fe1a8833502fe 0x64e1e18a6715d1))) (q (q (w 0x666004851f0dc9 0x27e420b82cb0111 0x13c409d40899172 0x1afc0c286c102fe) (w 0x4ee360817f09e2 0x22f20c2c5210d7d 0x1b040c2817f0676 0x67c28b809c833f)) (q (w 0x4ec1c9838d0732 0x5fc19d88bd0d7e 0x640a7419f8d82 0x4ee00b813a829f) (w 0x15a0d4c4970491 0x30d402b41b78d62 0x70e29488528383 0x15a0e5c52915a1)))) (q (q (q (w 0x5c06541d19266 0x75624083be8197 0xa4a0f0c5ff040d 0x30c01141e78bae) (w 0x7b6125801a8047 0x6a0f8c2a10035 0x91c00d41ff849e 0x76e0ed801a8403)) (q (w 0x6a035c06b0035 0x54400d406980d2 0x6e60dc801a82a3 0x6a0dec1bd0035) (w 0x66c00d4195832a 0x7760ee801a8337 0x6a0ddc1bb0035 0x77c00d42058722))) (q (q (w 0x7260e781c88037 0xafa0cec1cf0339 0x2fc02941cf839e 0x2914363832280a7) (w 0x81e06384ee83bf 0x2c7a109c5170d7d 0x14e447185a50b1a 0x87e10386be842f)) (q (w 0x13bc2758181042d 0x6140cf833b02fe 0x72611781c8830b 0xcec0bf8521043d) (w 0x67a0c2c1850a4e 0xb64490419f938e 0x6641038212842f 0x1b940cf833b02fe))))) (q (q (q (q (w 0x5fe0c2880b0012 0x56a0c2ca81121d 0xa34148825b0442 0x21e4018809282b7) (w 0x230425e83c10e3a 0x14f40ad40318e46 0x24e2d6830509d2 0x1d40ff816d1471)) (q (w 0x56e0de801a80eb 0x5b60dd81c712c1 0x6660f681950035 0x13c023819f89ae) (w 0x1f243cc86550a4e 0x67a023c7a502da 0x135a0b6c0eb0f4a 0x5b407581dd1356))) (q (q (w 0x137428683d30c2a 0x1f243cc86550a4e 0x84607416d8f4a 0x16940b28b910e4a) (w 0x5b2010c0bd05ae 0x82023c1bd008e 0x334099402182ae 0x48c5c141338b32)) (q (w 0x33409e8c99027e 0x18641be8898819b 0xc8c35186a51172 0x1a043238109056a) (w 0x12f422383c10746 0x2f9209ec0bf096e 0xad410d81fb0076 0x190419183290202)))) (w 0x4f437b88070d52 0x2024424809f017e 0x4262248108827b 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,15100485719),(2,2072663),(3,7181353014),(4,2040039),(5,127008962437172),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,792724804889280552),(15,102769025321350853155880980),(16,544993833457721373),(17,1531393201653489669),(18,153935319040007),(21,563003285104361501),(22,1026944425064693846),(24,113945870621598622190895136),(25,1613965),(26,125909249327253),(28,4685909881273503375389),(30,299612320805108282126986706948),(31,1261061225668837395),(32,623989486914594007525918670988),(33,11806488217657130016797),(34,16913186940),(35,9298199445277173030952),(36,16980410582),(37,454892702778261509),(40,4237577195675992614271046580974133234155053088),(41,106398017173123666428043293),(43,1015895),(44,138554371768461),(47,4685743240939995136020),(49,1148544363515281623),(52,79723788034088),(53,79723788017704),(54,1139536614907363414),(55,1130507972356915350),(56,1153061709319610556),(57,12544632744719982034996),(58,8301741978034516303912),(59,5192928284428645698096718912176285),(62,1139534415145148502),(64,14610298719827592052753),(66,314474553374939047715848863761),(68,15385386288375780638772),(69,140204712902719),(70,1148557007630123060),(71,9445881521099062771887),(72,9445881522746920550557),(73,7748821396721232047091291884281878),(75,1117016417612955768),(76,11437445230550092996630),(77,5838921757),(78,981897982155620454),(80,69827109331031),(81,1139534965237276850),(82,8707750515283405938852),(83,421971238626584755520611908643265645445126),(84,9335043405928150999180),(85,15237582629110666403887),(86,139104932773974),(87,1416241616613740123141607558448487524460658708),(90,9150242665829321605160),(92,140204444344510),(96,1139547610291675188),(99,125905154768936),(100,2576140869556192473976843096408108),(101,77077212075463598836686900),(102,77076068386338228367564852),(105,14093884498192760496175),(107,15090697696477651927048),(109,463901001544630279),(110,12281348136),(111,25994340335139282386731012),(112,139654957023358),(114,1062190941012775669417600352276),(115,572010484828733460),(118,633902377621617324592161013894),(120,1261038134985129991),(121,1441321209106374685),(123,119990573529169358836113412),(124,18790645777),(126,4611956251999162499084),(129,1842159718756704288),(130,208915733127276),(131,1153060608063275196),(132,1270060728543567890),(133,38388006936212297639977001),(134,1153061706769203362),(136,1148538315999994006),(137,563005485268705312),(138,139654889193525),(142,68727597793348),(143,47832447131677),(144,963870383936372790),(145,103915459944500),(146,631412290155629643059306758196),(147,4464589500728956346397),(148,871612556682229075378530680852),(149,28039694172180),(150,712757),(151,71335072704672208211320852),(153,1130498624762978356),(154,1139547610291863716),(155,103374595630360214433882167),(156,1072094462028075512766350565408),(157,89619191332988),(158,5030334716633707635479629548150797),(160,238047019139092),(161,1135037413527888044),(162,16711606324),(163,96723511450691433173458976),(165,837769598262722613),(166,846774597487591476),(167,119860929085644),(168,90718635196456),(170,123624471543818437576171552),(173,8523220017553651859496),(176,6509723665),(183,68727597465660),(184,139103322087600),(185,15033663521),(186,13691822245),(187,136349911810081),(188,12550823988),(189,12913153249393488019533),(190,693278461854797997441164959776),(191,9798992004),(193,136354877866025),(194,7748194942241065057763209997778960),(195,842263300809064500),(197,28320028682343657189770624113516424199377566875652),(198,436893146467713044),(199,93098061459255695694430212),(200,139100906020916),(201,4259921471595942850919671855619228376039260192),(202,125905692565544),(203,125905692565556),(204,1031419433564831784),(205,125905155432488),(206,774709854475821097),(208,139100905775156),(209,851275997957562420),(210,1139514621251829812),(211,1144038014772559993),(212,1148541615004549206),(213,118208037281844),(214,1026875694246166568),(216,8276163990502581445083038784962604),(219,69825498636358),(220,127005338427432),(222,127005875298344),(223,1842126183652057120),(224,229256362385485),(225,4021840609816753848364),(226,314468810091671994512376594440),(228,860287595594170409),(229,32946918338680239438708780),(230,1035927981531652230),(231,12214247465),(232,69824827482167),(233,123151745196053),(234,15827878430676097884181),(235,23623114832),(236,10469416981),(237,11879637032),(239,792318199059693733758357471254),(240,9408979019155319005346),(241,9408623198495906701364),(242,1806001728584532012),(243,76472712488368409553420340),(244,140202833453177),(246,11879686184),(247,1117016417008582684),(248,16711606312),(249,102266259734690),(251,9408879927867479441540),(254,14020966716627682312237),(255,11879456808),(256,11879702568),(258,16710533160),(259,1031448572635545640),(260,140753461969069),(261,114860939934234693262360653),(262,66526292525111),(263,1148557008703864884),(264,139104865665144),(267,572025875844210720),(270,7674624745370176069774),(276,1035951623715627110),(277,4685950429613470949417),(280,18790916113),(281,139104932896956),(282,824224709687910453),(283,138550679355445),(294,127008962355252),(296,125909249400884),(299,8781713155606768435252),(302,63473212974266446591045718230008610878),(303,262462330902642123870004674578),(304,1153047412446986404),(306,1148541614735728785),(307,1153045214564819101),(308,1387177408398270484),(309,1153061708313092311),(310,229252201357332),(311,71947041444919403689405532169012740118),(312,436900846740586551),(317,186922479812617),(318,9445881510652964102334),(319,117655798063190),(320,126458199482454),(321,125907236134964),(323,15385615989551580291132),(324,572025878663061559),(327,77380661420844620061180066),(331,12545173208565467070517),(334,140202833731774),(337,8449455560357066211380),(339,16644489257),(347,126941712344346214680379418),(349,6247229765882061438279230744231942),(354,1396185707164614678),(370,307041168527758110209454997532),(381,1720444885033271351),(388,1720444884026351671),(391,1148522920622260386),(392,138555176222816),(394,1639370194458026028),(402,9445872513899338244253),(405,140204444491991),(407,1540300898059345987),(408,18790662161),(409,125902470979637),(416,229256563826765),(423,13691822212),(433,4563640328),(439,1026874047126208553),(442,572023679639805972),(443,125358687879268),(452,15053020595190753755202),(459,1148556458747240655),(473,139103724937437),(474,10939777145),(475,9408979025201693687970),(481,115465402853049207104331808),(482,963856090553565245),(487,140204712845519),(500,262472305868950137102397882384),(505,138553901154345),(508,15237402456538739040278),(513,436899197472735254),(533,16711950551),(535,572025875844038685),(553,193522570109007),(555,22817562677),(582,311992929939422362203222278210),(611,1139537164662710374),(615,8302034751047588880529),(616,1153035866635477154),(618,125358687854678),(619,8523220015354763034774),(621,6896281737547621384237903067496468),(623,15436906723),(627,1139534415212552337),(628,1720444884832075831),(638,139103657705574),(647,391851654649405478),(650,125359358943328),(652,9445872497402972487837),(665,22817726532),(670,1711436586065633325),(671,1639370194458083372),(694,1062975419832369284),(697,126456656355462),(713,1927607717301207090),(728,208915598770235),(730,4685968444562810036279),(744,34087612104721),(778,117661570228358),(780,3449113),(781,279256164393451528),(782,1751958533056086060),(783,1823994134176776196),(787,18135842874288826334003220),(789,12988039205702968016916),(799,3514649),(800,3547417),(801,3186971),(805,3416349),(807,3514653),(813,15238051006225121468471),(815,1139535514053419196),(818,1441205211233746973),(822,136354743648297),(823,163422896224259110650398244873),(825,1153061706299728048),(826,1819512527466643500),(827,1842030525603495980),(829,23689863197),(835,1139534415682314385),(837,3547445),(838,126458870407264),(840,12987660880249826844704),(843,14942340130748496445506),(852,3547457),(853,3318111),(854,1153060606586519697),(869,175930249445405),(872,126459139850336),(874,1148555905367113890),(876,1878069772278186061),(892,1117012568181407864),(893,4095636594410358423596),(894,9445881522747390787746),(900,120411020517526),(901,139653412798505),(904,544965794635972630),(906,572025878461734967),(907,1531282152656896006),(911,14611532850166615097376),(916,66526963753015),(919,139653278580805),(924,139653278580857),(937,436900843653169172),(961,1148536114761842854),(963,125356540370998),(970,572010485298741277),(971,15436906617),(972,138553901154425),(979,1724912745834659862),(996,138553766936697),(1006,140204712960220),(1020,66524480405536),(1026,126457663250599),(1027,23689691141),(1032,96725430024628251178475549),(1033,1153061709319880919),(1051,1842030525804879918),(1056,1396149973305188390),(1063,229254952878133),(1070,10330721647072387530757),(1076,4685909895567288565780),(1079,169328817659957),(1080,3383639),(1081,3383607),(1082,1585320400316006417),(1084,3416445),(1089,130857387319462),(1092,1819512527667970077),(1093,102761867804491421656858628),(1094,1148544913740849359),(1096,47832447131668),(1097,3383679),(1098,3137917),(1102,421967083977700032731452289480930447474692),(1103,11437553349376742924335),(1105,14314894102872073764880),(1106,194067829268509),(1107,140203706269883),(1108,126458870571104),(1111,38387453493361538668937248),(1113,9445881510652762488994),(1114,115457101791187840623108118),(1116,3416405),(1119,140204712927439),(1120,3514721),(1123,3449173),(1124,175926021685277),(1125,169881056706592),(1127,175930249420817),(1133,1387138925356941332),(1134,1153060608197492924),(1136,262470492037476332793191841836),(1142,3416373),(1143,1153060606586618013),(1144,53330877587464),(1147,436893148883714068),(1149,3514709),(1153,8120721461),(1155,1720444883154198590),(1157,153934379614228),(1159,32038674262801896899411984),(1161,139103590449189),(1167,1396185707164614694),(1168,572025876179771424),(1173,16980582616),(1175,17114800344),(1176,3449175),(1180,1153061709319880926),(1181,222655533981702),(1182,126456051998774),(1183,140203236532443),(1184,18858147860),(1185,37385542991880),(1189,1153045214363517085),(1191,139102919516317),(1192,1441221703438303264),(1195,1139514621251829917),(1196,4686022487209387999264),(1198,1153061709118496958),(1207,1396185707164639270),(1209,77078282337941328869294242),(1214,169333179736117),(1218,8781663611061588770958),(1219,9445804942310728138925),(1227,126454307168284),(1230,140753461944496),(1233,1139534415682830481),(1237,127008962355364),(1240,1017933926738911410),(1241,22817841172),(1242,22817841234),(1244,139653278580777),(1246,100066027552789),(1251,1024053),(1252,228700566224904),(1253,22817726493),(1263,3547447),(1265,169328482099236),(1266,208923115102330),(1269,1783483730447679532),(1271,37385543008276),(1276,229256563556412),(1282,1153060608197550268),(1284,139103590695076),(1289,436893146467696648),(1290,9445872502354264948909),(1291,125359358738473),(1297,127008962560166),(1299,1008921229388414992),(1310,208915733127228),(1311,8781650092566125265041),(1313,1720444885033402430),(1314,66524614623264),(1315,9445881505702812680354),(1317,9445881505701738938530),(1318,138553766936645),(1319,1878038432035807252),(1320,140203236565127),(1321,1787965339640979460),(1322,153933574225940),(1323,1270064574820999191),(1324,1261030437799829509),(1328,572010485097414688),(1330,170428463505427),(1331,1585336894333083680),(1332,1153061709319692478),(1336,53171269930239331421684263434072408068),(1339,14094708658021262041135),(1340,3137817),(1342,25502392427),(1343,25502392379),(1344,1720444884831576111),(1347,22817841243),(1348,229256563490836),(1354,123314344747334449559617602),(1358,1148544913673683120),(1359,15301812327),(1361,139653412798585),(1364,175934544527392),(1365,1441221708136013856),(1366,1004420926618452022),(1368,991299),(1372,1148555359436914878),(1376,14093884496543492988990),(1380,169328482099229),(1383,114860497212376374477168672),(1388,1819512527466668073),(1391,32038969464750270773895174),(1394,63478284034711521827191134588122882070),(1397,22817759300),(1399,9335169515514481582200),(1402,136354877866085),(1404,1400686560898859058),(1405,4686035998008270110752),(1410,4686035998007800332320),(1412,9445881514501657575622),(1414,122408425186410819356295234),(1415,119688342092277903713206338),(1417,127008023109798),(1419,299613528476531285344798375958),(1425,218257487446025),(1430,66526963810336),(1434,193520556818461),(1437,1153060609606852828),(1444,129757876101284),(1445,129757876101316),(1447,22817841181),(1451,1711543788650209312),(1452,572025880273862718),(1453,139102583701558),(1457,1396185709312139317),(1459,53330877587478),(1463,1148544913942167758),(1464,7563957791726800871560),(1465,153938137628692),(1466,4686036005155297280032),(1474,140754602934447),(1476,8302034753247350751377),(1478,9335065933273747423377),(1480,66522601127944),(1481,66522601144340),(1482,1153061709118496990),(1485,14093884495994609393686),(1486,126456051449897),(1491,140204712960188),(1495,77077507489113046001041542),(1496,14093884498193632993367),(1498,23623114769),(1504,1540287703248683030),(1507,1148555359436914863),(1516,2576128491667288936085707345477676),(1532,127008962699471),(1537,1648378493358686257),(1539,1860056473280561207),(1545,13691822229),(1552,1697904892972613687),(1554,563016477566214180),(1556,175928370511920),(1557,208915598770267),(1561,314468810091802611547632033836),(1564,193520556679200),(1571,186923755429908),(1573,186923755389005),(1578,93695846661227923003334678),(1594,208924121587765),(1595,9335079443514820132892),(1598,140203236565158),(1600,25503432811),(1603,1819512527802261548),(1604,27985223762),(1606,1135026966690889852),(1612,140200551743650),(1631,224854557237254),(1634,9335065933273747808416),(1636,136349911810069),(1637,139648446742549),(1639,136349106503689),(1640,127008761045158),(1641,9150598491985956544632),(1649,1148554259388268664),(1660,69825498636343),(1672,67102135271651103980306574),(1673,9335169517714511872120),(1680,1950115267191652399),(1683,13691822215),(1712,127001042673703),(1716,15436906537)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730338 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4fe4248009107d 0x5960f6820103e5 0x1734323820303c9 0x46c2c584010212) (w 0x215416f84110232 0xa3418182ff011a 0x1e8409582c510ae 0x21cc43c864b1092)) (q (w 0x207c4768ac90c6e 0x3ec31c88b91396 0x2363b88cc902ee 0x2ae2084c0090d19) (w 0x224c049416d85fa 0x1c7438d89df10f2 0x42441240938e4a 0xb2c0c081348213))) (q (q (w 0x9a413a8277105e 0x9c46d413584aa 0x6f428640278052 0x2b6464388408053) (w 0x6f4511419f847e 0xc1c2ad8a428377 0x6941d6808e838f 0x16dc2a380710bb2)) (q (w 0x34009813a80e3 0x4ee0dc8cd0811f 0x3c00a801902fd 0x56232845f001f) (w 0x13ac504817102e9 0x2cec15e859502ca 0x15042e2808f11ba 0x5c60da87168033)))) (q (q (q (w 0x6720baca051411 0x7b42c44037806e 0x31c279419d8a8a 0x2a741048972836b) (w 0x152c2c241dd8abe 0x6544d541e587e2 0x153c0ca84ec8407 0x86e41b83888427)) (q (w 0x18c10fc071001d 0x171404785ff079e 0x32642ba85fa811f 0x6d41418595021a) (w 0x102111c4ab040e 0x27e420b82cb0162 0xce45c833d0066 0x19ec59a8479148d))) (q (q (w 0xeb44cb819d09a2 0x2e9c1e7800f064a 0x1e5c2db85ff0fba 0xa0403185e3076a) (w 0x1e5c199879900ae 0x166c01a814c8083 0x1c4406784330b3e 0xc40d882cb0cee)) (q (w 0x2d5c25e84790782 0x1c943548b2d159e 0x29fc39188c11172 0x169438e887914fa) (w 0x5cc01982228063 0x169438e803102a6 0x1e6406e8001127a 0x178c1da8521011e))))) (q (q (q (q (w 0x168c2208041018e 0x146c27e40318f2e 0x94c1bd80888067 0xc0c19382190516) (w 0x12f41e081b10cee 0x1aa45968acf16ae 0x230445c872513be 0x29f453f8ab10e46)) (q (w 0x58c2d2871d10f2 0xcc3cc80dd127a 0x148402080c70062 0x22a42d184410f2e) (w 0xce263876c8063 0x10637e88bf0029 0x3a031c51b0451 0xfac339408f8106))) (q (q (w 0x181c0638261001e 0x34009817e819f 0x7a4086400d802e 0x4e0188607001a) (w 0x18a00bc06d0091 0x102009c0310026 0x15b2018c4970c0e 0x167403940418a8a)) (q (w 0x18e27984ed067a 0xf142e740738a72 0x1fbc093877282e7 0x6c6000882f109a) (w 0x5bc38e833d050d 0xb2c039416f8b4a 0x3140b1812880e7 0x740fb41299172)))) (q (q (q (w 0x7a61d987dc803b 0x24e2112c5ff1025 0x178c3f785ff155a 0x6f44418782844f) (w 0x20ba113c55f044e 0x23041128c750252 0x1c8c01e864110f2 0x169400087250e3a)) (q (w 0x13d41138285003a 0x168c22089c70abe 0x135200ec013001a 0x4c02b804503d2) (w 0x3a00ec01d138e 0x16540ee888d07e2 0x24fc3038497172a 0x6a40f681e48253))) (q (q (w 0x14342ca85f3051e 0x6a6303855f037a 0x30940c0816f09a9 0xc00b804505b2) (w 0x6a43f0800d0252 0x4c00e81290006 0xcf408e4017801a 0x31c27684ef0a72)) (q (w 0x9ac007401d89ba 0x1c61e785ff00e2 0x1e1a023c0470fdd 0x11c08ec0dd003a) (w 0x4c006855f00e2 0x21c522416f802e 0xe2434b80d7190e 0x1904142800107c2)))))) (q (q (q (q (q (w 0xf940b185a50e4a 0x93409d81e2810f 0xa140d887c909ba 0x2f1a06bc55f00e2) (w 0x5b20d4c13b0b2a 0x7b41008c290daa 0x30ac29c85830472 0xf7423c83c1091a)) (q (w 0x58c0eb8b2d159e 0x157c14280010bc6 0x230445c87250d52 0x1c7443c8c810e46) (w 0x157c03884190b4a 0x5bc00b800d01ae 0x7441740d78026 0x4c00b855f00e2))) (q (q (w 0x35e06b8515001a 0x5c006820f0089 0x4720b6c01301ae 0x4760b68013002e) (w 0x22e429983730419 0x7426a85a50e3a 0x4c06b8017023a 0x22fc10f40d782da)) (q (w 0x76c067411d8c0e 0x5ca0b6c93f18fa 0x21e40a381530262 0xc392871d0d52) (w 0x181c1f8857f0a72 0x16416082b90b4a 0x15fc0b2814312ba 0xfc44ce820903ba)))) (q (q (q (w 0x1140b68397001e 0x24fc3038129023a 0x5c009800d0abe 0x5944c3401381ae) (w 0x127c45388b31612 0x5e303893f0abe 0xa8a009c5270025 0x5e44d840598246)) (q (w 0x209c005882481af 0x173a08ec51d0a46 0x48e43c89f9062a 0x4c663e8a510391) (w 0x2e9c03885670349 0x187c49d803e80e3 0x1fe201fc2850002 0x19ba0a1c23f05ba))) (q (q (w 0x13421c406580ca 0x34094404d900a 0x2aac04281848253 0x2dc40478094810b) (w 0x13a4003408f82ce 0x3a0a3c52f0a56 0x7fc5b8808f07de 0x37c200827a811f)) (q (w 0xec34588b90046 0x2e4c5c887250e3a 0x10640b185a51206 0x137414b4023818a) (w 0x14840c7416f8a82 0x217406a803f0cae 0x1904062816316e6 0x8c2d287250d16))))) (q (q (q (q (w 0x8742548d108047 0x59c07583ef0106 0x5541c4403f801a 0x55623e83e30962) (w 0x5ce00684ab076d 0x1540bcc167011d 0x3e40808747031f 0x4040c78754834b)) (q (w 0xcf448940f981f2 0x213c52782791072 0x1a8c0c7c8ed018a 0x156445741b18646) (w 0x17a0e4c48307be 0x394353405f818a 0x2042021c15d0086 0x57635486410d16))) (q (q (w 0x15140ca80a509e5 0x13403740a583da 0x2e42fb80ed0b2e 0x180c004831701d6) (w 0x282401b84ea80df 0x18242a08b3b0b2a 0x73c255806e806f 0xde01b8a1680df)) (q (w 0x285200dc19b0035 0x152441285d90b2a 0xde30480370a4a 0x5a41338cc5001d) (w 0x16e405cc60d0932 0x183429288391676 0x8c4273875481db 0x210c09d851882d3)))) (q (q (q (w 0x63c1658517020e 0x6441c81690c72 0x3b6006860d01da 0x3fe5918a5301fd) (w 0x41e1a2806111e1 0x1d5466783e71425 0x73e1f18b0e8337 0x1bb440388b91115)) (q (w 0x46409e811a83b7 0x23456486890c9e 0x1dc405e82d702c6 0x12dc61c8c32811b) (w 0x1a9c37b80f30cca 0x18e431f864111da 0x189a079c2d702c6 0x18406f8259013e))) (q (q (w 0x3cc52a81010076 0xee05e82d702c6 0x6c442b84790115 0x212420c803b096e) (w 0xb5c45281631012 0x1dc404689c710aa 0xf8c10d4061905a 0x254425e84530432)) (q (w 0x1bdc4b789070646 0x190443988930d4e 0xc140b186370c7e 0x22c4a780f88117) (w 0x3140b188091092 0x1da046c9c710aa 0x1be42a388ef07ea 0x17fc1e785b7129e))))))) (q (q (q (q (q (q (w 0x66c42a808d10ae 0x20b40b180c5138e 0xcf40544077801a 0x1be402a80791286) (w 0x59c01f808f15de 0x66c42a80eb0e12 0x58c22080c5138e 0x18403b87ed105a)) (q (w 0xf7c0aa8856807f 0x1bdc16584bd174e 0x190441c826d0d4e 0x14943a986390c7e) (w 0x31440488491216 0x20b44e3885502c6 0x340f9403f807e 0x1de006895680c3))) (q (q (w 0xc3a03cc00d0345 0x34525408d801a 0x27e00681e2811f 0x3262054c00d09ad) (w 0x340fb40df801a 0x3ce006810c81d7 0x79a07cc00d03c1 0x34048410d801a)) (q (w 0x46600681248123 0x592018c00d0061 0x34111411b801a 0x33600680cc824b) (w 0x1c200bc00d002d 0x7fc3aa400d801a 0x18e41f582310b12 0x150400c818f1a26)))) (q (q (q (w 0x2152038c03f0c1a 0xb5c038813d938e 0x56c57a40718ee2 0x9e40ff87ed0302) (w 0x1a2c02a8ccf1592 0x2d3c1a186d31286 0x1c441c82d7017a 0x62038c77102ee)) (q (w 0x4f423481558c1a 0x5a20adc071007e 0xfc06283431282 0x1c40ad8839027a) (w 0x242c136863880e3 0x1dc40bb80bd05ae 0x11a4076407180e2 0xfe09e8071007e))) (q (q (w 0x25bc0e480c502e1 0x16c0ed4071860a 0x190445c80710202 0x12f437b86ed13be) (w 0xe2202dc163031a 0xc1404581bf14c2 0x74c4d9407182c6 0x3b613689c8817b)) (q (w 0x4f606282d702ae 0x15140ca82cb025d 0x8ca097c0c5014a 0x85c02f88450596) (w 0x18aa02fc009108e 0x1a2431c86ed11f6 0x3140b1886f04da 0x7240df8a9482b7))))) (q (q (q (q (w 0xc14045805b14c2 0x58c42c884d018a 0x8cc16c82850002 0x58c02f815b0596) (w 0x240f887e680bf 0x253c31c81a48117 0x31401d826d0ec6 0x7c416580010fe2)) (q (w 0x17c00381630466 0x7c43f7403b8832 0x106402f803b138e 0x162c2ac84e88077) (w 0x23ec01284110e2e 0x1a0c34488930c7e 0x10ac4138829026a 0x271c18841358012))) (q (q (w 0x5a60f887e282cb 0xec41881d3026a 0x1ffc0e2403b8856 0x3b209ac06702c6) (w 0x58c11982cb018a 0x4d2076c03b00ce 0x3b408a81358a3e 0x2420c805f000e)) (q (w 0x289c2bf405f8076 0x3c31c85690462 0x1dc235846304da 0x8cc2a080370596) (w 0x19c09e87690c12 0x17c0e981650856 0x21a201bc03b0856 0x31447b80f7039e)))) (q (q (q (w 0x58c41983430096 0x1c201dc30504aa 0x724062805b07c6 0xc140b184190076) (w 0x20fc28b88348077 0x1f9428b808a80b7 0x4004805b0076 0x27aa01dc03703e2)) (q (w 0x27bc52986d31a42 0xb54166804b1366 0x56c12a80c50e5e 0x211c42887f1107a) (w 0x240f880010076 0x1b4201dc03702c6 0xdc004892b0876 0xec0b2803b00bf))) (q (q (w 0x402d822a8077 0x4d202dc03f0012 0xdc004805b046a 0xdc4dc803f0076) (w 0x59201bc03f0076 0xde01f803700be 0x6642cd804d0ae5 0x3cc2558a690426)) (q (w 0x18e40808055079e 0x159c03b81d904da 0x8cc2a082cb01f2 0xee0b186030012) (w 0xaea026c9c71089 0x67416583dd1196 0x13840b181f5014a 0x13406d80f304aa)))))) (q (q (q (q (q (w 0x401d823704aa 0x58c301800903e2 0x440718bae8077 0xeb423780a30296) (w 0x7ac0f685490b12 0x461e780f30122 0x3444ef868b0315 0x7c4008405b8da6)) (q (w 0x12bc30181730023 0x27ba02fc00909be 0x29344d9804b00b6 0x3144e3883b109a) (w 0x8dc0b1825501b6 0x17c02681f10002 0xdc03780090076 0x4bc079403b807e))) (q (q (w 0x10ac30181f10fc6 0xc4008404b80de 0x46301800902e6 0x1b4c345897d02d1) (w 0xc441958825017a 0x2402584df0022 0x441958a168023 0xfc01b803b0096)) (q (w 0xc604b8b888023 0x2152014c4dd0051 0x5e466740378422 0x2d40bc403b80aa) (w 0x444e38036807f 0x12e0de80a8806f 0x15140e68d2709e5 0x102026c199032a)))) (q (q (q (w 0x2b4410404184c2 0xdc00889c700b7 0x31dc5c64011825a 0x23201bc74f104a) (w 0x17e14e85650412 0x42037c4fd1089 0x8c40c40218042 0x2e2038c011104e)) (q (w 0x4c4234077929e 0x23600987f08117 0x1ffc03880210065 0x2092010c0110f32) (w 0x205a019c82f02de 0xcc011882102de 0x22e4392868b0a42 0x8400885a50e3a))) (q (q (w 0x18341d980188067 0x54c0af80368033 0x21bc42e802d05ae 0x1c943458641007a) (w 0xb625780110b4a 0x1a1c356848f001d 0x8c43b5874f03fe 0x1e1c0de8b1302ba)) (q (w 0x1f43068019005a 0x115c39286410a42 0x442d2871d1172 0x2ac15580a6805b) (w 0x104c052858b00c2 0x9401381890596 0x148401e886f13c6 0x1a2c32089df0e36))))) (q (q (q (q (w 0x1c7445c84570e4a 0x11c06280110b4a 0xb43e484dd0276 0x8600880210066) (w 0x20c2012c01310b1 0x9400980e10046 0x6439c40238022 0x22c01180250026)) (q (w 0x301c00340198022 0x8438d852f0a56 0x1e00880190b4a 0x158430a804f0095) (w 0x2d8c3f780290376 0x169439289df0406 0x1f24008841900de 0x660088007000a))) (q (q (w 0x137401481370fdd 0x21c442c855f0f92 0x169439289df0e36 0x64008841900de) (w 0x442938007000a 0x14ac5d88828800f 0x8619787f68033 0x1a011c0131061)) (q (w 0x2d6c3f74007938e 0x4428d8006804b 0x9f402f8130800f 0x463038b6f07d6) (w 0x382013c0131079 0x4c3ba40298026 0xce28084e8805b 0x53a01bc0830029)))) (q (q (q (w 0x1cec521403d86ca 0x1c0058182808f 0x12e00380d68017 0x30a2027c0070409) (w 0x58c0fe8ac1010a 0x1aa41428001060a 0x224c38e88790e4a 0x17e2d685a50e36)) (q (w 0x372038c3a10395 0x245ce407d800e 0x2460038062810b 0x24416581630645) (w 0x1cc08240978a82 0x162039c007147a 0x16600382510b3a 0x28e0a6865f1825))) (q (q (w 0xb9418485570d21 0x7e4093805f0c22 0xc8c04b8239113e 0x12bc1828951028e) (w 0x1aa406381630026 0x1c7445c872513be 0x1c8c460871b1126 0x24202fc0070b4a)) (q (w 0x1c06385410342 0x12dc5678050812f 0xb404b885903ae 0x230402f8851024e) (w 0x1aa432088b910f2 0x1694392871d0e46 0xb60b1801309c2 0x120c04b89bd003d)))))))) (q (q (q (q (q (q (q (w 0x1cc25b84bd0fde 0x190445c88791182 0x1694392871d0e46 0x401687e9011a) (w 0xb600380c702c6 0xdd42d281d50e45 0x4c39487e90fe2 0x144293802c80a3)) (q (w 0x6bc1e18c02805b 0x2b640cf82b10612 0xc140a389510646 0x912028c70d02c6) (w 0x7c043893b0cfe 0x35459684bd0906 0x77c191889f03f2 0xc140a3895114ce))) (q (q (w 0x19044ef86a902c6 0x224c38e88b90e4a 0x169439188c10e36 0x12f423e807080bf) (w 0x5f2038c3c3096e 0x2794031408794ce 0x23600388b910f2 0x29dc0c283e50191)) (q (w 0x1cec4a881d709d2 0x234351868f0dda 0xb7457d8a610906 0x248418282cb05a2) (w 0x1c2d680c702c6 0x59c08c40a79092 0x32c05a40a9800e 0x2ed43aa80a902ce)))) (q (q (q (w 0x75c25b83dd08f2 0x1c0b180a710ae 0x37c2b385fa8153 0x16ac2a18ce3013e) (w 0xb2c04680a500c6 0x2d5c0df87070246 0x1aa432088b910f2 0x58c05486f70dda)) (q (w 0x29c42b80c709c2 0x16740514063800e 0x15040d08a09036a 0x1c063806310aa) (w 0x1d0403885c680c7 0xb7409c86f70e6a 0x1c60b185ad1242 0x1fb400082a700c5))) (q (q (w 0x1a9c0284063805a 0x18dc31f88731126 0x114c61c8087161a 0xb12028c163096e) (w 0x29dc4f58a530256 0x1cfc16d82cf12a2 0x39402186a70d26 0x10e0ac8849020e)) (q (w 0x15c42a800d103d 0x242c032408d800e 0x40418181fb01a2 0x18e433286cb01f6) (w 0xb7c54480fd0d46 0x5640218857011a 0x403187711992 0x814016c02d0fda))))) (q (q (q (q (w 0x142021c51f000e 0x2fc353876f1182 0x684165861b0646 0x2418283f30466) (w 0x1c033816300ae 0x18e19e894280a3 0x3040d084f31996 0x1c42c82330a82)) (q (w 0x19400683f280cb 0x16c004806700a2 0x1c027816300ae 0x58c0338062801b) (w 0x68410284f3137a 0x1fbc11985410182 0x1c0168001001a 0x29f444a8146801b))) (q (q (w 0x164a028ccf900e2 0xb7427f830704be 0x2bec5ba80b703aa 0x12040738b05036e) (w 0x1c1fe81630b5a 0x1384028870a80c7 0x1a8c554814c80a3 0x17dc04480b105fa)) (q (w 0xcf42ca859d1286 0x12ac0cb828304a2 0x24bc301843d01e6 0x58c027806700a2) (w 0x40038009095e 0x1f9a006c02d001a 0xb4004800d0086 0x230461c8086801b)))) (q (q (q (w 0x58c35286a70c32 0x10e02b805a805b 0x642028c0070299 0x1c03c405b800e) (w 0x1c6003814480cb 0xb9203cc0070355 0x1c1b74087800e 0x23600381ac8113)) (q (w 0x95a04fc007013d 0x1c12640a3800e 0x29e0038186814b 0xa0a054c0070219) (w 0x1c10340ab800e 0x2e600380c6816b 0x33a05ec00702a1 0x1c09240c1800e))) (q (q (w 0x31e00380cc818b 0x72064c0070265 0x1c08e401d800e 0x1e003816c8197) (w 0x294051856300c1 0x28c29c8104819b 0x2d6438e855710f2 0x242051c3050b4a)) (q (w 0x25c3b488c90596 0x22e439286a90172 0xc142a085a50e3a 0x3428e80131062) (w 0x147405c80728123 0x169438e88791172 0x4c4188091105e 0xec40074091801a)))))) (q (q (q (q (q (w 0x16c2dd804b0bbe 0x15045fc8b4b019a 0x3402b882f102a 0x24441380a309ba) (w 0x3e00680131062 0x24413851f009d 0x3e006800f105a 0x5d400a83eb0151)) (q (w 0x5605c860d02aa 0x5442a84f50f31 0x323202dc00f0856 0x2d2403085430096) (w 0x13740528bf90276 0x5405c805b108a 0x21e4039405b801e 0x169438e80739172))) (q (q (w 0x295c32187008123 0x1aac0bd40978a7e 0x7f42e386750386 0x3bc55480508147) (w 0x1cc446387170162 0x354129825b0146 0x156427d8291123e 0x138417d81c71486)) (q (w 0x1a3c42485ad001a 0x10ac20c809100e6 0xc1405c805b001e 0x2e402d80730e76) (w 0x14403986a280a3 0x10ba028c0b900b6 0xada051c77102ee 0xb442d8828d012e)))) (q (q (q (w 0x13d4551409784b6 0xbc02640a98026 0x2e140f6804104c2 0x125c05c80f3018a) (w 0x14405488570c0e 0x106007842b09ea 0x1842a1804b0139 0x2945fc813b1692)) (q (w 0x12e05c884309ba 0x12c048801d0115 0x10ac05c805b0082 0x10ac153401d801e) (w 0x1b200ec00f003a 0x1b6426d4005800a 0x247c148859101de 0x149c05c80908083))) (q (q (w 0x4c0d38005008a 0x112025c01d001e 0x25c5ec4005800a 0x1cac4ef81c103fa) (w 0x1b5c49881b30d42 0x2f0428783f90dbe 0x3642d6830506b2 0x1c54242809b07fa)) (q (w 0xbc0dc801a809b 0x29c1a7811b00c2 0x2d2405a80350a86 0x13442184dd014a) (w 0x13c424881f0146 0x1400084e10172 0x6e007801d0096 0xc46698561147d))))) (q (q (q (q (w 0x1d5423c83f7099e 0x174438a83531086 0x28c08580d90a3e 0xc14424881f087e) (w 0x155c0e08046805f 0x20c65f89850712 0x99c4a5809d1122 0x1d4423c848507ee)) (q (w 0xd6c2e887150eda 0x3640e8811f06a6 0x147c09f88190216 0x6c01780090c1e) (w 0x1400083050b5a 0x16007801d0096 0x30200dcb85013d 0xcc43aa81ff04ca))) (q (q (w 0x7bc5e086df0c82 0xff4003809b1086 0x13c40f885701b2 0x147c0088842800f) (w 0x304c02c401190ae 0x127c133801b0156 0x2ac19e83628037 0x6c0478767005f)) (q (w 0x208c033849f170a 0x6c3b640318c1e 0xc4385851f023e 0x1c00880090c1e) (w 0x3c00e804b000a 0x1e0358074800b 0x2e400a80730fdd 0x10ac3f685a50e3a)))) (q (q (q (w 0x149c002800d0fc6 0x343f1842b0fda 0x214027400f800a 0x1400781210fda) (w 0xbc3b1400f801a 0x127c5c2801b011e 0x181c3f6804f00ce 0x1f8c00787f10026)) (q (w 0x2152002c00d000a 0x10c108400d8622 0x8c416400f808a 0x4e03e80048023) (w 0x7c25e40158a4e 0x6e31b86c90dd6 0x54009800b0009 0x3a002c00500e2))) (q (q (w 0x5e2005c0450052 0x1fc0348149021e 0x1352007c16701d2 0x1740804013800a) (w 0x294c33c8adf048a 0x2c5c4f5861d01aa 0x29dc0a381f9059e 0x190444989510646)) (q (w 0x1c9438d86a913be 0xd0412e4015860a 0x1e1a00ec8b9150e 0x14000808900be) (w 0x322200fc0050a2a 0x256425b86ed0b16 0xa601f87548047 0x23840df8a791501))))))) (q (q (q (q (q (q (w 0x16b40898aab0712 0xb4191832703f2 0x9ba017c163060a 0x21c28b89df113a) (w 0x58c5da823d0dee 0x30c05b802903f2 0x21544a7803b1286 0xb41938323005e)) (q (w 0x4011848300f2 0xc140b18a611092 0x20e41a181170fda 0x21d2011c82d000a) (w 0x2224470861f100e 0xe2014c163059e 0xc143ca8163015e 0x3541a48b66805b))) (q (q (w 0xb6c167802911c2 0x186446080528053 0x1a8c35286a71172 0x187401488a2805f) (w 0xb6c017832714ee 0x224c532802d059e 0x1e54241801b10e6 0x298401187711992)) (q (w 0x20b4182808902c6 0x7c3f688491072 0x1f200dc0050002 0x22403e401f8a4e) (w 0x7e00f801a8047 0x6c00f80231059 0x4c40f401b800a 0x1404640138036)))) (q (q (q (w 0x7e02780128037 0x222009c1090025 0x14009801f000a 0x4a00fc0570027) (w 0x284009402399f2 0xa403e87ec8053 0x1f9a011c04f0046 0x64a014c7e900c6)) (q (w 0x1c6c44980d30286 0x16b439188c10416 0x12042d2871d10f2 0x21c444980210032) (w 0x19b400985a50e36 0x7c011800502c6 0x7e20c80428033 0x4c14480710051))) (q (q (w 0x64009801f0012 0x7e00283768033 0x2e6c1fc8c550125 0x277c41280d9060a) (w 0x169438d88930e4a 0x8600280130032 0x224c1fc80330521 0xc1400980d910e6)) (q (w 0x4c01080568047 0x1fdc6258bd88043 0x209400983fd1052 0xb12014c0050032) (w 0x15c2d683fd15f2 0x1e9a016c01301b2 0x96c01481c70366 0x1cac36481fd005a))))) (q (q (q (q (w 0x8c38a83050d42 0x20b4004882709b2 0x16b441280d90042 0x14009801900ae) (w 0x1f8c065807c8027 0x20b2010c0190026 0x4c3f1802100e2 0x1dc3b540138032)) (q (w 0x6600284af18ee 0x20e2010c005153d 0x205c01080238856 0x29c2014c0050026) (w 0x55c00a8a5901e2 0x19045328019017e 0x169439286a913be 0xa441980091072))) (q (q (w 0x20d43fd8013060a 0x6a00ac005102e 0x1441d80150a4e 0x6e03888388033) (w 0x20ec00a87e50032 0x106400f4015800a 0x2a7c41c4015802a 0x8840208a448033)) (q (w 0x277c00984af113e 0xc1438e88b90e4a 0x224c27482fb078e 0x7e2d685a50e36) (w 0x8400f8a7f0df5 0x21e40fe88350ff6 0xc1439286a90e3a 0x224c27482fb078e)))) (q (q (q (w 0x542d685a50e36 0x205c0098023000a 0x14046801f800a 0x7c3f2801b0a4e) (w 0xc009401b800a 0x1fec02640038036 0x20e40048833106a 0x1400a801b0006)) (q (w 0x5403887e4802b 0xe00280031072 0xa00ac46900ed 0x3c0bf401b8a4a) (w 0x14840014007800e 0x268c01b8094801f 0x333c1fb81ff02d6 0x7e24c804f00aa))) (q (q (w 0x250a010c0ad103d 0x7c0bb8cc90686 0x12bc0068525002a 0x3401080130856) (w 0x3c0018013095e 0x1e424c8006801b 0x277c3a0801c800f 0x400984af0d1e)) (q (w 0x50403e4015850a 0x3fc040401d8e6a 0x19045558951119e 0x171a00fc15f0d52) (w 0x2bac12e80218a76 0x7c36987350e82 0x57c4a18a650186 0x1d546678305002a)))))) (q (q (q (q (q (w 0xd0c03e80070fda 0x16b400984af0a4a 0x20244248003001a 0x28c3f64007801e) (w 0x332400e85ca802b 0x1dc40bb82df002a 0x342d6800f000e 0xc13f80130856)) (q (w 0x196c0374007801e 0x22d41488c210a02 0x106401280d9060a 0x1c6c449872513be) (w 0xc145728092801b 0x224c39289df01b2 0xc00385a50e36 0x1c2d2800d0f0e))) (q (q (w 0x122006c07d000a 0x3584521400f800a 0x21cc44983f90522 0xa442808a42802b) (w 0x76439889307f2 0x7e27d84f90a1d 0x1d045ec89df0131 0x8400f84e90b6a)) (q (w 0x136400e872b0a7a 0xc2d6830501b2 0x76003871507fa 0x32fc1f4835b0705) (w 0x6fc623833101ea 0x1b2401083890686 0x5439586370d5e 0x121c242801d1086)))) (q (q (q (w 0x3c42a85ad0e2a 0x1f43f680d9060a 0x10640018013095e 0x344048849000e) (w 0xe00d804f0036 0x1e28b80050031 0x3616882ff0645 0x140018521004d)) (q (w 0x21e407f871e801f 0x1bb411e86a90c82 0xac05d80b30dee 0x58c1f38161176a) (w 0xca4181890e8027 0x3616f8665001a 0x10dc21981110079 0x2ae410a80c70a96))) (q (q (w 0x27c08d80c900f6 0x6a445380bd00ca 0x4a422084ab01d6 0x207c00388430abe) (w 0x56001800f10ae 0x3f419481fb0019 0x332416f802f0026 0x58c42a80150ee2)) (q (w 0x4a42af8011044a 0x1fb441c88490002 0x207c42b80071086 0x360028003001e) (w 0x44c4da81030711 0x100c138847f02c6 0x2c1fe80d902c6 0x20e43f6800d0832))))) (q (w 0x1400780011092 0x5c42140018006 0x44168857000e 0x13c03e8003001e) (w 0x240028d690003 0x1433680008007 0xf0006 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h12 h28 h32 h36 h42 h44 h46 h52 h58 h59 h64 h79 h92 h100 h106 h120 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730338 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4090,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1085 21),(R u57 (R u42 Z2074 42) 57),Z3293⟩,⟨(R u79 Z334 79),(R u92 Z1328 92),Z2388,Z3557⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u32 Z1557 32),Z2613,Z3810⟩,⟨Z883,(R u52 (R u36 Z1837 36) 52),(R u120 (R Z2907 u116 116) 120),Z3986⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4131,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R (R Z2194 u44 44) u59 59),Z3327⟩,⟨(R u1 Z421 1),(R u92 Z1429 92),Z2420,Z3614⟩,⟨Z706,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u52 (R u36 Z2661 36) 52),Z3861⟩,⟨Z928,(R u37 Z1908 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4012⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4149,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1196 32),(R (R (R Z2275 u76 76) u100 100) u106 106),Z3439⟩,⟨(R u12 Z473 12),(R u85 Z1487 85),Z2466,Z3668⟩,⟨(R u79 Z763 79),(R u36 Z1724 36),(R u120 Z2790 120),Z3886⟩,⟨Z979,(R u37 Z1960 37),(R u121 Z3150 121),Z4032⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u121 Z1265 121),Z2359,Z3506⟩,⟨(R u79 Z550 79),Z1518,Z2541,Z3735⟩,⟨(R u12 Z795 12),Z1785,(R u120 Z2838 120),Z3944⟩,⟨(R u21 Z1046 21),Z2020,(R Z3210 u122 122),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4097,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u121 Z2109 121),(R u120 Z3301 120)⟩,⟨Z388,Z1353,(R Z2404 u15 15),Z3569⟩,⟨(R (R Z644 u5 5) u15 15),Z1566,Z2639,Z3820⟩,⟨Z900,(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2911 u116 116) 120),Z3997⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),Z2201,Z3335⟩,⟨(R u65 Z446 65),(R (R u92 (R Z1446 u76 76) 92) u96 96),(R u79 Z2426 79),Z3619⟩,⟨Z717,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3868⟩,⟨Z936,(R Z1931 u46 46),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4016⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1218 120),(R u37 Z2294 37),Z3447⟩,⟨(R u42 Z479 42),Z1496,Z2475,Z3707⟩,⟨(R u79 Z772 79),(R u42 Z1729 42),(R u120 Z2794 120),Z3904⟩,⟨Z983,(R u101 Z1985 101),(R (R Z3180 u58 58) u64 64),Z4037⟩⟩,⟨⟨Z173,(R u121 Z1277 121),Z2371,Z3514⟩,⟨(R u79 Z556 79),Z1533,Z2574,Z3757⟩,⟨(R u79 Z807 79),Z1810,(R u120 Z2842 120),Z3952⟩,⟨(R u85 Z1061 85),(R Z2035 u56 56),(R (R Z3233 u59 59) u64 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),(R Z3313 u96 96)⟩,⟨Z402,(R (R Z1366 u28 28) u59 59),Z2411,Z3575⟩,⟨Z651,(R u79 Z1595 79),(R (R Z2645 u116 116) u123 123),Z3830⟩,⟨Z908,(R u101 Z1892 101),(R u57 Z2928 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4140,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1167 85),(R Z2217 u123 123),Z3341⟩,⟨Z459,(R u21 Z1456 21),Z2444,Z3653⟩,⟨Z721,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2736 85) 101),Z3876⟩,⟨Z953,(R u101 Z1936 101),(R u57 Z3112 57),Z4021⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4160,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1229 u96 96),(R u101 Z2310 101),Z3458⟩,⟨(R u12 Z515 12),(R u32 Z1504 32),Z2484,Z3713⟩,⟨(R u79 Z776 79),(R (R Z1762 u100 100) u106 106),Z2798,Z3911⟩,⟨Z992,(R u101 Z1995 101),Z3194,Z4043⟩⟩,⟨⟨Z262,Z1294,(R Z2378 u106 106),Z3521⟩,⟨(R u12 Z567 12),Z1545,(R Z2592 u122 122),Z3761⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1819 36),Z2852,Z3958⟩,⟨(R u85 Z1068 85),(R u120 Z2051 120),Z3239,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),Z2170,Z3321⟩,⟨Z406,Z1384,(R u79 Z2415 79),Z3593⟩,⟨(R Z694 u46 46),(R u79 Z1599 79),(R u52 Z2651 52),Z3854⟩,⟨Z924,(R u101 Z1898 101),(R u121 Z2941 121),Z4006⟩⟩,⟨⟨⟨Z88,Z4145,Z88,Z88⟩,Z1182,(R Z2222 u123 123),Z3433⟩,⟨(R u42 Z469 42),(R u85 Z1475 85),(R (R Z2459 u46 46) u64 64),Z3661⟩,⟨(R u79 Z754 79),(R u101 (R u65 Z1703 65) 101),Z2753,Z3881⟩,⟨Z969,(R u101 Z1941 101),(R u121 Z3137 121),Z4027⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4167,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1245 57),(R u101 Z2320 101),Z3498⟩,⟨(R u12 Z522 12),(R u32 Z1513 32),(R u57 Z2490 57),Z3719⟩,⟨(R u12 Z790 12),(R u36 Z1773 36),Z2823,Z3917⟩,⟨(R u92 Z1017 92),(R u101 Z2000 101),(R Z3205 u122 122),Z4048⟩⟩,⟨⟨Z288,(R (R Z1314 u28 28) u58 58),Z2382,Z3545⟩,⟨(R (R u12 Z587 12) u44 44),(R Z1549 u96 96),(R u52 Z2600 52),Z3773⟩,⟨(R u85 (R u65 Z862 65) 85),(R u52 (R u36 Z1828 36) 52),(R u120 Z2889 120),Z3982⟩,⟨(R u21 Z1078 21),(R Z2059 u100 100),(R Z3262 u123 123),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4091,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1086 21),(R u57 Z2076 57),(R u120 Z3295 120)⟩,⟨(R u79 Z335 79),(R Z1339 u122 122),Z2390,Z3563⟩,⟨Z618,(R u32 Z1558 32),(R Z2620 u59 59),Z3813⟩,⟨Z894,(R (R u36 Z1840 36) u44 44),(R u120 (R Z2908 u116 116) 120),Z3989⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4132,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1143 21),(R (R Z2195 u44 44) u59 59),Z3328⟩,⟨(R u65 Z434 65),(R u92 Z1435 92),(R u79 Z2421 79),Z3615⟩,⟨Z707,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u52 Z2662 52),Z3863⟩,⟨Z929,(R u37 Z1909 37),Z3052,Z4013⟩⟩,⟨⟨⟨Z113,Z4151,Z113,Z113⟩,(R u32 Z1199 32),Z2276,Z3441⟩,⟨(R u42 (R u12 Z474 12) 42),(R u85 Z1488 85),Z2468,Z3670⟩,⟨(R u79 Z764 79),(R u42 (R u36 Z1726 36) 42),(R u120 Z2791 120),Z3900⟩,⟨Z980,(R u37 Z1961 37),Z3155,Z4033⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1268 121),Z2365,Z3509⟩,⟨(R u79 Z551 79),Z1519,(R u52 Z2553 52),Z3752⟩,⟨(R u32 (R u12 Z796 12) 32),Z1791,(R u120 Z2839 120),Z3945⟩,⟨(R u21 Z1050 21),(R u36 Z2022 36),Z3211,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4098,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R Z2112 u106 106),Z3302⟩,⟨Z392,(R (R Z1363 u28 28) u59 59),(R Z2406 u15 15),Z3570⟩,⟨(R u79 Z645 79),Z1571,(R (R Z2641 u116 116) u123 123),Z3823⟩,⟨Z901,(R u101 Z1889 101),(R u57 Z2924 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1158 85),Z2203,Z3337⟩,⟨(R u65 Z449 65),Z1447,(R u79 Z2427 79),Z3620⟩,⟨Z718,Z1659,(R u37 (R u21 Z2716 21) 37),Z3873⟩,⟨Z941,(R u101 Z1932 101),Z3105,Z4017⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1221 120),(R Z2299 u46 46),Z3452⟩,⟨Z491,Z1500,Z2479,Z3708⟩,⟨(R u79 Z773 79),(R u42 Z1732 42),(R u120 Z2795 120),Z3908⟩,⟨Z985,(R u101 Z1986 101),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4040⟩⟩,⟨⟨Z179,(R u121 Z1280 121),Z2375,Z3515⟩,⟨(R u79 Z557 79),Z1536,(R (R Z2588 u116 116) u122 122),Z3758⟩,⟨(R u79 Z812 79),Z1811,Z2849,Z3953⟩,⟨(R u85 Z1062 85),(R u120 Z2045 120),(R (R Z3234 u59 59) u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3317⟩,⟨Z403,(R u92 Z1369 92),(R u79 Z2412 79),Z3578⟩,⟨(R u79 Z657 79),(R u79 Z1596 79),(R Z2646 u123 123),Z3833⟩,⟨Z920,(R u101 Z1894 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4141,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1168 85),(R Z2219 u123 123),Z3375⟩,⟨(R u12 Z460 12),(R u21 Z1458 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3654⟩,⟨Z722,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z3878⟩,⟨Z954,(R u101 Z1937 101),(R u57 Z3117 57),Z4024⟩⟩,⟨⟨⟨Z139,Z4161,Z139,Z139⟩,Z1235,(R u101 Z2311 101),Z3488⟩,⟨(R u12 Z516 12),Z1507,Z2485,Z3715⟩,⟨Z777,Z1765,Z2799,Z3912⟩,⟨Z995,(R u101 Z1996 101),Z3198,Z4044⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1310 u28 28) u58 58),Z2379,Z3522⟩,⟨(R u12 Z570 12),Z1546,(R (R Z2593 u116 116) u122 122),Z3762⟩,⟨(R u21 (R u1 Z842 1) 21),(R u52 (R u36 Z1821 36) 52),Z2858,Z3959⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2052,(R Z3258 u123 123),Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4127,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),Z2188,Z3322⟩,⟨(R u1 Z408 1),(R Z1393 u123 123),Z2416,Z3598⟩,⟨(R Z697 u46 46),(R Z1601 u96 96),(R u52 (R u36 Z2655 36) 52),Z3858⟩,⟨Z925,(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z4007⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4146,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1187 32),Z2255,Z3434⟩,⟨(R u12 Z470 12),(R u85 Z1481 85),(R (R Z2460 u44 44) u64 64),Z3663⟩,⟨(R u79 Z755 79),(R u101 (R u65 Z1704 65) 101),Z2770,Z3882⟩,⟨Z970,Z1957,(R u121 Z3138 121),Z4028⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u57 Z1248 57),(R u101 Z2322 101),Z3500⟩,⟨Z528,(R u32 Z1514 32),Z2511,Z3721⟩,⟨(R u32 Z791 32),(R u36 Z1774 36),Z2824,Z3941⟩,⟨(R u92 Z1020 92),Z2009,(R Z3206 u122 122),Z4049⟩⟩,⟨⟨Z290,(R u92 Z1315 92),Z2383,Z3546⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),(R Z1552 u96 96),(R u52 Z2601 52),Z3774⟩,⟨(R u85 (R u65 Z868 65) 85),(R u52 (R u36 Z1830 36) 52),(R u120 Z2899 120),Z3983⟩,⟨(R u21 Z1079 21),Z2064,(R Z3263 u123 123),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4092,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1103 85),(R u121 Z2102 121),Z3296⟩,⟨Z353,Z1341,Z2394,Z3564⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1560 32),Z2632,Z3816⟩,⟨Z897,(R u37 Z1875 37),(R u120 Z2909 120),Z3991⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4133,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1144 21),Z2197,Z3331⟩,⟨(R u65 Z437 65),(R (R u92 (R Z1441 u76 76) 92) u96 96),(R u79 Z2424 79),Z3616⟩,⟨Z713,(R (R u32 Z1630 32) u64 64),(R u52 (R u36 Z2663 36) 52),Z3864⟩,⟨Z930,(R u37 Z1911 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4152,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1205 u56 56),(R u37 Z2287 37),Z3445⟩,⟨(R u42 (R u12 Z475 12) 42),(R u85 Z1490 85),Z2472,Z3672⟩,⟨(R u79 Z765 79),(R u42 (R u36 Z1727 36) 42),(R u120 Z2792 120),Z3901⟩,⟨Z981,(R u37 Z1970 37),Z3158,Z4034⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u121 Z1271 121),Z2369,Z3510⟩,⟨Z554,Z1525,(R u52 Z2554 52),Z3755⟩,⟨(R u32 Z797 32),Z1808,(R u120 Z2840 120),Z3947⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2026,Z3227,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R u42 Z2126 42),(R u120 Z3304 120)⟩,⟨Z395,(R (R Z1364 u28 28) u59 59),(R Z2408 u15 15),Z3572⟩,⟨(R u79 Z647 79),(R u79 Z1591 79),(R (R Z2642 u116 116) u123 123),Z3824⟩,⟨Z903,(R u101 Z1890 101),(R u57 Z2925 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),Z2205,Z3339⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),(R u79 Z2428 79),Z3644⟩,⟨Z719,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2719 21) 37),Z3874⟩,⟨Z944,(R u101 Z1933 101),(R u57 Z3106 57),Z4018⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1224 120),(R u101 Z2304 101),Z3454⟩,⟨Z502,(R u32 Z1501 32),Z2482,Z3710⟩,⟨(R u79 Z774 79),Z1757,Z2796,Z3909⟩,⟨Z988,(R u101 Z1987 101),(R (R Z3183 u46 46) u58 58),Z4041⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1282,(R Z2376 u106 106),Z3517⟩,⟨Z558,Z1543,(R (R Z2589 u116 116) u122 122),Z3759⟩,⟨Z818,(R Z1813 u100 100),Z2850,Z3954⟩,⟨(R u85 Z1064 85),Z2046,(R (R Z3236 u59 59) u64 64),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4124,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,(R (R (R u42 Z2142 42) u46 46) u58 58),Z3318⟩,⟨Z404,(R u92 Z1372 92),Z2413,Z3579⟩,⟨(R Z669 u69 69),Z1597,(R u52 Z2649 52),Z3835⟩,⟨Z922,(R u101 Z1895 101),(R u121 Z2939 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4142,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1170 85),(R Z2220 u123 123),Z3427⟩,⟨(R u12 Z462 12),(R u21 Z1461 21),(R (R Z2457 u44 44) u46 46),Z3656⟩,⟨Z723,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),Z3879⟩,⟨Z956,(R u101 Z1938 101),(R u57 Z3118 57),Z4025⟩⟩,⟨⟨⟨Z141,Z4165,Z141,Z141⟩,(R u57 Z1239 57),(R u101 Z2313 101),Z3491⟩,⟨(R u12 Z520 12),(R u32 Z1511 32),Z2486,Z3716⟩,⟨(R u12 Z788 12),(R u36 Z1770 36),Z2804,Z3915⟩,⟨(R u52 Z996 52),(R u101 Z1997 101),Z3200,Z4045⟩⟩,⟨⟨Z284,(R (R Z1311 u28 28) u58 58),(R Z2380 u106 106),Z3524⟩,⟨(R u12 Z576 12),(R Z1547 u96 96),Z2594,Z3763⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1822 36),(R u120 Z2887 120),Z3960⟩,⟨Z1076,(R u120 Z2053 120),(R Z3259 u123 123),Z4084⟩⟩⟩,⟨⟨⟨⟨Z35,Z4128,Z35,Z35⟩,(R u21 Z1133 21),(R (R Z2191 u44 44) u59 59),Z3323⟩,⟨(R u1 Z411 1),(R u92 Z1422 92),(R u79 Z2417 79),Z3602⟩,⟨Z701,(R u32 Z1609 32),(R u52 Z2656 52),Z3859⟩,⟨Z926,Z1905,(R u121 Z2943 121),Z4008⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4147,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1190 32),(R (R (R Z2271 u76 76) u100 100) u106 106),Z3436⟩,⟨(R u12 Z471 12),(R u85 Z1482 85),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3665⟩,⟨(R u79 Z756 79),Z1712,Z2771,Z3883⟩,⟨Z971,Z1958,(R u121 Z3143 121),Z4029⟩⟩,⟨⟨(R u12 Z152 12),(R u57 Z1251 57),Z2325,Z3501⟩,⟨Z532,(R u32 Z1515 32),(R u121 Z2516 121),Z3722⟩,⟨(R u32 Z793 32),(R u36 Z1775 36),(R Z2829 u56 56),Z3942⟩,⟨(R u92 Z1029 92),Z2011,(R Z3207 u122 122),Z4051⟩⟩,⟨⟨(R Z298 u69 69),(R u92 Z1316 92),Z2385,Z3547⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1553,(R u52 Z2604 52),Z3784⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1831 36),(R u120 Z2900 120),Z3984⟩,⟨(R u21 Z1080 21),(R u57 (R u42 Z2067 42) 57),Z3291,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4093,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1104 85),(R u121 Z2106 121),(R u120 Z3298 120)⟩,⟨Z372,Z1352,Z2399,Z3566⟩,⟨(R (R Z640 u5 5) u15 15),(R u32 Z1562 32),Z2636,Z3817⟩,⟨Z898,(R u37 Z1878 37),(R u120 (R Z2910 u116 116) 120),Z3992⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1156 85),Z2198,Z3333⟩,⟨(R u65 Z443 65),(R (R u92 (R Z1445 u76 76) 92) u96 96),Z2425,Z3618⟩,⟨Z715,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u52 (R u36 Z2667 36) 52),Z3866⟩,⟨Z932,(R u37 Z1915 37),(R u92 Z3097 92),Z4015⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1215 120),(R u37 Z2291 37),Z3446⟩,⟨(R u42 Z478 42),(R u85 Z1493 85),Z2474,Z3689⟩,⟨(R u79 Z767 79),(R u36 Z1728 36),(R u120 Z2793 120),Z3902⟩,⟨Z982,(R u37 Z1972 37),(R (R (R Z3179 u46 46) u58 58) u64 64),Z4036⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u121 Z1274 121),Z2370,Z3512⟩,⟨(R u79 Z555 79),Z1532,(R u52 Z2557 52),Z3756⟩,⟨(R u79 Z805 79),Z1809,(R u120 Z2841 120),Z3951⟩,⟨(R u85 Z1060 85),(R u36 Z2029 36),(R (R Z3232 u59 59) u64 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),(R u120 Z3307 120)⟩,⟨Z401,(R (R Z1365 u28 28) u59 59),Z2409,Z3574⟩,⟨(R u79 Z648 79),Z1592,(R (R Z2644 u116 116) u123 123),Z3825⟩,⟨Z906,(R u101 Z1891 101),(R u57 Z2927 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4139,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1166 85),Z2214,Z3340⟩,⟨Z455,(R u21 Z1452 21),Z2435,Z3652⟩,⟨Z720,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2720 21) 37),Z3875⟩,⟨Z945,(R u101 Z1934 101),(R u57 Z3111 57),Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4159,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u120 Z1227 120),(R u101 Z2307 101),Z3456⟩,⟨Z512,(R u32 Z1503 32),Z2483,Z3712⟩,⟨(R u79 Z775 79),(R (R Z1760 u100 100) u106 106),Z2797,Z3910⟩,⟨Z989,(R u101 Z1988 101),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4042⟩⟩,⟨⟨Z247,Z1288,(R Z2377 u106 106),Z3519⟩,⟨(R u12 Z566 12),Z1544,(R (R Z2591 u116 116) u122 122),Z3760⟩,⟨Z830,(R Z1814 u100 100),Z2851,Z3955⟩,⟨(R u85 Z1066 85),(R u120 Z2047 120),(R Z3237 u59 59),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4125,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3319⟩,⟨Z405,(R u92 Z1375 92),Z2414,Z3589⟩,⟨Z671,(R u79 Z1598 79),(R u52 (R u36 Z2650 36) 52),Z3840⟩,⟨Z923,(R u101 Z1896 101),(R u121 Z2940 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4143,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1180,(R Z2221 u123 123),Z3432⟩,⟨(R u42 (R u12 Z463 12) 42),Z1470,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3660⟩,⟨(R u79 Z751 79),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z3880⟩,⟨Z959,(R u101 Z1939 101),(R u121 Z3132 121),Z4026⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4166,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u57 Z1242 57),(R u101 Z2317 101),Z3495⟩,⟨(R u12 Z521 12),(R u32 Z1512 32),Z2487,Z3718⟩,⟨(R u32 (R u12 Z789 12) 32),(R u36 Z1771 36),Z2806,Z3916⟩,⟨(R Z1010 u28 28),(R u101 Z1998 101),Z3204,Z4047⟩⟩,⟨⟨Z287,(R (R Z1312 u28 28) u58 58),(R Z2381 u106 106),Z3525⟩,⟨(R (R u12 Z586 12) u28 28),(R Z1548 u96 96),(R u52 Z2598 52),Z3764⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1825 36),(R u120 Z2888 120),Z3981⟩,⟨(R u21 Z1077 21),(R u120 Z2057 120),(R Z3260 u123 123),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4130,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),(R (R Z2193 u44 44) u59 59),Z3325⟩,⟨(R u1 Z417 1),(R u92 Z1424 92),(R u79 Z2418 79),Z3613⟩,⟨Z704,(R u32 (R Z1627 u28 28) 32),(R u52 (R u36 Z2657 36) 52),Z3860⟩,⟨Z927,(R u37 Z1906 37),(R u121 Z2944 121),Z4011⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4148,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1193 32),(R (R (R Z2273 u76 76) u100 100) u106 106),Z3437⟩,⟨(R u42 (R u12 Z472 12) 42),(R u85 Z1484 85),Z2462,Z3666⟩,⟨(R u79 Z762 79),(R u42 (R u36 Z1723 36) 42),(R Z2776 u56 56),Z3885⟩,⟨Z972,(R u37 Z1959 37),(R u121 Z3144 121),Z4031⟩⟩,⟨⟨(R u12 Z155 12),Z1256,Z2358,Z3505⟩,⟨(R Z538 u15 15),(R u32 Z1516 32),Z2537,Z3724⟩,⟨(R u32 (R u12 Z794 12) 32),Z1782,(R u120 Z2837 120),Z3943⟩,⟨(R Z1038 u116 116),(R u36 Z2016 36),(R Z3209 u122 122),Z4052⟩⟩,⟨⟨(R u79 Z331 79),(R u92 Z1325 92),Z2387,Z3550⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u32 Z1554 32),Z2606,Z3789⟩,⟨(R u85 (R u65 Z875 65) 85),(R u52 (R u36 Z1834 36) 52),(R u120 (R Z2906 u116 116) 120),Z3985⟩,⟨(R u21 Z1081 21),(R u57 (R u42 Z2070 42) 57),(R u120 Z3292 120),Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
