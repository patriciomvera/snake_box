import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139652204838996) (lf 57349) (lf 57349)) (lf 4228259887) (lf 122060556427418) (lf 3227941)) (node (lf 112710479126669) (lf 136901614280873) (lf 12986944728738600452128) (lf 3408215)) (node (lf 981886983818403986) (lf 1597507) (lf 8389501029) (lf 3383707)) (node (lf 125905692565637) (lf 13758931085) (lf 2072701) (lf 11274838056))) (node (node (node (lf 2483101701) (lf 15301697636) (lf 2483101701) (lf 2483101701)) (lf 26941189333009) (lf 68725718556701) (lf 3326251)) (node (lf 7674638256168252850312) (lf 4094124085) (lf 59930162520133) (lf 3514795)) (node (lf 990895282853224588) (lf 14295801989) (lf 7449927727) (lf 123154966773776)) (node (lf 100617059377319) (lf 16040714439) (lf 1720444884832075870) (lf 117659824472116))) (node (node (node (lf 2617319431) (lf 16913465468) (lf 2617319431) (lf 2617319431)) (lf 3557187603) (lf 121510330736797) (lf 3277117)) (node (lf 1237015) (lf 139100906021045) (lf 1892455) (lf 3342697)) (node (lf 10805813393) (lf 14027366537) (lf 1657385143260282928) (lf 10469859356)) (node (lf 8560081976655523119240) (lf 1008921229322190992) (lf 3187075) (lf 12214689846))) (node (node (lf 11342520455) (lf 1499191) (lf 15101321435) (lf 3211591)) (node (lf 12416458889) (lf 69823216672815) (lf 1621353597059760168) (lf 3539315)) (node (lf 1351717) (lf 1794255) (lf 2089143) (lf 14362001443)) (node (lf 4094042157) (lf 14765695172) (lf 3293453) (lf 1925187)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449600047) (lf 53332555816989) (lf 3309863)) (node (lf 1216014781417381894) (lf 1531963) (lf 123710025113761) (lf 3539287)) (node (lf 51131384602653) (lf 811075) (lf 8389500973) (lf 3506559)) (node (lf 8412490009117514285188) (lf 1695823) (lf 1711436585126035516) (lf 123156577386536))) (node (node (node (lf 4630683653) (lf 139653278580836) (lf 4630683653) (lf 4630683653)) (lf 26941055115281) (lf 139103322218715) (lf 3391797)) (node (lf 82814444134824463330082835) (lf 4094074925) (lf 59930162274341) (lf 3375461)) (node (lf 855771900466610318) (lf 1630279) (lf 69826438291503) (lf 138548129792016)) (node (lf 1384489) (lf 16040714383) (lf 14093884496544365527102) (lf 12080472116))) (node (node (lf 4765048839) (lf 33538661834789) (lf 9298167940976811278492) (lf 3375425)) (node (lf 1252047976952643590) (lf 139100905971869) (lf 61029808136231) (lf 3342703)) (node (lf 15100813457) (lf 1044949476048404616) (lf 1007699) (lf 139648446742556)) (node (lf 385069) (lf 6107619411) (lf 3260675) (lf 139650191573046))) (node (node (lf 9731907717) (lf 1396149973036711958) (lf 15101321423) (lf 3195211)) (node (lf 12349259912) (lf 12819292335) (lf 16712016101) (lf 3219847)) (node (lf 55528894308389) (lf 5436448837) (lf 17249018089) (lf 15302156388)) (node (lf 90673421238059478307602444) (lf 1540282755446358038) (lf 3522835) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 125359358771296) (lf 1204359) (lf 1204359)) (lf 11879702671) (lf 53332555767885) (lf 3457321)) (node (lf 11745222791) (lf 4228341787) (lf 1153045214564942032) (lf 3293533)) (node (lf 103914654638235) (lf 55531042086981) (lf 110016824868412175078228012) (lf 10939924496)) (node (lf 56628003282983) (lf 6375989319) (lf 140754468831452) (lf 15771959336))) (node (node (node (lf 13221568645) (lf 138553901154406) (lf 13221568645) (lf 13221568645)) (lf 3288670225) (lf 139103053766813) (lf 3522869)) (node (lf 46731190509587) (lf 8389107757) (lf 13134568226422339960868) (lf 3506533)) (node (lf 999903581619536014) (lf 12027664488512300269574) (lf 140203773255855) (lf 98966515908636)) (node (lf 10920940892388331929636) (lf 6510223437) (lf 141304359002337) (lf 139650057355316))) (node (node (lf 7305658333200028598407) (lf 1387137825643986964) (lf 53332690001999) (lf 3506497)) (node (lf 1499287) (lf 1135011022429847708) (lf 13208364209916567142438) (lf 3457393)) (node (lf 15100813457) (lf 647245) (lf 679987) (lf 12080930868)) (node (lf 1532077) (lf 1531274456545771588) (lf 3416479) (lf 14362894422))) (node (node (lf 1187977) (lf 855785096552431766) (lf 17114587343) (lf 3342667)) (node (lf 50031738724379) (lf 4228358193) (lf 1117020816129425576) (lf 3375485)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 140754200363192) (lf 2031651)) (node (lf 12684992677) (lf 122060220711062) (lf 3277079) (lf 117661971955796)))) (node (node (node (node (lf 1597587) (lf 16644833376) (lf 1597587) (lf 1597587)) (lf 12819226767) (lf 53332555702301) (lf 3195179)) (node (lf 82209907429036952849072140) (lf 12685107355) (lf 1153045214430625952) (lf 3408225)) (node (lf 121508719730829) (lf 14295867589) (lf 1135037413930401964) (lf 9664225296)) (node (lf 56628540203047) (lf 14966989007) (lf 1153060608667254972) (lf 100067638165556))) (node (node (node (lf 882795696314450053) (lf 16912449643) (lf 882795696314450053) (lf 882795696314450053)) (lf 97318457409704) (lf 139103322218701) (lf 3473719)) (node (lf 46732801187861) (lf 68723570810909) (lf 129757943210148) (lf 3424615)) (node (lf 53328528777233) (lf 15503909063) (lf 7449944145) (lf 117658213859356)) (node (lf 101716705222823) (lf 123709085573265) (lf 141304291885280) (lf 117659958689846))) (node (node (lf 1188959098322862084) (lf 12617973941) (lf 69825364418639) (lf 3227973)) (node (lf 14429905047) (lf 4228309039) (lf 7047274597) (lf 3359091)) (node (lf 417827) (lf 1695949) (lf 2040023) (lf 1597475)) (node (lf 1925295) (lf 1531274456545656852) (lf 3383707) (lf 15302418532))) (node (node (lf 9887797112474236461060) (lf 12416639145) (lf 53332689952801) (lf 3473749)) (node (lf 12550643867) (lf 175926021685280) (lf 1007723) (lf 3473789)) (node (lf 99517145063557) (lf 14832771277) (lf 8523833435) (lf 17046683683)) (node (lf 15906349229) (lf 104576584825608357357961242) (lf 3293467) (lf 14227955796))))) (node (node (node (node (node (lf 155653) (lf 123159664394326) (lf 155653) (lf 155653)) (lf 7449485359) (lf 1810525) (lf 3309861)) (node (lf 112710479093893) (lf 16711622837) (lf 1585320401457250336) (lf 3424599)) (node (lf 1286173) (lf 565315) (lf 7315693645) (lf 3408255)) (node (lf 125906229436549) (lf 15906611405) (lf 1711436586065690716) (lf 13087604776))) (node (node (node (lf 4630585349) (lf 15772450916) (lf 4630585349) (lf 4630585349)) (lf 3288719401) (lf 68725718491165) (lf 3457325)) (node (lf 7674638256168252833928) (lf 4094124061) (lf 59930162520101) (lf 3539297)) (node (lf 10805797015) (lf 15369543813) (lf 8523735119) (lf 125353990062096)) (node (lf 6715398561535624495238) (lf 13893165199) (lf 1720444884832075838) (lf 123157382692916))) (node (node (node (lf 4764803079) (lf 17047683198) (lf 4764803079) (lf 4764803079)) (lf 3959873587) (lf 139103053717661) (lf 3211583)) (node (lf 47832446984211) (lf 139100906021021) (lf 61029942616135) (lf 3178861)) (node (lf 15100813469) (lf 15638077577) (lf 1657385142991847472) (lf 15771861020)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 3195139) (lf 15772074038))) (node (node (lf 1122439) (lf 30239992635415) (lf 123710025162959) (lf 3227975)) (node (lf 101165808402568) (lf 11732696719070832541742) (lf 15638257893) (lf 3252619)) (node (lf 29140078370853) (lf 1794243) (lf 1892567) (lf 14362632278)) (node (lf 7315267629) (lf 1761367) (lf 3244303) (lf 1597547)))) (node (node (node (node (lf 1106053) (lf 16644751446) (lf 1106053) (lf 1106053)) (lf 91277957943850287122137102) (lf 68725718605909) (lf 3375401)) (node (lf 9731956871) (lf 4228358203) (lf 141302345474257) (lf 3359067)) (node (lf 51129237020685) (lf 1614019) (lf 7315497005) (lf 3539327)) (node (lf 8412526037914533249156) (lf 5436465223) (lf 141304224653533) (lf 125355600674856))) (node (node (node (lf 4630814725) (lf 15435915366) (lf 4630814725) (lf 4630814725)) (lf 401453) (lf 123709890977949) (lf 3424565)) (node (lf 10403111059) (lf 4094074909) (lf 13134568226422340206660) (lf 3391845)) (node (lf 999887088542466190) (lf 56630687948871) (lf 110621361574202983892762670) (lf 139647641436176)) (node (lf 26940786663461) (lf 8781650092566125265038) (lf 141304358756543) (lf 15772057652))) (node (node (lf 10134560903) (lf 33538661720085) (lf 1826911) (lf 3408193)) (node (lf 1237139) (lf 139100905906333) (lf 13208364209916567371846) (lf 3375473)) (node (lf 10805813393) (lf 127556637982856) (lf 1007667) (lf 11274616867)) (node (lf 10994736881380318609442) (lf 5839151123) (lf 3293443) (lf 14227767363))) (node (node (lf 11342520453) (lf 1396146124410372118) (lf 17114603743) (lf 3244363)) (node (lf 101165808402568) (lf 17114325175) (lf 136904835899561) (lf 3277179)) (node (lf 55528088969221) (lf 6241787981) (lf 17249018041) (lf 15435874339)) (node (lf 11879686309) (lf 1540278906820018198) (lf 3178773) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 16040468655) (lf 68725987057749) (lf 3506473)) (node (lf 13892968591) (lf 8254906427) (lf 1013431976714698912) (lf 3211615)) (node (lf 103914386186381) (lf 55531042021381) (lf 139104127590605) (lf 92368640737296)) (node (lf 30239321546759) (lf 7449731143) (lf 140754468831420) (lf 16644374568))) (node (node (node (lf 11074117765) (lf 139653412798566) (lf 11074117765) (lf 11074117765)) (lf 401425) (lf 123709890928845) (lf 3359031)) (node (lf 46732801122323) (lf 8389107741) (lf 130307766132933) (lf 3539301)) (node (lf 999903581216882830) (lf 12027736546106338197510) (lf 1076488969238724782) (lf 100066027552796)) (node (lf 10920940888539839889416) (lf 6510223377) (lf 141304358969569) (lf 12214362166))) (node (node (lf 1122313) (lf 1387141674136010772) (lf 69825498701911) (lf 3522881)) (node (lf 1761431) (lf 1564735) (lf 13208364209366475784230) (lf 3482023)) (node (lf 1335331) (lf 745549) (lf 1666398938913718322) (lf 12214255651)) (node (lf 1925293) (lf 1531274456545771540) (lf 3449251) (lf 15033172035))) (node (node (lf 11342585993) (lf 101717107974313) (lf 9371954918371161194702) (lf 3375445)) (node (lf 1270046982634954770) (lf 4228358177) (lf 893035) (lf 3391869)) (node (lf 88255274414894044026257412) (lf 5167947789) (lf 8523849851) (lf 2031779)) (node (lf 11611185293) (lf 1794139) (lf 3162395) (lf 123159530176596)))) (node (node (node (node (lf 873787397950718084) (lf 138553498501216) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040452239) (lf 68725987057693) (lf 3244331)) (node (lf 82209907429036952849055752) (lf 12819325083) (lf 6913040483) (lf 3440993)) (node (lf 846764701413228684) (lf 15369609413) (lf 1957999) (lf 13087408144)) (node (lf 56628540137479) (lf 16040730831) (lf 2089087) (lf 12080144436))) (node (node (node (lf 1105927) (lf 16913358972) (lf 1105927) (lf 1105927)) (lf 97318457409680) (lf 123709890863261) (lf 3506487)) (node (lf 46732801122309) (lf 68723570745373) (lf 127558718357668) (lf 3457383)) (node (lf 6509830173) (lf 14430036103) (lf 7449747505) (lf 123155772080156)) (node (lf 128105521225897) (lf 15101206733) (lf 141304291852512) (lf 123157516910646))) (node (node (lf 1188972292462395396) (lf 12349513892) (lf 12913288357932669026382) (lf 3260741)) (node (lf 12282159251) (lf 8523341879) (lf 57731273498665) (lf 3391859)) (node (lf 811043) (lf 1679555) (lf 2039991) (lf 1335363)) (node (lf 1925307) (lf 14765695172) (lf 3178761) (lf 15435874371))) (node (node (lf 9887797121270329483268) (lf 136901614297257) (lf 53332555735073) (lf 3490133)) (node (lf 14698127515) (lf 1441185969645944864) (lf 1941739) (lf 3506557)) (node (lf 125906229469349) (lf 15906513101) (lf 8523833403) (lf 17046986878)) (node (lf 15906218125) (lf 14967087323) (lf 3440925) (lf 15772319828))))) (node (node (node (node (node (lf 548871) (lf 125358687682646) (lf 548871) (lf 548871)) (lf 4228243495) (lf 53332555817045) (lf 3211559)) (node (lf 112711552966797) (lf 16711622825) (lf 1585320401323032608) (lf 3473751)) (node (lf 33537319477269) (lf 581699) (lf 7315693613) (lf 3441023)) (node (lf 6641602578041397330052) (lf 15906480269) (lf 1711436586065690684) (lf 116559507521576))) (node (node (node (lf 4630618117) (lf 16644866148) (lf 4630618117) (lf 4630618117)) (lf 401455) (lf 105181121531399715726917660) (lf 3457327)) (node (lf 1543675923) (lf 8389107771) (lf 55531981545509) (lf 3309923)) (node (lf 10403111055) (lf 125908377247941) (lf 8523735087) (lf 126453501706256)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 1720444884831944766) (lf 125356405981236))) (node (node (node (lf 2617434119) (lf 139654889193596) (lf 2617434119) (lf 2617434119)) (lf 3691405331) (lf 139103053652125) (lf 3309887)) (node (lf 47832446984199) (lf 103915996946589) (lf 57731273252903) (lf 3309933)) (node (lf 1319057) (lf 127557309087940) (lf 1657384043480219696) (lf 16644276252)) (node (lf 8560118009301034123400) (lf 6107603027) (lf 3227907) (lf 16644489270))) (node (node (lf 11342520455) (lf 34638307581975) (lf 15101321431) (lf 3293511)) (node (lf 10738647176) (lf 12819325111) (lf 16712016103) (lf 3449251)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 1892535) (lf 15033172003)) (node (lf 7315234853) (lf 52232641372183) (lf 3457297) (lf 2031683)))) (node (node (node (node (lf 1335429) (lf 138552827412566) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 51133398294557) (lf 3408169)) (node (lf 11745239183) (lf 4094124083) (lf 141302345474209) (lf 3391835)) (node (lf 85837127663781805736280084) (lf 1630403) (lf 68726792429645) (lf 85771570872336)) (node (lf 1368103) (lf 6376005711) (lf 141304224653501) (lf 126455112319016))) (node (node (node (lf 9463472261) (lf 15772467302) (lf 9463472261) (lf 9463472261)) (lf 3288670225) (lf 139103053766869) (lf 3473717)) (node (lf 10335994003) (lf 8389107765) (lf 13134568226422340206628) (lf 3424613)) (node (lf 999903581619568790) (lf 56630151012359) (lf 140203773452495) (lf 10469269532)) (node (lf 26940786663433) (lf 1712209) (lf 1153061708313116862) (lf 16644472884))) (node (node (lf 11208302727) (lf 1387141674136125476) (lf 53332690034775) (lf 3440961)) (node (lf 12282159251) (lf 851282596235411612) (lf 13208364209916567371814) (lf 3408241)) (node (lf 15100813469) (lf 127557309087880) (lf 811091) (lf 11275624488)) (node (lf 1433773) (lf 1744981) (lf 3326211) (lf 14228676692))) (node (node (lf 1122437) (lf 1396149973036613654) (lf 14967070935) (lf 3260747)) (node (lf 12349341832) (lf 17114325167) (lf 15638241449) (lf 3309947)) (node (lf 55528894341157) (lf 7315529805) (lf 16712016057) (lf 15436374118)) (node (lf 12685025453) (lf 1540282755446259734) (lf 3211543) (lf 17046683715)))) (node (node (node (node (lf 1597575) (lf 15033262176) (lf 1597575) (lf 1597575)) (lf 11745419407) (lf 53332555767837) (lf 3522857)) (node (lf 927837190414786694) (lf 94905178124558541550665754) (lf 1153045214564941984) (lf 3318163)) (node (lf 121508719730843) (lf 11953868503918561476612) (lf 139104127590573) (lf 98965710602256)) (node (lf 56628540153895) (lf 7449862223) (lf 140754468700348) (lf 138549740404776))) (node (node (node (lf 13221601413) (lf 2031723) (lf 13221601413) (lf 13221601413)) (lf 97318524493969) (lf 139103322218709) (lf 3408183)) (node (lf 29139004465157) (lf 33538661785629) (lf 128108474179749) (lf 3359079)) (node (lf 1318945) (lf 14430101703) (lf 1144045712696787118) (lf 10469531676)) (node (lf 10920940892388331929608) (lf 15101206735) (lf 141304224751841) (lf 13087719478))) (node (node (lf 22541129293831) (lf 103916265447589) (lf 69825498701903) (lf 3547567)) (node (lf 12282159239) (lf 4228341815) (lf 1071984270166769830) (lf 3506545)) (node (lf 303139) (lf 745551) (lf 2089209) (lf 12215148598)) (node (lf 1433763) (lf 1531270608053633044) (lf 3514795) (lf 15033983072))) (node (node (lf 1384585) (lf 12416639157) (lf 1843297) (lf 3391829)) (node (lf 1270064576834273307) (lf 4228259873) (lf 909419) (lf 3416479)) (node (lf 99517413531813) (lf 7315628109) (lf 8389615707) (lf 16912449571)) (node (lf 15906218149) (lf 6376104027) (lf 3244315) (lf 125358553464916)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 68725718556749) (lf 3260715)) (node (lf 6493974569610265067656) (lf 104466222637210) (lf 106993846205060452603936802) (lf 3473761)) (node (lf 990879889489084556) (lf 13758931077) (lf 8523735143) (lf 116557896908816)) (node (lf 88858040197222780681601030) (lf 14027448463) (lf 69827243663455) (lf 13087703092))) (node (node (node (lf 1006706695) (lf 17046683755) (lf 1006706695) (lf 1006706695)) (lf 3691421747) (lf 139103322218653) (lf 3522871)) (node (lf 10182836931262867980292) (lf 95509714816837451367415836) (lf 129757741613220) (lf 3506535)) (node (lf 6509830161) (lf 8486466157489704943750) (lf 1657385143260479568) (lf 125354795368476)) (node (lf 6789194545579406164104) (lf 14027432081) (lf 141304157634784) (lf 125356540198966))) (node (node (lf 9731907719) (lf 12617949348) (lf 123710025195735) (lf 3293509)) (node (lf 12416458903) (lf 8523341871) (lf 7047274537) (lf 3424627)) (node (lf 1351843) (lf 1794253) (lf 2089191) (lf 14227767331)) (node (lf 1053944579064430754) (lf 1802453) (lf 3326217) (lf 15436636262))) (node (node (lf 86321394720901) (lf 16711622839) (lf 1585320401457348688) (lf 3539285)) (node (lf 14698111123) (lf 175926021586976) (lf 1958123) (lf 3539325)) (node (lf 125905424130181) (lf 14832738501) (lf 8255135803) (lf 98967321215016)) (node (lf 1433647) (lf 14832853147) (lf 3490077) (lf 16644735060))))) (node (node (node (node (node (lf 548883) (lf 126458199326806) (lf 548883) (lf 548883)) (lf 7449468967) (lf 68725987057755) (lf 3227943)) (node (lf 918828891648401540) (lf 1116994424628740264) (lf 141302345490653) (lf 3490135)) (node (lf 51129505521685) (lf 680003) (lf 8389501005) (lf 3473791)) (node (lf 8412526040113757855906) (lf 8707854109071898083468) (lf 1711436586065559612) (lf 117659019165736))) (node (node (node (lf 2483200005) (lf 138553766936676) (lf 2483200005) (lf 2483200005)) (lf 3288703017) (lf 123709890978005) (lf 3375413)) (node (lf 1812111379) (lf 68723570860085) (lf 57731139018789) (lf 3342691)) (node (lf 14966546583) (lf 8412670172895966150788) (lf 69826438291535) (lf 16644177936)) (node (lf 8486322024707295297670) (lf 14966972559) (lf 1720444884026638398) (lf 126455917625396))) (node (node (lf 4764917767) (lf 1482805) (lf 9298167940976811344076) (lf 3350935)) (node (lf 1252030384766599174) (lf 139100905971885) (lf 56631493189671) (lf 3285391)) (node (lf 1843361) (lf 114362498449544) (lf 1007715) (lf 138548935098396)) (node (lf 8560118009301034107016) (lf 5704933395) (lf 3252619) (lf 138550679928886))) (node (node (lf 9731907717) (lf 1396149973036711974) (lf 140202833862863) (lf 3342663)) (node (lf 12349341846) (lf 17114325179) (lf 15638257833) (lf 3187075)) (node (lf 29139809902597) (lf 1679437) (lf 1761463) (lf 15033720928)) (node (lf 7315365933) (lf 1540282755446358086) (lf 3391763) (lf 2031811)))) (node (node (node (node (lf 1597573) (lf 139652339056726) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 68725718605853) (lf 3424553)) (node (lf 13892722831) (lf 8254890043) (lf 141302345375905) (lf 3277149)) (node (lf 85837127663781805736230924) (lf 1613893) (lf 68726792429613) (lf 9663963152)) (node (lf 30239724216359) (lf 7449747535) (lf 141304224522429) (lf 11275165736))) (node (node (node (lf 11074084997) (lf 16644882534) (lf 11074084997) (lf 11074084997)) (lf 401449) (lf 121510733455517) (lf 3506485)) (node (lf 29139004465171) (lf 4094009373) (lf 13134550210374361710628) (lf 3457381)) (node (lf 999903581619568782) (lf 56630687883271) (lf 131407143362735) (lf 92369446043676)) (node (lf 10920688686960707141640) (lf 6510223439) (lf 141304359002361) (lf 138550545711156))) (node (node (lf 13355901063) (lf 1387141674136125460) (lf 69825498701915) (lf 3473729)) (node (lf 1237127) (lf 1135011022429913260) (lf 13208337187768711561254) (lf 3441009)) (node (lf 123705863938193) (lf 127557309071496) (lf 811059) (lf 12080021539)) (node (lf 1417379) (lf 51132995510293) (lf 3350935) (lf 14362001475))) (node (node (lf 11342585993) (lf 11437260579116744491030) (lf 17114587355) (lf 3293515)) (node (lf 1269787) (lf 1144019321196298414) (lf 16712016041) (lf 3342715)) (node (lf 55528894275589) (lf 6241755205) (lf 141303956185273) (lf 1335403)) (node (lf 15906250925) (lf 12617996332616565440534) (lf 3227927) (lf 17047249022)))) (node (node (node (node (lf 1335443) (lf 15772418144) (lf 1335443) (lf 1335443)) (lf 16040452263) (lf 68725987057741) (lf 3162411)) (node (lf 18143082831881) (lf 12819341499) (lf 1153045214564843680) (lf 3375457)) (node (lf 121508719763613) (lf 11953940561512599404548) (lf 1067481769849749676) (lf 100065222246416)) (node (lf 56627600613383) (lf 14027448519) (lf 139104060407996) (lf 139649252048936))) (node (node (node (lf 13221798021) (lf 2031851) (lf 13221798021) (lf 13221798021)) (lf 97318390276241) (lf 123709890928797) (lf 3424567)) (node (lf 46731190509573) (lf 68723570810925) (lf 129757943210180) (lf 3408231)) (node (lf 2214830097) (lf 15503843527) (lf 7449976881) (lf 116558702215196)) (node (lf 10920940892388331913224) (lf 14027448465) (lf 141304291885304) (lf 116560447045686))) (node (node (lf 22541129293829) (lf 103366442524836) (lf 69825364451415) (lf 3178821)) (node (lf 14429642887) (lf 8523341883) (lf 1908841) (lf 3539313)) (node (lf 319523) (lf 12175328519692063703106) (lf 2040039) (lf 548899)) (node (lf 1532079) (lf 12544200348022960848916) (lf 3547567) (lf 15301640259))) (node (node (lf 15944059559941) (lf 136901614297269) (lf 53332690051105) (lf 3424597)) (node (lf 10537361555) (lf 175926021685296) (lf 876643) (lf 3441021)) (node (lf 125905692598437) (lf 14027432133) (lf 8389615675) (lf 16912769148)) (node (lf 12684992653) (lf 8255152219) (lf 3277083) (lf 126458065109076)))) (node (node (node (node (lf 1409359877) (lf 126459138850916) (lf 1409359877) (lf 1409359877)) (lf 3288719401) (lf 51132995575837) (lf 3309867)) (node (lf 7674566190327676371080) (lf 1548349) (lf 1876069) (lf 3490145)) (node (lf 990895282853224602) (lf 15369674949) (lf 7449927759) (lf 117657408552976)) (node (lf 88859811084653856798556166) (lf 14966972615) (lf 69826438225983) (lf 116560312827956))) (node (node (node (lf 1543577607) (lf 17047576702) (lf 1543577607) (lf 1543577607)) (lf 3959857203) (lf 139103053717709) (lf 3391803)) (node (lf 10182981046450943836164) (lf 103916399665309) (lf 1062977070777794724) (lf 3539303)) (node (lf 1319069) (lf 15638077639) (lf 1657385143260479536) (lf 126454307012636)) (node (lf 8560118009301034123428) (lf 15101206673) (lf 3162371) (lf 126456051843126))) (node (node (lf 9731907719) (lf 103366442524836) (lf 140202833862875) (lf 3342661)) (node (lf 12416376969) (lf 69823216705591) (lf 7047258153) (lf 3473779)) (node (lf 1368227) (lf 1695939) (lf 2089175) (lf 14228414548)) (node (lf 3288703013) (lf 1745092) (lf 3178765) (lf 876611))) (node (node (lf 95118293082253) (lf 12416622761) (lf 1585320401457348640) (lf 3359063)) (node (lf 14698373275) (lf 175925887369248) (lf 1941613) (lf 3359103)) (node (lf 125906229502117) (lf 15906480325) (lf 114248139091603012690067514) (lf 100066832859176)) (node (lf 3288719399) (lf 14967070875) (lf 3178789) (lf 138552693194836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf9a2bfc4f90afd 0x1a6a423c32b08a2 0x5e412f469b8dca 0x212e2b985a49093) (w 0xf42426c3c307d1 0x1692427c5830a92 0x139c1a448518a92 0x215637a86aa90a7)) (q (w 0xe0404348578d9a 0x2166380867e8703 0x1bca42dc7010c65 0x217e34c885d8dea) (w 0x72c170818f04cd 0x171c2ff861b02e2 0x242df85c50b82 0x218e28e85a290c3))) (q (q (w 0x21962d2854b04d1 0x174c2ea87050c76 0xd92433c6830d0e 0xfa2434c46908c2) (w 0xf0c1e9486b8aa2 0x21be38086fe90db 0x3dc08d48718de2 0x32c067801a90e7)) (q (w 0x118c19a83f090eb 0x21de19083de866b 0x3aa43cc85d0d99 0x126c265487b828e) (w 0x21fe277857090fb 0x1ebc2da8881850a 0x220e3d687a30efa 0x221633f87010ce5)))) (q (q (q (w 0x221e31586e50bf5 0x1a5a444c6f50c95 0x223637f888b8e02 0x1b642a9488f8906) (w 0xa0c3c946d98bb2 0x1b94315489184fe 0x1aec36986849127 0xbae1758270912b)) (q (w 0x1a6444bc6f50ce9 0x222e445867e9133 0x1a8434f489b87ce 0x120c44fc651113b) (w 0x18a2451c2fb1143 0x1b9433b48a59112 0x43c1eb85fb114f 0x22a637d85868bf7))) (q (q (w 0x1eb218cc31907b5 0x22ae448877d050a 0x5d40bd882303b9 0xcec1f848ad82ba) (w 0x22be16d85a48677 0x1922458c28110fd 0x17b406348b38e02 0x17b642d8648818f)) (q (w 0x4aa45ac13f0251 0x18cc13348b7827e 0x8fc2d082e29173 0x156440742e38a96) (w 0x1c0436548bb8aaa 0x17f245fc6b5117b 0x1a5c24145fd8baa 0x187c34a866e9183))))) (q (q (q (q (w 0x1882461c1cb06ae 0xf9a310c1cb0b9e 0x153c25748c590a2 0x23261648594918f) (w 0x17ba465c13f01c9 0x110c1ee45ef8dc6 0xd2c1bb834c919b 0x234637a8628919f)) (q (w 0x1f9e3b987e70035 0x234e13c82850f89 0x235633d86a10c5d 0x23661ea88d784a2) (w 0x1b4c33c48db847a 0x12bc1ea88dd8d5e 0x2386164825891bf 0xbfa471c8b30dfd))) (q (q (w 0x1a8433d48e5914a 0x5740af81c291cf 0x23ae27f859891d3 0xfc2476c14d01c9) (w 0x1c0435a48ef88ca 0x1692479c6a911e3 0x15441ea48f58af2 0x187e30f81ca91ef)) (q (w 0x125a47cc43d0931 0x1bfa47dc14708d6 0xff424a48bd917a 0x23fe45e85a291fb) (w 0x21d2428c85107d1 0x240606987630fa2 0x21d63e6875f10e9 0x1bda481c5ed05f1)))) (q (q (q (w 0x1b9437b48939126 0x241e4498586920b 0x5a411788e504a5 0x242e20d85869213) (w 0x93a220c4410631 0x1c4072490d914a 0x244611782fe921f 0x22ba489c07101d5)) (q (w 0x161248ac57310e2 0x216c378491790e2 0x246e141879e9233 0x247613e82830f31) (w 0x99a48fc44b115d 0x240c133492185b6 0x2224379490385b6 0x1832492c2f91247))) (q (q (w 0x9340d886290dea 0x249e0b4822f09be 0x24a630786e50c99 0x14c495c13501c9) (w 0x24be1bf8518925b 0x4a41cf83ff08e5 0x243417f44738262 0x24ce0b081b09263)) (q (w 0x175438286871189 0x99c31b863b0ba6 0x1a0a462c2db08a6 0x24de38289358dca) (w 0x1544457893987ce 0x231622988c50a96 0x18de38286e50c6d 0x171249dc5a504ce)))))) (q (q (q (q (q (w 0x2430d893d8dc6 0x12ec0fa8518927f 0xb1c0ee4941896e 0x2516372860e9287) (w 0x19aa160c2c11285 0x24f61ab8009127a 0x250e2e886f30b0d 0x9324a3c85f0b0d)) (q (w 0x1b8c3354949847a 0x25362a384ac9297 0x22e24a7c45307cd 0x10c420048b98bb2) (w 0x144c25b495181f6 0x25562a7826692a7 0x7724abc23d04cd 0x484161c2c30596))) (q (q (w 0x256e0b484ae92b3 0xbba4aec88d0b49 0xa6e098812b0536 0x24ba2e6c5cf0b99) (w 0x12e40e384bb03de 0x12aa2e7c28102f6 0x19d435583d10a9a 0x227423e46ab8ba2)) (q (w 0x257e42c86f0925f 0x18ec4b0c6a10d0d 0x25960b481b092c7 0xbcc425496789be) (w 0x1bc4382847f0b0e 0x1a0c2ec85d30d2e 0x15cc1e183e70cfe 0x29c07945d98826)))) (q (q (q (w 0x1a0e16d8956814f 0x25a620a80b907a5 0xbe242fc85f0909 0x11fa4b5c47f113e) (w 0x226423f489b9136 0x25be156824e92db 0xf9a4b8c5010f79 0x24942c349738786)) (q (w 0x25d645282f8924b 0x251c23f4977849e 0x25e6445847e928f 0x16124bdc96304d5) (w 0x25fe156897d8a12 0x120a4c0c5370b09 0x14042c149838766 0x261e45386f6930b))) (q (q (w 0x19ec2c3854907a5 0x18bc2e985d50dee 0x171400445d58c56 0x19dc1e945c58b8e) (w 0x1bdc2a885c78ba6 0x174e2ea8587049e 0xf0c1e98885129d 0x19de07c812c8c57)) (q (w 0x160a2ecc4530bb1 0x1a6c307467b86e2 0x175c30a460f890a 0x18f62eb863c8c2b) (w 0x72a318c5d70c61 0x1754127469b927e 0x72a4c4c54b127f 0x15242c1461b8c36))))) (q (q (q (q (w 0x262e33986f107a6 0xd5a4c6c5470955 0xafc0ee466b8cd6 0x248c2c442bf858a) (w 0xf442a48586931f 0x26462e886750de6 0x1a74368c6d30da1 0x265624285451327)) (q (w 0x265e41385af1051 0x266623780fb0801 0x61e12a81f1030d 0x1b5a12ac22f12cd) (w 0x175e32985450bae 0xa724cdc1f104b1 0x145425c429d81f2 0x267e2a585a4933b))) (q (q (w 0x10441e849a19242 0x17042df80089347 0x174433a83d28b7f 0x174432582fe8b83) (w 0x1b4c30849a58cea 0x269e20a847e8c23 0x253a4d4c97b07d5 0x253a4bcc45312f2)) (q (w 0x222433a49ab8786 0x22264b487488ceb 0x19fa4d6c4150e65 0x8f413548b39166) (w 0x26c620183dc935f 0x26ce2b982db1249 0x161a4dac2ad0b09 0x1bcc4dbc24f0a96)))) (q (q (q (w 0x17ca2e8c5d10c52 0x222c24145f38dce 0x114c3cb462987da 0x3dc05646f38f0e) (w 0x1bec31789b69373 0x26f644f84849377 0x26fe05c84150c55 0x27a4e0c0d101c5)) (q (w 0x1c0430549c380ce 0x954319c633138b 0x272607d811e938f 0x15c24e5c22d0e51) (w 0x51407549cd850a 0x4fc07349cf80e2 0xae405c893e93a3 0x25d64ba824c927f))) (q (q (w 0x3b24e1c07d1385 0x275614289d380ea 0x1a7c350865105fd 0x8b417f469f890a) (w 0x9bc4b183ea93af 0x276e37d898493b3 0x16844eec8bd0a7d 0x2786292822313bf)) (q (w 0x114c4f1c573115d 0x279e306825493cb 0xf424f4c30f07c1 0x18540d849eb930e) (w 0x24fe210893e93db 0x27524f7c7010d51 0x27ce39d89f1827e 0x27d615c84210ba5))))))) (q (q (q (q (q (q (w 0x9444fbc54f0959 0x23fe47f853e93f3 0x16a626585470b51 0x2824fdc54d0995) (w 0x14742d049fd811a 0x280621083d293ff 0x150a37fc9ef0dfd 0x1b9438248bd917a)) (q (w 0x280e03f812093df 0x19fa482c9050d59 0x22141e9467f938a 0x22541f54a05909a) (w 0x149c29488c2940f 0x282e2a684ce9413 0x22fe29f88bf0995 0x1ae429f86e50d9d))) (q (q (w 0xb8422b88c28d9f 0xe341b6850905be 0x150c29f85a30b42 0x1c0437286cb0e0a) (w 0x65426886b50d72 0x1332506c51d0ae6 0xbc12d46cf8d9e 0x215c29f4a0f81da)) (q (w 0x1a8435e84ce90af 0x132a343c6870a9e 0x1a1c4ec46a18a8e 0xeec24c468787d6) (w 0x1ab2509c4391423 0x237425546ad8dca 0x27be4f786b891bb 0x21a63ce87ab10d1)))) (q (q (q (w 0x1ad235dc6d30d75 0x1b407646b5938a 0x28562808584938b 0xfaa357c6d30d5d) (w 0x14743fb4a0b9416 0x160c43c8544942f 0x17362e680089433 0x4c250cc5731431)) (q (w 0x10842c34a1b811a 0x287e0eb82d0943b 0x169a510c18304b5 0x126c2664a2391c6) (w 0x266e4cd825a944b 0x289e0c682d304e1 0x194a514c51d0a7d 0x85409846538caa))) (q (q (w 0x161a10ac2e904e2 0x23c1d54a2b8ae6 0xf7c18f8188945b 0x27bc2d34a2f84b6) (w 0x1ae637286b89463 0xd3a519c43507b9 0x2e45004a35872e 0x28161e18a04946f)) (q (w 0x212a51cc03107bd 0x3440734917922e 0x28f62b985a29477 0xc5c1ab894b0cb1) (w 0x252e28085070cb3 0x28fe01981f30311 0x28fa01ac0350701 0xc3419e438182ba))))) (q (q (q (q (w 0x14ce27e8532867b 0x68a193c30b064d 0x57c0d341a382be 0x6960af81a4834f) (w 0x145a27ec4fd0a69 0x13ec28c451789f6 0x6260ae81888a33 0x62a0c2c15d0309)) (q (w 0x5740c3418b82ba 0x14462798510830f 0x67a0cec1570339 0xc0c18b419f82ae) (w 0xcc61828330862f 0xc52199c3050665 0x13d429543158606 0x127627b849c8a57))) (q (q (w 0x5ca0b8c15502e1 0x52c4e1417382aa 0x270e05c89f48a6b 0x28224a5c4f31295) (w 0x8f417149f589ea 0x282626e8a0c85c7 0x22430c15510c1 0x170c00445cb8b96)) (q (w 0x262e480088b87 0x2a22e4c5e70151 0x185c0e540a98bd2 0x17a630c81ca8bcf) (w 0x7a20e5c61d0395 0x189410541e98c46 0xa5631f82948417 0xd5a30bc66906ad)))) (q (q (q (w 0x19bc1ab46198cda 0xd5e33883568c3b 0xfe2311c68b07f1 0x1a9c24e43f98d1a) (w 0x1276352849c8c4b 0x154a31fc6db0aa5 0x1b842a946698dba 0x154e36f85528cdb)) (q (w 0x15fa337c6eb0afd 0x1bb42bf46718dde 0x188e38086228aff 0xa522e4c6f50b91) (w 0x1bd41fc42958dea 0x18fe37a863e87f3 0x7a22f2c6d30bc9 0x1b4c10541e98da6))) (q (q (w 0x19a637286688417 0x179a054c6550151 0x1ba42e145e78dce 0x17a637485e88b87) (w 0x180230bc6e90c2d 0x1b8c30346018dc6 0x195637186628c0f 0x2232dc6c70cb5)) (q (w 0x1b1c0e540098d8e 0x186636386188397 0x17e22f0c6950bc1 0x1a5432e45f98d2a) (w 0x198e34a86648cbb 0x172a332c6950d21 0x1a5430e45cb8d2a 0x177632385dc8c3b)))))) (q (q (q (q (q (w 0x6a1afc35f0035 0x1d6400d430b8616 0x1a2e3f1801a8c8f 0x6a180c3010035) (w 0xd6c00d430d861a 0xd8e1b1801a86b7 0x6a346c7830035 0x1f3400d46918fb2)) (q (w 0x1a963f5801a8d2b 0x6a353c7ef0035 0x1ed400d46c78fa2 0x1b6e3ee801a8da7) (w 0x6a36ec7d50035 0x1c6c00d46df8f3a 0x6600c83648037 0xd92007c00f06c9))) (q (q (w 0x54c3234015802a 0xd963b7868a82a7 0x1892180c75b0601 0x56c24e462582b6) (w 0x191e3a6868c893b 0x1a52345c7690d21 0x1ddc352468d8ebe 0x1a563bd86a68d23)) (q (w 0x1b4a352c7630d8d 0x1db436d46a78eaa 0x1b4e3b386dc8d8f 0x6a36dc7510dbd) (w 0xc0c4a5401b8e22 0x173e27585ce8dbb 0x12c236fc16913f1 0x231c12644b182d2)))) (q (q (q (w 0xab43a346e182d2 0x8fc34d46e38556 0x93c0b386e58482 0xbc0c446e784a6) (w 0x1b82374c25b1336 0x1f9a370c8d110aa 0x20dc00780150032 0xbfc2e8864a8dd7)) (q (w 0x1bb605c82ab0842 0x1bbe06a80cd0fcd 0x18c435689f70499 0x14042c286fd0dee) (w 0x9a237ac16909be 0x1c4638587018c7a 0x1c6e28b81f90b29 0x1e9a3a8c17b04b5))) (q (q (w 0xacc39847598a3a 0x1c6c2c8475f855a 0xc4c03b85fa8e37 0x354066864680ef) (w 0x1d8e433884c8bf7 0x33606a80cd0db5 0x151c31686af0959 0x5a426f86f5049a)) (q (w 0x2394126476f8a02 0x1bd42a5876e8eef 0x1dbe2bd88ae8deb 0x217425685470b05) (w 0xf1449e478390aa 0x18540db43c7878e 0xe0c0fa85168f3b 0x7d62c9859504ae))))) (q (q (q (q (w 0x234444b88f7049d 0x174e4c485d28f6b 0x1f360c881970d35 0x126c28e81950999) (w 0x1f5622788f48fa3 0x1f661d783b106ad 0xe06090838104b9 0x16523eec1951449)) (q (w 0x14fa3f1c47d0806 0x6c23f5c4f309ea 0x25423f7c15702aa 0x1b14288446d88da) (w 0x223423f46c58c3a 0x231e202844f0faa 0x18fa472c24504d1 0x137c41244a18942))) (q (q (w 0x23de20283d091eb 0x23aa227c44f08fd 0x129431f48eb8806 0xaf40e58640927b) (w 0xaf6204844e8397 0x126c227c195099d 0x252e1c185948c83 0x132a4a8c43f0631)) (q (w 0x99a4c4c49b0a3a 0x64c13549f78a96 0x1f403480a293f3 0x3c1db80a2941b) (w 0x121251fc07d00d2 0x21bc4324a418762 0x1fa428084aa90cb 0x290e18183090fae)))) (q (q (q (w 0x1e0a522c5731429 0x46a3c1c5010826 0x13e42c14a47824a 0x292e2bb85869493) (w 0x293610082030b45 0x293e183830307a1 0x8040ff89f71499 0x90c16f826694a3)) (q (w 0xc542e6865e94a7 0x12b218ac3030052 0x13cc524465f89ee 0x143418886aa9493) (w 0x295e1528a4a94ab 0x133a52cc98d0b05 0x7fc5124a5b808e 0xc441e342038406))) (q (q (w 0xf1e52783d307b2 0x12aa1ecc04514b5 0x13d42d04a5b8936 0xdd42554a5d89f2) (w 0x120c1c785a094bf 0x13cc32f4a6188aa 0x26364c685848cbf 0x1a2a531c0370615)) (q (w 0x29960078019002a 0xfc2531c15d14c5 0xdb43554a678896 0xca45334a6986d2) (w 0x29ae2bd85a294cf 0x11261ef837d0891 0x87e10f82270c3d 0x6400780150d49)))))))) (q (q (q (q (q (q (q (w 0x24a40da46a59012 0x28ba536c2fd1253 0xbf2517c8771336 0x10c43754a6f9446) (w 0x28c43ee4a71888a 0x219642d886494e7 0x12aa53ac3670dd5 0x15cc4a34a77920a)) (q (w 0x29ee31e86be94f3 0x249620d82b31249 0x182a47bc3c511ed 0x21bc4d04a7d9172) (w 0x1c2c2d349a190b6 0x227e44f847e94ff 0x11fa540c5af0b25 0x106c23f4a838826))) (q (q (w 0x192442d8268950b 0x2a264c98480950f 0xbfa545c5750b05 0x2a361588509131e) (w 0x233e46783270695 0x2a3e1a680310689 0x24ca548c19514d9 0x22641e94a93928a)) (q (w 0x2a0254ac47f1133 0xef41a3494b9296 0x9b218ec069063a 0x225c4d14a9794f6) (w 0x28940d5853e9533 0x168254dc6d1095a 0x1682446c47f111a 0x23c3754a9d8ae6)))) (q (q (q (w 0x2a860248330953f 0x1ac635888e707a1 0x225c2868311109d 0xb64134484f90ba) (w 0xb640cc82669547 0x2a9e0cd826a954b 0xe3e1c7838b0995 0x125a4d3c13b134d)) (q (w 0x2aae2348aa9876a 0x4b409582190129 0x2ab61b084610257 0x277e28e857313bd) (w 0x2abe381885d1429 0x23fa558c07101d9 0x39a47fc5010ae6 0x191a559c9c50bf6))) (q (q (w 0x39c55ac0cb019e 0x12cc38d4ab7938a 0x2ae638485a68967 0x125255dc6d10a85) (w 0x29dc2c44abd8806 0xfa253bc2ad0a02 0x1c0a55fc47f1116 0x212c4a1c5731286)) (q (w 0x3b2560c41b0572 0x19c2fd4ac380ce 0x2acc0a587128bf7 0x2b161d985449567) (w 0x2b1e11983b31329 0x32c06780670c8d 0x2b2e06780ea9593 0x169a566c05d028a))))) (q (q (q (q (w 0x264c2424acf8a3a 0x12d40c44ad18a86 0x24142c444b5806e 0x39c02580ec920b) (w 0x251c2a48abe95a7 0x2b5e06980e695ab 0x2b662df8657062d 0x62242fc85f0b11)) (q (w 0xcca56dc25b1336 0x15ec4614add8726 0x169c2d283930a4a 0x2b7e42c886f07ce) (w 0x147455cc9611571 0x25764ae847e95c3 0xfb4571c8950995 0x12d64cd84b487db))) (q (q (w 0x168a572c31f07b5 0x13642564ae793de 0xf2455f4ae98936 0x93a575c407089a) (w 0xb6c3f64aed847a 0x2bc615686f495df 0x3b2579c89707a1 0x104c5274af580d6)) (q (w 0x12542d98aee95ef 0x2be643383ee95df 0x219a57dc3fd07b9 0x125257ec45305b6) (w 0x26042d14aff828e 0x1c0c378898185ee 0xab431f86d90c96 0x15cc1848307047a)))) (q (q (q (w 0x27ac5154b0185b6 0x3ec39a84210566 0x2bfa581c303060e 0x2c1e3e98b058b6a) (w 0x269a584c3051356 0x1a5c58389a788a6 0x3ec39a8b0910b2 0x2c0c3f483fd07fe)) (q (w 0xff457d87ca87fb 0x293e2108a4e87fb 0x1f3c2aa83fd0fd9 0x235412743fd8ab2) (w 0x16b410d813095f7 0x2c1e42c894e9607 0x124a584c32107c1 0x124a585c3bf0292))) (q (q (w 0xff43f24b0d877e 0x1f4046895887fb 0x97a3adc7e10eb6 0x17bc30d495982f6) (w 0xeb424945ef8192 0x2c461da8492961f 0xa1a589c06d01c9 0x2c5607280e700ea)) (q (w 0x2c5e00c800f0601 0x4c258cc31f07bd 0x93a58dc497073a 0x1d40744b1d8172) (w 0x2c8607b8734963f 0x2c8e1848305089d 0x1a22592c4430b2d 0xc8418047018e02)))))) (q (q (q (q (q (w 0xc140608af8964f 0x2c9c1ef4af9860e 0xf5c33a82f8964f 0xc0c18380b90556) (w 0x2cae14182589653 0x1fb416d8b290f36 0x155420a813b0532 0x2caa594c7350202)) (q (w 0x29442f74b2d8592 0xbf4134857b0552 0x18f443786d905f2 0xf4433e86730ca6) (w 0x1d5c183830512f2 0xc0c00380050fbe 0x1611e82db0612 0x34c3e7845315f1))) (q (q (w 0x4f438c806701ca 0x2cb43cd8005026a 0x1f6a002cb2905b6 0xc0c4ad400789ca) (w 0x27b435945ef8612 0x1f7e2aa87ec8eaf 0xb40724005800a 0xc0409f89ed8242)) (q (w 0x120c29d85a694a3 0x194c34b870905fa 0x114c344885912c2 0x34c528453b9356) (w 0xb6c182853b0f9e 0x1ecc3f285af0fda 0x48403e871894a3 0x165257cc135027a)))) (q (q (q (w 0x29461808af914a2 0xbe257cc0d31625 0x1f7c16d89ab1166 0x1f2c1828af90f9e) (w 0x219406080e49167 0x1f7c16d82f70c92 0x19c3ad809d043a 0x22cc09e84770e32)) (q (w 0x294414f81130222 0xc0459480050806 0xff43f28b270f96 0x284c00740058f66) (w 0x50c21e8b0508d2 0x16d43f082990202 0x44e0a38aaa8223 0x4442ca8439001e))) (q (q (w 0x1f8400287d30b6a 0x1618087e507fa 0x1fb2088c3b9092d 0x1cd4540813b12f2) (w 0x10e422283830fa6 0xc0618383050806 0x1cd424181350241 0x12ac4d385a70a72)) (q (w 0x258442a86970e12 0x114c4a7868110b2 0x1f4c3f687d705b6 0x13fc28983850f96) (w 0x165c1ee85b50b5e 0xc0c18383050b2a 0x243a180c3010612 0xb6c3ef4383828a))))) (q (q (q (q (w 0xc144bc87de8773 0x4ec5904539860e 0x14e620185390eb7 0x4dc38c84690221) (w 0x221c0864111826a 0x8f415580b9049e 0x1f2c0888b2b0f36 0x16d421e84350e6a)) (q (w 0x3bc20185390fa6 0x1fb43ad853a81df 0x16d42d787cb0fa6 0xc14077859507ba) (w 0x1f3c18080190772 0x93a077c7e10ab2 0x25e2088c6d90c4e 0x1054180c307060a))) (q (q (w 0xf7420183008773 0x15543f683b90f96 0x39c09a81470fa6 0x2ae07b87350156) (w 0x1f4c201875b0601 0xf5a180ca3307ba 0x18bc2c888e70806 0x2e43e9824f0b6a)) (q (w 0xc1418087cb137e 0x8f414f8303060e 0x7e43ef82830f36 0x1cd40558283059a) (w 0x1f3a055c29901ee 0x3bc05583018ab2 0x1f941fe87b3000a 0xf741be83de800b)))) (q (q (q (w 0x3be22483dc8157 0xff407780f7164d 0x15643f243b9800a 0x112654382f887fb) (w 0xa7c5954539855a 0xff61fe87ce8a77 0x1f7a38cc22d05f9 0x2bdc33988591356)) (q (w 0x1f2c1fe83050fd2 0x143f287d30772 0x258438489e28773 0xa0c580879a87fb) (w 0x5344ea87808eb7 0x1f6c14c82d109ba 0x1e6c2ab8b2b1336 0x1f7c3f4875b1602))) (q (q (w 0xb462aa87e48533 0x218c3adc9ef0995 0x219618483050a3a 0x2194443c5570fb5) (w 0x1fb42b982db1167 0x1fa41dc829905a2 0x163d987e5000a 0xa663f485731165)) (q (w 0x2c8a168c43307c1 0x13bc3c08a4311e6 0x22ce1bf85168773 0x2192487c2db159d) (w 0x28c426549bf89ba 0x16bc3f6851d05b6 0x1252521c309060a 0xb6c1344a51829a))))))) (q (q (q (q (q (q (w 0x1f5a57cc23d15ef 0x1e0426c80650b9e 0xb6c3cd89bf10ca 0x1fb43f485731602) (w 0x1963f085b30b6a 0x1afc582c63d1241 0x26fc269854b1643 0x65418483050a3a)) (q (w 0x2c9e3c08b2385b6 0x2c8c594c2850f01 0x1f4c0328b2b8ae2 0x1ecc00285570fb6) (w 0x142778b26800b 0x163d985570fb6 0x19626b84e90771 0x2312002c0050fbd))) (q (q (w 0xb6c2d343b9832a 0x243e229890e965f 0x15543f6894f126e 0x29ba49bc307060a) (w 0x3ac0e28135043a 0x134c060818d04ca 0x1c1449a86b907de 0xc1c182851d121e)) (q (w 0x243e22982850612 0x155c3ed89370009 0x1f943d985590f9e 0x24de03180e4800b) (w 0x35e06b84650675 0x23f219dc23d0c7d 0xeec24943ff87fe 0x2cc60a3849891fb)))) (q (q (q (w 0x2c5e3f08015162d 0x1002599c1fb0a31 0x11a42494b358852 0x2ce622e8400966f) (w 0xbda57dcafb07a9 0xe6c2d64b3b85b6 0x118458b439b8732 0x2cfe1bb83da967b)) (q (w 0xcf25a0c1470925 0xd3c1a2855900c6 0x1962ab87db00ca 0xd645a0843906fa) (w 0xf9c4428a4e9683 0x1fa439a85590f9e 0x10cc21c843b0f96 0x2d042258307060a))) (q (q (w 0x1f5c18d8064910b 0xa642ab87db09b2 0x15543f682db06b2 0x1964428b310b6a) (w 0x16d43f68b010fd1 0xac44be42998b66 0x1f9403287b2910b 0x134c0ca8b2880cb)) (q (w 0x155c3f687db0a3a 0x25f618483050aaa 0x25f2527c5570fc9 0xc1c2b9863f0d6e) (w 0x1eca4bec23d0612 0x293c3ed87e51656 0x1fb2527c7e50fbe 0xa143f24b2991f6))))) (q (q (q (q (w 0x2c9e3d98b29164e 0x2c9c591887f0f01 0x1c3f287b31652 0x1462003c7e5149e) (w 0x12e412b8a4f83f2 0x1e043eb828102f6 0x21944df84d709b2 0x221c432c7e90ae6)) (q (w 0x1fb414c879b05b6 0x16d43d980650b66 0x1f6a003c7e5000e 0x15542ab87ed1646) (w 0x221e3f280658f66 0x1fa24dfc3991679 0x2c5c4be84010852 0x22c41da887f0f36))) (q (q (w 0x1e0400380050f66 0x1f942aa87ed110e 0x2bbc432879a800b 0x16d4245848f0532) (w 0x1fb400387b3000a 0x1f942ab87db0aaa 0x1c1dd8007137e 0x155459187ec800b)) (q (w 0x13bc27287810fb6 0x1e02003c9cd0f66 0x150a003c00700ca 0xab42c44065845e) (w 0x1e0403a890e8533 0x155c3ed8a4309ba 0x1f4c2cd85b908a6 0x21963d98007000a)))) (q (q (q (w 0x1f6a443c6d10a81 0x219426b84e51486 0x1f4c2cd84530b72 0x163d98007000a) (w 0x1f7a003c2ad0499 0x1bec14c4005800a 0x1600283008f67 0x169a180c63d14fd)) (q (w 0x1d437447db911e 0x219618f83448fbf 0xbe2487c161097d 0x34c072497d8276) (w 0xacc11982fe937f 0x29fe09d89769487 0x1f924dfc13f137d 0x51c0734005800a))) (q (q (w 0x2c5e0a680e695df 0x21ea591c0d115dd 0xc40744b2780ea 0x1f942ad80049653) (w 0x2cf603a80ea9657 0x6123efc7df01d1 0x1a41a341f383e6 0x2d06435826a80d3)) (q (w 0x5400780190d19 0xb9c14e4b438ff6 0xb54052869a968b 0x2d1e1338aa504d6) (w 0xd5a5a4c32b1355 0x230a5a5c37507ea 0x6125a6c2df05c2 0xedc5164b4f806e)))))) (q (q (q (q (q (w 0x22362b9888c945b 0x2ec2e64b518826 0x104c4c84b538166 0x2ce62148b389323) (w 0x2d561da83bb0029 0x6f214bc29703b9 0x93a016c033005a 0x33c46541bd8dca)) (q (w 0x15cc15c890a8dcb 0x3144fc81709197 0x187c30d85cb0c02 0x2d5e0f285889217) (w 0x86e10d83a90a65 0x234415b8b570499 0x75c167453390ba 0xe2c19941d7839a))) (q (q (w 0xb6c2298850859f 0x2d6626f84ac96af 0x1e0aa8159000d 0xbf25adc61d0afd) (w 0x184432481af125a 0x248416d863910b6 0x9f43a58753045e 0x5540ac8157050a)) (q (w 0x2d762ad8752925b 0x5640ab863d1242 0x260c038870e96bf 0x39c09a8b5f0d46) (w 0x2d7e229892d01d2 0x8bc387806f0e95 0x2d7c3b04b618466 0x15543bc4b5f8ab2)))) (q (q (q (w 0x2bba5afcb5f16c7 0x1d942d98779125a 0x192417b492d96be 0x1d2c30881ae96bf) (w 0x54c135806b0c72 0x55c06880cb0ea6 0x14c060815502b2 0x1cb20a9cb610096)) (q (w 0x51409f870f1486 0x1d3c14180ed026a 0x1de42d78775000e 0x258431a88d116ae) (w 0x1c2c42d86490c76 0x5640ab826b0c7a 0x1c141874e8e1f 0x16d40a3877501da))) (q (q (w 0x18d4468870f0eca 0x34c3a9876104d6 0x3040ac815701a2 0x1fba0a9c92d02a6) (w 0xacc4a3470f845e 0x155c3b547ef8836 0x281e50384ce925b 0x1332521c5750db1)) (q (w 0x156c3b84b578a3a 0x56c0ab8b5696c3 0x1de43b58b2109ae 0x16d42aa85710aae) (w 0x2d843a9815902ae 0x1dae060887a82b7 0x1dc20adc15b0ee1 0x15c20adc15b0506))))) (q (q (q (q (w 0x18443874b578506 0x22c43a5870f8c72 0x2d8a5b2cb5709ae 0x2d8e0ac81571242) (w 0x1dc45b0875316ca 0x2d9e2d7877096cb 0x114c3b0c5590ec1 0x56c3b2851d0b4e)) (q (w 0x18f43858771125a 0xb6c0ac81571242 0x2d9c3bc8b610ea6 0x28c4266415b96ca) (w 0x2d845b187529463 0x168c28e892c96cb 0x15543bc857305b6 0x1d4c5b2863d0e16))) (q (q (w 0x56e0ad877516c2 0x1dc2436c41310d9 0x2344003415b82b6 0x1de2003c15b0e9e) (w 0x156c2aa87530d06 0x55c00386350ee2 0x145a003c15b0e9e 0x274a496c38503f6)) (q (w 0x1d44e04b6184f2 0x2d9e2088a4096cb 0xc3c19483ad0689 0xf4446284530fc6) (w 0x165421e84030eca 0x93405c829f0e5a 0x234444b889d04a2 0x1de434186350c76)))) (q (q (q (w 0x5540ac81570aaa 0xf0c0ad874f0ee2 0x15b43b2c0070eea 0x1c3c5b147e38ee2) (w 0x1c3e3b8876509ae 0x1f8c387887f0e95 0x54c3b88b5d0ee2 0x10f42ca470f8ee2)) (q (w 0x1654221872c8e97 0x2344126829f0556 0x1d4c3bc89210c6a 0x5640ab855b0aaa) (w 0x1d740ad874f02aa 0x54c00387750e1e 0x54e2358494800f 0x3920aac23513f9))) (q (q (w 0x56609f815780ea 0x18fa0adc3990931 0x1c3b844438af2 0xe2c2a4894e800f) (w 0x23541e9470f94c2 0x15cc37e85868e5b 0x1d4e194834a8e9f 0x1d76308862d0499)) (q (w 0x1e3b880070ec1 0x12723b0c9ef13fd 0xc24312449d8612 0x18961c28b328613) (w 0x2d2a3b2c379167d 0x9fc3a8477189e6 0x1de6141825a8eeb 0x26223e8c4dd0fa1))))))))) (q (q (q (q (q (q (q (q (w 0x5c51747e389b2 0x213e20e884e918b 0x2492362c4f30d89 0x2dc03b49258276) (w 0x262626d8a7280ef 0x1f724fec22b1519 0x16bc4a547dd89b6 0x28be1b58a689297)) (q (w 0x2986202841106ad 0x4824adc49b12b5 0x29a62cc892d925a 0xa2c05283d90d35) (w 0x6c4128824d0402 0x1854318895704d6 0x1c0ca823d0c7a 0x6c40f0824c8d37))) (q (q (w 0x8f430a86310d36 0x29f40d8469b832a 0x65426d82030412 0x2942e542038fba) (w 0x12bc135802907b2 0x234442a885b04a2 0x1411e860d0c16 0x136c0b4849b04c2)) (q (w 0x942104c007032a 0x8f4318869b003e 0x12b234dc261000a 0x1a6e34d86b30a6e) (w 0x187c10481b30362 0x80c24d819509b6 0x1f7427a8169047a 0x13d434d4203800e)))) (q (q (q (w 0x136c0d981b10fba 0x942104c49b032a 0x1c56c469b82de 0xf4c46a825294e7) (w 0x16442c98403053e 0x232621888c894fb 0xa0c1ef84b504b5 0x216c42c8b40896b)) (q (w 0x161c4c38a00951b 0x99a56cc54b0aa2 0x1332146c28b051a 0x208c532495592aa) (w 0x185c349845a94cb 0x185e28184aa88b7 0x4c4099813f0201 0xd5c20583d08203))) (q (q (w 0x4ce00385cd14e6 0x1a4e061824504d5 0x225c20e867b07a1 0x81c295467b90ba) (w 0x16fc2f580bc9667 0x253450a40bd800e 0x33c06586d2929b 0x24164828ae8967f)) (q (w 0x21320adc15b0929 0x222e209847d1116 0x2d0606180c50179 0x150a5a5c43d0b2d) (w 0x1b125aec1ff040e 0x78e29e854303c6 0xbda447c88f13fd 0xb6c11e8a87950e))))) (q (q (q (q (w 0x8640fb829696c7 0x4b445b811d023e 0x99c02280c883ef 0x22f42d340c984d2) (w 0xdc428288c28433 0xa5e00384af095a 0x1682034c32100d1 0xcca45ec57908ae)) (q (w 0x11644614b698cce 0xbda5b5c00708ae 0x16425b6c6fd0ca6 0x11fa5b7c71b0a2a) (w 0x28225b8c48306d6 0x1c4fa4a09800e 0x1b9e00386e693eb 0x16fa3e6c0070f99))) (q (q (w 0x1c00445bf800e 0x170e00385c28013 0x17122e6c0070b99 0x1c2e545c5800e) (w 0x187e003861e8b97 0x186a310c0070c41 0x1c2f3461b800e 0x17a600385e88bcf)) (q (w 0x230a1e3c007078d 0x1c10f48c3800e 0x72e00381ca843f 0x2b7a18ac0070629) (w 0x1c5a34adf800e 0x2d360038b4c968f 0x2d4a0dec0070379 0x1c4854b53800e)))) (q (q (q (w 0x242e2ab87be800f 0x18240cf4b738ab6 0x172c30f4b758b96 0x147426c8a3096ef) (w 0x16fc2ed4b798936 0x5c42e5860296f7 0x156c2aa87c896fb 0x186c303819c96ff)) (q (w 0x181e22c85a6833b 0x18fc1e383f716b5 0x101454a43c7912e 0x114c2d34b5b889a) (w 0x2e0e2ab88329703 0x17341ab4b858aaa 0x294023838b170f 0x213423e80290622))) (q (q (w 0x22741e983d107ce 0x1c143848897126a 0x2e2622983c30e06 0xbe417f82d5043d) (w 0x2a1609d8a849717 0x9ac5c6c54f0999 0x4825c7c63d11e2 0x2df20fcc1fb03f2)) (q (w 0x2df6126824f004e 0x31a0c0c181097d 0x29405e40c78b86 0x1144226866a9723) (w 0x108405c89b69727 0x28824dbc85d11a2 0xaac58e4a2184ea 0x2e5e27d8592972b)))))) (q (q (q (q (q (w 0x2e6633586550665 0x218a5cdc19512ad 0x147447f4b9d8ae6 0x2e8628488c2973f) (w 0x1b525d1c4e90ae1 0x79c10146d5925e 0x8f45cd824d05be 0x182c478885b11a2)) (q (w 0x5a43068855095a 0x12b2497c4db0936 0x24bc0d847578eae 0x19640158252974b) (w 0x2da62e68b68974f 0x2c9641d8b250e85 0x2d3e25c8b4f096d 0xfa20e9c4fb03a6))) (q (q (w 0xa45a04ba98186 0x22b425c4bab87a2 0x13ec0ed81d91046 0x76e06080e883b3) (w 0x22b603a80d110f5 0xa7c15582ad1649 0xeb42a244fb89f6 0x2eb616c88c2964b)) (q (w 0xbda5d7c3e504d9 0x13645cf4bb1914a 0x2ece0a280ec973f 0x136c0ca81691749) (w 0xcc42e68666974b 0x2dee5bd80588663 0x282e19780c51415 0x186a5dac1a90471)))) (q (q (q (w 0x102c2c146018c02 0x34c1f84bb78aea 0x2eee3e681b09773 0x2eba5dec0b3018d) (w 0xb5c17b4baf8c7a 0x2f0629088c2977f 0x25964b286b51449 0x1eac5cd85571059)) (q (w 0x2f0e14282830f22 0x1e4442d822f16bd 0xb6c14f82851786 0x20ec5cb8555107e) (w 0x80a5afc27d0f86 0xa9c0b48ae911e6 0x208c28086f5056e 0xa0c3c887ab03a6))) (q (q (w 0x2d7c1428557105a 0x23ce2b8827d0f86 0xa7c27d82590f55 0x1c2c09d865305f2) (w 0xb6c46685a70e86 0x20b428e855b0f86 0x156440484530aae 0x16d440b85af107e)) (q (w 0x27443a144fb91e6 0x227442689a70182 0x169c3828709126a 0x1fec2ad87c305b6) (w 0x114c2ab882d0a3a 0x16bc41f85591012 0x13ec47985b5102e 0x8bc5d2882289f7))))) (q (q (q (q (w 0x1f0c3c881d30f56 0x13ec13e82850506 0x155c41685af107e 0x8bc3c841d391e6) (w 0x11d40e985b889f7 0x2df23a1c55511e6 0x2e6c1278269014a 0x221450a819b047a)) (q (w 0x18f42b982ad0d06 0x1c0c42e870b0c62 0x13ea3fdc2db173a 0x76650a82f703b2) (w 0x1f0c3fd853b0f55 0x20fc2ab882d0ab6 0x20ec3a188170b66 0x7643f088f303a6))) (q (q (w 0x194c42e87fb0f56 0xb6c5ce870b0e06 0x155c2ad882d0f86 0x16cc41f85730fc2) (w 0x20ec4798743102e 0x63434141d383a6 0x23c43568a9a83b3 0x126c37886f70df2)) (q (w 0x14ee1e183d089f7 0x285429f82f110c5 0x1aec42e86cb0e0e 0x147428086b711e2) (w 0x13bc3c847438ae6 0x227c17f479183a6 0x163e2c783dc8fc3 0x202628285031185)))) (q (q (q (w 0x1c4240bc8f10fa1 0x1c464f1886710d6 0x2b5a433c93913fd 0xa7c17b486b828e) (w 0x1afc41d81f50ca6 0x2e943e88b9f0f56 0x156c41687c305b6 0x8bc0e985570ad2)) (q (w 0x208c2aa883f0f22 0x9323c8c1d309d2 0x15b43c847ab82d2 0xb6c54841d383a6) (w 0x1e465b68a148adb 0x2e743e1c8e305ed 0x59411381b69047 0x20b606d89b8844f))) (q (q (w 0x20ee0b58313095d 0x151241fc2d714d5 0x171244fc503145e 0x1512479c61b0326) (w 0x15cc4ff4939845e 0x2a463ec8482945f 0x181254dc0430b89 0xdac2a24ad78bd2)) (q (w 0x2b5e56b819e86d7 0x2d7e3ec85070a79 0x2e5e16e82d70c3d 0x3440a3827501cd) (w 0x2f0e3508862974b 0x3b25e2c3c30cf5 0x58c37340318062 0x1743724bc784a6))))))) (q (q (q (q (q (q (w 0x53421e815280bb 0x2f262a384cc8dcb 0x17125e5c51d13fe 0x6ac4ab4bcd818a) (w 0x29cc47b4bcf85ee 0x282a5e8c3b10fb2 0x2d9c4614a0b8336 0x17c25e9c2d905e6)) (q (w 0x172a064c0c90012 0x4f438c45f18326 0x2f5613f8b1e8e33 0x20da5ebc0bb0b89) (w 0x59430f41d383a6 0x150a5ecc61d106f 0xbda1c6c395071a 0x3142e64105820a))) (q (q (w 0xc4452f83d097b7 0xf9c1c98a9c94bf 0x1a3c2124bdd88b2 0xb3c1f34bdf8c32) (w 0x2f8e02481b297c3 0x29ca5f2c5770b09 0xdbc5394be78606 0x2fae0118a7297d3)) (q (w 0x26d25f6c7cd04a9 0x94a5f7c4f309f2 0x2f141ab4bf18556 0x2fce22b84590ae6) (w 0x94a4d1c3111345 0x267a5fac2a902da 0x6ac5124bf785e6 0x2fe603186908357)))) (q (q (q (w 0x169a5fdc27511c1 0xa945f24add95ba 0xcac0c888c297fb 0x300614786d897ff) (w 0x289e5e58a27159d 0x7e00f8027036d 0x13de27c84f70db1 0x14f227cc2ed1435)) (q (w 0x31a1c5c38b0726 0x88430d4a1b808e 0x58c15482528443 0x2ef605d8bbc9807) (w 0x15e41ab4c059656 0x301e2d385a50726 0x11c604cb2b018d 0x303629285a69817))) (q (q (w 0x5a411e816310c1 0x2cac0238bbc90c3 0x15ec14585a4977b 0x1a3c32d83168517) (w 0x1b6232dc36f084a 0xdd4288468f893a 0x1074205866a981f 0x88611482209823)) (q (w 0x8a615482a11775 0x2eee3dd843d0e65 0x8840ff8b7b0365 0x6c459585c50c36) (w 0x30220ffcb2b0f9a 0x15f436c4c13814a 0x132429e457d8c36 0xf4c5f483d4982b))))) (q (q (q (q (w 0xfdc147867097d3 0x42c0838098851f 0x99c14986d88133 0x19c613282f68527) (w 0x305e40a843d0e81 0x6ca5f1c04317c5 0x2f8c1f58045007e 0x2f8e1b88544807f)) (q (w 0xfd45ef837506d5 0x2c3c032436b871a 0x1f645f18356871b 0x92612486d887eb) (w 0x94a5f1c43d0929 0x7fa15ac163056a 0x14743474c19847e 0x2cac32c459d8b3a))) (q (q (w 0x239260dc0290d1f 0x8c0d948e58186 0x307634985cd0056 0x7720c2c5150309) (w 0x74c2e741dd83a6 0xb0e0e982c28b9f 0x250215fc1d3057d 0x74c160494183a6)) (q (w 0x3e0e9800e8583 0x6200ac1d30029 0x74c51f401983a6 0x2d560e98b54947f) (w 0x1b620e9c1d303ed 0x294c11041f78486 0x2cac2e28b7b035a 0x8861218292835b)))) (q (q (q (w 0x4ec1ab83690909 0xa459580bd0b9a 0x90e1218c00817b 0x5ce0d881e502e5) (w 0x39c149c0cb0d21 0x7de2bb81f694a7 0x116a600c00f0db5 0xb6430f4c1f8722)) (q (w 0x2d365a6845a9843 0x165c1c281f90a2d 0x1a9a0fcc2c90242 0x2d54611c00f0032) (w 0x309e00c8690984b 0xeec1da8b55001e 0x20de2e588369853 0x1b1a5f1c14717c5))) (q (q (w 0x30ae0078019002a 0x1c6a0fcc13f03f1 0x546004c2d86f6 0x3040734c018032) (w 0x30c62998b7c985f 0x191a619c6d10a7d 0x12b261ac00f0032 0xbb40ee4c378936)) (q (w 0x30ee03e80389873 0x274a61ec54b0499 0xe0c3894c3f828e 0x3c00a8c269883) (w 0x2df40ef82f6984f 0x3040ab4b7d849a 0xa84154861e9887 0x311e159872e988b)))))) (q (q (q (q (q (w 0x161a624c14d13a5 0x86c0984c3d987a 0x7742ae82e70b5a 0x2c0e1768b028437) (w 0xfaa625c2ed0b59 0x214a626c0c10ea6 0x86a627c3b7066e 0x51c39d421b9606)) (q (w 0x5143864c51827e 0xaa44614c53827e 0x315e09f8b3c98ab 0x4fc3974c5981a2) (w 0xb0c11a809c98b7 0x1f408e8121024a 0x4962ff8170823b 0xb9617482e503b9))) (q (q (w 0x74a174c859108d 0x30462b4c5d81f6 0x16ac04688b498bf 0x4fc08f81d30586) (w 0x22d609e89828b57 0xb0a4c1cbbd07cd 0x2040518121046a 0x3dc0e94bbd877a)) (q (w 0x318e2ba83f898c3 0x3196060814702ad 0x2fa2633c96107cd 0x5b41264c698056) (w 0xb644ab4c6b8552 0x30d2295c52b1666 0x546114b33802a 0x30d61898b869847)))) (q (q (q (w 0x13f2636c5210a85 0x8140cf44fd8712 0x2b2e0308aca840b 0x67a630c0cb18c1) (w 0x5c630419f840e 0x225c24d8a5e840f 0x15e44ff4c6f90aa 0x2c7a638c32b17be)) (q (w 0xeb40f14c7381a2 0x31de13c88ac98eb 0x2cf2526ca4d05ed 0x14fa63cc0b918a2) (w 0xe2c5b44c7b8a4a 0x55e0a6815698fb 0x67e4ab819f0b4d 0xe263fc30f0691))) (q (q (w 0x320e25f8c818c4a 0x2f7a642c9930a85 0x105444c4c8786de 0x71244cc3c3134e) (w 0x1c245e54c8989de 0x322e34289610d76 0x2cf2646c5b50e95 0x155c3d34c8f826a)) (q (w 0x2672649c9ff1923 0x9cc3d64c9582ee 0x9ee639827384f6 0x1f9a639c8791429) (w 0x213264bc0cb019e 0x20621fec45307fa 0x3041fe8c99987e 0x1baa64dc27b0f8a))))) (q (q (q (q (w 0x326c58f4c9d8856 0x27be4f78a249937 0xb25a2cb4503b9 0x16b401c82170426) (w 0x21341e8844b061e 0x1bc437b8859114e 0xbb42de85010b12 0x5e4424829f057e)) (q (w 0x1dcc1e18075192e 0x30440c84130b02 0x326c4218c4917aa 0x51c4e28c96805b) (w 0xcbc4174213964e 0x2c418780bd10a6 0xfac50083d10652 0xeb442c88a7113a))) (q (q (w 0x217c37886f70df6 0x114457582b30b12 0x4ec21083c3157e 0x84c40c80750a02) (w 0xf4210bc02d0e8a 0x273c39340bd817a 0x304280885f0766 0x206409d8421042e)) (q (w 0xb43a282b30426 0x85e23486ea805b 0x325a37dc31117bd 0x2ab212fc25f02f2) (w 0x97c5ea484981fa 0xb5417d425f8592 0x141428186531186 0x8cc24289950d46)))) (q (q (q (w 0x2b0c64b48538766 0x214c393808d0262 0xa7c16081fd05da 0x8dc05048a78ee6) (w 0x1c9a556c1dd1403 0x229c0fe814510a6 0x9643b9829f0582 0x114c22684511086)) (q (w 0x10541e18abf0896 0x214e12f87450276 0x301a453c46f0dd5 0x173444b885514be) (w 0x169405b86990a8e 0x231c2298b8912f2 0xf0c16d8899134e 0x228a463c13b082a))) (q (q (w 0x171430f8b9305aa 0x1dc28285030b96 0x1c9c1d98233158e 0xb040fe8b3d028a) (w 0x105409d8773053e 0x9641e1825f0e8a 0x214c06080c3018a 0x114c57e884c80ef)) (q (w 0x1403b8c9884bf 0x1c9a03bc8410f8a 0xb403b48538466 0x1d44412402d84f6) (w 0x1474350402d805a 0x834160895880ef 0x13b4350c1c3038e 0x1a9a451c17b00ea)))))))) (q (q (q (q (q (q (q (w 0x2b2c52949598196 0xafc5a24a53828e 0xd5c50585cc94bf 0x32c3454aeb908e) (w 0x1bc44378b9c968b 0xc9c1a74bd585b6 0xc9e4678359072e 0x3ac2aa81470b71)) (q (w 0x233c193833d009e 0x15c42e7825b02f2 0xf3427780750aae 0x2cc22e7c02d07c6) (w 0x2cc638d859106f6 0x2a025efc6530dad 0x12ba28bc94b0a2e 0x51c07646b18d62))) (q (q (w 0x1cfc44c88129297 0x326e2c684b89933 0x1a860bd88e90d41 0xc9c19e804f0fbd) (w 0x1a8412d8179119e 0x13bc027c0750aae 0xb41f183cd0b9e 0xc9e0248b68805b)) (q (w 0x14fa2e7c63504d1 0x66c34341df83be 0x31455f47df865e 0x1054058813b118e) (w 0x187a463c4530786 0x23c45754c9f8456 0xc6c5274ca190b2 0x95c651c4bb0972)))) (q (q (q (w 0x1332652c17b09de 0x2e82653c5210332 0x16d443f4ba18a0e 0x32ae06586da9953) (w 0x32b6215843b0031 0x251a657c14713a9 0x3ac09a813f0ebe 0x114c1fe85730182)) (q (w 0x23741e843fd8826 0x239c2a389da91bb 0x14044edc3d111ba 0x32ce2aa87b09963) (w 0x1d465787a307fa 0x1ebc13d87990f5a 0xb43d68ca9005a 0x24d40ed884c87fb))) (q (q (w 0x114c16d8acf0e0a 0x155c2aa87a70f62 0x9ec3cc87ad00ea 0xb601683fd0f46) (w 0x3b20edc13f01d5 0x3ec375427b829a 0x143418889da87fb 0x276e4cc86ea8a1b)) (q (w 0xf5265ac4d5105d 0x89417e4cb78046 0x6a4455802c9973 0x1aec38485a8805b) (w 0x149c1f3868512c2 0x3272293c32b08b2 0x11c445345a98876 0x10a421c8c00914f))))) (q (q (q (q (w 0x32ee0b788da993b 0x5bc0de82dd1499 0x19f4318825317ea 0xf543da864b0e06) (w 0x2bd464b80ea837b 0x1d14526c075029a 0x108447387b2997b 0x140465e87b3946e)) (q (w 0x31f265ec3c3005a 0x126c02480b30176 0x1b44135824f07d6 0x18f431888590db2) (w 0x285437e86f10df2 0x285611e85010786 0xfac426838b1699 0x1b345a6c26918d6))) (q (q (w 0x215431e863110b2 0x12ac20e86b30d52 0x8f428083c314ee 0xab450a85750a8e) (w 0x21643688b4c8957 0x1bc437c863d0c62 0x29de11e83c30dfa 0xfac426838b08b5)) (q (w 0x189c31688590da2 0x29dc14c83cf049e 0x28542ba84ab0622 0x8f428082ad0786) (w 0x116e0ab87448717 0xb41e185010f66 0xe2c06081568957 0x166c3f2847511a6)))) (q (q (q (w 0xb428087b30e8a 0x16dc65e838b8786 0x274a50ac841104a 0x14043d9847518a2) (w 0x31ea3d9c02d0786 0xa143d94a77844a 0x51c57a8a528f67 0x2d36067829294a7)) (q (w 0xd2c1a783970679 0x27be4f7886298f7 0x19ca63ec51b09a9 0x9261ea88df0492) (w 0x32f622c832b07d9 0xa1450a87b314a5 0x2bd45a247b3942a 0x2b2e0a18b171596))) (q (q (w 0x1cf229bc5371369 0x15cc01689c31596 0x209c14285b31052 0x16da3d9ca150f66) (w 0xc8c25f49c38b36 0x210a50ac4ed02fa 0x270e4e18acb8ac2 0x30c257ac0f70fcd)) (q (w 0xb640034cbf91a2 0x14cc134824d14ae 0x1a0431e863110ba 0x295e11e82ad0d12) (w 0x2df6329863116f9 0x1a2434086311861 0x12745058b529863 0x1aec4b0861d049e)))))) (q (q (q (q (q (w 0x23445f9863f178a 0x18e431d845908ae 0xb6c13487630c6a 0x8f415683c30ae6) (w 0xc8c6408a14893b 0x1d45f9cc9702fa 0xfac60f884c9903 0x55c64087b2983f)) (q (w 0x1f1411e893f0e8a 0x270e01688411386 0x127c24e88d3187d 0x320600280c1005a) (w 0x24fc3a482851891 0x156c64087c9047a 0xa145934c81805a 0x1c2c3258980964f))) (q (q (w 0x93c5be88d10dfa 0x8f416d80c50186 0x2c9a4c0c573055a 0x270c2d987b31902) (w 0x1ecc1428a528f67 0x2e422d47b39386 0x270e19184ba88b7 0x33c4ac4b2782fa)) (q (w 0x33c065869492b3 0x93425482989903 0xab4468885d1322 0xc9a660c23d0826) (w 0xfac426826b0722 0x1ecc2de43278786 0x28ac4af884c8723 0x1cca4afc41308a6)))) (q (q (q (w 0x8f41934cc393e2 0x1bdc60285c6998b 0xf0c2ec8a2b008e 0x16122e3c413055a) (w 0x217431f824d0946 0x24542e344a391a2 0x171e229895f1456 0x2b1a3d9c7b30b71)) (q (w 0x15543d94915827a 0xa1462b43918722 0x257e05c88988f67 0x25a446ac8d51729) (w 0x8340d34ac7847a 0x331e0e381c3034f 0x3052664c5550b71 0x1f641ab826b0a0e))) (q (q (w 0x32fc5a986350d9a 0x8f420981a9065e 0xa6260ac02d0166 0x18d442e89910dba) (w 0x174c05d80b3198a 0x11342288413055a 0x113460a4ccb909a 0xf0c52b83eb109a)) (q (w 0xab42e980bb0166 0x22a260ac02d0826 0x4cc3ec88e70aea 0xebc60a80c516a6) (w 0x2ec05983c30762 0xb420982ad0ba6 0x222c2288c148267 0x1bf417a8b7c9117))))) (q (q (q (q (w 0x2e4c28382990a8a 0x1a64366848508fa 0x222c0628cbf0b8a 0x2ec059823d0352) (w 0xb420982ad0ba6 0x224c14c41338266 0x150a17ac421172a 0x230a445c3ad043a)) (q (w 0xe8c1a348a98a46 0x107420588c28747 0x33362ae882e982b 0x261437886d90936) (w 0x18f442c8326999f 0x2cc11e86fd0de2 0x18d4340832699a3 0x33442c4824b0f06))) (q (q (w 0x2cc280823d0826 0x162412584ac864f 0xc9c65086f10d52 0x104c28685010166) (w 0x2a8c46143278786 0x216c35784ad02da 0x28144c5867908a2 0x15d42bb832707a6)) (q (w 0x14042868ccf0a8e 0x8f420987e50786 0xf0c6588313005a 0x22b440c43278826) (w 0x128c31a478384f2 0xab41e1849d04d2 0x127616d823d0ae6 0x30422d84ab1301)))) (q (q (q (w 0x6a43c187c5093a 0x206401688410fca 0x28da251cacb093b 0x2092255c23d11aa) (w 0x293403a838b17e6 0x12ac3a2849d1086 0xb442084a30f8a 0x19da1c5c8190786)) (q (w 0x11ac55e467785ce 0xe2c22d824f0baa 0x8f42558745029a 0x127442184a30f8a) (w 0xab41c883c31032 0x27921c5c02d1082 0x210a24eca2b10e2 0x128e20982ad0b8e))) (q (q (w 0x9343ec84a51485 0x1bc45c9863108fa 0xa645a985c50dfa 0x14046588699018a) (w 0xf0c66083270a1a 0x2ec059823d0fca 0xb415684130ba6 0x2cc52b8cca864f)) (q (w 0xab420985d30176 0x12ae5f0847c894b 0x11345c9852b16bd 0x199c36484ab08a2) (w 0x171431a86990d9a 0x3146188cbf16a6 0x2ec1938133094a 0x1f1411e85d30166))))))) (q (q (q (q (q (q (w 0x104c251859b0ac2 0x1f940d483c30716 0x4ce0168841055a 0x2e52193c45f0dd5) (w 0x11ac528438b91a2 0x4cc1c888808947 0xcbc1958b868267 0xe2e1c586348723)) (q (w 0x129661f859b0b75 0x329c30f816d052d 0x18fc35d861d0af6 0x1a14208840510aa) (w 0x21345028cbd0d02 0x126c11e84530786 0x15e4575450d8a3a 0x18fc49a86b90d36))) (q (q (w 0x1c0c382863118de 0x114c1e18acf0e16 0x1434061849b047a 0x2fa401583d48a1b) (w 0x171e468889704a2 0xca428d84c91969 0x93a2eac5a7031a 0xb5415087df16a6)) (q (w 0x18fc1ab86190cde 0x16041e188d118de 0x126c016823d0266 0x8cc506872691ab) (w 0x202429f4981843a 0x9ac1f582d50992 0x1a043668269154a 0x114422688d50c6a)))) (q (q (q (w 0x262e016823d0786 0x1d1464b813f1389 0xb406887c5158e 0x15fc2504a0d8786) (w 0xa8430e854507a2 0xbdc44f847908ee 0x28fa250c89705fa 0x1c9c1de811d0862)) (q (w 0x1dcc10e82331302 0x1b4432484a09303 0x8f4134863910b6 0xb644d188c28943) (w 0x225c63584a105aa 0x3332250c23d11a2 0x262e42187e51316 0x173a4d1c4a51595))) (q (q (w 0x2356016823d11aa 0x28de09e823305f9 0x2b1c3a28a0d18ad 0x16c440c89a30f8a) (w 0xb409984a51086 0x6644ec44a58786 0x188419580c305b2 0xa8414783c70b9a)) (q (w 0x31ac127869b07a6 0x234444b863f18de 0x8f409985810786 0x19621e3c49b005a) (w 0xf4c00189a38822 0x276644b85c707aa 0x101407a85f30bfd 0x172415482a102e2))))) (q (q (q (q (w 0x9441e980030186 0x234444b85c7049e 0x17fe1e18ac7047a 0x282506c5d705ed) (w 0x31f44174a43811e 0x1c1c3688b5c949b 0xb6c341819f16ea 0x9a252bc5c30c0a)) (q (w 0x8f41f2898b05e2 0x272400743e5805a 0x2d8c1da83bb053e 0x325c21e89810926) (w 0x2e422d87450182 0xf4a4e4c14700ea 0x225c5ca83d50df6 0xc4461a46fb91a2))) (q (q (w 0x18d462182689547 0x8f43f283c30df6 0x116440c814705b6 0xac32d4b5f88ae) (w 0x2e5412883d507a6 0x9a431a88d1112e 0x310c32dc23d0786 0x112c22b89c916be)) (q (w 0x51c01681330b02 0x1c0a5afc81905b6 0x149c56783570886 0xca44b944438936) (w 0x1a0c2ea8972970f 0x13b431a86810e06 0x310c3b145d58b8e 0x210c16d814716be)))) (q (q (q (w 0x234c09988190b62 0x23546664b5f894a 0x29d25f0c8430fca 0x4c446180fb011e) (w 0x1f9416982d5025a 0x2b1c3a2813f17c2 0x114422583c3005a 0x1c9c112822b089a)) (q (w 0x1294469898b0466 0x325a53acb5f08a6 0x4fc03a8a751302 0xf0c0168ac70e8a) (w 0x129409988d31316 0x14f24c0cb5f08a6 0x126c31a86cd0a56 0x140c18888dd0d56))) (q (q (w 0x1b2453087d906ae 0x1aae1898cba8a57 0x14ac364cb530b9a 0xf0c4c080c50186) (w 0x129446987e5005a 0x2d7c229844d08a2 0x87451f87e69303 0x2ef417e803b01f6)) (q (w 0x2da43938c6103a6 0x100c20884770722 0x19241e883eb146e 0x18ec42d889712c2) (w 0x1f941e182690c6a 0x112c09f80750ee6 0x15120e9c44d08a2 0x142c11586790da2)))))) (q (q (q (q (q (w 0x1f641ab861b07a2 0x2cc5a985c514c2 0x2c9c3f3450b8176 0x4b407b850b0076) (w 0x74c16982d505b2 0x1d1411e813f0fca 0x114422583c3158e 0x2cc2768133089a)) (q (w 0xf020e9c02d0176 0x162c2898397023a 0xc8c50a834f0696 0x4fc03a8773192e) (w 0x3174375498b89da 0x12dc516858b142b 0x14f41f5851b0652 0x18e431d86d112c2))) (q (q (w 0x28fe276813f0ee6 0x4b409880fb153d 0x1c9c51f826905a6 0xd9c1d88371122a) (w 0x74c18783cf0cb2 0x11d43f280bb1316 0x2b1c3a2823d027e 0xf0c01684a511a6)) (q (w 0x2d7c22684510896 0x74e4c088250266 0x18f434c8bd304d1 0x19f444b82a90542) (w 0xdc611e83d515f6 0xf4c4d1c0011345 0x28fe1e188970bfe 0x3ec1ce89530dd5)))) (q (q (q (w 0xca409681310692 0x9a41f58c4d05a6 0xc3c51f86350d02 0x1d43f281d306e2) (w 0x2b1c3a2823d027e 0xb40d484a511a6 0x1134228844b0786 0x2094276813316be)) (q (w 0xa8428541d39302 0x8f41338b7d16ba 0x1b4433e863d0fb2 0x2d4c53083d10cf2) (w 0xb5416c850a86e3 0x3040ac437186e2 0xf0c563874503a6 0x1294469802d16be))) (q (q (w 0x8dc11a81dc82b3 0x99c393818d0382 0x7720e9c773146e 0x74c393817709f2) (w 0x2c1a0bbc773146e 0x169c0cf86730992 0x8de1e18b8907a2 0xf444d58411180d)) (q (w 0x18f444b89610e16 0xe761e186350c76 0x301c0cf8963129d 0xf0c1ab8b890a4e) (w 0x213227cc02d0352 0x228451b47018e02 0x2ef41fe4963827a 0x4fc03a87730b56))))) (q (q (q (q (w 0x6642be43fd94e2 0x99c63584ab0936 0x18f431888590d32 0x8f433e8673112e) (w 0x15f61d989628957 0x23c33b81551559 0x1c9c1fe8471076e 0x1dcc38080c10afa)) (q (w 0x33322d5c13f00ea 0x186c2e289638336 0x18f4318826b18d6 0x8f43f2884d0d12) (w 0xb5401680bb0166 0xb3c2a2498185b2 0x1abc368897315d2 0x8ac313862d10b2))) (q (q (w 0x186c635816d0a0a 0x3145a985c50cce 0x16ac16a82d91302 0x8f43f281330b76) (w 0x2d7c563874508ea 0x5641e184a511a6 0xb3e01680bb0166 0x26ac2d384c9033d)) (q (w 0x16ea0cfc85910de 0x1d1411e84750b56 0x1512264c3c3158e 0x8ac12681e517a2) (w 0x2d4c2e2861b0552 0x1a2431880bb0166 0x1a143688681112e 0x18f4135896303cb)))) (q (q (q (w 0xb543f2884d0d12 0x132416d884305b2 0x234c11e82cf02b2 0x4cc2528b5f005a) (w 0x150c368855292c7 0x142c42383930612 0x16041e187d90cde 0x8ac0048b530266)) (q (w 0x2ec05985c50c36 0x11c45164009805a 0x1334393851b07fa 0x188c17f8547027a) (w 0x19f4339865311e2 0xd5420288f716d2 0x1d14412898b0012 0x17d4079826508ea))) (q (q (w 0x8ac15483c3158e 0x2ec05985c50c36 0x3140f289730652 0xb6416d884312c6) (w 0xb3c09984c905aa 0xb43f2823d16be 0x2625288d302b2 0xd4c1d886d507e9)) (q (w 0x241e78a7306a2 0x2d4c2e2861b0456 0xb5416c8963018a 0x2cc05d82cf0992) (w 0x234c3f28133005a 0x260ac8b5f094a 0x170c3418605033d 0x19f4339816f0c7a)))))))))) (q (q (q (q (w 0xb6c1e183d511b6 0x67e12f80c3018a 0x4ca0f2c4ab07a5 0xf0c56387450b56) (w 0x564469802d047a 0x2d7c23a84a50b76 0x9ac6358ad6859f 0x1a0431e8631078e)) (q (w 0x8f40d4884d0d12 0x5bc5bb4353805a 0x8f457d88db0552 0x1e409e82fe8727) (w 0x18b446881e90c96 0x2fd40b685050456 0x17142ef861b0552 0xe4c18883130b7e))) (q (q (w 0xb456383530186 0x1f6431440798786 0x93c024862105e6 0x18f4318826b18d6) (w 0x281442684050d12 0xb5416c8079018a 0x234c11e87e5059e 0x166c0048159005a)) (q (w 0x2d7c23a84a50b76 0x2b1c2d5874483d3 0x2a42167c23d0786 0xaa4179862116b6) (w 0xc3c1a543538786 0x25cc194835315f6 0x1d43f286810d32 0xb6416a823d0786)))) (q (q (q (w 0x18040b8439391a6 0x93c12880010552 0xb641c988d10bfe 0x209427682cf05aa) (w 0x56400485bb03d2 0x234c11e8b5f08ea 0x4cc01681a9094a 0x9240de40098fca)) (q (w 0x904551854f0a96 0x186c2818a7682b3 0x1a6c2e685c506ae 0x19f415482a10c62) (w 0x5c655183d515f6 0x6f61ea8c8707a5 0x56437d86cd02e1 0x5c65f1874482b3))) (w 0x24099802d0172 0x173a0f4c8190896 0x116422b82db0df6 0x124c23d0786))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,28317776298909169624835092882556359134184931999748),(4,77682634256467102534393941),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,10920940892388331790341),(22,6235476935654773530676),(24,108314244677765),(26,108313439240333),(31,846840451219166216171825692679),(39,626472924070926566847153610921),(46,10537279623),(50,1657385142991847465),(52,959381083127947397),(59,13208440781555660283974),(60,1036061279702576483017052204242270421435858759667184467974),(76,673467491848248150193405566990),(83,1270046982634954773),(84,130869245464505973024653331),(85,1745101),(94,32156827292259456736546466441018700466509089751046),(99,2435213424755130548228),(100,6287759922768338584462920419164164),(102,824257697989820468),(107,15101255815),(119,1135030266031153308),(128,67103426624814250410000526),(130,11806195456741503901717),(136,36875853429412795251048468),(137,17181712591),(142,42041297915283468525894343825541890181),(146,14315123785353289572356),(149,67102983767830900373586054),(153,9297920179767735935061),(169,1153061707440685216),(170,7674633757517434462344),(171,123706400809110),(172,778600532259430527968095428473685581614555441187189309446),(173,1153045214430617760),(184,9445872512799558320156),(185,49187358577548517910310562427864137732),(187,16071280927896886090103477837132235023421031033423277234511922),(192,8707908163811694452869),(194,76473302878739515617616004),(195,1026924631305814181),(196,1026915284316102788),(197,1026919682362613892),(206,262460819745340580137078677510),(207,1416234810301726839448864548010525579949703188),(209,819750800968704134),(210,1035923583082487942),(211,1035927981732978822),(213,886398317425758372751909134373),(214,51510160965145066703652261021010149380),(222,462804624196584106184806590227570263031828),(229,307041168527758110209454997532),(233,3568541223110655515265626536878107266164121650),(235,138551150149807),(236,1396207702229049397),(237,101165607075976),(238,102266259734690),(239,13577299093589848334373),(241,61147003097275227364555517762478899266),(242,19887856751218137450925598265332196665541274809666216579465222),(244,5030456037479264298624635808423957),(249,810740302977540228),(250,9445872501801958703285),(251,15237573608719084118071),(252,1139536064815734941),(255,402911936814960922834865905627892243546116),(257,886396201694690895436865437737),(258,10847144917140509089798),(259,999920074294010003),(260,886454532439467932373360123940),(261,128452426897000134244352014),(265,136354542846121),(266,8191183131675536392342),(267,1117016417613070540),(268,38387453524886736060530736),(269,77380661294707545201705110),(271,1819512527466668073),(272,124833028297934009629335590),(275,10920940921525658525704),(276,3300654586388159899675400504979053442463055876),(283,8559156300310410178852242140219540681691479973491405367439603222001803270),(289,15237452002731642806327),(292,11602052036812857837147773500882048111835760214036),(298,1333121018595975206),(303,4685909891720541560854),(313,101717107875892),(317,123707407442056),(325,1720444882952626235),(326,1396149423549374502),(327,15053110685878018875453),(329,1134990128218931324),(330,126035017979635242799349786),(331,484579704875981214396874133141171615416356),(332,1711436585126035509),(333,76774980719648480066453646),(334,104466222637213),(346,11363433064927097757716),(350,12987079838376621506589),(351,851279847053607069),(352,1139514621721690274),(353,1139514621251829917),(360,123709353992388),(369,945882303675396962261567692846),(370,105015642783906),(372,15237474528977861886031),(373,1148519072331514006),(378,4612172453919945277469),(384,1400689310483333182),(388,224307217989731),(389,887298196832829572),(390,896305396087570564),(394,3099395315889445421062),(395,1459221259950268420),(396,14765695181),(398,112713230590085),(403,9408956494009484296396),(408,25994783133581884581265412),(409,1468229558850871302),(410,123709488226454),(413,15385134050509878386741),(414,1035945575865442438),(425,32154218092820564882562269572097073888353856110612),(427,15053020595190753755202),(429,923326993851793540),(431,932334193106534532),(433,986377388634980484),(434,80273342496875),(437,61147003087371706902721048117766389788),(440,5323619864590650686165618079013982494799261293283709978558470),(448,68916889132202542184530077),(449,1228945),(453,1400666216913584157),(454,911191879182738453830208127017),(455,13208337187768711651407),(456,2150190460839210870385628521054212),(461,1153061706366836926),(462,555392499129436203248796644688209918836798),(465,936862535101046920),(476,38387195238940657773371433),(483,38092271007425860452061776398172516583101268393990),(492,13208337187768711176199),(498,231992195037124029375667387051112259852764694972964919),(502,272378244514564324466885181462),(506,67798091974239577311694488451628417072),(508,126035018123768025208995866),(511,1153045214363123867),(544,14295867549),(545,37269707993555136736524844644218677446698164797490),(548,2287666511357552099350),(551,108202698242201285109932073),(557,74961702612130984232394773),(566,139102919516317),(569,628941247698974383220416757902),(590,38388006895682650913603639),(592,171550178179482116056094542594998797515999765748359099459201007638),(593,1153061707440685213),(597,2427728133004710766244780822457325768720096342323310796806),(600,107598382910851808959569961),(601,77380587575318783771377861),(602,1121524414615560360),(612,349852315060547473163641908410489179136053),(635,227056332455986),(636,1375078233097065871477786172104044220259822924041490676472162982223878),(637,115154243088435586265817129),(638,139654017171535),(646,11601851327384144534587937979094317013577408880660),(648,13429788191944442740780),(651,9408979025202096079020),(652,138554371571884),(659,38387232159450403762200638),(661,37269696843182537430638549939742310642599214899253),(665,15385147558008279416877),(666,936835043887792261),(667,14020088513050339352625),(668,37781219506949421613187094),(669,1531274456680013892),(694,314468205850073573737623715848),(702,53332622688273),(703,14905536733288342437946),(711,141304224456893),(718,1022660578643478133876143570994),(724,1117016417478754461),(735,1751936540138848260),(736,1878051627853299732),(737,1769950938648330244),(738,1787965337157812228),(739,69288037731723697135179020372218626054),(740,126033542186047456325828627),(741,1823994134176776196),(742,1842008532686258180),(744,15385147558008749203476),(745,4612100396326377136148),(746,102032783240356030456007596141237491833472199539573198794738778118),(747,1445714860993806384),(748,4686035998007800537158),(750,3350793),(752,3318029),(754,3481873),(755,1751958533056086060),(756,1769972931565568044),(758,2629943),(759,13134550210372281212969),(760,122406174453919455710953476),(761,3186971),(764,3318043),(765,6752265018737953939496),(766,3514653),(767,567607605341681827318476714830877574725638),(771,14093884489945752133694),(775,1337622421817655328),(776,3481897),(778,3547433),(779,13134550210374361784388),(780,14794766178158820032578),(781,1783483730447679532),(782,14942340130748496445506),(783,1819512527466643500),(784,1842030525603495980),(786,16913375373),(789,38386973855493776128655380),(792,3547445),(793,2548009),(795,3137847),(798,3547447),(799,1878068121400131634),(800,108202698242202934377373737),(803,756685010740740136),(809,3547457),(810,3252551),(812,262473514794756239832709087236),(813,168796671290066966781149634386960700325908),(814,3318085),(815,1603340298196131876),(817,3318087),(818,3318109),(820,1896082519909613618),(821,14610298737421724516418),(822,1945622115810689074),(824,11806186453391546572823),(826,2793793),(827,9408839379524223475862),(829,15385147574503101579341),(831,2810153),(833,1396185707164639270),(835,2109625640725028670359478737354774),(837,1026900988382969956),(838,954843394345042004),(839,32040223973969267557703684),(840,1134987379439861884),(841,1396163716931960851),(842,1143994578694602878),(845,11363649242107861958661),(847,3579082725449863135264),(848,76473118411300978417803400),(850,981902380337037398),(851,819735405523927094),(853,30528513261087326856183813),(854,3449189),(855,3481957),(856,257522057164280582913217036324),(858,2941225),(860,3449191),(861,3481959),(866,307042076661112988414421516332),(867,1035908187637710950),(868,8295755617474168080316729261178886),(871,33249445004553216239992870),(872,3481969),(873,1008886589873487968),(874,1661881595122647120),(876,1860053722890649650),(877,810728206269186100),(878,4612176960270029594628),(879,881506399244266231986032812052),(880,126034354072493372836585513),(881,138548934582325),(882,1153061709319774365),(883,51177427936563469212387987541813526534),(884,1026921882258309257),(885,136354073264332),(886,4612068853535994019869),(887,136351724003460),(889,9371909852130196578344),(890,563005482785480745),(895,3137893),(896,28412966877252667945926678),(903,7748752081750438496603893685411872),(904,38388006882169101574660118),(908,1441205211233591313),(909,1153060608130384076),(918,1391662868097286164),(929,13245334270802591015013),(933,1153060607928795293),(935,1945624866401779772),(936,125906430894249),(937,127556503273543),(939,267426484283635801780595769380),(940,1035926878865449012),(941,14130701413602044952646),(942,1337602078235050020),(943,98966516506685),(944,1616862093402497118),(945,38386863152510234679238678),(946,14295900365),(949,123707407269911),(951,1720444882952609847),(952,15053034108739421585474),(954,15369412777),(955,2213848007116409045024),(956,16711590052),(961,136351724150880),(968,4612235513111425548336),(974,15975348768584749056008),(981,11363649245956354228265),(985,136900540342422),(986,15384967400829514850324),(993,210560637960240),(998,2150190453584585897409895756611588),(1000,13208440770560342286377),(1002,1720444883154198590),(1004,15053020599039849799746),(1005,38387453493361538668937248),(1006,13208364209366676987945),(1007,257522661221316971963724513287),(1008,3579091739246187642912),(1009,1612358492500041798),(1011,136349240836228),(1013,202317321011248),(1015,4612235510914549547037),(1021,4686036001304925888565),(1028,269902968825080357342314709038),(1035,15237582618668392964137),(1041,4686036001304657494064),(1046,12282208403),(1051,17614319630945720442027993338986151940),(1053,107598235323386772274356229),(1055,210015244632123),(1059,12618036870511105556559),(1060,68010157747885589478375558),(1061,1720444885033271358),(1062,1540282755446382614),(1063,1878069770868924493),(1064,115465033918152339079282710),(1065,16644177969),(1066,3416421),(1067,1607845547359404080),(1068,3383639),(1069,3383607),(1070,3416445),(1071,37782916796576829731733536),(1072,3456788386828252150479121295447848218536230916),(1073,1720444884832018494),(1074,1044961021927227590),(1075,38387896242240905932324934),(1076,1013432525396541492),(1077,15101255864),(1078,12544348973408069525524),(1079,3383679),(1080,3137917),(1081,846764701413171340),(1082,116558367064148),(1083,1745029),(1084,3121521),(1085,123707407384712),(1086,13208364209916567396422),(1087,140754199969961),(1088,17181909161),(1089,810716109090488360),(1090,208915598884909),(1091,1914090322020401200),(1092,841875999259555773766445973557),(1093,1657439573716615272),(1094,38388006954232195318513696),(1095,38387896242242555669512224),(1096,12416622632),(1097,3121461),(1098,2941271),(1099,3416405),(1100,4685909891720541347860),(1101,29319919527919614859722784),(1102,3514721),(1103,126044093966893233981726768),(1104,1445708813008764960),(1105,9335083926778918805666),(1106,2629941),(1107,140204377366732),(1108,2576140874392338474293128824471596),(1109,12415565864),(1110,123707407655081),(1111,1720444884831944759),(1112,140754199945385),(1113,130307430326444),(1114,193520556818449),(1115,999885439275024526),(1116,1860020734655873062),(1117,16711139414),(1118,1720444884026613847),(1119,33249445004553216240173104),(1120,1855536379099480096),(1121,262470492037476332793191841836),(1122,959367887847751827),(1123,172881056776401581562080888890769572864021),(1124,1153060607526084765),(1125,14020097521897922011165),(1126,16980287645),(1127,8560316187477793636484),(1128,3416373),(1129,12416524342),(1130,126472324182443418669430624081791036732834926425464854),(1131,1535756613347213332),(1132,25692699239112873404039188),(1133,25692699239113973116993556),(1134,267426484283635825972804730948),(1135,257522057164249056065618214932),(1136,139100570427549),(1137,3137857),(1138,1396163717401862163),(1139,3514709),(1140,1044936279962443912),(1141,1153060605445120093),(1142,123705595445384),(1143,123709488152726),(1144,3383655),(1145,17613609726801645310645872814238875652),(1146,136354743525417),(1148,9445872500154033242269),(1149,140754602959056),(1150,1013431976714674336),(1151,38388006954236044078727216),(1152,10134519894),(1153,4685743240939793858592),(1154,37782916823603376103587876),(1155,1391681012522254396),(1156,3726512548006781517844),(1157,136901412306998),(1158,1445688469291941908),(1159,1062977070777794597),(1160,175925887311904),(1161,101165808402577),(1162,486445940870971409),(1163,38388007008281438160666684),(1164,3121463),(1165,1121512867863625780),(1166,136901613240372),(1167,1720497661725851703),(1168,1396185707164614694),(1169,3121473),(1170,563017030140674077),(1171,3726512548007385571366),(1172,11843278096073809510408),(1173,10067443745),(1174,8744783632612264771741),(1175,89767428043307229095829545),(1176,2213848007116409012244),(1177,10921215642752396894246),(1178,3449175),(1179,10738647175),(1180,1657384043480219689),(1181,38387896201690914952200230),(1182,126035018155287723565793317),(1183,562996686222671901),(1184,1135034664815788228),(1185,1724948484660625468),(1186,3449129),(1187,37783433305411993916112928),(1188,1387141674270367780),(1189,15101001864),(1190,940942028867007175288410308644),(1191,12618144956902162448454),(1192,16980287693),(1193,1139538264443166916),(1194,886458763938104537795170590758),(1195,1396149973036736550),(1196,100065692647478),(1197,107598235332395619655786537),(1198,38387896215219308503482400),(1199,4685909891720541544477),(1200,3514711),(1202,272378244514577812723161440294),(1203,10920927384338698674214),(1204,12544222866021097578525),(1205,3579091739246321958944),(1206,1535780805556273184),(1207,1387177408264028180),(1208,1026920778988101686),(1209,1540282755446382662),(1210,2287666510258040504352),(1211,2287666510258040471572),(1212,38386973855493775927328800),(1213,1544764912113598486),(1214,1441205211233746973),(1215,1711436586065240109),(1217,6936816843473529828917215964094485),(1218,1711436586065633372),(1219,3121493),(1220,314470019239010186554421731369),(1221,636377653901392594624700457111),(1222,940942028867007175288410374204),(1223,1445724207111176252),(1224,15385147560759206117436),(1225,3023201),(1226,32644834489262066062721056),(1227,9482747975546707083364),(1228,140202498285725),(1229,12349513901),(1230,1139538264442904740),(1231,1720444882952634419),(1232,15237582613717973393446),(1233,17614299425298978950484433854215503879),(1234,187470759460896),(1235,12987079838376353505309),(1236,26297162157928486757777430),(1237,12618144956902162473030),(1238,6715317457704702353462),(1239,1396146124611698710),(1240,1744989),(1241,4686035995257209282592),(1242,1711436586065690677),(1243,15385147554160458506269),(1244,10537320595),(1245,15790975927630359339028),(1246,1445708812874547232),(1247,14429692040),(1248,101167351988360),(1249,127558718095493),(1250,12349341829),(1251,1400675013006532646),(1252,42041865961419789391829273622927024149),(1253,1134986279256465449),(1254,140754200363177),(1255,12349259921),(1256,12349317270),(1257,12349415584),(1258,16711491744),(1259,1441184868859117585),(1260,38091568498561244912161653757231522440353801207814),(1261,9408956491259564359837),(1262,1724939137671036976),(1263,38388006945228844958466096),(1264,38387896264764402096791593),(1265,1720444885033271351),(1266,14093884498192760496183),(1267,1873552973880434726),(1268,14765695045),(1269,1715922041267961924),(1270,8117414157133615906949),(1271,314473646274736963223181312038),(1272,16711491741),(1273,1121519463859748892),(1274,314470321470415540720478142508),(1275,1396183508611162150),(1276,11437229051169969717255),(1277,13208364209916567248966),(1278,68725651120160),(1279,1720444884832018526),(1280,62870525954606528277364872),(1281,8117414164280642871441),(1282,3468402264857574031380),(1283,257522661627167870579594543126),(1284,21104029996760417319555382555177254953),(1285,108211478896886720403791879),(1286,3984965138267136032816),(1287,101167217770629),(1288,1153045214430601376),(1289,1153060607928934560),(1290,5030587293581578030167341638328470),(1291,1035944471051493460),(1292,38388006945228844220153904),(1293,2619734925730520383492),(1294,14020088513048594579485),(1295,1135011021691650204),(1296,125906363785349),(1297,1445725306757038142),(1298,13208364209916567396390),(1299,7748766889280406320438367570681950),(1300,13577375654783514107952),(1301,1711437685778513980),(1302,1071978770998018193),(1303,1720444885033345118),(1304,314470019275912684102266372134),(1305,16980386005),(1306,1044948926359699592),(1307,175928370511889),(1308,14295310469),(1309,12349530272),(1310,1720444885033402430),(1312,1585320401323008032),(1313,7674777876553801015432),(1314,1711437685778587708),(1315,6936696433976968077452),(1316,208915598762076),(1317,1711436584052031547),(1318,9150630004536279687270),(1319,138554371571901),(1320,1153045214564941981),(1321,1135030813504905340),(1322,126035128849273411609469005),(1323,28318010462180764937567132728979741805710078427140),(1324,940942028867007175288410570820),(1325,13134568226422474448964),(1326,210015244607582),(1327,9408654724793481052317),(1328,123314344747336099095494722),(1329,108312969494662),(1330,1026940575633997924),(1331,118207567093831),(1332,77380587534779238151618717),(1333,1720444884026376251),(1334,31434358922440823179313160),(1335,4685968442362444513312),(1336,1139547059999326365),(1340,38388006895683750760775712),(1341,2941239),(1342,633901773379451379886420426772),(1343,29318738792165015527071764),(1344,1148557009912430780),(1345,12987070831177568526368),(1346,1585335794821480477),(1347,2287666511357552230422),(1348,13614134027244725207072),(1349,1711436585126035547),(1350,15237433991081509568534),(1351,127557309087877),(1353,15532901661179784798246),(1354,29319919527918515347783700),(1355,1616826354777767958),(1356,15385021453372368724036),(1357,14647034586384019038212),(1358,1720444885033402462),(1360,1468220762757849127),(1362,1396172513025081391),(1363,11437445226701466550279),(1364,1153045214564835488),(1365,140752589545632),(1367,1724947384947744828),(1368,12349341841),(1369,6789226070226436947984),(1370,92369111253032),(1371,101166345355304),(1372,1544804498559189054),(1373,1914090321751965744),(1374,1153045214564450397),(1375,29319919527919614859411478),(1376,38388006895683748747452445),(1377,101165808361605),(1378,13577290084191100600337),(1379,3579051201351647666205),(1380,756687760258048040),(1381,16644497534),(1382,12349218951),(1383,1720444883556876350),(1384,33249297399069380650074144),(1385,12349341831),(1386,309514329740872988338164072470),(1388,37782326446705681365180436),(1389,1026921882258309252),(1390,945884722154261535866699104262),(1391,562167573797991605099480959979389916266540),(1392,1544804498089427006),(1393,12654961887705280823366),(1394,15369732309),(1395,1616862093402554430),(1396,1603340847884836900),(1397,267918644895784199447479418080907264428498130846236676),(1398,1387141674270367764),(1399,15101001878),(1400,68726255165481),(1401,1878051627853299780),(1402,1116979029653635204),(1403,1396185707164614678),(1404,1396185707164639254),(1405,25692699239116721896177684),(1406,12655038445049581330454),(1407,140752589668572),(1408,572025876649533493),(1409,9445881505701805949078),(1410,1950128461331185702),(1412,14765695109),(1413,123709958094993),(1414,1013431976714305681),(1415,1013431976714305617),(1416,1013431976714690720),(1417,10738647173),(1418,1116992775226917014),(1419,123707407442070),(1420,1876181),(1421,77379554490082365961142422),(1422,11363577188362316300317),(1423,12349415574),(1424,1616862088905768998),(1425,15101001911),(1426,1657439569086054448),(1428,108314244595845),(1429,67),(1430,139104932503709),(1431,1720444884026638391),(1432,1153060608130425052),(1433,981897982156013608),(1434,1139534415682822298),(1435,1013430876397756576),(1436,1139534415481462938),(1437,1441221703773904944),(1438,101166412464278),(1439,123155436830816),(1440,215421516141055859897210675204),(1441,981901280825409620),(1442,1026903737162039396),(1443,421967749342159458715783104809592705564676),(1444,103367843513969610435764303),(1445,1139540463197847709),(1446,138548599619708),(1447,8707908163810620702888),(1448,38388006954232195318456352),(1449,15089819494550180372486),(1450,123709689569415),(1451,140754200363189),(1452,13134568224772870971428),(1453,29319808824936074953621524),(1456,12282306720),(1457,4685743240939995267094),(1458,101167352062112),(1459,1585320400853245984),(1460,30830486412040401280090116),(1461,2576128491667288936085707345477676),(1462,209461126332464),(1463,1153060607593382061),(1464,1585320401457225760),(1465,16710942774),(1466,252559716987521837668862312452),(1467,262463237744553761983627837444),(1468,4685936921015491215398),(1469,2435051291319650533380),(1470,71946493676245762537683182017566621702),(1471,16711139382),(1472,14093884489946423287870),(1473,139654687866982),(1474,16711139430),(1475,1540340480276619349),(1476,63639366426696328461942222926344003650),(1477,122113314174699270299787296),(1478,13208364209916566986790),(1479,1072180899670766655730818007062),(1480,19949194611138482535448580),(1481,119687567288493311217205314),(1482,1387155418031472669),(1483,1819524075560099884),(1484,262474119257666047147430658054),(1485,11437445230550093045801),(1486,1720444885033345086),(1487,4686036001307274756144),(1488,309517956961044677848063229998),(1489,140754200338616),(1490,15100993717),(1491,419245490346004150271289601012829079904276),(1492,12617996332616565317651),(1493,462799306899207946952516221462738133770261),(1494,2150158270771006118244577152786476),(1495,130869725246509817381969958),(1496,169878707732528),(1497,12349218952),(1498,97318457409577),(1499,1711436585126027349),(1500,14899929286),(1501,9335047896876683018268),(1502,5131994385304842168997380323680392),(1503,1441221703773937712),(1504,2251609940426824538008949281472556),(1505,945894393560854487196821405758),(1506,15385147574503235821645),(1507,6247244621162532862840330308976646),(1508,13208422760010325221414),(1509,115465624213968196417077286),(1510,119989097627488584571437060),(1511,792375319181330021054232731685),(1514,1715941285405974583),(1515,119989023840511190087385094),(1516,17614319690372888063741565640026431525),(1517,123615875086332472095555588),(1518,115465033918169381509677135),(1519,3023169),(1521,1153060607929073821),(1522,1711436585125773371),(1523,3689691126247949647876),(1524,6896266878942124250284575321800708),(1525,30225949706249592599814150),(1526,402911936794673563889425295793762731180036),(1527,208915598762037),(1528,1387137824704405524),(1531,14093884481147914051617),(1532,1134987379641188476),(1533,139100503318685),(1534,208915598770235),(1535,144296839210555928168030771995941166981159),(1536,981897982156111924),(1537,1387137825308483604),(1538,3136189716049103593478),(1539,8276168942867201469388755357417534),(1540,243207025469734916),(1541,319785261900906500),(1542,1720444882952634415),(1543,13429788191944442880044),(1544,119688268305299409180672066),(1545,243207025671061508),(1546,2535563671855448907461402672087084),(1547,1139532208941039644),(1548,3300654586388159867485936836937208447998410756),(1549,32040223973969267557703701),(1550,556753465871342752221904209435695251767302),(1551,465527215438950560121555613528082893783062),(1552,14905446627756328017964),(1553,981897982156128310),(1554,68010121075104613951520822),(1555,1135026966690889852),(1556,1135030815786934396),(1557,1035947774888738918),(1558,9445872506752445677777),(1559,12349341719),(1561,1914090322020597808),(1562,17614319690375003757757909580850020358),(1563,13134568226422474448932),(1564,1148522920823586978),(1565,7231862353554427674757),(1566,114859316620739711664037924),(1568,92369043390480),(1570,1819512527668027438),(1571,756690507694317608),(1572,123707407540381),(1573,1153061708313116847),(1575,8523328114940160647304),(1576,10805313564),(1577,10804756496),(1578,2150158270771006118243477641142318),(1579,101166412439702),(1580,101167352062109),(1581,92369781587996),(1583,101166412439575),(1584,8191345249716242981011),(1585,126035128804232467466305562),(1586,15100878871),(1587,1932095923027591238),(1588,56494218272293881969218881507607855110),(1589,1387164214124494893),(1590,13577272069241694453807),(1591,126034354081518715711144013),(1592,34894767857393082219737992989214444870743651532828),(1593,1661896990164557884),(1594,61148727136755672392880617003284004930),(1595,15100993705),(1596,55616823377362582233325589),(1597,8560325195776425787526),(1599,1044949476047913029),(1600,139648111247486),(1601,76170886956403917052772485),(1602,1589831148581290032),(1604,9187307307807158878344),(1605,12655038448898946088998),(1606,1139547610023428253),(1607,101166412382241),(1608,136901278089268),(1609,115461603062463553644249140),(1610,1139538264442904745),(1611,16644235396),(1612,569520123673129509918369030164),(1613,9482765992151152566436),(1614,9335065932723052249140),(1615,1819512527466668078),(1616,37726193094674034116331834788630563544042649567236),(1617,1135034664815665316),(1618,9298280535363260162217),(1619,13208337187768711438383),(1620,1139547610023395497),(1621,810730955048255540),(1622,1013431426018943123),(1623,16711950505),(1625,136901278285876),(1627,12544168821172140580869),(1628,175926021578784),(1633,1121496374115221532),(1634,465557787601701690339386409656414518788100),(1635,574473698252265855907775185030),(1636,141304157642976),(1638,17114792038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3e4738abd07a5 0x1d145ca862f028e 0x1e0c3e2823d17c6 0x4cc01683c303d2) (w 0x7a640c844b0012 0xe4e21484390dd5 0x125455584290dd5 0x26a21fec1471426)) (q (w 0x3334252c19b065e 0xf0c5308b530a17 0x15843e2823d0fca 0xb5416c8b768aa7) (w 0x31ac6628a0b0b57 0x18c442c88f104d2 0xf4433e86730c7a 0x1f1411e87e50aa6))) (q (q (w 0x2ec05983c30ac2 0x142c2e24553805a 0x2ec2a983111726 0x8f422887e50166) (w 0x114c42185610f8a 0xfaa2a9c3c3005a 0x19cc31e885907ca 0xf0c1ea8afb0cfa)) (q (w 0x210c2b087c5047a 0x19b21f2c02d08a6 0x17142bf80f50152 0x126c46a84a505aa) (w 0x8f409985810786 0x18642fb8ccd005a 0xc441898b930c3a 0xf0c563855307ca)))) (q (q (q (w 0x1f1422684510fca 0xb422988430ac2 0x1b243f2852a8153 0x1f1405480c50186) (w 0x114422688430ac2 0xb41e181e908a6 0x234c45640a98fca 0x1a2431e8af90f8a)) (q (w 0x7a60168843109a 0xf9640c80a90ac2 0x5c22a9ca131031 0x1a243188b9508d6) (w 0xf943e2823d109a 0x24099802d03d2 0x116a0b8c8190152 0xb440c81710182))) (q (q (w 0x2aac23086ea83d3 0x51c2a98be307cb 0x301c4b9445b9032 0xc4c42c886f0b9a) (w 0x2e5457d86270622 0x30c22d87450556 0x1f1411e82db018a 0xb41e1884318ee)) (q (w 0x2a400487e50266 0x5c60f481711032 0xb3c317445b8ac2 0x11ac3728745172a) (w 0x116c3e2823d028e 0x4cc01683c302e2 0x5c60f488190012 0x257c0f4c13f0e89))))) (q (q (q (q (w 0x234c5b282cf9086 0x1a2431e8af90f8a 0x116e0168843109a 0x2d8401680b903d1) (w 0x15fe1198ac483d3 0x100c368859109fe 0x1c9c4268a050d0a 0x4cc0048b610296)) (q (w 0x4ec4b641e983d2 0x7a43a28969082a 0x172a0f4c02d0786 0xf0c05980bb0a16) (w 0x24f2285c23d0fca 0x93c12883d5051e 0x187c310850b140a 0xb64318889718d6))) (q (q (w 0x1c04344868105aa 0x7a43e2823d109a 0xb41e1845b0b36 0x5c405481330b02) (w 0x110c637870283d3 0x295a147c3c3159e 0x10141e787d9073a 0xb6c05d80b30352)) (q (w 0x2ef2221c02d16a6 0xfcc375445b888a 0xc3c1888c4f09f2 0x8dc341450b8fca) (w 0x142c1e8839d0956 0xa3c417844308b6 0x18242be872700de 0x2d4c2e585c50cce)))) (q (q (q (w 0x234c11e82db018a 0x2cc05d82cf167a 0x1f9409981a90786 0x257c3a280c10ee6) (w 0x143211bc02d1086 0x18dc52b439d85b6 0x29843ec85230c0e 0xb6c01681a9080a)) (q (w 0x12ac27c450b8b9a 0x1984286850b07a6 0x17142e185cd0c12 0x30c18883130b96) (w 0x234c0cf82db018a 0x1f9401681a90786 0x1d1462b82371086 0x304016884312be))) (q (q (w 0x11f435d838e846f 0x328442386970d0a 0x2b8c423438f86ae 0x101453083910a3e) (w 0x12aa27cc3c30822 0x18f46508b4704ca 0x19f433985050a06 0x8f41e183d111ba)) (q (w 0x126c27c86670b8a 0x2cc05d80c516a6 0x23c1db8a0084cb 0x116c45386eb0436) (w 0xb54610421b8ee6 0x24542be850508b7 0xe3c1f9821b0e4e 0x126c27c82650622)))))) (q (q (q (q (q (w 0x30400481330786 0x2cc2e580b90e8a 0x1f940628b530176 0x8dc03a8ccd005a) (w 0x4fc0608b3d11a6 0x86e01680b90e8a 0x12aa132c5610f89 0x2a943ec807905aa)) (q (w 0x18d434c83d308fa 0x8f424d83c709f2 0x170c33085cd0b8a 0x33341e1802d0d56) (w 0x1f9413280c50186 0x7a410d82370b36 0x196a03cc0a902e2 0x2062054c45705b6))) (q (q (w 0x154c1f2417187fa 0x5c640c814702e2 0x276a0f4c1330012 0xb0c17685ad0a62) (w 0x1dcc2c885950a26 0x5f427689c28437 0xc8c51a834a846f 0x1bac64b806b09da)) (q (w 0x209410d84450862 0x1f14563874500f2 0x4cc22988430ac2 0xb40f4844b0012) (w 0x14542c9438f8786 0x2c0c33b82c303ba 0x1d1409f838f078f 0x210c2b087c5158e)))) (q (q (q (w 0xb41e1844b08a6 0x209400487730266 0x1f121c7c1e900f2 0x2cf21f2c8d318b2) (w 0xf943a242cf859e 0x2b2c0f4802d12be 0x110c23e43e58f8a 0x1a8c38583ad159e)) (q (w 0xa7c1618b7d02aa 0x1dcc3f281330352 0x2b1c3a2813f00f2 0x30c062823d0786) (w 0x15f4393806f04be 0xb6c01681e9071e 0x4cc004859507ca 0x1e441287e50baa))) (q (q (w 0xb6c11e83c3071e 0xb412f80c3018a 0xfe21f9c3e503d2 0x2b3c1b887030af2) (w 0xa24417830f01e6 0xe7c0ee84d50692 0xa6c03f81b9074a 0xedc0aa809f0142)) (q (w 0x2ec2e285f509da 0x4fc13087e50352 0x3140618c570b36 0xe24201825f0182) (w 0x15f4393808f00de 0xe3c3b98079104a 0x111421886eb05b6 0x2b1c3a2813307e6))))) (q (q (q (q (w 0x7a41f2802d0786 0x11f41d88ade82ab 0x21bc34c82a90faa 0x19f4339889716fa) (w 0xfcc201815507a6 0x97c16d80c50186 0xe3c03c87e50352 0xb40f483e5047a)) (q (w 0x144c45341558786 0x325a0dcc21b0b22 0xa261e3821b846e 0x210c0dc8445114e) (w 0x2b1c3a2813f02aa 0x4cc01683c307ca 0x1e441280090ee6 0x31a4129400983d2))) (q (q (w 0x1e646888970f6a 0x16420aac2ff0c96 0x156c00441b98a26 0xb405c89f283d3) (w 0xdc600481330b6a 0x1eca124c2490151 0x16bc40e82490182 0x1f4c0f487bb06e2)) (q (w 0x4cc2c080090b6a 0x323c4bb438f805a 0xe3c1e3c73b0556 0xa141b882490182) (w 0xb6c016823d0fa6 0x20742c081e90f76 0x2409985b50b5e 0xb41428c7886e3)))) (q (q (q (w 0x317c3b1438f8012 0x16bc40e82db050a 0xa141c783c70b6a 0x8f416d87630182) (w 0x20741b881e90f76 0x242d785b5005a 0x156c3e443718266 0xdc422985af071f)) (q (w 0x1d221e3c1330012 0xf1c1f2cac713e2 0xdc422983c3005a 0xf1e00481330b5e) (w 0x2e400481e91985 0x4744ac43f3805a 0x314c59e806f0eaa 0x156c3998717050a))) (q (q (w 0x100c0998009116a 0x1a5c1b88a05082a 0xfcc1e3884d10b2 0x8cc64288b4823b) (w 0x1ecc39943f38766 0x24016895f03d2 0xe3c08e80c106e2 0x47600481330b5e)) (q (w 0x2134344863d15f1 0x7a6016811d078e 0xa142be8c531679 0x3041e3800907f3) (w 0xb41b8895f03d2 0x70a0f4c11d05b6 0x19f40b0863d03b2 0xf920ecc3d511b6))))))) (q (q (q (q (q (q (w 0xb41e1811d03d2 0xdc400481330b5e 0x4ce2ad87be823b 0x47608e88810011) (w 0xd5a0f4c5cd0611 0xc443308a6103ca 0x67c2e185cd0b8a 0xb6c22983c30d56)) (q (w 0x79612f80c3018a 0x1d221b8cb89180d 0x264c24143c78172 0x15543a443e58a7a) (w 0x110e478820887fb 0x5a449782510c4e 0x59c43044ab847a 0x142e4bd83e889f3))) (q (q (w 0x13e2252c0c50949 0x19f4339863d0486 0x143646b83d28487 0x9440b381e90485) (w 0x8f433e8631049e 0x90e2ab873e83d3 0x14c631e82db1735 0x18bc0d688e7196d)) (q (w 0x13e412881b10366 0x18d43068b9b05be 0x65411e8b2b0b8e 0xea414d41ad8956) (w 0xe4214dc52f074a 0x1a04637863f0af2 0x126c1e1884d07da 0xfa40608a26874b)))) (q (q (q (w 0xea642c88f110de 0x152c120839110cd 0x14be2bd8bfe87db 0x110a29ec4e90f79) (w 0x12b435986a90c2a 0x13fc221c49b02d2 0x170e42d82208b27 0x173e4a788bd0721)) (q (w 0x1e9c1e988170ce5 0x7d43d2877d0f32 0x1654201855b0aae 0x173c061884c8bab) (w 0x20ec28e83c308a6 0x215463789610e0e 0x1f4435b86bd0d76 0x237a2e7c49b0786))) (q (q (w 0x10a461245df8a9e 0x17d624a84971556 0x308a2fbc4291665 0x1abc36f460188c2) (w 0x181633e86790c62 0x3d215ac2b50dcd 0x18c412940f58be6 0x289411f87cc8be7)) (q (w 0x181447886d90a0a 0x195a303c49b0ce6 0xffc59a40f581ea 0x129c1ea43ff88c2) (w 0x2ec396869a8c33 0x24604881dc8c47 0x12dc019858b0241 0x64c28540338976))))) (q (q (q (q (w 0x177c311458b818a 0xdc22efc0bb0626 0x2d4c5b4835106aa 0xc8c01943558176) (w 0x12dc0c284ba8067 0xdc64898726830b 0x12ea314c0630fcd 0x23a231fc3230306)) (q (w 0xca4467465780ea 0x184435d82088cb7 0x1d4a330c1690c72 0xe841a3466d8646) (w 0x23c44378bca8743 0x189c42d86928cdf 0x8f4252824f035a 0x1b7a364c3c3032a))) (q (q (w 0x225c42a83d311d6 0x2e3c33946d991a2 0x2c6a36fc3d30cfa 0xc6c4a946e588d2) (w 0x1cb6603894e8df7 0x31ac0c7828b0c3d 0x18c43848683049a 0x253c34489610c7a)) (q (w 0x188c2e5850d06aa 0x114c2c582db02d2 0x97c06183c3047a 0x3ec04286ea8517) (w 0x216538811f0242 0x189c42c886f0e59 0xf0c35582510b9a 0xb6c3b180c3047a)))) (q (q (q (w 0x1b4314435588a6 0xa7614e81dc8c47 0x18a616d86611735 0x14415828b0f7d) (w 0x204c646873e8517 0x1d4e26d8c368e5b 0x29f431684ff0d5e 0x267a3c1c16904a6)) (q (w 0x22544a7481791c6 0xf66609804707b2 0xc4431384051941 0x1aac46d82510a1a) (w 0x1a430c23d0786 0x2e6c552869305aa 0x19f40b181670c7a 0x8f41e183d30a1a))) (q (q (w 0x10c42cb4895832a 0x2aac50985f6915b 0x168416b89f48bef 0xb9c61c45a58b4a) (w 0x146c0c684d485cf 0x267c2d383291242 0x18f442c886f129e 0xb6c229867d0ce6)) (q (w 0x1f24104883291ab 0x27b40f948d782d2 0x2fdc54a41f38242 0xf4c339886f08a6) (w 0x1045bd48db8786 0x4f430a8255036e 0x2cac1f389790d12 0x137c117845302d2)))))) (q (q (q (q (q (w 0x259c33f83e891bb 0x23745b48049008e 0x23a62298b2b045e 0x20cc3f6883d17d9) (w 0x2a0427f8b5891d7 0x1434150854f11d6 0x1abc30a816904a6 0x19f43188c030cf2)) (q (w 0x137c2ef48eb87a6 0x5a4286824111d6 0x23de2aa882891d7 0x1432497c3c311d6) (w 0x19f4318825311b6 0x14ba49ec3c307a6 0xec44ff866f117a 0x5a440f84dd0a3a))) (q (q (w 0xc1452e847d127a 0x21bc497862b08a6 0x300c44b86990ce6 0xf0c1e9867d0c62) (w 0x152c12086068a5f 0x23ac2ef850d0a3a 0x205440984dd02d2 0xf4c29788110fa6)) (q (w 0xcbc373452f8786 0xb0c26e84cf03fa 0x1da43eb881f0f9a 0x153c120823f1042) (w 0x94c127816702d2 0x23c4601852f053e 0xf4c33e86730c62 0x291c072452f8786)))) (q (q (q (w 0x1c94038814b013a 0x7bc0fd84ff122a 0x20cc26f85171502 0x145e068838283f7) (w 0x185435d872b11ae 0x226c3448685027a 0x1ad4267460787ce 0x2e4c2e2819712ce)) (q (w 0x8bc24d84db0c0e 0x14145a34607907a 0x19840ca84430d6b 0xcbc2ad87c9047a) (w 0x2cc05d883d0c0e 0x126c35883111656 0x181e1e184db02d2 0x1acc0cb8b7b0f39))) (q (q (w 0x13fc3a98757122a 0x126c11786071502 0x2cc05d81fb09b6 0x1eea0fdc1691656) (w 0x156c54085938b26 0x7ec409881d09ba 0xa2e2ad828a83f7 0x2dec426867f036d)) (q (w 0x23741f9832f07b2 0x126c314822f0a3a 0xf0c229828b09b6 0x5a459580b30176) (w 0xf662ad87ba8517 0xa2c33fc8130c52 0x2b3a0fdc1fb0517 0xb6c298c5310e16))))) (q (q (q (q (w 0x1ef42aa882908a6 0x7ec408881f0ab6 0x1ac62aa883283f7 0x181e35885550c0d) (w 0x181c3a9c5551039 0x23dc20185570a5e 0x226e1db809e8f3b 0xfcc391809300e2)) (q (w 0xb0c26e851d08a6 0x1da44088a65103e 0x45c08c879d0516 0x11142ab852f03f6) (w 0x24e208bc4030862 0x13fc26f890908f6 0xa7c2f941198b22 0x5a41e988eb0cfa))) (q (q (w 0x18b4368811903f7 0x204a08cc16904a6 0x165414f81190f06 0x10c647b81198786) (w 0x2022297c6cd0a7d 0xb7449c85430a46 0x242417b847b05ae 0x101452e822f09be)) (q (w 0x1b44313886f08a6 0x2cac468864b0c5a 0x94c31788e707a6 0x31c22f9c3c302d2) (w 0x8bc26f87e306d6 0xc442f988151026 0x239c59583d307aa 0x18bc478886f0da2)))) (q (q (q (w 0xa7c12986270c5a 0x16041e181690b2a 0x11c31886e686d7 0x18ac502867d02c6) (w 0x114c1e183d3127a 0xac5a486588be7 0x18543da8859036e 0x1b5c36686cb00a6)) (q (w 0xe141bd853f013e 0x20842c8871b09fe 0xfcc391822f0fae 0x101422984dd0a3a) (w 0x7f404685f30822 0x5042ca829f0586 0x137428e83f30e46 0x1f5c408881f08a6))) (q (q (w 0x10c41b588210ed2 0xae08b81030aae 0xebc29186d50a85 0x114c26f822f11d2) (w 0x6dc09e8b7a8863 0x183434082ff007e 0x181c1e786e10c96 0x5a459580b30786)) (q (w 0x2ec26f822f053e 0x156c2c985908c0f 0x165426f86071026 0x23dc08b802b0aae) (w 0x6dc45a8b7a8b27 0x18343408699007e 0x114c2ca829f0dc2 0x2cac05980bb0786)))))))) (q (q (q (q (q (q (q (w 0x19fc26f822f02d2 0xe0a145c28b079e 0x1c8c12f86078182 0x14742ad83f30f7a) (w 0x204440f845309ba 0xac2ab85930516 0x13fc302402b822e 0xaac3a484df1502)) (q (w 0x18c40b48253053e 0x4ec17f41178cfa 0x204439e822f0556 0x45e33e8653022e) (w 0xa2e40889690e79 0x19f439d863117e1 0x164e1e183d3127a 0xf4c14584030231))) (q (q (w 0x19fa08cc3c3022e 0x164c201836b082a 0x1cf2145c11902d2 0x464145881112be) (w 0x1ad208cc02b0aae 0x19840ca8443094a 0x156c39f8733047a 0x1cf43a084df0aae)) (q (w 0x2e405d8b2b0517 0xae1e1802b0232 0x1e0a08cc1430931 0x13fc297436b853e) (w 0x14be26f85990db2 0x8bc1e1851d06d6 0x164e21e8b3086d7 0x1e0c5c245998056)))) (q (q (q (w 0x7ec2018595053e 0x7ee47b85570786 0x17bc15587cd0e7d 0x13cc282825504a6) (w 0x8fc30a86310d5e 0x19f433c86050482 0x5a41e9850d0bbe 0xefc39245df89be)) (q (w 0x242409a81370932 0x100c1b5873f0556 0x1ef21b5c3c30bbe 0xaac36485df8ab6) (w 0x208440f873d09ba 0x16640fd855706d6 0x215c574402b8056 0x2cac2cc828a83f7))) (q (q (w 0xf0c01580b90176 0xa2e2aa87968057 0xa2c2ad839d0efd 0x1e3c2ab878d09b2) (w 0x2cca1b5c78b0f02 0x2f8c509815b08c2 0x5621cec43d0286 0x189c2bc885b11ca)) (q (w 0x12945ca81110a4e 0x156c3bf823d05b6 0x1cbc15585550f2e 0x1e3424d84d9073a) (w 0xf0c1b587890aae 0x1e2c3c0878f0b02 0x1bcc16d828e8223 0x1e3c1f185550f2e))))) (q (q (q (q (w 0x13643bf823d0f02 0x164c3c441598f16 0x8f42528b5302b2 0x156c2ab877f0f1a) (w 0x1e0408880b90e5e 0x28ea015c3c30056 0x56609f811184fa 0x19840ca869310c1)) (q (w 0x5643e4428f82d2 0x155c419828f06d7 0x20743f6883d09be 0x16bc2da8581132e) (w 0x297437f865e8af3 0x8f42c583548b27 0x24f420884530786 0x148c5cc459982d2))) (q (q (w 0x1b444a7803f0a86 0x189c31688590c22 0x8bc484825308f6 0xa5a2f7c4df02d2) (w 0x2b7c3578b4905ae 0x944313862d10b2 0xc4c0c8850507da 0x147446f896503f6)) (q (w 0x164c11783c30936 0x1014208845309be 0x39a14bc169127a 0x5643df43ed84fa) (w 0x164c2cc8557052e 0x2cac229816909be 0x3041c187228b33 0x1ef416d825f0afa)))) (q (q (q (w 0x197e13e89c08c0b 0x97c25280c30359 0x1c432f87bd047a 0x14741f9872318a6) (w 0x20842ab881f09ba 0x40c1e184530b32 0x63c2e58c44835b 0x1a0c472803f05ee)) (q (w 0x216c42c86110c96 0x944313862d11a2 0xf0c11e86ab05b6 0x90460c459982d2) (w 0x19fe305862704a2 0x21bc1d4883f16d5 0x65c0c885050cfe 0x25940fd83130622))) (q (q (w 0x204c24d851d11be 0x16643dd855704fa 0x2054117816909be 0x15e40d688110fa6) (w 0x20720d6c5b50786 0x90a08bc1171112 0x257c39a873d052e 0x1c84038865e8487)) (q (w 0x24243dd8135026e 0x8bc26f82ab0b32 0x20443e988150e76 0xf0c0d681170486) (w 0x45e01585af0b6a 0x63c12a863312ad 0x19c442641ad85b2 0x189c46888590c96)))))) (q (q (q (q (q (w 0x172c622824d124e 0x5a411783c30b16 0x279a121c1ad047a 0x2d4c06281930942) (w 0x90c228844d0a56 0x2cc05d85810786 0xdac26f822f1656 0x265c40e8749107a)) (q (w 0x2e42d785b50b02 0x148c55d868486d7 0x301453087d907d2 0x114c59583c316a6) (w 0x1a0401f44a1880a 0x24d401f452b8c1a 0xfe38587050c2a 0x16842bcc5251151))) (q (q (w 0xaa41508547007e 0x14ac42a86e1095e 0xf3c20884050942 0x164c121822f0786) (w 0x2cac22984df02d2 0x187a01fc0bb0166 0x64428283a5047e 0x25940fd85cb180a)) (q (w 0x10c446e851d065e 0x114c2c98243007e 0x2cac05980bb0786 0xfe26f822f02d2) (w 0x7fc2e58c45177d 0x182c0cb81910a0a 0xea44b281fb0c92 0x155c13e88130a3a)))) (q (q (q (w 0x2cac1e182430f76 0x205426f822f02d2 0x192c17b423f8b6a 0x311418886e1074b) (w 0x2ec5a985cb06ae 0x2be2218cb2b0166 0x10c40628193138e 0x137c11782db035a)) (q (w 0x10c408887ba8863 0x8fc22c8457027e 0x16d401f88150e76 0xfe05980bb0172) (w 0x14741f985170e45 0x18142ab881f09ba 0xdac01f881108a6 0xfe01585b5022e))) (q (q (w 0x136428e83f31565 0x45e2ab827d0f1a 0x97c2be80c11881 0x45c11fc77f05b6) (w 0x1e5c379895f0e5e 0x16bc01f878b0f12 0xae1f1802b0b6a 0x144c1be890f14f9)) (q (w 0x1ed4325403f8372 0x45e0aa82ff0606 0xc3c30889330975 0xa7c1278afb0c5a) (w 0x65411e84030b2a 0x20f41c784dd112a 0xf0c2748555170a 0xac595822f093e))))) (q (q (q (q (w 0x1454172829c82ab 0xb641a941b98b2e 0xa84325869905fa 0x172407a8316853b) (w 0x171c1ea80030186 0x2b1c150829d112e 0x2a542088b5b047a 0xe11e89310786)) (q (w 0x3d611e86070e01 0xc3c42c8b870695 0xbcc1278afb0c4e 0x4f4395807101ea) (w 0x20f43f6858b0006 0x3d611e83c3045e 0x1a6417e8b671759 0x268c1ea429d8c96))) (q (q (w 0xdae44b89d907a6 0x2d9c16c82d518a9 0x2e0a1c7c2fd05fe 0x1a641c78477112a) (w 0x1144226836b0c96 0x156c3e4823d01ea 0x1fb441e822f09d2 0x5542da85af103a)) (q (w 0x3d6015849f0786 0x1b403189b90d29 0x1a520aac13f01ca 0x37c06789a90cda) (w 0x8f40aa80c10196 0x2e8c41987c9032a 0x1d242ab84e90ab6 0x11142c841558786)))) (q (q (q (w 0x15540aa44a18a26 0x55607a802b0172 0x15f438086070e55 0x4f41c1872a895f) (w 0x192c42682ff0182 0x93431388d110b2 0xb54622861f02c6 0x162c2e584af05b2)) (q (w 0x8f4117883d0786 0x21c0e882ee895f 0x46c09684450126 0x3dc63088b70256) (w 0x39403680630d2a 0x21e09f877b0706 0x32c06780330d29 0x2d3a043c13f010e))) (q (q (w 0x112c043858d0596 0x13a42ad87c9095e 0x16d42d7881d0e92 0x2ec0598b2b02aa) (w 0x21e01580f50172 0xa2a07ac46f1665 0x59c50d4087810e 0x4ae595893d0c56)) (q (w 0x1e423d86cd0a81 0x11ec2a04155822e 0x1a1432986d105fe 0x554023894f0d12) (w 0x31a0aacb2b0786 0x11c31e84f709f2 0x236c33e867302ce 0xf4c49e862b140a))))))) (q (q (q (q (q (q (w 0xa7c15085950806 0x31e59584530786 0x19f409586531675 0x114c1e183d3140a) (w 0x3142e383a48257 0x14743df823d05b6 0x55659583c302aa 0x1a1426e851d1865)) (q (w 0x55412f83e91216 0x4ac201859109fe 0x8bc22983c3018e 0x21bc567890a8257) (w 0x281433982f30186 0x165420183d3152a 0x55622983c3053e 0x1b40608c5301c9))) (q (q (w 0x22740c2884d116a 0x189c317830f10b2 0x9040aa824f15f6 0xf0c2ad85570256) (w 0x13a44af8453093e 0x2b3c2ff87028257 0x1e3416d825f018a 0x4ac2ad85570efe)) (q (w 0x4ae5958453093e 0x171c32580c705ed 0xb6c12f80c50186 0x31e59583c3047a) (w 0x5562ad8bbb0b29 0xbdc60182dd0dcd 0x100c60b889483a3 0xaac2ca872d02aa)))) (q (q (q (w 0xffc6114155853e 0xb6c06087bb0dca 0x4d417b884d05a6 0x1e408b864b0d02) (w 0x322c1f342cb8786 0xbbe26e8197065e 0xbbc099823d0b15 0xbc060892a895f)) (q (w 0x12ec0c2884d05fe 0x234418788590c96 0x9041278afb0c4e 0xfc11784af0596) (w 0x155c0aa855b0786 0x127c0958b2b09d2 0x13741d680648597 0x167c3dd8133092e))) (q (q (w 0x1b3409a82f705b6 0x2cac03c81170c96 0x17d203cc22f0896 0x1e208bc7bb028e) (w 0x45c5b180c50186 0x554165844b045e 0x13a42ab855b007e 0x2cac095849f0786)) (q (w 0x2cca03cc02b010e 0xfc0a38aab07fe 0x4ac03c878909d2 0xfe043802b0786) (w 0x172c1f48b971571 0x2cc05d83c3180a 0xbbc03cc4531656 0xf0c48587c10a3a))))) (q (q (q (q (w 0x26e400d412b88a6 0x1b4031870d0267 0x30462980e500e2 0x4ac16d825f0afa) (w 0x114c05c82a90ab6 0xbdc171824c8257 0x258432986310e12 0x19140e481630d12)) (q (w 0x30142e5807907d2 0x2cac05980bb0786 0x1474177815588a6 0x114c1e1890b0f82) (w 0x2b744a741c9845e 0x216c42c886f1736 0xbdc5a986490cce 0x72411e82db0b16))) (q (q (w 0xf0c117812b0ab6 0x8fa095c4531656 0x4ae229812b0ab6 0x128424a815b0c01) (w 0x1eec399843d029a 0x204c47c873e8393 0x1b40c283410a62 0x1d8c62880c101ca)) (q (w 0x156c2ab81c905b6 0x284c08b41c989d2 0x18cc0ff41178f76 0x13742528b9b182e) (w 0xaa4150872d0b2a 0x7fe11e829f0496 0x234453584f90499 0x21bc27b823f8b3a)))) (q (q (q (w 0x192432585cb10b6 0x7fc5b182f7018a 0x314408b823d05b6 0x156c11781c90896) (w 0x2e424f83c30aae 0x4ac59580b30176 0x1e241ce872e822f 0xfc09580b9022e)) (q (w 0x221a01fc0870056 0x1b0c3ec869d181e 0x18841a98b5b152a 0xf0c16e82f30bce) (w 0xaa459584530b02 0x11ec2e041178542 0x2b3c10c8a6f0e06 0x72611784dd0a3a))) (q (q (w 0x7fe22983c31216 0x18842918a611529 0xb7408bc11705e6 0xf0c15482a103fe) (w 0x8bc5958453093e 0x1c41a542cb8f82 0x22d4194830f0e2e 0x239c44e894f07aa)) (q (w 0xf0c313862f10b2 0x1ed4381434188a6 0x190c291831705c6 0x17a446180010cba) (w 0x300c12786e7172e 0x17cc20884050682 0xb2c0ff82d705ba 0x2cac229855b0f82)))))) (q (q (q (q (q (w 0xf4a0ffc49f09d2 0x7a4291862114c2 0x169c15482a1031e 0x1c0c17b868314ba) (w 0x30c2e3864b0c6a 0xb6c12f858b0a62 0xf0c11781ff047a 0x7fe5958453093e)) (q (w 0x171c3c68703159d 0x97c06180c50aae 0x156c3bf823d05b6 0x114c24f83c303fe) (w 0xaa408b41ff9656 0xb5c59584530786 0x740c2411785ba 0x7a41ea8be9061e))) (q (q (w 0x1d8c2c585310186 0x156c3dd823d05b6 0x1f4c3c4849f0786 0x1b12165c4e9102a) (w 0xb8e032853f06da 0x2e6c15581e90379 0x171c325863505ee 0xb6c05480c3018a)) (q (w 0x115c2ad87bb047a 0x205411782cb08b2 0xf0c0ff87890fa6 0x2a62da849f0b02) (w 0x172c622852500f1 0xaa459580b30176 0x4ae09580a880f3 0x14c40ffc5571025)))) (q (q (q (w 0x156c3dd82db0f12 0x22404b82fc8597 0x18441058649035e 0x63c341863910b6) (w 0x171462285e30a4a 0x22616d822f0b96 0x25e3dd84a503fd 0x8fa044c24b0111)) (q (w 0x1924325885b10de 0x25c2e5808905ee 0x8f416d82cb08b2 0x2054117855b0f76) (w 0x2cc595812b0f12 0xfc2da80a90176 0xf0c015849f010e 0x6c201fccb30057))) (q (q (w 0x282c653883b106e 0x21544a288e5010f 0x216c42c88f10442 0xbdc324864b0c9a) (w 0x65424d822f0786 0x3041c187148113 0x137412f83f3012f 0x156c3ac87a70f32)) (q (w 0x21a2054c4530aae 0x2c12095c4951426 0x169c518870b0a9e 0x2aac64e812a835f) (w 0xfc05487a3028e 0x25a01fc02b0efa 0x114c16d825f0afa 0x2a62ad8798812f))))) (q (q (q (q (w 0x1ec42da87a3012e 0x33407540978b5e 0xfa095c14b138a 0x300a015c02b012e) (w 0x30b42c8403f8c62 0x1b4460182e2812f 0x8bc33e86790c62 0xb6c5d88b9483ff)) (q (w 0x7fc0de420b847a 0x2e520dec45908ae 0x115c2184221847a 0x1b145cb8a0c847f) (w 0xfc36b42cb8c3a 0xfe11785430596 0x7a165c30f0309 0x10e443442e38c2a))) (q (q (w 0x51c2da8499092e 0xd0626e8ccc862f 0x26921a9c02b0f26 0xdb64b482ab0276) (w 0x9921cec51f1781 0x20bc3f28835051e 0x1b2a147c7ad0f26 0x7f429f88c305d2)) (q (w 0x165c0dc839d09fe 0x6e614f82a90542 0x23443da8847174d 0xbfc324864b10b2) (w 0xa174c3c316b6 0x6e43e2823d094a 0x2a54201841105d2 0x1d143b987e5106a)))) (q (q (q (w 0xf0c5ad882506da 0x192c34c838e8007 0x15843e2823d06d6 0x20d45ad800308a2) (w 0x1eb43c9822f0fca 0x1574147882f0786 0xe1a001c02b06a6 0xc6c22283bd0102)) (q (w 0x3040ed41b98a26 0x65444a84770a16 0x15843e28287047a 0xc09e872700e2) (w 0xdb43a287e5106a 0xf0c3d68793045e 0xd4c2ae828f105e 0x16c40b840038056))) (q (q (w 0xc9c24a41db9032 0x210c00181da851f 0x157442140038056 0xbfa1a9c02b0637) (w 0xecc1b5c13d1142 0x6e42cb8727053e 0x11c44538a710a26 0x18cc5a3436d8896)) (q (w 0x8f412582a90362 0x58c1264387832a 0x216c4688b4707ff 0x65411e86490c96) (w 0x6d40b1875c8863 0xb5416c80590c36 0x10c417f82f7027a 0x17142df85db070e))))))))) (q (q (q (q (q (q (q (q (w 0xe1e11e8195094a 0x992114c24b0451 0xd4c41784dd070e 0x8bc3f288350786) (w 0x2cc05d88430f26 0xd4e01587ad0006 0x12540ad8553064d 0x20642d8814d087a)) (q (w 0xc05c874506a6 0xe01587ad1086 0xaa415085790a5d 0x104420285ef053e) (w 0xf0c0b4893d0806 0xedc63f4327845e 0x15943e24353866e 0x130419380c70863))) (q (q (w 0x16ec11787e5106a 0x78a063c59b08ea 0x2164368847b1692 0x1014313862d05d2) (w 0x45c2f98bc70822 0xa5c17781c905ba 0x31c41784dd0a3a 0x20d42c083c308a6)) (q (w 0x10c2063c22f0fca 0x1f9411784df0b32 0x1eb43c98003106a 0x2ec412941178056) (w 0x2be406281e883c7 0x15943e282db11ca 0xc3c1ea867d0c7a 0x50c0b88033030a)))) (q (q (q (w 0xf0c14f82ab0e8a 0x31c40c87e5106a 0x13043d687930006 0xac08b882509c6) (w 0x27141658afa83d3 0x15943e28287047a 0x7a40a384e30f5a 0xc06388190786)) (q (w 0x45c41287ad0f26 0x1d2c40c41178056 0xa5e40b897683d3 0x1f8c45e883f17fd) (w 0xc4c33f88f110de 0x237c0cb85050a06 0x5a424d896503f6 0x8bc3f288350786))) (q (q (w 0x14743c984dd0f5a 0xc0158117105e 0x16041e181bc8597 0x22f419581fe837b) (w 0x19cc42c886f07ce 0x22f2174c51d09ba 0x1b0c212851113ba 0xb745cb85e70cca)) (q (w 0x179c0c881b4864f 0x14441a386c300a6 0x1b441f3853f0652 0x1c1c1d68615126a) (w 0x2b3c10c870b0e0a 0xf4c187836f064e 0xa840de82e907aa 0x16041e182ab0552))))) (q (q (q (q (w 0x86628e84dd045e 0x21644378c7107cd 0x192431381d0864f 0xf541e9836f064e) (w 0xf0c0de82ef05d2 0x147426e822f0b02 0x78c0b38658837b 0x1c439341d18a4e)) (q (w 0xca41d68137068e 0x192c1f3806505fe 0x18b446888590da2 0x74416e8bc70c4e) (w 0xf4c187836f081a 0xf0c17782e907aa 0x8bc3f288350b02 0xfa032c51d09ba))) (q (q (w 0xf4c1b78403161e 0x115c0ff814707aa 0x6f4032844b08b2 0x137428e82cb0432) (w 0x31c40c8117105e 0x1f9441a85810786 0xac00187ad0f26 0x15f40608370807f)) (q (w 0x1f1414382db04be 0x2e43a2813f0aca 0x1eb4001803f08a6 0x1e40aa40658056) (w 0x137428e838705de 0xf0c2298065105e 0x1e4c11787e5106a 0xfc05980bb0006)))) (q (q (q (w 0x1f9a032c02b0f5a 0x34407b893713da 0x53414f811f0f8a 0x90c22c823e80f3) (w 0x2ec3f2883500f2 0x1e605c87450166 0x7cc038899d0069 0x61464b812101ca)) (q (w 0x209427181e90066 0xc3c9829f00f2 0x19440c814d087a 0x1eb401f80b90e8a) (w 0x260c42640338056 0x14c0db860b10b2 0x9841e180d101ca 0xed40688a14806b))) (q (q (w 0x1e622584930776 0x1d140a68773006a 0x30bc5b140358172 0x31e3d687c5050e) (w 0x1e4c11780330aca 0x19440c814d0006 0x1eb401f80b90e8a 0x112c1c640338056)) (q (w 0x182c30a866f0dae 0xaa415082290f9a 0x45e28e84dd045e 0x172c5cb87c3159d) (w 0x58c03c822f05de 0x137408b80c7006a 0x10f40a68033105e 0x2cc3a280651032)))))) (q (q (q (q (q (w 0xc01f80b90176 0x1dcc3f288350786 0xac3c9822f0f5a 0xb6c5d8824e8007) (w 0x3444ac4033847a 0xfe26d895a806b 0x1d0a032c2851679 0x2cac5bd407989b2)) (q (w 0x45e5958b90818f 0x2faa0aac30516d1 0x444244185860a 0x6f613f88a28023) (w 0x2b620e8cca91949 0xc145cc41e38842 0x7ce13f821283d3 0x2e820ffc52d0535))) (q (q (w 0x13cc404421389e6 0x8a618283908433 0xe7211fc0c50fbd 0xf245ad424389ea) (w 0xaa626d84428537 0x8220fdc4d903f5 0x137427d420982d2 0xba61828c068597)) (q (w 0x15c2177c30307e9 0x16441ed837f0966 0x612181c5b5086a 0xa040e841858086) (w 0xc9e15c89b683a3 0xbba174ca5d05d1 0x105424242ef8fd6 0xa76157829c86e3)))) (q (q (q (w 0x114432985c305fe 0x2a5433e8673112e 0x4ec20a829b07a6 0x20ec41b43878786) (w 0x1abc34981b11416 0x185442c88f10b86 0x19f433986790c7a 0xb0420181fd07a6)) (q (w 0x20742da81f51662 0x8bc5968749070e 0x20a424d84db0506 0x65441e877b0786) (w 0x2d9c0108ca0870f 0x1a6434981b1036a 0x19cc44b863d0c2a 0xf0c1e9829b0cfa))) (q (q (w 0x19321c6c4dd032a 0xbfc1c8c4b91526 0xe7612c829f0b1a 0x207447087490276) (w 0x2e8c2da84dd045e 0x6541c384e90506 0x1441987970f92 0x1abc3498086870f)) (q (w 0x185442c88f10b86 0x19f433986790c7a 0x21e24d81950786 0x155c2ad8555070d) (w 0x22741b843878056 0xf2620a8a9486e3 0xf221fac14b01d9 0x247447087330276))))) (q (q (q (q (w 0xf2612383c308a6 0x22f429f82d70431 0x194c43786d105ee 0x19f433986790712) (w 0x10e40fe83d31846 0x8bc28e84030852 0x14f4598829f0582 0x15c45d181f509ae)) (q (w 0xf243dd85b5123a 0xf0c3aa85570f7e 0x7a20fac005048e 0x10160c983c986de) (w 0x103612382830ba9 0x226439e87410b9d 0x205404488108823 0x2d5c14f84d70822))) (q (q (w 0xb6c1e18c99081a 0x30743b84089965a 0xf4c1ea863d0c2a 0x109604386bf0d9e) (w 0x8bc1e9867505ed 0x103414f8b310806 0x22616d83c30112 0x1f4428e842516f1)) (q (w 0x149c11f8815045e 0xf0c24d84db0822 0x1cf211fc19505b6 0x326411f88111132) (w 0x22659680890b6a 0x2d5a0d7c51d035d 0x155c044823f89d2 0xe1c2ad800503ea)))) (q (q (q (w 0x273c392440d8056 0x97c2be82830182 0x104616d881308a6 0x16341c8c39105ed) (w 0x13741178259053e 0x16d420881950506 0x155c04484e9081a 0x156c0fa82db000a)) (q (w 0x1dfa044c02b070e 0x17dc59841f58ab6 0x1cbc44c8789028e 0x10361418ba311c2) (w 0x15f406089cf0e25 0x1e24229842584be 0x7d416d840d0b6a 0xe1c01580890506))) (q (q (w 0x237c0c788368113 0x151c2bd89211076 0xba44b943878a96 0x30c42c886f0b9a) (w 0xbdc3b18649018a 0x136408e42e985b6 0x10e61428088881b 0x207456389f107f9)) (q (w 0x10e42aa87b11952 0x10e604483c316fe 0xca438289351355 0x4fc01a80ea8887) (w 0x1efc26c87bd046e 0x1ccc08e855700ea 0xa144af855b0f82 0xa1465483d90152))))))) (q (q (q (q (q (q (w 0xd521ecc4390112 0x7940cf84a706a2 0x3142298261000a 0x3041fc419f84be) (w 0xb6c229825f12be 0x171c30c825083cb 0x1a243408631112e 0xcf456683c086ab)) (q (w 0xd3c25b83970a26 0x764408830f0696 0x204c03a811d09b2 0x155c2b885b5102a) (w 0xf0c1f181e5050a 0x22421c83d909de 0x3046298064823b 0x22741f489a7116a))) (q (q (w 0x169c3828709126a 0x220c2ab84530eb2 0x10e41ec82db023a 0x2240d483c30b02) (w 0x1f0426c802c823b 0x6f42ad8b730f7a 0x13bc14082470cae 0x265a0ecc089023a)) (q (w 0x20cc5ab81bd09b2 0x1dec41e802d0aae 0x13bc2aa82470b02 0x2b3a0f2c089023a) (w 0x5e464c88cf0886 0x155c03a825b11c2 0x114c23a8281079a 0xf6403a86a087b3)))) (q (q (q (w 0x20421ecc28109de 0x204c01681bd09b2 0x15c42da88150ece 0x79416d83d90aae) (w 0x474123828103b2 0x20a2044c08909de 0x1844104411d89d2 0x118410b41d991e2)) (q (w 0x1d144af8aca83cb 0x2243d6881918b2 0xc63b800304f2 0x6a40cf831a842f) (w 0x1f1441a80030012 0x22440c87ad042e 0x67c26c882e833f 0x22441a80030012))) (q (q (w 0x6342628a4c833f 0x253c34185a70652 0x17fc1aa86350e06 0x8f426b87e50786) (w 0x30c062845305b6 0x20d400481a904be 0xa6c1c7431b8112 0x74c12782f105e6)) (q (w 0x19f40b086770c62 0x11141e9850d114e 0x2426b87e50806 0x2b1c3a2823d106a) (w 0x214a0e9c0890786 0xa6e453836d0372 0x8dc64a80910fcd 0x5dc169813105e3))))) (q (q (q (q (w 0x1dcc0e982070cee 0x18d43258075027e 0x17fc34088470d32 0x6a43f2823d094a) (w 0x2426b855d105e 0xc6c421829b106a 0x1d140cf88250006 0x1f1440c83c3158e)) (q (w 0x5de04487ad042e 0x30413584c507d5 0x17fc31a868102ee 0x20bc25281a90fca) (w 0x67c18d88430aba 0xc41a80091032 0x85c3e287ad047a 0x1d8a0bbc3c30112))) (q (q (w 0xc63282db0492 0x1eb40bb84751086 0x1f142c088350fca 0x11d40ed8089042e) (w 0x1d120bbc08902ee 0x210c0bb8bfb1132 0x2243e288190112 0x148c28e8154833f)) (q (w 0x79e0f3853e83a7 0x74a10bc565105d 0x225c1f383d50626 0x2e940bb424990b2) (w 0x67e0cf80890f8a 0x21bc3578387115d 0x19cc33c83130c7a 0xf4c1c481550cfa)))) (q (q (q (w 0x29a42018a710c56 0x3143a28c530592 0x72444c857d0186 0x20642dd845304be) (w 0x5dc3f288350786 0x210c26f849f05b6 0x192a179c089033e 0xbf453786490492)) (q (w 0x31406182db0786 0x24dc57a811e8493 0x51c21e82c913da 0xf5444f8c348637) (w 0x116422b88970da2 0xbf4124864b0c9e 0x1d141c18727026e 0x30406180c50636))) (q (q (w 0x5dc3f288350786 0x210c26f822f05b6 0x2243c982f3033e 0x227c0c981e88493) (w 0x1b4413683eb0fa2 0x193c42d885911e2 0x137c1e186490c96 0xd563b1845708b2)) (q (w 0x22b41dd83b5001d 0xc6c4968493192e 0x5521b6c147087a 0x9b447283eb0326) (w 0x325c31e8859003a 0xe0c33e8673010e 0x4dc084872707a6 0xbdc14f836d0e8a)))))) (q (q (q (q (q (w 0x112c22c835505fa 0x137c17982490ec6 0x20d41e18793045e 0x67c16d81770fca) (w 0x4260448843093e 0x1d1444c81f31031 0x5dc084827f11c2 0xf52084c0891086)) (q (w 0x138c46a86eb06a6 0x1d1441788c90372 0x16ec1e188990392 0x114c2be872700e2) (w 0x42441281bd0f26 0x67c16d877302ee 0x64e04488191086 0x3ec0418b11001d))) (q (q (w 0x48408f8c97024e 0x51c21e82c90636 0xf4c1fb83c88107 0x225c4b988af07aa) (w 0x148c28e885910de 0xbf453786490c96 0x3141c18727026e 0x20d41e187630182)) (q (w 0x1d143c9822f05b6 0x94587809a824f 0xf4c5f480230806 0x193c44b85e507aa) (w 0x1c9c09b82fd0c96 0x30406180c50706 0x1e4c11787e50786 0xf4a0e4c745028e)))) (q (q (q (w 0x9b41f583d5080a 0x192c42d8859112e 0x1c9c09b82fd0c92 0x138c31f8c970706) (w 0x8bc41a83c3105e 0x124a124c7450f26 0x100c20f86d118ea 0x137413686df0c72)) (q (w 0x72412481950a3a 0x49c225845908ae 0x209416d87e50786 0x20c3a28793028e) (w 0x42441281bd0326 0x67c0bb87730b02 0x133a084c0891086 0x224132412794f6))) (q (q (w 0x14b451641938212 0x29c4194819f88e2 0x1d14393897303f2 0x4ec09e8859105e) (w 0xf4c54a8673010e 0x2243f288350786 0x127c117810902ee 0x7e43a241c989be)) (q (w 0x724124c403082a 0x72624f81770112 0x6d40d88021018d 0x24c176810084cb) (w 0x3ec28a86eb14be 0x165c33b8207070a 0x4fc14d8121023e 0x100c20a87450592))))) (q (q (q (q (w 0xb5414e41018ee6 0x3332090c2fd05fe 0x1f9441a827f810e 0xf4a14ec4df045e) (w 0xf0c24f829d0492 0x92608481770112 0x19f409e861504c9 0x8bc1e183d3071a)) (q (w 0x15744178265832a 0x92441281010682 0x64c06180c503b6 0x5dc3f288350182) (w 0x92604487930212 0x325c164818304b9 0x40620a81010e8a 0x5dc0e48825140a))) (q (q (w 0x6c20e4c0890212 0x9fc1e9429d89ba 0x20d41e181f90806 0x4240bb80890fca) (w 0x9fe26f849f045e 0x19f444b86530241 0x1d1409d841507a6 0x1f9441a83c304fe)) (q (w 0x992090c22f0112 0x216447886931416 0xf4c33e86730c7a 0x157441781950786) (w 0x48441283410202 0x20d40e48451089a 0x1e4c08481770fca 0x76c0c982490112)))) (q (q (q (w 0x3332090c0890212 0x1dcc0de882509b2 0x5dc08488350012 0xa3a044c1210112) (w 0x119c554410982b6 0x154c08483930243 0xbe2084c8190b62 0x18540b94177852e)) (q (w 0x5ce30186a3132a 0x64e0ca8a970fa1 0x1d2430983b306e1 0x4d409f81b50e56) (w 0x3a4073805300e2 0x8a450341c98182 0x126c04383d10622 0x76e26e81950786))) (q (q (w 0x20a408e839d1745 0x105455f844d03b6 0x1d2405b80b10276 0x65426e81c9165a) (w 0x20f43e48833045e 0xa0c59583c30f2e 0x26b455f411d8aae 0x3b406081350296)) (q (w 0xfcc38b807101d2 0x1dfc3df84dd0a3a 0x29ba0e4c4530786 0x4d4117856d0986) (w 0x3a407383b900a6 0xa0c12f80c10822 0xb6c21282db08a6 0xa0c08e84530392)))))))) (q (q (q (q (w 0x4d42b6411d8aae 0x72607480e700a6 0x1b419184e90695 0x64c36983291022) (w 0x30406780cb0d0e 0x65411784dd0392 0x20743dd881305b6 0xa0c2ab811d0f12)) (q (w 0x156c04483c30056 0x9542f88c44823b 0xb241c04193835a 0x41608282fc8393) (w 0x10544bc8c0b157d 0x1d1405b80b10276 0x2241e1826117f6 0x2bcc306424988a6))) (q (q (w 0x724189801f0806 0x231c0a28745022e 0x8bc2be88f50e4e 0x20d404483c3104a) (w 0x1d8c06282470fca 0x9243e2845305b6 0x20643c988430006 0x87c08241c9823a)) (q (w 0x1a8c4b586530546 0x269c09d84150b96 0x2bd210fc453016e 0x834239812900a2) (w 0x28403f8239041e 0x1bac04783b7013e 0x1c9c09f80710372 0x742dd857d1192)))) (q (w 0x72410f8745022e 0x1d8c06080a5018a 0x91c12487c505b6 0x206442184530006) (w 0x47441a87e50f26 0x1554050c08907c6 0x23b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1139509673046237269),(2,1491011),(3,28317776298909169624835092882556359134184931999748),(4,9150346227178059522133),(7,119860593524869),(8,8302021209458690121872),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,10920940892388331790341),(21,9335173996571569872981),(22,6235476935654773530676),(24,108314244677765),(25,4685743240939995267092),(26,10134519862),(31,13134545706772720951337),(39,626472924070926566847153610921),(46,10537279623),(50,136900540366998),(52,959381083127947397),(59,13208440781555660283974),(60,1616862093603823717),(65,1139547060267557021),(66,76473708603530744180244637),(67,464162762860729859255812513988091933229097),(68,139094060081172),(72,837764099563708551),(75,1153060608130384081),(76,673467491848248150193405566990),(80,9372085523306754269269),(83,1270046982634954773),(84,136901277696052),(85,1745101),(94,32156827292259456736546466441018700466509089751046),(99,81073589989720068),(100,6287759922768338584462920419164164),(102,824257697989820468),(107,15101255815),(119,1135030266031153308),(122,9408843893572164190248),(128,631425893744251049880771600469),(130,1441185968840482837),(132,1148557009844699232),(136,16711606432),(137,17181712591),(139,1918587497101152796676),(140,1153045214430625949),(142,9335174020760825684053),(144,1153061707440578720),(146,14315123785353289572356),(147,11474343244840013709350),(149,55617340021338174053744692),(153,5792953258262735650832),(169,1153061707440685216),(170,3763487110841554223108),(171,123706400809110),(172,16711606429),(173,1153045214430617760),(184,140754468929632),(185,36906852565706921296306772031412013927025936171012),(187,38386863039906499495460884),(192,8707908163811694452869),(194,3689691127350883926025),(195,1026924631305814181),(196,1026915284316102788),(197,1026919682362613892),(201,49183586029543711836926760661895233540),(206,262460819745340580137078677510),(207,1148544912465641617),(209,819750800968704134),(210,1035923583082487942),(211,1035927981732978822),(213,886398317425758372751909134373),(214,454893802491338793),(215,38387232159454250710523942),(222,1139536611954204834),(229,307041168527758110209454997532),(232,1121522216397611177),(233,4685972933314735030276),(235,138551150149807),(236,128463605808585524549951529),(237,79328026404325952256689426149974267130027337670868996),(238,102266259734690),(239,13577299093589848334373),(241,4612068857384486019092),(242,136354543165644),(243,13577299091387939422253),(244,32040297760945562395926534),(249,136354542821545),(250,136900472389672),(251,15237573608719084118071),(252,1139536064815734941),(253,4058770141607484588068),(255,8818584112558756855958),(257,886396201694690895436865437737),(258,10847144917140509089798),(259,999920074294010003),(260,108209781791927237838544937),(261,38386530989503224689852445),(265,37782953658532082238308398),(266,8191183131675536392342),(267,16644497510),(268,32946955232168386186657838),(269,136354811158679),(272,1387155418165714973),(275,10920940921525658525704),(276,262474421489161483201370275844),(283,15369314437),(287,140754200338613),(289,33551491928950896100589612),(298,1333121018595975206),(303,4685909891720541560854),(313,101717107875892),(317,123707407442056),(324,42540468506038860837707136381693984925),(325,136900472979496),(326,1396149423549374502),(329,1134990128218931324),(330,126035017979635242799349786),(332,1711436585126035509),(333,77078356169952523556462689),(334,10920936388788704559140),(340,3984960646211910934569),(346,51177427936563469212387985891740778502),(350,12987079838376621506589),(351,851279847053607069),(352,1139514621721690274),(353,1139514621251829917),(357,14056914439506230026281),(359,5152346113203833213662083915882549),(360,123709353992388),(369,15975348768584748933125),(370,105015642783906),(371,140200551743650),(372,21103401195015542052893136594279989252),(373,1148519072331514006),(375,1010270297069634516180458315824),(376,5132063718109505150071705944866959),(378,4612172453919945277469),(384,1400689310483333182),(385,1139547610023633080),(388,224307217989731),(389,887298196832829572),(390,896305396087570564),(394,3099395315889445421062),(395,9335174021313266614324),(396,14765695181),(398,112713230590085),(403,1878069769794920477),(408,25994783133581884581265412),(409,1468229558850871302),(410,123709488226454),(413,15385134050509878386741),(414,1035945575865442438),(416,140204376399913),(426,436943662771103580798740857997542455320598),(427,15053020595190753755202),(429,923326993851793540),(431,932334193106534532),(433,986377388634980484),(434,80273342496875),(437,3579091732649117876241),(449,1228945),(453,1400666216913584157),(456,4787223139854863011460121803169830),(457,1139547060267884750),(461,1153061706366836926),(464,1076474674043977864),(465,936862535101046920),(466,228702579818544),(468,8377090783555639093826377032065106),(483,9371648620261259255829),(498,33249445004549917436936224),(502,136901479891094),(505,495453140125728785),(506,101165607035016),(510,136899667673116),(511,11363464594523139973161),(518,6235476935105957257301),(536,16644890678),(544,14295867549),(548,2287666511357552099350),(551,108202698242201285109932073),(557,1819512527802261548),(566,139102919516317),(590,38388006895682650913603639),(593,1153061707440685213),(594,3800421137435417001991),(597,38387195256937462955843604),(600,107598382910851808959569961),(602,1121524414615560360),(612,349852315060547473163641908410489179136053),(638,139654017171535),(645,28412966863738020437475350),(652,138554371571884),(661,125732122554547016065908743),(665,15385147558008279416877),(666,936835043887792261),(667,14020088513050339352625),(668,37781219506949421613187094),(669,1531274456680013892),(703,1657384043480358929),(709,28412966863738020437499911),(711,141304224456893),(722,7748194942240954539450896461873196),(724,1117016417478754461),(725,262463237929061735117369688068),(735,1751936540138848260),(738,1787965337157812228),(739,69288037731723697135179020372218626054),(741,1823994134176776196),(744,15385147558008749203476),(745,4612100396326377136148),(747,1445714860993806384),(748,4686035998007800537158),(750,3350793),(751,136904499298358),(752,3318029),(754,3481873),(755,1751958533056086060),(758,2629943),(764,3318043),(765,6752265018737953939496),(766,3514653),(771,1187863),(775,1337622421817655328),(776,3481897),(778,3547433),(779,13134550210374361784388),(781,1783483730447679532),(782,14942340130748496445506),(783,1819512527466643500),(784,1842030525603495980),(785,16644194441),(786,16913375373),(788,4685936921012873895977),(792,3547445),(795,3137847),(798,3547447),(799,127558718234757),(800,108202698242202934377373737),(803,756685010740740136),(809,3547457),(810,3252551),(813,8560316187473632854087),(815,136901479891080),(816,11474338740137988890665),(817,3318087),(820,1896082519909613618),(821,14610298737421724516418),(823,15237582619218283315238),(824,11806186453391546572823),(827,9408839379524223475862),(829,15385147574503101579341),(833,1396185707164639270),(837,1026900988382969956),(838,954843394345042004),(839,32040223973969267557703684),(840,1134987379439861884),(841,1396163716931960851),(842,1143994578694602878),(845,11363649242107861958661),(847,3579082725449863135264),(850,981902380337037398),(851,819735405523927094),(854,3449189),(855,3481957),(856,136904633729126),(860,3449191),(861,3481959),(867,1035908187637710950),(871,33249445004553216239992870),(872,3481969),(873,1008886589873487968),(877,810728206269186100),(878,4612176960270029594628),(880,126034354072493372836585513),(881,138548934582325),(883,51177427936563469212387987541813526534),(884,1026921882258309257),(885,136354073264332),(886,4612068853535994019869),(887,136351724003460),(889,9371909852130196578344),(890,563005482785480745),(893,139103792046285),(903,7748752081750438496603893685411872),(904,38388006882169101574660118),(908,1441205211233591313),(909,1153060608130384076),(935,1945624866401779772),(936,125906430894249),(937,136904231075936),(939,267426484283635801780595769380),(940,1035926878865449012),(941,14130701413602044952646),(943,98966516506685),(944,1616862093402497118),(945,38386863152510234679238678),(946,14295900365),(949,123707407269911),(951,1720444882952609847),(954,15369412777),(955,2213848007116409045024),(956,16711590052),(968,4612235513111425548336),(981,11363649245956354228265),(985,136900540342422),(1000,13208440770560342286377),(1002,1720444883154198590),(1004,15053020599039849799746),(1005,38387453493361538668937248),(1006,13208364209366676987945),(1008,3579091739246187642912),(1009,1612358492500041798),(1011,136349240836228),(1013,202317321011248),(1015,4612235510914549547037),(1021,4686036001304925888565),(1041,4686036001304657494064),(1046,12282208403),(1059,12618036870511105556559),(1061,1720444885033271358),(1062,1540282755446382614),(1063,1878069770868924493),(1064,115465033918152339079282710),(1066,3416421),(1068,3383639),(1069,3383607),(1070,3416445),(1071,37782916796576829731733536),(1073,1720444884832018494),(1074,1044961021927227590),(1075,38387896242240905932324934),(1076,1013432525396541492),(1077,15101255864),(1078,12544348973408069525524),(1079,3383679),(1080,3137917),(1081,846764701413171340),(1082,116558367064148),(1083,1745029),(1084,3121521),(1085,123707407384712),(1086,13208364209916567396422),(1087,140754199969961),(1088,17181909161),(1090,208915598884909),(1093,1657439573716615272),(1094,38388006954232195318513696),(1095,38387896242242555669512224),(1096,12416622632),(1097,3121461),(1099,3416405),(1101,7637672702180257267848),(1102,3514721),(1103,126044093966893233981726768),(1106,2629941),(1107,140204377366732),(1109,12415565864),(1111,1720444884831944759),(1112,140754199945385),(1113,130307430326444),(1115,999885439275024526),(1116,1860020734655873062),(1117,16711139414),(1118,1720444884026613847),(1119,33249445004553216240173104),(1120,1855536379099480096),(1121,262470492037476332793191841836),(1122,959367887847751827),(1125,14020097521897922011165),(1126,16980287645),(1128,3416373),(1129,12416524342),(1132,25692699239112873404039188),(1136,139100570427549),(1137,3137857),(1139,3514709),(1142,123705595445384),(1143,123709488152726),(1144,3383655),(1145,17613609726801645310645872814238875652),(1146,136354743525417),(1147,136904499511396),(1149,140754602959056),(1150,1013431976714674336),(1151,38388006954236044078727216),(1152,10134519894),(1153,4685743240939793858592),(1154,37782916823603376103587876),(1155,1391681012522254396),(1158,1445688469291941908),(1159,1062977070777794597),(1160,175925887311904),(1161,101165808402577),(1162,486445940870971409),(1163,38388007008281438160666684),(1164,3121463),(1165,1121512867863625780),(1166,136901613240372),(1167,1720497661725851703),(1168,1396185707164614694),(1169,3121473),(1170,563017030140674077),(1171,3726512548007385571366),(1172,11843278096073809510408),(1174,8744783632612264771741),(1178,3449175),(1179,10738647175),(1180,1657384043480219689),(1181,38387896201690914952200230),(1183,562996686222671901),(1184,1135034664815788228),(1185,1724948484660625468),(1186,3449129),(1187,37783433305411993916112928),(1188,1387141674270367780),(1189,15101001864),(1190,940942028867007175288410308644),(1191,12618144956902162448454),(1192,16980287693),(1194,886458763938104537795170590758),(1195,1396149973036736550),(1198,38387896215219308503482400),(1199,4685909891720541544477),(1200,3514711),(1205,3579091739246321958944),(1207,1387177408264028180),(1208,1026920778988101686),(1209,1540282755446382662),(1210,2287666510258040504352),(1211,2287666510258040471572),(1212,38386973855493775927328800),(1214,1441205211233746973),(1215,1711436586065240109),(1218,1711436586065633372),(1219,3121493),(1220,314470019239010186554421731369),(1221,636377653901392594624700457111),(1222,940942028867007175288410374204),(1223,1445724207111176252),(1224,15385147560759206117436),(1228,140202498285725),(1229,12349513901),(1232,15237582613717973393446),(1235,12987079838376353505309),(1236,26297162157928486757777430),(1239,1396146124611698710),(1240,1744989),(1241,4686035995257209282592),(1242,1711436586065690677),(1244,10537320595),(1245,15790975927630359339028),(1246,1445708812874547232),(1247,14429692040),(1250,12349341829),(1252,42041865961419789391829273622927024149),(1253,1134986279256465449),(1254,140754200363177),(1256,12349317270),(1257,12349415584),(1258,16711491744),(1259,1441184868859117585),(1263,38388006945228844958466096),(1264,38387896264764402096791593),(1265,1720444885033271351),(1266,14093884498192760496183),(1268,14765695045),(1269,1715922041267961924),(1271,314473646274736963223181312038),(1272,16711491741),(1274,314470321470415540720478142508),(1275,1396183508611162150),(1276,11437229051169969717255),(1277,13208364209916567248966),(1278,68725651120160),(1279,1720444884832018526),(1281,8117414164280642871441),(1282,3468402264857574031380),(1283,257522661627167870579594543126),(1284,21104029996760417319555382555177254953),(1285,108211478896886720403791879),(1287,101167217770629),(1288,1153045214430601376),(1291,1035944471051493460),(1292,38388006945228844220153904),(1294,14020088513048594579485),(1295,1135011021691650204),(1296,125906363785349),(1297,1445725306757038142),(1298,13208364209916567396390),(1300,13577375654783514107952),(1301,1711437685778513980),(1303,1720444885033345118),(1305,16980386005),(1307,175928370511889),(1308,14295310469),(1310,1720444885033402430),(1312,1585320401323008032),(1313,7674777876553801015432),(1314,1711437685778587708),(1316,208915598762076),(1317,1711436584052031547),(1319,138554371571901),(1320,1153045214564941981),(1321,1135030813504905340),(1322,126035128849273411609469005),(1324,940942028867007175288410570820),(1325,13134568226422474448964),(1327,9408654724793481052317),(1328,123314344747336099095494722),(1329,108312969494662),(1331,118207567093831),(1333,1720444884026376251),(1334,31434358922440823179313160),(1335,4685968442362444513312),(1340,38388006895683750760775712),(1343,29318738792165015527071764),(1344,1148557009912430780),(1345,12987070831177568526368),(1346,1585335794821480477),(1347,2287666511357552230422),(1348,13614134027244725207072),(1349,1711436585126035547),(1350,15237433991081509568534),(1351,127557309087877),(1354,29319919527918515347783700),(1356,15385021453372368724036),(1357,14647034586384019038212),(1358,1720444885033402462),(1360,1468220762757849127),(1362,1396172513025081391),(1363,11437445226701466550279),(1364,1153045214564835488),(1365,140752589545632),(1367,1724947384947744828),(1368,12349341841),(1370,92369111253032),(1371,101166345355304),(1375,29319919527919614859411478),(1376,38388006895683748747452445),(1377,101165808361605),(1380,756687760258048040),(1381,16644497534),(1383,1720444883556876350),(1384,33249297399069380650074144),(1385,12349341831),(1386,309514329740872988338164072470),(1389,1026921882258309252),(1392,1544804498089427006),(1394,15369732309),(1395,1616862093402554430),(1397,267918644895784199447479418080907264428498130846236676),(1398,1387141674270367764),(1399,15101001878),(1400,68726255165481),(1403,1396185707164614678),(1404,1396185707164639254),(1406,12655038445049581330454),(1407,140752589668572),(1408,572025876649533493),(1412,14765695109),(1413,123709958094993),(1414,1013431976714305681),(1417,10738647173),(1418,1116992775226917014),(1419,123707407442070),(1420,1876181),(1422,11363577188362316300317),(1423,12349415574),(1424,1616862088905768998),(1425,15101001911),(1426,1657439569086054448),(1428,108314244595845),(1429,67),(1431,1720444884026638391),(1433,981897982156013608),(1435,1013430876397756576),(1436,1139534415481462938),(1438,101166412464278),(1439,123155436830816),(1440,215421516141055859897210675204),(1441,981901280825409620),(1442,1026903737162039396),(1443,421967749342159458715783104809592705564676),(1445,1139540463197847709),(1446,138548599619708),(1448,38388006954232195318456352),(1449,15089819494550180372486),(1450,123709689569415),(1451,140754200363189),(1457,4685743240939995267094),(1459,1585320400853245984),(1461,2576128491667288936085707345477676),(1462,209461126332464),(1463,1153060607593382061),(1464,1585320401457225760),(1465,16710942774),(1466,252559716987521837668862312452),(1468,4685936921015491215398),(1470,71946493676245762537683182017566621702),(1472,14093884489946423287870),(1477,122113314174699270299787296),(1478,13208364209916566986790),(1481,119687567288493311217205314),(1482,1387155418031472669),(1483,1819524075560099884),(1485,11437445230550093045801),(1486,1720444885033345086),(1487,4686036001307274756144),(1489,140754200338616),(1490,15100993717),(1492,12617996332616565317651),(1493,462799306899207946952516221462738133770261),(1495,130869725246509817381969958),(1497,12349218952),(1498,97318457409577),(1499,1711436585126027349),(1500,14899929286),(1505,945894393560854487196821405758),(1506,15385147574503235821645),(1508,13208422760010325221414),(1509,115465624213968196417077286),(1510,119989097627488584571437060),(1511,792375319181330021054232731685),(1514,1715941285405974583),(1515,119989023840511190087385094),(1516,17614319690372888063741565640026431525),(1517,123615875086332472095555588),(1518,115465033918169381509677135),(1519,3023169),(1522,1711436585125773371),(1523,3689691126247949647876),(1527,208915598762037),(1532,1134987379641188476),(1534,208915598770235),(1536,981897982156111924),(1537,1387137825308483604),(1540,243207025469734916),(1542,1720444882952634415),(1544,119688268305299409180672066),(1545,243207025671061508),(1546,2535563671855448907461402672087084),(1549,32040223973969267557703701),(1551,465527215438950560121555613528082893783062),(1555,1135026966690889852),(1556,1135030815786934396),(1557,1035947774888738918),(1565,7231862353554427674757),(1566,114859316620739711664037924),(1570,1819512527668027438),(1571,756690507694317608),(1572,123707407540381),(1573,1153061708313116847),(1576,10805313564),(1577,10804756496),(1580,101167352062109),(1581,92369781587996),(1585,126035128804232467466305562),(1587,1932095923027591238),(1589,1387164214124494893),(1590,13577272069241694453807),(1593,1661896990164557884),(1597,8560325195776425787526),(1600,139648111247486),(1601,76170886956403917052772485),(1602,1589831148581290032),(1604,9187307307807158878344),(1608,136901278089268),(1609,115461603062463553644249140),(1611,16644235396),(1613,9482765992151152566436),(1614,9335065932723052249140),(1615,1819512527466668078),(1617,1135034664815665316),(1619,13208337187768711438383),(1620,1139547610023395497),(1621,810730955048255540),(1622,1013431426018943123),(1623,16711950505),(1625,136901278285876),(1628,175926021578784),(1633,1121496374115221532),(1635,574473698252265855907775185030),(1636,141304157642976),(1638,17114792038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc52f88a71895 0xecc4de8a368253 0x113457541b9827a 0x21644788a8d0d26) (w 0x5840d8860b10b6 0xa41888b4104ba 0x20bc0ca808707a2 0xf0c0fc84030aba)) (q (w 0x20943f28835048e 0xc16481030f8a 0x158447a822f0112 0x72608e87930142) (w 0xabc329845b0209 0x2e4c23f87e10d46 0x7e609d85c50b96 0x31455f844d03b5))) (q (q (w 0x21c1e8831103f2 0x4ec05880b70786 0x23d4666822f082a 0x15843e281c90e8a) (w 0x20d40508089104a 0x21e08e87930fca 0x1a8a0e4c55d0141 0x2afc23f8b4105c6)) (q (w 0x1a4c50580bc83b7 0x216c42c88f1113a 0x18343058613112e 0x113412e81610362) (w 0x91c1e181db08a2 0x8bc08187e5106a 0x1e4c41784dd032a 0x76e047889a817b)))) (q (q (q (w 0x216042820d80fe 0x325c19181831875 0x297c176808d0262 0x4f43938071010a) (w 0xb243b9829b017a 0xc2b087c5027e 0x21c0e481010112 0x2f608e80a10006)) (q (w 0x172c5b383b102e5 0x2c405b822f03f2 0x281a080c4150276 0x314252832f0a9e) (w 0x20bc0ca84dd0202 0x1f1405e87450aba 0x1e4c043849f0ac2 0x91c08e88350fca))) (q (q (w 0x28404483c30006 0x21c2aa8818810f 0x1ba44a540878142 0x8fc01580870506) (w 0xae01580870b6a 0x29ba050c3c70f61 0x24b45a540bd8a4a 0x21c0a182c9087a)) (q (w 0x11d40b841018006 0x19aa08ec02b010e 0x15ec14a852301e2 0x97430d829f14d6) (w 0x6d40b0818f04c6 0x171402981b7044e 0x304062889f01ca 0xd5443789450da2))))) (q (q (q (q (w 0x1924325864d0c9e 0x51c3e282db020a 0x2dc3f28835174a 0xc412822f0162) (w 0x210c04481010e8a 0x21c08e88f50b62 0x21a078c02b0f26 0x20e001802b0106)) (q (w 0xeac26a80930345 0x641da81ff066e 0xe0c49b87e70022 0x18fc37d8c9703ca) (w 0x24e5d2814709c6 0x654080cbc910c5 0x24c417851d09ba 0x41432488f110de))) (q (q (w 0x8bc5d287c505b6 0x16c442180f10f26 0x1d140018087023a 0xe044802b0106) (w 0x2a62015c337033d 0xbdc174864b0622 0x20e16d84530786 0xb6c29483011549)) (q (w 0x55427e84d4810f 0x255c4a7818d0652 0x1c2c382863d126a 0x166c0fe85250b4e) (w 0x31145be409388a6 0x21e56780870e16 0x282078c32f1811 0x22042d7808913e2)))) (q (q (q (w 0x97c62840a18006 0x156c05c80a11986 0x1d407480c113aa 0x2860448003050a) (w 0x114c16d8ae107d1 0x1e8c3d387b10f32 0x156c07480c10142 0x220403a85570b5e)) (q (w 0x32a400182850786 0x13a050c003050a 0xf341f184ef0502 0xa22027c0a10006) (w 0x1c9a050c13f0ee6 0x11440428a610372 0xbb426482c303ba 0x1dcc3f2883505a6))) (q (q (w 0x1d1409f800300ea 0x21602780890172 0x4b409880f705e1 0x2844c58677010a) (w 0x13645a988250536 0xf0c2ae882f094a 0x2426b87730fca 0x234c11e813f106a)) (q (w 0x2e43a288190006 0x21602780890f5a 0x24ec041857b193d 0x24c5ba84e1188a) (w 0x8f426b83c30982 0x3142e582db08a6 0x1364043408384be 0x172c3608083105e)))))) (q (q (q (q (q (w 0x97c16d80c516a6 0x8f4042884308a6 0x243f281a911a6 0x2cc40c88350006) (w 0x13c04487ad0176 0x206406082ce8107 0x18f457c87c4810b 0x2141f4868918b2)) (q (w 0x2cf2042c84308a6 0x136409f88250436 0xc004855d105e 0x1eb405c8745106a) (w 0x20c042804f0112 0xf0c3d680b90e8a 0x13c40c80030112 0xc0d488908107))) (q (q (w 0x74c59787c4810b 0x1a5c023886f0aca 0x114c4d38979157e 0x105409d83c31086) (w 0x1d1405b80b10aba 0x209426c882f11c2 0x22404180850ea2 0x206441a80030012)) (q (w 0x112c4e44009809e 0x30442182db0ec6 0x53423a81570212 0x234c00480b90e8a) (w 0x274c02780890006 0x1eb405c8745029a 0x2402780030112 0xc0f980088107)))) (q (q (q (w 0x2cda001c04f0106 0xb042ca4009876a 0x20e0678caa809f 0x187a042c0c115f1) (w 0x21a2043cb97017a 0x120a044c4950eca 0x178430f4093990a 0x2c604781308143)) (q (w 0x2e5a05bc3bb069d 0xabc30f40bd8456 0x2f417f41058546 0xefc1a740bd85f2) (w 0xc1418383e6823b 0x5c612582f682af 0x1e0b48163000d 0x2be457e863710a1))) (q (q (w 0x21a0b9c45305b6 0x2f411782af0546 0x1411e8006810f 0x17ac05f400784c2) (w 0x2ea205fcb2b0b7e 0xf2c1f4419f8796 0x1c4a0d1c0bf1826 0x27a0e4c22f0466)) (q (w 0x3144fc408b8116 0x7764f486e083a7 0x15c20f9c8f10405 0x2d434d41f9896a) (w 0x94c120831483ff 0x83e21683da8407 0x26a4135854d024d 0x7e614181f8824f))))) (q (q (q (q (w 0x164438d837f07c1 0x87e1da84908437 0x1212113c3bb0921 0xaf430e42398832) (w 0x2fa043cb71010e 0x15241d4423f833e 0x8ac22d424993fe 0x8e2125c2ff05f2)) (q (w 0x80c37042398762 0x2f6a101c1690f56 0x21f20abc157033e 0x120a131c51f0656) (w 0x99643788590e1e 0xf9c1f4804703d1 0xef41db8b3283d3 0xa0628e88bc84ff))) (q (q (w 0x92c08282d91971 0xd3a147c61d0513 0xa5618f807509da 0x92a14bc0c31799) (w 0x290a14dc61d188a 0x198c30442a3876e 0x9264378248855f 0xb0e1bd8377096d)) (q (w 0xe5c19e89510029 0x1d414a820f0696 0x16c410d420f863e 0xa5c553421b886a) (w 0xb5422d861b0b96 0x53e0a78b0c852b 0x30aa164c15101d9 0x29405f42cf88c2)))) (q (q (q (w 0x20cc1548828814b 0xaac09d897485c7 0xa0c2c7825885d3 0x210c16d843085e3) (w 0x4ec09e870c85e7 0xbfc45287aa8603 0x1dfa182c13b0556 0x20d2183c79705b6)) (q (w 0x22fa189c82b0aae 0x23ca18ac22f09ba 0x103c05f431b831e 0x2cac2e2866b1822) (w 0x1bf429b85a2866f 0xcc313863110de 0xce2b9823d049e 0x18f431880070499))) (q (q (w 0x109c1ee4353847a 0xdb6117830486ab 0x12e21b8c85d0b11 0xdde30881b102c2) (w 0xe0628084df0a7d 0x666170819913dd 0xcfc04b863f0fcd 0x2b9404b40d781ae)) (q (w 0x35c16642e18852 0x3fc1f8859516de 0xd7459c812301fa 0x10a424884950286) (w 0x3fe17087fc81af 0x3fc00180d71015 0x150206bc4290922 0xb6c17e80ff97be))))))) (q (q (q (q (q (q (w 0x201c3dc851d0466 0x15642ad88bb0e3e 0x164427f83ad0aae 0x3fc17d41238852) (w 0x200416d82330a3a 0xb843db871d0fee 0xc2ab85550ab6 0x164414f84ff0246)) (q (w 0xeb409a80d70b2a 0x10a424a81490922 0x8f41c58af881af 0x28403d40ff8f8a) (w 0x1e7c00187a080f7 0x48e42a8a5a8143 0x2d0a0a4c4631551 0x35a166c6a50006))) (q (q (w 0x10bc4cc42e188ba 0xac41528b6a85f7 0xd7622d8a86867f 0x215435c81ab0959) (w 0x14744ef87030e0a 0x6ae280849b145e 0x6a1c3c0710e29 0x2b4c038806d0196)) (q (w 0xffa00dc0ed01ce 0x8fc0d1438b856e 0xb6c2b987908347 0x1ee400187b6847f) (w 0xe3e32a861a871b 0x1c2c43184dd1791 0x2e6c31c863d0d76 0x1bc11d439d832a)))) (q (q (q (w 0x4c0e781bf198e 0x57e0ea815f02ba 0x3400b855b0d4d 0x5743bc41bf8026) (w 0xa14277815e82bb 0x1dcc0df82610982 0x57c1ce864682bf 0x1b6c28e81bf05b6)) (q (w 0x5c006801302ba 0x155434a415d8ee6 0x3400b877302ba 0x155c3b6400d8026) (w 0x1622006c773001a 0xc3c25483e10806 0x5e21d88fc8027 0x8f405980bb0191))) (q (q (w 0x5760598bd68193 0x6aa0afc4331421 0xb7c53541bf89b6 0x133455084ca839f) (w 0x8ee2038a8a83ab 0x76631381d90c59 0x14742b98c730a7d 0x125216fc50109b2)) (q (w 0x34c477439d884e 0xeae20585868753 0x160a1dcc23d0a71 0x15643f343c78a0e) (w 0xf6627489408793 0x1a441ec8af10d15 0xd7c1e4830b059a 0xfde006836306b6))))) (q (q (q (q (w 0xfdc006830b07bd 0x1cc1e043f78fce 0xd2a039c3450696 0x191c37584ef00ea) (w 0xd8c186830b07ee 0xf06006835b06be 0xf6c345840d0d19 0x1cc24586c703a2)) (q (w 0xd944588557068a 0xf24352830d0616 0xd6c1af836309de 0x1f9c1e086db001a) (w 0x85610a81a480e7 0x1b1c34a80790fa1 0x191c35385570aaa 0x16041ec868b00e6))) (q (q (w 0x156c006830b06b6 0xf7c16640738fce 0xf2418580730d22 0x341ad835f06c6) (w 0x2e5c606861e80e7 0x261443c8540859b 0x3c039430b8a02 0xeec5aa8019001f)) (q (w 0x54e2d98152861b 0x244202fc05f0115 0x30f2045c5891246 0x4f44eb434590ba) (w 0xd16468834486b7 0x7e21afc2f11161 0x16e2178c35f05e2 0xa0c56d8a0f091a)))) (q (q (q (w 0xf7458c81f905e2 0xa0c6408b1e85e3 0x1ec440082f102f2 0x126c3ab42f19086) (w 0x6544d7435f832a 0xd9601b83de86c7 0x91c1b28b190315 0xa76117829c8317)) (q (w 0x39a1b2c2ad12e9 0xdc64043c18ad6 0x1d414280e907be 0x2004178818b1086) (w 0xbc6153831a8317 0xaee15d85090b11 0xbfa103c13f040d 0xf7218dc2b3026e))) (q (q (w 0x10dc24943c9885e 0x278c1ca85a287b3 0x2bc022886f066e 0x11242118649004e) (w 0x26cc17c836512ee 0xb6c2b9823d1206 0x155440043958566 0x2074181884487b7)) (q (w 0xc21fbc3db0aaa 0xc61ee83df091a 0x216c2ab8b9b1061 0x8bc17b864907f3) (w 0x10161818a5287ff 0xffa206c43707b9 0x101420687950dc6 0x11d41e683f705b6)))))) (q (q (q (q (q (w 0x2c8c3e343ff8606 0xe421ffc30307fe 0x2b6c0ca84dd05b6 0x20c43e3829f149e) (w 0x9642b480ab0062 0xf341fb85570ab6 0xffc3d781f9045e 0xc0c202879508ea)) (q (w 0xe463af808a8063 0x29e21fbc4e910c9 0xc9416843ff88a6 0xc9616d882285a3) (w 0x155c3d3822f1966 0xc5a202c8ab0ebe 0x51c2da84350112 0x1d7c4a189e28113))) (q (q (w 0x1e940d587a6862f 0x112c3d884e909ca 0x1df40a3849711f6 0x1ea42b884d7005a) (w 0x15643d080030f5e 0x1d64118830a881f 0xefc27287a50e2a 0x1df42b983ad09d2)) (q (w 0x1ea42b884d7005a 0x15643d080030f5e 0x2612185ccb3081e 0x2e8c2b987a517aa) (w 0x155c3cc87b10f4e 0x1e7c2ad85550062 0x21a424a430b8616 0x51c202843705a2)))) (q (q (q (w 0xb4604487af123a 0x1d7c1d684370231 0x1016280823f1432 0x24e43af83710d99) (w 0x23ec24a83ad086e 0x137c20287b108d6 0x1ebc16887a50a02 0x8bc48e81470112)) (q (w 0x23ea168c30b1156 0x1be43d886d1164a 0xdc62808589047e 0x10ac4348aa91801) (w 0x1ec2202c1470876 0x46425183ad1432 0x137c1b8875f080a 0x8bc48e87a50a02))) (q (q (w 0x2732185c30b1156 0xc4050437189d6 0x282202c7af0ab2 0xfc2044c7af0112) (w 0x56c24880dd072e 0x2ebc385439788c6 0x8bc5ce81af1412 0x6543d4879b09ba)) (q (w 0x155c3d383710efa 0x1ec416d85590f42 0x2242ad87990aaa 0x2e3449040898ab2) (w 0xdc628e819509ba 0x874411827b0ebd 0x1d4455818d038a 0x1c1435c83710efa))))) (q (q (q (q (w 0xb6c5ce870b0c7a 0x16cc3d885b50f5e 0xd3424789d287e3 0x9bc2a784d30652) (w 0x1df403a876b0a3a 0x18f438286b906e2 0x1ebc16d8b9d0e16 0x1df445584eb07e2)) (q (w 0x1c1431e86b906e2 0x1ec416d8b9d0e16 0x2242da87af0b66 0x1c52044cc910152) (w 0x9be03582330592 0x1d64164cae70fb9 0x1e94455891d05b6 0x15cc2ab87a70112))) (q (q (w 0x2a21b8c5550f62 0x136403c8a25032a 0x7ea1f8c0890f4a 0x1ac13781c302c2) (w 0x28940c683f10efa 0x1d6428084d900f2 0x1e942aa87b106e2 0x7ee2ab87a70112)) (q (w 0x1ebc2ac8a330141 0x2c2405041fb83f6 0x1264070803884df 0x61c1bf838506f6) (w 0xb8460085950b22 0x1014142826f072e 0x3863d780890b6a 0x3760a480dd0669)))) (q (q (q (w 0x38421a8c9d0142 0x3863d785b5080a 0xc2a0a4c56f0615 0xc6a0c3c7b10b66) (w 0x4d41c8426f931e 0x1d7c16f818685c3 0x9ec04487a5045e 0x13bc3be806d0806)) (q (w 0x3840fd84e50f4e 0x7ec04484030292 0x1084170414981c2 0x27120c3c14d0e62) (w 0x6ac22584950ade 0x14040c381530f62 0x2c243be87a70f3e 0x7ec26b84ef09ca))) (q (q (w 0x52404487a501c2 0x52623587b081c3 0x121c20180890615 0x1ebc21a80a0830f) (w 0x1e820c3c3e3030e 0x2a20c3c18708ca 0x6ae0a4844b062e 0x2614378886f123d)) (q (w 0x2243d281490ae6 0x24740668b1683f7 0x6ac0fd82e18f32 0x38417041ab81c2) (w 0x278c3af8aae83f7 0x112c04487a50ae6 0xf72170c0a90292 0xac460a4187830e)))))))) (q (q (q (q (q (q (q (w 0x23fc11f8523054a 0x137c11789e105b6 0x14042b988ab06e3 0x14042b9837086f7) (w 0x6ac05481870f3e 0x2243d2844b0292 0x1df21b8c79b0f52 0x1e7c1bd83711892)) (q (w 0x1e6c05482e1030e 0x112c04487a50f52 0x2820a4c1ab0292 0x5243d7818708ca) (w 0x124404480968293 0x108413740978292 0x25c3d785010ebe 0x53438a87310466))) (q (q (w 0x2243d2849502a2 0x1eba04bc79f0292 0x25c20180890616 0x28406e8404830f) (w 0x25c0c38581193a 0x2bfc20182d0812f 0x1f8a04bc0970292 0x1f4448e40dd80f2)) (q (w 0x7ec3af41499156 0x1df40e487d105be 0x1e9c03c807100ea 0x16cc3d885b50f5e) (w 0x61e04487a5012e 0x2e7c3be821d1911 0x3343cc82db032a 0x6340a4818710f6)))) (q (q (q (w 0x1d6426c8079144a 0x3842da87af0f4e 0x16cc3d880890f4a 0x72418d4089812e) (w 0x2262ab8088812f 0x14d2066c8770105 0x38603683b70746 0x26220c3c0711765)) (q (w 0x114c2ad879905b6 0x1ec428e80890f46 0x33458f41ab8aaa 0x2de2066c1ab0efa) (w 0x1ec422981ab85b6 0x22ac48e81950aaa 0x324404487a3019a 0xf342ac80a0819b))) (q (q (w 0x27dc16440a18f5e 0x1f7435f863d032a 0x9be04487a283f7 0x114c164c5590f41) (w 0x1e8c16d84dd035e 0x1ec43d381950112 0xb4648e877d0aaa 0xb42066c0cd0f49)) (q (w 0x6540d742d18aae 0x2a40d7c4dd05b6 0x1e8c2ab87a708a6 0x1e7c3d782d10606) (w 0x15543d8877d0142 0x83c06640a98592 0x13bc2ac87a10aae 0x1ebc050879f0152))))) (q (q (q (q (w 0x18f435c89548143 0x1a5c4378c928153 0x296a066c0a10ae6 0x1c12107c50109b2) (w 0x2a62d1870b0152 0x15c2168c0fb025d 0x11c08b42e189ca 0xf441f3884d0052)) (q (w 0x1a5c44b885907a6 0xf0c229847d0d32 0x45e1db8c00808f 0xc0e3d180890f59) (w 0x332185c5550f59 0x121416480cd88a6 0x156402387a086e3 0x4ec398842f0f3e))) (q (q (w 0xeb418587b106e2 0x45c3d683030806 0x334659404786f2 0x4f424287ad0606) (w 0x3361818403075a 0xb2406680470e29 0x27943cc40478f5a 0x2842aa855b0f62)) (q (w 0x45e038812a819b 0x1474478886f1785 0xb262258bb88257 0x1eb2181c0d30705) (w 0x48c366430b8142 0xdc616d87188247 0x147405485470d9d 0x21744c6437985b6)))) (q (q (q (w 0x48c29f437b90aa 0x1e52091c51d09b2 0xdd430e437f850a 0x16142c38459172e) (w 0x1bf445e8a9d0b46 0x15cc313863110de 0x996229826486eb 0x1fba02fc3bd00bd)) (q (w 0xdbc5f343858276 0x1e1a1cbc3d507a6 0x78a1d1c7850006 0x1d120f1c93f0172) (w 0x1ff43d68841127e 0x1ff4001880a87e3 0xf142058c62880b 0x25e04b8712881f))) (q (q (w 0x812208c22d0635 0x197a102c333055e 0x10cc37542af828e 0x248c5154333884e) (w 0x105616d82b305ee 0x89a0dec00d0379 0x2c043fd42278866 0x78e15c81e2883f)) (q (w 0xd7a102c0490409 0x2344101435f89b6 0x32659580c88407 0x243a043c13b010d) (w 0xf3c14c834509fe 0xf3e156885d061e 0xf441e98a491835 0x3dc00743d3978a)))))) (q (q (q (q (q (w 0x73450f442381f6 0x204401f8812884b 0x14cc22d896a807f 0x2d042e582ad047a) (w 0x30c44b83d10052 0x2a5455f8699018a 0xa620983c31506 0x17a214c5731309)) (q (w 0x10ac528405f8102 0x10be16d80a8885b 0x10f40ad82cf0929 0x30aa0adc82f0b6a) (w 0x122406b82cf876a 0x20bc2da876502b6 0x46440380030fee 0x466417843d0b6a))) (q (q (w 0xb3c249415b88ca 0x46421e814308da 0x118c22e8c2a859f 0x5a08cc119059e) (w 0x46608c815b0286 0xe720adc36f078d 0x18a441842cf88c2 0x13bc27288270f2a)) (q (w 0x1b8c4bb436f89d2 0x4d40a687470172 0x21fc3ca439d847a 0x1ebc1ce80ec878f) (w 0x1ffc03a82db03a2 0xe7401641d18062 0x74441384d913aa 0x20c441c80310ffe)))) (q (q (q (w 0x155c2ad87c705b6 0x20341e385b3108a 0xb61bf85590f2a 0x1d1c5ca83f90c4d) (w 0x30a461384990876 0xa0c3d7823d005a 0x211413e87c705b6 0x272c10541d18aaa)) (q (w 0x125c3a386e3077e 0xb40e88461085a 0x9f43e38555108a 0x51c55582830f5e) (w 0x309c219849883a3 0x7443ff82cf1852 0x3b20e8c1471556 0x51c0e885710686))) (q (q (w 0xd0e13e8b228417 0xb8441384ab1061 0x1554422802d1746 0x10cc3ff87af0172) (w 0x11a4613843b0e8e 0x82c24c849708c2 0x82e2ad87c7028e 0xb40d48ba30dd1)) (q (w 0x7440a380ed0416 0xeec211811e83a3 0x2d8c14f86e3076a 0x30406880cf0f8e) (w 0xb411785b3108a 0x82e0e8848f0916 0x82c0e8848f0781 0x28414180e68417))))) (q (q (q (q (w 0x33c4e2829285c3 0x28417082938506 0x82e0e8848f0416 0xa4e0a382930141) (w 0x6b426f82190961 0xc8c22b8459104e 0xca41a783ef061e 0x32c3488a8f00da)) (q (w 0x20341e1836f019e 0x2d8c150820b0fd2 0x18d442a802d045e 0x1f1c57c863b12c2) (w 0x16cc422829301a2 0x82e06981d10182 0x8bc1bc84ff06ed 0x18e441384dd032a))) (q (q (w 0x155c4188b9b0c52 0x211401682db06de 0xfb2016c1d10b66 0x82c01687c7028e) (w 0x2841418aee805b 0xc2016c20b005a 0x74401687ff0ad6 0xc628e81fa805b)) (q (w 0x2c220e8c4dd1451 0x10ac200420b886e 0x194c5e7429381f6 0xb442042e18c7a) (w 0xdde2ab884086df 0x1e541bb84dd1061 0xdde1bb883086f3 0x64e3f488390325)))) (q (q (q (w 0x192c117867104a9 0x64e0c9894911a2 0x234412681ad1889 0x2ec2e581930c1a) (w 0x9ac11e87e91072 0x64e11e81950cc2 0x1a4c0c981d904a1 0x12943ca81950cc2)) (q (w 0xe5a0c9c3c3047a 0x239c34981b30046 0x18b4317885b0c22 0x65446c82510c4e) (w 0x8e1e1823d094a 0x4f41d9860f0361 0x3041c187291396 0xde43ca836f1036))) (q (q (w 0x6c411880c6835b 0x29840d640c78366 0x216c42c826b108e 0x2cc5a980c70c16) (w 0x20e40c980230176 0x1e540ca83790fd2 0x1ebc11e8377094a 0x8e1e1836f1036)) (q (w 0x216c2e3864902e1 0x8bc22d82670c6a 0x58c0b4823d1072 0x31e3f481670b96) (w 0x8f425281950186 0xf520b8c7950786 0xd2c063830f0166 0x225c30881b500a6))))))) (q (q (q (q (q (q (w 0xca431a8639045e 0xde40b8812704d6 0xf0c11e84a5032a 0x5a4413884109d2) (w 0x1ebc1bb80230f2a 0x31e55282948047 0x29b20b8c06d17f1 0x1ca40298135045a)) (q (w 0xb6c1c180e901ce 0x6541bc8555108a 0x2104141879506ee 0x2112011c0c10046) (w 0x206c011825f0aaa 0x2102011c84106de 0x8e01187c70ab6 0x8c440836f1991))) (q (q (w 0x332443f40239082 0x6b614188408327 0x2b407e80f701dd 0x2c7c4628170815b) (w 0x21dc5a640ef81d2 0x2032077c1ad01de 0x3bc3ff80230ab2 0x58448240ef9082)) (q (w 0x140412c825b053e 0x5c61c380ec81fb 0x2f920d6c2330635 0x6c615282d716da) (w 0x9ba0d9cc910f59 0xe420ecc7310836 0x1882128c7310276 0x137c17783810a42)))) (q (q (q (w 0x942137c5770aea 0xf843cf41d983b2 0x45a14ac4030826 0x113c08bc799123a) (w 0x6cc24d86bb03b2 0xc3c1a383290e2a 0x24e41d6857f070e 0x1e8c26f830b0a02)) (q (w 0x9420ecc7ad0112 0x9ba128c7310836 0xa544c285890562 0x1ea418781d90df2) (w 0x24e41d7822f0366 0x1e8c26f830b0a02 0x1620ecc7ad0112 0x113c0da816b0086))) (q (q (w 0x45c24d819506be 0x1be411d83570bba 0x1aa4357861511e2 0x1c540ec8a5b0d66) (w 0x24e42bf83af0762 0x6cc26f879b0f52 0x2243d18251045e 0x10e18585010f5a)) (q (w 0x94438a814b02e1 0x1eb404487a30a02 0x1e8c14a89150616 0x296c18787ad0112) (w 0x6cc02186cd10aa 0x16626f830b0a02 0x23c402c81491965 0x6cc3d680430d96))))) (q (q (q (q (w 0x14840c884cc8087 0x45e02187a480b3 0x108420a414989d2 0x103c0538a948297) (w 0x2e5c4fa85f9078a 0x2d4434c82a50562 0x11fc4a3838512ba 0x194c1b840a78ae6)) (q (w 0xd8422341718e16 0x227413241b386b2 0xf820ecc6490ca2 0x13a418f834f008e) (w 0x22ac0c94047822e 0x2242c080470efa 0x1c52023c0530142 0x4d40a2885f0766))) (q (q (w 0x14044f889d50ebe 0x2243d180a10826 0x1ecc18b41178f3e 0x8dc3d884530106) (w 0x1e942ad87990aaa 0x1e8c0508413022e 0x15643d0879f0112 0x2f140c283d08107)) (q (w 0x97c38180c3112e 0x104c2b985d913ca 0x156c3cc8cb30786 0x1e8404487a30142) (w 0x10c023879f0ab2 0x11e02380830efa 0x1a7a041c3f50e61 0x30e09d82b30836)))) (q (q (q (w 0x52402184b70f49 0x185436b893909fe 0x8bc48e8195036a 0x155c3d384dd008e) (w 0x104c29d41179156 0xc3c18f879f030b 0x8ee04487a30142 0xeb41d98387069d)) (q (w 0x183444b823b022e 0x1e9c26e8195036a 0x8bc3d281490aae 0x1e8404487a30086) (w 0x247445580470ab2 0x11e0b889e48087 0x11c38a83870105 0x1e8c050855b0f32))) (q (q (w 0x10c2aa87b10112 0x1df2041c5590f42 0x2242c080830326 0x2a12021c0430142) (w 0x1c243d8889d08a6 0x1e8c05080cd0aaa 0x10c2ac87a10112 0x20e16d897c8087)) (q (w 0xf62044c2d90bcd 0x1eb2050c46b0286 0xae457640438086 0x51438f40cd8172) (w 0x200c0608a3700ca 0x20342a585b504d2 0x18e43838b9d10c6 0xd32032c2db0c9e)))))) (q (q (q (q (q (w 0x63419481c51116 0x1aec36884cd0fc6 0x1d443f84ef00ca 0x147416d81fb0f0e) (w 0x2d12032c49b09b2 0x1f603e8383019e 0x45e31882e11291 0x27fa02fc14100bd)) (q (w 0x9d412d407780ee 0x5c606580728293 0x8c3ff419395a6 0x15cc48b41fb901a) (w 0x94623082928477 0x1ca0d1c0270345 0x99658980e500c6 0x9be15c8421120d))) (q (q (w 0x9c2149c4330631 0x26d2025c04d0096 0xb440d404d8a96 0xfb42fd80ec852b) (w 0x13412742e184fa 0xa7c27f8a80809b 0x215442e894c85df 0x8f44b7430b8a02)) (q (w 0xc4368022862f 0xc6e11e836c8633 0x140442a885d14b1 0xd2e22d8448863f) (w 0xa5a1abc23306d5 0xd942248977004e 0xab411e8261000a 0x31401385ca86cb)))) (q (q (q (w 0x9341278c6b08b6 0x18c44ab826b0d26 0x8f413080050c7a 0x5c6067817086d7) (w 0x2e4a019c2db0065 0xaac53f436d82ba 0x114064436f8172 0x97c5d5886c8193)) (q (w 0x127438182ad112e 0xf0c130800513ca 0x324133425f8826 0xbc2064c23d04d2) (w 0x9341308005056e 0xdec009830a856f 0x16aa009c85d0a02 0x1431e811703a6))) (q (q (w 0x191a178c23d04c2 0xc2e06780cb10ee 0x151425683b117b1 0x22bc3b782190a8e) (w 0x21bc42a86d10faa 0x193c27a85250a46 0xbf453786490c96 0xb6c1178261000a)) (q (w 0x172c3b782cc8433 0x2bc324804510de 0x240c224816f02da 0xaac174817705f2) (w 0xbb409740458276 0x1fc52f412f811a 0x3a0bbc12f0236 0x311c3ca400f802a))))) (q (q (q (q (w 0x32b4215800e802b 0x6400742cd8876 0xc444f58984801f 0xda42a24019883a) (w 0xadc13542e98962 0xade11e863d0c62 0x3a019c2ad0065 0x48416642fd88be)) (q (w 0x2912090c5b302a6 0xda6517815390e2 0xe545158107049d 0x35a1bbc2b3047a) (w 0xb6c4bb40d78b6a 0x87c0074379847a 0x16d421a80d7044e 0xc142806481af))) (q (q (w 0x16e42ac855b071a 0x87e2cd8caf1102 0x222113c1950539 0x2c643c2408985aa) (w 0x25e1df8096853b 0x6021bdc32118f5 0x7e4021418183de 0xebc228847c83df)) (q (w 0x3d623880f483f3 0x2c212cc2590085 0x77c25640b188e2 0x155c3c941df8a0a) (w 0x155c3c643818f1a 0xe1e3cb85b70a3a 0x16a07ec0fd0085 0xe0a02dc5bf0bb6)))) (q (q (q (w 0x17419e831d156a 0x4ec39783590aae 0xc762ac813d0e26 0xa2a19ec5011229) (w 0x2adc09f801507fe 0x2ac3c287950826 0x22ac18e85590f0e 0x8f4252815c86b3)) (q (w 0x34455f877f1726 0xf0c3c787810182 0xa4252836c8723 0x39a014c3c3047a) (w 0x1dfc13e8c5b0722 0xab40f185d30052 0xd9c3c7878106b2 0x1e5420985570f1a))) (q (q (w 0x15643c380ab0f0a 0x85417540ab863a 0x5743bf803b04fa 0x174c62d80290722) (w 0x1e3c3c082ad03c6 0xa620985570f1a 0x217a01dc2ad0ba5 0xcf210ac3b10a0e)) (q (w 0x1a4547871309ae 0x1e5a034c3f70f16 0x1adc3818bcb08e2 0x14426b818d063e) (w 0xe9c2258063069a 0xe641cf83f70f16 0x191a028c5570f1a 0xf7c1878051015a))))))))) (q (q (q (q (q (q (q (q (w 0x100c3ca830b00d2 0x2ccc1cc839f08ea 0x251a028c0ab07f6 0xf72034c575080e) (w 0x97c0fa405180a2 0x3d43cb8573070a 0x1e5402887850896 0x1462ac87870156)) (q (w 0x1e5420989b10f09 0x22dc564809c815b 0x27603f811503da 0x191c08ac27f0a69) (w 0x1fc04e811b01ee 0x4ec397805d06c2 0x4d4028808f07ba 0x2ad203fc13d0e26))) (q (q (w 0x1fc17380b1022a 0x1d34156849d0f2e 0x1dfc0478361015a 0x1cbc3ca85590f0e) (w 0x1c4c09a82e10276 0x2b0c55a407f827a 0x4d403f88ab01ce 0x191a03fc13d0e26)) (q (w 0x1c4c09d872f00ba 0x6cc1038115027a 0x11d41b0808f00fe 0x1c4c09d872f00a2) (w 0x97c145405d827a 0x1fe3c3855b0efe 0x2ccc1e4813b0f0a 0x1e5409d872f00ba)))) (q (q (q (w 0x1fa02ec5590156 0x2ccc1e487850206 0x316c4488ab680ff 0x2e4c034866a811f) (w 0x10c15682150052 0x40c3c78781011e 0x2f1434c40298712 0x1bcc2b980a708fe)) (q (w 0x1e3c3c080290f2e 0x1fc3c385570f1a 0x156402880ad00ba 0x6a014c7950156) (w 0xa642bf801b9156 0xa743c5850109b2 0x1a6434e885d0da2 0x1462ab878d08fe))) (q (q (w 0x85448a82ad0035 0xa743c5850109b2 0x2ad200dc5570f1a 0x22ac07680e71472) (w 0x6e62d801a811f 0x18741b289fd08b5 0x14400d844d1726 0xe243c3878f0f02)) (q (w 0x316c04781110efe 0x2ac03f81030f0a 0xa43ca80ad00ba 0x21c4465401b8ab2) (w 0x15543cb86f3145e 0x6c2ab878d0e5e 0x30a014c7950ab2 0x61c38981c90766))))) (q (q (q (q (w 0x6c39780291156 0xb14021401b8f2a 0x1460ba80428053 0x10a02ec2830085) (w 0x96c021407f84ae 0x29e13b8042813b 0x10a055c25d0085 0x9d402140ad82f2)) (q (w 0x4460bd80428163 0x10a08ac17f0085 0x91c143411b8306 0x5e6163804282eb) (w 0x10a0bdc2bf0085 0xb04021417f9336 0x6ce12381d68307 0x10a0ebc7750085))) (q (q (w 0x288402141ed8ef2 0x81e52f804283eb 0x10a0dec1bd0085 0x2d5c02141298252) (w 0x13e027804284af 0xfc212dc2471629 0x3bc0214247848e 0x5260a4804281df)) (q (w 0x1fda021c1770085 0x2c720bbc7fd0aae 0x14740ea425d847a 0x7cc30541d58936) (w 0x22e159808a84eb 0x9de0bb8003100d 0xc3213fc1ad0e4d 0x29544614283876a)))) (q (q (q (w 0x140442e8bb7182a 0x5ec5018206850f 0x10c097817a840f 0x4be20b82148087) (w 0x136468885d0099 0x7540e781df071d 0x23c443786ad0da2 0x66437886f70df2)) (q (w 0x147424d84d90852 0x2c6441241998ae6 0x210c4208199039f 0xe241f188350f8a) (w 0x158c2b3882f0abe 0x10d4201800f0ab2 0x6661ee8433084e 0x64e4e2819301cd))) (q (q (w 0x2872011c0030045 0x148c19b41d58572 0x8f4155844883bf 0xc616d8030842b) (w 0x1e1a14ec55b0f71 0x155c4038caf0062 0xa742aa880f100a 0x54c5ce42bf9016)) (q (w 0x152c5908bc882a7 0xb1616d80a90583 0x18e405486bb1791 0x2a616d86830a3a) (w 0x1e1c0ca84dd1176 0x2e8c02e8557100e 0x10ba163c55b0f72 0x147414e82e1832a)))))) (q (q (q (q (q (w 0x2034407857309ba 0x1e1c16385b50b66 0x202c15f8557100e 0x203420f81d6858f) (w 0x203c2b887b90b6a 0xa142aa84eb0ab6 0x155c40382bf058e 0x16042dc81d79016)) (q (w 0xafe40588810b36 0x202a044c0890249 0xafe15f81259176 0x203c10f81bd1009) (w 0x202c2ab88070aaa 0x24043d941bd879a 0xdbc4028739046e 0x201c45d82db043e))) (q (q (w 0x200c1e6880b0aae 0x20340de823d03ae 0x19440241bd857e 0x1fc42aa880f1632) (w 0xa142ab8807037a 0x196405829d1016 0x200c1b889a10c91 0x1943c3819503ae)) (q (w 0x6f64058557100e 0x202a10fc2431791 0x137440342378ab6 0x1943c3880b0aae) (w 0x914198844e853b 0x248402a80570a9e 0x216c478829d14da 0xdc40de864908aa)))) (q (q (q (w 0x8dc3dc819505b6 0x200c2ab88070f9e 0x1c7c116813503ae 0x203c0328787028a) (w 0x49202bc80b0aaa 0x8dc3dc81950152 0x1e1c4058557100e 0xf3c4c8412580ca)) (q (w 0x6f6209803b055a 0x155c40384dd0249 0x19603287871016 0x15c07389c51201) (w 0x15e405806500ba 0x150a032c22318d9 0x49628e84531512 0x22320ebc6530821))) (q (q (w 0xad2111c4530a3a 0x134431881970322 0x17442c386b70dfa 0x64615c851d0ae6) (w 0x216447889fb07cd 0x65e228851f0656 0x1e4a11bc3b7001d 0x1e4a122c7890036)) (q (w 0x22ac0c3429d8aaa 0x28dc17c87130556 0xad609d829d060e 0x2aa15fc2830925) (w 0x15643c942c7822a 0xdd437e897e85d7 0x23a185c5730c62 0x156c0a3877f083e))))) (q (q (q (q (w 0xa2c3c985570f1a 0xa2c3c9408f8f26 0x23c06b802c861b 0x156c3c9408f8f26) (w 0x1c2c32982b481af 0x1e5c2ab878d159e 0x23c3c482eb0de6 0x1e4c14e80d7060e)) (q (w 0x35c466872e81af 0x1e4c04787890036 0x1c4c02e8186811f 0x1cbc4be8a370556) (w 0x2b3c38588cd0ca6 0x112c2ab878d05b6 0x1e243bf8793011e 0x10fc07a40d79466))) (q (q (w 0x35c3cb83dd011e 0x68a06bc7930ab6 0x24d4576824d06ee 0x1c140cd863110ba) (w 0x212c49d870b0e06 0x1e3c3cb83070ae6 0x112c1758787079a 0xab42ab878d011e)) (q (w 0x8f406b87950f26 0x156c0f785550efe 0x27a410740f58f26 0x2a743818855090e) (w 0x3d42d98797070e 0x23c225801b0f12 0x155c3c680d70f2a 0x2c643c5408f8f26)))) (q (q (q (w 0x2ac40e4408f811e 0x1dfc20f83251156 0x104c3c4855b029a 0x217451584210e5e) (w 0x23c3c28a2f0e06 0xab4455825881af 0x1e4c06b80f5853e 0x126024819c81af)) (q (w 0x35c01182eb0f0d 0xe04186808f0f0a 0x112c12882be81af 0x1e4c00d87890286) (w 0x35c175808f0746 0x51c04b84928287 0x10842c386fd0ca6 0x15cc0a1872f002a))) (q (q (w 0x6c3c4829d0f2e 0x1e1c1d180230f26 0x1e1406b844b05d6 0x97c011401b811e) (w 0x217407a8a2a812f 0x6c20189ff0e06 0xa2c2b985570f1a 0x23c3c280230f26)) (q (w 0x225c42e83d281af 0xc1a07ac0230786 0x3d438188630ab6 0x155400d8403093e) (w 0x155c3c680230ae6 0xa2c06b845908ae 0x6e04787850f26 0x6c06bc5590f0d))))))) (q (q (q (q (q (q (w 0x12a41a2401b8f26 0x104c15682991322 0x13641c040f590ba 0xa1a0a1c01b0f16) (w 0x1c0c112822b054a 0x2a744ef836904c6 0x8c28080790a3a 0x329c19f81528337)) (q (w 0x642ad877f060e 0x1e5c2b980790336 0x126c0a1814d0242 0x1e3c3c985570f1a) (w 0x8c00d878b0f02 0x1e1417587870786 0xbac1d18245011e 0x3741454143811e))) (q (q (w 0x1c41df83470652 0x6b41078713061e 0x1bf437b86530d5a 0x1e3412280150b12) (w 0x108428087930aae 0x6c3c580030046 0x50c397808f0f0a 0x9bc5ca401581ae)) (q (w 0x239c1eb85510a92 0x543c9401b9376 0x23e19c83a8802b 0x40206bc7610fc5) (w 0x37628e88f110de 0x203a080c5750755 0x12120a1c8010006 0x182a09cc3b30272)))) (q (q (q (w 0x36c03940dd81ba 0x6e05c801a81b7 0x520a9c1c70029 0x61401141118222) (w 0x1860308014830b 0x1ef20cdc57303a9 0x1bd400a419d9632 0x70c00a41a3995e)) (q (w 0x29601380a48387 0x2c8a0e3c557100d 0x5fc17241c98162 0xbc04e41d58096) (w 0x344058813501c6 0x7544dc86d283df 0x83e00680b101c6 0x1c84122c0b11225))) (q (q (w 0x7bc107873b026e 0x7260e4813501a2 0x4d407180710601 0x83e05880d10392) (w 0x83c12281d50265 0x4d40e4813d01c6 0x7bc068800d0162 0x19e0338c3a8267)) (q (w 0x19202cc4dd00b1 0x155c179406589ba 0x136156804c8393 0x10a0eac3b306ad) (w 0x50410340438282 0x1e0b3800683df 0x6a103c50305d1 0x8f41ae401b8572))))) (q (q (q (q (w 0x9161428014841f 0x14400a42518ae2 0x97e275801480a3 0x52131c4ef0029) (w 0x139c00a426f89da 0x8d611a8014850b 0x520ddc1bb0029 0x1d400a406f80de)) (q (w 0x1ae035801480eb 0x52056c0ad0029 0x9cc00a427984f2 0x6860d0801484e7) (w 0x520bec17d0029 0x70400a41c5838a 0x6960d481a4802b 0x13c20c4c1a90311))) (q (q (w 0x6a40ba41c18352 0x64626e819082eb 0x6a604b82b30939 0x1de38486bd00ed) (w 0x92a145c4130531 0xc8c641424b921a 0x2c1bd429d82fa 0x35606a80da854b)) (q (w 0x19ac30e8297041d 0x16242ba850701b7 0x1a107c2ad0b0e 0x1a4c552822705aa) (w 0x18b442d861104ce 0x1e0ca823d0c4e 0x21bc5678a670255 0x137406e81b48257)))) (q (q (q (w 0x69c0e140dd845e 0x24403941a782a6 0x4b409880f701f2 0xdc06881a68123) (w 0xf8c0058c7b1652 0x98c03a82450aae 0x91459f80e88017 0x272005c00b00ea)) (q (w 0xc3c1918855007e 0x9b463d8a630c6a 0x30459f80cf0196 0x1eec0ca82db01d2) (w 0xf8c2aa855b103a 0xde00585571026 0x204400580310ea5 0xfe2ab881309d2))) (q (q (w 0xdc01f80d10f75 0xb6c06e403781d2 0x1eec0ca8555103a 0x204c01b80530ab6) (w 0xcda01bc00b0aae 0x129433d80bb0166 0xab418b8a2b17ba 0x1fcc01183c30ae6)) (q (w 0x1c2c10488111632 0x217430886bb12c2 0x18e431d863d11a2 0x8f440a89210c6a) (w 0x9f43dd819500ba 0x155c409800b006e 0x1474185400b8ea6 0xfe088809c806f)))))) (q (q (q (q (q (w 0x2a2005c00b1031 0x12b2054c4dd032a 0xa0a06ec50f02da 0x3e624b8495084e) (w 0x57c07c846705f9 0x184035807281f3 0x5e4028807e80c3 0x2c401405184e6)) (q (w 0x9e01380888263 0xa72044c32d0995 0xc4430b416d84de 0x19ac283858882f3) (w 0x2220d3cc110202 0x1b742a38be70a3e 0x4042c485870a0e 0x22642e84131322))) (q (q (w 0x18607680cb00c1 0xb1a065c0751295 0x65410f40298052 0x87e20b8a408413) (w 0x21cc1be806700e5 0x27c108817b03de 0x4fc040805f0146 0x3ec021405f80e2)) (q (w 0x7ac5da404388de 0x7c37340678422 0x8f41c540018002 0x6f415683a4803f) (w 0x7ae1538a4a81f7 0x54a08bc2ad022d 0x7be035826f02fa 0x84609e83030e4d)))) (q (q (q (w 0xb6c17c85ed0191 0x13640e740c986f2 0x314c07541cf905e 0x99e2ad87b681d7) (w 0x4aa08cc1191025 0x21616d885b010a 0x3fa095c0a90e65 0x1f1206cc0c101b2)) (q (w 0x157c42140ff8ace 0x20c420987f684db 0x19bc024807684e7 0x22742bd85050402) (w 0xf9404987db0d2e 0x136428e8483111e 0x12fc0c085188093 0x5b2049c26f03de))) (q (q (w 0x340bd406b80d6 0x5ee006818282db 0x13a0c0c00d05c9 0x34173404f801a) (w 0x24600680908307 0x10a02fc00d00bd 0xdcc03d400d801a 0x4340878291004a)) (q (w 0x89432585fd05f2 0x6c19389bb0466 0xaac41a89fd0dda 0x141c10440259082) (w 0x7ac2c385890202 0x18c435b86fd0576 0x1f943e2825d064e 0x20a021c4dd0572))))) (q (q (q (q (w 0x9b415580850c92 0x9b203dc82f039e 0xf8c03d87fd0192 0x206407f82ab0276) (w 0x8843fe407b8e8a 0x20943258b1911a2 0xaac09d831b1222 0x1ee2b1807a810b)) (q (w 0x11941c98b0b0e4d 0xde44208335026e 0x1ff405c841f01b2 0x1ec13682ab0332) (w 0x23c41740c98e8a 0x3fc03d80c9011f 0x32611e824680f7 0x36603d8075137d))) (q (q (w 0x394031882d0fcd 0x1f1409f80639626 0x210c06c80a901a6 0x158c417855f00f6) (w 0xd1401382f880f7 0x1a8c34c86530ba2 0x9e15689fd090a 0xb6c15681170e9d)) (q (w 0x66c44980cc81b3 0x3fe037811c819b 0x954493828d04e9 0xb8c33081950a0a) (w 0x156403d410d9052 0x182c15081f280f7 0x8f4054810c821f 0x125416181e4821b)))) (q (q (q (w 0x2584423411d8932 0x35c03b85490337 0x219a0e7c4530656 0x319a0f7c32b08b2) (w 0x1de06b80770a92 0x35e0cb83af1181 0x28617d82830141 0x49a0cbc5d705fd)) (q (w 0x230a093c23d032a 0x7dc653817901ba 0x37647884d90936 0x18d431c86bb0111) (w 0x2cc37a84dd06c6 0x5e620985d30176 0x5744c8863503a5 0x174c05d8b930d1e))) (q (q (w 0x1144226823d0826 0x320c0b082b683e7 0x162464b86fd0646 0x2ec271850701c6) (w 0x20bc41281f30166 0x1f940bc86f50ba6 0x1ec4058581106a 0x15dc19d41f38826)) (q (w 0x1a24340830906a6 0x2d4c0c780b30176 0x28140bc884d0dea 0xf0c11e858b0a16) (w 0x8f402241798826 0x23343a2404585b6 0x101458c8825008a 0x114c41a87e51082)))))))) (q (q (q (q (q (q (w 0x80603d880b1086 0xc5c12680c50149 0x1c2c04b863102e6 0x80415689e51582) (w 0x210c229823d05b6 0x3a204bc07b1016 0x1f14068807504f2 0x136c0f44201812e)) (q (w 0x1064204885903ba 0x192c0ec85510806 0xd6c18287e10c92 0xaac09d8453045a) (w 0x7641c1872683b3 0x257c3fe8b19104a 0x1ec4058843106a 0x25c3e280d10402))) (q (q (w 0x77631180e483b3 0x18e09f80d100c5 0x25c3e281d90e8a 0x854635845a812f) (w 0x1874325829711a2 0x8f409d828f1726 0xa6a0ecc451089a 0x410741e9843e)) (q (w 0x45c42e853305b2 0x1b5c36686150c62 0x611e82ad045e 0xc5c4a480a50695) (w 0x216c46881d3003e 0x8f45c586490c96 0x8e40ec4117855a 0x1ddc328816f113a)))) (q (q (q (w 0x806155823d05fe 0x76430e80b50495 0x114422682ab047a 0x31c142882e816b) (w 0x5840578015802a 0x252412781ff031a 0x18f4318836b12fa 0x2d411c86a30ca6)) (q (w 0x1f94100821d0456 0x8f403d880b106a 0x76615580750f8a 0x52100c9b108fd) (w 0x6340cf821d02c2 0xbfc4a48c6b03fe 0x18c41b5885912fa 0x1a8c34b86530c7a))) (q (q (w 0x1ec40588350fca 0x8041558075047a 0x2c6441287c503b2 0x26c01e805a802b) (w 0x120405780990216 0x23442f2889d049e 0x192c327865102de 0x8cc1d982ff0eee)) (q (w 0xe8201ec2ab047a 0xc8416985ad0736 0x1bac0608c970772 0x96c42085bd114e) (w 0x2334220813f05f6 0x11d403a80150e8a 0x210200ac7c5012e 0x2145788745119a))))) (q (q (q (q (w 0x2c6441287c5002a 0x116c2bb8924802b 0x38202dc61d1186 0x96c3758c970642) (w 0x1c9c3a2844105f6 0x5409a813d0276 0x248c1074015812e 0xa6a042c2ad05fe)) (q (w 0x9bc1d881bd0c96 0x8942268825004e 0x2ec4fe8451010a 0x1ff401184130076) (w 0x1ec40587c5002a 0x7a2013c7e5106a 0x9c07a864b0d32 0x11342288085044a))) (q (q (w 0xec05d88350fca 0x8c20987c513fa 0x1ec40580150ffa 0x89414b861a804f) (w 0x251c3f08ad50aee 0x8bc042409993fa 0x27f404c8451004e 0x2ec15688350fca)) (q (w 0x8c20987c50076 0x543fe807b1016 0x1ac64b8382804f 0x1ab406e8ccc810b) (w 0x140414586f10dee 0xf0c04b88350fca 0x543fe87c50046 0x1ec4058451089a)))) (q (q (q (w 0x26e06089128133 0x2094042817503e6 0x8c09f82ad0132 0x202c3fe87c50192) (w 0x9c09e872700e2 0x26603d8015080a 0x9c09e80850e4d 0x21603d8015080a)) (q (w 0x1f6426385750cd1 0x3140ab836b02aa 0x7e423e86fd0dee 0x1a64145884d12e6) (w 0x8f407a85010d02 0x2ec05982ad0786 0x2be01184130076 0x2140ba809b02f1))) (q (q (w 0x1f9404c80af104a 0x8c09f82ad106a 0x1ff43e284050192 0x1c9c03d880b002a) (w 0x25c2b08027027a 0x6dc0208202802b 0x2514368820704aa 0x192c326864f10aa)) (q (w 0x8bc09d82ab1222 0x1baa013c16909be 0x51c167811302be 0x10451985b68083) (w 0x8a020c0151032 0x210c02087fd019a 0x1f14042c07b1016 0x325c12d40978e8a)))))) (q (q (q (q (q (w 0x20640a38b090133 0x6ec1a7409b802a 0x325c39383210546 0x194c12d80ed035a) (w 0xccc24582990dfa 0x2094280809b0806 0x210403a80f91632 0x20643a281470212)) (q (w 0x3fa04dc015012e 0x4dc412872704de 0x6c0128501061e 0x1ff405c842105ea) (w 0x25c08488410136 0x5440c8745028e 0x23b2012c7c5047a 0x1bf40d34097992e))) (q (q (w 0x1ff410580968137 0x26204bc0151032 0x5440c814d00d6 0x9403a80970006) (w 0x96a035c07b1016 0x2be00a8819029a 0x326522891915ed 0x1a0420e840b183d)) (q (w 0x8c1e1804d0076 0x25840808c1e809b 0x18d431d885d109e 0x25206ec0230786) (w 0x108c168811f0366 0x5c004814f0dd6 0x2600a8819029a 0x31ac1f580c70409)))) (q (q (q (w 0x1bf4378863110b2 0x100c16682990712 0x9ac13482d30012 0x1f9402680b301ba) (w 0x33c00183c3106a 0x210c2358c97003a 0x140405780c10192 0x8c156806b104a)) (q (w 0x202c0128075012e 0x20643e2823d00f6 0x108400d4009802a 0x6e13c8b22802f) (w 0xc8c0be80b70125 0x6c004401d84de 0x1012004c0151032 0x238c51e401b886a))) (q (q (w 0x2c643fe402585ee 0x1012035c825009b 0x2143a240418082 0xa0c00881dc810b) (w 0x20640a380d10926 0x4604287c5002a 0x12642db82930809 0x1ec0a381e50776)) (q (w 0x4600880151032 0x15cc2c381d70df9 0x100c00d88410572 0x2403d87450022) (w 0x1c9c42180151032 0x5d44e280988023 0x5440c814d0012 0x46008801b80c6))))) (q (q (q (w 0x20ba020c07b0081 0xd3c19484e30322 0x239c1eb830f068e 0xf0c05c84211376) (w 0x1bd44128b190ffa 0x1d1402088410572 0x210c00488350fca 0x20641df807b1016)) (q (w 0x6c0088071002a 0x2bc4376806a8023 0x51c0848841026e 0x8c400880151032) (w 0x1063a287270012 0x138c41785610085 0x1ff400b830f069e 0x100c57888251632))) (q (q (w 0x1d14004846b1616 0x4244208071077e 0x4440c804102a2 0x3b2004c01b002a) (w 0x460a2806f048a 0x65a00ac07b00ad 0xec42818153043a 0x2d4122826300ea)) (w 0x20a408682ab09b2 0x1f24400818b1632 0x8c2298833107a 0xbc557000a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,502277544912932248706207402512549404909609),(1,16979255381),(2,1491011),(3,93393430738892324237385769),(4,2031669),(5,15033172055),(6,1148538312039997492),(7,14631420108),(8,16711295016),(9,15385543892920852848700),(10,704565),(11,42208039636810042810014150693734318109),(12,4612235513112969232461),(14,76170776257918477337141288),(15,11363757329598632009769),(17,8322211925),(18,4686036005152948191280),(19,3726679198236229836829),(20,125905692500020),(21,140203236384913),(22,138555177050236),(24,572013784303329321),(25,572025875844210708),(26,10134519862),(27,6267579042081187684208907964088373),(29,563000536660877332),(30,16783471073268793798497380962513690641),(31,125906429837352),(34,2576128493481046681453918389968925),(35,38388006895679899986894865),(36,21103644623549703608238214155182866464),(37,855785096552194183),(38,16644874324),(39,1153060607593136180),(40,1139511322648936488),(43,1753174),(44,1612345298024521769),(45,170158797699029966205144363584085859598365),(46,16711622708),(47,77076695769295367162699828),(48,101165808410664),(50,1657381293090267177),(51,97317853192233),(52,4612122919274396745760),(55,9731907624),(57,9798992004),(58,1122344),(59,38387232159458101148966982),(60,1616862093603823717),(61,1761333),(62,1026907036435193956),(63,103366442385460),(65,11806488217657130016797),(67,58492522500078277034101282820262797341),(68,567650473512495455160381093440062635524100),(69,4612172457767430520861),(71,136354543100006),(72,67102393526067036201074820),(77,1069699882210873852523507630140),(78,12349374516),(80,140202833780893),(82,3099219652964123844614),(83,136901614297140),(84,572013781216305193),(85,12617809972),(86,90718635196456),(88,12416639028),(94,14906410433264178659360),(95,3099179116718851145732),(97,563003285104361501),(101,15101001768),(102,4686035991408583024669),(106,12282159236),(107,31435871776160389450555424),(108,4686035995256873721897),(109,1182062011631151234645120292689467393502969860),(117,828744803935289360),(119,16912449588),(120,31133049908330788611571716),(125,574473393843712299398093774896),(126,6788964825710163886132),(128,1711436583985127484),(130,1819512527667970077),(134,76775276074680202568310825),(135,735367516901888012698054393897),(136,125905154768936),(137,17181712591),(138,125905692565556),(139,67128549350808293604823217916252258332),(140,1139537160098857056),(141,125905155432500),(142,77380403085357849851429024),(144,1148554809277939869),(145,4685959440113609506864),(146,2576123542325352440744480675856416),(147,257522661221262924919771308054),(148,633902378285772162791220944948),(149,55011880748630405911224348),(151,563003284903133216),(152,15034138720),(153,12281348129),(156,1585320401322614801),(161,1144053407936053374),(164,12282265652),(165,4686035991408582983709),(172,16711606429),(173,1711436586065436741),(174,14647097636781151133702),(182,103915527053364),(184,1237124),(185,4685909891718528278550),(187,14227914836),(189,139100905914420),(191,12349448244),(192,12819292332),(193,17114325164),(194,1531277205459083332),(195,1507473),(196,1026915284114505769),(197,139649050722388),(201,1507488),(203,3984965138267001716768),(204,15101255893),(205,15827770339336567537743),(206,117110202990646),(208,100617059360808),(209,9187491927349770289205),(210,1035923583015108649),(212,38388006895682650913808439),(213,4685936921015491158054),(214,175930249289745),(215,572013783833567273),(216,572025879401029680),(220,53332488470545),(222,126039077015468333349904437),(223,4686036001307275018281),(224,1117020816129425449),(225,8560118003803140194344),(226,8560118009300832550952),(227,136903559790678),(228,17047543871),(229,307041168527758110209454997532),(231,38387232159458101350293583),(232,13577375654783446548521),(233,11437373169107428777991),(234,53332622671889),(237,932333093527847048),(239,21104030009140724628161822016833372164),(241,68725181423645),(243,13577299091387939422253),(245,1711436584052023349),(246,16711450676),(247,4686022490507453284431),(250,125906363392052),(251,15237573608719084118071),(252,1585320401323089999),(253,138552828133500),(262,7637731257222756966536),(263,4237311746518416007382332753117949216875184132),(264,136353871044641),(265,37782953658532082238308398),(267,16644497510),(268,314468205776475773916842106912),(269,1148557008503054549),(272,1387155418165714973),(273,38388006922706997792661536),(275,1333122118241820708),(276,262474421489161483201370275844),(282,97318524297256),(283,119860794851473),(285,4686036004055584063548),(287,4686036000205011607600),(289,33551491928950896100589612),(290,16711622696),(292,1022594089789506725320602665047),(296,140754200363048),(299,140754200363060),(300,12617973812),(303,136904835899432),(305,16712015912),(306,10738647186),(307,136903425425462),(310,16644759678),(313,9298194957618987671645),(315,1139537163924963430),(316,12416639016),(317,123707407442056),(319,1441288229865103389),(320,1720444883556851799),(323,567611759361752436411184634296069907660844),(324,14906410421715883786269),(325,14020088505352818696245),(329,15101239501),(330,138555176222816),(338,8560325195777566638213),(340,3984960646211910934569),(343,136904298651784),(350,12987079838376621506589),(352,38387933167259749374681126),(354,4685968447862754172966),(356,14430027871),(357,14056914439506230026281),(367,4686036001307274739760),(368,38387896273771601955577897),(375,1148557009911390269),(376,71946615422696261450314445896686911492),(393,876646),(394,4058770141607283441705),(395,1387177408398270484),(396,1531277205459083284),(411,2535563671855190644012429787316228),(415,2576175536713622981926657091674158),(416,140204376399913),(417,16711950519),(425,589386673542727774707744133008072867201028),(426,15101288661),(431,32644797613767974040444964),(436,4686036001307275018300),(447,1135044007711178792),(449,1228945),(453,11363757328498919055401),(454,1139528367697477686),(458,38388006936194704312893469),(484,14698586269),(493,136903425769556),(505,495453140125728785),(510,136899667673116),(518,15101239453),(519,15385147559110341468186),(527,572025879065452597),(530,138551150108828),(544,14295867549),(594,3800421137435417001991),(645,28412966863738020437475350),(661,125732122554547016065908743),(666,936835043887792261),(709,28412966863738020437499911),(711,141304224456893),(722,7748194942240954539450896461873196),(724,1117016417478754461),(741,1823994134176776196),(751,136904499298358),(764,3318043),(771,1187863),(778,3547433),(781,1783483730447679532),(782,14942340130748496445506),(786,16913375373),(795,3137847),(798,3547447),(800,108202698242202934377373737),(809,3547457),(813,8560316187473632854087),(841,1396163716931960851),(856,136904633729126),(860,3449191),(871,33249445004553216239992870),(872,3481969),(878,4612176960270029594628),(883,51177427936563469212387987541813526534),(886,4612068853535994019869),(887,136351724003460),(904,38388006882169101574660118),(941,14130701413602044952646),(981,11363649245956354228265),(1009,1612358492500041798),(1013,202317321011248),(1041,4686036001304657494064),(1059,12618036870511105556559),(1070,3416445),(1075,38387896242240905932324934),(1077,15101255864),(1079,3383679),(1082,116558367064148),(1083,1745029),(1085,123707407384712),(1090,208915598884909),(1099,3416405),(1107,140204377366732),(1109,12415565864),(1113,130307430326444),(1116,1860020734655873062),(1125,14020097521897922011165),(1126,16980287645),(1146,136354743525417),(1147,136904499511396),(1151,38388006954236044078727216),(1160,175925887311904),(1162,486445940870971409),(1165,1121512867863625780),(1166,136901613240372),(1170,563017030140674077),(1171,3726512548007385571366),(1172,11843278096073809510408),(1180,1657384043480219689),(1187,37783433305411993916112928),(1188,1387141674270367780),(1189,15101001864),(1208,1026920778988101686),(1219,3121493),(1224,15385147560759206117436),(1240,1744989),(1244,10537320595),(1250,12349341829),(1256,12349317270),(1265,1720444885033271351),(1278,68725651120160),(1291,1035944471051493460),(1297,1445725306757038142),(1301,1711437685778513980),(1303,1720444885033345118),(1305,16980386005),(1335,4685968442362444513312),(1350,15237433991081509568534),(1357,14647034586384019038212),(1381,16644497534),(1383,1720444883556876350),(1384,33249297399069380650074144),(1400,68726255165481),(1403,1396185707164614678),(1419,123707407442070),(1420,1876181),(1429,67),(1443,421967749342159458715783104809592705564676),(1457,4685743240939995267094),(1461,2576128491667288936085707345477676),(1465,16710942774),(1472,14093884489946423287870),(1483,1819524075560099884),(1489,140754200338616),(1493,462799306899207946952516221462738133770261),(1527,208915598762037),(1534,208915598770235),(1537,1387137825308483604),(1546,2535563671855448907461402672087084),(1577,10804756496),(1589,1387164214124494893),(1600,139648111247486),(1611,16644235396),(1613,9482765992151152566436),(1617,1135034664815665316),(1636,141304157642976),(1638,17114792038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20cc58c8045103d 0x1403d882b04ee 0x1caa00dc0090aae 0x2c6440040118022) (w 0x1062ab80a9021a 0x242ab801b1061 0xb6c51180828037 0xf441440438a3a)) (q (w 0x10c40080111632 0x10400280090556 0x2400b80230036 0xd40744011802a) (w 0x98c1228075054a 0x443db819d004e 0x54011855700f6 0x209a008c13b0012))) (q (q (w 0x155400440179632 0x207a008c0110037 0x156c00440279632 0x942008c011007b) (w 0x2c64414404184c6 0x192c42e88cb1002 0x1bb415c8af11222 0x16042dc8041045e)) (q (w 0x4ec00480110036 0xfcc06080ea8023 0x1d24229851d02e6 0x13642aa8075048a) (w 0x8c39b8b190e7a 0x155c39f807b0e72 0xbbc493401b8012 0x6c0ca810d0552)))) (q (q (q (w 0x1d1c39b8b190e7a 0x1cfc03d87390046 0x6e11e80090aae 0x155c39f841f07f9) (w 0x1cca00dc0090036 0x2400d80438ab6 0x4603d81310022 0xe5200dc4590425)) (q (w 0x11606c8033020e 0x24031c5b50081 0x20e2aa814280d7 0xe3413b80858152) (w 0x155c03d806b1466 0x240088475052a 0x107c414403d807a 0x9c58c806b8f7a))) (q (q (w 0x442ab85550346 0x24e01e80090572 0x1fdc2aa80cd1065 0x320204ac5570f7e) (w 0x91403a887b003a 0x25e2aa8581083e 0x1d400e803510f5 0x2542c08097048a)) (q (w 0xd62d98040803b 0x68c04a801d00d6 0xae400880090126 0x1d4157401d807a) (w 0x76008801d0012 0x20ac3df80451065 0x20f40038220808b 0x1eda04ac41f1002))))) (q (q (q (q (w 0x1554022809503c6 0x24c0048557002a 0x2200ac01d007a 0x5600a80110686) (w 0x1cfc20f80350e91 0xf400480430aae 0x4aa008c0150022 0x442aa87490ab6)) (q (w 0x242ab80150e7e 0x2bdc31b8b808023 0x5628e823d05b6 0x39a00ec8cd0021) (w 0xdfc01ac13f00c2 0xf60048011003a 0x43a021c1590011 0x1c11387ab18d6))) (q (q (w 0x5a402187c7047a 0x744188839002e 0x15c0088557007a 0x20a00bc07b0012) (w 0x1ffc2ab8277002a 0x1ec02b802304ce 0x3044e840158012 0x240088245002a)) (q (w 0x9dc3f98267010a 0x8c2ab80170ffe 0x5603d800900ae 0xb200bc2450069) (w 0x4840a1401d9466 0x99c0a680630152 0x11d40168119003a 0x1ec02b8023002a)))) (q (q (q (w 0x5600880090aae 0x7600480170021 0x2cac097861d022d 0x294285402d855a) (w 0x1f40ed40358b16 0xb409e872300e2 0xf24410800f027e 0x440818b190882)) (q (w 0x7400a8af1079a 0x15c0988451089a 0x5640ce403d80f6 0x2bc400480110087) (w 0xf601e801d002a 0x83c1e582f10df9 0xc5c4a48167006a 0x1c1c48403003e))) (q (q (w 0xf24410800f07ba 0x8f40ca8b190882 0x2cac1e680110206 0x2bc4013822f055a) (w 0x242ab801d002a 0x10c01e807b00ae 0x44004801d15e2 0x1554035403d802a)) (q (w 0x68c013855b1632 0x155c00a82ad007a 0x22431a40278012 0x7c1788b470d7e) (w 0x8f40ca8007094a 0x2cc1e18af1055a 0xf6209803b0176 0x30545b5832b10cd)))))) (q (q (q (q (q (w 0x10e2b983c3083a 0x91407389c510e9 0x449c4045827e 0x36c23b84790a0e) (w 0xab42268451005a 0x49a000c22f1656 0xe0c05f80c1065e 0x75401a871d0796)) (q (w 0x65426e823d0002 0x25240b38317003e 0x11415687f9000e 0x155c3fb855b0f6e) (w 0x9c00881030012 0x603d8057002a 0x7e41a9815d0135 0x1a6416a82d903a6))) (q (q (w 0x6f407d823d0c6a 0x2ec2ad84e90f7e 0x2bc401d881f0166 0x155c4158017045e) (w 0x5e2098b2b055a 0x7e1f480f107cd 0x84c0c2898703d5 0x11e449c80650dba)) (q (w 0x2444423801f089a 0xab432586810d9a 0x2cc26e8b2b0786 0x7e209803b0176) (w 0x40435e819b0db9 0x217404489910516 0xf2016c3c3055a 0xb4366801f0fd6)))) (q (q (q (w 0x137401d80b30176 0x5c00e822f15e2 0x4c402b80010826 0x44004807b1656) (w 0x107c1334001802a 0x77a00bc5570fee 0x2cc05d8025018a 0xcc16d8b63083a)) (q (w 0x20ac2ad87bf01b2 0x7e11782ad0aae 0x16940b382290eb5 0x94c2a7824116d6) (w 0x15cc01b824f1806 0xb5c16e851d09ba 0x96156822f1046 0x1adc0128b6b081d))) (q (q (w 0xc5426580f30a0e 0x1b9c5cb832f0bf2 0x93c601854f0482 0xb5c16e851d09ba) (w 0xab401b822f1046 0x221442e852a804b 0x7bc021833702c6 0xf0c2b98b2b083a)) (q (w 0x208c16b82dd09ba 0x2ec05982ad045e 0xa0400d81d0805b 0x1be443786d1145e) (w 0xb4012401b8de2 0xb5c00d8a2b17de 0x5c00f882305ba 0x5e595822f055a))))) (q (q (q (q (w 0x8a406d851f09a1 0xd4420e820e8037 0x1afc37e81010036 0xc5c0b380b305e2) (w 0x654003838b049a 0x20f426e87c9047a 0x53409088330ab6 0x2cac02b801707b6)) (q (w 0x1ec156801d045e 0x4408180090aae 0x60008027002a 0x79a003c44d00d1) (w 0xef411b400983c2 0x5603a80e88023 0xb8200bc1050179 0x404e401b8a3a))) (q (q (w 0x7e00088aa803b 0x9600f8001007d 0xbe4324854b1171 0x9e09d82b3124a) (w 0x6a016c13b0e7d 0x1374160401b89ba 0xce28e801b032a 0x9b401ac563105e)) (q (w 0xde40587c5004a 0xee01184130351 0x27f416c83af00b5 0x9e09d80270186) (w 0x225c5468bab0631 0x244306860b0896 0x46c1138183192e 0x4fc0818161022a)))) (q (q (q (w 0x1ff401184130786 0xf600081951632 0xfe000816d0155 0x90c14f885d0201) (w 0x141c16a80ab0d32 0x6e424289fd15a2 0x104c09e83b3122a 0x229c04840438002)) (q (w 0x4429a805f192e 0x10c393800d011a 0xf401f81cd05da 0x1ff4011813f045e) (w 0xf666680011632 0xebc013818f00b5 0x30c4fe812f000e 0x1e117813b0566))) (q (q (w 0x1c3a283410079 0x104c01d8843004a 0x1ff441a87c50046 0x9e01b80051632) (w 0x6bc0888c9b00fd 0x155402b814308a6 0x2c6427482570ab2 0x3bc58c81770002)) (q (w 0xde0008b191236 0x11d42cd85b91745 0x160458c891b07b6 0xde0008027006e) (w 0x8c01ec55900ad 0x17201bc027006e 0x33245d1403f8002 0x160423a803f0087))))))) (q (q (q (q (q (q (w 0x10a01bc027006e 0x11d458c8559071a 0x401b8027123a 0xde0118056804f) (w 0x2aa021c00104b1 0x403f40458002 0x176000811a80b7 0x5fa030c0011239)) (q (w 0x40bd40638002 0x1a600081ca80cb 0x7d2035c00103d9 0x4094407b8002) (w 0x1fe000825680fb 0x3f2027c001009d 0x40a440838002 0x22600080ee810b))) (q (q (w 0x29a046c0010161 0x408840918002 0x25600080ac8127 0x14204bc0010265) (w 0x401440518002 0x17e000805e8053 0x2062000c0010019 0x60c096400d8ab2)) (q (w 0x97c651805a8133 0x64a02dc01f0126 0x26e01f8093828e 0x1ce64b89b900e5) (w 0x4c2006c0270019 0xd2006c00d004e 0x210201ac0250ab2 0x7c065409d852a)))) (q (q (q (w 0x5da053c00d014b 0x202a019cb190066 0x16a408e40a9838e 0x1d14271814d0226) (w 0x16042cd85b7105e 0x15cc00d822f0296 0xd40538033006e 0x5340c940ab801a)) (q (w 0x2ac2ab873f007e 0x15cc00d822f0296 0x340538033006e 0x6c0bb400d806a) (w 0x9c05288188037 0x15540a1805a8067 0x340198b190ab2 0xe431284bc8067))) (q (q (w 0xe602e80358646 0x16e405800d04d9 0x99407b80290131 0x5c406f80388053) (w 0x53423581930052 0x14c49481ac8053 0x8bc1c180e50e4e 0xe60118171028e)) (q (w 0xe402e806d0069 0x65426e80290e8a 0x1ff44218ccd0006 0x9c006881900b6) (w 0x1564006c0331632 0x4c404d800c8053 0x24a006c0270052 0x1eec3e2802980c2))))) (q (q (q (q (w 0x159c006c027001a 0xce14f8042804f 0x15cc2298413128e 0x1cc21240358046) (w 0x6040258271034a 0x51c021806301c6 0x159401a81310dde 0xc0138097004a)) (q (w 0x96006808d00f6 0x88a013c02700ad 0x13201ac0230826 0x345658027004a) (w 0x52006c00d0ab6 0xb2200ac0d3003e 0xc410c882f0672 0x20641088825002a))) (q (q (w 0x158c4174015801a 0x20943e2801509b2 0xf44058567001a 0x14740ca82c4802b) (w 0x9e0068824804b 0x98c03f858f0085 0x12e09f81928073 0xb6c39386070e21)) (q (w 0x622023c453008e 0x325a026c1f110ee 0x1d4074801d012a 0x4ec10c401d803e) (w 0x7446684df0e8a 0x542298089004e 0x14e00a80230ffa 0x100c02781fd002d)))) (q (q (q (w 0x1a5c15e847f0c3a 0x9240e783b10c92 0x25c229804909b2 0x20d43a2821704f2) (w 0x16ec42088cd0fca 0x14c3e280270b36 0x7041524017802a 0x85c00683e30982)) (q (w 0x2340318189005e 0x1f1400b800d010a 0x8c3fe801500a6 0xcc11d4017802a) (w 0x7c28082db005f 0x5c00a8453004e 0xa7c1b482168067 0x9c3e282790086))) (q (q (w 0x5c00a84530066 0x5c02380148067 0x72401740478066 0x166c3e2882f011a) (w 0x114c01381bf0a02 0x5c00a8033008e 0xfc0d78038802f 0x9e0068557103e)) (q (w 0x862017c2450071 0xb626f8031005a 0x222013c453004d 0x9a019c017005e) (w 0x114c04488cd005a 0xcc00b8557002a 0xb600685de804f 0x4941d981870e2d)))))) (q (q (q (q (q (w 0x8bc09d83dd0806 0x155c2ad87bf0e66 0xb403084df119a 0x1da016c089005e) (w 0x9c016402f89b2 0x10a013c015002e 0x10401f806b009a 0x16042dc8017001a)) (q (w 0x1f8a013c59b004e 0x70c35c80950cb6 0x2b3c03a818d0e0a 0x1fd422982db0356) (w 0xdc0bb8263048a 0x9c00a83e3002e 0x1942cb402d801a 0x68411a81c48067))) (q (q (w 0xd2420188b30066 0x1c7434b806f08fe 0xfcc12483ad0652 0x14404b8049005e) (w 0x914131802d0f6e 0x285c3fc81fb08a6 0x5dc3fa84d90aae 0x541f18017006e)) (q (w 0x1a2016c00d004e 0xb5c48880870012 0x192434b86cb05ba 0x25c06b824914de) (w 0x6bc11787b70122 0x5dc50b84d9005a 0xdc3fa87f90f96 0x155c00a845307c6)))) (q (q (q (w 0x260068027002e 0x16042dc8041002d 0x6a016c59b0012 0x15cc01380150076) (w 0x1ef200dc02d0012 0x114c0df8035012e 0x6c1338b73001a 0x5c0138009005a)) (q (w 0x2c00a4009802a 0x5605280098012 0x24a00bc03f10d5 0x2200dc009011a) (w 0x23d40128057011e 0x240a38193003e 0x7e00d87c5001a 0x343de8025103d))) (q (q (w 0x15c00b8008804f 0x940bb4017803e 0x1374013401f8f6e 0x344128557103e) (w 0x22013c015004b 0x10343a2402d9466 0xb404e823f0566 0x2401384750f8a)) (q (w 0x2404d8015045e 0x1640ad833e8013 0x48c0df82df0596 0x1efc28e849b00f2) (w 0x645b540278f82 0x148c143870313c6 0x23fc00cc2b10a4a 0x20d43e282db047e))))) (q (q (q (q (w 0x6c42b983c3000a 0x7c0118501045e 0x9400b800909be 0x14013402d802a) (w 0x8c2808573045e 0x5c00484df003e 0xb42ab8015004a 0x23fc1898018804f)) (q (w 0x9c16d8031047e 0xf0c2b985010362 0x9426f801f0046 0x5c0048015045e) (w 0x1aa004c01b000a 0xf400e40158316 0x2400a801c802f 0x1044a585b88033))) (q (q (w 0x7412280190006 0x742aa8075002e 0x660418312802f 0x21200dc0550b95) (w 0x5200ec0090316 0x5600488430012 0x6a00fc2a502e1 0x1a4c11381b50042)) (q (w 0x194c31e86150512 0x6e00b8195045e 0x7e038801f0705 0x6c35189b10271) (w 0x1d1409d801f0e4e 0x23d441781c1119a 0x15740068017106a 0x65c14f80448037)))) (q (q (q (w 0x7c39383b3027a 0x20bc0e0835f02c2 0x209428088f5045e 0x2242ae800d002e) (w 0x155402b81310036 0x6c2aa87c48037 0x5600a855f000a 0x137c26e8557103d)) (q (w 0x6e006801711ea 0x5600a85610039 0x5400ec3db0ff9 0x26c42140158012) (w 0x86c04440218012 0x7c13f4025801a 0x70415980130c96 0x155405088250e8a))) (q (q (w 0x5c26081990036 0x540108025001a 0x6b40158726803f 0x3c15980130c96) (w 0x2844128745105e 0x6c1aa85550526 0x84012801f001a 0x4e004801d002a)) (q (w 0x244214015879a 0x742af880a803b 0x1f4106800e803f 0x1b3c0b0851b00be) (w 0x209424d819506be 0x5c000801100e2 0x19c04f4021801a 0x3c02f80810146)))))))) (q (q (q (q (w 0x44010882f0056 0x1c9c62980710002 0x140400389150e8a 0x1f9441a85bd045e) (w 0x8c2098003104a 0x743e28819003e 0x6c0068013002e 0x72000c01d0ac2)) (q (w 0x2a6c32040038abe 0x183435b8693036a 0x5ac143861b0c6a 0x148428f835f02ca) (w 0x140424d81950d9e 0x3e00980170036 0x3c5fe81f70de1 0x140411783c30936))) (q (q (w 0x3334007c013002e 0x20d441287e50f8a 0x4c4058037001a 0x2c5c03680d48023) (w 0x7e008808d04f6 0x7c3a284210115 0xdc00880970a02 0x400e88250006)) (q (w 0x60068013002e 0x12c39e40038ab2 0x2014209803f000e 0x401b88211022) (w 0x3413080050006 0x3a008c013002e 0x104c00c8261000a 0xdc01f80570016)))) (q (q (q (w 0x4c00880030002 0x7601f81928033 0x245439f87250282 0x9cc00d8501000e) (w 0x6440983130152 0x155c13080050022 0x400180370b02 0x1e00a8013002e)) (q (w 0x4600685df0001 0x104c4b889150e2d 0x5142ad8013001a 0x2c00884db003a) (w 0x4001803700ae 0x2e0098017000e 0x155c3df85611065 0x1c00580090002))) (q (q (w 0x2e0018056800f 0x2400688f70001 0x3c27a86ce801b 0x65413080050016) (w 0x1404117849b09b6 0x4c0068003006e 0x42ab86b1002e 0xa400040038012)) (w 0x3000e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h12 h28 h32 h44 h56 h58 h59 h64 h74 h76 h79 h100 h108 h120 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4123,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1131 21),(R (R Z2325 u105 105) u125 125),Z3491⟩,⟨Z288,Z1435,(R Z2459 u64 64),Z3718⟩,⟨(R Z669 u69 69),Z1659,(R u56 Z2764 56),Z3881⟩,⟨Z928,(R u101 Z1938 101),Z3158,Z4020⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4142,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1188,Z2348,Z3525⟩,⟨Z404,(R u32 Z1501 32),Z2547,Z3763⟩,⟨(R Z723 u74 74),(R u100 Z1753 100),(R u56 Z2813 56),Z3909⟩,⟨Z967,(R u101 Z1996 101),(R (R Z3232 u59 59) u64 64),Z4040⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4165 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u57 Z1245 57),Z2373,Z3602⟩,⟨Z512,Z1533,Z2594,Z3800⟩,⟨(R u79 Z805 79),(R u100 Z1857 100),(R (R u56 Z2883 56) u64 64),Z3955⟩,⟨Z1038,(R Z2061 u120 120),Z3318,Z4059⟩⟩,⟨⟨(R u76 Z175 76),Z1341,(R u79 Z2412 79),Z3644⟩,⟨(R u76 Z608 76),Z1571,(R (R Z2671 u36 36) u60 60),Z3841⟩,⟨Z883,(R u101 Z1895 101),(R u123 (R u121 Z3038 121) 123),Z3997⟩,⟨(R u21 Z1078 21),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3378,Z4092⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1144 21),Z2333,Z3505⟩,⟨(R (R Z322 u5 5) u15 15),Z1447,Z2470,Z3724⟩,⟨Z687,(R u37 (R u1 Z1678 1) 37),(R u56 Z2768 56),Z3885⟩,⟨Z932,Z1958,(R (R Z3184 u58 58) u64 64),Z4025⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4147,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1194,Z2358,Z3564⟩,⟨Z429,(R u32 Z1511 32),Z2560,Z3775⟩,⟨(R u79 Z771 79),Z1765,Z2824,Z3916⟩,⟨Z989,(R u101 Z2000 101),(R Z3237 u59 59),Z4044⟩⟩,⟨⟨(R u1 Z104 1),Z1293,Z2379,Z3614⟩,⟨(R (R Z534 u12 12) u15 15),Z1545,Z2613,Z3825⟩,⟨(R u79 Z812 79),(R u100 Z1867 100),(R u57 Z2924 57),Z3960⟩,⟨(R u21 Z1044 21),(R u57 Z2076 57),Z3323,Z4064⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z1364 u28 28) u59 59),(R u79 Z2417 79),Z3663⟩,⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R u79 Z1596 79),(R u100 Z2687 100),Z3868⟩,⟨Z898,(R u37 Z1906 37),(R u123 Z3083 123),Z4002⟩,⟨Z1102,(R (R Z2193 u44 44) u59 59),Z3410,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1158 85),Z2340,Z3512⟩,⟨(R u79 Z343 79),(R u21 Z1461 21),(R Z2482 u108 108),Z3747⟩,⟨Z700,Z1729,Z2778,Z3899⟩,⟨Z943,(R u37 Z1969 37),(R (R Z3205 u122 122) u125 125),Z4029⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u56 Z1201 56),Z2365,Z3570⟩,⟨Z466,(R u32 Z1515 32),(R Z2567 u58 58),Z3782⟩,⟨(R u79 Z775 79),(R Z1787 u36 36),Z2852,Z3944⟩,⟨(R Z1011 u28 28),(R u56 Z2025 56),Z3293,Z4049⟩⟩,⟨⟨Z139,(R (R Z1312 u28 28) u58 58),Z2387,Z3618⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1550 u96 96),(R Z2619 u59 59),Z3829⟩,⟨(R u76 Z821 76),(R u37 Z1873 37),(R u57 Z2928 57),Z3984⟩,⟨(R u85 Z1062 85),(R (R Z2138 u44 44) u58 58),Z3331,Z4084⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R Z1388 u89 89),(R u79 Z2428 79),Z3670⟩,⟨Z628,(R u32 Z1608 32),(R Z2695 u120 120),Z3873⟩,⟨Z906,(R u37 Z1911 37),(R (R Z3104 u108 108) u122 122),(R Z4011 u60 60)⟩,⟨(R u85 Z1107 85),(R (R Z2218 u105 105) u108 108),Z3427,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4138 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1169 85),Z2344,Z3519⟩,⟨Z377,(R u85 Z1481 85),(R Z2487 u108 108),Z3759⟩,⟨Z717,(R u100 Z1749 100),(R Z2803 u120 120),Z3904⟩,⟨Z954,(R u101 Z1986 101),(R Z3210 u122 122),Z4034⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4158,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R Z1230 u96 96) u120 120),Z2369,Z3577⟩,⟨Z478,Z1519,(R (R Z2589 u113 113) u122 122),Z3787⟩,⟨Z792,(R u100 Z1799 100),(R u56 Z2865 56),Z3951⟩,⟨Z1020,Z2046,(R (R Z3314 u96 96) u120 120),Z4055⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z1337 u74 74) u89 89) u122 122),Z2399,Z3635⟩,⟨(R u76 Z548 76),(R u32 Z1558 32),(R u56 Z2648 56),Z3833⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),(R u123 (R u121 Z3028 121) 123),Z3990⟩,⟨(R u85 Z1068 85),(R (R Z2143 u44 44) u58 58),Z3341,Z4088⟩⟩,⟨⟨(R Z269 u5 5),(R u76 Z1428 76),Z2444,Z3712⟩,⟨(R u79 Z647 79),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u37 (R u21 Z2720 21) 37),Z3877⟩,⟨Z923,(R u101 Z1933 101),(R u57 Z3117 57),Z4015⟩,⟨(R u85 Z1111 85),Z2299,Z3447,Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4124,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1133 21),Z2329,Z3495⟩,⟨Z291,(R u76 Z1436 76),(R (R Z2460 u44 44) u64 64),Z3719⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),(R u56 Z2765 56),Z3882⟩,⟨Z929,(R u101 Z1939 101),(R (R Z3179 u58 58) u64 64),Z4021⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4143,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 Z1189 56),Z2349,Z3531⟩,⟨Z405,(R u32 Z1503 32),Z2548,Z3764⟩,⟨(R u79 Z751 79),(R u100 Z1754 100),(R u56 Z2814 56),Z3910⟩,⟨Z983,(R u101 Z1997 101),(R (R Z3233 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4166 u60 60),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u57 Z1248 57),Z2374,Z3608⟩,⟨Z528,Z1536,Z2600,Z3810⟩,⟨(R u79 Z807 79),(R u100 Z1863 100),(R (R u56 Z2884 56) u64 64),Z3956⟩,⟨Z1039,(R u57 Z2067 57),Z3319,Z4060⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1355,Z2413,Z3645⟩,⟨(R u76 (R Z612 u74 74) 76),(R Z1579 u15 15),(R u100 Z2676 100),Z3854⟩,⟨Z894,(R u101 Z1898 101),(R u123 (R u121 Z3039 121) 123),Z3998⟩,⟨(R u21 Z1080 21),Z2170,Z3385,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4130 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1154,Z2335,Z3508⟩,⟨(R u79 Z331 79),(R u21 Z1449 21),Z2475,Z3733⟩,⟨Z689,(R u101 (R u65 Z1692 65) 101),(R u56 Z2769 56),Z3886⟩,⟨Z933,(R u37 Z1959 37),Z3198,Z4026⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4148,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 (R u32 Z1197 32) 56),Z2359,Z3566⟩,⟨(R u65 Z443 65),(R u32 Z1512 32),(R Z2562 u58 58),Z3776⟩,⟨(R u79 Z772 79),Z1782,Z2832,Z3917⟩,⟨Z990,Z2009,Z3247,Z4045⟩⟩,⟨⟨(R u65 Z116 65),Z1305,Z2382,Z3615⟩,⟨(R u79 (R u76 Z539 76) 79),Z1546,(R Z2615 u59 59),Z3826⟩,⟨(R u76 Z814 76),(R (R u100 Z1868 100) u108 108),(R u57 Z2925 57),Z3981⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),Z3325,Z4081⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z1365 u28 28) u59 59),(R u79 Z2418 79),Z3665⟩,⟨(R (R u76 Z616 76) u108 108),(R u79 Z1598 79),Z2688,Z3870⟩,⟨Z899,(R u37 Z1907 37),(R u123 Z3085 123),Z4003⟩,⟨(R u85 Z1103 85),(R (R Z2194 u44 44) u59 59),Z3412,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1159 85),Z2341,Z3514⟩,⟨(R u79 Z346 79),(R u21 Z1462 21),(R Z2483 u108 108),Z3752⟩,⟨Z705,Z1732,Z2796,Z3900⟩,⟨Z944,(R u37 Z1970 37),(R (R Z3206 u122 122) u125 125),(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4153,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u56 (R u32 Z1202 32) 56),Z2366,Z3572⟩,⟨Z469,(R u32 Z1516 32),Z2579,Z3783⟩,⟨(R u79 Z776 79),(R Z1788 u36 36),(R Z2855 u120 120),Z3945⟩,⟨(R Z1013 u28 28),(R u56 Z2031 56),Z3296,Z4051⟩⟩,⟨⟨Z141,(R (R Z1314 u28 28) u58 58),Z2388,Z3619⟩,⟨(R u79 (R u76 Z545 76) 79),Z1553,(R Z2620 u59 59),Z3830⟩,⟨Z830,(R u37 Z1875 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3985⟩,⟨(R u85 Z1064 85),(R (R Z2140 u44 44) u58 58),Z3333,Z4085⟩⟩,⟨⟨(R u100 Z186 100),Z1422,Z2429,Z3707⟩,⟨(R (R Z639 u5 5) u15 15),(R u32 Z1609 32),(R u37 (R u21 Z2710 21) 37),Z3874⟩,⟨Z908,(R u37 Z1912 37),(R u57 Z3106 57),(R Z4012 u60 60)⟩,⟨(R u85 Z1108 85),Z2276,Z3441,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4139,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1171 85),Z2345,Z3521⟩,⟨Z379,(R u85 Z1487 85),(R u57 Z2490 57),Z3760⟩,⟨(R Z718 u74 74),(R u100 Z1750 100),Z2806,Z3905⟩,⟨Z956,(R u101 Z1987 101),Z3211,Z4036⟩⟩,⟨⟨⟨Z88,Z4159,Z88,Z88⟩,(R (R Z1232 u96 96) u120 120),Z2370,Z3578⟩,⟨Z479,Z1520,(R (R Z2591 u113 113) u122 122),Z3789⟩,⟨(R u32 Z793 32),(R u100 Z1800 100),(R u56 Z2869 56),Z3952⟩,⟨Z1033,(R u100 Z2048 100),(R (R Z3315 u96 96) u120 120),Z4056⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R (R (R Z1338 u74 74) u89 89) u122 122),(R Z2406 u15 15),Z3637⟩,⟨(R u79 Z550 79),(R u32 Z1560 32),Z2651,Z3835⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R u123 (R u121 Z3029 121) 123),Z3991⟩,⟨(R u85 Z1073 85),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3351,Z4089⟩⟩,⟨⟨(R Z270 u5 5),Z1429,Z2450,Z3713⟩,⟨(R u79 Z648 79),(R (R u32 Z1630 32) u64 64),(R u101 (R u85 Z2736 85) 101),Z3878⟩,⟨Z924,(R u101 Z1934 101),(R u57 Z3118 57),Z4016⟩,⟨(R u85 Z1112 85),(R u101 Z2304 101),Z3454,Z4119⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4125,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1140 21),Z2330,Z3500⟩,⟨Z293,(R u76 Z1440 76),(R (R Z2461 u44 44) u64 64),Z3721⟩,⟨Z683,(R u37 (R u1 Z1672 1) 37),(R u56 Z2766 56),Z3883⟩,⟨Z930,(R u101 Z1941 101),(R (R Z3180 u58 58) u64 64),Z4023⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4145 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u56 (R u32 Z1191 32) 56),Z2353,Z3540⟩,⟨(R u1 Z408 1),(R u32 Z1504 32),Z2551,Z3773⟩,⟨(R u79 Z761 79),Z1755,(R u56 Z2815 56),Z3911⟩,⟨Z985,(R u101 Z1998 101),(R (R Z3234 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1251 57),Z2375,Z3611⟩,⟨Z532,Z1543,Z2604,Z3816⟩,⟨(R u79 (R u76 Z808 76) 79),(R (R u100 Z1865 100) u108 108),(R (R u56 Z2885 56) u64 64),(R Z3958 u60 60)⟩,⟨Z1040,(R u57 Z2070 57),Z3321,(R Z4062 u60 60)⟩⟩,⟨⟨(R u100 Z177 100),Z1358,(R u79 Z2415 79),Z3649⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R u79 Z1591 79),(R u100 Z2681 100),Z3861⟩,⟨Z896,(R u101 (R Z1904 u69 69) 101),(R u123 (R u121 Z3040 121) 123),Z3999⟩,⟨(R u21 Z1083 21),Z2188,Z3395,(R Z4097 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4131,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1156 85),Z2336,Z3509⟩,⟨(R u79 Z334 79),(R u21 Z1452 21),Z2477,Z3735⟩,⟨Z694,(R u101 (R u65 Z1698 65) 101),Z2770,Z3896⟩,⟨Z936,(R u37 Z1960 37),Z3199,Z4027⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4149,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1199 32),Z2361,Z3568⟩,⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R u32 Z1513 32),(R Z2563 u58 58),Z3778⟩,⟨(R u79 Z773 79),Z1784,Z2849,Z3941⟩,⟨Z995,Z2011,(R Z3261 u125 125),(R Z4047 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1310 u28 28) u58 58),Z2383,Z3616⟩,⟨(R u76 Z541 76),(R Z1547 u96 96),(R Z2616 u59 59),Z3827⟩,⟨(R u76 Z816 76),(R (R u100 Z1869 100) u108 108),(R u57 Z2926 57),Z3982⟩,⟨(R u85 Z1060 85),Z2117,Z3327,Z4082⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R (R Z1366 u28 28) u59 59),(R u79 Z2421 79),Z3666⟩,⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R u79 Z1599 79),(R u100 Z2689 100),Z3871⟩,⟨Z901,(R u37 Z1908 37),(R u123 Z3087 123),Z4004⟩,⟨(R u85 Z1104 85),(R (R Z2195 u44 44) u59 59),Z3424,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4135,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1167 85),Z2342,Z3515⟩,⟨(R Z349 u69 69),Z1470,(R Z2484 u108 108),Z3756⟩,⟨Z707,(R Z1734 u36 36),Z2797,Z3901⟩,⟨Z945,(R u37 Z1972 37),(R (R Z3207 u122 122) u125 125),Z4032⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4156 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1214,Z2367,Z3574⟩,⟨Z476,Z1517,Z2583,Z3784⟩,⟨Z777,(R u100 Z1796 100),(R Z2856 u120 120),Z3947⟩,⟨(R Z1014 u28 28),(R u100 Z2042 100),Z3302,Z4052⟩⟩,⟨⟨Z147,Z1325,Z2390,Z3620⟩,⟨(R u76 Z546 76),(R u32 Z1554 32),(R Z2643 u113 113),Z3831⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1879 37),(R u123 (R u121 Z3026 121) 123),Z3986⟩,⟨(R u85 Z1065 85),(R (R Z2141 u44 44) u58 58),Z3337,Z4086⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u76 Z1423 76),Z2435,Z3708⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1614 32),(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨Z920,(R u37 Z1913 37),(R u57 Z3111 57),Z4013⟩,⟨(R u85 Z1109 85),(R u37 Z2278 37),Z3445,Z4116⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,Z1182,Z2346,Z3522⟩,⟨Z400,(R (R Z1496 u89 89) u125 125),Z2511,Z3761⟩,⟨(R Z719 u74 74),(R u100 Z1751 100),(R u56 Z2811 56),Z3907⟩,⟨Z957,(R u101 Z1988 101),Z3225,Z4037⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4160,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u57 Z1239 57),Z2371,Z3579⟩,⟨(R Z480 u12 12),Z1525,(R (R Z2592 u113 113) u122 122),Z3791⟩,⟨(R u32 Z797 32),Z1817,(R (R u56 Z2880 56) u64 64),Z3953⟩,⟨Z1036,(R u100 Z2050 100),(R (R Z3316 u96 96) u120 120),Z4057⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1339 u74 74) u89 89) u122 122),Z2409,Z3639⟩,⟨(R u76 Z597 76),(R u32 Z1562 32),(R u56 Z2654 56),Z3837⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),(R u123 (R u121 Z3036 121) 123),Z3995⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R (R Z2166 u74 74) u105 105) u108 108) u122 122),Z3359,Z4090⟩⟩,⟨⟨Z284,(R u76 Z1430 76),(R (R Z2456 u44 44) u64 64),Z3715⟩,⟨(R u79 Z657 79),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3879⟩,⟨Z925,(R u101 Z1936 101),(R u57 Z3124 57),Z4017⟩,⟨Z1129,(R u101 Z2311 101),Z3456,(R Z4121 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4126,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1142 21),Z2332,Z3501⟩,⟨(R Z296 u69 69),(R Z1442 u96 96),Z2464,Z3722⟩,⟨Z684,(R u37 (R u1 Z1677 1) 37),(R u56 Z2767 56),Z3884⟩,⟨Z931,Z1957,(R (R Z3181 u58 58) u64 64),Z4024⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4146,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1193 32),Z2356,Z3563⟩,⟨(R u1 Z411 1),Z1507,Z2557,Z3774⟩,⟨(R u79 Z763 79),Z1763,Z2823,(R Z3915 u60 60)⟩,⟨Z988,(R u101 Z1999 101),(R (R Z3236 u59 59) u64 64),Z4043⟩⟩,⟨⟨(R u1 Z103 1),Z1288,Z2376,Z3613⟩,⟨(R (R Z533 u12 12) u15 15),Z1544,Z2610,Z3823⟩,⟨(R u79 (R u76 Z810 76) 79),(R (R u100 Z1866 100) u108 108),(R u57 Z2923 57),Z3959⟩,⟨Z1041,(R u57 Z2074 57),Z3322,Z4063⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z1363 u28 28) u59 59),Z2416,Z3651⟩,⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R u79 Z1595 79),(R u100 Z2683 100),Z3866⟩,⟨Z897,Z1905,(R u123 (R u121 Z3041 121) 123),Z4000⟩,⟨(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),Z3403,(R Z4098 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1157 85),Z2339,Z3510⟩,⟨(R u79 Z335 79),(R u21 Z1456 21),Z2481,Z3746⟩,⟨Z697,Z1712,Z2771,Z3898⟩,⟨Z941,(R u37 Z1961 37),Z3200,Z4028⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4151 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u56 (R u32 Z1200 32) 56),Z2362,Z3569⟩,⟨Z465,(R u32 Z1514 32),(R Z2565 u58 58),Z3780⟩,⟨(R u79 Z774 79),Z1785,Z2851,Z3943⟩,⟨(R Z1010 u28 28),(R u56 Z2019 56),Z3291,Z4048⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1311 u28 28) u58 58),Z2385,Z3617⟩,⟨(R u79 (R u76 Z543 76) 79),(R Z1548 u96 96),(R Z2618 u59 59),Z3828⟩,⟨Z818,(R (R u100 Z1870 100) u108 108),(R u57 Z2927 57),Z3983⟩,⟨(R u85 Z1061 85),Z2135,Z3328,Z4083⟩⟩,⟨⟨(R u76 Z184 76),(R Z1367 u59 59),(R u79 Z2424 79),Z3668⟩,⟨Z618,(R Z1601 u96 96),(R u100 Z2693 100),Z3872⟩,⟨Z903,(R u37 Z1910 37),Z3096,Z4007⟩,⟨(R u85 Z1106 85),(R Z2196 u59 59),Z3425,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4136,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1168 85),Z2343,Z3517⟩,⟨Z358,(R u85 Z1475 85),(R Z2486 u108 108),Z3758⟩,⟨Z713,(R Z1735 u36 36),(R Z2802 u120 120),Z3902⟩,⟨Z946,(R u101 Z1985 101),(R (R Z3209 u122 122) u125 125),Z4033⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4157 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,Z2368,Z3575⟩,⟨Z477,Z1518,(R (R Z2588 u113 113) u122 122),Z3786⟩,⟨(R u32 Z791 32),(R u100 Z1797 100),(R u56 Z2863 56),Z3950⟩,⟨(R Z1015 u28 28),(R u100 Z2044 100),(R (R Z3312 u96 96) u120 120),Z4054⟩⟩,⟨⟨Z153,(R (R Z1336 u89 89) u122 122),Z2394,Z3632⟩,⟨(R u76 Z547 76),(R u32 Z1557 32),Z2647,Z3832⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u123 (R u121 Z3027 121) 123),Z3989⟩,⟨(R u85 Z1066 85),(R Z2142 u58 58),Z3339,Z4087⟩⟩,⟨⟨Z258,Z1424,Z2439,Z3710⟩,⟨(R u79 Z645 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u37 (R u21 Z2719 21) 37),Z3876⟩,⟨Z922,(R u101 Z1932 101),(R u57 Z3112 57),Z4014⟩,⟨(R u85 Z1110 85),(R u37 Z2284 37),Z3446,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4141,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u32 Z1187 32),Z2347,Z3524⟩,⟨Z401,Z1500,Z2541,Z3762⟩,⟨(R Z720 u74 74),(R u100 Z1752 100),(R u56 Z2812 56),Z3908⟩,⟨Z959,(R u101 Z1995 101),Z3231,Z4039⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4161,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u57 Z1242 57),Z2372,Z3591⟩,⟨(R Z481 u12 12),Z1532,(R Z2593 u122 122),Z3792⟩,⟨(R u79 (R u76 Z804 76) 79),(R u100 Z1850 100),(R (R u56 Z2881 56) u64 64),Z3954⟩,⟨Z1037,(R u100 Z2055 100),Z3317,Z4058⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1340 u74 74) u122 122),Z2411,Z3641⟩,⟨(R u76 Z599 76),Z1566,(R u56 Z2660 56),Z3839⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R u123 (R u121 Z3037 121) 123),Z3996⟩,⟨(R u21 Z1077 21),(R (R (R (R Z2167 u74 74) u105 105) u108 108) u122 122),Z3372,Z4091⟩⟩,⟨⟨Z287,(R u76 Z1434 76),(R (R Z2458 u44 44) u64 64),Z3716⟩,⟨(R u79 Z660 79),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2753,Z3880⟩,⟨Z927,(R u101 Z1937 101),Z3129,Z4018⟩,⟨(R u21 Z1130 21),(R u101 Z2317 101),Z3488,Z4122⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
