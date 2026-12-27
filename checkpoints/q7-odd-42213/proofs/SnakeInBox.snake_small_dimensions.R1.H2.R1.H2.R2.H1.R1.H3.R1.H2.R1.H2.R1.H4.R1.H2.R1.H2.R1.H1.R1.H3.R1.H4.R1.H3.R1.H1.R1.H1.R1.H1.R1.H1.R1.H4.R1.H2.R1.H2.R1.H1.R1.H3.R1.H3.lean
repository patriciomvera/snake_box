import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2752569 : Store4 := (node (node (node (node (node (lf 141841429446660) (lf 1387137825643986964) (lf 59930430971941) (lf 3162443)) (node (lf 7674638256168252850312) (lf 21475344432) (lf 68726792429645) (lf 3416479)) (node (lf 1368227) (lf 15906480325) (lf 25233924200) (lf 1925283)) (node (lf 1532079) (lf 8255168603) (lf 3211529) (lf 1925334))) (node (node (lf 4630683653) (lf 16644513972) (lf 13208364209916567142438) (lf 3318163)) (node (lf 99516339626117) (lf 11953940561512599404548) (lf 69826438291503) (lf 98965710602256)) (node (lf 125905692598437) (lf 16040714439) (lf 68726792364093) (lf 136350717116456)) (node (lf 11611185293) (lf 68725987057741) (lf 3178789) (lf 139653278580836))) (node (node (lf 2751537157) (lf 4094124061) (lf 8121032807) (lf 3424615)) (node (lf 10478164980977407000588) (lf 127008023044231) (lf 1657385143260282928) (lf 10469531676)) (node (lf 127004935774343) (lf 14430150867) (lf 1720444884831944766) (lf 14228676692)) (node (lf 12819226791) (lf 8265136760400524181660) (lf 3326251) (lf 12819226791))) (node (node (lf 112711552868493) (lf 851282596235411612) (lf 16712016041) (lf 3506545)) (node (lf 104464343318670) (lf 1925325) (lf 2056371) (lf 548899)) (node (lf 128104984289447) (lf 14430134471) (lf 141304157634784) (lf 16913031292)) (node (lf 401425) (lf 17114587351) (lf 3350935) (lf 401425)))) (node (node (node (lf 1204359) (lf 103916265447589) (lf 13134550210374361710628) (lf 3342667)) (node (lf 14161240211) (lf 581699) (lf 130307497500845) (lf 3539325)) (node (lf 29140078370853) (lf 8707854109071898083468) (lf 8523849851) (lf 17046683683)) (node (lf 1053944579064430754) (lf 14967070931) (lf 3293455) (lf 125359358771296))) (node (node (lf 11074084997) (lf 4094124083) (lf 127008828350631) (lf 3440993)) (node (lf 18790645768) (lf 15369543813) (lf 131407143362735) (lf 123154966773776)) (node (lf 125906229502117) (lf 8781650092566125265038) (lf 1711436585126035516) (lf 13087703092)) (node (lf 8707709976289488437388) (lf 51132995575837) (lf 3227943) (lf 138553901154406))) (node (node (lf 9731907719) (lf 8389107765) (lf 7047258153) (lf 3260781)) (node (lf 88521223397525) (lf 1630345) (lf 1007699) (lf 123155772080156)) (node (lf 1384489) (lf 14698569875) (lf 9445881521099734106334) (lf 15033983072)) (node (lf 16040452239) (lf 1576312652513886286) (lf 3473717) (lf 16040452239))) (node (node (lf 148437156888591) (lf 8523341883) (lf 876643) (lf 3252619)) (node (lf 122058542678158) (lf 1925339) (lf 1126035161941164210) (lf 14227767331)) (node (lf 8560118005452542083208) (lf 1761493) (lf 3227907) (lf 123159530176596)) (node (lf 1466419) (lf 53332690051153) (lf 3473729) (lf 1466419)))) (node (node (node (lf 1597587) (lf 846776247694688404) (lf 1062977070778040484) (lf 3424597)) (node (lf 3557007381) (lf 1630403) (lf 1957999) (lf 3441023)) (node (lf 55528088969221) (lf 7449747535) (lf 8523833403) (lf 13087604776)) (node (lf 7315267629) (lf 1810525) (lf 3473689) (lf 136354475212896))) (node (node (lf 11074183301) (lf 12819325107) (lf 8781695141208057757862) (lf 3539297)) (node (lf 12550643867) (lf 14430101703) (lf 1076488969238724782) (lf 15771762704)) (node (lf 1368103) (lf 53331750395921) (lf 1153060609606910140) (lf 125356405981236)) (node (lf 7449485359) (lf 121510733455517) (lf 3424553) (lf 16912449643))) (node (node (lf 11342520453) (lf 95509714816837451367415836) (lf 15638257893) (lf 3285391)) (node (lf 121508719730829) (lf 647245) (lf 679987) (lf 15771861020)) (node (lf 10920688686960707141640) (lf 51132995510293) (lf 9445881518900173848766) (lf 15436636262)) (node (lf 3288719377) (lf 15101321431) (lf 3408183) (lf 3288719377))) (node (node (lf 13892722831) (lf 8523341883) (lf 1925347) (lf 3449251)) (node (lf 15100813457) (lf 6241787981) (lf 17114783975) (lf 15033172003)) (node (lf 876589) (lf 2040023) (lf 3350935) (lf 15772319828)) (node (lf 12550840499) (lf 141302345474257) (lf 3178821) (lf 12550840499)))) (node (node (node (lf 1409359877) (lf 516135) (lf 1892455) (lf 3162463)) (node (lf 5704687637) (lf 55531042086981) (lf 8523735119) (lf 85771570872336)) (node (lf 88255274378863047984037892) (lf 100949364644900102929432590) (lf 17114816731) (lf 125355600674856)) (node (lf 11879686309) (lf 68725718605909) (lf 3391773) (lf 15301697636))) (node (node (lf 13356032135) (lf 16845856923) (lf 1908841) (lf 3457381)) (node (lf 14698111123) (lf 14430036103) (lf 7449747505) (lf 10469269532)) (node (lf 6912598055) (lf 14027432081) (lf 2089087) (lf 136351522422836)) (node (lf 11879702695) (lf 139103322218653) (lf 3195179) (lf 138555109113976))) (node (node (lf 9887797121271134814221) (lf 103915996946589) (lf 15638257833) (lf 3408241)) (node (lf 8117414155484147122316) (lf 876635) (lf 2023635) (lf 11274616867)) (node (lf 10920940892388331913224) (lf 12544200348022960848916) (lf 141304358969569) (lf 1925315)) (node (lf 401453) (lf 14967070935) (lf 3178813) (lf 401453))) (node (node (lf 6493974569610265067656) (lf 139650796044462) (lf 7315693645) (lf 3187075)) (node (lf 319523) (lf 5167947789) (lf 25233924200) (lf 15435874339)) (node (lf 1417379) (lf 136354475983060) (lf 3514795) (lf 15034138720)) (node (lf 1482805) (lf 15504023779) (lf 3211591) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 1387141674136010772) (lf 59930162274341) (lf 3195211)) (node (lf 7674638256168252833928) (lf 21475328048) (lf 110016824868412175078228012) (lf 3441021)) (node (lf 1466531) (lf 15906611405) (lf 17249018041) (lf 16643981347)) (node (lf 1925295) (lf 6376087579) (lf 3293449) (lf 16644751480))) (node (node (lf 4630814725) (lf 16644513960) (lf 131407277777095) (lf 3342687)) (node (lf 117110136348821) (lf 15369609413) (lf 110621361574202983892762670) (lf 13087408144)) (node (lf 99517145063557) (lf 13893165199) (lf 1711436586065690716) (lf 138549740404776)) (node (lf 15906218149) (lf 53332555702301) (lf 3227941) (lf 15435915366))) (node (node (lf 2751602697) (lf 8389107771) (lf 7047274537) (lf 3457383)) (node (lf 10478164998020038606868) (lf 1630405) (lf 1657385142991847472) (lf 13087506460)) (node (lf 127005338427527) (lf 14698586323) (lf 1720444884026638398) (lf 1753155)) (node (lf 11745419407) (lf 1826911) (lf 3375413) (lf 11745419407))) (node (node (lf 95118293049477) (lf 1135011022429847708) (lf 1925227) (lf 3539313)) (node (lf 122056529363086) (lf 1695939) (lf 1859795) (lf 1597475)) (node (lf 6789194545579406164104) (lf 14967038151) (lf 3162371) (lf 17046683715)) (node (lf 97318524493969) (lf 17114587343) (lf 3375425) (lf 97318524493969)))) (node (node (node (lf 1335431) (lf 846777897163571364) (lf 13134568226422339960868) (lf 3440975)) (node (lf 945853788618653843) (lf 680003) (lf 139104127393965) (lf 3359103)) (node (lf 55528357437477) (lf 1695823) (lf 8389615707) (lf 17046986878)) (node (lf 1417261) (lf 14967070875) (lf 3375385) (lf 126458870415456))) (node (node (lf 13221568645) (lf 8254890043) (lf 131407143297191) (lf 3473761)) (node (lf 1269787) (lf 8412670172895966150788) (lf 140203773255855) (lf 125353990062096)) (node (lf 125906229436549) (lf 1712209) (lf 141304224653533) (lf 116560312827956)) (node (lf 1433647) (lf 68725718556701) (lf 3309863) (lf 139653412798566))) (node (node (lf 11342520455) (lf 4094009373) (lf 66527500738601) (lf 3309933)) (node (lf 88521223397517) (lf 1908933) (lf 1007667) (lf 125354795368476)) (node (lf 26940786663461) (lf 8043744303020015894674) (lf 9445881521099734106302) (lf 15301640259)) (node (lf 8781505959783715618958) (lf 1576329145255452762) (lf 3506485) (lf 8781505959783715618958))) (node (node (lf 9731956871) (lf 516143) (lf 1007723) (lf 3375481)) (node (lf 122058542629006) (lf 1053962173398220994) (lf 17114800375) (lf 14228414548)) (node (lf 8560118009301034123400) (lf 16711868629) (lf 3252619) (lf 125358553464916)) (node (lf 434227) (lf 193520556818524) (lf 3506497) (lf 434227)))) (node (node (node (lf 873787397950718084) (lf 846777897163456660) (lf 1044961022799544484) (lf 3473749)) (node (lf 5704491029) (lf 1728707) (lf 8523735143) (lf 3473791)) (node (lf 55528894341157) (lf 6375989319) (lf 17114833147) (lf 116559507521576)) (node (lf 4094009381) (lf 53332555817045) (lf 3490073) (lf 138553498501216))) (node (node (lf 7231862348606289805445) (lf 12819325083) (lf 9076843046387410583718) (lf 3375461)) (node (lf 14698127515) (lf 15503843527) (lf 1144045712696787118) (lf 136349106503696)) (node (lf 3154452519) (lf 5436448785) (lf 1153060609606779068) (lf 126455917625396)) (node (lf 4228243495) (lf 139103053766813) (lf 3457321) (lf 16913358972))) (node (node (lf 11342585993) (lf 103916399665309) (lf 128108608659625) (lf 3309935)) (node (lf 6936696433977169445004) (lf 745549) (lf 1666398938913718322) (lf 136349911810076)) (node (lf 10920940892388331929636) (lf 1531274456545771588) (lf 9408965512754617893054) (lf 876611)) (node (lf 401455) (lf 140202833862863) (lf 3506487) (lf 401455))) (node (node (lf 11745222791) (lf 8523341871) (lf 2056427) (lf 3473785)) (node (lf 123705863938193) (lf 7315529805) (lf 17114783959) (lf 15033720928)) (node (lf 876603) (lf 1843413) (lf 3416479) (lf 136353669906516)) (node (lf 12148170899) (lf 9445746397716005126304) (lf 3227973) (lf 12148170899)))) (node (node (node (lf 2483101701) (lf 170428463464486) (lf 13208364209916567371846) (lf 3211615)) (node (lf 46732801187861) (lf 46734412128261) (lf 8523735087) (lf 9663963152)) (node (lf 88255274414894044026257412) (lf 14027448519) (lf 17114816699) (lf 126455112319016)) (node (lf 12685025453) (lf 53332555767885) (lf 3440925) (lf 15772450916))) (node (node (lf 891803995215036551) (lf 9224227824150620029082) (lf 7047274597) (lf 3539301)) (node (lf 981886983818403986) (lf 15503777927) (lf 7047094321) (lf 10940022812)) (node (lf 10847144907794660253730) (lf 15101206673) (lf 69826438225983) (lf 138550545711156)) (node (lf 12819243183) (lf 139103053717709) (lf 3244331) (lf 139654620758136))) (node (node (lf 86321394720901) (lf 139100905971885) (lf 16712016101) (lf 3441009)) (node (lf 8117414157133615890572) (lf 12175328519692063703106) (lf 2023603) (lf 11275624488)) (node (lf 97318121824421) (lf 1531274456545656852) (lf 141304224751841) (lf 16643981379)) (node (lf 3288670225) (lf 17114587355) (lf 3195197) (lf 3288670225))) (node (node (lf 7674566190327676371080) (lf 4228358193) (lf 7315693613) (lf 3219847)) (node (lf 417827) (lf 7315628109) (lf 25233924200) (lf 15436374118)) (node (lf 1532077) (lf 1794139) (lf 3547567) (lf 15302574180)) (node (lf 11363464594523139899412) (lf 1876069) (lf 3227975) (lf 11363464594523139899412))))) (node (node (node (node (lf 1335429) (lf 101716973740181) (lf 13134568226422340206660) (lf 3244363)) (node (lf 10403094675) (lf 1597507) (lf 139104127590605) (lf 3473789)) (node (lf 1859747) (lf 14832738445) (lf 1153058410315186360) (lf 16644333688)) (node (lf 1532067) (lf 14967087323) (lf 3326217) (lf 16913186940))) (node (node (lf 78582687194285503361908741) (lf 1531963) (lf 128108608413863) (lf 3375457)) (node (lf 954848892909928580) (lf 13758931077) (lf 140203773452495) (lf 116557896908816)) (node (lf 125906229469349) (lf 16040845519) (lf 1711436586065690684) (lf 139649252048936)) (node (lf 15906349229) (lf 68725987057693) (lf 3309861) (lf 15772467302))) (node (node (lf 1188972292932182020) (lf 4094074925) (lf 66527500754985) (lf 3506535)) (node (lf 10478164998020038606860) (lf 1712327) (lf 1657384043480219696) (lf 116558702215196)) (node (lf 783718705347707014) (lf 14698602707) (lf 141304358887647) (lf 1753283)) (node (lf 16040452263) (lf 69825498701915) (lf 3391797) (lf 16040452263))) (node (node (lf 918828891648401540) (lf 1564735) (lf 893035) (lf 3359091)) (node (lf 122058542678170) (lf 1794255) (lf 1859763) (lf 1335363)) (node (lf 8560118009301034123428) (lf 1108007568553951430) (lf 3187075) (lf 17047249022)) (node (lf 97318390276241) (lf 9371954918371161194702) (lf 3408193) (lf 97318390276241)))) (node (node (node (lf 1597575) (lf 846777897163571348) (lf 130307497435301) (lf 3375445)) (node (lf 1220629) (lf 811075) (lf 1067481769849749676) (lf 3383707)) (node (lf 29139809902597) (lf 5436465223) (lf 8389615675) (lf 98967321215016)) (node (lf 3288703013) (lf 14698569883) (lf 3408153) (lf 15033262176))) (node (node (lf 10000375941) (lf 94905178124558541550665754) (lf 9076870068535266394310) (lf 3490145)) (node (lf 155037179543579) (lf 1630279) (lf 1144045712696983758) (lf 126453501706256)) (node (lf 6641602578041397330052) (lf 6510223439) (lf 141304224653501) (lf 14362771508)) (node (lf 3288719399) (lf 139103322218715) (lf 3326247) (lf 16643981419))) (node (node (lf 92918464454789) (lf 8389107757) (lf 8121032745) (lf 3342701)) (node (lf 121506572230797) (lf 1613961) (lf 811091) (lf 126454307012636)) (node (lf 26940786663433) (lf 1744981) (lf 9445881521099733975230) (lf 15302418532)) (node (lf 1450033) (lf 1576329145188302926) (lf 3522869) (lf 1450033))) (node (node (lf 113809185431687) (lf 1040447) (lf 1941739) (lf 3408249)) (node (lf 10805813393) (lf 1679437) (lf 16712130791) (lf 1753123)) (node (lf 8560118009301034107016) (lf 1843415) (lf 3293443) (lf 126458065109076)) (node (lf 3959857203) (lf 193520556818512) (lf 3522881) (lf 3959857203)))) (node (node (node (lf 1089541) (lf 4228276263) (lf 1062975421309026468) (lf 3490133)) (node (lf 3556941829) (lf 1859779) (lf 7449927759) (lf 3506559)) (node (lf 55528894275589) (lf 7449731143) (lf 16980599003) (lf 14362673192)) (node (lf 7315234853) (lf 68725987057755) (lf 3522841) (lf 139653010145376))) (node (node (lf 13355786375) (lf 16845889723) (lf 9076870068535266164902) (lf 3391845)) (node (lf 120407060603027) (lf 13893165191) (lf 7449976913) (lf 138548129792016)) (node (lf 56628003282983) (lf 6510223377) (lf 1139548160517701820) (lf 12080472116)) (node (lf 7449468967) (lf 139103322218709) (lf 3522857) (lf 17046683755))) (node (node (lf 1155085) (lf 139100906021045) (lf 16712016103) (lf 3342703)) (node (lf 8117414157133615939732) (lf 745551) (lf 2056439) (lf 138548935098396)) (node (lf 10920940888539839889416) (lf 1531274456545771540) (lf 141304359002361) (lf 1925187)) (node (lf 3288703017) (lf 17114603743) (lf 3522871) (lf 3288703017))) (node (node (lf 13892706439) (lf 17114325179) (lf 1941613) (lf 3506553)) (node (lf 1335331) (lf 6241755205) (lf 16577781975) (lf 15301640227)) (node (lf 10994736881380318609442) (lf 2040021) (lf 3449251) (lf 138552693194836)) (node (lf 12550824083) (lf 1859683) (lf 3293509) (lf 12550824083)))) (node (node (node (lf 4630585349) (lf 136901614280873) (lf 13208364209916567371814) (lf 3244383)) (node (lf 99516339626131) (lf 55531042021381) (lf 7449731119) (lf 10939924496)) (node (lf 99517413531813) (lf 16040730831) (lf 16846119099) (lf 11275165736)) (node (lf 11879686285) (lf 68725987057749) (lf 3490077) (lf 136354743648356))) (node (node (lf 1122313) (lf 1548349) (lf 66527500755045) (lf 3359079)) (node (lf 1286173) (lf 127008023109831) (lf 1657385143260479568) (lf 92369446043676)) (node (lf 96218610196615) (lf 1728595) (lf 1720444884832075870) (lf 139650057355316)) (node (lf 11879702671) (lf 139103053717661) (lf 3260715) (lf 139654889193596))) (node (node (lf 95118293082253) (lf 139100905971869) (lf 136904835899561) (lf 3457393)) (node (lf 10805797007) (lf 1695949) (lf 2056419) (lf 12080021539)) (node (lf 101716168335525) (lf 14295802005) (lf 141304291885280) (lf 16644595832)) (node (lf 401449) (lf 140202699579599) (lf 3277117) (lf 401449))) (node (node (lf 7674638247921714299016) (lf 175926021685296) (lf 8389501005) (lf 3375485)) (node (lf 811043) (lf 15906513101) (lf 3080313) (lf 1925155)) (node (lf 1925293) (lf 6376104027) (lf 3383707) (lf 15436791910)) (node (lf 1387141674136125476) (lf 59930162520133) (lf 3293511) (lf 1387141674136125476))))) (node (node (node (node (lf 1597573) (lf 99517816152213) (lf 13134568226422340206628) (lf 3293515)) (node (lf 12013756563) (lf 565315) (lf 139104127590573) (lf 3506557)) (node (lf 1351717) (lf 15906480269) (lf 2056315) (lf 16912769148)) (node (lf 1925307) (lf 14832853203) (lf 3293453) (lf 17047404670))) (node (node (lf 10000343173) (lf 4228358203) (lf 131407143526599) (lf 3408225)) (node (lf 172041) (lf 15369674949) (lf 140203773452463) (lf 14362476560)) (node (lf 125905424130181) (lf 16040714383) (lf 1711436586065559612) (lf 12080144436)) (node (lf 15906218125) (lf 68725718556749) (lf 3211559) (lf 136354877866086))) (node (node (lf 92918464454791) (lf 4094074909) (lf 8121032805) (lf 3539303)) (node (lf 10478164998020038557708) (lf 1908935) (lf 1007715) (lf 14362574876)) (node (lf 1035923583015338118) (lf 14430134419) (lf 141304358887615) (lf 15033172035)) (node (lf 16040583343) (lf 69825498701903) (lf 3424565) (lf 16040583343))) (node (node (lf 918828892453707908) (lf 516155) (lf 909419) (lf 3391859)) (node (lf 999903581619568782) (lf 1794243) (lf 1728691) (lf 1597603)) (node (lf 8560081976655523119240) (lf 15101255893) (lf 3195139) (lf 14363033684)) (node (lf 97318457409704) (lf 1843297) (lf 3440961) (lf 97318457409704)))) (node (node (node (lf 1335443) (lf 828761849185206420) (lf 1062977070778040516) (lf 3391829)) (node (lf 1946329093) (lf 1614019) (lf 1135037413930401964) (lf 3408255)) (node (lf 55528894308389) (lf 6376005711) (lf 8523833435) (lf 11274838056)) (node (lf 4094042157) (lf 9224371956933029675162) (lf 3424537) (lf 15772418144))) (node (node (lf 11074117765) (lf 12819341499) (lf 9076870068535266394278) (lf 3514795)) (node (lf 10537361555) (lf 179225630400578) (lf 1144045712696983726) (lf 9664552976)) (node (lf 8412490009117514285188) (lf 6510223437) (lf 1153060609606910172) (lf 123157382692916)) (node (lf 4228259887) (lf 139103053766869) (lf 3408169) (lf 16644923512))) (node (node (lf 9731907717) (lf 8389107741) (lf 136904835916005) (lf 3211631)) (node (lf 121506572181645) (lf 1044949476048404616) (lf 811059) (lf 10469859356)) (node (lf 26940786647049) (lf 46734814781461) (lf 9445881521099197104318) (lf 15435874371)) (node (lf 3288719401) (lf 140202833862871) (lf 3359031) (lf 3288719401))) (node (node (lf 11745239183) (lf 8523341871) (lf 1958123) (lf 3424633)) (node (lf 15100813469) (lf 5436448837) (lf 16712130775) (lf 1753251)) (node (lf 385069) (lf 16711950551) (lf 3326211) (lf 14227955796)) (node (lf 483379) (lf 193520556802128) (lf 3547567) (lf 483379)))) (node (node (node (lf 872488965) (lf 417831) (lf 1062977070777794724) (lf 3539285)) (node (lf 5704425477) (lf 1613893) (lf 7449927727) (lf 3539327)) (node (lf 88253503491431971867082756) (lf 7449862223) (lf 16980598971) (lf 123156577386536)) (node (lf 7315365933) (lf 53332555816989) (lf 3244315) (lf 126459138850916))) (node (node (lf 11208351879) (lf 12550824091) (lf 9076870067985174806694) (lf 3424613)) (node (lf 120409073885339) (lf 15503909063) (lf 7449976881) (lf 139647641436176)) (node (lf 6912548903) (lf 14027448465) (lf 1153060608667254972) (lf 15772057652)) (node (lf 7449600047) (lf 139103322218701) (lf 3162411) (lf 17047576702))) (node (node (lf 9887797121270329483268) (lf 139100906021021) (lf 136904835915945) (lf 3375473)) (node (lf 8117414157133615939724) (lf 876623) (lf 2023651) (lf 139648446742556)) (node (lf 10920940892388331929608) (lf 1531270608053633044) (lf 141304359002337) (lf 1597547)) (node (lf 3288702993) (lf 140202699612375) (lf 3522875) (lf 3288702993))) (node (node (lf 114908697043081) (lf 17114325167) (lf 8389501029) (lf 3539321)) (node (lf 303139) (lf 7315497029) (lf 2039929) (lf 15302156388)) (node (lf 1433773) (lf 2040033) (lf 3457285) (lf 139652204838996)) (node (lf 837768498751226002) (lf 6913040483) (lf 3342661) (lf 837768498751226002)))) (node (node (node (lf 2483200005) (lf 12416614568) (lf 13208337187768711561254) (lf 3293535)) (node (lf 117110136283283) (lf 11953868503918561476612) (lf 69826438291535) (lf 92368640737296)) (node (lf 95119098552453) (lf 14966972615) (lf 2072701) (lf 15771959336)) (node (lf 15906250925) (lf 53332555767837) (lf 3522845) (lf 138553766936676))) (node (node (lf 1140924421) (lf 4094124085) (lf 57731273498665) (lf 3408231)) (node (lf 10478020865789331144716) (lf 118211393151111) (lf 1657385143260479536) (lf 98966515908636)) (node (lf 127005338443943) (lf 6107603027) (lf 1720444884832075838) (lf 14227767363)) (node (lf 16040468655) (lf 139103053652125) (lf 3309867) (lf 16040468655))) (node (node (lf 112710479126669) (lf 139100905906333) (lf 15638241449) (lf 3482023)) (node (lf 12819062927) (lf 1679555) (lf 2056403) (lf 12080930868)) (node (lf 101716705222823) (lf 990909030104334484) (lf 141304291852512) (lf 16912449603)) (node (lf 3288670225) (lf 14967038159) (lf 3326269) (lf 3288670225))) (node (node (lf 7674638256168252850316) (lf 21475344444) (lf 8389500973) (lf 3391869)) (node (lf 1351843) (lf 14832738501) (lf 25233924200) (lf 1335403)) (node (lf 1433763) (lf 6376087635) (lf 3178761) (lf 1753195)) (node (lf 1387141674136125460) (lf 55531981545509) (lf 3342663) (lf 1387141674136125460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x163c314c6710c51 0x28409182128f7f 0x1f0e28485408f83 0x1f1629184c906a5) (w 0xb3a3e3c4c90a81 0x1a0431a47c988b2 0x7fa3e6c6590f97 0x1f460f587cf8132)) (q (w 0x162c3e9c68d0b9d 0x1f5e340867e8fab 0xfac29187d98c4e 0x1f7602080008fb7) (w 0x14ba3efc4930a7d 0x1a3434547e18a26 0x19623f2c67d0fc7 0x1f9e25e85230fae))) (q (q (w 0x1fa6123809103fd 0x15543f047eb89a2 0x1fb61fb841a8fc3 0x19aa2ccc6810b31) (w 0x13f43f7c68b0d1a 0x171c338859a8fe3 0x17920fdc1fb018e 0x19ec30147f38d02)) (q (w 0x192632886488feb 0x18923fbc5130a65 0xfb43fcc68b0d1a 0x15f433284d28ff7) (w 0x1ff633885c68ccb 0xea3ffc4410985 0x1a0430748018572 0x10ca402c6271007)))) (q (q (q (w 0x18bc3164807856e 0xfb4405c5eb1013 0x203e3f985c4901b 0x166c408c6710c21) (w 0x14c21acc0c706b2 0x1e6c0c4459b8a26 0x204e07f811d024a 0xea40ac26d0a81)) (q (w 0x1a342f148178282 0x206e2ab87f69033 0x86c40ec7d30bc5 0x832410c281103f) (w 0x7ac100482389b6 0x209e23a8534904b 0x13bc3c348298722 0x1a3432b482b89d6))) (q (q (w 0x1672417c63d105b 0x1a0432c459d8af2 0x13f42bc86749063 0x188430348338c5a) (w 0x20d60ba82db0b7e 0x27c41bc1f30419 0x20e615c8012813f 0x17060ba85710b81)) (q (w 0x20ee2e286810cd9 0x20fe412883d89fa 0x622420c25d0a65 0x1a042e248438a2e) (w 0x1c143ae8012908b 0x185431785ca8ebb 0x184a423c3570402 0xfba424c6390cbe))))) (q (q (q (q (w 0x2064345484b900a 0x213640782829033 0x1852425c84b06b5 0x1554282484f8c5e) (w 0x874282485189d6 0x20e6148883890a7 0x215607f810102d1 0x19ba42bc4750a6d)) (q (w 0x216e2f388598ce2 0x217e140885d89f6 0xd5c430c8030cd9 0x1a3431e486389fa) (w 0x1a3628785408c7b 0xbaa432c515071d 0x13441ab48678766 0x16fe2df817490d3))) (q (q (w 0x14fc416c82d0d15 0x11640a0816a90d7 0x21be1dc884090db 0x2d61a480b5071d) (w 0x9fa430c86109f1 0x1ff4341481d903a 0x19c434147fd83fe 0x774426820290e3)) (q (w 0x11dc2944873821e 0x21de40781fe90eb 0x208243cc1dd0505 0x15543c3826d03ba) (w 0x21f6208876a90f7 0x86a43fc26d0435 0x19fa40ec26d103a 0x220e13f88818fe6)))) (q (q (q (w 0x22162d886710bcd 0xf92443c301091d 0x3a4070831f0716 0xc7e153841281c3) (w 0x15221c5c4d103fd 0x19a42b448898a26 0x223600085bb1117 0x103c20981a3091d)) (q (w 0x224612d8188911f 0x2242449c6710b61 0x222c302489184aa 0x542445c2db0002) (w 0x7ac0fe48958b62 0x22663348604912f 0xe3a410c26d1041 0x62244dc0b30766))) (q (q (w 0x1214207489d83e2 0x22861368280913f 0x13a2451c4850821 0x86a452c1f50a2e) (w 0x7ac10d48a7899e 0x95c12f81889153 0x219e1df886684af 0x3a4071823304f1)) (q (w 0x15be2b8856e8467 0x5b4209819f110d 0x15c610e81250822 0x18d41a984cd0809) (w 0x103a31ac5730c1e 0xfaa443c353052e 0x27441b48ab8c4e 0x22b63e08013106f)))))) (q (q (q (q (q (w 0x22be224810f02a5 0x22a2458c5090a45 0x13341ab48b384da 0x22de28a84e8916b) (w 0xd521c4c3e50712 0x62204dc39f0136 0x145428b82eb0916 0x219c12b85370a66)) (q (w 0x1f663ec83ee87cb 0x22e61f5880b04fd 0xd8c45dc21d0e59 0x51421284ed0a0a) (w 0x22f601c81010382 0x15f42e182490fa1 0xfaa45fc21b0b9e 0x22fa460c39d100a))) (q (q (w 0xe74460835509a2 0x22f404c82650786 0x9240ff48bd8262 0x103c23b877a917f) (w 0x19fc29188c188ea 0xb0c1f586270ae6 0x22f42a5850706c6 0x10ac21284ed0786)) (q (w 0x149a45ec39d0852 0x203c13f48839106 0x924462c1ff1187 0x231e398809903d6) (w 0x19f42be85cf1151 0x232415b872c9193 0x11dc20888c69193 0xe74464852308ea)))) (q (q (q (w 0x51410e815d118f 0x141c13281c10a0a 0x13b445e85490aa2 0x109401c81310202) (w 0x152245ec4290856 0xd8c2a848c986c6 0x11d423b887c9197 0x15cc283867f0a4a)) (q (w 0x9fc1f085e50a92 0x5741b5872b0492 0x9940e08145043a 0xe408085051196) (w 0x23361ba876690fb 0x1094215842910fa 0x774140487d89da 0x21f645e887c919f))) (q (q (w 0x149245ec51b0311 0x234612482831102 0x23322cac57b0b29 0x11dc46848d3856e) (w 0xcd41f648d183ba 0x235e23b852291ab 0xfba46cc0930d7d 0x9b446348db8656)) (q (w 0x1cf4284850502ba 0x10a4212813109da 0x23764088682918f 0x11d414b852306b6) (w 0xd5246fc4110826 0x1854470c5270992 0x172c2ba85790d06 0x9243e885c78b8e))))) (q (q (q (q (w 0x231c30ac099073a 0x231e21284ed10a6 0x15ac471c5690001 0x15d4308835491cb) (w 0x149c0ff868309a2 0x392473c2490b8e 0xb0c46048e98162 0x23ae2128429056e)) (q (w 0x233e13688cf0e29 0x19fc2b985e5056e 0xe7428488eb0a46 0x231e43e88d3118e) (w 0x231c469c2b70f0d 0x264473487d90fa 0x239e0e68280918f 0x16c2475c08d06b5))) (q (q (w 0x15ec2da46298c52 0x17562bd85d48b6b 0x8343e081f30025 0x23be09f818891db) (w 0x1732412c0991049 0x22340ba457b8af6 0x223623a85228b9b 0x26426585c703fd)) (q (w 0x171e38688c70492 0x154a463c5bb02e9 0x132c283821b04ca 0x15d42e786830a46) (w 0x23c630686110afa 0x237629188dd06a9 0x19f41aa84c90a45 0x134446e48f38c1a)))) (q (q (q (w 0x131c20248f58996 0x23e630282da91ef 0x23ee12c82530311 0x14a2476c21d11da) (w 0x132429348819102 0x183c33f835311fb 0x197c32e48ff8ae6 0x1314480c62b0cbb)) (q (w 0xf0c2a9490387de 0x232628988c8920b 0xe3a483c4e10421 0x242628c83db0166) (w 0xbac0c484890821 0x51428c851b02ba 0x232c1b181c10a92 0xe408082910a0a))) (q (q (w 0x12261a388a486c7 0x80228dc1dd115d 0x3b4041486990d2 0x242e04c8200915f) (w 0x7da46cc09911b1 0x1740d441f7810e 0x243e2f38280921b 0x1042488c0b10475)) (q (w 0x1f540544913890e 0x15023eac0991152 0x245e43f89158996 0x158e2b285630001) (w 0xd52456c21d1159 0xd5248cc5730c1e 0x197c2d9491b873e 0x1e1248ec5910b67))))))) (q (q (q (q (q (q (w 0xe7c1f5491f856e 0x22f623988bc9243 0x149c1f585071209 0x15cc2bc867f0c5a) (w 0x15e614185e50bd6 0x18b607b80fb1215 0x1464482c3db0aa5 0x24961f3855c9247)) (q (w 0x11430c86790afd 0xcd419f801d079a 0xfbc1aa835b061e 0x189c30880a907d6) (w 0x1a0c2b985750b1a 0x14e446085230cfe 0xfaa308c39d124a 0x230431388f10786))) (q (q (w 0xd543c3860f0ae6 0x18441ce84c90a12 0x4c427681490586 0x21f4214842b084a) (w 0x2a2308c2b7123e 0xa5c46046198fba 0x183c33f835b0a46 0x15a430c858d0ae6)) (q (w 0x90c0ba85bb0ad6 0x24940ee8579049a 0x1dfc3768743073a 0x15cc1e188aa8af3) (w 0xd543c3860f0aa6 0x15e426485070a12 0x1c540d581c1073a 0x4042768611028a)))) (q (q (q (w 0x10a421584250072 0x15e615b891f10fa 0x184608088ed0289 0x1dec23a84c9110d) (w 0x183c43a85290a4e 0x90c2e647dd8cfe 0xe743ee8875849a 0x1f763bf86ed0e86)) (q (w 0x15cc2f2887510f1 0x6ac09f87150fba 0x25c04986c70c22 0x18543968579011a) (w 0x1d0c376877f0f02 0x10a421280390522 0x238a2bcc91f056e 0x16ec412856b0036))) (q (q (w 0x74c2be81750b86 0x20842e7823f048a 0x7ac43f87d5103a 0x19c42c745bb84da) (w 0x1dfc2dd87868b1f 0x155409887430dda 0x1f5648c85e48c23 0x189c14084b907dd)) (q (w 0x14fc30785730bca 0x9b443f84cb06aa 0xadc2aa87870262 0x173c049839f0af2) (w 0x134443f468b8d16 0x1e1c098868b0fbb 0x173c2bc82b70aaa 0x54608381508d17))))) (q (q (q (q (w 0x15fc2b486190089 0x180430285650ad6 0xf14197833505b6 0xfac1f7801d078e) (w 0x183431280a906b6 0x24c345857d0b16 0x1dfc3768743073e 0x15e415b85550f0e)) (q (w 0x84402181508acb 0x3ac07680c90d4e 0x15d41c485b101d2 0x7042f382b303d2) (w 0x233c0ee887b0386 0x9744568715028a 0x1cb43c385650d8e 0x13b414885550c22))) (q (q (w 0xe4098810107ce 0x54615b85790852 0x15d402181071129 0x3242f386a70422) (w 0x38407588cf01da 0x138428983890f0e 0xa4412e88670a66 0x1c540ee878107ce)) (q (w 0x233c26887d481c3 0x144c2a5438990fe 0x24c1c487870acb 0x70407086c7073e) (w 0x40442981450386 0x230a070c0390262 0x91c2a587d104ca 0xf943c386c70a26)))) (q (q (q (w 0x87c396813f0b76 0x1bb43bf878101c2 0x4c408082910e86 0xacc28284290856) (w 0x1094276857902a2 0x183a070c5cf056e 0x1fac04d41c38fe6 0x16ec45d88ce8137)) (q (w 0xe263a186ed0efe 0xf941f5839f0d8d 0x159444481c10786 0xa4408087810f0e) (w 0x10ac1c486250566 0x1414070857d0bc6 0x15e421284ed02a2 0x1d9a070c131056e))) (q (q (w 0xfb2070c0e1056e 0xdd407041518972 0x1424136888281c3 0x15cc33f85228713) (w 0x157629c855c87cb 0x2a22b4c2490a49 0x202c1f7456b812a 0x15d604280e28ae7)) (q (w 0x8e611c823709d1 0x15e616d87f50c35 0xddc3bc457d879a 0x5140e088cb0b63) (w 0x16c201cc0390202 0x1ff4292414581c2 0x11dc0f580990492 0x1cbc3b487930f12)))))) (q (q (q (q (q (w 0x11cc283836306de 0x23241b583e10a92 0xe44298145057a 0x10ac214842509da) (w 0xddc3ca403981c2 0x146a01cc0e10072 0x5162e286810b5e 0xd8e20983010821)) (q (w 0x54a1b7c4750821 0x93c14144258b6a 0x234c2ac87788853 0xe615b80e10072) (w 0x146e10084cf080d 0x2022d7c86b097d 0x124c29e45bb80de 0x173e1d583548b8b))) (q (q (w 0x10ca302c6710d21 0x183e276844f07f2 0x622308c05d01b5 0x21c431b4619894e) (w 0x7c4097820a8c6f 0x41c109417b82f6 0x196e338865a8d17 0x1f5620e8641097e)) (q (w 0x106a3e6c7cd097d 0x11d429847eb898e 0x181630286408fe7 0x1492321c65f0c85) (w 0x197c31c47f588ee 0x1ff6438866e8c73 0x13e2433c4f90a4e 0x21c63e1886b8fde)))) (q (q (q (w 0xa601380290425 0x1db2345c08d0d15 0x139410548758926 0x21f6272820e90f7) (w 0x2022b7c56f0001 0xeac294488380d6 0x22ae40c8542912b 0x173a456c3f70839)) (q (w 0x196c33745cf90c2 0x19be24984be8cb7 0x19fe33f8831097d 0x107a2f6c5ef0bd9) (w 0x6640f3483187ee 0x218628485268333 0x29245dc0710651 0x1902460c0090006))) (q (q (w 0x216c14046418ce2 0x22642f9467189fa 0x153244cc2a105b6 0x230e45e818904ea) (w 0x153e2a784d50aa1 0x3fc01781a1025d 0x4be23784ac805f 0x12ba0d0c46f0961)) (q (w 0xa4c1a544ad88de 0xa3e14782aa8697 0x12ca0a3c101028d 0x11b424642ab88de) (w 0x123e236848e891b 0x7da096c0ff0259 0x119424141f7846e 0x4ee07c813a846f))))) (q (q (q (q (w 0xaba150c2870541 0x3dc08b42898512 0xa7e143829e822f 0x462157c4670945) (w 0x3dc08d411981ee 0x120e025886c8237 0x20bdc18502f5 0x159c00041858ada)) (q (w 0x962bb80248003 0x5d2251c5b702e9 0x16f40ba44af8b72 0x8b62eb822c82eb) (w 0xb6a258c60105b5 0x181c16d44b38c06 0xb6e30482da8aa3 0x134a18cc60b0631))) (q (q (w 0x92269c6810cce 0x18bc2c940258cbe 0x15b62f7859e8acf 0x128a116c5ef0459) (w 0x19e425844a38cf2 0x15de33d85da8963 0x12ba000c67b0001 0x19ec25944af8cf6)) (q (w 0x164e33485a28967 0x17ca2cfc6690b51 0x19a42fd45a38cd2 0x5d632881748b53) (w 0x161a2c1c6210b05 0x18842c445878c42 0x16de31085f48b13 0x187a2dcc6210bf9)))) (q (q (q (w 0x18840c245bd8c42 0x15463108550830b 0x16122d6c5e10b59 0x17842ef45858bc2) (w 0x176e3ac80128baf 0x4a171c2e30025 0x1b8c00942938526 0x17863ab80128bbf)) (q (w 0x4a142c2850025 0xa5400942918522 0xb7e16f8012852b 0x4a173c2e70025) (w 0x1d3400945ef8e22 0x17d63a080128be7 0x4a2fdc7610025 0x1d1400945fd8eca))) (q (q (w 0x180e3a880128c03 0x4a303c7490025 0x1a8c00946098e52 0x4e36180128c17) (w 0xbaa008c01105d5 0x1c175461f8dce 0x3600682ea800f 0x176a175c7010c3d)) (q (w 0x40c0fb45db8e02 0x177e07a85de83ef 0xa122f0c6ff0bc1 0x41414a42858dca) (w 0x17be36d85ee852b 0x17d22f9c6f70be5 0x1c1c2fd45f58dd6 0x17f638585fc8bf7)))))))) (q (q (q (q (q (q (q (w 0x180a300c6ef0c01 0x1bcc30346038df6 0x182636f86088c0f 0x4a305c69d0c15) (w 0x11742b840138d76 0x146e087851a8ae3 0x14a430fc4750829 0x18be42e82828c43)) (q (w 0x1d72328c1ed0b99 0x1ebc003800d0022 0x17943e584068cbf 0x11dc4688283098e) (w 0x9fa333c449021e 0x1cca334c4fb10b6 0x78442f46798926 0x1a0622387308cf7))) (q (q (w 0x1daa34ec4470f3d 0x216c27e46a3888e 0x172431c84068d87 0x1b9e42681fc8dc7) (w 0x199e0ee82490ccd 0x1ec01780cf0425 0xecc32f8071066e 0x124429f4711877e)) (q (w 0x1ca626e8507086e 0x20a3a0c5111029 0x8f414147458656 0x7c4018820a8e93) (w 0x17c414f417b82f6 0x101425881110e9b 0xe841968751880e 0x1314263850b073a)))) (q (q (q (w 0x1f5c32e87f50a52 0xa0c2f285e90f96 0x1d5e0ee84770892 0x1a243acc5ed1141) (w 0x148a3b0c5090a46 0x153c28384910cfe 0x131c291467f8a9a 0x1d963e587d7080e)) (q (w 0xa0413283e10cfd 0x1eec27987650bca 0x77423b84490ec2 0x1d8619f888a8cff) (w 0xa0425f81b70b81 0x142c2f6865d05b6 0x1732426c6170c26 0xcbc481485b84d6))) (q (q (w 0x89c41a485d88f2 0xa0419f810b0366 0xd540ac81570506 0x163c40185b30bce) (w 0x1646054858d0b22 0xefc436c1a30919 0xbc27080db0a62 0x222a464c213041a)) (q (w 0xfbc00b833f061e 0x31c1aa80a907d6 0x1664401858f1012 0xa0c2f285e70bd6) (w 0x7741cf809310ba 0x1d0c376825d0d8e 0x222e11e84490efe 0x1d0c44587570f09))))) (q (q (q (q (w 0x21b2445c23d0efe 0x14c4299820b0606 0x1992436c4d509b6 0x1043b08355109a) (w 0x112447988f50b22 0x210a426c47703ba 0x210e29b8533033e 0x1532465c1350b99)) (q (w 0x124425f48cf8a26 0x166c2b2847511a3 0x8f4436826d0eee 0x774140828304ca) (w 0x19cc32e86770bda 0x216a469c6a30a02 0x1cfc37480a90082 0x23c472485b8ede))) (q (q (w 0x128c46385d904a2 0x124425f847b10b6 0x144c13583e10aa6 0xa0c132822709e6) (w 0xf9c0ee82810abe 0x1cfc374851f03f2 0x5ec10645d98ede 0xadc1b2417b83e2)) (q (w 0x1dac2ec88d290b7 0x197433b85950bda 0x1dcc35185010ce6 0x1a361e2868c8bb3) (w 0x234e196832f05b5 0x84424684e10a69 0x36c017805d00be 0x238e23c84bc805f)))) (q (q (q (w 0x22b2476c08f0151 0x20a426248f1826e 0x524111482987de 0x17663b385d911e7) (w 0x55a47ac1f11221 0x119c25f491f8432 0x3dc0a9492588ca 0x145411d40f781f2)) (q (w 0x197c0c480af03e6 0x1ac038806f0eba 0x20402d805f00ba 0x249e3d787050106) (w 0x14541ec83451135 0xcdc19c865e9137 0x22a494c03d124e 0x27405781f3068e))) (q (q (w 0x13c024875c9257 0x247a493c32b124e 0x226c494491f8b6a 0xd5402087609253) (w 0x24b61cf80930152 0x24be2a8864b046d 0x444201876106a5 0x25c2b7493182b2)) (q (w 0x1042b749338152 0xb6a499c933126b 0xfbc1f6839b078e 0x14d249bc93311a6) (w 0x1fe41f54907920e 0xe4c1e2868d0ff3 0x11e424c82da9273 0x197449dc4c50986)))))) (q (q (q (q (q (w 0x24cc49b88d30c56 0x564088856e926f 0x16cc3394935926a 0x1c0c07b85b38a02) (w 0x249432d8500927b 0x2341ab465b8f5a 0x1134224879c927f 0x250e1c983529283)) (q (w 0x25161c983c507d5 0x251e27983e1119d 0x215a4a4c4f3119d 0x215e1f784c50722) (w 0x55c10b83ff09a5 0xc0c246421782b2 0x1f8c3e383549297 0xfac31386251006))) (q (q (w 0xd5c34584088f8f 0xa2c143828d0e96 0xa8405382168d17 0xd541a98381012e) (w 0x234c1c9833f07d6 0x88c34589330bee 0x19dc2da85950292 0x202433687cb1006)) (q (w 0xcbc4a085010cea 0x25361f08552842f 0x85c414494f8922 0x202432d893d0a26) (w 0x1404339865d0cea 0x232210bc9410bb2 0x1adc36b808d01da 0xe4c19f894506aa)))) (q (q (q (w 0x1a2c496893311a6 0x157c4a081490446 0xcbc196833507ce 0x197410b855f10ae) (w 0x165440187cb1012 0x19dc33686750ce6 0xf9c280893d0cb6 0x62210bc5d91282)) (q (w 0x24ac493818b037e 0x61436985bf01da 0x165448f892d0082 0x1ebc3d687030e0a) (w 0x1acc197832d0eb6 0x66232dc265066a 0x7cc0768927037e 0x24c10682130da6))) (q (q (w 0x154419f8355011a 0x11ec29a85bf0722 0x196c33184bf08ea 0x9ac1f085530922) (w 0x1eb4381826504ce 0x144c0a482230eb6 0x1acc197832d09e6 0xf40ac465b866a)) (q (w 0xbc1098711020e 0xcfc1aa808d01da 0x24b446986d30726 0x179c2c788931266) (w 0x1c0c4a0865b0502 0x5ec3ce875b0f5a 0xcbc19681490446 0x12fa32dc3350d66))))) (q (q (q (q (w 0x154c2df849108f6 0x247c02083e1030a 0xa04132826704d6 0x185c30985ed0cba) (w 0x13cc3ad87ad0e06 0x6240df89288d17 0x16fc369818b01da 0xfbc0c286b3073e)) (q (w 0x247c40480410086 0x124426186630cc2 0x99c13583e10aa6 0x1eb4381870504ca) (w 0x13cc289875b0f5e 0x197440488288cc3 0x198414085e90bd6 0x2504289868b0cb6))) (q (q (w 0x524111817b0f3a 0x179c2c7893682f7 0x1eec13682811272 0x1eb4381894102f6) (w 0x14ca0bdc79d0eb6 0x5d42ee465b8a2e 0xe6c42e417584a2 0x85c0bd87828cc3)) (q (w 0x28c017417b8bb2 0x234c49d402f877a 0x1b1a10bc9350d1a 0xa7a017c6a7005e) (w 0x44620284070222 0x17662df80410309 0x99c135891f0496 0x3dc2f682810506)))) (q (q (q (w 0x176448f468b8b6a 0x4dc20f45d984d6 0x215e1b4817a8e23 0x10c01780ed0d4d) (w 0xa04345891f0d8e 0x249433b85ed0292 0x1d0c28086730cba 0xbe0bd894110ae)) (q (w 0x197a181c3030a65 0x1e0a42bc3df07b2 0xbc0bd885d86d2 0xfdc249841a805f) (w 0x232619683ee82f7 0x249e330839f125a 0xbc11e89410c5d 0x24b61b487729253))) (q (q (w 0x1eb43818941124e 0x163c404879d0eb6 0x17942f385eb1006 0x24a43c186d30506) (w 0xbe017823d04ba 0x20a493c4cb0435 0x220a494c05b009e 0x11d425e48838092)) (q (w 0x24de19783ee926b 0x24ee23284670979 0xba49ec3170979 0x11dc202402f83ba) (w 0xa1c146874b0ebe 0x254e1ce83ee92a3 0x234a4aac5090fe9 0xfbc285822b0b82))))))) (q (q (q (q (q (q (w 0x1d924abc5290a46 0x16fa3b2c477073a 0x54c269813303de 0xd4c0c2840307fa) (w 0x24c419f83810082 0xfac1f7832d11a6 0x11ec33080f71006 0x130c18b83ec87fb)) (q (w 0x24c649288d305b6 0x1d46263850b0ea1 0xe4c2a783fd11a1 0x24cc3de893107c2) (w 0xa04330826504da 0x20242ca85ed0f3e 0x19b43e589510cea 0x249433b85b501ee))) (q (q (w 0xff628086730cba 0x12fc14081b712ad 0x1f5c3b284770216 0x1762468c39d124a) (w 0xa0c1408243049a 0x1f2c4a885ed07fa 0x19dc2da80f70cda 0x1404339865d124a)) (q (w 0x255c1ca893087fb 0x93419781b70b82 0xa0426284bf0486 0x1dd43b584770506) (w 0x3dc492856107fa 0x16d42f683e703ba 0x19d440487d70cee 0x1f2c4a886730cba)))) (q (q (q (w 0x250401785010cda 0x1766235852287fb 0x5642058041053d 0x170411388709267) (w 0x6dc1404957855e 0xfdc499810b12ae 0x12cc2f8864f0222 0xe541f489310962)) (q (w 0xcbc3a887f50a46 0x11dc26284bf065a 0x19b43eb87cb0bda 0x16d407b86751012) (w 0x19cc32e89250cee 0x7bc26941118a02 0x1d4628685268c9f 0xff2498c4f30aa5))) (q (q (w 0x234408843fd86d2 0x1bb43bd878503ba 0x202432e895107fa 0x19d433985ed0f96) (w 0x250428086770cda 0x220c3ae4111805e 0x88c10943fd9252 0x2134083808d11a3)) (q (w 0x8ac2b0867f049a 0x14a4291823d098e 0x1eb4381814907ce 0x240c19686610eb6) (w 0x19fe3dc84770f06 0x99429d854f0f75 0x12441e185610502 0x197440484bf07d6))))) (q (q (q (q (w 0x1a2434286870bda 0x1ee423b83e70cfe 0x1e743c18941125a 0x14ee0ee802f0222) (w 0x14ec33fc39d1259 0xbc08887830f72 0x6bc0d8853e805f 0xa2c14383528223)) (q (w 0x6b449381108a77 0x15bc2fb4685835e 0x24ce1438021053e 0x22424abc469080d) (w 0x2566080846f038a 0x14a22ecc4650bb1 0x90c3a8495b831e 0x6c40d688ac8ea3))) (q (q (w 0x257e04b80a892bb 0x18e433949618082 0xfdc27f840712c7 0xd6c14c876092cb) (w 0x106a4b3c53b06aa 0xa7a4b4c313062e 0x165433b45f78bee 0x25b61f087bc92d7)) (q (w 0x10124b7c2650435 0xbec205497187ee 0x138429942fb85ea 0x25ac28049738422) (w 0x25de15b842c92eb 0xf1c1f683110a79 0x255e232895692f3 0x14924bdc26904fd)))) (q (q (q (w 0x7c0aa48f791ee 0x4400685f292fb 0x6444ad497f800e 0x13cc26f885a92b7) (w 0x260e2b0854c9303 0x24740ac49819302 0x16cc0ac491d8152 0x16ce083840a82b3)) (q (w 0x261617782f30c69 0x10122a0c3c70a81 0x14fa4c3c46508d2 0xda439f49898a22) (w 0x13fc32186729317 0x263e0088290931b 0x264617782f30f89 0x16fa4bdc24312f5))) (q (q (w 0x18024c9c1cf03aa 0x1e040088007001a 0xff607683fc932b 0x2216140888502ad) (w 0x22124cbc6230799 0x9fa442c13304d6 0xcfc1a949998bda 0x22ae45582809337)) (q (w 0x26761df83b30cbd 0x1f0a4cfc5170a69 0x137421647f98ff2 0xf142a849a18a92) (w 0x73c44249a3878e 0xf1c1e288f8910b 0xe7c04987c6934b 0x26a61be83cc934f)))))) (q (q (q (q (q (w 0x1dda4a1c33f1285 0x1f8c48b49ab87c2 0x26b634b8542922f 0xfaa4d7c4910a85) (w 0x26ce14089b19016 0xfaa4dac5550b35 0xcc41f749b7873a 0xe941f549b98736)) (q (w 0x40c07f820a9377 0x26fe1568364937b 0x27061b284e30865 0x18d61ce84770c69) (w 0x263e15882b9131d 0xa0a4e1c50b0a45 0x2206126847f1102 0xa4408188b705d5))) (q (q (w 0x163c4874295852a 0xfac4028354921f 0x41c09b8152900b 0x271e1b8802e938b) (w 0x6824e4c0931231 0x252444489cb838e 0xc0e18189b49293 0x27361cf880907d5)) (q (w 0x273e2df80970309 0xf1c4d285a90511 0x1fce11e87f293a3 0x1fa4e9c5090a79) (w 0xdd401749d580de 0x2374263884c93af 0x1043b080a708ee 0x19843ab824d0486)))) (q (q (q (w 0x11dc1ce8903065a 0x1642426c44903ba 0xcb44268885139e 0x1d9c1ce86611206) (w 0x1d5c121824d13ae 0x1bb422481dd08ee 0x1dec3c2877f0e86 0xf0c4d94591938e)) (q (w 0x19862b2888904ca 0xa0c133826b02e9 0x198c2f6868b0502 0x62c3308491097e) (w 0x14cc23a848d0722 0x1d9c44589b50606 0x13ac2aa851306ea 0x1d0c376802f03f2))) (q (q (w 0x11242c8851f0efe 0xbe4e381dd0ef6 0x1f8c449865d042d 0xa042f185e70bd2) (w 0x774017878704da 0x1dfc3a186ed0892 0xfaa017c9c70ef6 0x20cc1f742179066)) (q (w 0x19864ae82808b23 0xfb2345c53b0e7d 0x16dc325475792d2 0xa643e2464b8542) (w 0x12063eb88030902 0xd923e2c03f12bd 0x4e410d484d8572 0xc3420d488584d6))))) (q (q (q (q (w 0x1d5e3ab888b8622 0x13f20ebc1d70505 0xd6a449c8030cda 0x107246ec29d012e) (w 0x1324433495d8922 0x257e42c84f890cf 0x14e42168039085d 0x202433a403989d6)) (q (w 0xc14067806692d3 0x1ec040819d005a 0x11dc28485ae80cf 0xc162238718833b) (w 0x240a2d7c3350989 0x150a4d9c1e1066a 0x18dc29449b58926 0x271e19582ce8c6f))) (q (q (w 0x17c62b185f10541 0x14d23ecc7d90a51 0x38421749cf890e 0xfe420740e1885a) (w 0x276623a89d7889e 0x13b422783f901c1 0x20b641684bc93b7 0xb3a4eec4eb119d)) (q (w 0x2ac06148db91b6 0x1816302853e8187 0x277e1fb843b080d 0x256e126895b0505) (w 0x278628487f10a7d 0x278e1be837f06a9 0x279607c80fb0435 0x25444f3c96309f1)))) (q (q (q (w 0x218a4a8c74b088e 0x27a6143828b0132 0x13f44f5c7d30cd5 0x27be1fc84e893db) (w 0xd4a4f8c1eb03fd 0xe7429d49f39006 0x24c1cf835a93eb 0x27e61b8874293ef)) (q (w 0x1d0a449c89313e9 0x258c20249f586d2 0xa1c223896389f6 0xdb43a149fb851a) (w 0x10b24ffc74713fb 0x280627884a50566 0xa34145822b0c9d 0x280e27a89768c9f))) (q (q (w 0x13ea502c9fb0e95 0x27cc336444b8896 0x68c09649f389fa 0x28261ea854e940f) (w 0x1cfc449836d0e8d 0x1d7c505c74306d2 0x1cfc0498862941b 0x1d0c143828b06ce)) (q (w 0x1cfa431c0af0d82 0x200c4fb8a0f93ea 0x284614384fd0cda 0x105a509c3f9063d) (w 0x28443a34a15854e 0x218e05786c110c6 0x2344272845f0825 0x1d2c09582a90422))))))))) (q (q (q (q (q (q (q (q (w 0x144c29a847513f6 0xa2c1ab808d09ee 0x9741a6868b0722 0x19b440189f70d82) (w 0x27a4393828709fa 0x193c0c78174942f 0x19c4327c27f0d0a 0x285c50cc76304da)) (q (w 0x175440187e313ee 0x19dc336866b0bda 0x1d4c37089e909fa 0x283c50bc51f050e) (w 0x218c14289fd0e8e 0x27e43ad4285941a 0x15ec31d4285850a 0x27762aa89dc90c7))) (q (q (w 0x9fc2f2880313ed 0x9b429f4a0d84da 0x1d660ee87589437 0xd5a50ec3010919) (w 0x287e143828b0132 0x1532510c3910d15 0x21fa4e5c5491396 0x103a511c6470baa)) (q (w 0x9b42a14a25854e 0x8440928222944f 0x1d2c1b284e7041a 0x14d423a89fb0572) (w 0xa143a184f30a26 0xd5c046853b0722 0x27dc360825d0516 0xa1c27e866d1006)))) (q (q (q (w 0x224c3af89e90e4e 0x27dc50c89f90eb6 0x17b42ea88030fc6 0x13f433b866d0cd6) (w 0x1d4c370889313d2 0x262c4fc875b050e 0xf842af453b8e86 0x1d0c1f389f90a76)) (q (w 0x262e26f85328a77 0x1d6c3af8893141d 0x1354426489393f2 0x12ec1f64a1989be) (w 0x216440482810a02 0x1a5c34886950bda 0x9b450c83c3102a 0x1d6c28385130ec6))) (q (q (w 0x1d6c50886c08977 0x200c5104a1193f2 0x13f4393866d1082 0x28444fa873f13d2) (w 0x1d6c29d82850976 0xa163a1889313f2 0xa0225dc4851409 0x9b43a986e10c9e)) (q (w 0x12ee23a84ba8a77 0xa0a142c28513fd 0x69c247464f8d86 0x1b861fc84128d87) (w 0x1fa23a9c26d04f9 0x69424747e983d6 0x27fe0ee84c29127 0x87a502c65d0981))))) (q (q (q (q (w 0x17544d6421f83f2 0x1fee3fd8542935b 0x282e4fc8a0b0eb5 0x12ec24380ed00c9) (w 0x14ec3b185130a6a 0x97406c80d5142e 0xe44393808d0d82 0x1a2c4f4835713ee)) (q (w 0xa14143828b0e7e 0x17542f68a0b0ebe 0x1f8c33688030cee 0x27f43a384fd0cd6) (w 0x1964fa89f90eb6 0xa2c0468357141d 0xa1c27e866d1006 0x241a06cc9f90eb6))) (q (q (w 0x27dc39386c104ba 0x3644fa873f13d2 0x200c4a889fb08ea 0x19b43e58409020e) (w 0xa344fe874709fa 0x1943a58447050e 0x1a2a032c9f90eb6 0x200c032839113ea)) (q (w 0x27e43ad84fd0cda 0x3660a0816880cb 0x103a142c2bb0859 0xa362718413140e) (w 0x84225dc3cf0a91 0x92413f453b84ba 0x1c00885f48e97 0x23d23b1c771001a)))) (q (q (q (w 0x1ac40b48f584ea 0x6fc15548178582 0x4940f8820a920f 0x27a6278842c92a3) (w 0x27d613882731069 0x22ea4b1c47712c5 0x8bc0c448bb866e 0x27e6299852f034a)) (q (w 0xc6018802702c5 0x59a0b1c65103fd 0x136026811f03ca 0x47e0e483270341) (w 0x3da328c3710dd9 0xcac03e40f783ba 0x27f61cf86b893f7 0x2a2503c2650ce1))) (q (q (w 0xf44b5c4fd12d6 0x48c01381689417 0x284602180a8941f 0x3da50bc9ed10fd) (w 0xf3c46740f7889a 0x2794384826509e6 0x286607d80f910fe 0x155c3818a170e11)) (q (w 0x285e07d80f90ab6 0x285c4f68a190dd9 0x285c1bb8702942f 0x28660948912942f) (w 0x251e4f28265128d 0x21fa510c4fd0e05 0x1754514c0fb01f2 0x251c3764a2b8cee)))))) (q (q (q (q (q (w 0x3ec07c887f0e12 0x251e328870313da 0x11d44f6c23d0a69 0xfbc262862f0722) (w 0x2272516c1e1066a 0x3d4109820d023a 0x21411d489d8dfa 0x47410385df0312)) (q (w 0x28be37e80f50246 0x177c211842b141d 0x82c27381f306ca 0x205a44ec89d145e) (w 0x224444e4817808e 0x107437c84a7102e 0x13cc1f085530922 0x1bf407a80f90dda))) (q (q (w 0x994335863d01fa 0x27942da80f70db2 0x28b434d86770baa 0x19d440486730cba) (w 0x144c2aa870309f2 0x227650b86f1128e 0x109e274842706c9 0x177c1aa80a113f9)) (q (w 0xcf41a083470dd2 0x1bc40468205084e 0xd1c2ef4205942e 0xd0610884270246) (w 0x624211842b0099 0x7cc0f883650bbe 0x2244102834109ce 0x107437c84a7102e)))) (q (q (q (w 0x13cc1f085530922 0x28b434d889d0dda 0x279407b82650db2 0x200c31e88090cba) (w 0x19d433985d50b6a 0x13e433b866d0cd6 0x3e428985550e06 0x1bc407e86fd01ea)) (q (w 0x25da026c947142e 0x28ac27c40f587f2 0x13438486510e06 0x19ac3288a20809b) (w 0x3ec07c887f0fa6 0x5042ef40f78e12 0x1ae415b892b0866 0x19b440189f70dda))) (q (q (w 0x1ba414b82a909fa 0xfe4092831f0826 0x1b6437c86f509e2 0x1c0c2268441088e) (w 0x13421c80f70aaa 0x1364a38a170de2 0x3de2a984df06c9 0x141207dc08d11bd)) (q (w 0x1bb2102c4eb0ab2 0x1344c0434186da 0xd0437683e109e6 0x28a438489e504ca) (w 0x108e33b86510baa 0x1584220895d0a9d 0x1c0c02680fd01f2 0xd0437683e10ca2))))) (q (q (q (q (w 0x28a438489e504ca 0x19dc335863d0baa 0x13421186f8809b 0x136328870309fa) (w 0x3e60a082bb0865 0x18b207ec44d09f5 0x69c2464341907a 0xe6c49b4423860e)) (q (w 0x170c3e988b2884f 0x177e41e81fc8ab3 0x13ea1a0c3410dd1 0xda41a0462d8882) (w 0x1b7432887030dda 0xcec494404d809a 0xc1c36140f381e6 0x194621e88308683))) (q (q (w 0x27ba070c4ed01c1 0x10ec0bd469b89da 0x1ae621e896482f7 0xc0a240c3a70901) (w 0x119449743038a26 0x1b6627989488d87 0x1ca236ec44712c5 0x76444046e989aa)) (q (w 0x1bc627889828ddb 0x10c621884d70869 0xc0a21ac43f11e1 0xbc44c243038aaa) (w 0x1be61d389908deb 0x1bf639080530d65 0xb6a381c10f107d 0x612384c3930736)))) (q (q (q (w 0x36a394c04d011e 0x20c629b88178846 0x7f40d782270b99 0x16d42bd88a902a6) (w 0x13409b81eb0baa 0x54c0c781fc9103 0x7ac2da857b1102 0x641004881826e)) (q (w 0x1940f5857b1102 0x18ec25b84069103 0x54c21a84671102 0xfdc09b843f02aa) (w 0x227608a82009103 0x22222f8c04d0be1 0xc0429b48f18aae 0x8044318408925f))) (q (q (w 0x251e22e816490c7 0x252611382290435 0x6bc453c8a70839 0x1e6c4bf41b18362) (w 0x13449980a892bb 0x13e44b483ee9267 0x259623c840492c7 0x25a6279834506c9)) (q (w 0x17c416d839906a5 0x46a4bbc04d0ade 0x129c218497f831a 0x18de31b89de9303) (w 0x13c421b846f0c31 0x260e2aa88888c33 0x130a4c2c3b90a69 0x146a4c8c1ad036a))))))) (q (q (q (q (q (q (w 0x19dc336857b0f96 0x64436149e589fe 0x20d24f7c4bd0986 0x102420382f708f6) (w 0xa6c1ab49fd809a 0x1f3e0f687ce8537 0x158a465c04d1195 0x1340004563809a)) (q (w 0x1d8602687608003 0x23922b7c04d0add 0x1340c248e5809a 0x16fe02685be830b) (w 0x231a2e0c04d0b81 0x13425148c7809a 0x12be02684ae8947 0x20d24b3c04d12cd))) (q (q (w 0x1344c94835809a 0x5d602681749327 0x27d22e6c04d0b99 0x1340b149f5809a) (w 0x6142d5813a809b 0x1dec509877c82c7 0x3d622880f48b57 0x1a5a507c0991189)) (q (w 0x158c2bf49999332 0x2274087857f808a 0x6142d24a138402 0x53c00d8119142f) (w 0x53e04c890b1426 0x181a4c1c4eb1305 0x1e3c0088007001a 0x284e2b782da8c0f)))) (q (q (q (w 0x9fc14182671325 0x24be17f892e9443 0x1b12514c10f0401 0x36a515c0990122) (w 0x23ba0d2c1a7034a 0xe3405d41a78202 0xc3c25e40bb8112 0x19ac3f184990a7a)) (q (w 0x982477c6730cba 0x10ca517c1770302 0x28c627a81410582 0x28ce23684730a61) (w 0x109622584250ced 0x1f7a225c1371151 0x11b45124a358a12 0x124c0ce4a2588e2))) (q (q (w 0x11b41538414833b 0x11fc41a4a3788e2 0x43c10587369473 0x136c09b8425020e) (w 0x4dc0ab4425887e 0x271e15689c69477 0x55a51ec4f10a95 0x280c3c04a3f8086)) (q (w 0x79a520c46f08e2 0x290e0c1817d08b2 0x79a522c23d0421 0x284a523c18302fa) (w 0x14043d74a49861e 0x1042525c43908ae 0x61c0c1879b1026 0x19c2409c47108da))))) (q (q (q (q (w 0x3843d787b704da 0x734238846f1486 0x175448b4a4d8f1e 0x13f448bc6770cd6) (w 0x13c45038552949f 0x290c07087af149a 0x11c423784730f1e 0x2742ed40e1839a)) (q (w 0x93c10986d10142 0x1ecc132827d047a 0x11cc27888f10aa6 0x50407081cd08de) (w 0x281e523815b02be 0x21fc11e81e90415 0x56c50387b70ea6 0x291c0e6813102be))) (q (q (w 0x56e33b85d50bda 0x56c21784f50f01 0x1b420adc47108de 0x92412387b3130a) (w 0x11b4239827d047a 0x154a0afc5ed039a 0x99413687b709e2 0x1cda217c46f08e6)) (q (w 0x13f40ad867702be 0x56e521842f01c2 0x3840ad83770f5d 0x169c0c984ae81c3) (w 0x131c287813b13fa 0x150c40a84990936 0x9b448b87530e82 0x10640e6875508c6)))) (q (q (q (w 0x10e407083c30292 0x19dc2f684530f36 0x19ac3f1866d0f96 0x293a0adca471496) (w 0x56c3db415f84da 0x11bc0be84310c32 0x56e23881870e02 0x13b43db815f0f5d)) (q (w 0x4c40b0842d13d2 0x291c238846f02b6 0x1e02070c0e10786 0x20d2070c0e1056e) (w 0xbcc0cb888b110a 0x262426584c70a1e 0x124c3ef866f0986 0x7343aa84630882))) (q (q (w 0x18f43e980e10f4a 0x7343a9826d0fc6 0x19cc32e86770bda 0x56e279878081c3) (w 0x13f433580e10f6e 0x9b44a687b681c3 0x11cc1e7855282bf 0x7c08b416188de)) (q (w 0x11cc132815e82fb 0x65c203415f88de 0x57c338442f8326 0x3863c080e1039a) (w 0x57c13684f30f6d 0x11cc27984ba82bf 0xdc43c0446388de 0x38607087af0977)))))) (q (q (q (q (q (w 0x186611f82450b81 0x672380c80f04f9 0x5240f3419d8876 0x25360af8780901f) (w 0x148a503c593118d 0x19c2521c50b0732 0x136c1054a47839a 0x19562e086549497)) (q (w 0x1492526c4971069 0x76441a4a4f8a12 0x294e44285cc94a3 0x1fd425f827b0fbd) (w 0x190c3eb86570d26 0x124c23b863f0c7a 0x26c4141463f8a12 0xe443a485348c87))) (q (q (w 0x11e441a469387d6 0x43c0fe447988f6 0x26c604a85cc8e93 0x14f22edc06b0bb5) (w 0x266a24fc3c7093e 0x9a44c44a558732 0x2966201815294af 0x11b4239825d1309)) (q (w 0x3d627a80f4930b 0x19da52dc1dd1141 0x1d6622685010eb2 0x297625d87af0e3e) (w 0x297e36889850e6d 0x582530c5c111a5 0x586132878109e6 0x13c43d289c5146d)))) (q (q (q (w 0x5843db49c58e3e 0x17b4140878f14ba 0x1ebc22685010cee 0x1c7c0ee871f0976) (w 0x9940ad855282c3 0x29743db846f08e6 0xdf4291415b8786 0xe444f64a378a16)) (q (w 0x11b4239869293db 0x19d440486770bda 0x58438f844d0a02 0x1e6a349c4bb0f5e) (w 0x1e944e28223084a 0x152c51e8771047a 0x11cc2b089b70506 0xf9c52e87b708de))) (q (q (w 0x202433b85b50bda 0x1c7c22685010cea 0x99425d87af02c2 0x17b414086930f66) (w 0x1c7c22685010cee 0xa040ad84bb0f5e 0x113428086770bda 0x56e25d87af0e3e)) (q (w 0x56a0b0c32d1069 0x297a0adc71f03ba 0x118a212c2450496 0x63c41a44638aae) (w 0x1c7e28485c48d27 0x1e3a4e2c4591481 0x12f251ec78106da 0x20fa520c4c30322))))) (q (q (q (q (w 0x1cdc3b881070132 0x1e6c4098a250822 0x11b43cdc439088e 0x12ec3d7815b08e2) (w 0xfac4f6827e9027 0x1ecc51e846d08e6 0x202433b85ed129a 0x12ec3d785010cea)) (q (w 0xda43b849ed9026 0x19d44048781136e 0x1ebc4f68a3d0a02 0x297a409c8130976) (w 0x20a4f6c0990126 0xe441f880c100aa 0x261451985350da2 0x156070846d08e6))) (q (q (w 0x15439b81eb029d 0x1ac407880e50156 0xa0433d823d084a 0x60c136827904fe) (w 0x204c1e18755030e 0xf42b6857b0bda 0x19dc2ca89ed0152 0x12ec3d787b709f2)) (q (w 0x1e3c3d9878108c6 0x1541b3877080ab 0x176a02ac78f0f02 0x24ac07680811252) (w 0xf041f7832b00a6 0x28b435885350722 0x11b417482e108e6 0x20241f3815b01c2)))) (q (q (q (w 0x8f4339865d0cea 0x19dc2f6815f04fe 0x2ae25d87af0a02 0x2640f5814f0151) (w 0x764055867b0e6e 0x1d543c0815f0502 0x19dc2bd85950bda 0x12ec3d7834d0a02)) (q (w 0x1e0202ac0550f66 0x1e6c02a877106d2 0x12ec3d7847108da 0xcec1f9405582b6) (w 0x38625785a68157 0x11f429182f10979 0x19cc32e866d0fae 0x57e24989e0829f))) (q (q (w 0x1e92070c0e10275 0x56c4a68a35138a 0x154280866b0fc6 0x15220c1c4bb0f5e) (w 0x1edc3c084f30ac2 0xf0c23784730306 0x28f41f3851f1026 0x16fa02ac4bb00aa)) (q (w 0x1520c1c26f04d2 0x56c238846d0f36 0x1f7a02ac4bb0f5e 0x14443ef415b8fd6) (w 0xb86263841c830f 0x22a2174c4930b8a 0x10720a5c27d0296 0x13120d9c1b3036e)))))))) (q (q (q (q (q (q (q (w 0x200c04d4367832e 0x42c2df409b8af6 0xc3c261410b8aa2 0x155c46743f1862e) (w 0x10962c2804487e7 0x1492231c6f512c5 0xa1c2f8446d8a1a 0x5544bf815688df)) (q (w 0x55e17a85f082ab 0x11c6232846b0ad1 0x11ce12281130405 0x13c425382770ac9) (w 0x3a408f85528977 0x14964d784308a1b 0x24922edc24308d9 0x8ac33245f183ba))) (q (q (w 0x6600c897c8d63 0xc5618683150979 0x1b4608482450405 0xea37ac4870829) (w 0x168c150473780d6 0xd540ab83568eab 0x108609b842082af 0x1dc627884a711e1)) (q (w 0x622096c4870259 0x1542b8418980aa 0x95e02a82568ae3 0x223a3c0c05511f5) (w 0x154448478f80aa 0x1e9602a88c28f37 0x210a003c055000d 0x15400647af80aa)))) (q (q (q (w 0x4602a8010801b 0x27e23d9c055131d 0x1540d347b780aa 0x69e17783ee80ab) (w 0x1ec20f7c1ef0d61 0x65408d46b18bb2 0x1fae00386088237 0x16fa09ac13502a5)) (q (w 0x694246481384d6 0x97406d8535060e 0x3430141a58a26 0x1faa183c0070022) (w 0x83a3f5c011001a 0x1882421c10301fe 0x442f74621852e 0x9dc0c4488f800e))) (q (q (w 0x230e02d80329123 0x16fa47dc4530dc1 0x10224a6c23f048a 0x9dc2a7497d87ee) (w 0x261614e835692ff 0x23ea4c7c2430cd1 0x1bc03c49af824a 0x2716058818880f3)) (q (w 0x95c06d80d500ba 0x36e17a835681ab 0x101a190c3210a91 0x1e6c2994549820e) (w 0xbf617e82ce93db 0x7f6122811303f9 0x1b5a447c00d111d 0x74c33849f9873e))))) (q (q (q (q (w 0x8ec0c44a2584d6 0x28f604b856e9467 0x1712370c1250dc1 0x44413e45c58a1e) (w 0x297624d84be84fb 0x7fc52fc1930231 0x1f8c50d4a638402 0x1b4a532c4f90cd6)) (q (w 0x24c3644a678126 0x29ae14b82ce94d3 0x29b620b83410065 0x592537c9010985) (w 0x15543fb416588c2 0x29c609089128fef 0x23d60c488bd11e9 0x622539c3db0cbd))) (q (q (w 0x244c0c44a75890e 0x36622c80d894ef 0x1e6c4a8887b14ed 0x25460b4816d0372) (w 0x23d253bc1e302d5 0x17b433148f58f02 0x49442a895094f3 0x36602580d890ab)) (q (w 0x2546275855510a5 0x84c0f8811d0311 0x29f63c08a7b841a 0xfe437082cd0ae1) (w 0x4e420e457188c2 0x11f451c46e1892e 0x29fe51e88d29473 0x2a062628311097d)))) (q (q (q (w 0xd5a019c0630065 0x74c1404063803a 0x2a1625585529507 0x23c625284f111e1) (w 0x9f2539c3e314e5 0x7e4110427d84de 0x29760e98a5c8443 0x51a543c4d70825)) (q (w 0x5b40b481478372 0x27d64fa853e9513 0x20d2545c4991069 0xd5a546c3a70732) (w 0xa5c4ec43ff87fe 0x2a3e19a83ee93b3 0x130a474c27511d1 0x7841404a91866a))) (q (q (w 0x2a5603880809527 0x2a5e0f281e30311 0x203619a880d1525 0x16ba54cc49b1155) (w 0x99c40945af83c2 0x2a6e243859a9027 0xfb248cc9190ba1 0x2202480c4bd1202)) (q (w 0xe6c1aa48818c7a 0xc941938232953b 0x16d44404a9f8952 0x43c203863b0c66) (w 0xc94467463387ee 0x146a31dc5130a96 0x185c309857b0c72 0x22062bd82028a37)))))) (q (q (q (q (q (w 0x104a550c0730311 0x104a096c40f025a 0xc12551c2a90256 0x111c3c44305889a) (w 0x2a9e226870c954b 0x23ea554c44d0e35 0xba247dc2a9024e 0x55a174c63d0fc6)) (q (w 0x297c3e84157943e 0x11043cb4a1f904a 0x227e151889e8f2f 0x224248ac8191229) (w 0xee440d427584ea 0x206e19b807a8773 0x277a448c1a10ac9 0xcb41f647cd8f9a))) (q (q (w 0x1ec0de81e694bf 0x10c48e41e78106 0x24760c2894c8087 0x29d2545c49b1515) (w 0xefc2974a758a2e 0xbcc3614aab890a 0x2abe0f68834955b 0x95c2998a750a6d)) (q (w 0x224631d889094eb 0x2532117c22f04c1 0x12545264ab183a6 0xce402f8308949b) (w 0x2ace24282a3077e 0xd2a48ac9151189 0x7fa044c089071a 0xd2e0f5826d0e02)))) (q (q (q (w 0x17c21c6c3d712d1 0xa2c3b045f1889a 0x19be220866e8517 0x18fa380c4451475) (w 0x13d44e0463f8876 0x210e4218a7c8ec3 0x22624b4c9bd14f5 0x129454f4899850e)) (q (w 0x27062328a38937b 0x293223cc46508f1 0x4e40d84a3988ce 0x10fe21f86328363) (w 0x27f2319c43b0f99 0xa2c4bb47cd92ae 0x25de12e883692af 0xd7c20681a31439))) (q (q (w 0x834270853509ce 0x9740518213077a 0x233c3b887b686bf 0x1dc655684c2881b) (w 0x22ea4fec197097d 0x5d250ec3e3094a 0x110c0a94a3b8326 0x195632a82ae82a7)) (q (w 0x9fa100c10d0401 0x24c35d4915922a 0x23d4539897e8d77 0x15cc54947058e0a) (w 0x9dc5424573866a 0x1c440d497f87c6 0xe2526c05d1037 0xe61fc844f094a))))) (q (q (q (q (w 0x1f7a539c0930d79 0xacc50e4a7b85c2 0x12844d68884943b 0x24c36644a184da) (w 0x7640e985c0935b 0x2a163cd896894fb 0x14ae1c8852b110d 0x196e3cd865b0311)) (q (w 0x14ca3cbc4470f2d 0x111c365488789ba 0x2ab62208732953f 0x9140c18a990b7d) (w 0x4540264a99847e 0x2a62239c4730406 0x29bc1f64a999562 0x25d64ba80a894df))) (q (q (w 0x2ac613f8ab10501 0x114418f4ab58306 0x7640c14ab787f2 0x2aee51686a49573) (w 0x16fa239c94d08e5 0xa0a55ec2410496 0x102255cc27f1572 0xf542064abf803a)) (q (w 0x103628984f10aae 0x2ad455c816f1299 0x2b060e88280956b 0x7fa561c0470e6d) (w 0x6341414ac583da 0xd2a563c2450406 0x264a1a5c24503b2 0x9a6141827f04d2)))) (q (q (q (w 0x6221dac3b50819 0x3524c9c9110916 0x5414940d581da 0x9cc09988a89593) (w 0x7740f0869e9597 0x2b3e1568ac2959b 0x101a568c06b00f5 0x41c55b4407821e)) (q (w 0x10fc3f98748956f 0xf4c478443f83d6 0x1d2655e8a2087a7 0xa021d1c3a307dd) (w 0x1fce13581cf839e 0x9bc0e747498e92 0xba609b82e8839f 0x23c60ee844d0c5d))) (q (q (w 0x204a42fc26d10bd 0x2b4e141827f03b2 0x23c0548017017d 0x15c05fc56d0b2a) (w 0xcbc1d14ad5818a 0x24a444185ee8747 0x104476488381da 0x2b5e020856a91db)) (q (w 0x2b6612581d50505 0x223a56dc1bf1175 0x2b4a56ec339066e 0xe5c4694adf957a) (w 0x2a0a570c3ed07d6 0x2a0e5698abd04d6 0x25345694ae38aa2 0xe8c5714ae58aa2))))))) (q (q (q (q (q (q (w 0x2a5619b8a9495cf 0x2afe2b58115157d 0x2ba600d801d0815 0x1082575c4410d99) (w 0xd0c484498d931a 0x166e11e859a8687 0x2972484c1d90cdd 0x1dc60b781d30ee2)) (q (w 0x3e2576c42f02e9 0x3e627184d908b2 0x1c9226cc3010a69 0x101c3cc4aef84da) (w 0xadc22c8432880f 0x2bce3fe84fa95e3 0x17321c5c38b06a9 0x155c36c41338266))) (q (q (w 0x2ae07880aa8db3 0x13a257ac1c704f1 0x28a257bc103020a 0x138c21b46e38dc6) (w 0x27ae4f588a895f3 0x2bee1e384990a85 0x25c054801d06b5 0x189c40186310b2a)) (q (w 0xd0e1d8834295fb 0xec625282bd13d1 0x27a64ad8751118d 0xfce27983cf07e5) (w 0x157a4b3c8dd12cd 0x2bfe29b85350a26 0x49c209802b02cd 0xd5400e828a8057)))) (q (q (q (w 0x1a12580c0a906b6 0x279c47b47f18fe2 0x8da47bc95f0d06 0x238a4afc5c10c9a) (w 0x199c3ba48e3865e 0x279e22784128ccf 0x1c522efc2490bbd 0x4142194b03805e)) (q (w 0x1bbc27a82b70202 0xf741eb87ea8203 0xa242d488c6960b 0x277c3378315031a) (w 0x13ac2aa8890862b 0x1424435853e960f 0x15e62bc83c890d7 0x3fc15184850829))) (q (q (w 0x121440b4b09820a 0x3da40bc3bf0a6a 0x3de2798323064e 0x123c08280ff06c5) (w 0x41407f81790822 0x9ce13989c082f3 0x3c00283690c01 0xc3c58043238016)) (q (w 0xe7c1d1892107de 0x1bfc44d80130d76 0x2c00780050c02 0x19b440186770b2a) (w 0x110427c86751012 0x1bfc37289d08027 0xc543ab847886c7 0x19b43e586ff0dca))))) (q (q (q (q (w 0x19cc32e86751012 0x26d40d985110a1e 0x1f8c29e84c70836 0x13e433584930c7a) (w 0x28f454e43158882 0xa242d485ff11f2 0x1bdc58482eb0616 0x1324287841b062a)) (q (w 0x1bfc372853d098e 0x1f8c31e866d1006 0x124c22084f90cd6 0x109c4f743158026) (w 0xac445d860b066a 0x3c37b8b0905d6 0x147c372800b000a 0x5ec4718362891f))) (q (q (w 0xf0c1e283c7091e 0x12b42498013062a 0x14300817f0e16 0x18f420c800b001e) (w 0x197433a88090cd6 0x4e22084f90ce6 0x17fc2598a3d13c5 0x238c18982890bf2)) (q (w 0x5fe37f86e50fda 0x26435d853b0dbd 0xc5607f8103011a 0x278c1f4839b13dd) (w 0xbac185831506aa 0x2c2457b833d068a 0x147c372817f0dee 0x2c00780050c02)))) (q (q (q (w 0x226400e897482ff 0xbac1cd830b06c7 0xcf41a2835506ae 0x1bfc1fd8b0915ee) (w 0x110427c866d1006 0x3c002860109e6 0xbae00985130016 0xbaa247c2890835)) (q (w 0x123c1fb86f7062a 0x1bfc37288f90b52 0x20241f6832d084e 0x13cc289817f0cea) (w 0x19cc32e86010026 0x19b4401866b0c7a 0x3c005844109f2 0x5fc1f58393000a))) (q (q (w 0x19ac31e866d1006 0x19cc32e86751012 0x144c279844109f2 0x3c00286010026) (w 0xfec017417f8016 0xd5c00e8899008a 0x197457b833d145a 0xe4c28984f30ce6)) (q (w 0x2c04384858512ea 0x19b440186770b2a 0x18040098427062a 0x2024005800f000a) (w 0x1bfc22084f90cea 0x4e0bf84950dca 0x2b1c4a687cf1471 0x1b9424a8551092e)))))) (q (q (q (q (q (w 0xe4c00986090dfe 0x5fc24a83151602 0x15ec4018809084e 0x19b433a85ed0b2a) (w 0x1bfc22084f90cee 0x4e005800f000a 0xc5401787030c11 0x11442f984590bde)) (q (w 0x3c00986fb0202 0xc8c375800b000a 0x2c00780050eba 0xe842e085f68027) (w 0x1f5c294846d073a 0x6bc0ec866d0042 0x19a4317850111ee 0x143ae84470dfe))) (q (q (w 0x1c1c23b800b001e 0x40c36f8a450026 0x17d2080c08d01fe 0x3c002817f8646) (w 0x404175c0990016 0xc561ca89c28203 0x1bac1ce862111fd 0x140433687d70646)) (q (w 0x5e41088439047a 0x40437b82eb0dbe 0x41407f8103011a 0x143ae80130e0e) (w 0x148a080c00b001e 0xd6c26482970c3e 0x41407f839d06aa 0x19b440187d702fe)))) (q (q (q (w 0x1c1c0bc843909f2 0x3c002875d0026 0x3fe37b81010016 0x17bc4f2802f0dbd) (w 0x3fc223847707f6 0x1d7400987070202 0x40e005800f000a 0x2a457485af0afd)) (q (w 0x19cc2ca87cb0cba 0x1b9428086770cda 0x40407f844708ee 0x143ae80130e0e) (w 0x40c0a4800b001e 0x3c1b886008027 0x16009800b000a 0x2e13582670b99))) (q (q (w 0x4e1d588670b9d 0x16002836d0de5 0x1bba07fc1e10505 0xf841b24005800a) (w 0x40e1cc85268203 0x402082c4fd0eb9 0x1427982930522 0x4161b881048203)) (q (w 0xf442a181510c0d 0xc4c14441518786 0x131c2df841b0b72 0x124c4da87df1312) (w 0xd9427a86030882 0xa040ec81d302a2 0x17b431e87e31012 0x41433b866b0cea))))) (q (q (q (q (w 0xa4417385e104da 0x1414982df05c6 0xdc43ae81010bfa 0x41604b81848203) (w 0x10cc21681c50555 0x5e62d4848e82a3 0x110c174417f91f2 0xba602e80d28523)) (q (w 0xb9c175c1011329 0xb7e00282df05c6 0x45c2d086e10945 0x1362171c023085e) (w 0x1982173c4dd05fe 0x2b420d9c3f70366 0xe743de43238092 0x54e0ee8152885b))) (q (q (w 0x1dda05cc0b9071d 0x644327446d86d2 0x7ac2ef44ad832e 0x11b6236878689b3) (w 0x189a29dc3f913cd 0x11ba04dc6310136 0x23b4063835b05f2 0x24c2b3859d109e)) (q (w 0x7ac04888c485f3 0xe7437c85908b3b 0x73c4d185be8b23 0x1ecc15880068b9f) (w 0x182424480548bbf 0x28c427a8a7115e2 0x2a9c55683f911f6 0x10d202ac4390d02)))) (q (q (q (w 0x126454644898c0a 0x17d631f817a8bc3 0x16a425989a50b89 0xd1c08045c58bf2) (w 0x109c3ab817e8203 0x5e60bc88c682ff 0x175409b89270911 0x1cb2244c4350c8e)) (q (w 0xb7424645f786e2 0x7640e98174891b 0x1754140827f1292 0x190445345fd8bda) (w 0x10ec4b846018baa 0x22411c460588ee 0x1f6c26488048473 0xcb4197857c8c13))) (q (q (w 0x187e196857c8c17 0x1a420efc1df147d 0x180629f86970c02 0x1f8c2e2c5c5091d) (w 0x2bcc45846218c7a 0x15602a872c8c8f 0x124c31e87e302b5 0x1cd446c8b0082b7)) (q (w 0x19b440186770b2a 0x17dc02a87388cc3 0x13341fa852a80ab 0x1a062648a1a8a57) (w 0xd8a35dc0211131 0x3d433c436386a2 0x25144f746e58922 0x1543938335084e)))))))))) (q (q (q (w 0x147c39686e507f6 0x15d4272808a8de7 0xb7c146812d015e 0xb3402780530092) (w 0xd4c35d8354825b 0x5fc4f784cd07d2 0x131c4bc853d084e 0xd4a146c94502fe)) (q (w 0x3b41c8812d14d6 0x2ae455e86bf14ea 0x1dc42a886810d42 0xf7c18e83270de6) (w 0x10cc0a881c50616 0xadc07a83f908a2 0x157c146873309ea 0x1cd43938539128a))) (q (w 0x19dc2f683fb0dbe 0x1f8c31e866d1006 0x109c339865d0cd6 0x15428086751012) (w 0xdb439783690e56 0x147c2fb87390e5a 0x25b 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26374324228),(2,163),(3,119860593524869),(5,477417848613208068),(6,119860593524871),(8,119860593524883),(9,37783396443444093938540564),(12,10920940888539839766533),(18,128450877253388956818538501),(20,846777897163235461),(21,70126147164344535259332741),(23,125356473065513),(24,6789194545579406041221),(25,59243748473242993550229637),(28,1148554809681158351),(33,3837138962656104972305),(38,6247244621162532862840330510303236),(42,139100301369396),(49,12544168821172140580869),(50,67),(51,66800826099900788803485832),(60,6494042131851214160008),(68,117661972979867),(77,1589824000480419869),(79,959370087072440467),(85,1153045214564941969),(90,9224371956933029240979),(92,9224371956933029675155),(93,116010960257179),(95,1950091625946628101),(97,10478448742390829391892),(106,76472675441733133644497041),(108,1040432680335081607),(109,12544204851622588293140),(112,32040297616812779986288679),(121,1013406683718885509),(122,130857387729111),(123,9408839394920540651663),(124,127007754363015),(125,4706086072895540253909463344054357),(126,25233924137),(127,21475328017),(128,118211661054084),(129,14020088513048997437500),(130,222656809418773),(133,17614319690372888063741565640026431525),(136,1720444884831576111),(139,10773132750418941878276),(140,10773348923201055662084),(141,10773389486384832880644),(143,16040902799),(150,9335083924576271188020),(151,139654017630414),(153,32038969451238373185609732),(154,89464348038147043567673380),(157,1324114368627277863),(162,1391667813751791654),(163,126455716831366),(165,96725502829752199701405733),(167,13909408048608015351885),(168,76775866388575340004491462),(169,1333122117302272036),(170,6004316231099598000573751083728900),(171,102762384398909273620512772),(172,4464580466589988847624),(173,15237582619218283118654),(175,572025880273805374),(176,2150175605558518084890695901233196),(177,3763433053903607095300),(178,9187307307807158878372),(186,307041168527758110209454997532),(188,59485184138906111196473273614839693356),(189,1612358492500041798),(190,10773132750418941878293),(191,487342837693925947103844233271059216506946),(193,1819524075560099884),(194,27179630596),(195,1720444883556614203),(196,102266259734690),(204,97318457376933),(206,4686036001307274756144),(208,131407076245678),(210,631425893006340754539971584148),(211,1585320401323008069),(216,13209264929842041069615),(217,13209309965838315200559),(225,2793793),(231,175930383654953),(235,175925887344657),(239,1333122667058085905),(243,62870489056614781230874760),(247,1860040527677202491),(251,12081062043),(253,227799103071384261606796066828),(254,1387164214124494893),(256,11363433067675876753413),(258,1148554809748234424),(267,66526963810396),(271,12416516149),(272,16644513845),(278,130870721258093759498174490),(279,860291444757594268),(281,1144036362821042318),(283,13429788191944442740780),(284,9076816015442857910427),(299,1139514621251829917),(308,14906410433264178659369),(313,314474552932145121906615902266),(314,140200551743650),(318,14094753694022032130095),(322,9076870068535266394247),(324,21878128711),(325,3911092595229719101444),(327,1026937276964839556),(328,1860056472005361705),(329,950348591616016516),(330,5132058759699407531524040141357188),(333,12544168821175965876229),(335,1459212463857246212),(336,1459221259950268420),(341,139654017433774),(343,13503584176538181550126),(365,15053020595190753755202),(367,9798992004),(368,13208422760010325221414),(369,32705068812221296873488036589984153490152722071589),(371,1139535514053419196),(372,56825896815999337094086801),(373,8043708269820587851908),(380,129660983916861619886694429),(381,13134550210374026240036),(382,8744801638765108428936),(385,1148557009912176828),(386,125355600846953),(387,1035947774888738918),(394,1711436585126076507),(396,126941269766614630185615374),(399,1044961022799683748),(400,77380661420849020725223623),(401,936836693155217543),(416,16913375373),(417,140202431127709),(421,69822545502228),(428,227806659927749087301724176396),(431,1139527816062607517),(433,20106723629186594403084251514681262149),(435,13577272056596035665965),(439,1044961022799282285),(452,69827377725500),(453,102770058275970783923052564),(454,140202431144134),(465,193520556679197),(472,9408884439714182652111),(474,9408979015306290307234),(476,1148557008301424797),(489,1148557008704381135),(498,1878069772278399068),(504,1657381843852976176),(505,1148557008301646014),(510,74961075454361527884324984),(511,102762421355449467036540948),(515,881482220727887451853708238889),(518,9408979015306290364578),(528,13208364209916567142441),(529,15906668685),(530,1841994238900903940),(531,193520556744781),(532,175930249445405),(534,9372080965826292457557),(535,13134550210374361653293),(536,1071984270166769830),(538,1612349146651205673),(543,762648444787428043440544718889),(549,1396172513494868009),(561,1032478566607428176024844279885),(566,17046683732),(567,54980682227716),(568,208915598762037),(569,1000348642941862232041174974484),(572,32946955232168386186657838),(576,1878069770868924493),(577,1040432680804884615),(580,4685968447312864198697),(582,130307430408364),(583,108210888628098510292271182),(591,14093884496543895789647),(592,572013783833526319),(593,1751958533056086060),(598,8121065517),(599,1769972931565568044),(600,14352044320389790793794),(601,14499618272979467206722),(605,1153061709319823535),(617,1878068121400131634),(620,68727597342756),(646,77078245480481431733387424),(653,103064911087296948547690516),(658,945856316234855744563084771390),(661,841876909533066289175375667285),(669,1121523316177797284),(672,14093884496543492988990),(676,13134824933800324931682),(679,1153061708313116862),(680,14942340130748496445506),(684,169883069751334),(686,141304157438079),(689,26105888772),(690,9445881522749001547966),(691,3514649),(692,1711436586065690677),(693,153935184723973),(694,3547421),(695,27448066052),(696,9298280536465791688873),(697,53332488470545),(699,3219773),(700,32040076422541273222185026),(701,3547445),(702,38085074455495893286748226),(703,297259566712823812),(705,3318025),(706,3350793),(707,3318029),(708,3318031),(711,3449113),(712,114860497212376374477234253),(713,3252517),(714,3547417),(716,3416349),(717,1153061709319864381),(718,34088887427101),(719,3252519),(721,3252549),(724,3252551),(725,8560253137630484283492),(726,3350823),(727,1657384043480358929),(728,16711860320),(729,13134824933800324931652),(730,3547433),(731,3318085),(732,3318087),(733,7674638264415596716168),(734,3318111),(735,1819512527466643500),(736,1842030525603495980),(738,4259929638372505564529667108889534535668695106),(739,6641584539998488272936),(742,3911007013090755969028),(743,53171695959888906963146080612499423273),(746,3547447),(747,3350845),(748,208915598762076),(749,208915598770235),(751,981902929958592674),(752,21104030009140724628202379155176013868),(758,3547457),(759,756685010740740136),(760,202318260559913),(761,1026900988382969956),(762,572025879065829446),(763,16711581748),(765,1134987379439861884),(766,130870795243229536982450204),(768,38387896273771601955635238),(769,1035908187637710950),(770,1603350193733673028),(771,1008926177124515936),(772,37782916796577930048872468),(773,38085074464505842125905986),(775,1121523316177813670),(776,66497856833787026402869393),(778,68725986992181),(780,1842030525804879918),(783,311992930013231858695421919298),(784,562167573879150958306861227332477032955970),(788,2892073),(790,25233924199),(791,66527433293872),(793,4058770141607484588068),(794,126035128849273411945013316),(795,37782916823603376103587876),(796,3481957),(797,9445881522749001294014),(798,3383655),(799,1616862093603823717),(800,3449191),(801,436900847075950640),(803,4686036011203349512284),(804,3285357),(805,1643868844672458756),(807,8120664112),(808,13208413748962578186278),(810,311994441502579288907440308268),(813,77380587498728999716487330),(814,3481969),(815,1117012568181407864),(816,933461197038857914484378927156),(818,1860053722890649650),(819,9298113831801591341097),(820,66527433310268),(823,13577375661930608123952),(824,8120680496),(828,1035926878865449012),(829,66527433310225),(831,9150553403207352852573),(834,1720545490481061935),(837,186931204554819),(838,1720444883154198590),(841,2150158270771006118243477641109550),(845,9224493560170953719986),(846,1135032458745421929),(849,1026937271394050132),(856,208924121587804),(860,544994935452770340),(861,32040223973969267557703701),(865,307042076661112988414421516332),(872,1387137825308483604),(876,77078356088885531173904590),(878,563016480653590596),(880,1612345848116297775),(881,2190757759251544510709586683265044),(882,8449577158643429531700),(883,270245118056202276),(884,115461677079162465094197310),(886,8389361709),(888,631425591586668718407550746814),(890,9335083949869669654692),(892,14021056788617746849869),(894,1116968032187777040),(896,10921017483819036778504),(897,544991083806138388),(898,5192928282917045557590630790832248),(900,123314344747336099095494722),(904,13208337187768711561257),(911,1720444885033345118),(916,222655534047253),(923,891803995416363143),(928,210015244501051),(930,6493974569610130817105),(932,1819630178432000029),(933,175930249560117),(934,1747442840008957956),(936,208915598639163),(937,175930383761456),(938,1787984032748314628),(939,108211847831768195333365839),(940,8523817001),(944,8560329703775375245478),(945,981901280825409620),(946,126035128849273411945013284),(960,851279847053607069),(967,9298203974172413624516),(971,126459139006569),(973,1139514621721690274),(978,77380661402821424854696098),(983,77380587498732848208527522),(987,77380587633858430155210914),(991,2892057),(992,6936804533563372576901),(993,1720444885033271358),(994,153937332281349),(995,38386973864503724162400276),(996,8523332619641111781512),(997,3416421),(998,59152755433121046056936128967443071012),(999,1387155418501308469),(1000,169330495422517),(1001,3383607),(1002,33249445004553216239992870),(1003,3416445),(1004,4612172460519632535612),(1006,170432825810982),(1007,1720444884832018494),(1008,1148557009912430812),(1009,3383679),(1010,3137917),(1011,37783433363966486458892368),(1012,20669964317),(1013,981897982156111924),(1014,13208364209916567396422),(1015,3137913),(1016,1396185711593791535),(1017,21475221545),(1018,1711436586065633340),(1019,1148557009912299708),(1020,4686035998008270356542),(1021,4685968444013859700798),(1022,3121529),(1023,13577348634285194215472),(1024,968365188880334983),(1025,3416405),(1027,9076843046387410722982),(1028,3514721),(1029,2892097),(1030,53332622688273),(1031,97318457409577),(1032,3449173),(1033,222108462866476),(1034,210015244730462),(1035,76473782386003438518640788),(1036,3137857),(1037,932333093527847048),(1038,69823015305254),(1039,176475777417254),(1040,69822344200230),(1041,1112492474403037332),(1042,169330495365156),(1043,1139548159443697773),(1044,7464798320405253933122178593194032),(1045,16712130686),(1046,1724939137671037008),(1047,3023207),(1048,633901773084911518938060529812),(1049,2891897),(1050,262470492037476332793191841836),(1051,846777897163399315),(1052,968383332164452484),(1053,3088693),(1054,2531449),(1055,66524010545172),(1056,9445872513898734067869),(1057,6789217066326523355284),(1058,3416373),(1059,25692699239112873404039188),(1060,2924885),(1061,3579082728199984545812),(1062,1108007568553951367),(1063,3514709),(1064,1148557009912398008),(1065,9445854497302006636713),(1066,76473118411300978417803400),(1067,1117015317564457080),(1068,3449209),(1069,1108012516826079442),(1070,16644743288),(1071,69827109388336),(1072,1711437685778513980),(1073,257522057164172478927826354196),(1074,9335052421375286984858),(1076,102770058244436240212721684),(1077,4686036011203483729982),(1078,77380587620352029118365877),(1079,9445872513899069612189),(1080,4686036011203080994878),(1081,454896551270359060),(1082,1035944471051493460),(1083,1445688469291941908),(1084,21475328041),(1085,1022420481855627428),(1086,1022418282630906004),(1087,170432825540646),(1088,1950091627557322772),(1089,62870636630565721706995752),(1090,170431214927919),(1091,1153060608063275196),(1092,9445881522749001547998),(1093,13208337187768711651407),(1094,1711498158918287452),(1095,981897982156013608),(1096,77380661434359820144066734),(1097,138554371571901),(1098,14020088505352013185053),(1099,169328817643556),(1100,32040223973969267557703684),(1101,139102919516317),(1102,11363649242107861958661),(1103,1139538264443338957),(1104,21475876912),(1105,9335097462319832735908),(1106,9335160511064274591891),(1108,170428463489062),(1109,572017632124321840),(1110,13208364209916567396390),(1111,7674638254518985392264),(1112,1711437685778645084),(1113,170432825565222),(1114,1531278304836354068),(1115,9335160511064878760114),(1116,436900847075967036),(1117,1071978770998018193),(1118,1148555905367113890),(1119,1387177408264028180),(1120,116558702747783),(1121,59243416400319521383055493),(1122,279256165802983444),(1123,1783483730447679532),(1124,193520556802127),(1125,262474420603587145679918915588),(1126,16711860308),(1127,9445881522749001416894),(1128,9150431836806961201300),(1129,15053020599039849799746),(1130,193520556818449),(1131,1711436586065633372),(1132,98966516178965),(1133,106394032307158056092573788),(1134,1531279404817883141),(1135,4706086072895540145821421006397460),(1136,114860497212360430753120276),(1137,13577299091390624178253),(1138,26642759684),(1139,21476286526),(1140,1148539963320828061),(1141,1531305793096949828),(1142,153934379589637),(1143,13909417055807135875151),(1144,8120664105),(1145,16644513833),(1146,9408654724793481052317),(1148,14610298737421724516418),(1150,1711436584052219964),(1152,4058770142156972343376),(1153,3984965147614998298672),(1154,9408965512754617868478),(1155,139654017433777),(1156,13577375661930608123949),(1157,1387155418031472676),(1158,71333560125763489279221905),(1159,18858098736),(1160,9224227824150620029085),(1161,9335097462319832473764),(1162,4685896367176086364180),(1163,1697926884815781926),(1164,1400670067352027156),(1165,12544222866021097381908),(1166,3911007014740493189124),(1167,15975348776831556067336),(1168,1585320401457291293),(1169,1148553160883396798),(1170,202317321011248),(1172,7674638256169058181253),(1173,118209647976595),(1174,136353871233108),(1175,1153060606586691772),(1176,9408965508355497582782),(1177,1261054080252944392),(1178,1657454962383061072),(1179,193520556802125),(1180,572010485097603134),(1181,202317321011280),(1182,13577290084190966644815),(1183,1531305792627163204),(1184,136354743525417),(1185,1531277205727518788),(1186,1585336894333083733),(1187,75264081708555524902273188),(1188,170428396429350),(1189,130307430523052),(1190,1819512527668027438),(1191,9408965512753074126959),(1192,9408979025202364457129),(1193,1585335794821406800),(1194,1711437685778587708),(1195,6896328782291613240662059639128068),(1196,1139542110049312935),(1197,1711543788650594349),(1198,1026940575633997924),(1199,307042076882518952194490089516),(1200,153937332477957),(1201,544992736026787920),(1202,13134550210374361784388),(1203,102762605831901251879157780),(1204,6936804533563708219540),(1205,8120336392),(1206,1135029716073300092),(1207,170437120507942),(1208,13134568226422474448964),(1209,77380587498732848476881044),(1210,66527432966152),(1211,1139511872942481555),(1212,14094897809210108289103),(1213,175930384293947),(1214,13134550211474074664996),(1215,1148555360443424943),(1216,9408884439712303276198),(1217,1148557009912447198),(1218,12544240880419606790149),(1219,1603340298196131908),(1220,1720444884026376251),(1221,1153060607593439420),(1222,4464607518978239676457),(1223,563016480854622267),(1224,1657381842846081063),(1225,42041906555944420478323907749364383901),(1226,119861130412236),(1227,1837537923575791694),(1228,25703202876),(1229,1531274456948449348),(1230,9335169515514481582200),(1231,1139540462862303419),(1232,633902378211985201893505482950),(1233,122408425186410819356295234),(1234,119688342092277903713206338),(1235,4685909895568832315421),(1236,1576329145188327502),(1237,1004420928631717972),(1238,1035913683047981077),(1239,1040457421158785193),(1240,32038969451243321323520021),(1241,486445940870971409),(1242,1720444883556876350),(1243,1585335794821480533),(1244,1585320400853245969),(1245,1585335794821480477),(1246,131407143362720),(1247,1108007568553951303),(1248,37782953658532082238308398),(1250,783720904035377307),(1251,1044942874816946247),(1252,1878051627853299741),(1253,77380661420849021262217422),(1254,1932097572764819485),(1255,9335178527112722612397),(1257,1720444885033402462),(1258,7674638264415596716172),(1259,1121526065091354820),(1260,1121523316177084485),(1261,1121527164602982497),(1262,1148557009912316094),(1263,1603340847884836900),(1264,572025880273862718),(1265,1531276106215890964),(1268,119697677108564914904727598),(1269,207262103019558),(1270,77380587633858429484122274),(1272,169328817643540),(1273,544986138151632964),(1274,63473212966840015650087928285933092908),(1275,1531277205324726301),(1276,9371648620262064889941),(1277,6493907013966452818001),(1278,13577299091387939422253),(1279,1657385142991847465),(1280,1148545463832297679),(1281,1071984270166999255),(1282,1914090322020401200),(1283,1319612968828518444),(1284,1153061708313141438),(1285,9194905620),(1286,4685909890619889123357),(1287,382840057213919282),(1288,153934379515921),(1289,3911115110478942584836),(1290,1062977070777933988),(1291,19663437828),(1292,9335097462319832539309),(1293,210015244730478),(1294,140203236384913),(1295,93098061459272188368846852),(1296,1819630178432155689),(1297,197370860421158),(1298,991279),(1299,210015244632158),(1300,11363649242107862130708),(1301,116558701961237),(1302,911230263721344437424438910993),(1303,103915929854108),(1305,619027450555899340452879679642),(1306,1720444885033345086),(1307,1711436585126060123),(1308,33551491928950896100589612),(1309,307041168527758110209454940188),(1310,224855832674325),(1312,1657385142991847469),(1313,1711436585126027349),(1315,11879260222),(1316,32040039506530179729604612),(1317,1112492474403037348),(1318,7637731257222756966536),(1319,1711437685778645052),(1320,262470492037476332793191866414),(1321,767554864691482106759353827332),(1322,1531292598890307652),(1323,210015244632123),(1324,732893450322907290215616159782),(1325,21475876905),(1326,1657394489109315631),(1327,193520556818511),(1328,262472608100405034161413668908),(1329,762659319474213650280250245124),(1330,572024231006421096),(1331,1116978477548609557),(1332,1008892084881104917),(1334,623991905946860888497117528197),(1335,4058752123909970722864),(1337,756690505009790997),(1338,77380587539282836839481501),(1339,70124486727690471911596168),(1340,3023169),(1341,945894393560854487196821340198),(1342,224857241894961),(1343,32040113293508673926610965),(1344,1657384043480211504),(1345,222122824515613),(1346,76471347307691621823561876),(1347,1112516666678870180),(1348,70126183868677649702387846),(1349,314470321581096005162735452204),(1351,193520556802065),(1352,13577299091390355341329),(1353,21475344401),(1354,932341890627543176),(1355,837766848812695697),(1356,14905541226990418763829),(1357,9445881522747860287661),(1359,1026906485068472348),(1360,837764099563708551),(1361,1044961022799421573),(1362,1026943868463816800),(1364,1035920281392980070),(1365,9445872513899338244253),(1367,2150158270771006118239079124811820),(1368,1819630178432172085),(1369,1139536613564719249),(1370,1819630179841818677),(1371,127008962682917),(1373,61151627840759841105760759754349355092),(1374,1819512527667970077),(1375,107604728590813167058591749),(1376,175926021578769),(1377,891805646093164679),(1378,1387141674538803220),(1379,1441321209106374676),(1380,950348591616016389),(1381,1396185707030372393),(1382,11275468849),(1383,761199606222610503),(1384,7674566190327542120583),(1385,222122824515644),(1386,71950226139749677850309261346683961360),(1387,153935184994309),(1388,175924880678941),(1389,8191286722713437462673),(1390,981899629007347752),(1391,1819630178432040989),(1392,123323420585954960468361245),(1393,96717976684280812919078941),(1394,792313664997628419433094881326),(1395,871606505633623526136498110493),(1396,13134568226422339477509),(1397,1035913684323213340),(1398,484582695679543978212116655887160262901788),(1399,139649251532840),(1401,25569468520),(1402,139654017310906),(1404,9076870067984168173734),(1405,1720444883154100286),(1406,194069977014277),(1407,9335169523762027266236),(1408,841883855432555732500256227348),(1409,1026938374932725857),(1410,9408843898519966613556),(1411,9408979025202230313134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752569,get4 s2752569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129444f838d0fd5 0xadc07a83f908a2 0x7dc274428d8e5a 0x14ac1a2838f063b) (w 0x144c27989cb0fd6 0x198229ec72d160a 0x3b42bac6bf073e 0xc2c10d82650a1a)) (q (w 0x4c420e84cf0a7a 0x19b440186770baa 0x1cac213866b0c7a 0x28b435084f306d2) (w 0x20241b6872f0a26 0x1404339865d0cea 0x2c14146873300aa 0x17dc39c872d113e))) (q (q (w 0xd5a10dc12d0e7a 0xe4c3848363147a 0x2024213866d1006 0x11ba1b1c5010cea) (w 0x2c0429ec3530042 0x200c33b859506c6 0x19d440484270cda 0xcf418583638a02)) (q (w 0x1c9c1c683650fd6 0xda439583fb0e6a 0x1541b6872f09e6 0x4b439e889f160a) (w 0x19862fb87390e5a 0x77414a802b0e19 0xe3c25f8087039a 0x103c274852b08ea)))) (q (q (q (w 0xd842ef841b1396 0xab415882b90586 0x227c582821b0cc2 0x200c1b4872b0dbe) (w 0x1974335863d0cda 0x13cc02a85010ce6 0xa3439985130e5a 0x17dc39c812d0e7a)) (q (w 0x1d5c19f83628057 0x1cd439383f502fe 0x1cbc1b4872b07f6 0x2024335863d06da) (w 0x15439685010cea 0x4b439e828d0e66 0x4d2043c5f70e72 0x12b420a895f020e))) (q (q (w 0x12fc338822708ea 0xb2c38681dd10f2 0x1ccc043802b08be 0x1cd4096873d051a) (w 0x19dc2da85ed07f6 0x202421386730cba 0x1cac02a85010cea 0x1cb41b6872f06d2)) (q (w 0xae28f85f70e72 0x258c1f683930af9 0x154c13286710972 0x15d43508ab3160a) (w 0x13cc2898495145a 0x1b9407a873d0e66 0x1974213802b0922 0x140433a86731012))))) (q (q (q (q (w 0xdb41b4872f0e56 0x15439687350e4e 0x246a015c5f70e72 0x10ca043c6bf11b2) (w 0xadc1fc8451038a 0x4b609782ab09ea 0x295c5128a510ce1 0x1f8c404842704da)) (q (w 0x19ac33a83c5078e 0xda427c872f0e56 0x1cb439a872706da 0x4be2fb873900aa) (w 0x9b427d87ef0a85 0x17dc39c8055025e 0x1c3414c810a825f 0x11e422c872b080a))) (q (q (w 0x143c21883690f9a 0x1d0440a8131098e 0x1cc439a8727122e 0xadc24c849b0922) (w 0x9b4396812f0cf2 0x19ac3f1866d0f96 0x1ce4015805509f6 0x4c42fe410b8bee)) (q (w 0x1cbc21b83c515ce 0x1c9c1b2836d09c6 0x13d424c84910e6a 0x1cb40978679056e) (w 0x202433b85ed04da 0x1ce402a84fb0cea 0x42c1e1851f0bee 0x11ec4a784be8217)))) (q (q (q (w 0x15d2097c73d09e6 0x5d405e8ae107e2 0x197439a87270b82 0x19d440484270ce6) (w 0x2bfc1df87ea826b 0x11d42a98575094a 0x130c25f83e1065a 0x1cac2138135036e)) (q (w 0x13cc15b8369071a 0x8f411386751012 0x9941f9872f025e 0x19742f682830502) (w 0x144c28086770ce6 0xac398810b0e7a 0x17dc39c872d00aa 0xda4395421b8a3e))) (q (q (w 0x1ccc0d98135051b 0xfcc397812f0436 0xa041418265044e 0x17b4289872d0e62) (w 0x1974335863d0cee 0x42c39e85010ce6 0x17dc39c80550056 0xda4396412f8a3e)) (q (w 0x12dc2a48166826b 0xfdc20f87ed0262 0xb1c15682b70e66 0x1cc402a8b0506ca) (w 0x42c39e84f30056 0x1c3402981cd0e5a 0x86e0f086a103ba 0x5fc14e84b712e1)))))) (q (q (q (q (q (w 0x8a4269833f0516 0x15d405e81750456 0x1cd439383f70eae 0x1f2c09a872b0e62) (w 0x2024335863d0cda 0x15401585010cea 0x76428f85f70e72 0x280a114c12f03a6)) (q (w 0xd94173892f0a8a 0x13cc15b84590f92 0x1cbc1e786d8858f 0xb1c39982cb8452) (w 0x86c16e82ed0672 0x18f433687cb0e5a 0x42c39e85010cd6 0x14c2fb873900aa))) (q (q (w 0x78435081dd0e1a 0xb2a163c23d025e 0x42c39e872d0832 0xa4a165c2ed05ba) (w 0xadc07c87c9054a 0x1b7c19c82cb0e66 0x1a840ee870d00a6 0xb1c1a3812f03c2)) (q (w 0x11641d840f98e5a 0x1cbc21382290e66 0xd1407c87eb06da 0x1cac39682c709c6) (w 0x140433a8809026a 0x1ce402a810b0e7a 0x4bc0ee870d0bee 0x1740658a3281f3)))) (q (q (q (w 0x15d403e808104ae 0xc2c19b80f70956 0x154c27383450fd6 0x13cc36f8b050436) (w 0x1f2c09a872b0a26 0x734335863d0cda 0x1a840ee870d00a6 0x1cb41f9872f03c2)) (q (w 0x22ba065c10b0e7a 0x14c19e808700be 0x1cca043c3390e5e 0xab415b84910fda) (w 0x21c1f083650aa6 0xfcc39784270196 0x1c3407c866904ca 0x7340f081dd0d42))) (q (q (w 0x200c31e8809025e 0x1404336866b0cea 0x13cc015873100aa 0x144c2fb87390e5a) (w 0x42c39e81350e56 0x1564a2817e8057 0x21e04b828b06a5 0x12f2065ca571069)) (q (w 0xac39d40f7905e 0x42e0c9840a81f3 0xa02097c26d0cd1 0x1ac03f417f831e) (w 0x86e28c89ca80ff 0x15343db81c71111 0x71c15542298a26 0x25400d883e8527))))) (q (q (q (q (w 0xce419142c78ad6 0xa7e00e829e8597 0xd5c1aa82f508dd 0xd86266886285eb) (w 0x22da1b1c24f0d89 0x28416f43cf868a 0x4a437a43f3813a 0x6bc1798834880b)) (q (w 0x1d44141827f0a52 0x7cc16f440b92b6 0x10de109812b041a 0x2aa2043c08706b5) (w 0x11944af44ad8882 0x1116222898c89a7 0x10a295c513102d 0x17644f4404383b6))) (q (q (w 0x102e2ec840a83b7 0x1aea2a4c4410f51 0x15d61a983550bb2 0x149a0ebc24d03ad) (w 0x2a2293c50b06fa 0x142446b45d9947a 0x114415484128bfb 0xfe422888068cc3)) (q (w 0x17c165467989ea 0x180613686008597 0x1a0613689991435 0x193a350c36d0ef9) (w 0x78445046bb8492 0x122624984888d7f 0x52e2ea85ed0295 0x146628c83db0a99)))) (q (q (q (w 0x23d41f9811d01b1 0xf641b246d99086 0x103a36fc34509ea 0x2b9a17ec2a305fa) (w 0x1f8c404868d15f6 0x19dc33586750bda 0x2472207c26d0a02 0x58a379c065058e)) (q (w 0xd9237ac06503ba 0x542fd82c115f2 0x4c41e184910dea 0x24ac4a4874114ae) (w 0x1ec40c786d502ea 0x103c39d87a909ea 0x1943d887850de6 0x17543f88595025e))) (q (q (w 0x1f8c33b85ed1142 0x103a2fdc5010cd6 0x3414a440f80ca 0x145437482b30022) (w 0xe4429984d509be 0xbb4469855f12c6 0x542d385ad0966 0x150409881630276)) (q (w 0x17ec0ba822b1292 0x8f429c84f707ce 0x63c33587e30d1a 0x22843f880650de6) (w 0x165413685d50bda 0x103c09785010cee 0xe8429142958832 0x90c2a088351382))))))) (q (q (q (q (q (q (w 0x19414a86e98a12 0x17543f8866d0fae 0x9b433587e30d1a 0x19dc2f688a1031e) (w 0x1ba214ac12f0a02 0x1fc433687d700ca 0x1f8c34686770baa 0x63c13685010cd6)) (q (w 0xafc56186ac8dd3 0x12cc176830703c2 0x4ec00a85a70c06 0x25242a0813102c6) (w 0x17ec0ba889b0456 0x1b3438d892b0dd2 0x1f8c346877d0e66 0x194379818f0cd6))) (q (q (w 0x17542f688a10fe2 0x140433b859504da 0x8ae14a840f025e 0x83c11e81070c6d) (w 0x10a214ac477041a 0x12c43a642bf83c2 0x11dc18a88d285db 0x226044831c860f)) (q (w 0x154a18ec26f0945 0x1582215c3650856 0xe7407c44b18a26 0x102c1f7454187d6) (w 0x13344df841e8817 0x84150441f867a 0x8c0ac402193c6 0x1b943984159803a)))) (q (q (q (w 0x1f5c015873b0bfa 0x13f4136866d13c2 0x4d4395839d0e5a 0x17dc39c802b0e76) (w 0x20242a0402b8e5e 0x17dc39c84fd0cea 0x4d6396872f051a 0x76a146c28d0e59)) (q (w 0x17b451284770eaa 0x13f433687d70cee 0x15f404b8a431336 0x16444a9830f1602) (w 0xac3938735073a 0x200c33b8595026a 0x19d4404866d0fae 0x1ce4397828d09fa))) (q (q (w 0x86a015c0f90bee 0xdb401540f985ca 0x2734363402b8e5a 0x27ac27d41358ef2) (w 0xa36223877a8437 0xeb61d683b71329 0x25721dbc83d0fa1 0x15063bd83df07b2)) (q (w 0xd601a80770651 0x244203bc05f0a81 0x147405a81f501a2 0x1ac4ae81890be6) (w 0x17437b807100de 0x3a403b805b00be 0xea068c07701da 0x6ec01a80810636))))) (q (q (q (q (w 0x9d40c48af50382 0x60411940358dee 0xd637b8275006a 0xd44ae80b301c5) (w 0x34403b805f01da 0x2bc071403580ba 0x16c07680350be6 0x33c1c7403580ee)) (q (w 0xd2411a82310116 0x37c4ae81890be6 0xd4038806f00d6 0x17c02d807701a2) (w 0x225a01ac6f700ba 0xb2a03bc57b0296 0xf5c07c408b81da 0x3461ce8354819f))) (q (q (w 0x239206fc8e51349 0x2d441c40e3858e 0x741778a48816b 0x24841f780a9067e) (w 0xe7c049891b13ee 0x19b440186770b2a 0x3e627e86751012 0x259a0a5c30f07dd)) (q (w 0x2bcc52741f59192 0xe741d286c48463 0x8d62ef83648467 0x1ae44be82f7053d) (w 0xb2e17c85ea853f 0x8fc3e742f790f2 0x73c4a6826885f3 0x9a61b88784839f)))) (q (q (q (w 0xc6e28e83870d35 0x2ad21a4c13f1301 0x1e0410643879346 0xaf41ef8364871f) (w 0x1476333876a857b 0x171a017c02f0055 0xe3c539454183f2 0x244439438f811a)) (q (w 0xefc3b145a7848e 0x1be441a45c78766 0x17de0f588be8be7 0x2b4a2fdc3710f0d) (w 0x9145454603847a 0x22cc09887608c6f 0x9b413586548ccf 0x3400882ea8d37))) (q (q (w 0xb0c3074007800e 0x462aa8228801b 0x39a175c5e31141 0xba2073c06f04ee) (w 0x2bc07388f50f02 0x17447a409d813a 0x1b1a069c0e701a6 0x12643fd42e9849e)) (q (w 0x25842138a128dcb 0xa040ea85ce8dd3 0x1f8c2f58a570a86 0x9b4032858b0ace) (w 0x173e18b857883ab 0x16c22b8c5710055 0x115c42946f386e2 0xaec1a486d88deb)))))) (q (q (q (q (q (w 0x1b6641b87c105be 0x2c0a37ac4ed0de9 0x1bde379802b06e2 0x13b4015855d10a5) (w 0x147c37983e708ae 0xb2453b86a68abb 0x1f6409f8349066a 0x1b64002823d0f02)) (q (w 0x1d9c3bd839d08ee 0x115c00286f306e2 0x147c2b88375043a 0xd26015855d0bf6) (w 0xcb42ca88111601 0x1f643448683065e 0xba404984770a52 0x1d9c3bf877b0d8e))) (q (q (w 0x15c41a483710466 0xd261ba86f30a3e 0x77412782cb0851 0x148c139853e8597) (w 0x142403286870d2a 0x1b1c165871484e7 0xdd411983710ece 0x1bcc1a486f707f6)) (q (w 0x15761b8877e8597 0x163c2ba89610515 0xa042f285e70fae 0x15c603285511026) (w 0xcbc23e8a050c55 0x2584472447d884e 0x295c139457580ca 0x9ce30687e3109e)))) (q (q (q (w 0x9cc1f584270af9 0x124403288030c4e 0x157437986f713b6 0x11f42b842738692) (w 0x1c5413981dd0dda 0x276c24883fb06e2 0x157437983490dee 0x11f61b8871484e7)) (q (w 0x15c6068809712ad 0x614315c7f30b7d 0x129c2fd468380ca 0x12441128a570312) (w 0x1a0c02080248db3 0x2a3c315858700b2 0x18ac082810705a6 0x104414b81290db2))) (q (q (w 0x290c23a847f13ae 0x15c4309884f0d0e 0x1942f286270d1e 0xfe41fd80050056) (w 0x1bcc37b89db089e 0x11f42ae82cb017a 0x9cc19f82d30692 0x250c4ec8a42804b)) (q (w 0x9cc01288030fae 0x961a486f70de6 0x16fc315826b103d 0x3202cc0650266) (w 0x1641128189038a 0xd6c2688097020a 0x104414b812906a6 0x19423a847f13ae))))) (q (q (q (q (w 0x113c1fc80050056 0x200c23e855d13b6 0x3637983490dee 0x34202cc09708dd) (w 0x3429184c90a7a 0x1bdc1fd88030fae 0x9416886f30692 0x343138952801b)) (q (w 0x363798025065a 0xdd4012c3710ecd 0x8941ce800c844b 0x12e4065400d8de6) (w 0x228457d81d903a6 0x9b44a2842707de 0x1a3c31385e500ca 0x115c22786f68197))) (q (q (w 0x109c237808684e7 0xf1c2c7880912c2 0x228445585e70bd6 0xfec4ed81dd0922) (w 0x200c13686f708fa 0xb2e379855d0196 0x37a168c13f14ed 0xd6c3e3829900ca)) (q (w 0xb443cd8969011a 0x14c42a877b11ba 0x200c2b986a70596 0x15542fd80cb04da) (w 0x9cc2ae80050a06 0xdc400682690056 0x7c418d40cb8de6 0x129c32d8189000e)))) (q (q (q (w 0x17ec50c889f0072 0x1bdc16583f913b6 0x9a413980cb0dea 0x3400286f30056) (w 0x15d44d24039844a 0x9b40ee81d51156 0x11f41cd89db0922 0x1942ae82250dee)) (q (w 0x26ba065c6f30072 0x14d20eac855059a 0x10c426e8907091a 0x120c15d811d0866) (w 0x1f0416f814101b2 0xdc4363825d12ee 0x8941cf839109da 0x8740ea80390de6))) (q (q (w 0x32c29c802b08ae 0x144c25d89ec8197 0x9a406585fb0aaa 0x1400680390722) (w 0xecc003400d8056 0x8f412383030d8e 0x27741148265141e 0x1400681eb09da)) (q (w 0xe1400340398aaa 0x144c2aa83030a66 0xe7c04d83ea8197 0xf0c06582570d8e) (w 0x3425384a50072 0xf8c0654039800a 0x260c1328a0f047a 0x7ac27680390aca)))))))) (q (q (q (q (q (q (q (w 0x8941b88555001a 0x7d201cc6f30bf6 0x1f8c513409b873e 0x14ec08388250b86) (w 0x89427681510586 0xf0c24880390a72 0xfe42d889db064a 0x366006837108aa)) (q (w 0xaac14981c901d5 0x13b44ca85150112 0x276c01c853906ea 0x11541fc889f0b62) (w 0x340fc837101b2 0x22a413280ea8113 0xe6c26489f48393 0x1a5c4a1835b06ae))) (q (q (w 0x7242e885d51006 0x244c14b81890472 0x242c0c981070a76 0x183c09885590fa2) (w 0xc2c15983270952 0x276c24880d90112 0x7ac03284ed07f2 0x89404c855d06ea)) (q (w 0x11542d886ef0072 0x231a044c00d06e2 0x2a4472857f03a2 0x22740c988a1047e) (w 0x178c3e8890b1452 0x174c3e988450ace 0x2640f580650ba2 0x7d206cc00d0ef6)))) (q (q (q (w 0xf1c40188090e12 0x228445585e50bd6 0x58c2b781ad036a 0x28a444e826d10fe) (w 0x2640f580650832 0x3820dac00d0ef6 0x2a41228685029a 0x21fc13f823f1142)) (q (w 0x26420c81eb04da 0x172c2b385c30fc6 0x3640da88450bca 0xe41b885b10112) (w 0xe6006855d044a 0x1032044c2470b39 0x1a06cc3d3075a 0x211a0a6c3b3077e))) (q (q (w 0x8fc46241b586c2 0xebc1dd80068393 0x1de430a876683a3 0x8a61ec860683ab) (w 0xdc41ba837703a9 0x36006803904d2 0xe650887bf151d 0xaa11cc3211395)) (q (w 0x1f944aa421d843a 0x13141788a3884d3 0x9b44624273897e 0xcbc310429383d6) (w 0x10ec46b87e70cfa 0x14241fb849308ee 0xfa407b85c48567 0x1c7c24f82b30742))))) (q (q (q (q (w 0x11dc284843b07ee 0x29843fd40f78926 0xace13684930942 0x76423d81130c65) (w 0xb2e47185c48227 0x18f43f1865d15f6 0x54e09b815285a3 0x3de07b87e50bf9)) (q (w 0x45614e811510c5 0x27dc1cf81a71601 0x69e38e86bd14e6 0x133c26683ff1215) (w 0x19b440186770af6 0x2acc44742f18132 0x26458043039136 0x234c19a84248637))) (q (q (w 0x1c6c00687208643 0x28e051802a864b 0x3a214ac2950055 0x223a064c0eb0192) (w 0xaa193c38507be 0x2abc0ff41f383e6 0x9fc14181af158e 0x126c08884c28693)) (q (w 0xe160488ac686c3 0x612184c48b0611 0x2b4c05480c7002e 0x31e2f685950ada) (w 0xebe30b868911c1 0xaa063c24f018d 0x474015425984b2 0x82e105802a823b)))) (q (q (q (w 0xaa107c20f0055 0x844015420d841a 0x84e109802a8423 0xaa050c0a10055) (w 0x7e413041238246 0x81e103802a84c3 0xaa0f8c1f10055 0x954015425384a6)) (q (w 0x496092802a84ab 0xaa094c1290055 0x824015412b8256 0x97612e802a8413) (w 0xaa12dc25b0055 0x214c01543b39082 0xf4e3c0802a8777 0xaa0fbc1f903ed))) (q (q (w 0x1e6c01540298052 0xffe43d802a87b3 0xaa206c87d0055 0x21b401544259256) (w 0x1156468802a889f 0xaa22bc9730055 0x21bc015446f92b2 0x1236525802a8907)) (q (w 0xaa24fc1f9145d 0x20dc01544a191ea 0x6960d2802a8953 0xaa25dc8230055) (w 0x254401544ed90aa 0xd7e1af802a8a07 0xaa291c9770055 0x2a8c015453b8e0a)))))) (q (q (q (q (q (w 0x156632d802a8a7b 0xaa0fcc1f9045d 0x27c015422f950a 0xfce1f9802a813f) (w 0xaa21bc4370055 0xe3c0154405880a 0x27604e802a871f 0x21a2015c0d30055)) (q (w 0x1db2069c01d0036 0x19822aec773001a 0x173c3e1456587f2 0x8022b8c5090a7e) (w 0x74c4104201812a 0x2bf421345758272 0xacc1e389a30e12 0x253411f8619030a))) (q (q (w 0x24e404c8a0f0696 0x1de42ba82250567 0x7ac3a1877f06ee 0x17b41c3422584da) (w 0x89c08886928697 0x8c447784bf146e 0x19cc32e866d0fae 0x19ac3f189d310d6)) (q (w 0x167628484fb029e 0x13c42a984b10a9d 0xddc1b687828963 0xf4c30884a08b63) (w 0x7c412982108b87 0x173e20684128b8b 0xae01580e707a5 0x11dc23f8a070235)))) (q (q (q (w 0x46e1b6876881cf 0x5243b3876f0456 0x3d424889e08293 0x9b40a486a308ff) (w 0x46a0a4c76d0ece 0x524389851d005e 0x1db423f87670a3e 0x21aa08dc26d0ece)) (q (w 0x46c20c88750882 0x4b407a411b84da 0x2114401838a825b 0xe2e2eb864c8293) (w 0x20d223fc26d0911 0x9a451a448992f2 0x132c51182e084d3 0x174609b86008a3b))) (q (q (w 0x14c40a6897f04ad 0x25f2297c5130a5e 0xe7407b45d38c72 0x175e19b800681ef) (w 0xb7a300c37b000d 0xdb438a4607809e 0x184609482108c1f 0x1222310c3690e29)) (q (w 0xe841ca819112f6 0x21842b4827d0c9e 0x19dc2f685090492 0x19d4404866b0fc6) (w 0x1c434f427d89fa 0xdb438b43958652 0x15a623e87208913 0x1c5a008c4eb0021))))) (q (q (q (q (w 0x2bbc2a1460f8c1e 0x14e4316866b0fc6 0x8fc562462d8926 0x18b41b887208c73) (w 0x2b94291462d8e2a 0x1c3c38e8223144a 0x3b40f3464d89ee 0x17ba0f3c05b009e)) (q (w 0xcf41ab45ef8c9a 0x1141ee801d046a 0x28f41c68975111e 0x1c4c38786db0572) (w 0xe362c284f30c42 0x8f412e80990691 0x17bc24381e68693 0x2acc1c6834915fe))) (q (q (w 0xcac196872311a6 0xfb44db869f0726 0x1c5446a842707d6 0x202449086bd095a) (w 0x19d42f6857b1006 0x13dc27e86770cda 0x1884389870f0e3a 0xf9c31687250832)) (q (w 0x79e38a84890ad2 0xe7400682170e41 0x225a1c6c6210e26 0x2dc4324585831a) (w 0x121c4478189068a 0x157c57f8a010a8a 0x29d41fc889f001a 0x3d40e286db04ae)))) (q (q (q (w 0x1c6c22887150cf2 0x1c5c49086bd03ce 0x1c8c41986210e26 0x1c5c0068721071a) (w 0x79c38d871506da 0x79e15b86de816f 0x1b6c2af8a75034d 0x200c33b85950e2e)) (q (w 0x13f433a88090cda 0xec431087130e42 0xfe444f888f0616 0x3d40e28451001a) (w 0x79e0f3836d0cf2 0xcf4401838f01a1 0x13f41b2866d09ce 0x1c8c1ce85410446))) (q (q (w 0xdb40e2871703ce 0x1b6c07a8679056e 0x1c8427a80b70786 0x79e3108713001a) (w 0xf9c54982650961 0x26441704223801a 0x1f8c31e849306c2 0xd86339865d0cd6)) (q (w 0x28d20bfc17f0cd1 0x19ac3f1853915de 0xe360f3871b09f6 0xa221c7c36d15fd) (w 0xc3c257815b0bf2 0x12f452e890904f6 0x295c1c784750cde 0x19ac3f184f70e3a))))))) (q (q (q (q (q (q (w 0x8f427d86730cba 0x17e4247415b8926 0x262429f84af098e 0x4440d682e0871f) (w 0x1c6c0ad80b68223 0x56e1c6872303ce 0x14e438e8aef071d 0x13ec33587e30c7a)) (q (w 0xf1c24441ad8926 0x64431741ad835a 0x13ec339865d1212 0xe04137853e8323) (w 0xc3c33782f30d86 0x6440d683610222 0x1f8c31e870f0926 0x13ec339865d0cd6))) (q (q (w 0x1c6c05b83fb02b6 0x79c256838d03ce 0xe7c0a541118ad2 0x188438986bd034e) (w 0x646185830282b7 0x15f458080591335 0x1884389870f0e3a 0xfec1f4832f00b3)) (q (w 0x19dc2ca866d1006 0xdc4390811109fa 0x6b605b836d0e2e 0xfbc1c9839b0af9) (w 0x2dc387871d035a 0x2024088836d0e2e 0x188438984fd0cea 0xfc2088c3710e42)))) (q (q (q (w 0x1c8c0c884ad159a 0x19cc32e830f12a6 0x200c33a880902b6 0x13f433b85950cda) (w 0x1c840f386210e26 0x2dc1b6871706e2 0xeba05bc7150222 0x91c14940c7818e)) (q (w 0xee03a803a8223 0x1c3c38e80f90ad1 0x1d631087130d7a 0xd5417780971131) (w 0xbbc580415b86a6 0xcc434f419186b6 0x22840e68883010e 0x64404c834f084a))) (q (q (w 0x1c5419583c702b6 0x20241f7894507d6 0x19d42f685951006 0x1c7427e86770cda) (w 0x1c4c05b839107f6 0x1d62b480750c42 0x1641698a3d132d 0x19dc2ca83fb0e1e)) (q (w 0xe441f5866d1006 0x1c4c33a8809016e 0xfac18781910c42 0x1d405b83910e3a) (w 0x19b440186770b2a 0x1c4c27e86751012 0x2dc1c883ef0c42 0x16627e86751012))))) (q (q (q (q (w 0x15a203ac8eb0421 0x17f202cc60f00b2 0x11e2043c723073a 0x130c1f881b7044e) (w 0x17b4140862f098a 0xfb4339865d0cee 0x2de28086751012 0x2dc566889b15b9)) (q (w 0x258c1ce83930e46 0x16438c870f060a 0x1884389836d0e2e 0x56e23e87210656) (w 0x41c24784b513bd 0x23451e84550bfe 0x1c744b18b010636 0x19b43e588030e1e))) (q (q (w 0xfdc33a8809084e 0x19dc2ca866b0c7a 0x1c8431087130a02 0x5d20d6c0590e32) (w 0x2b4c19e817f03de 0xa2432882350432 0x154451e85f908e6 0x6b41c987090966)) (q (w 0x1b6c38e83f70366 0x17b402c87190e1e 0x19ac31e86770af6 0x140433a8809084e) (w 0x147c31087130e42 0x6b618582e505ba 0x1c6c25282230729 0x56c27980bd035a)))) (q (q (q (w 0xc1428086770bda 0x1c5c23e872100b2 0xc6a0adc2b106da 0x56c12e83490726) (w 0x17b4387871d0616 0x200c33b857b0b2a 0x19d440484270cda 0x1c8402c83050a02)) (q (w 0x1c5c310871308fa 0xedc12e415b86da 0x7842bf41b7847a 0x7d41c98321016e) (w 0x2641788abf12ea 0x16438c870f0e3a 0x1f2c40186770b2a 0x140433a88090cda))) (q (q (w 0x12ca05bc6210e26 0x16041f684bd062e 0x2ba41c980450642 0x1f2c401897503ea) (w 0x109c339865d0cda 0x79e28086751012 0x79c04680ed0349 0x28b429a869f08ea)) (q (w 0x144c0ad814d036e 0x202438c870f0e3a 0x1404339865d0cea 0xc1405b86210e26) (w 0x1c5c23e872100b2 0xc5430f415b86da 0x1f5c23b8953136e 0x19d440484270cda)))))) (q (q (q (q (q (w 0x16cc22a41f58a02 0x11d40f3808d06a2 0x28b41f5814d0a6a 0x6dc0ad83c307ba) (w 0x2dc0fa87230a26 0x19cc3e588090cba 0xc14280866d0cea 0xdb438b847d0e42)) (q (w 0x1c64387871d0a72 0x56e310871300b2 0x66419385df15b5 0x220c22a83bf029a) (w 0x3b4212825d1062 0x1a7c046809915ba 0x1c6436d85af03ce 0x13dc2af8059060a))) (q (q (w 0x13f4339865d07ce 0x1884389815b1136 0x8aa0ccc71d0e1e 0x53426a8327035a) (w 0x97429b8531077e 0x157c02c8305017a 0x56c39283e709ee 0x2dc0cc84750e3a)) (q (w 0x1f5c0438059060a 0x188438984fd0cda 0x56c39280590e32 0x10ec19240878ad2) (w 0x16602c8719060a 0x42a043c0870911 0x21c38a40b7832e 0x200c40481a6810f)))) (q (q (q (w 0x19b433a832d0b2a 0xe7c28089630cee 0x21c35e86210e26 0x122402c847d0e42) (w 0x127c29940598e2a 0x184a043c5131122 0x252c299410b8ba6 0x6140e7415b8a62)) (q (w 0x1f8c53d419995ae 0x40a0d3c4930c7a 0x285c50f41038a16 0x6b627e86770af6) (w 0x13f426483e50cd9 0x15cc35341b793e6 0x1640928947152e 0x1bbc09881370432))) (q (q (w 0x974363839f04aa 0x73e3b3800d0efa 0x1b1c26889c90bc9 0x8f412e881d04fe) (w 0x69c17541e784da 0x343be844303ba 0x17940cc41a784da 0x80c2e58567108a)) (q (w 0xb7417283c08333 0xa6414e80de83eb 0x9b450687c70407 0xd2c33142238126) (w 0x9be0ee89ff14de 0x60c54c81090331 0xcb41f485511156 0x110c1cd839304de))))) (q (q (q (q (w 0x42604c849303ba 0x10fa0c1c4f70b61 0x144c3bd802f028a 0x4dc0d387870aaa) (w 0x1de402c800d0efa 0x116c28241458306 0x1e1c2aa882b043e 0x343be8137034e)) (q (w 0x105a0c1c14500b2 0x32c24282a30412 0x18ec4ee8519000e 0x6662aa845b0a0a) (w 0x9dc13a83d91535 0x5140c185550332 0x4dc0d387871056 0x343be86ef00b2))) (q (q (w 0x1c5558260828b 0x14640bb81810196 0x34583863b13ba 0x32e2aa84eb0a26) (w 0x9d450784870b35 0x32e2aa80cb04ca 0x125c09c81d30fa9 0x91429788c708ea)) (q (w 0x283c47286c7047e 0x4543a1877f0112 0x1dec1fb80990876 0xdd43b381eb0196) (w 0x343be86ef0a06 0x1554275814508c2 0x124408985cc8113 0x994133826b0a96)))) (q (q (q (w 0xfdc21d81150112 0x2640f580cb0ef6 0x11841ba85030ece 0x1df437787430efe) (w 0x13ac2898145001a 0x11d448040898aaa 0x79c0e7877a8197 0xddc3bc839f0446)) (q (w 0x1e1c3a1877f0ece 0x8f40a2821d0112 0x51423083ba8227 0x113c092848c822b) (w 0x97408986c68273 0x51410e81150272 0x20b429f411386ea 0x19644718834822b))) (q (q (w 0x1f3431987cb03b2 0x1a344c48afb08f2 0x4e621d83f70926 0x1afc0bd8acf0d4d) (w 0x1a440bbc5ed0c82 0x1dec16f81390d2e 0x41c092812303e6 0x84c10681ab0382)) (q (w 0x1bbc3a1877f045e 0x9b410e800d0efa 0x44c2ad87790f0e 0x1d9a0c0c089028a) (w 0x2b0c16f809f00aa 0x1a9c09882ad0062 0x1afc456817b039a 0x17b432088091142))))))))) (q (q (q (q (q (q (q (q (w 0x1dfc34b86910d2a 0x10ec1fb84930e86 0x6ec0e081648063 0x41c10581f104f2) (w 0x14fc26585750272 0x124c3a1877f0062 0x9b410e800d0efa 0xb3420940558f0e)) (q (w 0x117409284ed07fe 0x60402a877b013f 0x1de40a2821d0112 0x27a02ac1130ab6) (w 0xdc064409f843a 0xb7c02580a502d2 0x2a2201bc461043a 0xdd401b8003004e))) (q (q (w 0x41c10581f308c2 0x132c1e185750272 0x1dfc018853f0a86 0x9b410e84930e86) (w 0x5da013c00d0efa 0xb7c34b8691027a 0x41c09181f30272 0x8bc109820d0356)) (q (w 0x15404f877b004e 0x1bbc3a1877f04da 0x2243c3800d0efa 0x156c3bc8145043a) (w 0x206409c40278226 0x4943bd826d04fe 0x1df43a1877f020e 0x8f43bc8787001a)))) (q (q (q (w 0x117420840318356 0x1dec21d82ca806f 0x1f8c32e8afb006e 0x131c2f185e90c7a) (w 0x1034136868104fe 0x1df424987430efe 0x17a201bc21d001a 0x9b413f85e305a2)) (q (w 0x15621d83f70926 0x11740e7835d082d 0x154265877b103a 0x124c3a1877f0d02) (w 0xdc10e800d0efa 0x14b437783d90062 0x156c3bc8027047a 0x51404487870226))) (q (q (w 0x34112877c804f 0x9e0448787004e 0x7ac2ba826d0565 0x154c1f189948063) (w 0x17b42054037920a 0x202433687d70cee 0x5b402c40558cea 0x27e272820c8113)) (q (w 0x8ea089c12500b1 0x5a402c412583e2 0x51605082108273 0x25d20b2c3df0451) (w 0x6bc02641698afe 0x17b42bd827f070a 0x91c27e864f0cee 0x24c009404d8122))))) (q (q (q (q (w 0x5b6006877c8027 0x1a0bbc29714a9 0x171a0bdc3d707ba 0xf440b24181877a) (w 0x33e27980ce82cb 0x1bc20c1c4670ca9 0xa1c1764199801a 0x6be233869a834f)) (q (w 0x12c2007c00f0139 0x1194073409d801a 0x6ee278842a81cf 0x170a015c0ed0055) (w 0x25c06941c181da 0x73e0f2805881a7 0x16208ec11d00b1 0x114c02c41e588c2))) (q (q (w 0x82622f805883cf 0x16210fc45900b1 0x14c02c41e383c6 0x11e023805880a7) (w 0x162025c04b00b1 0x4f402c41238246 0x4fe09f8058827b 0x1620a0c14100b1)) (q (w 0x49c02c41218242 0x1460288058824f 0x1620aec15d00b1 0x5ac02c421d843a) (w 0x1660b3805882d7 0x104a04dc0930135 0x1ff413e41678226 0x149c02a422389fa)))) (q (q (q (w 0xfbc187866d0fae 0x15f202ac6751012 0x76a112c3151162 0x13440ab422991ca) (w 0x8be049897482af 0x25ac33b801b1101 0x24412384fd009a 0x98612780c6809b)) (q (w 0x9be3d686d314ce 0x9e613b84a70139 0x9f6135890f0bb1 0x215c143c2c306c9) (w 0x105c20882a309ae 0x7ec26883588567 0x7ee00d801d002e 0xb0e3d6800d0f45))) (q (q (w 0xd5426884cd0dc5 0x2b4a165c10f0a36 0xaa453642d190ee 0xeac13742d3824e) (w 0x2752137c6d30eb6 0xda43b442e183c6 0x24c2175c09905cb 0x1c4424884cf12de)) (q (w 0x4dc3e9863d0842 0xaec0a0843085db 0x794083805885df 0x112c48581cd0262) (w 0x17542bd88a11166 0xbc60f5826d0bda 0x51e04481470271 0x2bc0588aa105bd)))))) (q (q (q (q (q (w 0x6a2057c0e501d2 0x396090805d039e 0x48624381210821 0x67e0cf81a30111) (w 0xd9a0d1ca7d05b5 0xa8452a41a9831e 0xc4c3f64097812e 0xc1656385cc8607)) (q (w 0x8cc1b1805507d5 0x8ce33a88090e7e 0x1a18dc4e70421 0x1fc040805f00da) (w 0x1fe0f1818880db 0x231a190c1e11521 0x15ec5638325944a 0xc9e27e86770bda))) (q (q (w 0x239419384650b5d 0x26416382f902d2 0x19dc2bd859500ca 0xc9e27e86730cba) (w 0x10f433887a31025 0x6140448a63039a 0x158c083803d0b42 0xb1c4128ac712d6)) (q (w 0x7ac19384390132 0x17b427b822100ca 0x13f433b857b0b2a 0xc5c1818118864f) (w 0x2a3c46a85a10e12 0xb1c0b485630ade 0x19ac31e859500ca 0x64c04c86751012)))) (q (q (q (w 0x13f433b857b104a 0x1940714119876e 0x38e27e86770b2a 0xbe41228303918e) (w 0x1e343c58885076e 0x19dc2ea857b064e 0xb7a193c1eb09fa 0xdb4193432f85a6)) (q (w 0x99c0ec85cc864f 0xb1c51286690c5e 0x110427d86770b2a 0x165451282c7123a) (w 0x1dbc22084fb0cee 0xc9e193876d0e7e 0x1de43be877f0231 0xcc6220877c8233))) (q (q (w 0x1b1a08cc3270232 0x92412387850772 0xc9c08c83b7047a 0x39624380e48233) (w 0x1d9a1a4c2a91185 0xb4a08cc3270232 0x25fc00342d38412 0x2acc072889b0942)) (q (w 0xc9e28984f304ba 0x13cc33482650a19 0x93c009434b81da 0x8a21a7c6c90027) (w 0xfca114c1b311ba 0x82c10984e7109a 0x2b4c0f785be86a7 0x11ec0b4828b020a))))) (q (q (q (q (w 0x1944be86b9053a 0xfdc33687cb0bda 0x13e43358677144a 0x25d400d81688517) (w 0x2d411a435980ca 0xe441ab833d06ca 0x5a45808015003a 0x19dc2ca806512ea)) (q (w 0x2d627c866d1006 0x2d41aec48515fd 0x165427b8b010722 0x13e433688030cee) (w 0x227c11a40b5800a 0x1d5a1b0c4e509ce 0x2d41b3c01d116a 0x844046897502d2))) (q (q (w 0x194104811306c2 0x19ac31e866d1006 0x1427c86751012 0xfca05ac89b04ba) (w 0x206c003852b0116 0x1aac01a805301da 0x109c05a403584ba 0x13cc1f0889b006a)) (q (w 0x197433a8809145a 0x2d628984f90ce6 0xd9411a80b91071 0xd5c57f833d090a) (w 0x2c0400a801d0722 0x19427b897502d2 0x19b440186770b2a 0x59a05cc00509f2)))) (q (q (q (w 0x13942738361850e 0xd9c05c43858412 0x844046897502d2 0x18f4336880300ca) (w 0x13e433a88090cd6 0x16205cc3850226 0x9dc0f1893108de 0x44c02980b907b2)) (q (w 0x3e436586990412 0x13cc05a842707c2 0x2024516800500ca 0x13e4339865d0cea) (w 0x10bc0be40b58a26 0xd6408285a515a6 0x109c05cc7570516 0xe36245800686cf))) (q (q (w 0x19dc2f6806506cd 0x19ac31e866d0f96 0xfdc27c86751012 0x19d44048a2d016a) (w 0x144c27c86730cba 0x94433440b58232 0x18741e682191242 0x123c2fc85a90aee)) (q (w 0xb642338469083a 0x18f416b817302e2 0x13e433a88090cd6 0x65c1c986c282e3) (w 0x16bc54780ff092a 0x293413a41738642 0x3b4002854d1396 0x137426f83608433))))))) (q (q (q (q (q (q (w 0x1ad402982d78432 0x13cc3cf820902e6 0x19ec1338aec82e7 0x180c10842d981fe) (w 0x864046810509c2 0xa2c029810706b2 0xfdc3ab82d90d6a 0x109c4b686d502e6)) (q (w 0x2d42b080f9144a 0x46429c84f702e2 0x19dc2f6806509e6 0x19ac31e866d0f96) (w 0x19cc32e86751012 0x65c26940b589f2 0x12443ff84bf0666 0x289413282671262))) (q (q (w 0x17b407f867b03c2 0x13e4339865d0cee 0x12544458318820b 0xd942a883cb055a) (w 0xcf4266833f0752 0x74034835706b6 0x25d40b485890b7a 0x1b245348a2515be)) (q (w 0x1e2408286a9064e 0x216403284f30a72 0x19ac31e866d1006 0xf843c98513000a) (w 0x13e433b85ed0f1a 0x231c01f88e480d3 0xb642178241045e 0x19dc2f6806501fe)))) (q (q (q (w 0xfdc370866d0f96 0x41627c866b0c7a 0xb141df805f0611 0xd94143823504ea) (w 0x2bb40f7833d0a1a 0x2f444d80ed0696 0x19b43e5866b09e6 0xf84289800509f2)) (q (w 0xd6400e897c82e3 0x5c4534897502d2 0x1e4c33687cb00ca 0x1aa41fb84f90f1a) (w 0x1a41fb86e1020a 0x18f408c80b50f1a 0x5a2034c4f90cd6 0x200c032897500c6))) (q (q (w 0x532031c4f90cda 0xac0d280cd1036 0x5c42668063011a 0x226c19380ed006a) (w 0x28941f086cd00a6 0x144c51680f90d5a 0x1a43c587a30f52 0x19d440480650232)) (q (w 0x1427c86730cba 0x20d40108a5480c7 0x258c0ed830f0b46 0x289421382170dda) (w 0x200c33b85ed00ca 0x147c35886751012 0x19b43eb839d0ea2 0xb8c36e402189f2))))) (q (q (q (q (w 0x18f433687cb07ee 0x76a034c4f90cd6 0x93408b8593144a 0x11dc29486350046) (w 0x17b41ce80210eca 0x13e433687d70cee 0x153c08f80c88047 0x8f413286c90422)) (q (w 0xf8407f867b057e 0x82427982d6816b 0xd3c066c05307c2 0xf841c280b50d52) (w 0x19dc2f684f30226 0x147c2b0802309f2 0x14c10c40b589ee 0x1b2407f86a907c2))) (q (q (w 0x1fd429485070756 0x11dc2ed89df00d2 0x1e343c580b50f12 0x18c28f85610046) (w 0x17b4279811909ee 0x19b43eb87cb0cee 0xcf417a402389f2 0x2bfa031c03f06ca)) (q (w 0xe4c2be8317126a 0xa644b240b58722 0xfcc26d8210820b 0x1640e2813d006e) (w 0x39413a84a103c6 0x1bbc10481131566 0x47e029825d0a26 0x47c3bd83f70171)))) (q (q (q (w 0x1f2c2898a2d0d4e 0x1974335863d0cda 0x19d440484270ce6 0x1b1c27c86770bda) (w 0x2e63a1877f01f2 0x8419684770449 0x1e141ce8953136e 0x1df408c84270172)) (q (w 0x1f5c3bc87430efe 0x13e433a88090cda 0x148413940238046 0x17cc26240b98732) (w 0x1d208fca431502 0x105c208829709ca 0x47c0b9c47500eb 0x75c11e82430172))) (q (q (w 0x2e651280ff03c2 0x22520d2c36d0045 0x2aa10cc6c705d2 0x74353835b0722) (w 0xf5456f8185007e 0x1b1c0498a2512ea 0x1dfc2ab85130906 0x200c33b85ed0e86)) (q (w 0x128201fc4fb0cda 0x1ac02e808103c6 0xcba035c0530646 0x14c007806b07e6) (w 0x2e4353833b0412 0x1d0c37782090226 0x1b1c3bf80ef07aa 0xb7a055c7850026)))))) (q (q (q (q (q (w 0x3c03583f31186 0x3fc353833b00a6 0x176c14b810700d2 0x1dec23b860513be) (w 0x1b1c1ea80ef0156 0x1bbc01f87850026 0x200c33b85ed0efe 0x197433687d70f96)) (q (w 0x6943be84fb0ce6 0x18a009c1190046 0x23405080a91072 0x97419382110d5a) (w 0xe142128113000a 0x1ab2011c3e109e6 0x15841ce80cd151e 0x200c40480230a92))) (q (q (w 0x19dc33686750b2a 0x1e5c22384f709fa 0x2baa011c4410f16 0x1e8c3a7802301f2) (w 0x4c08c84410f16 0x1ec407c86d48047 0x34201fc0650f26 0xe7440187d711fa)) (q (w 0x8e1b6802280c7 0x4e01183310025 0x144c51683270d49 0x197433a88090dd6) (w 0x3fa011c5010ce6 0x1a942d78a8f0a42 0x8c3ba8561019a 0x19cc2f688090cba)))) (q (q (q (w 0x13dc28086770cea 0x1da43b684410232 0x5c435240238026 0x46428f8513145a) (w 0x197433a88090ede 0x19ac31e86e10ce6 0x1db422083f709f6 0x141c1a540ab8026)) (q (w 0x1a9403489ab0fea 0x11dc2d789df0bb6 0x1f5c32e80ab0eea 0x13ec33686730f96) (w 0x46429c80230ed6 0x1da43b684410ede 0xfd41b740238026 0xcb424a8757097a))) (q (q (w 0x3140ec805680d3 0x19dc2b6862f017e 0x140433a88090746 0x230418d836480af) (w 0x5c06040ab8572 0x19dc2b6897502d2 0x23c2e640178a02 0x15c1258241002e)) (q (w 0x17b45128adf0b0e 0xe0c22085010cee 0x1a4571839707d6 0x202432e83a3145a) (w 0x19d433985ed0c7a 0x44c28086770cd6 0x110439f876f0412 0x25d41ac829e802f))))) (q (q (q (q (w 0x2b7c2db8a2d0e52 0x18f4404865d0366 0x19d433985ed0f96 0x13ec33b866d0cd6) (w 0x46428980170ed6 0x1db4220873f0ede 0x4c3b480230d8a 0x1dd41198500802f)) (q (w 0x11043b48023002e 0x1d9c1b680130eda 0x14c04440138026 0x8e11e8172802f) (w 0x109c1f680b512c5 0x49c2b2406989ee 0x6241a288a505be 0x87c44f8121000e))) (q (q (w 0x19e409f814107f2 0x14d42a38992811f 0x10cc21884e5110e 0x2d612b851309e2) (w 0x6ec27389930a69 0x2d4098821b04ca 0xf84289814d000e 0x231a05cc89b04ae)) (q (w 0x86c13580e3124a 0x4e40448131039a 0x20fc0c981071416 0x15ec32e82f9076e) (w 0x87c28086770ce6 0x111c0d640bf8132 0x25ac2bd880301a6 0x2fc27e86770cda)))) (q (q (q (w 0x13dc03282210132 0x280404740bf8026 0x23e10f84f107f2 0x5340a083f30381) (w 0x280c5008433094e 0x30615b821f09e2 0x104c23a8297036d 0x3161fc81130822)) (q (w 0xd2066c1f10415 0x1e6407c86cb1136 0x226c003403580ca 0x512068c3370672) (w 0xb9c204828f020e 0xfd406882cf052e 0x87c02980c109ca 0x14009808f056e))) (q (q (w 0x2fc12e866d0f96 0x12c02882de8183 0x38e09d894881a3 0x154441a85ad15a6) (w 0xb3c14b894311a6 0x9e4250818b01a2 0xcac19683e1084a 0x974512842700d2)) (q (w 0x87c03284190a72 0x19dc2ea85ed056e 0x19d4404866d1006 0x4c27e86730cba) (w 0x236a08cc0bf000a 0x5a434c835100a6 0x19414b829d01f2 0x49e27e86751012)))))))) (q (q (q (q (q (w 0xe7c490814b15c5 0x20d20a5c42700ca 0x16b456980b701c6 0x1a419688d30aa2) (w 0x250c1f0827907b2 0x4645128427024e 0x87c03284190a72 0x19dc2ea85ed056e)) (q (w 0xd433687cb1006 0x144c33a8809145a 0x23c27e86730cba 0x1a605f80050026) (w 0xcac14b8053059d 0x1a449d89870d5e 0xadc10f8a2d006a 0x4c04780bf0a26))) (q (q (w 0x202433687cb000a 0x13f4339865d0cea 0x1c24584a080d3 0x226c13c8aff0616) (w 0xe441c983c30afa 0x235454f8427047a 0xd407c80ff151e 0x13dc03484470f32)) (q (w 0x23c05f80650a72 0x19dc2f680050026 0xd627e86751012 0x3b402e81cf0105) (w 0x2894133817480d3 0x1aa40c580ff0cf6 0x2fc05e80c10942 0x17b41f082790f12)))) (q (q (q (w 0x23c55284ff0cee 0x4c01a878d000a 0x5041a38ac8816f 0x2b7c3b08365030a) (w 0xf8405b86c9144a 0x2a9427f86770bda 0x1404780350f1a 0xadc10f806509e2)) (q (w 0x50416f40358026 0x30633c8565016f 0x12f435a84751219 0xfc418b81cd03c2) (w 0x258c1f683930afa 0x1ad2071c4270f62 0x38c195833500d2 0x34408e80c10d3a))) (q (q (w 0x9e421283d30f4a 0x19cc404865d12da 0x1e4c01f84fd0cea 0x14e427b80350ac2) (w 0x2fc00984f1000a 0x79c062403580ca 0x168c1838096807f 0x76c2e08191106a)) (q (w 0x28942c8895b065a 0x16542f6806512a6 0x19d440488030cee 0x19b43eb86b10ea2) (w 0xd428f839d09fa 0xeac21286c8812f 0x2682062c03f0182 0x1a435440e389e2))))) (q (q (q (w 0x12f425f832b03c2 0x109406880e30922 0x1e245528477069e 0x9e43d2811d018a) (w 0x197410f82b707c2 0x158404b84fd0ce6 0x1427b80350a3e 0xd605f801309e2)) (q (w 0xd601a84f706f1 0xb040a080470e6d 0x75c512811e808f 0x19dc2f6806503c2) (w 0x176c339865d1006 0x25e27c866d0fae 0x362062c36d0069 0x36601a8013000a))) (q (q (w 0x2cc08cca01000d 0xeac36380ef01ae 0xc04449803f0722 0x44c20884130682) (w 0x2fc00983f903ce 0xfe01a80d90f0a 0xb7c25081e301e5 0xcec029806b00d2)) (q (w 0x3bc35383d5001e 0x1dfc05f8005012e 0x13ec33687d70432 0xfc3bd8477088e) (w 0xd406280d90f0a 0xfe002808e806b 0x1ae01a87750026 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,26374324228),(2,163),(3,14631420108),(5,477417848613208068),(6,2040039),(7,77077212075463598836686900),(8,9408979025201693687970),(9,1148544363044741160),(11,8560118009300698406952),(12,10920940888539839766533),(16,4612231011163616059477),(17,6896593738636850556526258238758964),(18,16711843924),(19,16980582614),(20,846777894210412596),(21,631416521395984781813470076980),(23,125350835552297),(24,38387305946432196359766069),(25,59243748473242993550229637),(26,1148534461332889640),(27,77078245480485829243142334),(28,436899744141443089),(29,932353985658028167),(31,9408979015306558758952),(33,468396903650983953),(35,1040449721154461736),(37,9195020328),(38,544993833457721373),(40,9195003944),(41,9731907624),(42,113945870621598623935774780),(43,5435985386703805128339200141377552),(44,8560081975006121230376),(49,15385147560759206051860),(50,67),(51,66800826099900788803485832),(52,7674624743720103247912),(53,77077470577608845301850152),(54,539804727765020336780639010951),(58,6896603643066257636832965005320244),(59,1950092727538851881),(60,6494042131851214160008),(63,6862986027122870591528),(67,5192928284428498097129128608366645),(68,8560118009300698333224),(69,112710479126663),(71,77078356093391329354334248),(77,106398016389494582217973789),(78,9408911461311812714686),(79,1022420481855356980),(80,86321663090740),(81,117108525670452),(85,4990022472863338703673550387077172),(87,67102393526068135914086532),(90,347130055800814953540944202204671032705181),(91,1040423332942479400),(92,23295503705049301704935970759161969122215382024245),(93,116010960257179),(96,8523427204576987725864),(97,10478448742390829391892),(99,309517049750148608216705245204),(100,999903581418201230),(101,8744252144078453194832),(102,846779546632224820),(103,1153061707776221399),(104,9799016488),(105,12545173125540526235653),(106,76472675441733133644497041),(109,12544204851622588293140),(111,38387305919409498479935492),(112,32040297616812779986288679),(113,77380661366798129219485894),(114,76473007546182902513541160),(115,37782953514402599168942084),(122,130857387729111),(123,314474552821523216905978683458),(124,4464589500730231504925),(125,4706086072895540253909463344054357),(126,25233924137),(127,21475328017),(128,118211661054084),(129,1711436583985127484),(130,13134550210374361849933),(132,2576128494085509586768079448612905),(133,12581147889262788116516),(136,69822545371156),(137,125905154768936),(138,38387896273773801046147134),(139,10773132750418941878276),(140,9408884439714182676684),(141,954832948380508244),(142,95118829191208),(143,34714767686530264332668718887793937254802530877484),(144,9335097462319832473640),(145,90718635196456),(146,9224227824150619832372),(148,125905692565556),(149,125905155432500),(150,1144041314314805454),(151,69827109388348),(153,32038969451238373185609732),(154,15828315339217540202581),(156,8560118003803140194344),(157,1324114368627277863),(158,96218475716648),(159,127005338427432),(160,127004801294376),(162,6936777502618954014772),(163,70126183868674899044253736),(164,15384998935372755279892),(165,106397278519729434342891549),(166,139103053660317),(167,13909408048608015351885),(168,76775866388575340004491462),(169,162734633459748),(170,6004316231099598000573751083728900),(171,102762384398893330567692292),(172,4464580478135330742277),(173,9445872513899270996140),(174,101716034101288),(175,572025880273805374),(176,2150175605558518084890695901233196),(177,3763433053903607095300),(178,122609976574048),(179,8560320698773867495464),(181,8560118009300832550952),(182,16711860326),(186,307041168527758110209454997532),(187,1531332183590658133),(188,59485184138906111196473273614839693356),(189,140202699579596),(190,10773132750418941878293),(191,1441218408191868973),(192,1139532215585316948),(193,38085258954455229361668140),(194,27179630596),(195,1720444883556614203),(196,102266259734690),(200,841883855432555732500457570324),(204,77078319285472674971369662),(206,4686036001307274756144),(207,8744801627218558124072),(208,131407076245678),(209,32039854985043497655418929),(211,32039855012066195602448388),(212,1657381842846195757),(215,4095636594410694066220),(216,13209264929842041069615),(217,13209309965838315200559),(218,257522056684557133011378012180),(224,631415917375819351915316256820),(225,2793793),(228,279255616047169556),(231,97318390079528),(232,139103053717710),(234,1008923978503266357),(235,175930249420817),(239,1333122667058085905),(241,97318524297256),(242,16712015912),(247,1860040527677202491),(248,12550823988),(249,12013690932),(250,1008927826794635420),(251,12013756469),(252,860291444220592181),(253,227806659116024777021059047429),(254,1387164214124494893),(256,1387137825644027909),(257,314468810239385581783198769218),(258,1148554809748234424),(259,98417364869172),(260,15638241320),(261,846777896962129972),(262,846777896961998900),(263,828760198978109492),(264,846774597487591476),(265,846777896022474804),(267,66526963810396),(269,544992733677658150),(270,136901613223976),(271,15638257704),(272,16644513845),(273,38388007003776739223027765),(276,517288687569449424099121685831022530961474),(277,38387859362269055960227880),(278,130870721258093759498174490),(280,4686036011203349512252),(281,13909799880468300832852),(283,13429788191944442740780),(284,77380661420849021262217415),(297,103916399468596),(298,139100906020916),(299,1139514621251829917),(300,103915459944500),(301,139100905906228),(302,139100905775156),(304,37782842987078687526199316),(308,4686036001307274756156),(311,1116978477884440661),(314,140200551743650),(316,1148544913606688943),(318,15089819494549845041160),(322,9076870068535266394247),(324,21878128711),(326,125358687854697),(328,1860056472005361705),(329,69823015329812),(330,455615737116792044564228309044),(333,12544168821175965876229),(336,1459221259950268420),(341,139654017433774),(343,13503584176538181550126),(345,614089594669226572198767263864),(350,1108012516356276431),(353,8053940326),(355,153939748495365),(357,267426484283608800524601991188),(360,14905446626106724990996),(361,9298190418837270208552),(365,15053020595190753755202),(367,9798992004),(368,7674633752568625463336),(370,123159731503188),(372,117658214178877),(373,1008924520473862165),(374,8377266591294230477644565196619817),(375,1071984270166253608),(376,130875407064391690742308917),(379,3689763192640899457053),(380,169330495414325),(381,13134550210374026240036),(382,8560320698774472671368),(385,4464589479287607115820),(386,6491133676271703781155779595370500),(394,1711436585126076507),(398,14352138904777051815980),(399,1044961022799683748),(400,1657385142991986705),(401,936836693155217543),(402,1783491980006211628),(416,16913375373),(417,140202431127709),(420,69217054412140212074381445),(425,609133602644342436760695054388),(430,76473708707133329973551292),(431,1139527816062410804),(433,954848891298807869),(450,74357387515002780008218664),(451,792320012448562785433919438901),(452,69827377725500),(453,2990397),(454,1139541012484047021),(465,193520556679197),(470,1139534415615672526),(472,9408884439714182652111),(473,9445872513898733871156),(474,9408979015306290307234),(487,9335160511064878801074),(492,1139514621251829812),(504,1657381843852976176),(505,86321663098932),(510,74961075454361527884324984),(511,1022420481855488052),(514,9335083949869669654580),(515,881482220727887451853708238889),(518,1022418281489924148),(519,4686017988558234329117),(527,886439425257561276350460485670),(529,15906668685),(530,118208037281844),(531,193520556744781),(532,175930249445405),(534,9372080965826292457557),(535,13134550210374361653293),(536,1071984270166769830),(538,1612349146651205673),(539,8449455563653923258420),(546,544996034964144169),(555,77380587498732847335899188),(561,1032478566607428176024844279885),(566,17046683732),(567,1139542110049198132),(568,208915598762037),(575,69825901404201),(576,1878069770868924493),(583,108210888628098510292271182),(592,9408623198495906701364),(593,1751958533056086060),(596,846777895552704564),(601,14499618272979467206722),(605,1112492474402766900),(617,37480722248663321169739820),(620,68727597342756),(654,4686026997956512374822),(657,1139511871331786804),(658,945856316234855744563084771390),(669,5192928282917045557585681981571124),(670,1044961022799028276),(679,1153061708313116862),(680,14942340130748496445506),(684,77380587498725151291490356),(686,116556286443604),(689,26105888772),(691,3514649),(693,153935184723973),(694,3547421),(696,7748194943147759593633509854953534),(697,53332488470545),(700,32040076422541273222185026),(701,3547445),(702,38085074455495893286748226),(703,297259566712823812),(705,3318025),(706,1387141674136117293),(707,3318029),(711,3449113),(714,3547417),(716,3416349),(718,314474553374957068163551658050),(719,3252519),(723,55528894308381),(725,8560253137630484283492),(727,1657384043480358929),(730,3547433),(731,3318085),(732,3318087),(733,7674638264415596716168),(734,3318111),(735,1819512527466643500),(736,1842030525603495980),(738,842263300809064500),(742,3911007013090755969028),(743,70126147029240944149037108),(744,4686022494356885004329),(746,3547447),(747,119860794851473),(748,1842126184927215624),(749,208915598770235),(751,981902929958592674),(752,21104030009140724628202379155176013868),(758,3547457),(760,202318260559913),(762,572025879065829446),(763,169333179719700),(765,17047691390),(766,1711437685778587740),(768,13826097243),(771,80274080735366),(772,37782916796577930048872468),(773,38085074464505842125905986),(776,8449455560357066211380),(778,68725986992181),(780,1842030525804879918),(783,311992930013231858695421919298),(788,2892073),(789,14906410421716085211177),(791,66527433293872),(795,2576140874392338474293129025896501),(796,169328750534676),(798,3383655),(799,1616862093603823717),(801,436900847075950640),(803,4686036011203349512284),(804,3285357),(805,1643868844672458756),(807,8120664112),(808,13208413748962578186278),(814,3481969),(815,1117012568181407864),(818,1860053722890649650),(819,767592950577869098311467655221),(820,66527433310268),(824,8120680496),(828,127008962699430),(829,66527433310225),(831,9150553403207352852573),(834,1720545490481061935),(837,186931204554819),(848,15436882022),(849,1026937271394050132),(861,68727597342768),(863,21475876881),(865,307042076661112988414421516332),(872,1387137825308483604),(878,563016480653590596),(880,1612345848116297775),(882,4685909895568496910398),(883,270245118056202276),(884,7140101458947501095692049687527465),(894,1116968032187777040),(896,10921017483819036778504),(897,544991083806138388),(900,123314344747336099095494722),(916,222655534047253),(928,210015244501051),(930,6493974569610130817105),(932,1819630178432000029),(933,175930249560117),(936,208915598639163),(937,175930383761456),(939,108211847831768195333365839),(940,8523817001),(944,8560329703775375245478),(967,9298203974172413624516),(983,77380587498732848208527522),(994,153937332281349),(995,38386973864503724162400276),(997,3416421),(1000,169330495422517),(1001,3383607),(1003,3416445),(1006,170432825810982),(1007,1720444884832018494),(1008,1148557009912430812),(1009,3383679),(1012,20669964317),(1016,1396185711593791535),(1019,1148557009912299708),(1020,4686035998008270356542),(1021,4685968444013859700798),(1023,13577348634285194215472),(1024,968365188880334983),(1025,3416405),(1028,3514721),(1029,2892097),(1030,53332622688273),(1031,97318457409577),(1033,222108462866476),(1037,932333093527847048),(1042,169330495365156),(1043,1139548159443697773),(1044,7464798320405253933122178593194032),(1050,262470492037476332793191841836),(1052,968383332164452484),(1053,3088693),(1055,66524010545172),(1058,3416373),(1060,2924885),(1061,3579082728199984545812),(1062,1108007568553951367),(1063,3514709),(1064,1148557009912398008),(1067,1117015317564457080),(1069,1108012516826079442),(1070,16644743288),(1071,69827109388336),(1072,1711437685778513980),(1074,9335052421375286984858),(1077,4686036011203483729982),(1080,4686036011203080994878),(1081,454896551270359060),(1084,21475328041),(1087,170432825540646),(1090,170431214927919),(1094,1711498158918287452),(1097,138554371571901),(1099,169328817643556),(1100,32040223973969267557703684),(1101,139102919516317),(1102,11363649242107861958661),(1103,1139538264443338957),(1104,21475876912),(1105,9335097462319832735908),(1109,572017632124321840),(1112,1711437685778645084),(1113,170432825565222),(1116,436900847075967036),(1117,1071978770998018193),(1118,1148555905367113890),(1120,116558702747783),(1123,1783483730447679532),(1125,262474420603587145679918915588),(1126,16711860308),(1127,9445881522749001416894),(1129,15053020599039849799746),(1130,193520556818449),(1131,1711436586065633372),(1134,1531279404817883141),(1135,4706086072895540145821421006397460),(1137,13577299091390624178253),(1138,26642759684),(1139,21476286526),(1140,1148539963320828061),(1142,153934379589637),(1144,8120664105),(1145,16644513833),(1148,14610298737421724516418),(1153,3984965147614998298672),(1161,9335097462319832473764),(1162,4685896367176086364180),(1164,1400670067352027156),(1166,3911007014740493189124),(1167,15975348776831556067336),(1168,1585320401457291293),(1169,1148553160883396798),(1172,7674638256169058181253),(1174,136353871233108),(1176,9408965508355497582782),(1177,1261054080252944392),(1179,193520556802125),(1180,572010485097603134),(1182,13577290084190966644815),(1183,1531305792627163204),(1184,136354743525417),(1185,1531277205727518788),(1186,1585336894333083733),(1188,170428396429350),(1193,1585335794821406800),(1197,1711543788650594349),(1200,153937332477957),(1201,544992736026787920),(1206,1135029716073300092),(1210,66527432966152),(1216,9408884439712303276198),(1218,12544240880419606790149),(1221,1153060607593439420),(1223,563016480854622267),(1230,9335169515514481582200),(1231,1139540462862303419),(1233,122408425186410819356295234),(1234,119688342092277903713206338),(1235,4685909895568832315421),(1236,1576329145188327502),(1237,1004420928631717972),(1238,1035913683047981077),(1240,32038969451243321323520021),(1241,486445940870971409),(1242,1720444883556876350),(1243,1585335794821480533),(1244,1585320400853245969),(1245,1585335794821480477),(1246,131407143362720),(1250,783720904035377307),(1251,1044942874816946247),(1255,9335178527112722612397),(1257,1720444885033402462),(1264,572025880273862718),(1265,1531276106215890964),(1272,169328817643540),(1275,1531277205324726301),(1276,9371648620262064889941),(1277,6493907013966452818001),(1278,13577299091387939422253),(1281,1071984270166999255),(1282,1914090322020401200),(1284,1153061708313141438),(1286,4685909890619889123357),(1287,382840057213919282),(1288,153934379515921),(1290,1062977070777933988),(1293,210015244730478),(1294,140203236384913),(1296,1819630178432155689),(1298,991279),(1301,116558701961237),(1302,911230263721344437424438910993),(1309,307041168527758110209454940188),(1310,224855832674325),(1312,1657385142991847469),(1315,11879260222),(1321,767554864691482106759353827332),(1323,210015244632123),(1324,732893450322907290215616159782),(1325,21475876905),(1327,193520556818511),(1329,762659319474213650280250245124),(1330,572024231006421096),(1331,1116978477548609557),(1332,1008892084881104917),(1335,4058752123909970722864),(1338,77380587539282836839481501),(1340,3023169),(1343,32040113293508673926610965),(1345,222122824515613),(1347,1112516666678870180),(1351,193520556802065),(1353,21475344401),(1354,932341890627543176),(1362,1026943868463816800),(1368,1819630178432172085),(1369,1139536613564719249),(1370,1819630179841818677),(1371,127008962682917),(1373,61151627840759841105760759754349355092),(1374,1819512527667970077),(1376,175926021578769),(1379,1441321209106374676),(1381,1396185707030372393),(1384,7674566190327542120583),(1385,222122824515644),(1386,71950226139749677850309261346683961360),(1388,175924880678941),(1391,1819630178432040989),(1392,123323420585954960468361245),(1393,96717976684280812919078941),(1396,13134568226422339477509),(1405,1720444883154100286),(1406,194069977014277),(1407,9335169523762027266236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752569 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e405c8a1d1575 0xadc3f489ab0d8a 0x15ec404865d043e 0x140433b86750ce6) (w 0x1da400980050a72 0x1ac35187750a26 0x5c352406b806a 0x88432780ff039a)) (q (w 0x19dc08385ed043e 0x1ac12484fd09b2 0x1d9c01a801309ee 0xd43b3836d006a) (w 0xfcc0c080d4802f 0x12f40e6874480d7 0xbfc3004097897e 0xcac19682cf0afa))) (q (q (w 0x2e61c8896307d6 0xfa4469838300ad 0x17042488ae1097a 0x7641328267013a) (w 0x15e512864f0cd2 0xb3c1bd8301000d 0x26a205fc32b11a6 0x2fc1f784bd062e)) (q (w 0x92c12085c115c2 0x2e457f847500ae 0xe8c56f85870b7a 0x14c1ec806b0d8a) (w 0x1a9413c8a1d008e 0x202432e8a2d1356 0x19dc33a86730bda 0x23c35184fd144a)))) (q (q (q (w 0x13dc289821f056e 0x1dbc00980050a72 0xd43b480170e7e 0x176c0b084bc80af) (w 0x124423b88e3062a 0x304071876b0d46 0x62c08e821f056e 0x197413c84250942)) (q (w 0x19b433989ab0fae 0x1dd427e8a250466 0x14e427b80570ac2 0x1cfc3b78013000a) (w 0x1d9c01a8769002e 0x78c0e54013806a 0x129c09f827700de 0x1d9c1b68012802f))) (q (q (w 0x1b441924013806a 0x26417c896111ca 0x19dc2bd859500ca 0x19cc32e85f109fa) (w 0x2bfa01ac01309fa 0x114444f405788ea 0x296425f406b87f2 0xe2c12840b98266)) (q (w 0x124425f8197046e 0xa0413282271262 0x2fe0ee8879084e 0x17b405f83fb005d) (w 0x2024339865d0cee 0x4c22685010cea 0x26b205fc513006a 0x250c4f1840302a6))))) (q (q (q (q (w 0x6840d5883509a6 0x12fc23a853503ea 0x90413289310922 0x2b64140830f047a) (w 0xe8c345896310f2 0x2fc05e839f1242 0x19dc2da85ed03ba 0x19d4404866d1006)) (q (w 0x1404339865d0be2 0x2fe2898013089a 0x6cc2ee8649046d 0xbcc0cb817504a2) (w 0x24c424887ff097e 0x21e41408265044e 0x19dc2f681dd089a 0x19742f8866b0c7a))) (q (q (w 0x4c22685010ce6 0x2fc3c580350a26 0xd54465841e818b 0x12fc23a85350722) (w 0x90413289310922 0x21e456c8281047a 0x1e2c062809311da 0x77427980bf0e8e)) (q (w 0x200c33b85950bda 0x17c4335863d0cda 0x113428086730cba 0x2fe1f085130026) (w 0x1b0c11b864b1285 0x1ffc25f832d032e 0x12444b6854e818b 0xfec2138265018a)))) (q (q (q (w 0xbc317828112c2 0x1e4c3d4875f0ac2 0x200c404865d017e 0x19d433985ed0b2a) (w 0x77428086770cda 0x113401a853909ee 0x20e41b240bf8026 0x1c035802e818b)) (q (w 0xfac345857d06f6 0x12fc23a85350722 0x2741968491094a 0xa0411e82651052) (w 0x2fc29c8879084e 0x200c33b85ed03ba 0x19cc32e85f10cda 0x113428086751012))) (q (q (w 0xf8428980350026 0xd5419e885a81b3 0x14d41c8814d14d2 0x124425284bf08ea) (w 0x200c28984f3013a 0x8f4339865d0cda 0x774140826510f2 0x113428086770bda)) (q (w 0x36405f801307c2 0x6640c588bc813b 0x89c4b6827902ea 0xa043178a2504ca) (w 0x3e4002853903ba 0x1ec43c98035017e 0x140433b85ed0ebe 0x276009844d013a)))))) (q (q (q (q (q (w 0x153428388d70041 0xa041f582650786 0x19dc2f681dd09e6 0x19b43eb86751012) (w 0x861ce844d0a02 0x8205fc0e7023d 0x27428f84f70ac2 0x90c05f40218026)) (q (w 0x113443c8a25049a 0x1f5c40186770bda 0x774339865d0cda 0x31600280c4817f) (w 0x21e4140824d0015 0x16544b085ed03ba 0x36622684f90cee 0x4c3c68747013a))) (q (q (w 0x96430840218042 0x38e1f98436813b 0xd22010c36d0041 0x312027c12b009e) (w 0x6c05f40e789ce 0x16d40a981dd0e02 0x2fe22684f90cee 0x18bc51289491475)) (q (w 0x7740a980bf01f2 0x1de43bf8743006a 0x19dc2da85d50042 0x4c09b844d09f2) (w 0xa8205fc0210efa 0x9040d781590172 0x23c433889430b6e 0xe8c0a58ad90e92)))) (q (q (q (w 0x1d0c09a86c707e2 0x16d42f687790efe 0x202433688030cee 0x13e4339865d0cea) (w 0x260205cc1dd089a 0x128422882bb0286 0x89c07181750316 0x23cc51280d9047a)) (q (w 0x2f4017862f0502 0x1427b81dd0172 0x1de43bf8743006a 0x13e433b85ed0042) (w 0x2fc20c8013089a 0xbcc0ca84d2806b 0x130c25f843502a6 0x282427884910efa))) (q (q (w 0x994133826b119e 0x155c00981dd089a 0x77414083d50f0a 0x18f432e80d90026) (w 0x19ac33985ed0b6a 0x1dfc01a84fb0cee 0x84009844d0e86 0xd61d089368043)) (q (w 0x124425f81970b99 0x9ac48f85530082 0xa044d5826504ce 0x19dc33985ed0cba) (w 0x1dd4289862f0a02 0x113439f876f0a72 0x4c01081dd09e6 0x2e61b188788083))))) (q (q (q (q (w 0x153407184df1099 0x1aec11e8265005e 0x2e4479862f0ce2 0x158433b85ed1356) (w 0x774020851f01fa 0x13cc226853909ee 0x4e01087690026 0x158c05385a102a9)) (q (w 0xdb400940198032 0xf6c059802a8027 0x8400987668057 0x8603281848027) (w 0x1060f588850609 0x152053c3690025 0x202412789bb074a 0x8fc02040558cea))) (q (q (w 0x1dda020c2c713e2 0x119c50d40b393f2 0x247403b40b988d6 0x1de2ea8acb04da) (w 0x1b9205ec1ed0391 0x29e419040bf878e 0xcb40d140d99526 0x245431b87fb1156)) (q (w 0x2b1c40940ef817a 0x3ce2f6857b0042 0x47e2f680211561 0x16c02e8275015d) (w 0x239c041405b800a 0x3b419c805f0bda 0xfb437e86b30c62 0x2c403f40af901a)))) (q (q (q (w 0x17c03480d70106 0x1bf435980ed0672 0x197c057831701b2 0x17e002830b065a) (w 0x2394422880301a5 0x20d4558827d0bca 0x1c242a888f90346 0x26405e839b0726)) (q (w 0x1fe0f58a0f048a 0x8f403f889b00bd 0x1eb40f58391141e 0x2a406988e480bf) (w 0x19642ca857b1006 0x9ec46384c30cc6 0x99c1358099048a 0x6c0da84d2815f))) (q (q (w 0x290425e80a9003a 0x172c32e8567030a 0x2bc3e882d10b92 0x99c135809903d6) (w 0x154430c82d0815f 0x2bc19688d30163 0x9ac1f089310922 0x1eb4289805f04ca)) (q (w 0x147c04c83710f76 0x7ac032839b0726 0x1fc1e380ee80bf 0x9b404c839b0726) (w 0x1abc02982f0815f 0xb0c05c80d90d2e 0x19413680af08ce 0x3643d680ae81b3))))))) (q (q (q (q (q (q (w 0xa4a02fc05f00ca 0xd7432f40d98132 0x1fc507830b047a 0xe4421d879d1136) (w 0x1d6c3d6805f07ce 0x5408040ef83d6 0x2d40a088e506ca 0xf8444d82790cbe)) (q (w 0x2f41858245118e 0xadc04c807f141e 0xe440f580ef0f4e 0x1eb402f843907ce) (w 0x2d600284f30eb6 0xe6c1c980b10e11 0x41c37340b183d6 0x2bfc20b81e1047a))) (q (q (w 0x2acc24282a30d66 0xcf44c240bd8f3a 0x172c4278365030a 0x2640f587d105a2) (w 0x15ec44e88e4824f 0x1302099c09903d6 0x231c099866300ae 0x95c093824504f6)) (q (w 0x10ec3d382b704f2 0xc2c196865f017a 0x24c404c84910162 0x7ac13383e11136) (w 0x1eb421c83e70722 0x99428984f30eb6 0x15e02f80b5000a 0x1004196849d0981)))) (q (q (q (w 0x19743ce882500fe 0x17942f4808f108a 0x9ac07782810f4e 0x74c3ad87ad00be) (w 0x2fa02bc00500ae 0xe4c30c883511a6 0x8fc122826d0736 0x17a41f48a0480bf)) (q (w 0x74c24d82811156 0x8f429b847500be 0x1eb41c8826d01b2 0x15c3dd855f0eb6) (w 0xdc4496837107ce 0x1b4c1cf892c80af 0x122c0fc405f80ae 0x1fdc2aa817b010e))) (q (q (w 0x13bc00687e10022 0x1b3c0574011800a 0x44059839f0d82 0x28ac08840878722) (w 0x4405980870d8a 0xdac02f80570722 0x19fc3dc401180be 0xb42008c3710022)) (q (w 0x15e04c81eb030a 0xe741b8885d0ee5 0x1eb405787ba80bf 0x21e1b487730eb6) (w 0x7dc1e7408f87c2 0xec4003834510ca 0x13d41fc845100d6 0x35c24589c4815f))))) (q (q (q (q (w 0x3b450e84230cbe 0x1acc57f889b04f2 0x43c4398043047a 0x2641f380af0f3a) (w 0x1b4c04380050f4e 0x1ee41b48773073e 0x23c008839100be 0x157c2a280ae8087)) (q (w 0x3d433c81c514ea 0x1b4c1f380431282 0xda43b987a7073e 0xe44008805f0f72) (w 0x5bc4094043800a 0xe4c2a880b100fe 0x29ba03fc0990736 0x77403f832d092a))) (q (q (w 0xda402187730886 0x1fe3d6875b0022 0xc4c1f882ed0cad 0x144c03f83c30afa) (w 0x77422181090f76 0x17c3dc875b0f5a 0x1dcc1cd83930022 0x461b8804306d2)) (q (w 0x392021c6a10f15 0xdb43c8405f84be 0x1e2008c3710022 0x124c08a407983c6) (w 0x21e216877680ff 0x5e2047c49b0bc1 0xd1c1b240af8dc2 0x16340fd856a8163)))) (q (q (q (w 0x244123814900ae 0x1d6c3d68011125a 0x199c19e89188167 0x13d415b821f06ca) (w 0xc43e387a70786 0x1d6c3d6801104da 0x2bf407940318132 0x2642b98a8f0c62)) (q (w 0x1a41708188816b 0xfbc02d88e90656 0x1407683e115fa 0x278c08f8616817b) (w 0xfac1f7832d0afa 0x18c206bc099084e 0x173206bc0d7023e 0x15c133826b048a))) (q (q (w 0x1eec3ad80bd01ae 0x443d680b50d66 0x1dcc01880b50dfa 0x4405986d306d2) (w 0xfaa018c7910f5a 0x18c455a84271346 0x15e2b385950bd6 0xfac1f7833f0c3d)) (q (w 0x200c3188355084e 0xfaa059c58d0b2a 0x189c4b0842701be 0x2d604c81490b1a) (w 0x2f612385a705ed 0x20402e81c7101d 0xcdc194881b01d2 0x197c42b85df00e2)))))) (q (q (q (q (q (w 0xb2a06bc00501da 0x14dc3ce894108ea 0x35a06cc3bf1566 0xf406c80d79136) (w 0x15c05a80a9047a 0x1d6c3d687bb0abe 0xe435986150f72 0x1e4405e86d30132)) (q (w 0x95c41340578022 0x1e744a081bd0596 0xce4559808300f6 0xf402d80d7077e) (w 0xf8407680b30152 0xe4359875b0f5a 0x4405e86d30132 0xc402b85130a72))) (q (q (w 0xda43b986150f72 0xb4a008c0050f22 0x140c4403180a2 0x16e002825680af) (w 0x1eba03dc00507b1 0x142ef40b5800a 0x35e00284a0817b 0x156206cc0050769)) (q (w 0x1406a40df800a 0x396002827481ab 0x20e2074c0050381 0x1401540ef800a) (w 0xdc41b68010800b 0xea015c7830023 0xef406a403b856a 0x9e013878481e7)))) (q (q (q (w 0x16e0f1805b0169 0x2d600880270055 0x752084c3750055 0x4605a81090022) (w 0x4600883770055 0x15a00ac01505bd 0x1942e6402b80de 0x228434280e0816b)) (q (w 0x17542f688b30172 0x13f433587e30cee 0x23942cb41098022 0x9c411683c5015a) (w 0x7c03285110e82 0x15ec0ff8091112e 0x63c4fe401f83d6 0x119c50d87b48123))) (q (q (w 0x13400840ad88d6 0x1eac053877c809b 0x1ef40538784821f 0x119423484068223) (w 0x47e1008076822b 0x49e3bc80a70f29 0x1ed2099c1eb14a5 0x1d4a09ac77f014e)) (q (w 0x86a0a1c2450b0a 0x22ca0a4c01102c6 0x15ec2ea863901c2 0x52e00885010cee) (w 0x52c04a826d0291 0x15ec31c83028293 0x52e00885010cee 0xef4353801701a9))))) (q (q (q (q (w 0x29c28986c7145a 0x23404c846d0026 0x197433a88090296 0x19dc2bd87e90ce6) (w 0x1de206ac0110a02 0x11b400980a701b2 0x43c06a814b0132 0x29c3bd40d58022)) (q (w 0x35408840d98f42 0x4206ac0110292 0x4d206ac0d5144a 0x354235846714ca) (w 0xe1c52f40d58022 0x1db44a284270aa2 0x19dc2f68ab506d2 0x4427e86751012))) (q (q (w 0x7a021c0650086 0x1f8c33b8109047e 0x7e00884fd0cd6 0x199c09883c30a49) (w 0x19dc2ea826d1166 0xa02084c66b0fc6 0x298c0f085a1063a 0x160c069804502ae)) (q (w 0x16542f68ab50152 0xbe404c866d1006 0x4427e86770af6 0x13f415b8108808b) (w 0x35402184390022 0x19ac3f180ad00ca 0x10e00880a709fa 0x2a41358ac10afd)))) (q (q (q (w 0xb1c04c82f9016a 0x17b42ca857b0eee 0x19427e867706d2 0x10c00880a7026a) (w 0x1dfc1fd80448087 0x441b98767051a 0x19406a801f0ef2 0x1ac08c401f8086)) (q (w 0xd0c22380d907f2 0x1dfc21c804d0d8e 0x7c00887870026 0x354021877d0f0a) (w 0x64c4f8401f80ca 0x1db2021c011107e 0x10a022c09906d2 0x4402284fd1076))) (q (q (w 0x264084846c80d7 0x13f433b857b0086 0xadc10f8011014e 0x16aa035c01f00d6) (w 0x9140fe8897020e 0x15ec02180990ece 0x87c00f84fd0cee 0x440f5806b0efa)) (q (w 0x19dc0868076803f 0x43c02284fd107e 0x10e03280110f46 0x1940f5857b023d) (w 0x10e42288114808b 0x19b408480450f96 0x4427e82b70cee 0x542035c01f0086)))))))) (q (q (q (q (q (q (q (w 0x3d422880ed137a 0x284406c86b707f2 0xda43bb80990e06 0x19dc2ca804d0dae) (w 0xadc035813509fa 0x29c00f804309ea 0x175a021c0650022 0x2adc3bd404d8672)) (q (w 0x1ae0088703107e 0x10c3bf8045003d 0x11600884fd0cee 0x254512891d11e1) (w 0x4c3bf874300d6 0x7c02280110f0e 0x4ca00fc0430efa 0x9b40a1827f047e))) (q (q (w 0x11b2021c0650172 0x10c09a80410132 0x17542f682c700ca 0x1f8c33b857b0b2a) (w 0x4405384fd0cd6 0x8fc4d84043803e 0x7ac4428065048a 0x63413389b0808b)) (q (w 0x114327827f112e 0x15ec2ca85ed0082 0x17540f5888500ca 0x10600884fd0cee) (w 0x134022c1e30b75 0x14c1a180ed01e6 0x1063bf804080d7 0x10203bc0130f0d)))) (q (q (q (w 0x1b200fc01f0086 0x10649482df0092 0x1f5c23880650445 0x4400f84fd0cda) (w 0x1b5c05386c68087 0x1d2c163800a80db 0x19dc0c685ed0b2a 0x4426c84fd0c9e)) (q (w 0x19409a801f0492 0x1dda005c0110086 0x82450a40438026 0x2b61728778812b) (w 0x2641b683730ecd 0x26417587788133 0x15ec2fb400b8016 0x7c00884fd0cee))) (q (q (w 0x134020400b8016 0xe9c1cc85708023 0x1061b48784803f 0x4bc115818702e9) (w 0x266005826d081e 0x8ac140817f0362 0x19dc2ea85ed04da 0x19ac3f180b90c7a)) (q (w 0x271c25e40b58a02 0x14c01b84910836 0x1e1c2d786a701ca 0x1974335863d016a) (w 0x1de422085010ce6 0x121426e83f506e6 0x16ac18f8475090e 0xa9c1048095150e))))) (q (q (q (q (w 0x1041b4811307f6 0x23b42e640378016 0x1b1c113824b04d6 0x7741af88f10502) (w 0x17b43a184f711e6 0x113428086770b2a 0x10401b877f0016 0xdac01bc85d06d2)) (q (w 0x2d627a82bc8083 0xde0208027006d 0x1042020c5c500ad 0x124c2e840d387fe) (w 0x11d43bf859c81ab 0xdc249809506d2 0x3ce005811300ca 0x3cc1b482090b55))) (q (q (w 0x3ce005811307f6 0x10e422083690b55 0x2c08983fb01e6 0x14c03c80d681e7) (w 0x1a9c05180ed013a 0x197402a85af00da 0x2541a084750ce6 0xda43c380370a3e)) (q (w 0x44c104831f09ca 0xda42d584410016 0xfec07981270412 0x2c27e811300ca) (w 0x8ac136815e80f3 0x21741b98078812b 0x129c228828480f3 0x4a40a980d7021e)))) (q (q (q (w 0x27c25d810708da 0x8f405180e30426 0xd34450862f00da 0x17b421485b5089a) (w 0xdc0ee80fd0cee 0xdcc09340378016 0x1e44798036813b 0x224c208403790ba)) (q (w 0xde1ba803680f3 0x2c43080231161 0x27e4cf80568047 0x147206ac44301a9) (w 0x124c06a81370886 0x66c0cf80d281e7 0x34e00581130112 0x31207ec7d70205))) (q (q (w 0x1214050800707be 0x2bfc4c5845709aa 0x109444d825d0766 0x4fc06f41038016) (w 0x1db41fc86791226 0x1b1420784390882 0x1dbc1f3855f0206 0x4c3bb811b0eea)) (q (w 0x37e0058113006e 0x2a5403381bf0081 0x2f402688bb00e2 0x5341df805f01da) (w 0x2c02981131136 0x4b4220876c8083 0x10436281f5081e 0x15cc10b86a50786)))))) (q (q (q (q (q (w 0x1dbc1f380df0722 0x1ddc08d877504da 0x1ddc3ac80370026 0x17e01b80130ece) (w 0x26942cf84930275 0x5d43a08a571292 0x2c0c7839d0736 0xf1c53f819080cf)) (q (w 0x1fc4033821707de 0x22844a2827f01f2 0x17542f6826d0172 0x19b440186770b2a) (w 0x19d4404866b0fc6 0x40c043406789fa 0xf9c2af80370722 0x15c0f1801080e3))) (q (q (w 0x1a4076837b0b8a 0x1adc2be808d01a2 0x2a3c195832d0322 0x109403883eb07de) (w 0x1ed407c842700da 0x4c08980670f0e 0x19b440186770b2a 0x17c27e86751012)) (q (w 0xaba038c00b006e 0x6a40c9831102a6 0x77433888130122 0x288452d8a25089a) (w 0x25842f880210ca6 0x16542da865d00e2 0x13f433b86730bda 0x1d202fc06500be)))) (q (q (q (w 0x2c40187d7111a 0x84c1ff80fa80e3 0x32410640758016 0x256c315408780e6) (w 0x17b43eb80210ea2 0x246318862715fa 0xe441ce81030f71 0x1e0c1f385390abe)) (q (w 0x102064c0370ee6 0x44c0818ab310ae 0x51406240df8016 0x109426b84e509c6) (w 0x109c0d140fb8016 0x179431388a1020f 0x8f412183c700e2 0x1ee428483890ff2))) (q (q (w 0x3242b986b301be 0x157c10481130f5a 0x24e43c183e70a72 0x2c01b877304da) (w 0x27dc0e18ae280e3 0x15fc57e801d084e 0x2b8a064c39f0152 0x16542f58631084e)) (q (w 0x2fa064c0c90ace 0xe7c2b980c9065a 0x24e403886d314ce 0x1eb401b877304da) (w 0x1c255893080e3 0x144c44d80e501ae 0x12140bd80bf8016 0x144c12e8535139e))))) (q (q (q (q (w 0xe441ce87b90f06 0x1c43dd80370ee6 0x48405f40df8016 0x9741f080fb1146) (w 0x2c08987b90f06 0x212c3058608817f 0x237c14b84750a16 0xd9207dc4130822)) (q (w 0x3ec26e84e30472 0x13cc1f084250182 0x1e0c00582090226 0xf9c05f851f0ac2) (w 0x8243d680370ee6 0x30606f80710f76 0x84205fc209017d 0x139c27182fd00f2))) (q (q (w 0x109406280d101de 0x82408984f307c2 0x147c3c1800b0062 0x1eec060808d017e) (w 0xc602f806500e2 0x13a203cc00b0709 0x2fe005853d0202 0x7140df82c900b1)) (q (w 0x2f407289230342 0xd9424384850562 0x1e405f84e30566 0xfc28982090226) (w 0x1e0c1f084f30f72 0x1cc075403f8016 0x1ec12a80bb01ca 0xc05580c504b6)))) (q (q (q (w 0x13cc1f0803f0012 0xdc08987b90f06 0x299c1cf82610016 0x1c43dd80310da6) (w 0x1eb401b877300ca 0x2bec374403180be 0x17ac3f1858f1012 0x228449c85e30bce)) (q (w 0x1dcc03281dd04da 0xc402f87ad006e 0xa8c42b80c4807f 0x1c600584130a7a) (w 0x139c072808701ad 0xf841a980c50252 0x23cc29180e30006 0x1ee43c1825d09e6))) (q (q (w 0x17c01f87bb0062 0x6fc29d40038016 0x22c191805d01ae 0xcac35983fd01da) (w 0x254c54780e30952 0xf9c04888f30ac2 0xfc3dd80310f5a 0x1dcc001839d0a3e)) (q (w 0x1e6005805f006e 0x179419680fd0af9 0x21e44a984270c86 0x1e411e81dd0122) (w 0x19401f8003073a 0xc43d680370ee6 0xe8c44c400380be 0x202457d89f712c2))))))) (q (q (q (q (q (q (w 0x17ac3f188030b1e 0x24e42f185e50bce 0xfe0ee826d1142 0x1bc48181bf13f5) (w 0x39402b84751262 0xb421c8405082a 0x31403882a90052 0x82c27381f303e2)) (q (w 0x1ee4289821307fe 0x2c3c183e109e6 0x83400480e68053 0x3aa004c00b086e) (w 0x294042823b0056 0x4ac0728009040e 0x1b4c1cf80290252 0xf8427987b90a26))) (q (q (w 0x2c01b87730f06 0x3ac2cc80c28013 0x21e4072806f0bca 0x2411e825b00f6) (w 0x77401f87bb07c2 0x1acc3d683fb11e6 0x299c369839f0072 0x1e0c3dc80310006)) (q (w 0x2c02f80370ee6 0xa61cf82608013 0x299c03287ad0012 0xdc3b980030da6) (w 0x94c066400380be 0x8f403a40098016 0x173a015c5090712 0x44c02582cd07e6)))) (q (q (q (w 0x67c131402d8016 0x173c0f88411059a 0x44c1078213081a 0x18a40ef40318016) (w 0x2c0274039951e 0x12e01b8766807f 0x17e001804f86e2 0xae013839d0055)) (q (w 0x34c09c81b900ad 0x44c004802d0112 0x8f403140098016 0x2a40f9858d0416) (w 0x23040a3803d01a2 0x1e140048031011a 0x17c015878710a2 0x3401b8113043a))) (q (q (w 0x2c001837108b6 0xae02486068013 0xad445d81bf01ad 0x22c568800700ba) (w 0x2c076800f0056 0xfcc01f82de8057 0x3b400780110056 0x24c014400f8016)) (q (w 0x15f41bd800f0d8e 0x109c195832d0786 0x1a9c0488953136e 0x9c1ce80390efe) (w 0x110c079804f0f0e 0xc1b88009026e 0x341b8877d00ca 0x2c10640038006))))) (q (q (q (q (w 0x3e00582108013 0x28a014c00b0425 0x2c0f9402b8016 0xc60058116805b) (w 0x97201cc00b03e1 0x2c1d9403d8016 0x126005807a807f 0x5d2027c00b0849)) (q (w 0x2c237405d8016 0xbe005802e80bf 0xa52031c00b01ad 0x2c1f940718016) (w 0x1e600580a080eb 0x59a03dc00b01d1 0x2c10e40858016 0x22e0058112810f))) (q (q (w 0x48a048c00b0249 0x2c08e40a18016 0x296005817c8147 0x1200cc00b0031) (w 0x36c1aa40058016 0x119c00f80228017 0x278440187d70fc6 0x46c27e866d0cd6)) (q (w 0x9b40018065006e 0x8e0bb8578803f 0x40c55981650081 0xd5a020c08b0006) (w 0x7409880ab8fba 0x2a40e6857f00b2 0x14c0208a691142 0x165440186bf0d52)))) (q (q (q (w 0x19dc33685ed0baa 0x19427b84fd0abe 0x22c01b87690a72 0x1e42020c0030412) (w 0xc02080bb86e2 0x1e2a05ec7590083 0x2f43c8800d01e6 0xc3c980410006)) (q (w 0x133400585788083 0x111420e89e30626 0x18f422684930522 0x102005c1370032) (w 0x2ec104808b003e 0x53c01140198006 0xb74185878f13a6 0x3d409684510922))) (q (q (w 0x1f8c284851f0a72 0x200c005878b07f2 0x19ac33b85b50cda 0x64226804109fa) (w 0x19401b87690f1a 0x1e2a005c00307f6 0x2c3c8800d01aa 0xc02085090032)) (q (w 0xdb4005c0030ef2 0x451e829a8033 0x15e41e4861b0c46 0x1324287841b0626) (w 0x200c29f89b5098e 0x19ac3f1863d0cda 0x3a011c4930a02 0x17c09f80570072)))))) (q (q (q (q (q (w 0x22c52380588083 0x1a9c029820904da 0x13f433b85ed0d7e 0xa5c49f800e80b3) (w 0xfe409f80850092 0x132c26887df0efa 0x164098887f03d2 0x1e142ea88030fc6)) (q (w 0x7c33b866d0cd6 0x12c136820909fa 0x1e0a00fc08b0032 0x643c1404b804e) (w 0x2e0058377003e 0x5b43c1401f8eb2 0x12c28480d500b3 0x2e00c801f0016))) (q (q (w 0x1e4200cc0430ee5 0x10e1b6801f824e 0x1e0a02fc00b0006 0xdc02f808580ee) (w 0xdc43bc400b8016 0xddc0058003006f 0x6441f740038016 0x2e2c5860d0c4a)) (q (w 0x12a02fc079001d 0x25404c404b80ee 0x1f8c017817f144a 0x1de33b866b0bda) (w 0x1dcc35184fb04da 0x22e00183690ede 0x9b4223807709f5 0x22c3c1877b0efe)))) (q (q (q (w 0xda43bc40778006 0x1de03b80ac8117 0x78c0ad851700ad 0x4404ac003039e) (w 0x226c01e80ed009e 0x2b61cd84628133 0x194033c02f00cd 0x226c00840bb8006)) (q (w 0x2aa008c04f01da 0x9040c280e1053a 0x1e243648a691506 0x2ae001826d04fe) (w 0x17f44f0898f011d 0x73405580110f26 0x175451288a102fe 0x1e2433687d71006))) (q (q (w 0x1afc354826d154a 0xc27e86770bda 0x19dc2f6806514b6 0x2a94136802309fa) (w 0x19ac3f180b90176 0xc032807709fa 0x23e04a80108047 0xf4136880d0d66)) (q (w 0x314050805e812b 0x138404a83c3009e 0xf44c5803f09aa 0xfe1c8839d0f72) (w 0x1fe411e808f0f71 0x41c140405f9172 0x1a1c12185ed1012 0x9b42fe83890d12))))) (q (q (q (q (w 0x23c04c87b8811f 0x15cc359805f078e 0x1eb4032855f007e 0x14e43c889390f3a) (w 0x26e201fc00304da 0x2af441a818515fa 0x283202fc39f0482 0x23e13689a70406)) (q (w 0x26a02fc24b00bd 0x17942f588031012 0x1a1402f80c8812b 0x1f8c04780950502) (w 0x269c1e3800b0fa6 0xfc3698a67073e 0x1e44136802f1272 0x1dc01187ad0f3a))) (q (q (w 0x19a005c00300ca 0x1e0c03b87790e86 0x2332005c0030016 0x1d0c27b805901ee) (w 0xc3bd877f004e 0x2c01b800b06e2 0x8e024809e8017 0x2a01bc1e302d5)) (q (w 0x184003403f86da 0x1bc29a80230a2a 0x20c04083ad0846 0xa0411e81cd152a) (w 0x19dc2f6833b0cd2 0x19ec35380f109f6 0xfc3bd844704da 0x1a9c02980030016)))) (q (q (q (w 0x1e143c184470cf6 0x9b401f877b004e 0x2944ba400b8006 0xbec2d080310036) (w 0x93441a87cb0946 0x126c24c866d0486 0x191c27d823106fa 0x1e0c223887110d6)) (q (w 0x11dc136877f0e86 0xc01f877b0016 0x90c18680ae8047 0x674134807f03b2) (w 0x10ec1fb85f50c7e 0x8c006877d0926 0x1dec005850908ee 0xc136803f0efe))) (q (q (w 0x11fc42f80588017 0x1dec00581dd0892 0x1e72005c003007e 0x8e005800301b2) (w 0x2ba2015c02b00d5 0x258c2478975096a 0xe5c2dc8729030a 0x1b1c1d18ae31506)) (q (w 0x4d433687cb0056 0x18f43ab86770bda 0x28b435383f70cd6 0x19cc32e86751012) (w 0x1e1c289843d09f6 0x19400583690ef2 0x8c005811106e6 0xe4c46e80008057))))))))) (q (q (q (q (q (q (w 0x16c00840018966 0x23541f586b70722 0x12e433840318016 0x26a43328963042a) (w 0xc41e6838106fe 0x123c14486510abe 0x1b400085f90c36 0x7c07c80ad0eae)) (q (w 0x19b440183f700ca 0x19d4404866b0c7a 0x1ed4011843d09f6 0x64025836d0016) (w 0x2c01580130f7a 0x18a015c85d0003 0x44018c06903c6 0xfb401fc6b30656))) (q (q (w 0x13c06887bb11aa 0xfc1f7404b8016 0x12c2be8393151e 0x3443dd87ad084e) (w 0xfe0058783009e 0xa0447284b715d1 0x17e4217848f1026 0x12cc47c8ad30bb2)) (q (w 0x10ec082855105b6 0x7bc02e405b87ee 0x189c3e58625085e 0x1acc0e6801080bf) (w 0x16a030c0ff0506 0x1f2c2ca805f067e 0x19401f86310c4e 0x1b4c03080190f5a)))) (q (q (q (w 0x10ec370836d003e 0x43c187b90056 0x16e005802307ee 0x106c57f83130195) (w 0xc2c24a832d133a 0x7c21d83f700b6 0xf43c1802306da 0x2c00087b90da6)) (q (w 0x78400886b280b7 0x12c01f83f1039a 0x191431e88090cae 0x10ec03286d300b6) (w 0xac1b6801f0032 0x43c187b90046 0x6c08540118016 0x2a4010829d11ba))) (q (q (w 0x24c1cf8a830166 0x10ec3d680650022 0xac1b6801f0032 0x2c00087830046) (w 0x1b4c3ab803e8023 0x17ac04a863d1012 0x10ec00f80110bc6 0x8c1fb806506da)) (q (w 0x43c187b90f5a 0x6005802b0032 0xc54499801d034d 0xd3423b86dd006a) (w 0x165433687d7026a 0x19ac31e87570cee 0x13ec33a880907ee 0x8a2008c00b087a))))) (q (q (q (q (w 0x200c33b85ed073a 0x19ac31e866d0fae 0x6200dc43d09f6 0x4032801b0022) (w 0x212008c00b0046 0x44093837306da 0x99c13f40118016 0x9ac560401b8486)) (q (w 0x200c46e8184803b 0x6c00e85bf073a 0x1f14010402b83ae 0x742df802b0b1a) (w 0xff200dc1d70036 0x2c3dd804f0062 0x33c35986fd009a 0x10ec23b85611366))) (q (q (w 0x1eec28f83e7073a 0x4442e80190f06 0x2c20c80230002 0x2c00887830086) (w 0x442e801904de 0x62000c00b0022 0x46005878706d2 0xbbc01d80730555)) (q (w 0xb7c06881411002 0x7c07c806d009e 0x1e1c3da821f06da 0x2c00087ab0016) (w 0xa9405a80068047 0x280c21980410066 0x1e400784e509ce 0x3e4036803d1136)))) (q (q (q (w 0x87c1b682b7003e 0x2c05084f500a2 0x43d580110046 0x1e1a011c7b50f0e) (w 0x1d82015c00b06d2 0x1b41e1804f016e 0xadc00f80f9136e 0x1eac005821f06da)) (q (w 0x19d440487870002 0x2c01580190f6a 0xb3c0bb857c8033 0x26dc4a9832b061e) (w 0x87c1b682b7003e 0x43d587b500a2 0x120400c800b0f0e 0x8e00580228033))) (q (q (w 0x200c01180190f79 0x13f433a88090cda 0xc00580110f42 0x1a4031401180ca) (w 0x66029804d002e 0x11dc0cb826700b9 0x111c2d7867b01fe 0xd0c00c86a7003a)) (q (w 0x1974053801300da 0x13f433b85ed0ce6 0xc00580d9026a 0x2b8c469893c803b) (w 0x1f406e80908047 0x122c0e6805701ca 0x1340038097097e 0x8c16a837b0306)))))) (q (q (q (q (q (w 0x92c12085c115c2 0x108c23a80490a26 0x2b52003c0030016 0x2b8401183970706) (w 0x193c13381d90b82 0x2bfc23a80070cd2 0x287400b81d10092 0x28b42c386a700a6)) (q (w 0x111c1d18a251506 0x7402a81110a26 0x17b42b688090cba 0x13f433b86750ce6) (w 0x4d400980a707ce 0x2c06c8001021e 0x4c032809d0006 0x3a003c00b0022))) (q (q (w 0x2603a800902ba 0x22007c00710b9 0x280c177843109ca 0xe32004c21f056e) (w 0x53429a80631136 0xf400484a5094e 0x1e9c3dd87b90a26 0x2c00387830002)) (q (w 0x11c03a80048013 0x202c00d40118032 0xe7400886b3151e 0x1e743d680650012) (w 0x15743c187bb0f4e 0x2c00780070002 0x1c3c180430006 0x50400a40098016)))) (q (q (q (w 0xf8405887610042 0x157400f80951506 0xadc1b4836d043e 0x1e9c278879d0f5a) (w 0x1b4c3c187bb0002 0xc00580070012 0x1e1b880268003 0x15c16f813d006d)) (q (w 0xe401680a30142 0x4f40cd80568013 0xa40a381390112 0x3403880390012) (w 0xdd40004009810e 0x134022807a801b 0x79400480050722 0x92002c0ed00a6))) (q (q (w 0x2004c001001a 0x17ec0004007800e 0xdc4000400d8016 0x46001877a801f) (w 0x15fc46e884915d1 0x1404680b30152 0x4032800d0d4e 0x4423b843b1366)) (q (w 0x24003839d001e 0x427b80590016 0x16007877f001e 0x1b1c1748093018d) (w 0x400283710efe 0x1c004839d00ca 0x341028778800b 0x14043837103ca))))) (q (q (w 0xc01780018002 0xc017808a800b 0x7a003c3730002 0x4001800b005e) (w 0x1c005808506da 0x1de2001c3710003 0x2001c003000a 0x306ee)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  intro h11 h12 h16 h27 h28 h32 h44 h56 h58 h59 h64 h79 h91 h100 h108 h120 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u9 := (R u27 (R u12 (R u11 Z515 11) 12) 27)
  have u15 := (R u27 (R u12 (R u11 Z518 11) 12) 27)
  have u3 := (R u27 (R u12 (R u11 Z520 11) 12) 27)
  have u43 := (R u27 (R u12 (R u11 Z522 11) 12) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752569 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R Z1312 u28 28) u58 58),Z2554,Z3661⟩,⟨Z404,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2770,Z3875⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4008⟩,⟨(R u85 Z1066 85),(R u37 Z2290 37),Z3352,(R Z4128 u43 43)⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z2619 u59 59),Z3756⟩,⟨Z502,(R Z1735 u36 36),Z2824,Z3901⟩,⟨Z922,(R u101 Z1996 101),Z3178,Z4031⟩,⟨(R u85 Z1108 85),Z2343,Z3488,Z4147⟩⟩,⟨⟨(R u12 Z155 12),(R u32 Z1503 32),(R u56 Z2652 56),Z3787⟩,⟨(R Z693 u16 16),Z1811,(R (R u56 Z2883 56) u64 64),Z3947⟩,⟨Z972,(R u121 Z2093 121),(R (R Z3234 u59 59) u64 64),Z4082⟩,⟨(R u85 Z1166 85),Z2377,Z3525,(R u85 Z1166 85)⟩⟩,⟨⟨Z289,(R Z1547 u96 96),(R u100 Z2693 100),Z3831⟩,⟨(R u79 (R Z771 u75 75) 79),(R u101 Z1892 101),(R u121 Z2941 121),Z3989⟩,⟨Z1022,(R u108 Z2198 108),(R (R Z3316 u96 96) u120 120),Z4100⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u79 Z2427 79),Z3613,(R u56 (R u32 Z1202 32) 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1325,(R Z2565 u58 58),Z3670⟩,⟨(R u65 Z450 65),(R u37 (R u1 Z1672 1) 37),Z2798,Z3879⟩,⟨Z894,Z1957,(R u57 Z3106 57),Z4015⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2313 101),Z3388,Z4133⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1452 21),Z2636,Z3760⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u100 Z1754 100),Z2851,Z3909⟩,⟨Z927,Z2009,(R (R Z3184 u58 58) u64 64),Z4037⟩,⟨Z1128,Z2347,Z3501,Z4152⟩⟩,⟨⟨(R u100 Z174 100),(R u32 Z1513 32),(R u56 Z2660 56),Z3814⟩,⟨Z698,(R u108 (R u100 Z1853 100) 108),(R u57 Z2924 57),Z3952⟩,⟨Z989,(R u121 Z2109 121),Z3258,Z4086⟩,⟨(R u85 Z1171 85),(R (R Z2404 u15 15) u43 43),Z3568,(R u85 Z1171 85)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u15 15),(R u32 Z1557 32),(R u37 (R u21 Z2719 21) 37),Z3854⟩,⟨(R u79 (R Z775 u75 75) 79),(R u101 Z1901 101),(R (R u121 Z2945 121) u122 122),Z3995⟩,⟨Z1039,(R u108 (R u100 Z2251 100) 108),Z3321,Z4115⟩,⟨Z1235,Z2437,Z3617,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1339 u122 122),(R Z2589 u122 122),Z3710⟩,⟨(R u12 Z471 12),(R u101 (R u65 Z1698 65) 101),Z2806,Z3883⟩,⟨Z899,(R u37 Z1961 37),(R u57 Z3118 57),Z4021⟩,⟨(R u21 Z1080 21),Z2329,Z3436,Z4138⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1484 85),Z2643,Z3764⟩,⟨(R u79 Z647 79),(R u100 Z1796 100),(R Z2855 u120 120),Z3913⟩,⟨Z936,Z2026,(R Z3206 u122 122),Z4042⟩,⟨(R u21 Z1133 21),Z2362,Z3510,Z4158⟩⟩,⟨⟨(R u100 Z183 100),Z1525,(R u100 Z2676 100),Z3823⟩,⟨Z717,(R u37 Z1873 37),(R u57 Z2928 57),Z3956⟩,⟨(R Z1010 u28 28),Z2135,Z3262,Z4090⟩,⟨(R u32 Z1190 32),(R u79 Z2415 79),Z3574,(R u32 Z1190 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u27 Z1566 27),(R u101 (R u85 Z2745 85) 101),Z3861⟩,⟨(R u79 Z812 79),(R u37 Z1907 37),(R u121 Z3036 121),Z3999⟩,⟨(R u21 Z1048 21),(R u108 (R u100 Z2257 100) 108),Z3328,Z4119⟩,⟨(R u121 Z1268 121),Z2475,Z3632,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u27 (R u11 Z1358 11) 27),Z2594,Z3750⟩,⟨(R u12 Z475 12),Z1729,(R u56 Z2814 56),Z3896⟩,⟨Z906,Z1983,(R u121 Z3143 121),Z4026⟩,⟨(R u85 Z1103 85),Z2335,Z3452,Z4142⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1493 85),Z2647,Z3780⟩,⟨(R u79 Z657 79),(R u100 Z1800 100),(R u56 Z2869 56),Z3941⟩,⟨(R u27 Z954 27),(R u100 Z2050 100),Z3211,Z4047⟩,⟨(R u85 Z1156 85),Z2371,Z3519,Z4165⟩⟩,⟨⟨(R Z271 u5 5),Z1543,(R u100 Z2683 100),Z3827⟩,⟨Z722,(R u37 Z1885 37),(R u121 Z2937 121),Z3981⟩,⟨(R Z1015 u28 28),(R Z2142 u58 58),Z3296,Z4094⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u79 Z2421 79),Z3598,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z400,(R (R Z1601 u91 91) u96 96),(R u56 Z2765 56),Z3866⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1912 37),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4003⟩,⟨(R u85 Z1061 85),(R u108 (R Z2272 u76 76) 108),Z3337,(R Z4124 u43 43)⟩,⟨Z1288,(R u121 Z2516 121),Z3644,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1314 u28 28) u58 58),Z2560,Z3663⟩,⟨Z405,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2778,Z3876⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1939 101),(R u108 Z3097 108),Z4011⟩,⟨(R u85 Z1068 85),(R u37 Z2291 37),Z3357,(R Z4130 u43 43)⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1445 u76 76) u91 91) u96 96),Z2626,Z3757⟩,⟨Z504,(R u100 Z1750 100),Z2832,Z3905⟩,⟨Z923,(R u101 Z1997 101),(R (R Z3179 u58 58) u64 64),Z4032⟩,⟨(R u85 Z1109 85),Z2344,Z3491,Z4148⟩⟩,⟨⟨(R u12 Z158 12),(R u32 Z1504 32),(R u56 Z2654 56),Z3789⟩,⟨(R Z694 u16 16),(R u108 (R u100 Z1846 100) 108),(R (R u56 Z2884 56) u64 64),Z3948⟩,⟨Z981,(R u121 Z2096 121),(R (R Z3236 u59 59) u64 64),(R Z4083 u43 43)⟩,⟨(R u85 Z1167 85),Z2382,Z3563,(R u85 Z1167 85)⟩⟩,⟨⟨Z290,(R Z1550 u96 96),Z2700,Z3832⟩,⟨(R u79 (R Z772 u75 75) 79),(R u101 Z1894 101),(R u121 Z2942 121),Z3990⟩,⟨Z1036,(R u108 Z2201 108),Z3317,Z4101⟩,⟨Z1214,(R u79 Z2428 79),Z3614,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1336 u122 122),(R Z2567 u58 58),Z3683⟩,⟨(R Z455 u75 75),(R u37 (R u1 Z1677 1) 37),Z2799,Z3880⟩,⟨Z896,Z1958,(R u57 Z3111 57),Z4016⟩,⟨Z1076,(R u101 Z2317 101),Z3432,Z4134⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1456 21),Z2639,Z3761⟩,⟨Z618,Z1763,Z2852,Z3910⟩,⟨Z929,Z2011,Z3198,Z4039⟩,⟨Z1129,Z2348,Z3505,Z4153⟩⟩,⟨⟨(R u100 Z177 100),(R u32 Z1514 32),Z2662,Z3816⟩,⟨Z699,(R u108 (R u100 Z1858 100) 108),(R u57 Z2925 57),Z3953⟩,⟨Z990,Z2112,Z3259,Z4087⟩,⟨Z1180,(R (R Z2405 u15 15) u43 43),Z3569,Z1180⟩⟩,⟨⟨(R u79 Z331 79),(R u32 (R u27 Z1558 27) 32),(R u37 (R u21 Z2720 21) 37),Z3858⟩,⟨(R u79 (R Z776 u75 75) 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z3026 121),Z3996⟩,⟨Z1040,(R u108 Z2252 108),Z3322,Z4116⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3618,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1340 u122 122),(R Z2591 u122 122),Z3712⟩,⟨(R u12 Z472 12),(R u101 (R u65 Z1703 65) 101),(R u56 Z2811 56),Z3884⟩,⟨Z901,(R u37 Z1969 37),(R u121 Z3132 121),Z4023⟩,⟨(R u21 Z1081 21),Z2330,Z3437,Z4139⟩⟩,⟨⟨Z87,(R u85 Z1487 85),Z2644,Z3775⟩,⟨(R u79 Z648 79),(R u100 Z1797 100),(R Z2856 u120 120),Z3915⟩,⟨(R u27 Z941 27),(R u56 Z2027 56),(R Z3207 u122 122),Z4043⟩,⟨(R u21 Z1140 21),Z2365,Z3512,Z4159⟩⟩,⟨⟨(R u100 Z186 100),Z1532,Z2677,Z3824⟩,⟨Z718,(R u37 Z1875 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3958⟩,⟨(R Z1011 u28 28),(R (R Z2138 u44 44) u58 58),Z3263,Z4091⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2416,Z3578,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u79 Z343 79),(R u27 Z1571 27),(R u101 (R u85 Z2746 85) 101),Z3862⟩,⟨Z818,(R u37 Z1908 37),(R u121 Z3037 121),Z4000⟩,⟨(R u21 Z1057 21),(R u108 (R u100 Z2260 100) 108),Z3331,Z4121⟩,⟨(R u121 Z1271 121),Z2485,Z3635,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R u27 Z1363 27) u28 28) u59 59),(R Z2615 u59 59),Z3752⟩,⟨Z478,Z1730,(R u56 Z2815 56),Z3898⟩,⟨Z908,(R u101 Z1985 101),(R u121 Z3144 121),Z4027⟩,⟨(R u85 Z1104 85),Z2340,Z3454,Z4143⟩⟩,⟨⟨(R Z139 u75 75),Z1496,(R u56 Z2648 56),Z3783⟩,⟨(R Z669 u69 69),(R u100 Z1801 100),(R u56 Z2878 56),Z3942⟩,⟨(R Z959 u3 3),(R u100 Z2055 100),Z3231,Z4048⟩,⟨(R u85 Z1157 85),Z2372,Z3521,Z4166⟩⟩,⟨⟨Z284,Z1544,(R u100 Z2687 100),Z3828⟩,⟨Z723,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z3982⟩,⟨Z1016,(R (R Z2143 u44 44) u58 58),Z3302,Z4097⟩,⟨(R u32 Z1199 32),(R u79 Z2424 79),Z3599,(R u32 Z1199 32)⟩⟩,⟨⟨Z401,(R u32 Z1608 32),(R u56 Z2766 56),Z3868⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4004⟩,⟨(R u85 Z1062 85),Z2276,Z3339,(R Z4125 u43 43)⟩,⟨(R Z1309 u28 28),Z2541,Z3645,(R Z1309 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1317,(R Z2562 u58 58),Z3665⟩,⟨(R u65 Z437 65),Z1659,Z2796,Z3877⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1940 101),(R Z3100 u122 122),Z4012⟩,⟨(R u85 Z1069 85),(R u101 Z2304 101),Z3359,(R Z4131 u43 43)⟩⟩,⟨⟨Z61,Z1447,Z2630,Z3758⟩,⟨(R Z507 u76 76),(R u100 Z1751 100),Z2849,Z3907⟩,⟨Z924,(R u101 Z1998 101),(R (R Z3180 u58 58) u64 64),Z4033⟩,⟨(R u85 Z1111 85),Z2345,Z3495,Z4149⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u32 Z1511 32),Z2656,Z3791⟩,⟨(R Z695 u16 16),(R u108 (R u100 Z1849 100) 108),(R (R u56 Z2885 56) u64 64),Z3950⟩,⟨(R Z983 u91 91),(R u121 Z2102 121),Z3245,(R Z4084 u43 43)⟩,⟨(R u85 Z1168 85),Z2385,Z3564,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1553,(R u37 (R u21 Z2710 21) 37),Z3833⟩,⟨(R u79 (R Z773 u75 75) 79),(R u101 Z1895 101),(R u121 Z2943 121),Z3991⟩,⟨Z1037,(R Z2222 u75 75),Z3318,Z4102⟩,⟨Z1220,Z2429,Z3615,Z1220⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1337 u122 122),Z2586,Z3707⟩,⟨Z459,(R u37 (R u1 Z1678 1) 37),(R Z2802 u120 120),Z3881⟩,⟨Z897,(R u37 Z1959 37),(R u57 Z3112 57),Z4017⟩,⟨(R u21 Z1077 21),(R u101 Z2320 101),Z3433,Z4135⟩⟩,⟨⟨(R u65 Z66 65),Z1470,Z2641,Z3762⟩,⟨(R (R (R Z640 u5 5) u9 9) u15 15),Z1765,(R Z2853 u120 120),Z3911⟩,⟨Z930,(R u56 Z2019 56),Z3199,(R Z4040 u43 43)⟩,⟨(R u21 Z1130 21),Z2358,Z3506,Z4156⟩⟩,⟨⟨Z179,(R u32 Z1515 32),(R u56 Z2665 56),Z3817⟩,⟨Z706,(R u108 (R u100 Z1859 100) 108),(R u57 Z2926 57),Z3954⟩,⟨Z995,Z2117,Z3260,Z4088⟩,⟨Z1182,(R (R Z2408 u15 15) u43 43),Z3570,Z1182⟩⟩,⟨⟨Z333,(R u32 (R u27 Z1560 27) 32),(R u101 (R u85 Z2736 85) 101),Z3859⟩,⟨(R u79 Z805 79),Z1905,(R u121 Z3027 121),(R Z3997 u43 43)⟩,⟨Z1041,(R u108 (R u100 Z2254 100) 108),Z3325,Z4117⟩,⟨(R u57 Z1242 57),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3619,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨Z35,(R u27 Z1352 27),(R Z2592 u122 122),Z3713⟩,⟨(R u12 Z473 12),(R u101 (R u65 Z1704 65) 101),(R u56 Z2812 56),Z3885⟩,⟨Z903,(R u37 Z1970 37),(R u121 Z3137 121),(R Z4024 u43 43)⟩,⟨(R u21 Z1083 21),Z2332,Z3439,Z4140⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1488 85),Z2645,Z3776⟩,⟨Z651,(R u100 Z1798 100),(R u56 Z2862 56),Z3916⟩,⟨Z943,(R u56 Z2031 56),(R Z3209 u122 122),Z4044⟩,⟨(R u21 Z1142 21),Z2367,Z3515,Z4160⟩⟩,⟨⟨Z247,Z1533,(R u100 Z2681 100),Z3825⟩,⟨Z720,(R u37 Z1879 37),(R u121 Z2935 121),Z3959⟩,⟨(R Z1013 u28 28),(R (R Z2140 u44 44) u58 58),Z3291,Z4092⟩,⟨(R u32 Z1193 32),(R u79 Z2418 79),Z3579,(R u32 Z1193 32)⟩⟩,⟨⟨(R u79 Z344 79),(R u79 Z1595 79),Z2753,Z3863⟩,⟨Z830,(R u37 Z1910 37),(R u121 Z3039 121),Z4001⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u108 (R u100 Z2263 100) 108),Z3333,Z4122⟩,⟨(R u121 Z1280 121),Z2488,Z3639,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1435,(R Z2616 u59 59),Z3753⟩,⟨Z491,Z1732,(R u56 Z2816 56),Z3899⟩,⟨Z920,(R u101 Z1987 101),(R u121 Z3150 121),Z4028⟩,⟨(R u85 Z1105 85),Z2341,Z3456,Z4145⟩⟩,⟨⟨Z141,Z1500,Z2649,Z3784⟩,⟨Z671,Z1808,(R (R u56 Z2880 56) u64 64),Z3943⟩,⟨Z968,Z2064,(R (R Z3232 u59 59) u64 64),Z4049⟩,⟨(R u85 Z1158 85),Z2374,Z3522,Z4167⟩⟩,⟨⟨Z287,Z1545,Z2688,Z3829⟩,⟨(R u79 Z752 79),(R u101 Z1889 101),(R u121 Z2939 121),Z3983⟩,⟨Z1017,(R u108 Z2158 108),(R (R Z3314 u96 96) u120 120),Z4098⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2425,Z3602,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z402,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u56 Z2767 56),Z3873⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1934 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4006⟩,⟨(R u85 Z1064 85),(R u37 Z2278 37),Z3341,(R Z4126 u43 43)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2547,Z3649,(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1322,(R Z2563 u58 58),Z3668⟩,⟨(R u65 Z449 65),(R u37 (R u1 Z1666 1) 37),Z2797,Z3878⟩,⟨Z883,(R u101 Z1941 101),Z3105,Z4014⟩,⟨(R u85 Z1073 85),(R u101 Z2307 101),Z3378,(R Z4132 u43 43)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1449 21),Z2632,Z3759⟩,⟨(R u12 (R u11 Z567 11) 12),(R u100 Z1752 100),Z2850,(R Z3908 u43 43)⟩,⟨Z925,(R u101 Z2000 101),(R (R Z3181 u58 58) u64 64),Z4036⟩,⟨(R u85 Z1112 85),Z2346,Z3500,Z4151⟩⟩,⟨⟨Z173,(R u32 Z1512 32),(R u56 Z2658 56),Z3792⟩,⟨(R Z697 u16 16),(R u108 (R u100 Z1852 100) 108),(R u57 Z2923 57),(R Z3951 u43 43)⟩,⟨(R Z988 u91 91),(R u121 Z2106 121),Z3246,Z4085⟩,⟨(R u85 Z1170 85),Z2390,Z3566,(R u85 Z1170 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u32 (R u27 Z1554 27) 32),(R u37 (R u21 Z2716 21) 37),Z3835⟩,⟨(R u79 Z774 79),(R u101 Z1898 101),(R u121 Z2944 121),Z3992⟩,⟨Z1038,(R u108 Z2250 108),Z3319,(R Z4114 u43 43)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2435,Z3616,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1338 u122 122),(R Z2588 u122 122),Z3708⟩,⟨(R u12 Z470 12),(R u101 (R u65 Z1692 65) 101),(R Z2803 u120 120),Z3882⟩,⟨Z898,(R u37 Z1960 37),(R u57 Z3117 57),Z4020⟩,⟨(R u21 Z1078 21),Z2325,Z3434,Z4136⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1475 85),Z2642,Z3763⟩,⟨(R u79 Z645 79),(R (R (R Z1787 u3 3) u36 36) u43 43),(R Z2854 u120 120),Z3912⟩,⟨Z932,(R u56 Z2025 56),(R Z3205 u122 122),Z4041⟩,⟨(R u21 Z1131 21),Z2361,Z3509,Z4157⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1516 32),Z2675,Z3820⟩,⟨Z715,(R u100 Z1867 100),(R u57 Z2927 57),Z3955⟩,⟨Z1001,Z2126,Z3261,Z4089⟩,⟨(R u32 Z1187 32),Z2414,Z3572,(R u32 Z1187 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u32 Z1562 32),(R u101 (R u85 Z2742 85) 101),Z3860⟩,⟨(R u79 Z807 79),(R u37 Z1906 37),(R u121 Z3028 121),(R Z3998 u43 43)⟩,⟨(R u21 Z1044 21),(R u108 Z2255 108),Z3327,Z4118⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3620,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u27 (R u11 Z1355 11) 27),(R Z2593 u122 122),Z3715⟩,⟨(R u12 Z474 12),Z1712,(R u56 Z2813 56),Z3886⟩,⟨Z904,(R u37 Z1972 37),(R u121 Z3138 121),Z4025⟩,⟨(R u21 Z1085 21),Z2333,Z3445,Z4141⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1490 85),Z2646,Z3778⟩,⟨Z654,(R u100 Z1799 100),(R u56 Z2863 56),Z3917⟩,⟨(R u27 Z945 27),(R u100 Z2044 100),(R Z3210 u122 122),Z4045⟩,⟨(R u21 Z1144 21),Z2369,Z3517,Z4161⟩⟩,⟨⟨(R Z270 u5 5),Z1536,Z2682,Z3826⟩,⟨Z721,(R u37 Z1880 37),(R u121 Z2936 121),Z3960⟩,⟨(R Z1014 u28 28),(R (R Z2141 u44 44) u58 58),Z3293,Z4093⟩,⟨(R u32 Z1196 32),Z2420,Z3596,(R u32 Z1196 32)⟩⟩,⟨⟨Z392,(R u79 Z1599 79),(R u56 Z2764 56),Z3864⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),Z3052,Z4002⟩,⟨(R u85 Z1060 85),(R u108 (R u100 Z2266 100) 108),Z3334,Z4123⟩,⟨(R Z1282 u91 91),(R u57 Z2490 57),Z3641,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1441 u76 76) u91 91) u96 96),(R Z2618 u59 59),Z3755⟩,⟨Z495,(R Z1734 u36 36),Z2823,Z3900⟩,⟨Z921,(R u101 Z1995 101),Z3158,Z4029⟩,⟨(R u85 Z1106 85),Z2342,Z3458,Z4146⟩⟩,⟨⟨(R u12 Z152 12),(R u32 Z1501 32),Z2651,Z3786⟩,⟨(R Z692 u16 16),Z1809,(R (R u56 Z2881 56) u64 64),Z3944⟩,⟨Z969,(R u57 Z2070 57),(R (R Z3233 u59 59) u64 64),Z4081⟩,⟨(R u85 Z1159 85),Z2375,Z3524,(R u85 Z1159 85)⟩⟩,⟨⟨Z288,Z1546,(R u100 Z2689 100),Z3830⟩,⟨(R u79 Z764 79),(R u101 Z1890 101),(R u121 Z2940 121),Z3984⟩,⟨Z1020,(R Z2168 u122 122),(R (R Z3315 u96 96) u120 120),Z4099⟩,⟨(R u56 Z1201 56),(R u79 Z2426 79),Z3604,(R u56 Z1201 56)⟩⟩,⟨⟨Z403,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u56 Z2768 56),Z3874⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4007⟩,⟨(R u85 Z1065 85),(R u37 Z2287 37),Z3351,(R Z4127 u43 43)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2551,Z3651,(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
