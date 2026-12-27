import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2064508) (lf 57349) (lf 57349)) (lf 1433647) (lf 981902380739747986) (lf 2056437)) (node (lf 13758472325) (lf 29140480991253) (lf 15101305051) (lf 140203773386943)) (node (lf 14429659287) (lf 1432213955031851066) (lf 57731139264581) (lf 3162411)) (node (lf 10773348927599370608644) (lf 14631420108) (lf 13429788193594314358860) (lf 3252619))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715618958) (lf 6308945990) (lf 16980549845)) (node (lf 936845489248256140) (lf 855785096216887446) (lf 69825498701915) (lf 141303419248833)) (node (lf 13745371906056) (lf 17114325167) (lf 9003074083391570215076) (lf 3350935)) (node (lf 1324083581899038726) (lf 15906480269) (lf 1135037413527748780) (lf 92369177608216))) (node (node (lf 10134560903) (lf 91882494649641645491191824) (lf 123159866687700) (lf 8523833403)) (node (lf 29138736029701) (lf 1531963) (lf 15101321423) (lf 3211529)) (node (lf 14698373275) (lf 141300197695665) (lf 9076870068535266394278) (lf 3293515)) (node (lf 468400752277372964) (lf 14966972615) (lf 140203907735759) (lf 117659019165736))) (node (node (lf 9740061023700435124228) (lf 132504104607889) (lf 9224371956933029675162) (lf 16980599021)) (node (lf 117108257235077) (lf 12953493677) (lf 53332622934048) (lf 3244315)) (node (lf 53328528744465) (lf 56630687883271) (lf 132506789404901) (lf 3342687)) (node (lf 1532079) (lf 132506252353743) (lf 141303419363565) (lf 139650057355316)))) (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 6174711828) (lf 2056439)) (node (lf 96216999387271) (lf 3557064724) (lf 123709890928845) (lf 9445881521099197104318)) (node (lf 1237139) (lf 12953575611) (lf 59930430971973) (lf 3309867)) (node (lf 125906229469349) (lf 7315529805) (lf 139104396091621) (lf 92368640737296))) (node (node (node (lf 13221601413) (lf 126459138850916) (lf 13221601413) (lf 13221601413)) (lf 62125695688745) (lf 119311441748119) (lf 16443416757)) (node (lf 3422724115) (lf 1107989974287171734) (lf 69825364451415) (lf 1157563658807279808)) (node (lf 119309428007063) (lf 35738356162593) (lf 61029808365639) (lf 3260741)) (node (lf 11342766215) (lf 6376005711) (lf 62129856897071) (lf 116558433779736))) (node (node (lf 13355835527) (lf 106114751783057) (lf 1794139) (lf 17114816731)) (node (lf 10182836929063844724740) (lf 1564859) (lf 17114587355) (lf 3178773)) (node (lf 1810587) (lf 55531042021381) (lf 9076870067985174806694) (lf 3293521)) (node (lf 128105521160359) (lf 14966972559) (lf 140203773452463) (lf 131952670539816))) (node (node (lf 84122371432581) (lf 8855301943827363070096) (lf 68725718605909) (lf 69827243663423)) (node (lf 14295670933) (lf 16980123821) (lf 141302345490641) (lf 3293473)) (node (lf 1297089473536073752) (lf 118211393151111) (lf 128108541542568) (lf 3342691)) (node (lf 7315267629) (lf 123709085556881) (lf 132507057660081) (lf 123158187999296)))) (node (node (node (node (lf 1089541) (lf 139652204838996) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 9003002018649834406084) (lf 2056419)) (node (lf 11745222791) (lf 12416606375) (lf 15101305037) (lf 141304359002337)) (node (lf 14429642887) (lf 17114341567) (lf 486445941139456036) (lf 3162419)) (node (lf 125906229436549) (lf 14027432133) (lf 139104396091565) (lf 116557896908816))) (node (node (node (lf 7231862348606289805445) (lf 131956831289446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941055115281) (lf 9076798002144061571222) (lf 16577781975)) (node (lf 12013707411) (lf 12416622745) (lf 12913288357382577635406) (lf 3227907)) (node (lf 972878684850667656) (lf 35738289045536) (lf 495453140528414758) (lf 3211591)) (node (lf 15503581351) (lf 5302181903) (lf 69826438291503) (lf 126454038577176))) (node (node (lf 7305658333200028598407) (lf 97318390276241) (lf 549490837760466970) (lf 2072701)) (node (lf 117108257235091) (lf 12550824091) (lf 17114587343) (lf 3326229)) (node (lf 14966546583) (lf 117111747289221) (lf 57731273498665) (lf 3244381)) (node (lf 8560118005452542083208) (lf 62128917192783) (lf 1144046262788145326) (lf 1474612))) (node (node (lf 756683911430455428) (lf 3959840787) (lf 68725718556749) (lf 69827176546366)) (node (lf 47830433718279) (lf 2072757) (lf 1153045214564942032) (lf 3260709)) (node (lf 55528357437477) (lf 126458200121478) (lf 68727060930661) (lf 3260781)) (node (lf 1450157) (lf 1080978823360118928) (lf 9445818464107209818288) (lf 138551351017536)))) (node (node (node (node (lf 4630618117) (lf 131955757547606) (lf 4630618117) (lf 4630618117)) (lf 16040452263) (lf 9003002017000365523092) (lf 1859763)) (node (lf 44532435656713) (lf 16577405095) (lf 16980353237) (lf 141304358772929)) (node (lf 18143619768341) (lf 1564859) (lf 9003074085041039229124) (lf 3211583)) (node (lf 1368103) (lf 14832738501) (lf 130307497500845) (lf 126453501706256))) (node (node (node (lf 4764803079) (lf 139654083887216) (lf 4764803079) (lf 4764803079)) (lf 35737416572945) (lf 123709622509781) (lf 8523849851)) (node (lf 1220629) (lf 106115288703129) (lf 123710025162959) (lf 3318163)) (node (lf 1269907) (lf 141300197744817) (lf 131407277777063) (lf 3162443)) (node (lf 1384489) (lf 14027448519) (lf 13503584176538181550126) (lf 98967321215016))) (node (node (lf 13745036271621) (lf 132503030833297) (lf 14967070931) (lf 8389607516)) (node (lf 10268876933) (lf 16980123835) (lf 53332690051105) (lf 3293463)) (node (lf 122058542629014) (lf 125358017388676) (lf 7584161893) (lf 3211615)) (node (lf 483373) (lf 62127843418129) (lf 508967238281003088) (lf 125356405981236))) (node (node (lf 1207006484530044932) (lf 12148170899) (lf 12839492372788973043788) (lf 141304358887647)) (node (lf 10268893331) (lf 69823350956091) (lf 6913040483) (lf 3227943)) (node (lf 29140078338053) (lf 181425459019852) (lf 68727060930605) (lf 3244399)) (node (lf 15906218149) (lf 14698586323) (lf 1007667) (lf 1835104))))) (node (node (node (node (node (lf 155653) (lf 2080894) (lf 155653) (lf 155653)) (lf 3288719399) (lf 1744981) (lf 2007267)) (node (lf 13758734477) (lf 3557179428) (lf 139103053766869) (lf 9445881521099734106334)) (node (lf 10268893319) (lf 1432213955031851054) (lf 59930162520133) (lf 3195179)) (node (lf 99517413531813) (lf 1679437) (lf 13429734148748914294828) (lf 3187075))) (node (node (node (lf 11074084997) (lf 131956428636256) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 6308945942) (lf 16980549813)) (node (lf 936845489248256136) (lf 1107989974287270054) (lf 53332690001999) (lf 1157564759124345056)) (node (lf 17593863946248) (lf 2089151) (lf 9003074085041038983332) (lf 3178821)) (node (lf 1324114368627269638) (lf 8707854109071898083468) (lf 1957999) (lf 98966247473176))) (node (node (lf 11208302727) (lf 106114751783081) (lf 119311374647448) (lf 17114833147)) (node (lf 46730922074117) (lf 4228341811) (lf 17114603743) (lf 3293449)) (node (lf 10403094669) (lf 1153027620231119024) (lf 8781695141208057757862) (lf 3342667)) (node (lf 468396903785332744) (lf 16040714439) (lf 140203907735727) (lf 123156577386536))) (node (node (lf 84122371432583) (lf 8855301943827497320616) (lf 1810525) (lf 16980484317)) (node (lf 117110136316053) (lf 1581237) (lf 53332622835744) (lf 3277083)) (node (lf 53330676293657) (lf 1468220762757849094) (lf 128108608659625) (lf 3162467)) (node (lf 12483674284) (lf 123709085573265) (lf 132507192107217) (lf 1572928)))) (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 5704810516) (lf 2023651)) (node (lf 113809185431687) (lf 12416622757) (lf 139103322218709) (lf 9445881518900173848766)) (node (lf 14429642899) (lf 140200686117051) (lf 57731139018789) (lf 3326251)) (node (lf 125905424130181) (lf 6241755205) (lf 132507057823949) (lf 98965710602256))) (node (node (node (lf 11074183301) (lf 131956697071716) (lf 11074183301) (lf 11074183301)) (lf 35737416622097) (lf 119311441649815) (lf 17114783975)) (node (lf 1812127763) (lf 1107989973884518550) (lf 69825364418639) (lf 3162371)) (node (lf 828746454143238280) (lf 35738289045536) (lf 56631493189671) (lf 3293509)) (node (lf 15503532199) (lf 7449747535) (lf 69826572574799) (lf 117657945423896))) (node (node (lf 11208417415) (lf 132504104607919) (lf 6376104027) (lf 17114816699)) (node (lf 10182981059645083369476) (lf 1532059) (lf 140202699579599) (lf 3227925)) (node (lf 1220749) (lf 1459212463857246212) (lf 1908841) (lf 3342673)) (node (lf 6789194545579406164104) (lf 16040714383) (lf 131407143362735) (lf 138549740404776))) (node (node (lf 92918464454789) (lf 1466419) (lf 53332555767885) (lf 69827243532351)) (node (lf 117110136283269) (lf 2072769) (lf 9445746397716005191888) (lf 3326241)) (node (lf 1297089473536073744) (lf 127008023044231) (lf 131957033582760) (lf 3178861)) (node (lf 7315234853) (lf 132505178579089) (lf 9445818464107210014928) (lf 125357211287616)))) (node (node (node (node (lf 1409359877) (lf 123159664394326) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 8117540287063797563540) (lf 2056403)) (node (lf 13892968591) (lf 12819308711) (lf 16980386013) (lf 141304359002305)) (node (lf 1761431) (lf 12953575599) (lf 468429893160960036) (lf 3227955)) (node (lf 810742502202318980) (lf 14832771277) (lf 132507057627309) (lf 117657408552976))) (node (node (node (lf 1105927) (lf 138553901154406) (lf 1105927) (lf 1105927)) (lf 62125695672361) (lf 9076770979996205891734) (lf 2023655)) (node (lf 12013723795) (lf 12953526441) (lf 123710025195735) (lf 3252619)) (node (lf 972878684850651272) (lf 4362469408) (lf 468430992672604198) (lf 3227975)) (node (lf 127005338427527) (lf 7449862223) (lf 69826438094895) (lf 131951596797976))) (node (node (lf 1122313) (lf 132503030833321) (lf 14967087323) (lf 68727732019293)) (node (lf 12147925139) (lf 16845856923) (lf 9371954918371161194702) (lf 3211543)) (node (lf 14966546575) (lf 125907840311429) (lf 7584161895) (lf 3277149)) (node (lf 8560118009301034123400) (lf 53331750412305) (lf 1974385) (lf 116560312827956))) (node (node (lf 756688309476966532) (lf 1378133375302656018) (lf 12839366271999406669900) (lf 69827176415294)) (node (lf 1252013892092182534) (lf 2072749) (lf 1153045214564909264) (lf 3309861)) (node (lf 29139809902597) (lf 647245) (lf 62129722662989) (lf 3309933)) (node (lf 15906250925) (lf 1080987069898670224) (lf 9445818464106941382832) (lf 139650862661696)))) (node (node (node (node (lf 2483200005) (lf 138552827412566) (lf 2483200005) (lf 2483200005)) (lf 12819226767) (lf 9003002018649834291348) (lf 1728691)) (node (lf 2951623176328392572936) (lf 12013854871) (lf 16980353229) (lf 141304224686305)) (node (lf 13745439023113) (lf 17114325179) (lf 9003074085041039229092) (lf 3244351)) (node (lf 25841275035655) (lf 15906480325) (lf 1135039063399366828) (lf 131951059927056))) (node (node (node (lf 2617434119) (lf 139654889193596) (lf 2617434119) (lf 2617434119)) (lf 62126769446953) (lf 119311441764505) (lf 8389615707)) (node (lf 29138736029715) (lf 101716973658265) (lf 140202833862871) (lf 3326211)) (node (lf 1532059) (lf 12953526449) (lf 128108608413863) (lf 3195211)) (node (lf 26940786663461) (lf 14966989007) (lf 140203907735783) (lf 105564391079976))) (node (node (lf 22541666164741) (lf 106114751733905) (lf 16846151899) (lf 68727664902236)) (node (lf 12147957909) (lf 1532085) (lf 53332689952801) (lf 3326231)) (node (lf 122058542629006) (lf 1630279) (lf 62129454227497) (lf 3244383)) (node (lf 483375) (lf 62128917192721) (lf 508967238281003056) (lf 126455917625396))) (node (node (lf 9731940485) (lf 1532083) (lf 12839492374438441812044) (lf 141304358887615)) (node (lf 118207768879251) (lf 69823350956079) (lf 194620404039779) (lf 3260711)) (node (lf 55528894341157) (lf 1695949) (lf 62129722466349) (lf 3285391)) (node (lf 1417357) (lf 14295916691) (lf 811059) (lf 1867876))))) (node (node (node (node (node (lf 155655) (lf 117661971955796) (lf 155655) (lf 155655)) (lf 4228259887) (lf 51132995510293) (lf 2007251)) (node (lf 918828891648401540) (lf 3557179412) (lf 14832853205) (lf 9445881521099734106302)) (node (lf 118207768879239) (lf 1432213954964701230) (lf 59930162520101) (lf 3244331)) (node (lf 125905692598437) (lf 5436448837) (lf 13429788193594314162220) (lf 3219847))) (node (node (node (lf 13221568645) (lf 138553498501216) (lf 13221568645) (lf 13221568645)) (lf 35737416622121) (lf 5839044630) (lf 16443547861)) (node (lf 936845489248239752) (lf 1107989974287270038) (lf 69825498701911) (lf 1157564759124345024)) (node (lf 17593863929864) (lf 17114325167) (lf 1892455) (lf 3195205)) (node (lf 11745435815) (lf 1695823) (lf 69826572574823) (lf 105563317338136))) (node (node (lf 13355786375) (lf 97318524493969) (lf 123159866687640) (lf 16980599003)) (node (lf 46732801155093) (lf 8254906427) (lf 140202699612375) (lf 3326217)) (node (lf 1269909) (lf 1613893) (lf 9076843046387410583718) (lf 3178833)) (node (lf 468400752277372936) (lf 13893165199) (lf 132507191861423) (lf 125355600674856))) (node (node (lf 92918464454791) (lf 8855234388183685070992) (lf 53332555817045) (lf 9445872513900345131228)) (node (lf 12147925125) (lf 16980123829) (lf 53332488618016) (lf 3326235)) (node (lf 53330676293649) (lf 1468229558850871302) (lf 132506789404841) (lf 3228003)) (node (lf 1417261) (lf 132505178595473) (lf 132507191877809) (lf 116561118134336)))) (node (node (node (node (lf 1204359) (lf 131955623329876) (lf 1204359) (lf 1204359)) (lf 7449600047) (lf 50583239688212) (lf 2023635)) (node (lf 11745239183) (lf 12416622741) (lf 15101305045) (lf 9408965512754617893054)) (node (lf 14429642899) (lf 12953575599) (lf 59930162274341) (lf 3178801)) (node (lf 125906229502117) (lf 7315497029) (lf 132507057823917) (lf 105562780467216))) (node (node (node (lf 13221666949) (lf 138553766936676) (lf 13221666949) (lf 13221666949)) (lf 62126769446959) (lf 9076798002144061571270) (lf 17114783959)) (node (lf 3422740499) (lf 12953526453) (lf 12913153249393756520526) (lf 3187075)) (node (lf 972861642219094152) (lf 4362584112) (lf 61029808136231) (lf 3342661)) (node (lf 127004935774343) (lf 6375989319) (lf 69826572574767) (lf 123155503644696))) (node (node (lf 13355901063) (lf 132503030849681) (lf 8255152219) (lf 16846119099)) (node (lf 10268876947) (lf 2056379) (lf 14967038159) (lf 3277077)) (node (lf 120956615032972) (lf 1459221259950268420) (lf 62129454243941) (lf 3178845)) (node (lf 8560118009301034123428) (lf 8781650092566125265038) (lf 140203773255855) (lf 139649252048936))) (node (node (lf 92919001325701) (lf 3959857203) (lf 68725987057749) (lf 69826438225983)) (node (lf 1237015) (lf 1482925) (lf 1013431976714764496) (lf 3178789)) (node (lf 1351717) (lf 117661570228358) (lf 131957033566376) (lf 3195245)) (node (lf 486415151055273996) (lf 132506252353681) (lf 9445818464107210014896) (lf 126456722931776)))) (node (node (node (node (lf 2483101701) (lf 125358687682646) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 9003002018649834406036) (lf 2056371)) (node (lf 927837190414786694) (lf 12819308695) (lf 139103053717709) (lf 141304358904033)) (node (lf 14429642887) (lf 140200686117039) (lf 486445941139210276) (lf 3309875)) (node (lf 1026915284316102788) (lf 15906513101) (lf 139104127590605) (lf 123154966773776))) (node (node (node (lf 1543577607) (lf 139653412798566) (lf 1543577607) (lf 1543577607)) (lf 35737416605713) (lf 9076798002144061472918) (lf 2023639)) (node (lf 14161207443) (lf 12953526425) (lf 140202833862875) (lf 3260675)) (node (lf 155035032051730) (lf 12953575601) (lf 495453140528185382) (lf 3293511)) (node (lf 15503515783) (lf 6375989263) (lf 13503521126143398363182) (lf 138548666662936))) (node (node (lf 13745036271623) (lf 106114751766673) (lf 14832853203) (lf 68727664902236)) (node (lf 14295408787) (lf 12953542837) (lf 1843297) (lf 3227927)) (node (lf 104463940632718) (lf 125908377182341) (lf 62129454243881) (lf 3293533)) (node (lf 8560118009301034107016) (lf 62128917192781) (lf 62129856946225) (lf 117659824472116))) (node (node (lf 756688309946753158) (lf 1482931) (lf 12839492374438441861204) (lf 69826371108926)) (node (lf 1252047976952643590) (lf 1135012671697354924) (lf 1153045214430691536) (lf 3326245)) (node (lf 55528894308389) (lf 745549) (lf 62129722662957) (lf 3342701)) (node (lf 1417381) (lf 1080987069898653840) (lf 9445818463007429755056) (lf 1736788)))) (node (node (node (node (lf 4630683653) (lf 139652339056726) (lf 4630683653) (lf 4630683653)) (lf 16040583343) (lf 1761367) (lf 9224480056518695862450)) (node (lf 792713258540826760) (lf 12819161239) (lf 1826911) (lf 141304224686273)) (node (lf 18143619751945) (lf 17114325179) (lf 8707908163813707907236) (lf 3277119)) (node (lf 56628003282983) (lf 13758931085) (lf 1080994217999302828) (lf 138548129792016))) (node (node (lf 4764917767) (lf 62125695639569) (lf 123709622509721) (lf 8389615675)) (node (lf 46730922074131) (lf 106115288604825) (lf 15101321431) (lf 3350935)) (node (lf 1794203) (lf 17248559289) (lf 131407143297191) (lf 3244363)) (node (lf 22542605918217) (lf 16040730831) (lf 132507192058063) (lf 1376296))) (node (node (lf 22541666230281) (lf 132504104607913) (lf 14967070875) (lf 8389492828)) (node (lf 14295441557) (lf 16980074677) (lf 53332555735073) (lf 3162395)) (node (lf 122058542596238) (lf 56630687948871) (lf 7047258153) (lf 3293535)) (node (lf 163831125229612) (lf 12396644407632502292496) (lf 508967238012370992) (lf 131953475846196))) (node (node (lf 11611021453) (lf 1466515) (lf 123709890978005) (lf 140204578824415)) (node (lf 10268893319) (lf 1432179870104240174) (lf 15504023779) (lf 3309863)) (node (lf 55528894275589) (lf 1794253) (lf 68726792429645) (lf 3309935)) (node (lf 1941677) (lf 14698602707) (lf 8188084274) (lf 1884262))))) (node (node (node (node (node (lf 141838207991812) (lf 123159530176596) (lf 141838207991812) (lf 141838207991812)) (lf 7449485359) (lf 6174711876) (lf 2007219)) (node (lf 9731956871) (lf 29140413874196) (lf 16980353243) (lf 9445881521099733975230)) (node (lf 14429659287) (lf 12953575611) (lf 55531981545509) (lf 3260715)) (node (lf 99517145063557) (lf 6241787981) (lf 13429788191944442740780) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 139653010145376) (lf 11074117765) (lf 11074117765)) (lf 26941189333009) (lf 51682885550102) (lf 16443547829)) (node (lf 1543675923) (lf 1107986675349635222) (lf 69825498701903) (lf 1157564758318907584)) (node (lf 119307280507029) (lf 1581121) (lf 61029942616135) (lf 3227973)) (node (lf 127005338443943) (lf 5436465223) (lf 62129856897103) (lf 1245208))) (node (node (lf 11208351879) (lf 132503030849705) (lf 123159866671256) (lf 16980598971)) (node (lf 46732801122309) (lf 549473243359494170) (lf 14967070935) (lf 3260685)) (node (lf 1269901) (lf 55531042086981) (lf 9076870068535266164902) (lf 3211601)) (node (lf 468400752277356552) (lf 16040845519) (lf 140203773452495) (lf 126455112319016))) (node (node (lf 92919001325703) (lf 8855301943827497287824) (lf 68725987057755) (lf 2089087)) (node (lf 14295408773) (lf 1581229) (lf 141302345490649) (lf 3244321)) (node (lf 1297089471455625232) (lf 127008023109831) (lf 132506789388457) (lf 3309923)) (node (lf 3288703013) (lf 132506252353741) (lf 132507057856721) (lf 117660629778496)))) (node (node (node (node (lf 9798992004) (lf 138552693194836) (lf 9798992004) (lf 9798992004)) (lf 11879702695) (lf 119311307530437) (lf 2023603)) (node (lf 13892722831) (lf 9002839869819446395028) (lf 139103322218701) (lf 141304359002353)) (node (lf 1237127) (lf 1581247) (lf 486445941139456068) (lf 3260721)) (node (lf 125905692565637) (lf 7315628109) (lf 139104396091597) (lf 1179664))) (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 35737416605737) (lf 8191327264458147414166) (lf 2089207)) (node (lf 10134659219) (lf 12416622761) (lf 12913288357932669026382) (lf 3195139)) (node (lf 972878684850667668) (lf 4362584096) (lf 495453140528414790) (lf 3162439)) (node (lf 11745419399) (lf 7449731143) (lf 69826438291535) (lf 125354526933016))) (node (node (lf 13356032135) (lf 106114751766697) (lf 8255168603) (lf 1144052860663316666)) (node (lf 99516071190675) (lf 16845889723) (lf 17114587351) (lf 3293461)) (node (lf 10403111055) (lf 125908377247941) (lf 7047274597) (lf 3195229)) (node (lf 8560081976655523119240) (lf 1712209) (lf 1080995317645164718) (lf 105565196386356))) (node (node (lf 92919001391241) (lf 3557187603) (lf 68725987057741) (lf 69827176546398)) (node (lf 47830433718291) (lf 16980025517) (lf 1153045214564942040) (lf 3227941)) (node (lf 29140078370853) (lf 126457663250566) (lf 1941613) (lf 3244397)) (node (lf 11879686309) (lf 1080987069898670284) (lf 8892402629997261095088) (lf 131954281152576)))) (node (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 11745419407) (lf 9002984002601856041108) (lf 1859795)) (node (lf 1187857) (lf 12416508055) (lf 14832804045) (lf 141304358904001)) (node (lf 1253401) (lf 17114341567) (lf 130307766132933) (lf 3162431)) (node (lf 1026919682631049348) (lf 14027432077) (lf 139104127590573) (lf 125353990062096))) (node (node (node (lf 2617319431) (lf 138554572243056) (lf 2617319431) (lf 2617319431)) (lf 62126769446957) (lf 9076798001593970114710) (lf 2056315)) (node (lf 7748434236364146507923) (lf 12416524441) (lf 15101321435) (lf 3293443)) (node (lf 155037179535378) (lf 17248559295) (lf 131407277777095) (lf 3342663)) (node (lf 1035923583082487942) (lf 4058707078566841466894) (lf 13503584177088541343790) (lf 139648178307096))) (node (node (lf 22541666164743) (lf 132504104607917) (lf 16846135515) (lf 8389607532)) (node (lf 117110136283283) (lf 1581243) (lf 53332690051153) (lf 3277079)) (node (lf 122056126677134) (lf 116561924366468) (lf 7047274537) (lf 3342685)) (node (lf 385069) (lf 53331750395921) (lf 62129856716849) (lf 123157382692916))) (node (node (lf 756688309946753156) (lf 12550840499) (lf 12839492374438441861196) (lf 141304358985967)) (node (lf 10268893331) (lf 1564735) (lf 1859683) (lf 3211559)) (node (lf 55528088969221) (lf 745551) (lf 68727060930637) (lf 3211631)) (node (lf 11611185293) (lf 14430150867) (lf 1007715) (lf 1753174)))) (node (node (node (node (lf 4630814725) (lf 125359358771296) (lf 4630814725) (lf 4630814725)) (lf 16040452239) (lf 52232641372183) (lf 16980549861)) (node (lf 936828446616682632) (lf 16577454247) (lf 53332690034775) (lf 141304224555201)) (node (lf 17593863946260) (lf 1564847) (lf 9003056068993060733092) (lf 3326271)) (node (lf 56627600613383) (lf 15906611405) (lf 1135039063399170220) (lf 139647641436176))) (node (node (lf 4765048839) (lf 62126769446929) (lf 123709622493337) (lf 8523833435)) (node (lf 46732801122323) (lf 864792845361676440) (lf 140202833862863) (lf 3178761)) (node (lf 14698111123) (lf 17248559281) (lf 9076870068535266394310) (lf 3260747)) (node (lf 26940786647049) (lf 14027448463) (lf 132507192058031) (lf 116559507521576))) (node (node (lf 9739988966106397196292) (lf 132503030800529) (lf 16846119067) (lf 139105067180253)) (node (lf 99516071190661) (lf 2072763) (lf 53332622934096) (lf 3195163)) (node (lf 35736342700049) (lf 56630151012359) (lf 7584161833) (lf 3318163)) (node (lf 1433773) (lf 12396716465226540220432) (lf 508966138500743216) (lf 138550545711156))) (node (node (lf 13758505101) (lf 1482805) (lf 139103322218715) (lf 140204578824383)) (node (lf 1253527) (lf 11732696719620923932718) (lf 1876069) (lf 3326247)) (node (lf 10773348923201055662084) (lf 1794255) (lf 68726792429613) (lf 3342703)) (node (lf 15906218125) (lf 14430134419) (lf 2023669) (lf 1966192))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20f61ae84a30841 0xa86150860f0551 0xa92154c0c5023d 0x18e4339483f84ea) (w 0xc2c18a81e29083 0x2161ce80848617 0x10b2421c0c50509 0x148a422c62d0996)) (q (w 0x25228ec51d0c06 0x18642a04523843e 0x169433848478c1e 0x183430986829093) (w 0x162401683589097 0x19143328411082a 0xe02426c3f90c42 0x2146260884f896e))) (q (q (w 0x104e20d86050825 0x199420dc6130829 0x190c33248538c42 0x18b421848558c42) (w 0x196242cc10110af 0x3f4007485b8c72 0x183421a485d81ee 0x1dec37d442f885e)) (q (w 0x1f7c2c487d8886b 0xae43dd46fb8fba 0xc4c0f1485f8576 0x13e429743098612) (w 0x218607184148627 0x1dc2431c7850e75 0x1a6427747718ef6 0x219e19281e290cb)))) (q (q (q (w 0x21a63fc843f0fe9 0x1fda435c5530bb9 0xa82436c7f9087a 0xc8c152486f8646) (w 0xadc3dd48718c5e 0xacc3d24873856a 0xa92439c8730f42 0x21c43f948758c6a)) (q (w 0x21e631c866e90ef 0x19c243dc4bd0861 0x18a4430487d8c72 0x21fe0c181e290c3) (w 0x1b7a440c54f103d 0x93c0f146df8f0a 0x220e07187d0849f 0x1ee235cc6b90db1))) (q (q (w 0x1b6642f87cf057a 0xde4384875f0e81 0xec4210485f83ba 0x221618b83428763) (w 0x1c2e0ee86bd0e15 0xa92443c3f70829 0x6a415048898c5e 0x144a446c30f1117)) (q (w 0x133c42c488f8bf6 0x1b563c086d490b3 0x224624c86210829 0x224e15882b70f71) (w 0x3cc36dc6bd0db5 0x225e0f781e2912b 0x9f444cc139016d 0xa8244ec0d51137))))) (q (q (q (q (w 0xc6c0f1489f834a 0x228e18782a49143 0x19ca452c4bd085d 0x186c15348a78c7e) (w 0x18bc15348a98c1a 0x1c2638481dc9157 0x1992456c5a50ce9 0x169429748af8c0e)) (q (w 0x9741a148b189f2 0x164412985f49167 0x22de31a82a6916b 0x3a45cc3670fed) (w 0x22f606c88bb819a 0x4ca45fc23f0665 0x117426948c181b2 0x5740aa83c108bb))) (q (q (w 0x2316326861c9187 0x231e1bc88630eed 0x190c34148c98b6a 0x23363c086b09197) (w 0x167a467c0070e0a 0x234628c851f03f2 0x234e16e82ef03c5 0xde400388cd0e79)) (q (w 0x21fe43f828e919b 0x144246ac7810e79 0x129421048d78bee 0x4f4243846091b3) (w 0x237603f809e91b7 0x237e16f82f303c5 0x2da35dc6bd0d75 0x7d40f146bd84f2)))) (q (q (q (w 0x9d441f828f0632 0x238e0ba81c091c3 0x9ec0f148e58ab6 0x23a631c865491cf) (w 0xe02475c6450c39 0x17cc2f683b90b26 0x17cc0f985ea8b27 0x17ae32581e283e7)) (q (w 0xc22476c5790cad 0x23c61a188ef85ce 0x1952479c3db09c5 0x1ac400348f58ade) (w 0x4ec0ac46b18d66 0x1fec2b887fe8d67 0x23e602e812291ef 0x1dfa462c3fd1189))) (q (q (w 0x3b408f48fb8e16 0x23fe1c6865491fb 0x24060d888e70549 0x1fea481c1a703c5) (w 0x233c0ee49058692 0x241e2fc8284919f 0x242e06289098cb2 0x1ef2382c70503b9)) (q (w 0x17dc287490d8356 0x1cf639e8378921f 0x78a488c2d503c5 0x21fa489c2ed05b6) (w 0x118243fc615059a 0x19242648915827a 0x239611d88e4922f 0xa1a039c02300e5)))))) (q (q (q (q (q (w 0xf6c3c74919818a 0x24762cb851a9237 0x19ca48fc3450815 0x1aac00349218bf2) (w 0x3b421346ab8d5a 0x248e09e83808d5b 0x23ea492c6430d09 0x19cc10685b505f2)) (q (w 0xd5428f49278cde 0x24ae191868c9253 0x282496c0c10249 0x17e432c492f80fa) (w 0x1b763c186dc9263 0x282499c26b0549 0x35444c493584b2 0x22761fd889c926f))) (q (q (w 0xfba49cc31d0d19 0x24ee04e80a300fe 0x10c249ec069013d 0xb4430e493f87ee) (w 0x218c3ac42d185a6 0x12c625882d386f2 0xbd2431c07b1279 0x192c49c493d8596)) (q (w 0x250610b80949273 0x24424a1c2390665 0xf14491491185c2 0x2146428815d02b2) (w 0x13b24a2c3450825 0xfdc20b49478772 0x252e2fd85109293 0x24c0ad494d850e)))) (q (q (q (w 0x254604680a2929f 0x78a4a9c5a50cdd 0x7c413249558b92 0x78a4abc3430426) (w 0x25661a181f105ae 0x78a4adc05d0f1d 0x1a1a4aec2d705ce 0x13e4298495f8986)) (q (w 0x1c963c2872492c3 0xa9a43bc0ed10ed 0x17424b1c04d009e 0x16c442f49658786) (w 0x13f42a049678b5e 0x4cc011828e92d3 0x92c4ae496b81be 0x13ca4b7c8f112db))) (q (q (w 0x12f4279497187c2 0xf8425c84f292e7 0x25de2b8865692eb 0x25e62d1835b0a91) (w 0x25ee0988021025d 0x8824bec20f0685 0x6c4151497f811a 0x260e2d1866e9303)) (q (w 0xa8a4c2c46310b5 0x24fa4c3c62f0622 0x155c3fe49898872 0x225e10888969317) (w 0x21024c6c0450a89 0x169443c498f893a 0xd0c10986849323 0x1aec00349938616))))) (q (q (q (q (w 0x265612589108d77 0x25f6186897d0545 0x265e2af855d1055 0xd0c4ccc30d1221) (w 0x2676046815c9337 0xa3a450c3211141 0xa8a4cfc6270322 0x85415349a18432)) (q (w 0x20fa10ac275107e 0x7d414749a38c66 0x269e25d8856934b 0x26a60cc82f70541) (w 0x16942ed49ab8cea 0x26be2d1868c935b 0x5724d8c2cd0c39 0x26ce18f82a1042e))) (q (q (w 0x20fa4dac20f0541 0x13e429949b79142 0x238610a88e09373 0x20fa4dbc62f136d) (w 0x1a124ddc3110c5e 0x8f441b49bd8bd6 0x8f43c749bf8f3a 0x169429a49c18ffe)) (q (w 0x271624584149387 0x271e17482d903c5 0x27264e382131249 0xd0a4e5c4fd0a7d) (w 0xa824dac30d136a 0x170c2f549cd861e 0x1c9a4e7c68b0d0e 0x23561a6837911aa)))) (q (q (q (w 0x1ffa4e8c5710aee 0x3fc43849d38abe 0x219c4e749d584ea 0x219e31585bb1272) (w 0x14824cac9951335 0x275e332899b8c22 0x17ac0f1831d0d0d 0x1a24304868a93b3)) (q (w 0x148e1e585228d13 0x2502042c0290109 0xab44dd468b808e 0x26ee15889d49283) (w 0x2472446c10f1119 0x1894494491d8c3e 0x275630f89d69253 0x21fa480c6331201))) (q (q (w 0x12ac1d8487f8c02 0xcfe19f89c88763 0x1a35bc6b7000d 0x1ad400346af8d5e) (w 0x1ad638081dc800f 0x772380c70303b9 0x1c4c13941dd8e0e 0x1c1e38a82728e07)) (q (w 0xde2139c71104e5 0x1cec1bc47118e72 0x1c5639f83788e27 0xde239cc74106f1) (w 0x1d9427d43798e86 0x1cfe3b484fa8e77 0x13ea3a0c76709f5 0x1e0c38b44fb8ec6))))))) (q (q (q (q (q (q (w 0x1cbe3c1872e8e2f 0x9ca35ac7830d69 0x1e0c38842738f06 0x13ee3c184fa8e23) (w 0x1db23a1c7850e9d 0x1e14357474f8f0a 0x1c063c287008d5f 0x1b2a389c7850e25)) (q (w 0x1e0437746cb8f02 0x1be63c086f88ddf 0x1cca393c7810e4d 0x1e0438147338f02) (w 0x1cee3c0873a8e07 0x1ca2378c77b0de1 0x1dec36347298ef6 0x1c3e3bd870e8d8f))) (q (q (w 0x772003c77b000d 0x1dec38a41dd8ef6 0x1b0e3af86c28e2b 0x1ba2367c75f0d9d) (w 0x1d7c39546e98ebe 0x1cd63af87348e57 0x1d523a4c75f0e91 0x1d7c3ae47558ebe)) (q (w 0x1ade3af86b68ebb 0x1c7a39cc75f0e71 0x1c8437a471f8e42 0x1b9639086e48deb) (w 0x1b1237fc7210dfd 0x1c8436846c58e42 0x1bae39086ea8da3 0xa82390c2b31119)))) (q (q (q (w 0xdf4426475f9202 0xcd619a833e8ec7 0x253219fc5fb050d 0x5d428a476582ea) (w 0x5d444782828ecf 0x1db62ae87fa8ed3 0x1dee137826d119d 0x1e06144828502e6)) (q (w 0xa3c4d280230329 0x1e0e3198544832b 0x26ac4b047858356 0x7f42ce484d8b4a) (w 0x214c209839b111b 0x223e450888890a7 0x7a4480c38d10bd 0x17b24a6c5110a26))) (q (q (w 0x1f6a4d5c5650b76 0xcc24e4c7dd0b4a 0x61c14749d7847e 0x2776311827513b7) (w 0x20c24efc5590ff5 0x19924f0c54f0ab2 0xfec007488d911a 0x10441cd888c93c7)) (q (w 0x16ec2b2884693cb 0x16ec0d5854093cf 0x27ae0ba828293d3 0x271c19a83150685) (w 0xcd61868342862b 0x27aa4f6c3450831 0xd2a4f7c9770bf2 0xf5427249f18e46))))) (q (q (q (q (w 0x6740cf88ce93e7 0x27de321868693eb 0x78a4fcc1990381 0x229a12ac2550492) (w 0xf541bc48a78942 0x34c00749fb87a2 0x27fe055813693fb 0x28064fd863f0cdd)) (q (w 0xe02501c5730bb1 0x1b5c07a4a05811e 0x1c641824a07800e 0x8ec1994a098e02) (w 0x131c1fe88da9417 0x42c05b48db8c8a 0x34c09c827907fe 0x1ce43b98586941b))) (q (q (w 0x11ac2538378941f 0x28464fd84e509c6 0x9d415681131145 0x140c2fe48a38c6a) (w 0x285609b82c69427 0x138250bc465080d 0x70250cc4650942 0x27da50dc5070346)) (q (w 0x27da50ec62d099e 0x76c1814a1f8c5a 0x11ac4f943018602 0x133c18b8a1e8607) (w 0x1d3423c49f38d26 0x14342ef4a218e22 0x289634989f69447 0x289e38f864105f9)))) (q (q (q (w 0xa92514c07d0139 0x111c2174a2b855a 0x28be1d985d8945b 0x1392518c5710a1d) (w 0x18e44bb4a3388da 0x28de236865c946b 0x1c7251cc5710cb9 0x58c1994a3b83ba)) (q (w 0x196431d84b0947b 0x18f432c4a3f90b6 0x290e316868c9483 0x291610282070ce1) (w 0x70a523c7130e8d 0x292602b81230076 0x292e388876b0b09 0x1ad43864a4d83d2))) (q (q (w 0x7428a470d8482 0x29461788800949f 0x1612529ca4707bd 0x1aec3964a5583d2) (w 0x32a52bc01d0696 0x25fa52cc6ab0d92 0x1a3c465497f863e 0x297619189f694b7)) (q (w 0x287a52fc01d0249 0x1c0c3824a618d1e 0x4340074a638586 0x6c44894a65822a) (w 0x29a617187e294cf 0x13e42fe4a6b82c6 0x29be1a3840694db 0x28fa538c74907bd)))))) (q (q (q (q (q (w 0x195251fc4e50752 0x28fc2be8385121e 0x28fe5288a6b09ca 0x1382539c4cf0fe5) (w 0x14ca51fca3f14d6 0x80c4b04a75807a 0x30c0924a77840e 0x13e42884a7980b6)) (q (w 0x29f61d9852e94f7 0x29d252fc05b14bd 0x133c3434a758076 0x29fe32183230c5a) (w 0x1fc2540c7f10fe6 0x133c41d4a8385e2 0x2a1e2dd85f2950b 0x293a544c4f90a1d))) (q (q (w 0xe3c28a4a4f82ee 0x2f423c4a8b8716 0x1cf438a86b10ea6 0x2a3e08982aa951b) (w 0xe3c5264a918c6a 0x2a5638587749527 0x19043394a9794aa 0x1a4c3f74a9985f2)) (q (w 0x1a7441c4a9b8d1e 0x20ea54dca9b0fe6 0x2a6c41b87f10d2e 0x2a761c7850e9537) (w 0x29d254fc5bb0d11 0xfdc20c4aa189f2 0x2a9634787fe9547 0x200a553c2f7065d)))) (q (q (q (w 0x15bc3324aa9899e 0x1bf435c80f49557 0x2ab628984f90346 0x129c27183ab0cdd) (w 0x2ac62bf8656955f 0x217c559c2f9065d 0x29a40b18ab5955e 0x2ac4522846708de)) (q (w 0x25044014ab78c72 0x2aee28285fc9573 0x243c32b4abd8ca6 0x28ae13a8a2a921f) (w 0x48c0768ab90fc5 0x2ae60df8ab714d6 0x2af2533ca670ff9 0x1ad4197890f0586))) (q (q (w 0x1ca4236846f0696 0x29c06586c90d9a 0x58c1128123024a 0x79c0df81771572) (w 0x2962065c46d04fe 0x299c1554729814e 0x299e401862d04ea 0x299a55cc02f001d)) (q (w 0xcba533c32f05ee 0x1c0438c8abf860a 0x18f45368a669583 0x292450380ad1582) (w 0x70a561c0ed02c6 0xc02d8a5f155a 0x297e0b18a491586 0x29b2533c11314cd))))) (q (q (q (q (w 0x2a45608a670c7a 0x48c08f805b14b2 0x2924236827f14be 0x2adc112822f02c6) (w 0x32e51f8a510196 0x235e2bf88d71561 0x32e3fd80cb14d1 0x3a51fc1b10555)) (q (w 0x6c0e14a4981ae 0x299e0f4865c94bf 0x1a1c34685bb0d51 0x5dc02d81c6955b) (w 0x2b0605685fc956f 0x32e53480cb0665 0x32a561c1630fc5 0xbdc33940cb94d6))) (q (q (w 0x2b1630d843094d7 0x19c2563c385080d 0xf940504ac98c82 0x1dcc2c14acb811e) (w 0x1dfc2da4acd8e72 0x2b4623684e0959f 0x1962065c76d0195 0x32c3fb4ad38c76)) (q (w 0x89411787088197 0x2b5e17d833095ab 0x2b662df81b10a81 0x1a1a56dc4d10701) (w 0x190c34782ef1142 0x2b7e1fb843695bb 0x78a570ca9910bd 0xc2c4e743198632)))) (q (q (q (w 0xc2c4de4ae38d2e 0x26f634b82570496 0xd62572c07b0141 0x2b9e20a84170732) (w 0x2ba620385090ca9 0x287c465821d13b1 0x16fc2a34aeb85de 0x1a0c308853e95db)) (q (w 0x2bc619289ce95df 0x2bce25384a10e71 0x2bd625384a10e79 0x21c257bc4cd0701) (w 0x118c2704af98226 0x2bf61eb84e495f7 0x95e12b824b03c5 0x28257fc615051d))) (q (q (w 0x8742e74b01849a 0x3a50fca1f1196 0x9d457c4b0387fe 0x163c24a8854960b) (w 0x93404680a0960f 0x170c19286849613 0x260618f89809617 0xe02586c0870139)) (q (w 0xef42e84b0f874a 0x2c4e15787c49623 0x78a58aca770661 0xd8a58bc253048e) (w 0x1cac3b94b19807e 0x73a58dc583069a 0xe9c2974b1d80a6 0x9ac2fe4b1f8756)))))))) (q (q (q (q (q (q (q (w 0x2c8e11a83329643 0x10b2592c1a50545 0x15944f44b27898a 0xd24061840c93d3) (w 0x1a342d18530881b 0x2ca632c86370bee 0x160a595c3c306dd 0x3ca596c6b50ed6)) (q (w 0xa82597c0070dae 0x86c04a4b3181da 0xdfc25b815902ae 0x2cce3178924812b) (w 0x108259ac69b0cc9 0x122c2094b37893a 0x2cee2c486649673 0xcd218ac62f0629))) (q (q (w 0x2cf616c89c704ae 0x256259fc139001d 0x256634c8311136a 0x26f25a0c3b906d9) (w 0x21ea4dec62b0b76 0x263243dc43d0202 0x41c218498d8086 0x1f142ac87c89687)) (q (w 0x2d160d782a08f8b 0x249218ac6930629 0x1a7459e4b478d26 0x2d26031800e967b) (w 0x264e173899312b9 0x2d2e21883c106dd 0x4ca5a6c069001d 0x2ba25a7c12f0082)))) (q (q (q (w 0x1c8c1a64ae98c72 0x148c3464b518d56 0x2d4e2a989ac8a47 0x146a291c6150a45) (w 0x216a5aac58d031a 0x13f428d4b5788da 0x364034812a96b3 0x268610e89a096b7)) (q (w 0x4245aec10f001d 0x2d861fb843296bf 0x23c25b1c04b036d 0x102216bc2d704aa) (w 0xec41db4b65818a 0x1a24109895c8763 0x17aa1dbc8f1062e 0x228434486871342))) (q (q (w 0x221e21c888696cf 0x2d825b4c0e5133d 0x15342884b6b822a 0x3944fe4b6d89f2) (w 0x5460a8814c93fb 0x10225b7ca670665 0xb420a4b718896 0x170c3444b738822)) (q (w 0x2dde10f815c96eb 0x10fc4304b798d12 0x2dee1f684f090c3 0x2df631585bb0d05) (w 0x21661fb843b10b1 0x1a224a3c4b9128d 0x10ca5bfc5c1097e 0x130c3444b818c62))))) (q (q (q (q (w 0x170426886889707 0x2e1e377817e970b 0x2c2a5c4c6211389 0xf042194b8b8c86) (w 0x58c2704b8d8862 0x2e46037812a971f 0x2e4e20a8399082d 0x10c25cac2390661)) (q (w 0x10ba5cbc42d009a 0x44421b4b9986d2 0x2e762c4851a9737 0x23ca5cfc0dd0259) (w 0xda421b4ba182c2 0x2e9607e8b9e9747 0x2cea5d3c3cf09bd 0x184c5cb4b3b8c3e))) (q (q (w 0x169443e4ba98c12 0x2eb6014814c9757 0x10525d7c05d0249 0x4145cc4bb187f6) (w 0x7fe0ff859e9733 0x11825d9c4fd0a3d 0x13b25dac4b50c92 0x7f42cf4bb78922)) (q (w 0x2eee1fe8b969773 0x2925dec23b0bb9 0x2e2a5dfc3eb00fe 0x1a3c5754b8b8d1e) (w 0x2f060b6851c95d7 0x10b25e1c5c50bd9 0x11b42034bc586de 0x2f2617b82aa978f)))) (q (q (q (w 0x10c25e5c3fd0861 0xaaa5e6c3fd098e 0x18bc30d8bcf8646 0x2f4e0b2833297a3) (w 0x2cf25eac6350555 0x1a3c3324bd7856a 0x2f6630f86430b12 0xa82495c62f1255)) (q (w 0x18842084bdb8622 0x1a4442a44118916 0x6ac1534bdd8916 0x38c314828e97bf) (w 0x24fe31a893e81c7 0x2f8613a8627051d 0x64a5f1c6f90345 0x4fc05b41f783ee))) (q (q (w 0x4fe3178bce816f 0x2f3e157818917c1 0x2c0a5f2c24d1225 0x18c4217843106d6) (w 0x2f9e06c800e9607 0x2fa6248807f0299 0x93a5f5c2130ba1 0x91c2f6424f8486)) (q (w 0xa8a5f6c8df0b7e 0x18ac29f4bef8c66 0xe3c225837897e3 0x2fd6017819297e7) (w 0x14bc299820b0341 0x2fe627e878497ef 0x2fee05f80c70d75 0x1af61fd80d70d79)))))) (q (q (q (q (q (w 0xc62599c8a11665 0xa825fec66503fa 0x1dec1424bff81fe 0x18b41fe8b268ef7) (w 0x3f607e812c964f 0x2cba600c441025d 0xa14144826f003e 0x10f42174c03880a)) (q (w 0x16642904c05820e 0x2fe62b18bf8980f 0xe3c55e81eb1659 0x1972604c6590cae) (w 0xf2c2e74c0b83d6 0x302c1414c0d843e 0x25f630a897c9817 0xad434c895d1326))) (q (q (w 0xe9c1b249938c5e 0x30462528422981f 0x1062609c3910bdd 0x3ac4ed4c15930a) (w 0x26944db4c178c52 0x260631989809833 0x69460dc31f0541 0x307e24e8422983b)) (q (w 0x6c44b44c218d1a 0x16ec315892492d3 0x2f4e11f8bd29847 0x10da612c39b06ad) (w 0x10c2613c68d0c26 0x12943374c298c26 0x11b42044c2b8c72 0x30be2c18656985b)))) (q (q (q (w 0x22ca576c1a715d9 0xf0c1b648b38622 0x19c0954c318a82 0x168c2ec4c338206) (w 0x30de08c8426986b 0x2634618cc310f09 0x30ee13d82a29873 0x30f603086c513f5)) (q (w 0x251261fc6130831 0xeec27a49458172 0x310e31f85fc9883 0x2e3a622c38708f1) (w 0xe9c46c4b8f894a 0x25a63198968988f 0xa84624c0ed0845 0x153c4dc4c4b894a))) (q (q (w 0x313601783569373 0x313e2c783e70be9 0xfdc31084391389 0x314631b8686938b) (w 0x7fa629c2b512dd 0x1a3c61141ff8742 0x277615789dc9847 0x2a8262ac54f12c1)) (q (w 0x18ac4f44aa18a9e 0x2dae31a8b6a93d3 0x30ca576c56515d9 0x120c3b14c57856e) (w 0x15362a688b08ec7 0x29ba458c54f14f5 0xab44ca4c5988e2 0x2b763178adc932b))))) (q (q (q (q (w 0x28c250fc62d143d 0x79c46b4a318ab2 0x2d9e3178b6691af 0x2fb2556c62b1559) (w 0x2403b4bed8aca 0x77c134407580ea 0xdec1f9407784ce 0x182c2a3426787ea)) (q (w 0xe1c56342698a86 0xfd62388ac687e7 0xde22a1c62d15d5 0x144a2a3c46508d6) (w 0x1ef2563c4f902ea 0x256c3d34aeb9316 0x2b1e2a78ac698b7 0xa1a62eca770381))) (q (q (w 0x15c0e14c5f82fa 0x1a444654c61833e 0x2dee34a8b7a98c7 0x3132632c7490ee5) (w 0x3bc2124c678732 0x31ae22184ee98d3 0x1c22636c62f14b9 0x9b433786b70b5a)) (q (w 0x143414385f904de 0xc3c5154c6f8aea 0x2c461098b109457 0x31c6321862f0c39) (w 0x11fe23f848f0701 0x1f7c3da89bb1075 0x31ce0778422891f 0x31d603381a903a1)))) (q (q (q (w 0x3bc466c35d1199 0x12ba63bc4230842 0x143a63cc7130eb2 0x3ac5244c7b8ae6) (w 0x31f623484069493 0x31fe35d8b5106f2 0x320623888ff080d 0x320e35586c90191)) (q (w 0x602642c2bb1801 0x277c3ff4c8783ce 0x322e2e482689913 0x1522646c5c90d19) (w 0x1ffa4aac62b12aa 0x31042774c8f87b6 0x18b425d84369883 0xf9c24884f09923))) (q (q (w 0xc3c15982a09927 0x80c10585dc992b 0x104621c8410992f 0x283a64cc31712bd) (w 0x326e2ec85dd03d2 0x253a591c15f1645 0x7ec18c494f864a 0x5640ab814d0436)) (q (w 0x12c027842e8437 0xe342ba885e8097 0x19ba64ec5130a22 0xd9264fc63f0952) (w 0x12ac42f4ca18e6e 0x9b44214ca38952 0xfa41f183809087 0x329e3488c6c994b))))))) (q (q (q (q (q (q (w 0x32a630186170831 0x32ae271838709c1 0x1d4a656c2b70f69 0x682622cc450e2a) (w 0x217a657c6b70dfa 0xa9a11aca53046a 0x158c2a04cb1908e 0x78a659c4fd0356)) (q (w 0x185432382a7034a 0x1aac35f4cb58c12 0x1bca65bc0610d7f 0x4c265cc17f0d6e) (w 0x1be40d04cbb80de 0x12ac33a4cbd8e0a 0x33062528674997f 0x121e24d84870701))) (q (q (w 0x10c2661c5fb0a61 0x33161ff8635021a 0x22ba663c175050d 0xac410a48af8c2a) (w 0x41c15a82a49993 0x24fa665c61b0c1a 0x1d34239493f820e 0xdbc2174ccd8e22)) (q (w 0x6c65c4ccf9606 0xa0a65cc283050a 0x29c6414cd182f6 0x128c24f873c99a7) (w 0x335e10385b499ab 0xa8444781a511cd 0x37c158899e91cf 0x336e450868c99b3)))) (q (q (q (w 0x305a5efc63317bd 0x3ac20c4c17855e 0x18cc6594cdd8c52 0x3386252884099bf) (w 0x4ba671c04506d9 0x15842a04ce581ba 0x1cf4399836499cf 0x2e6e1b58b9a99d3)) (q (w 0xf72675c36d0a91 0x15e442f4a47948e 0xa8c5b182a499db 0x33be315868496c7) (w 0x1ab2650c6bb1941 0x18cc2a482ab06b6 0x146c5fa85188d5b 0x2d1e3158b4697eb))) (q (q (w 0x1092678c1070261 0x12342784cf3965e 0x10461fb841099eb 0x122c31083f716e5) (w 0x33de454843096e7 0x2ffa67cccd11979 0x9d41514bff856e 0x33f6080812a99f7)) (q (w 0xa8a67fc1130541 0x9bc4fa4d018c0e 0x5cc0e34d0384da 0x1afe35f805e9a0b) (w 0x1c12683c1630661 0x11a432a4d098dde 0x2fc5974d0b8c76 0x2cc617b8b309a1b))))) (q (q (q (q (w 0x217a687c8fb0b6d 0x11b44854d118b52 0x34560ba8b6c9a27 0x259a68bc6390cad) (w 0x5b41444d1988ce 0x33fe1878cfe9a37 0x217a68ec0c50815 0xdba68fc5750ae6)) (q (w 0xac0c94d218092 0x349613682829a47 0x349e25385af0cdd 0x123425e843909d9) (w 0x34ae29681c29a53 0x34b60b8822f038d 0xfec13e8109126d 0x3bc05e8120926f))) (q (q (w 0x5dc1a485129a5f 0x67c1b089b89a63 0x34d617c8ac89a67 0x71269bc3a70841) (w 0xe3c2724d398412 0x34f611d832c9a77 0x34fe31d844b0ca9 0x350621181190811)) (q (w 0x1384271846713f5 0x3bc07886ba9a87 0x351e31e86569a8b 0x161a6a4c50d0505) (w 0xabc41f4d4b8712 0x353e026836c9a9b 0x11da6a8c163065d 0xe2c38ac7150ea6)))) (q (q (q (w 0x355615988f09aa7 0x17626abc3870bbd 0xe1e2bb8655070e 0x26226acc5710bb1) (w 0x17624c4c6350226 0x1c226adc9fb0aee 0x5726aec2fb05f2 0x2a842124d5f8d16)) (q (w 0x358e302887a9ac3 0xde26b2c2390659 0xad44784d67875e 0x35ae24684129ad3) (w 0x32126b6c3ed0be1 0x17dc2984d6f81b6 0x35ce2d289531ae3 0xde257ec46f15f9))) (q (q (w 0x8342984d75893e 0x5945ca4d778412 0x35e61d785dc972b 0x1abc3988c0f06ca) (w 0x108c21080ef01e2 0x15c07881209af7 0x35fe01f81c49afb 0x10946c0c3650072)) (q (w 0x1c4c1bc87311a8a 0xecc1d485dc9b07 0x361e5b88d831b0b 0x334a4ebc15f13ad) (w 0x108c2108d89807a 0x4c0bb81c69b17 0xe2c6c38d7a9b1b 0x286a6bdc4090816)))))) (q (q (q (q (q (w 0x18fc64f85fd0b5a 0x1abc38986ff015a 0xf46c087310e6e 0x1cc469b8d788e63) (w 0x130c65347318842 0x35e667484249437 0x361e21183ad0849 0xcca6c7c1190665)) (q (w 0x101a6c8c1c5023a 0x176c1c48bf316a2 0x1aec6c8852d10d6 0x108c2128d8506c2) (w 0x8ec05e80c31b1e 0x364e1b0842490d7 0x177a6cacd450d76 0x101a6cbc3f50aee))) (q (q (w 0x1cb41bc834d0896 0x71401a84249b33 0x36760cf83611b37 0x5740238217036d) (w 0xcb26cfc13f0646 0x143a6d0c7070586 0x1cf41a3840717e6 0x108c21283ad089e)) (q (w 0x1ac46d085fd1b1e 0x2f40618d950d6e 0x101a6d1c4f91b3a 0x209254ec347153a) (w 0x16da6d2c82715ba 0x6ec4b089b9075e 0x1dd43bf8a551162 0x12a454c45b794ee)))) (q (q (q (w 0x25842d7870906f2 0x16dc52a88b10376 0x8bc6ca86b70eea 0x361a2dbcd33044a) (w 0xb0c39e832f0232 0x18f452085fd08d2 0x30c35b86b10e12 0x11342fe4a55817a)) (q (w 0x1d5c6d084771b4f 0x29f26d4cd950d6e 0x36541bc8c7706ba 0x217c2bf88b094fb) (w 0x259a0dec19d037a 0x6f44b081c102e2 0x13e431c85fd04e2 0x108c21283ad18f2))) (q (q (w 0x11a453e80ef1a5e 0x367a0decd3309f2 0xebc43c4d9f8986 0x36b625584211b57) (w 0x22c26b0c3611ac1 0x6fc5b883ad149a 0x3bc6978423084a 0xd24204838b0b6e)) (q (w 0x9c42fe4daf8816 0xeb4458894d0ca6 0x34bc2118425037e 0x36bc2348a7d01de) (w 0x10241c584f91a66 0x2536112840b0692 0x108c6c28b710e29 0x11da53ecda901de))))) (q (q (q (q (w 0x10846a28b710eae 0x1024205838b084a 0x36c61bb84769b5f 0x1bdc0d182090659) (w 0x4840e280f10d5e 0xd926d9c3491a5e 0x195a6dac47706ee 0x18f40e18db78a1a)) (q (w 0x1adc37b87090346 0x34bc09080f10d5e 0x36e6112822f0692 0x36ba6ddc2c30bf9) (w 0x351439b87571b6a 0x102c1c5812101e2 0x34bc6d44db58812 0x1024205838b04fe))) (q (q (w 0x256c1f684f49a5f 0x200434d8d2f1b53 0x118c2e9894d037a 0x110c1a484090716) (w 0x1fe42018117083a 0x34be69984f90816 0x1ffc11d81bd14f9 0x9fc27c8d331a5e)) (q (w 0x102c1a484090716 0x36d434d8da8837b 0x1fe420484631002 0x10846d5880294fb) (w 0xfb4276849d0986 0x118c6c18db312b6 0x34be23483490716 0x12dc260807f0701)))) (q (q (q (w 0xfb427680a51b07 0x8e46dc878f00a6 0x118c53e8d2f0446 0x107422183490812) (w 0x102c3fc8403022e 0x1ffc11d8d7a94fb 0x102c1a481bd14fa 0x29f66078420837b)) (q (w 0x28f44a68cd509c6 0x1cdc35884090716 0x47c07880ef1a8a 0x2536205834902c6) (w 0x8ec6bd883d0a8d 0x58c08f8d45129a 0x6f420583490812 0x25362618b7a837b))) (q (q (w 0x16da0dec1bd0f79 0x8ec117822514aa 0x13e46998a9d1b46 0x2f4061827f0b6f) (w 0x15c6bf4b7b837a 0x34be6a286bb084a 0x108c21283ad1b01 0x30c69787371b1e)) (q (w 0xbc44194d7b817a 0xc8c34a86889aff 0x20ec2dd84c31b47 0x36ce1918c229b53) (w 0x36a66bf82f11b51 0x20944138db31041 0x36d63828a991b52 0x12ac6dcccd71591))))))))) (q (q (q (q (q (q (q (q (w 0x36a46d24dbd9aba 0x36946de87049b4b 0x1adc3bf8db5093a 0x2f406186bb0d62) (w 0x36a6112822f0ba6 0x36d63bc8db90e09 0x335c54e85f70ce1 0x1c4a6dcc77f06f2)) (q (w 0xb1c3bb85fb153a 0x4dc56486410b6a 0x4de6dc86e50e16 0xeb41948da50952) (w 0x108c2128123093a 0x2f46d480f100ae 0x35ec112822f0ba6 0x17dc28286568dcb))) (q (q (w 0x1bdc0d18a550386 0x30c08d80f10d5e 0x2a76112822f017a 0x1cf438284691481) (w 0x2b4e2348ad29b4b 0xca4569813718f1 0x328409bc0570246 0x2a742118425075a)) (q (w 0x2f406186e518b2 0x35ec112822f0ba6 0x20dc62c8a9c8dcb 0x208c41c84c3194e) (w 0x363c56a823b1532 0x30c21180f10d6e 0xbc441b4ca7817a 0x2dec3728d7b0476)))) (q (q (q (w 0x2a746c74da9837a 0x4dc3584a9d98b2 0x8ec11782251b4a 0x2a7421283ad1af6) (w 0x2f40618da918b2 0x6f45bd86e5194e 0x2f406185b6826f 0xe9c232873c8b6f)) (q (w 0x138c2108cab09c2 0x151c1f984e48dcb 0x1ac437284a319aa 0xfce0b180f11a8a) (w 0x48c25180571941 0x58c1f98423084a 0x30c13f81370b6e 0x4de3de81bd017a))) (q (q (w 0x1fca0dec3ad1941 0x1c1a2dbc7e91436 0x18cc5154a9d8586 0x68a515c8330fe2) (w 0x2dee0e181c70406 0x329e24084910701 0x36bc3a683ad0e21 0x102c1c58b7108ee)) (q (w 0x35142a34d7b8812 0x1364251811f1b4b 0xfc0e14da98812 0x3c402b84251b5f) (w 0xb8c09b87e29b73 0x36f62498c6a826f 0x1d3423b4dbf8d3e 0x370e0778b509b83))))) (q (q (q (q (w 0x371e1c58dc581e2 0x1dac6e4c63d185d 0x11a4388885f1b97 0x373e13a813e9b9b) (w 0x19d46e68dd19076 0x14b411d822f0652 0x70c0e38199033a 0x2d4400b801f14f2)) (q (w 0x11da6e9c38b06ba 0xd9438083771a8e 0x1d0c3a787350b06 0x1bdc37e823b045e) (w 0x2dec0e381630406 0x5c00f8a790386 0x1f8c1788dd31b8e 0x1084204840b0716))) (q (q (w 0x108c07880ef01da 0x7140eb81a28e87 0x371e5bd8c870302 0x1adc54c8ad51b1d) (w 0xcaa6e9c0ef01e2 0x6040ec81d7060a 0x18f4640432b990e 0x2b541788dd114aa)) (q (w 0x6640ce852b045e 0x374c19581c3038e 0x1c643798dc70fc6 0x46c35786b70dee) (w 0x9fc3a180c30232 0x3c407780ed026e 0xcae17184210846 0x5ac11e82311b99)))) (q (q (q (w 0x1fcc25583790dd6 0x1fa43f882751b3e 0xbc4292820309b2 0x1c446e68dc082d7) (w 0x1ad44ff82c68e87 0x195c2c1876b0dba 0x14bc6e885fb0bee 0xca43a183b30956)) (q (w 0xbc40b5823b045e 0x66426c841f01da 0x7c0e381c30406 0xe2c6e18a79002e) (w 0x4dc2058b711afa 0x1fca0b5c32b0812 0xbc46e842c79b9e 0x8bc2c187011a8e))) (q (q (w 0x1c4c25582c70476 0x5ac5bd86f70e9e 0x70c101819901da 0x370c00b801f038e) (w 0x2dc46be84090716 0xb8c20581370656 0xeb402d88d482d7 0xe2c0b584250242)) (q (w 0x4dc204840b16e2 0x8bc6e4416b8656 0xb1c4358d8f15aa 0xecc25585350332) (w 0x3b466a8d9908ee 0x1d343b986b10d76 0x1adc3798dc70d56 0x30c05e86af0dee)))))) (q (q (q (q (q (w 0x46c225827f01e2 0x2acc56a46dd883e 0x27fe5418d8f10d7 0xdcc238846b095e) (w 0x464195844b0dba 0x2f435786b70eb2 0x4dc078816b0186 0x12bc47489fe8dbb)) (q (w 0x1abc35b87590232 0xe141c684e501e2 0x101c6e2837306ea 0x30c19581370dba) (w 0xb8c0b58119017a 0x1aec6438db88dbb 0x3a4ffc6f51a5e 0x11c45414d2f8322))) (q (q (w 0x14b43384a8386f2 0x2b5419481c30c82 0xcb26e0c6f3190e 0x368429585fd0cd6) (w 0x1adc6508dc1038a 0x1bbc6da4dc1875a 0x89464383290476 0xd846dc8d8103ce)) (q (w 0x10941d681231b82 0xcba6c0c9ff0e6e 0x14ac2fe4db59aba 0xcc46c88da10cd6) (w 0x47435b8ca110d6 0x2a0c6c0cd8100ae 0x2f44ff8761095e 0xeb413f81370186)))) (q (q (q (w 0xcac22586dd084a 0x10941d6854702d6 0x2f436e89ff0656 0x9fc09b816b0186) (w 0x12bc1ba8d989507 0x10941d68d809b23 0xeb46c880c3017a 0x2f44ff8761084a)) (q (w 0x1b7419587e30186 0x360613f813702d6 0x190c3f78c350d19 0x1fc256ec62f15ba) (w 0xe1424e8add0cba 0xde41918407071a 0x27fc21283ad0fe6 0x5ac06180bd0dba))) (q (q (w 0x1294541827f026e 0xcae6c0832b093e 0x58c27283850699 0x27fc3968d810656) (w 0x4dc0b580c3017a 0x4de541840704fe 0x5ae0e18c870389 0x2d4209bc2e3026d)) (q (w 0x4dc3de432b8716 0x1b7600b8b50826f 0x4841d6801711a9 0x5c09249ff884a) (w 0x10246d484d91507 0x5d41444add8816 0x18cc3178834986b 0x286c3f04d81854e))))) (q (q (q (q (w 0x1f7a6c8c7df0fae 0x30d43e84d9985d6 0x102c1c58b511b43 0x108c07880ef0812) (w 0x36e606287d09b53 0x14b45bd4da99b52 0x21e41d7885e9b83 0x371e1ae885e9b8b)) (q (w 0x102c00f82890fa1 0x36a609b8da90186 0x27fe6be8dc313fd 0x27fa6d0c1371b41) (w 0x1024205838b16e2 0x1c1a4ffcda91b42 0xb9c4e747078d6e 0x18e464083789b43))) (q (q (w 0x36e26d4c4a90956 0x1f424ffc9ff026e 0x102c00f8289026e 0x1f3a09bc9ff0186) (w 0x1bfc6e049ff85d6 0x37060e183791936 0xa226e1c3a709c5 0x58c2724dcf803e)) (q (w 0x374e0bd82889ba3 0x19cc33a844d1acd 0x374c6a286b71aba 0x3bc1c580c50692) (w 0x4dc3de4d6781e2 0x21041068dc49bab 0x1cc42da4dc590f2 0xd9439a877d15aa)))) (q (q (q (w 0x2cbc05685fd09f2 0x2a643398c9f05f6 0x1f8c1bb8421007a 0xe2c2118dd5089a) (w 0xbc43da47318692 0x18e45588dc48efb 0x1e8c3d28a990efa 0x1024205838b0842)) (q (w 0xa9431987fc9b8b 0x268a6ebc2b104ea 0xbdc6eb4dd98562 0x1c541d7835d197e) (w 0x108c210838b01da 0x2b45368364997f 0xde439e86bb0e66 0xf443c8639075e))) (q (q (w 0x29b465f87d094db 0xe2c6ea87311b8a 0xd2421184210812 0x1df43d147318816) (w 0x17241928924997f 0x1a546354dc58c56 0x37766ea87a69bb7 0x209a6efca1b1005)) (q (w 0x354c2044de19376 0xac44db4de38816 0x108c076880305da 0x1cc63988ddd0fa2) (w 0x1cc44dbc2e30fa1 0xd9429485fc8e63 0x37961bb844d193e 0x1cbc3a88de788ee))))))) (q (q (q (q (q (q (w 0xd3405687230e4e 0x108401e838b16a2 0x34ac674472f8846 0xebc46a8017003e) (w 0x371a3a8c46910f2 0x1c1438181a31bca 0x2b5439a87010dee 0x80c3f18a99045e)) (q (w 0x5c00f81c70386 0xf41c5872f0006 0xe2c3a884230842 0x1cbe2118421007a) (w 0x36446f08ddf091d 0x22ae15888aa8ea3 0x3ca6e3c6431675 0x1cbc3a84de18d72))) (q (q (w 0xac413a8c188ea3 0x1fac3f9862701b6 0x6040e04c198f9e 0xcb418281d70412) (w 0x1bd42fe863d15aa 0x1cb4395871709f6 0xd341ae80ad0e46 0xf41c588d516a2)) (q (w 0x1d0e23487429bd3 0x1d3e3a78dc90e01 0x1d0c1ae8b7b0dee 0x70c101822f0476) (w 0xe2c00b801f038e 0x3b460c8de91b93 0x1cbc3a88469007a 0x108c21084090816)))) (q (q (q (w 0x1cbe6ea87310f4e 0x17f437a852b02d5 0xd34056844d0e5a 0xf41c58b5111aa) (w 0x26d64da89108ea3 0x26d434f86a1106d 0xb9441242b98572 0x8f41ee42b98572)) (q (w 0x1f4211ec1c71b82 0x1c443a2823d0572 0x7c0e1852d193e 0xf41c580ed0ea2) (w 0x8f6210835d0846 0x11342fe8529193d 0x5c36e88d5015a 0xf41c5835d047a))) (q (q (w 0x28aa11ec4230842 0x8f43e8832705ca 0x2f6a11ec42301da 0x1cac1a642b9856a) (w 0xb946c846f38de6 0xd9211ec23d091e 0x2354399801f1a56 0xf443c83af0e7a)) (q (w 0x25623a8c4230842 0xb8c3eb87e1056a 0xe2c076875112b3 0x375411e84690846) (w 0xebc43c89588ea3 0x11a43a8801711aa 0x37543d3872f047a 0x1024205838b01da))))) (q (q (q (q (w 0x8f639884230842 0x1cbe1ae819d10bd 0x123a398cbe30e09 0xc079448f85e2) (w 0xe2c2a388d50db6 0x11b452846db88ca 0xc4415247518fa2 0xc3c3af4959856a)) (q (w 0x10243a8823c936b 0x35cc4d488ac847b 0x26a60da85448ea3 0x182431b8a6b0549) (w 0x297e0098a5e9457 0x2f6e009801b038d 0x2b525f1c2b10f69 0xf40538bdb1bc2))) (q (q (w 0x37543f18a99165e 0x108401e823d014e 0x9d44554c198846 0x1ffc4a6878e9157) (w 0x8e411d88030ff2 0x1f8c2318d8b17b6 0xb8c11e8dd51832 0xebc2ec494d84fe)) (q (w 0xf45974c19874e 0x1c12695c4230842 0x746c44227844e 0x362621184070842) (w 0x253413f823d1baa 0x37060b78288929b 0xde26f0c0c71a19 0x19cc1d78de98c7e)))) (q (q (q (w 0x7a40e34deb8cea 0xc6618f83189bdb 0xebc38a4def8ebe 0x37c633986750c7e) (w 0x34326f9c1730511 0x31c2118421007a 0x25364a687d09a1b 0x34ac6fac26f0509)) (q (w 0x16b433a4d2b9be6 0x34ae6868d2a9bef 0x34aa6fcc16f0505 0x1424a6c94d1baa) (w 0xebc39c4dfb810e 0x17e4490866f153a 0x10d441e8b7a953b 0x3cc36986d70e26))) (q (q (w 0x6c2038a1708d6 0xf46c58013003a 0x8f421180a70842 0x33a211ec94d1baa) (w 0x8f24a6c46b08ca 0x2fc211ecdd51a56 0x285e2b085bb09fa 0x34ae40f8a1b105d)) (q (w 0xf846c5c3e70701 0x37fe31789589bfb 0xaaa700c7390e81 0xbac3f44e038c5e) (w 0x8cc11487049c0b 0x381e1c785868467 0x382623884690e79 0x89a705c8a11c05)))))) (q (q (q (q (q (w 0x124c3fc42278462 0x80c35f81c28463 0x89e3588705044e 0x9026d8c3731b61) (w 0x89c0e0409b8136 0x16040f6422793ea 0x9060538b2e83db 0xcae204832b0815)) (q (w 0x160630f86630a41 0x101c331c38d0cb9 0x31fe3588e0918fe 0x3782706c5f90ca9) (w 0x1faa707c421007a 0x1a3c6364e1185d6 0x30342e488de9c27 0x3856191815d0d1a))) (q (q (w 0x16ec7018047036d 0x1a1c34486150b86 0x346c4ea4e178c5e 0x127470949d58b12) (w 0xc8c70b815c9c27 0x19141c04e1781fe 0x36c270dc3e11c33 0x292c3b984a30eaa)) (q (w 0x2dc46e08a8b0b0a 0x16160ba84090eca 0x31b2525c0391b5d 0x3fc70a4daf893a) (w 0x384c3d98db18c5e 0x70a70ac49d0c86 0x38544004e1d806a 0x387270acdd5047a)))) (q (q (q (w 0x292e52584250076 0x235270ace151005 0x8e40b34e1d818e 0x5bc6ae832d065e) (w 0x2cec70d84f09c3f 0x1fe434d87fb0462 0x387670e83831c37 0xe0c11e849d1c35)) (q (w 0x127470e84070e2a 0x129425484ab1bc6 0x20043ff8e15047a 0xde45458a6e9c37) (w 0x292c06380bf0d76 0x12ac70d81750b0a 0x161611e8e150952 0x20e441189930fdd))) (q (q (w 0x1a846294a6f8f66 0x177c26b87149c2b 0x2dc46e0838b141e 0x8ec6c284090816) (w 0x386e1c685de9b83 0x355e38a838f1aad 0x7da70eca1b0f6d 0x190c6d841f7804e)) (q (w 0x174c6ef87ad104e 0x112c6ab4db1893a 0x36c44004d579b0a 0x27ec70d83789b63) (w 0x177c1c68a0e9c37 0x292c0b7833309b6 0x8ec6c28e1b17f6 0xcca70dc49f1b82))))) (q (q (q (q (w 0x8ec70d840709b2 0x2ef4336832c9c37 0x387c5254e218476 0xde439c86eb17f6) (w 0x101c2548e21070a 0x370470d8d571b62 0x8f46ea823b1b0a 0xc4451246eb8b0a)) (q (w 0x18544ac4a258c5e 0x16de17585b692b3 0x1fc43da89931049 0x1fca2dbc5b71076) (w 0x190c4954db185d6 0x168c24e8db11b83 0x25643464e1b9936 0x1ed4188862f01fe))) (q (q (w 0x168c70d883b0fe2 0x127423584d71936 0x386e10f88de92b3 0x19ec3d280ff02ba) (w 0x37066368dc10d26 0x387e0cc80530389 0x36c624e8dc11b61 0xad46e0c0ff1801)) (q (w 0x2e46d887f10f6a 0x128c24f89590812 0x107420185b709aa 0x1bac2c2823d1baa) (w 0x12a42558de28b6f 0x25662db823d094a 0x31c25584a911a9 0x35a434f8dc09b63)))) (q (q (q (w 0x36fc3d64d69856a 0x35a61118d689b7f 0x36c41c2838d0bbe 0x36c605c841d0806) (w 0x36c42038d691aad 0x256405c87e31b7e 0x12746ea841d0806 0x16dc11e84a50dd6)) (q (w 0x26fc0e245b78b0a 0x2e4095805300d2 0x9ac13e800f050a 0x85c0db8633054a) (w 0xa840ae8199008e 0x1ed407f82b5061e 0x375437585b70fe2 0x16142e9823d093a))) (q (q (w 0x2fcc13786ba8b6f 0x102c3b282870692 0x33ca375c1750812 0xd241378959875a) (w 0x5d420582870dd6 0x89e13682268dd7 0x22c422785fd0aea 0xeb4650837909f2)) (q (w 0x31c1a38b2f084a 0x292c3758bfb017e 0x335423b49bf82ea 0x26fc2038a8b0896) (w 0x2fc5fd86b10eae 0x5d452586eb018e 0x8f46ea85850b6e 0x16de17587e28b0b)))))))) (q (q (q (q (q (q (q (w 0x11c4142826f16a1 0x30ba4dfc40b0812 0x1cac39387730466 0xd401d81c5069a) (w 0x9b446a83ad084a 0xa14525816f0bf2 0x2dc42048471137e 0x2d424dfcdf30816)) (q (w 0x17e4202865b071a 0x2fc06382811496 0x1ac44ac8e088cb7 0x256605f80c71496) (w 0x26fc140865b080e 0x13f42dd8ce68cb7 0xc443434c2f8c56 0xdcc63f4ce78c5e))) (q (q (w 0x31c5fd872d069a 0x1f8a63fc9bf017e 0x160c32e4cf399ce 0x1dcc2fe863d0466) (w 0x1c8c395872709f6 0xec0e28535069a 0xeb41d98425006a 0x5bc20280c718f2)) (q (w 0x216c56986631496 0x26fc32d840518fe 0x8ce6ea823d0b0a 0x127c32e838d11a9) (w 0x31c20282330946 0x8ce11e8585137e 0x13ee1d680f30849 0x2fec00383790dae)))) (q (q (q (w 0x3732391c0bf018e 0x1cae23882250476 0x1cac1968d5d095d 0x11b439c87130eb2) (w 0x2afa395c4710896 0x774374871d02ce 0x1cec3b746e98e12 0x351c2fe8abf8b06)) (q (w 0x8e411286e90c7a 0xd401d81c50a6a 0xecc2558425177a 0x11b439583ad0752) (w 0xd844e1472b88e2 0x195c39d8583033e 0x1d6425786390bfa 0x382439c87130ee6))) (q (q (w 0x67e238844b08da 0x12be2fe8abf0cad 0x1d663f4869719cd 0x18dc3ac869519e5) (w 0x28523acca6f095e 0x1b8438287738602 0x194c2fe873b0e36 0x14d43ac85d90452)) (q (w 0xd401d8803038a 0xea41d984ab084a 0x1c8c395819f075a 0x112c238895902de) (w 0x196c119840708da 0x12746ea89bf017e 0x89a0cfc585047a 0x13e445885fd0afe))))) (q (q (q (q (w 0xddc22784251942 0x31c05f8723165e 0x5d462c8a4b0dd6 0x161411e8dd5033e) (w 0x89e63587ac833f 0x5aa119c43516f5 0x109401a803b0de6 0x23542c2c001075a)) (q (w 0x26ec3d6465b8002 0x1cae00e88d48dd7 0x1f4239dc6110a31 0x67c400875985e2) (w 0x1e944dd87f292b3 0x270e2b08518937f 0x270a50ac23b0bbd 0x19444ac49c389fa))) (q (q (w 0x198c39549598372 0xec01a816a94df 0x1c4437883ad084a 0x406486c90d9a) (w 0xeb46744abf800a 0x13ea63fc241084a 0x1bdc37e87130d72 0xc009801b16f6)) (q (w 0x196227dcabf18fe 0x1bc464346fd889e 0x320c3668a4b1b3a 0x6e409b819f0192) (w 0x11b45378bc68de3 0x6e411e849f0946 0x1614120842494df 0x1f422c2c373075a)))) (q (q (q (w 0x6e40cf8c7f94d2 0x1f5c3758826990f 0x9d41768b668dd7 0xede34c83b699e7) (w 0x25726abc10f0541 0xc3c150815d042e 0x8f43318c789ad3 0x1bf40dc840714de)) (q (w 0x742c281b9047a 0x67c11e8137080e 0xeb463c45858372 0x67c6698d9d884a) (w 0x8f42258a6f026e 0x1b4a6d8c4710372 0x1094369c0f30e9e 0x8bc11d8743075a))) (q (q (w 0x36c40018bdb044a 0x16142258471157e 0x6e409b819f047a 0x7022c2ca6f190e) (w 0x357411c88ed1812 0x21f402f82fb05f2 0x17f4295852902d6 0x1bc466980a9084a)) (q (w 0x13ec2558739157e 0x67c25486391902 0x16146d486c50dea 0x6e4643823d026e) (w 0x8bc11d874282d7 0x101c0b58bdb044a 0x12ac2548a6f0e56 0x161431c8c81047a)))))) (q (q (q (q (q (w 0x1ba20b5c1b9190e 0x60227dc2250472 0x1cc22c2c1c10de6 0x13ec19685850412) (w 0x195a257c4af0c7a 0x12bc29785f71636 0x1c64392834c895f 0x75c117832d060a)) (q (w 0x2cbc05684af03b2 0xea41d98425177a 0x67c32d8c79075a 0x8f45b8840b026e) (w 0x5ac2048471185a 0x1b4a257c1b9190e 0x1094112822f0476 0x7c00b8dc9038e))) (q (q (w 0x102c32d8c2d0006 0x5ac5b8840908e2 0x4dc11e819f190e 0x12ac46a45858372) (w 0x2dc42058585095e 0x5ac2048471047a 0x1cac203416b8372 0x256440044af8812)) (q (w 0x317442f416b82d6 0x1cbc62e45858e5e 0xeb42c28ce88cb7 0x15fc5258cd3084a) (w 0x196432e863d0a1a 0x4dc0cf823d15a6 0x101c1a48c590372 0x1b16204858582d6)))) (q (q (q (w 0x26a369c44b18f1 0x9cc03c816903b6 0x2af4363870f0dce 0x71436486cd0d96) (w 0xec01a80c91496 0xed421280a70482 0x15fc36983ad0752 0x1c6c3b940798ae2)) (q (w 0x1bdc37c86df0e02 0x17ec27c820316f6 0x6c6c68d3114be 0x1e400180010026) (w 0x112c48786530afe 0x5ac2368471047a 0x10140dc8137033e 0x29c6ce40798d8a))) (q (q (w 0x82c104887c8137 0x17f427c8ce882d3 0x1405380a9084a 0x13e45bd43b58c72) (w 0x4009801b1a62 0x1b441da86c78192 0x1e42558da90dfe 0x5ac238823d0896)) (q (w 0x1b140dc8137033e 0x9c432d870880f3 0x1444329857f0bfa 0x194c50943b589f2) (w 0x1f4417189be8ca7 0x196e0dc8137033e 0x109432b850d0769 0x1b3627c85fd015a))))) (q (q (q (q (w 0x109405686530cad 0x143668ce90da3 0x292a366c7390c72 0x1b3435d86df9b6e) (w 0x196c25586391b52 0x11c403c840b0692 0x6e411e86c50896 0x1614616407982d6)) (q (w 0x66c6cd458588da 0x1c4435a8ad5075a 0x32464186c90d9e 0x14442fb86568193) (w 0x1ecc34a82268337 0x1a5470b42278f6e 0x89c6eb87e10fba 0x18f427d832d05ee))) (q (q (w 0x66c0b885070bfa 0x3b405686530626 0xecc2128d590dd6 0x100c36983ad0752) (w 0x12740cf8137083a 0x16140dc8c59047a 0x5ac03c86c508c6 0x14346a384fa8ca7)) (q (w 0xd45258d2d038a 0xeb42128b2f0076 0x4dc1a4865318f2 0x112c2c2816b18b2) (w 0x6e411e80790d8a 0xed455e850e89f7 0x112c04d465389f2 0x1b2c37c86c68137)))) (q (q (q (w 0x4c11986d68cb7 0x4e5258c8301e6 0x2af40b38a63065d 0x76c0e2890f0472) (w 0x320c064803b006a 0xc4c009801b02e2 0x38241d683b3084a 0x102c04d865b0dce)) (q (w 0x316409b819f09f6 0x1b14225858502d6 0x4e0dc823d00f2 0x1439c83b519d1) (w 0x35e200dc6390da2 0x19c413880ad12ce 0x5c42838d5d0bfa 0x12ac39c86390036))) (q (q (w 0x8f4225816b18b2 0x33a200dc0050372 0x29c05484250ca6 0x1ce4002801b0816) (w 0x112c0b58c590956 0x1e411e80130d8a 0x1b7c358401b8372 0x6c32d840b0692)) (q (w 0x4c25586390e7a 0x67c11e86c50896 0x6e40b58c59026e 0x6e2fc86568027) (w 0x6c412685bf12fd 0x26e17887a280f3 0x67c3e8801314a1 0xbbc5b340138372))))))) (q (q (q (q (q (q (w 0x2a615882750d22 0xde2064c2f10fad 0x101c05e83471b2a 0xc4a09bc40d0812) (w 0xd1c63c83ad0766 0x9746aa4167880e 0xd0c325824e82d7 0x1eb4439869919ce)) (q (w 0x1f5c15983b6833f 0xc3c0cf8409018a 0x1e920cfcddd0026 0x1eda0edc7cf16ca) (w 0x2572119c7e116ca 0x1a641a1823d8486 0xed615982718622 0x34fc63c83a9145d))) (q (q (w 0xaf43de440d8ae2 0x744e8865c89f7 0x1a242e1895c8b0b 0x33b2329c3170d2e) (w 0x1974100863d071a 0x1ecc32dc95d0cb2 0x1ad63da8bc70ca6 0x2f1c32985850fb9)) (q (w 0x127c35a80c50fbe 0x8ca2c2c49d0946 0x8cc2c2849d033e 0x1274329419f85c6) (w 0x1616569865a85c7 0x16120cfc19f0811 0x1f0a2c2c4070946 0xb8c3e485851326)))) (q (q (q (w 0x67c00987cd0f96 0x3dc036800e85c7 0x11040978133169e 0x107426a80b90806) (w 0x16160cf82e3057a 0x3b409783b70881 0xe3463c83ad084a 0x101c32c865d089e)) (q (w 0x127415e841d0806 0x194c1db88248ca7 0x2e42c282bd093a 0x14720cfc19f05c6) (w 0xb8e2b381850b1a 0x1f8c204819f1005 0xede19188e6833f 0xc8c43886150d0d))) (q (q (w 0x5722c2c62f01fe 0xc8c4388b910a46 0x148e3178c5701fe 0x93a0cfc2eb033d) (w 0x194e349888505b2 0x4c3de465b857a 0x271c12783348d6b 0x67c3f142d985b2)) (q (w 0xcd61928b74833f 0x1ebc362cd610f61 0x1b260628bfb0d8f 0x1b2e1938aad0fa2) (w 0x1e8c3ed80bd1b29 0x1b3e5b787088d9b 0x2352368cdd10f4d 0x1a342d187fd12c2))))) (q (q (q (q (w 0x185459285ea8da7 0x7446a84ff0d96 0x1b5e1c283790c5e 0x18444f486c90d99) (w 0xde436b82e30d96 0x1aa400e8345070a 0x127419186d1064e 0x1024203849f0946)) (q (w 0x1b4a364c4d51bba 0x6640d281ab10fe 0x18bc13a83850546 0x1b2436884db154e) (w 0x2e424f84a3093a 0x37742048407003a 0x1b3e52086ce8d93 0x1c8a369c2af1bb9))) (q (q (w 0x27a436680c50d8e 0x7424e86cb0c22 0x2352363c3270d52 0xe141bc86c709fe) (w 0x101c00e849f0946 0x1b4c20483231bba 0x1b1e36886c909aa 0x1b1a364ca7517ed)) (q (w 0x5fa365c19f1376 0x302c37786cd8a1a 0xe342fc8cd50506 0x1f2c3dc865d0cb2) (w 0xccc102832e8da3 0x148c36846cf8d9e 0x2e424e80130d96 0x1b1c2048407003a)))) (q (q (q (w 0x9fc44946cb833e 0x1b5c15b86d08daf 0x4c2038409003a 0x1b1e0cf86c70d96) (w 0x48c35d80390849 0x1b2e0b180bd1a8a 0x1ed236fc5f90505 0x1ba636586e78cb2)) (q (w 0xe146408dd10f69 0x1a1c31b86e906f2 0x1024203801d0646 0x128c24e85850c5e) (w 0x1616363819f093e 0xde2369c2b10da5 0x746e886cb070a 0x3212374c409080e))) (q (q (w 0x16143e687b701fe 0x4c20e84030da6 0x1ba420480b909aa 0x1bc60cf84a3093e) (w 0x1b3c5c881650f3d 0x16143db883b01fe 0x128c24f86e90172 0x102400e86f10da2)) (q (w 0x1b3e009819f080e 0xc8c363862f18a1 0x1ba424e87b70dce 0x1b1e0cf84a3093e) (w 0x1b3c41d86630e71 0x1b4436382b70b0a 0x1024203801d0de2 0x161600984a3093e)))))) (q (q (q (q (q (w 0x20d2363c5631765 0x1cb41a6816710e2 0x10940768d4517be 0x742c28c79075a) (w 0x1b4c13a8409080e 0x101c6ee87a70cc6 0x4c4dd87cc82cf 0x1ffc34a8cf28d9f)) (q (w 0x28e42c2849d0ff2 0x20ba368c8030da6 0x1b3c5e786d11376 0x59e0b384090172) (w 0x59a367c109001d 0x3143eb41678dfa 0x352432e46d18f5a 0x1bc637387a30bf2))) (q (q (w 0xc8c0d589e70555 0xc4c07687dd0fb6 0xea41d984251ab2 0x1bc40628c79075a) (w 0x10242038585068e 0x59c119862f1bba 0x14742b187b08de3 0xeb41d9816d0a5e)) (q (w 0x197463c856f0506 0x1e8c3d785f90bee 0x101c1a285850dce 0x1bf63788ddd02ce) (w 0xeb421280f116a1 0x161437e80bd18f2 0x1bc42048407003a 0x1b9a2c2c4070cc6)))) (q (q (q (w 0x10242c2844f1b72 0x1b7c32c444f82ce 0x1974331c50d0b0b 0x148c3f046f18fa2) (w 0x102405c8167093a 0x113e22786b5056e 0x302c14186f302fd 0x19741c686590bf2)) (q (w 0x740b386f1089e 0x59e0098409080e 0xc8c15181a51225 0x1f2c227c2750c5e) (w 0x1b4c0b3883b0026 0x1ed465685228de3 0x1f7c20480b9018a 0x59c3e5883b0de2))) (q (q (w 0x1ba20b3c49d0026 0x59a374c4a3093e 0x162428e46f185e2 0x30340ae46f38ace) (w 0x1c3e1928b788dfb 0x1994446839509e1 0x18ac1928c8c8e37 0x1cae19288de8e47)) (q (w 0x1cb6321860b0d1a 0x1d3e321872311bd 0x1a323b9c2b70a45 0x3fc191815d1c36) (w 0x18bc321849d10ff 0x2972374c6e90f4e 0x18bc20486d10d22 0x4c3b987c291ab))))) (q (q (q (q (w 0x102450d80b9093a 0x67c24e86e911aa 0x37020cfc6f102ce 0x2cfa374c2b709aa) (w 0x3fc095821b00da 0x209c2498c5711ab 0xadc20480b90dd2 0x1bc40cf87cd0466)) (q (w 0x4c20e840302ce 0x30c3654167893a 0x8ce2278ddc833f 0x45c24746cb8da6) (w 0x123e0b3846d0d96 0x6640d585351041 0xc8c1d683b30546 0x112c238862f18f2))) (q (q (w 0x1f0c369827502ce 0x2092365c48f0026 0x1b2e24786cb05e2 0x112c43880ed1b39) (w 0x9d4369816708e2 0x1bc607684248dd3 0x3772247c48f0dd1 0x2a600987cb0152)) (q (w 0x123c05486d3089d 0x2a63e8849d0d96 0x53c46f82450139 0x272227c07b029a) (w 0x154091448f811a 0x1b2e081888a80ab 0x1ba60b3846d0ff1 0x168c3a786c51935)))) (q (q (q (w 0x190c347868d0f66 0x2fec3da8c6d0646 0x18bc26b849d018a 0x112c23584a30a8e) (w 0x3272362c0a902ce 0x140c116828704da 0x326c2ec85dd0a1a 0x1a3c2d187a50f66)) (q (w 0x31b4191868d0d26 0x102c56e87b50c86 0x1b1431784a3093a 0x59c22584d708d6) (w 0x373c6bd45038152 0x1eb436886c58816 0x1ba4054827f0a06 0x32b429187ca8a07))) (q (q (w 0x1ac2291c1170f96 0x1b4620583491bea 0x148c365827d17cd 0x32b407f832310e2) (w 0x21fa291c1170f96 0x140c29186430c5e 0x140e009849d0dd2 0x1ba63d2887304e1)) (q (w 0x21c409f81c90a39 0xa14144826b02da 0x10342ec87eb0ade 0xecc1d483b50fde) (w 0x376c26a844b18f2 0x1ba4062840b068a 0x1274009841d0806 0x377428180a908c6)))))))))) (q (q (q (w 0x1094076816708e2 0x112c2388c79075a 0x72628184d502ce 0x20c0358ca50149) (w 0x2340f1800f0702 0x4ec09c813d010e 0x5740ac82230f0e 0x89c1918d85047e)) (q (w 0x20e1d284d5093a 0x14340f586ed02fd 0x17e400f86570d56 0x3bc68e82850512) (w 0x89e00980c501e2 0x72421280ed0106 0x10742018c79075a 0x1354054844b08c6))) (q (w 0x59c2388ddd0a06 0x2a406286c48107 0x1ed20e4c50309aa 0x140c04181c91c3a) (w 0x107 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(9,57180443811881),(13,8389492787),(37,999917878961823879),(42,144128933447737351),(57,756695457309204614),(58,92369178460297),(59,1080969475564830864),(60,132506654728337),(65,77074629378141751620591701),(66,108313439240333),(74,8302021206160155213958),(77,139098421887000),(84,77073670048365778582544436),(91,8080619758073133826195),(100,139103254085684),(101,8412530502476195242009),(113,7859141737249454194841),(126,972861642084778119),(155,255046176864339887379362463769),(159,140199679279254),(168,1004423673317326988),(179,4649047933169030586453),(180,69827377356839),(181,140753663172777),(202,604183654732200676539210301577),(205,563009334029361188),(207,123616244115806033954414613),(222,3763563672035219521540),(237,7084360455806452932672),(238,220455974060076),(246,7383104138712563448949296232431628),(249,9445818464106941382829),(251,98967322140813),(255,138554573168781),(266,1107986675551035542),(269,999920073891299476),(275,37782769177584393678692375),(280,16980353120),(281,77075810217486837420318805),(282,2271852729299684337512623165022254),(286,12953460905),(288,108099036849946628),(295,106115355779241),(298,106115355779217),(299,132504104681649),(307,131956429430928),(308,1071984270166769830),(312,1148541612991119529),(313,1751932144374407186),(336,104465954029718),(340,382835107532316694),(348,1148524018992881814),(355,7084364967106554347584),(360,9076897086833086128283),(361,192970331111500),(363,140750441873553),(364,1153060605781278889),(369,1085493417432424617),(384,174830805057599),(385,508960089911697440),(388,12953575596),(389,140200686117036),(393,495453140528439366),(394,140204712665272),(396,1564844),(405,3689731631706561101828),(410,1153061708514443439),(415,54429382639636),(444,224306412503116),(451,4612235519711716900941),(472,38387453479846891496267846),(474,140202833617065),(475,1148519071593341078),(505,240186664894179631766821814276),(506,68725181653069),(520,1139534415213011140),(521,990910679573102740),(525,9261364524272049627284),(535,999917878962077846),(538,3285287),(551,626464157034160845534719443077),(558,9371954918370892693659),(575,139103322218702),(579,16980353230),(583,792729751416569992),(599,3689763195391356551244),(600,4649007398023202455628),(637,106115288473640),(641,77077285709288365796024405),(654,1062977070777794724),(657,9408974506754028044328),(673,9408979020803647135925),(675,1837521980522930254),(678,572019281996062790),(704,9335083949871347564708),(706,68725651185700),(713,633898146676441616215547707565),(731,2072640),(757,140204578291884),(809,1148557006153908393),(813,1148557006153785497),(817,4612176966318283071541),(836,1153061708313116862),(837,113260906021007),(854,589329282504707858800415850583),(855,216055242866692),(856,218254266122244),(857,122058542899350),(858,92365956767829),(859,222652312633348),(860,3318039),(861,224851335888900),(862,959366236768223379),(863,885524789128048197636),(865,3318025),(867,9003051565391419875492),(868,88859885128367218314510359),(869,855785095612801159),(870,88255606532848564664836100),(871,10134536324),(872,14647169704820549517318),(873,833265443845890133),(874,3252503),(875,101716973527080),(876,833250047998459944),(877,2028481148843450010019420191252486),(878,3689691126247949672454),(879,8254824484),(882,14610258207224705490976),(883,1134990677169111064),(885,1008875592206417944),(887,3252517),(888,10134151238),(889,9335137994714465509540),(890,3350821),(892,3252519),(893,8744567407048492089396),(894,8855513642150263242902),(895,3350823),(896,216057927548972),(897,1787960941393371154),(898,217707194990636),(899,2140056527769685770244),(900,222105241501740),(901,224854020571180),(902,33852284393686771224117264),(903,1153061707238989974),(904,213861052039244),(905,216060075294796),(906,4575224926977527496780),(907,3187007),(909,5192923331761572848961158962200796),(911,3350847),(912,12953395335),(913,1148555359436914863),(914,3219781),(915,3252549),(916,3099287204209620992004),(917,17114833087),(918,1148557009174159582),(919,2089311044680134223620899460161575),(920,3763397025106856566790),(921,3252551),(922,3318087),(924,222657145061452),(925,9261364533069216522436),(926,217709342736460),(927,224307217989731),(928,222108194734179),(929,20771459311631945009433520053399437356),(932,3318097),(936,55616122297514336965156958),(938,3318109),(940,2072628),(942,3318111),(943,1040435979876663446),(945,9445872508950864920789),(946,3984965149811403989012),(947,3984965149812410720297),(948,468429891147571241),(950,15301681193),(952,3285357),(953,1148539962112811156),(957,1955562061586669551620),(958,99516003876888),(960,1955562061588078952454),(961,1044962122311188646),(962,1044962122311188649),(994,1080989266169634856),(1054,56631359103055),(1055,1107989974287294614),(1056,69827377741886),(1057,46733204037657),(1058,9408812373322977894598),(1059,1071984270166614182),(1060,572024230469492798),(1061,1153061708313116883),(1062,455607273861237448418565857374),(1063,123710025089228),(1064,1013422079700615318),(1065,633901773527669423100053332116),(1066,9445881522748330311893),(1067,9408839395470833500310),(1068,140202162692249),(1069,8523849820),(1070,10268893316),(1071,3320765255823988736044),(1072,8302025742199402438809),(1073,936832844864536709),(1074,9408852909568586088641),(1075,9445881516150925017260),(1076,119307280056404),(1077,14905541204447410331680),(1078,119307280056406),(1079,140200081932438),(1080,140200082030742),(1081,101709120864280),(1082,968378385838784662),(1083,7084378484500895105047),(1084,69827377872990),(1085,1108009217821393049),(1086,69827377872958),(1088,1026943867390058592),(1089,117108257234996),(1090,1153061705292906672),(1091,9003024538847128756372),(1092,1148522370933604502),(1094,633901773896676373164203933900),(1095,1148519071996018838),(1096,1139529467276443796),(1097,101715093651496),(1098,1841985443277717510),(1099,105015844151461),(1100,945853788350218387),(1101,115458788458643),(1102,14295416979),(1103,855785096015585430),(1104,17114325164),(1105,14429986997),(1106,1013428677844189334),(1107,69825498669118),(1108,116010826121366),(1109,1148517421923115158),(1110,572019281996005438),(1111,1153060608667254963),(1112,59380540940324),(1113,9445881516148374569129),(1114,77380587593332631719485609),(1115,968375086901149846),(1116,127007486173270),(1117,84122639843460),(1118,10268876934),(1119,62126769307665),(1120,972878684850552965),(1121,76775054650753708889129102),(1122,74357940935341591244529842),(1123,201766424133708),(1124,33854018585810625662386222),(1125,9445881522749001547998),(1126,255042852133805447216663412740),(1127,2140029502323630850052),(1128,623995533130310267332200071364),(1129,16980025518),(1130,67103500384759601836490886),(1131,563007134804353069),(1132,69825498636358),(1133,16980336855),(1134,936861432166858888),(1135,2072750),(1136,9076897063741395484820),(1137,3837377660034230853670),(1138,4169419059958408093734),(1139,9408695262687685582998),(1140,69827377856604),(1141,76473634987712128990462130),(1142,68727664943149),(1143,1581247),(1144,140750441873584),(1145,508960090515308561),(1146,130300517498972),(1147,131956697178221),(1148,184665178586136593),(1149,201764276387884),(1150,83015275585556),(1151,563017029805252677),(1152,32946549349750620708782124),(1153,1040433780048076967),(1154,125350030385157),(1155,8254824468),(1156,68725651185684),(1157,563000536660877337),(1158,15503515688),(1159,563009334029361220),(1160,12953493678),(1161,1482926),(1162,1126021967399051474),(1163,140202498285778),(1164,382835108740366361),(1165,79172421296209),(1166,9335097462319832473764),(1167,13221142548),(1168,69825297104947),(1169,13826097307),(1170,9445881522749001547966),(1171,314473646348514927369418973228),(1172,8560320698775009263749),(1173,140204511707358),(1174,238708374114467845),(1175,936845491127328910),(1176,8389361715),(1177,1107989974287040563),(1178,8892267487367984693388),(1179,1745043),(1180,1148553160883421371),(1181,72543814246061062355009672),(1182,1135012671294636187),(1183,999917878962200729),(1184,140200686035094),(1185,35736879628305),(1186,990910679572062229),(1187,8302025743849005637831),(1188,9002984003701568995476),(1189,486445941139071012),(1190,30831187487404843432730630),(1191,1148539964663128218),(1192,936845491261546632),(1193,572024230469492830),(1194,77077544414117043620905126),(1195,633897844481704544926036197520),(1197,79167588868105),(1198,1581230),(1199,9445881521099733999806),(1200,495453140528439334),(1201,1107994922089595015),(1202,1144046262788087982),(1203,38387490413869084560539692),(1204,1071984270167023791),(1205,73752444818694071368491141),(1206,16174817457),(1207,140753663172792),(1208,9445818456959444779215),(1209,1153045214162247888),(1210,9445818456959042117839),(1211,68727664943205),(1212,9076838540034976899143),(1213,972878684850667653),(1214,9445863504498644156591),(1215,1071953480082833553),(1216,127005942497455),(1217,131400163344478),(1218,14832099453),(1219,1148524020201046182),(1220,123709958054101),(1221,15435898921),(1222,9076843046387410083975),(1223,122604070346814),(1224,572025879736934494),(1226,140753663172789),(1227,131956697014313),(1228,12953575605),(1229,9261364533069014925476),(1230,999903582626168977),(1231,8449437547608159715461),(1232,1108016912322150575),(1233,1040435979876737174),(1234,9002839869819446468756),(1235,9408852906269715611798),(1236,9076843046387410583687),(1237,77380661380311127124476073),(1238,4685981960860727042096),(1239,9408965512753543889007),(1240,9076897086833086128306),(1241,122058140147862),(1242,1040437629144105110),(1243,1581108),(1244,56631627399206),(1245,17114243225),(1246,1148550411634352305),(1247,864790642713690136),(1248,131951059410985),(1249,9003096605238333579460),(1250,1139534415213011092),(1251,16980123822),(1252,8855473082259450224692),(1253,9076870068535266418886),(1254,106115221471382),(1255,77380661402831873436532908),(1256,37783101318059662709923844),(1257,16106987561),(1258,633901773564567414845756317716),(1259,508942496181723153),(1260,9445881518899099713708),(1261,73751264213560905203613829),(1262,1139510222869659781),(1263,15301746793),(1264,131956831232101),(1265,117112149426308),(1266,348491185633614272747359012979740235178194),(1269,55528894382121),(1270,9003002017000365129797),(1271,563012082606710825),(1272,1747442840008957956),(1273,140204712845505),(1274,31131979875570177766735876),(1275,9445881522749001416894),(1276,752158315597078564),(1277,1837530776884428881),(1278,12147925126),(1279,139100301033524),(1280,123315119582654135588864081),(1281,4169459613798752714829),(1282,119860458823823),(1283,387322213545590788),(1284,567488191557648428),(1285,62126769381408),(1286,14429888659),(1287,37480722248671019093557292),(1288,123315119582646988293447712),(1290,4169450606598088564777),(1291,1148550411634647238),(1292,572010485097603104),(1293,17114833121),(1294,1153061709319692478),(1295,633902378470248625024578281678),(1296,4575211414528975290444),(1297,34155991781788153232621605),(1298,140204712902849),(1299,15090008677071349866542),(1300,792728651904958600),(1301,9261094285200233324638),(1302,67708037221178442230464662),(1304,563012082607079492),(1305,563003285440167968),(1306,69827377897573),(1307,68726725288021),(1309,175375997321260),(1310,53330676416537),(1311,9076838520244573429910),(1312,8389361723),(1313,9408965508355497582782),(1314,69827176046639),(1315,3542180230654153293840),(1316,117110136283270),(1317,468422192754098183),(1318,37480832969667857997201457),(1319,3984965149810598518789),(1321,4132476041012858945552),(1322,170157468268197705247493073479826606825478),(1323,3099395315889445421062),(1324,3099287203109908037636),(1325,9408979023553701462238),(1327,468396903785209861),(1328,9408979020803647135934),(1329,2324523968508660645906),(1330,14429642884),(1331,68725651152941),(1332,1482816),(1333,105011884277854),(1334,2576175535202428827431022421532676),(1336,14942367147398458343440),(1337,1004420927289540672),(1338,468430992672219143),(1339,468430992873758767),(1340,382828510462550021),(1341,486445941273698340),(1342,12027736554903505084422),(1343,140754603188439),(1344,9445701345220748083264),(1345,310765968152494085),(1346,1135029716073300092),(1347,77380661380308928101482672),(1348,486445941273698372),(1349,468429892825489444),(1350,2515249074903823188992562502352900),(1351,1108003718585270438),(1352,118210252128422),(1353,37480832969669508069965873),(1354,200664764760108),(1355,307042983687456031321362907180),(1356,69825297129531),(1357,1157494381789184064),(1358,314465183056003779485535461394),(1359,9445881516150925017278),(1360,56631627014151),(1361,9003002018100078477460),(1362,141304359002224),(1363,12818325536),(1364,14967038078),(1365,9445872513900345000045),(1366,631425591586592153365460287678),(1367,572024229395554336),(1368,68727664844845),(1369,69823350923296),(1370,2576168106353119658525710400978976),(1371,3837377657284981891077),(1372,108312969494662),(1373,549499084701319205),(1376,67076786151443),(1377,105559626096665),(1378,9076798002144061317270),(1379,463926291520200745),(1380,69826370846779),(1381,1085481321462112396),(1382,33853944789827131569438764),(1383,15053047628335000698926),(1384,563003286044188704),(1385,8389353557),(1386,1819489987478298665),(1387,571992890025566240),(1388,9076883579334148505775),(1389,140202699604172),(1391,9076798001594171441302),(1392,314465183056012789434441646124),(1393,9408947495606255362220),(1394,936845489248256133),(1395,73752887684684622807072900),(1396,4686036002406786629717),(1397,15436415081),(1398,9076883578782177681577),(1399,633902378211985201893505482950),(1400,77380661402831873436410028),(1401,1824027674583752780),(1402,1783495277937418316),(1403,122610177990860),(1404,140202162454706),(1405,121502545199136),(1406,563003284902903825),(1407,9261364504478491115668),(1408,8892267488467496321164),(1409,8523395679932774531204),(1410,140202162454709),(1411,9445881522748665798861),(1412,1085481871150817420),(1413,9445881521099734130863),(1414,792713258406576263),(1415,14631403599),(1416,1144046262788169905),(1417,1026922432013565992),(1418,31435871794158843363450912),(1419,132503634845865),(1420,1468220762757849127),(1421,33853944789819434383802372),(1422,8560081976655523119113),(1423,468430992672694351),(1424,12013486178),(1425,35737148006417),(1426,9076653869361316356265),(1427,1148538315999994054),(1428,5172623582532897679568863211782182),(1429,131407076188294),(1430,33853944789819433645621292),(1431,108099036648620036),(1432,101166210342935),(1433,1153061709319880876),(1434,76473782561672966145056988),(1435,14965989446),(1436,9335065929974743072916),(1437,9445872513900143747292),(1438,139104395731128),(1440,117661771554950),(1441,9076798002144061571225),(1442,855785096015429767),(1443,9408979019154983493822),(1444,689131017068421252),(1445,609136020532996765652402487430),(1446,689131017068421254),(1447,972878684850651271),(1448,3689691126247949647876),(1449,572019282331623472),(1450,73753367372096930460377261),(1451,69827377766485),(1452,9003074085041173471396),(1453,828746454143213701),(1454,10134634628),(1455,1237124),(1456,9076770979996407218326),(1457,74357424264358696855126184),(1458,50583239565337),(1460,1031425481885761669),(1461,972895731307823239),(1462,508966138433806372),(1463,563000535318634528),(1464,52232909922324),(1465,9335065929974877429893),(1467,1076482369484349590),(1469,88859885123832280323784710),(1470,9445881521099398504670),(1471,9445881516150522241214),(1472,8523368657784919343254),(1473,1153061708313141438),(1474,1153061708514320574),(1475,14647165178680061501444),(1476,9335065929974743187604),(1477,1148557009711145135),(1478,9076770979996205965462),(1479,4685909894469454929945),(1481,9002984002601856114836),(1482,436884902143926289),(1483,9076798002144061571207),(1484,8191327264457945718919),(1485,9076838537839242788999),(1486,76473561187228334476247204),(1487,972894627769270408),(1488,508960090515251217),(1489,74357129229057803783684231),(1490,972894627769155719),(1491,114905475432540),(1492,1130525566757953671),(1493,572025879736934462),(1494,990900230252822661),(1495,184665178586120209),(1496,9003002018649833898131),(1498,9408852908469007302810),(1499,1013431976446263501),(1500,138554573168844),(1501,9076798003793396162695),(1502,4169459613797343305769),(1503,1085480221950484616),(1504,1062977070777794597),(1505,77380144848956864486310063),(1506,609136020754362200886062203014),(1507,68725986992196),(1508,1107983376009314367),(1509,9076798003793396162710),(1510,1108005919353659542),(1511,125906229469332),(1512,140201893871766),(1513,62128917061649),(1514,968378385436033174),(1515,139104395731097),(1516,1148557009375502556),(1517,468400752277233669),(1518,1148557009039925461),(1519,1040432680939102358),(1520,1031425481885646996),(1521,1135008823070654488),(1522,132503299301521),(1524,1013422626436186257),(1525,1144046262788145329),(1526,9445872508952005894313),(1527,1040435979876712614),(1528,9408911461862038323398),(1529,1837528577726980174),(1530,604186074354943536044875022504),(1531,88859885128367218314510342),(1532,127008962560169),(1533,1842018980395655174),(1534,77380587633871626241040558),(1535,104464947396761),(1536,67707742059747067812823188),(1537,28110661563310171893194758),(1538,1013431976379072665),(1539,73752924623204367514050724),(1541,563000534513369133),(1542,131957436235919),(1543,1468229559052197894),(1544,69825498636310),(1545,72846562344937562689806512),(1546,73752334255331463746543741),(1547,959366238378991749),(1548,508966138500735047),(1549,101166815166614),(1550,101166815191190),(1551,14965989398),(1552,77078245480485827631570966),(1553,1148557009375518910),(1554,130306356584580),(1555,631423777755100336306609701014),(1556,9261373532570816012438),(1557,572025879535558743),(1558,68725986992148),(1559,1148550411634647206),(1560,609136625549358436971187585158),(1561,828755250437587079),(1562,55528894308372),(1563,3468379737510098706453),(1564,609136625549358436971187585161),(1565,1107989974488645798),(1566,2292152472784079615701248995540996),(1567,9261364524271848161428),(1568,1153045214430691535),(1569,69825565777970),(1570,37480131907821365780660300),(1571,572010484829134927),(1572,10134208599),(1573,7010591501609054511191),(1574,116561924366501),(1575,77380587593332632860598448),(1577,140753663172761),(1578,60480052568102),(1579,92919001415815),(1580,68726255427661),(1581,83572547723273),(1583,454892702778163205),(1584,3837386660635610390535),(1585,9408979023553500029150),(1586,2990417),(1587,121510263562405),(1588,47833453633555),(1589,77379554490089514397761688),(1590,140754603188446),(1591,21103786615272209530562675806100832260),(1592,9408979022453182972082),(1593,51682885181459),(1594,8560118005452407775367),(1595,255044061170355068633245335556),(1596,4649011904371877331020),(1597,4169432590551519699012),(1598,68725584339012),(1599,524340),(1600,68727664713805),(1604,16107995241),(1605,9408884439712303276198),(1607,131947905556497),(1608,9408852905719624155286),(1609,1153054010859307213),(1610,106114214838422),(1611,508963937866604583),(1612,9445881521099733999809),(1615,69826371084375),(1616,3763487110841554223108),(1617,38386900045993434027507756),(1618,123709689569425),(1619,15101305038),(1620,1022438075987951764),(1621,53332622811168),(1623,1697280620208058318852),(1624,74357719601440899483353238),(1625,1108016365720871081),(1626,9335183005970116976790),(1627,1475820599486753849348),(1628,30225101070441715888963590),(1629,7969822195092963901585),(1630,2140029502325107515398),(1631,83571205636120),(1632,572017632325853246),(1633,495453140528029734),(1634,122060287959187),(1635,454892702778335252),(1636,1107985025880760470),(1637,968389931314954393),(1638,3542193746401240399948),(1639,67103352950438941372235908),(1640,55528894382125),(1641,1918569482702643314692),(1643,13503521126143398363185),(1644,1031423832416788613),(1645,9408965512754617893036),(1646,8117526774614708363397),(1647,130857387729065),(1648,572025878663061566),(1649,117661570228361),(1650,972894629849669782),(1652,3763541157889266212870),(1653,609138438938087858917432672390),(1654,309519165997544756920166334510),(1655,9445881521099197178046),(1656,972895729361297544),(1658,1153045214564884688),(1659,74357129233564150646751382),(1660,250081419315611304738689441798),(1661,1107989974287294630),(1662,968375085223280776),(1663,118210453504166),(1664,1108020211259736230),(1665,31131795439656287464644612),(1666,3837161484502867968005),(1667,436884902143983641),(1668,161082346160172),(1669,68726725238869),(1670,3468379745757778083861),(1671,38085295888475773427105836),(1672,279808000370424894123485380652),(1673,563003285439946777),(1674,4169450606049741938729),(1675,8523849836),(1676,2576175538225075449395465706487852),(1677,11073396756),(1678,46733808017433),(1679,34156176249234388490338350),(1680,126457663250575),(1681,810742502202318997),(1682,3959857188),(1683,572024229798355023),(1684,123709488275664),(1685,1139536058506838112),(1686,3837377666631099293704),(1687,1031423831544316038),(1689,463926292795170823),(1690,69826370871355),(1691,51682885640271),(1692,3837206520499544596488),(1693,490945691066671136),(1694,62126769553449),(1696,3468402264857574121497),(1697,15053106176229332729888),(1698,1842020078028251140),(1699,8389492795),(1701,13429788191944442781740),(1702,1107989974085869718),(1703,117661570228375),(1704,53330676531225),(1705,4575224926977527496773),(1706,140750441808041),(1707,104465954029703),(1708,4612194985665400447056),(1709,1010196855158192875277879296077),(1710,1819524072808636460),(1711,8191282214715092287632),(1713,1108020213608800409),(1714,35738288988177),(1715,1416234809803246058619917554695154723790725143),(1716,122058744201366),(1717,1013428677709955220),(1718,77380144857966263972266129),(1719,67707742059745419619147926),(1720,554003234286264358),(1721,4685981958661636603942),(1722,15052980065543490486348),(1723,468430992672546863),(1726,391835709247488007),(1727,126455984914534),(1728,6789203551128319410278),(1729,123710024589453),(1730,508963938873499696),(1731,5839118358),(1732,28413151353713248478363669),(1733,1085491219885859022),(1735,292760365736058901),(1736,810717210481524788),(1737,56630687481863),(1738,15089900570886466060292),(1739,4612194982365590298672),(1740,106114952691764),(1743,9408875429213171417238),(1744,77380661402831873436557502),(1745,1148550412104376542),(1746,240188478356786131135161884676),(1747,53882311630898),(1748,15053115190025522962517),(1749,572025878461669447),(1750,69827377684559),(1751,140754603188319),(1753,140204713058535),(1754,1819524072808480800),(1757,67076786479163),(1758,77380587521269540526391448),(1761,436900846203625504),(1762,1153061709319823535),(1763,9445881522748665929948),(1765,117270416693095596282044460),(1767,37936708091909),(1769,55528894341140),(1772,1040435979675181206),(1773,631422266118210474853545967768),(1774,756688307261988949),(1775,16980385918),(1776,3136185196506557620230),(1778,807175292440344976820114178054),(1779,473727223370947634273994358835967628296198),(1780,1837538475210555468),(1781,15053115172981817532478),(1782,4021858607171692167176),(1783,127005942448278),(1784,314474250221092894978391728190),(1786,3556933651),(1787,572019281391763503),(1788,29140413947945),(1789,7305658333200229924999),(1790,132506252427473),(1791,1148524019798188182),(1792,3763586205431351590988),(1793,1148522370530853014),(1794,139103254085696),(1795,13429788191944442880044),(1796,1783494178157273166),(1797,1148515773058433174),(1798,68726725247027),(1799,28412966877247718063005717),(1800,139103522553920),(1801,140204713058399),(1802,132506252222617),(1804,139105066926284),(1807,752176461297090601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72624e80b90ee5 0x724142826b10e1 0x109407687bd056e 0x112c0098c79075a) (w 0x11c4281808309aa 0x148a054c0a902ce 0x127400980a91436 0x20e40185030106)) (q (w 0x21da054c2b305b1 0x350459741679282 0x1084270801d007a 0x108c20480a7080e) (w 0x8cc6cc87ce8393 0x1f3a119c1c908da 0x8cc16cc6d30566 0x2a0c20542339bba))) (q (q (w 0x151a0cfc19f1a8a 0x10360cf84e3074e 0x108c2108cbf02c6 0x20c0e4846d0466) (w 0xc4417388e68393 0x31407688730467 0x37740098c2d0846 0x21cc32987b48a07)) (q (w 0x4c0ed850316ca 0x1ed20edc27f1bba 0x31da18ac7a5062a 0x6ac48c87ed003e) (w 0x8cc43b886f04d6 0x108c07680f10816 0x11946ee8315018a 0x7240ed846b08da)))) (q (q (q (w 0xacc3f141db8106 0x10220edcddd03b6 0x108c210803d1bc2 0x58c2068b648467) (w 0x76c21184210f4e 0x10220e4c0830392 0xc5608b81db9b12 0x100c20480b91801)) (q (w 0x108c07684d5083a 0x196c400440d857a 0x72435a840d08da 0x132456d440d8106) (w 0x103620687e28a07 0x1f7a0edc23303b5 0x3b420e87cb1ade 0x148e17887b88467))) (q (q (w 0x148c3e884d51add 0x4c23684d50466 0x108c076811703b6 0x100c20e81c90106) (w 0x148e043878a8467 0x20c0ed846d1001 0x23ca329c1c9022e 0x1b44372465b82ca)) (q (w 0x371c3c787fb02ca 0x11043ff8cbb0d1e 0x10742018e0f056e 0xf4076811709aa) (w 0x8cc21184630842 0x45c041840d03b6 0x76e35a86530392 0x11043c782b71975))))) (q (q (q (q (w 0x3b426a841d0806 0x196c35a81c90846 0x726041840d03b6 0x108a0edc3b50f9d) (w 0x9d40b342338106 0x76c3eb416781da 0xb640e4823302ce 0x1c3c48841679bba)) (q (w 0x108c34c80ed0986 0x4c3e187bb0f72 0x8ce09c821a83b7 0x29a43e782710fad) (w 0x4c0b386d903b6 0x21c20b3c1c90106 0x8b452a41db84ea 0x17642ee87410af2))) (q (q (w 0xde41d383af1ab2 0x30c6a286b718ee 0x108c0778421007a 0x303c1d78d5885b3) (w 0x351463b873706f2 0x1084211803d0692 0x108c07681da876b 0x11420edc7d10106)) (q (w 0x365c16c440d8c76 0x35045b78705045a 0x1ac43708135081a 0x2904210803d0186) (w 0x194e21180ef0812 0x1f642fe84f90fb5 0x1a2417186370b76 0x1f7434a89cf12be)))) (q (q (q (w 0x194c06183450e0e 0xf420484071482 0x108c26180ef0842 0x3c0af85228ca7) (w 0xcac36e8011024a 0x1f7416c840b076a 0x5740ac8ddb0272 0x194c231847108d2)) (q (w 0x18bc6c884c30646 0x1b4c3d187d701de 0x108c0768421007a 0x20c20e840303b6) (w 0x59e6ee81670392 0x10742018d6f0f85 0x3c261823283b7 0x4ac033806d01da))) (q (q (w 0x1ad406d846301da 0x3b400981db0dae 0x3a0edc3150846 0x76c3e842d984fa) (w 0x59e04181c902ce 0xcaa0e4c1c90ff1 0x9bc00f86570a1a 0xa14144840b0bf2)) (q (w 0x19741c6834c83b7 0x89c6f081da862b 0x3146f041db807a 0x10841dac03d044f) (w 0x194e50d88008a47 0x724211842103b6 0x17b2041c08302ce 0x59e2b285bb04a6)))))) (q (q (q (q (q (w 0x151a041c0831005 0x67e0b184e1033e 0x2f7a0e4c08d013d 0x80446f41db84ea) (w 0x2f7c30c87848d57 0x35141d383788d8b 0x30c2718a191956 0x1442368c4a50232)) (q (w 0x6ac5f746d78ade 0x234c18c889e8db3 0x1a7e34f80a88dc3 0x17b2119c0f70465) (w 0x1f743ec86fb0ace 0x1ba63198cc88dcb 0x244c18c85ff1649 0x9d40c382ed051e))) (q (q (w 0x26945af86e08ddb 0x1aea370c62313ba 0x3a37dc0bd0186 0x43c08486b50dda) (w 0x26cc48946ed8da6 0x1b4c376849d0e1f 0x9d437087b48ddb 0x1d3e0ed8d7e8dc3)) (q (w 0xcca3b9c2f11059 0x16c43a147cb83ce 0x43c38747439756 0x1bb424e89fd0da6) (w 0x1c3e2d686708ddb 0xaec3fe80ff03b5 0x1f6e18c8bfe8fb3 0x269446987df834a)))) (q (q (q (w 0x200415d862304ea 0x1b5470486588c47 0x108401e863901e6 0xd74079c0830846) (w 0x108417887d91002 0x1b5621180a7022e 0x1ad23eccbcf0ff5 0x29b236ac6ed0daa)) (q (w 0x1f641a4862308d2 0x1024205838b0842 0x20c37684230daa 0x3512311c0db0d6a) (w 0x3cc23483790186 0x29c20386391902 0xebc04184230816 0x3ce041842110f2))) (q (q (w 0x13e46f28a930a1d 0x1cdc1ae8d8f109a 0x1bec6bf87070ee6 0x2f3c37081db0186) (w 0x108401e80ed1532 0x102c05380b9080e 0x188c35a86d30846 0x31fc37680f30106)) (q (w 0x1b56202865881e7 0x14a42fe80ad1539 0x1b54204846919d2 0x18e443c8c81075e) (w 0x20c2118421007a 0x13e462181368dab 0x2f3c3a7877306ba 0x2e401e80ed0482))))) (q (q (q (q (w 0x108400e84050da6 0x7438380830846 0xf454c86b5014e 0x20c63f84230842) (w 0x29e37680f30daa 0x9cc531876b03d9 0x327c4a985290bfa 0x1c5417d83290c7e)) (q (w 0xd743be81251be2 0xd2400f80190e9e 0x661c58a99002e 0x1c1c39b87571bcd) (w 0x108401e8a990d76 0x108400c86b4826f 0xe2c09b862301da 0x108c36a80a70812))) (q (q (w 0x3cc0418c7f0dda 0x254c31f87148033 0x1b4c00c413786ba 0x6407787a68033) (w 0x6637686230846 0x4920f6c3f3165d 0x7b400b87a702c6 0x29c00c87a701de)) (q (w 0x108401e862301e6 0x1f4463f86ed0846 0x2fe44b28cb28033 0x58c6e140a78c66) (w 0x237a079c421033e 0x178c134419f834e 0x315c15b88d483db 0x102c1f9c0b904e7)))) (q (q (q (w 0x188e2038463093a 0xcb235ac1eb0505 0x23b46ae86710baa 0x21f2369c6390cae) (w 0x335c19646d59aba 0x3143d346e18ce2 0x188c00c840b0ddb 0x1d3e1f084f08c47)) (q (w 0x188c3de47738d36 0x1a844b746238026 0xc6435981e28efb 0x1a8434d87f08fb3) (w 0xa242868742909b 0x1b4c33886e10cae 0x1f6c3f182f703ca 0x3c39086cb0352))) (q (q (w 0x18e413980d9019a 0xadc1c5840508c6 0x129424e80190e2a 0xe2c38987770e72) (w 0x20c25486230956 0x1c56522832c84e7 0xfca390c85b0105 0x1c8440084090462)) (q (w 0x9cc04184a5093a 0x12ac2548d5284e7 0x3a1f9c083094a 0x7c36640118022) (w 0x1b3632b828903d6 0x1b32390c5ad0bb5 0x18e46d486f5080a 0x4c04180190c46))))))) (q (q (q (q (q (q (w 0x1bd45b286e68deb 0x20c31c865104e6 0xfcc31146e78032 0x2d943d343f38dce) (w 0x6413983f30c47 0xfce18f88de84e7 0x2dda373c6190556 0x1e142a08965063e)) (q (w 0x4c13987bc8deb 0x31c3588e0884e7 0x1d0e2058407017e 0x101470486ef0d99) (w 0x21e41d787430c72 0x108c42d8421007a 0x9cc00c80830026 0x1fb434f88328d9b))) (q (q (w 0x159436247438356 0x108c291840a8d8b 0x300a291c2730032 0x108c210803d022e) (w 0x1dde29182730032 0x159c2c4861f0e75 0x373c195473b9676 0x10146b380ef0657)) (q (w 0xf46018873807a 0x108c21080190106 0x21344b7487784e6 0x1f8c159869f106e) (w 0x31bc60c8ca08d3f 0x1fb45fc87eb0692 0x6404187a501de 0x108c210803d06b6)))) (q (q (q (w 0x19040f2870a8f4b 0x19cc6f581e30b5a 0xbdc183830d0cea 0x1d0c3d282b30542) (w 0x1014041869f026e 0x108c07684d50716 0x82451341378842 0xd746b9895306f2)) (q (w 0x101404187a5115a 0x9cc21085230716 0x1c0438c82fc860f 0x9cc43b81368c83) (w 0x4de3bb85230d9a 0x19ba34fc17f050d 0xbac4004743920e 0x3a426c7e30f4b))) (q (q (w 0x21cc3d6487780ce 0x21cc0798c0290e7 0x3ce2118421007a 0x1f8c12e869d1aa9) (w 0x148c07988010ffe 0x1b3409b87770032 0x1a8a366c08304e6 0x88c44f8343138e)) (q (w 0xebc33a85dd05ee 0xacc3a88ce9074e 0x119436685d3060e 0xe2c33380f30ff2) (w 0x108c210803d01da 0x148c09b87770032 0x3432041c08304e6 0x20c2048b6504e6))))) (q (q (q (q (w 0x4e00987bd0032 0x6608f80ed027d 0x4ba041c23d11e1 0x25942a040f381fe) (w 0x108c3688420826f 0x9ce606815a847b 0x2472183cce303a5 0x16fc2a04523830a)) (q (w 0x1b4626087728d9b 0x190c34884c30e35 0x1dde34d8b3a8e37 0x21ce2c485670a35) (w 0x146a43fc6911249 0x3092445c51f184a 0x22b628f851b005a 0x65a46ac57719d9))) (q (q (w 0xeac2ed41978012 0x173434648e78bbe 0x250657889d891e3 0x237c58b85c30dc9) (w 0xb7e2e9865105be 0x211c1e18b17060d 0x6ac5ef86c504f6 0x1b1617d8714860f)) (q (w 0x9a2372c22d0e41 0x171c1b647158b46 0x574606868c8e43 0x7e00f840a92b3) (w 0x3a4c9c16507bd 0x11a442f49d992c6 0x227c4ae49dd88e2 0x102a4f3c2b3061e)))) (q (q (q (w 0xce461d45078a0e 0xc74359424f849e 0x1ace53e84de8673 0xaaa45fc15f117d) (w 0x6ac05389e9863e 0x289e1f384f49427 0x2cda041c2b30105 0x4f40a64a2f86b6)) (q (w 0x23361b088cc9473 0x177238ac35b0e29 0x34240bf4a5187b6 0x284e3198a1294ab) (w 0x102c20483491b49 0x1ddc308887294bb 0x61465a48738c3e 0x187c2c48b3510e6))) (q (q (w 0x29a602c8d4494c7 0x186413d86cd03c5 0x29b631983190556 0x237a195c32b0815) (w 0x3c46c94a6f95da 0x2a4e11b8cbc9507 0x1d4254ec04906d9 0x27da3a8c42301da)) (q (w 0x2af63218685078e 0x2eba47cc16111f1 0x8641504abf82c2 0x2b762c8830a95b7) (w 0x230a578c1f50325 0x2b742f64b25843e 0x2b764de85bb1846 0x10243598bfb0e6d)))))) (q (q (q (q (q (w 0x1f0c2ae881e8d67 0x2cfe30f8b9c966f 0x1ef23e2c9970f89 0x17245a34b6593a6) (w 0x208c2ac881e968f 0x2d9e2e485408ab3 0x247a5bac55d0f5d 0x4dc2a24b778172)) (q (w 0xba41858b46826f 0x2c942a2430b938e 0x9ec148884703c6 0x2c962fb89528523) (w 0x2d1e41585531051 0x2de62f685bf138d 0x13f428d81f517e9 0x16440b34b918b12))) (q (q (w 0x78c4818b6682cf 0x6c446f4b678c56 0x2ebe1268950973b 0x1b441348d4f14d9) (w 0x32c25d9c8df0362 0x170c5994bdf8c66 0x29ea5f3c8df05e6 0x2c2c46f45518aa2)) (q (w 0x16fc5d94a7b8c86 0x5725d9c8df05e6 0x3fc0964bff8632 0x2d662b08b589807) (w 0x2cca604c319147d 0x3bc1954c0d8b92 0xc6430c8290981f 0x3fc09842919bde)))) (q (q (q (w 0x1740af81249833 0x30ee2818c6c984b 0x126e2ca849b0cc9 0x2fd2621c4c90701) (w 0x283a628c6650c22 0x15c0914c5d8712 0x31de6e288de98df 0x223263cc26d10bd)) (q (w 0x27a263fc665072a 0x7d448e49e98362 0x320e0fa8520923b 0x25a2642c66d0bb9) (w 0x169c6884c878b92 0x3fc37e892a991b 0x1fc1d146fd8646 0x237c1488c089937))) (q (q (w 0xa4631984fd123a 0x18cc18c8a3f11bd 0x27a631989e8947f 0x24c048821f19d5) (w 0x305e13a8c169813 0x336249fc43b127d 0x10e45b94c9d84ea 0x1b2e15b86ca96e7)) (q (w 0x31d20edc2af03b5 0x13444a74c75856e 0x326634c8c98929f 0x2b62627c69b189d) (w 0x187c24d4ad98c66 0x150e26785428937 0x336a54bc1e9152d 0x18d467b4cad8c5e))))) (q (q (q (q (w 0x22ce34b88b29963 0x2f9a56ec69715b9 0xd041274be78d1e 0x29ee3478a7a849f) (w 0x28aa604c2171811 0xc5c6d04a2b8c2a 0xb7e34782de9967 0x34da183c565060d)) (q (w 0x182c3734cb58752 0x1b7601c86dc8dcf 0x8ca459c2b31165 0x1a5c6594233819a) (w 0xb7e17882de9967 0x177265dc0691691 0x18cc37a4cbf98ba 0x185415546f58356))) (q (q (w 0x26743ec4cd58c12 0x23ec2dc499d8632 0x23ee09e81588b73 0x23c6268832511e1) (w 0x13c266bc0690259 0x172c1b64cd987c6 0x339e3b687bc99b7 0x33ae3e185571041)) (q (w 0x208a5bacb750f41 0x4a676c7c30abe 0x89c4834cf399ce 0x236401e83af0cde) (w 0x1aca1d7c4a50846 0xebc211803d129a 0xd5a359c4a511b2 0x1a3c40149078722)))) (q (q (q (w 0x187c0fa8b58929b 0x2fd267bccf30b12 0x152c27e8cf705e2 0x33cc2c4861f0026) (w 0x182c30c82a499e7 0x4c6798aea99ef 0xd6c378875e99e7 0x6c44b48545043a)) (q (w 0x13f4009854b0c66 0x4c6798b648de3 0x34266d9880299e7 0x1a3c61181671141) (w 0x2c5c2c98b6682cf 0x2df418e8bf10992 0x190c3478c230b76 0x33cc009854b1006))) (q (q (w 0x78c2c889aa9a1b 0x308c5c5831d162e 0x182c67988030d1e 0x153c41a431d9a1a) (w 0x153c3fe49ab905e 0x1fec611c0131717 0xadc1db431d863a 0x22064408820876f)) (q (w 0x1ace29286b30ff1 0x168c15582f70ce9 0x3b42a282690c32 0x18cc46c842306b6) (w 0x152c3eb8d0d894a 0x33cc35981ab0026 0x142c144431d863a 0x1f6a285c0130816)))))))) (q (q (q (q (q (q (q (w 0x3143d38bed0b22 0x33cc0d5869b0a16 0xc1a18ec31d0fa2 0xc743fd4307856e) (w 0x2fb218ec7fb1846 0x237a285c69b0b12 0x118c5ec87b70fbe 0xd142058407018a)) (q (w 0x4c2a585230a32 0x1ace67985890c3e 0x49408f8035181d 0x16dc27f80c502c6) (w 0x3fc15b8cf68fb7 0x29ee53d87b68fbf 0x1f6c53d83f30fbd 0xfce67986b30c16))) (q (q (w 0xc741f98be7104d 0xfcc16f87e087e7 0xb7e679831d09fe 0x89c20486db0815) (w 0x23641d78423007a 0x89e27f84a50fb6 0xd14144816d0de5 0x10821d7ccf30816)) (q (w 0x89c3fc43f38a4e 0x89e3e882df063a 0x1cec62b80f91571 0x1a6c249887314c6) (w 0x31405c87a7056e 0x89c18e8cf3075e 0x2972113c2f10fa2 0x236427186dd074e)))) (q (q (q (w 0x1384077846b024a 0x12940b1840b023e 0xc765c587fa85bf 0x32821d7c9e1168d) (w 0x9ec5b345278956 0x6ac4508bef0c32 0x89c64480128c17 0x1b6e10e80a68d67)) (q (w 0x152c378860b014d 0x152c27e85230026 0xadc35982270026 0x89c3ff40a799e6) (w 0x182e2a987fc844f 0x76465c4227844e 0xd1468d86c68de3 0x1acc679861f0816))) (q (q (w 0x89c3e880a70dda 0x182c3ff40a78026 0x29e17880a6844f 0x1e63ca807911bd) (w 0xcc2305c26f050d 0x3bc08f46b39aba 0x1bce1fd88988ddb 0x374c144817d0ef5)) (q (w 0x1f7e39a8a7c8fb7 0x1f7c439c0f10845 0x68e01b81a28fbf 0x13b244cc5611721) (w 0x12541c049e187c6 0xac20944838906 0x20346d988108057 0x2a6456a86b294bb))))) (q (q (q (q (w 0x29c52e86b7094a 0xccc0df82888d67 0x28ae2528a2a837f 0x29763e881bf0249) (w 0x2e3c2708daf0f99 0x29ee0fe885494c7 0x1f3451581fd0cc9 0x37bc531846314f6)) (q (w 0x1efc310811f01da 0x29c19382bf14ba 0x297618588029457 0x1e3c1308951138d) (w 0x129427183cf0ffe 0x2afc092805314ba 0xf4465088d892a3 0x2974531c4a509c6))) (q (q (w 0x49408f805b01de 0x1f8c29289511afa 0x1fca4a8c7bd1456 0x6c46e2831f1896) (w 0xbac0b182bf11be 0x297617587ba9457 0x237a4a8ca2b12a1 0x29f66f78a2b83be)) (q (w 0x47c5a3c0ed057e 0xa1417b89329723 0x1ffc53188029267 0x47c02d80ef0a4a) (w 0x1a4c34e8d7d024a 0x298c00a8288981f 0x1bb4092811f006a 0x303c3dc87c90f9a)))) (q (q (q (w 0x14945c8869d0d26 0x29c3fa469392a2 0x1ee613582aa8ddb 0x1a4c4a8c2eb1585) (w 0xc240d887b88d27 0x18cc17489c7050a 0x1ee60d881e285d3 0x1e9a531ca4b165d)) (q (w 0x89456b46938d26 0x4940df87e29587 0x1d920dfc7d10f7a 0x5cc5bd47658aba) (w 0x2dee4c088de95af 0x9bc21185270849 0x149450d8803050a 0x16c6be86930ff2))) (q (q (w 0x3a293cb470242 0x6f42124b47836a 0xa140dec26f0846 0x149e29387d09723) (w 0x4f40a78ca5013d 0x14c611c14d181f 0x2d7c090807b01ce 0x122c3c48a7d01da)) (q (w 0x1efc3dd87c302be 0xafc05386930a4e 0x23c0ae41bf837e 0x13d2349c4c10a4f) (w 0xeec05147898886 0x1482625c08f02ba 0x315e3108595069e 0x2e42174c0ed05d1)))))) (q (q (q (q (q (w 0x1494174812100b6 0x6fc3de87d11afa 0x2fac0e741bf8f4e 0x2e4610881e285d3) (w 0x30c60d586331861 0xa12650c0e7089d 0x33de09f8cf384d6 0x47c0768d0d1022)) (q (w 0x1f4c40387e502c6 0x88c58e4d11814e 0x1e258ec333024a 0x5b458e816302be) (w 0x29b203cc1ab0512 0x138c1e788b511fa 0x1f5c3f08163094a 0x22d60b381ab00f2))) (q (q (w 0x34c63f48d0d0fe5 0x22d60d58167116a 0x27a40e7806b16bd 0x57c3ca88df048a) (w 0x9ac0b68b1d02c6 0x2c760d582850512 0x1f7c69bc2371ab9 0x12942718333065e)) (q (w 0x34fe0b185250fbf 0x29ec0f1827b0031 0x13442648381092a 0x34fc3f08c6d1b8a) (w 0x2c743eb87dd02c6 0x22d645a81ab1a22 0x382c34380ed183d 0x9ac24c8a7b1142)))) (q (q (q (w 0x1f3c69882850c86 0x6ac3198d11116a 0x144654b8510916b 0x1e43eb8d0d0fc1) (w 0x113a03cc1ab0d1e 0x28bc6454b1d80d6 0x190c0d588df0e46 0x13f40c58928945f)) (q (w 0x1e451786a6983f 0x25fa03cc1bf116a 0x1e3446f85c9048a 0xa14135801902c2) (w 0x1f3c3f48d0d0fe6 0x660df81ab00f2 0x1e140b683c305d1 0x9ac30c8847050e))) (q (q (w 0x12dc63540798356 0x18445fe42e98702 0x88c0e78c390f1b 0xaac4f482f7065a) (w 0x2c423f9c1ab0c66 0x73c27882690bca 0x1094029849d06b6 0x1fca2f2c1210846)) (q (w 0x9ac0b685e501da 0x124c20e82850512 0x263461845e58356 0x1e6319861900f2) (w 0x1e43f9c9e911bd 0x84c46f4079883a 0x10940e7835b04d2 0x484029828902da))))) (q (q (q (q (w 0x1e60d5807901da 0x1e2109c6db19bd 0x1e650d85e50d36 0x10622f2c48b1765) (w 0x21440aa839b028a 0x211c4578785043e 0xc644f486190c36 0x122c0d582f311be)) (q (w 0x14c650878a8db7 0x424090815f001e 0x1e2e07688fd021e 0x139c0aa81451711) (w 0x186c42386f5043e 0x237c18c8a3f0c32 0x1b6c50d81ab05e6 0x107424585e50f16))) (q (q (w 0x1e605380790fa6 0x1a4446f8a7b1819 0x1e43f1421f8916 0xba203cc019037e) (w 0x11fc34d8bed0b1e 0x25946a789e885d3 0x1e141e18a1b05d2 0x180c30386210a82)) (q (w 0x18cc20e801900f2 0x22ba00cc1bf0356 0x1fcc30a861b13ca 0x1e667b84990d4e) (w 0x3c3ca84991941 0x4840b1815f00a6 0x3b40878109023e 0x1f4431081ab00f2)))) (q (q (q (w 0x29c20e84450fea 0xba603d8c0e80f3 0x1f6a2f2ccf30fe5 0x113c3c746db85f6) (w 0x424087800f01ce 0x47c090805302be 0x124c3fa85e501da 0xcca227c0a7037e)) (q (w 0x1f422f2c32f1a6e 0x158c2b28079089e 0x663f18019037e 0x2a41278d1b0395) (w 0x1e6159812100a6 0x18cc03c80ed1929 0x6fc00c87d10356 0x1e635b85e48033))) (q (q (w 0xaaa00cc0190f4d 0xa12054c8a104f6 0x35400741bf84da 0x113e3e58288849f) (w 0xe441dc8ca507e1 0x73c67182688f0b 0x13c43b985e90bc6 0x2c5c62742698aca)) (q (w 0x19142a085bd0702 0x159430486110c8e 0xe041de85488bd3 0xbcc1c887851206) (w 0x191c322841909e2 0xdb23c2c6110c26 0x7b43b98269032e 0x31fa0cbc56509e2))))))) (q (q (q (q (q (q (w 0x122c27886210f0a 0x13437a41ed8c66 0x158c27e8bf91862 0x1bd62b28bb284d3) (w 0x1bd40f6c26903d9 0x199c05c841d0916 0x214a134c49d0032 0x1bd620e84450932)) (q (w 0x29b42f9810f1681 0x237c17982470b7e 0x6ac319856514de 0x307c5af82908f0b) (w 0x9a43c286f50ac6 0x6433380b9083a 0x18dc4c186ac84d3 0x18dc53586110c2a))) (q (q (w 0x54430d82aa8523 0x19941cd83a10832 0xe0417982910632 0x243431984c1096e) (w 0x1884333841d03da 0x7b605c848b0372 0xa465fc835b0841 0x65a0f6c1ed0031)) (q (w 0x163c17986d1109e 0x188424585e90cca 0x7b40cf850b083a 0x1e1414886f4832f) (w 0x6405c841d032e 0x18545bd419784d2 0x1f8c50a87fe833f 0x15bc27883cf0f7a)))) (q (q (q (w 0x12745b2819f0cca 0x2eca0cfc6210916 0x13c470c86650bce 0x122c3108c930da2) (w 0xafc20e849d033e 0xbcc6248dee833f 0x9a61a7838083db 0x7b2148c49b0701)) (q (w 0x65c3fc82bf033e 0x22bc0a889e8832f 0x237c3c48395072e 0x36f426084b70702) (w 0x1274635419f883a 0x201c249819e872f 0x6405c80a7032e 0x34342b186f4832f))) (q (q (w 0x34320cfc4d50356 0x142e2b283a18356 0x65c00c80b9033e 0x224430d8b7a833f) (w 0x2e420e84450b1f 0x58c3ef45e789aa 0xafc25281ec8bd3 0x67e0cb819f03db)) (q (w 0x17a4406850b03d9 0x29c0cb819f0fca 0x46403c41978a4a 0x1e605d80c101e2) (w 0x43c0848b1d001d 0x1e3c46f81df133a 0x124c05c815f033f 0x15435b41ed893a))))) (q (q (q (q (w 0x2e40cf85e500f2 0x127424980bb0182 0x67e3f181ed0ffe 0x109a0f6c1190845) (w 0x1e435b81230072 0x1ffc2f280bb0182 0x1a9c0cf87e303da 0x1e600c81970cce)) (q (w 0x211c0878cdb0a89 0x6c44c089b30c32 0xd54007419f8c66 0x186c13e810f0832) (w 0x188446f89811366 0x15b40cf88de83db 0x139c2c7419f83da 0x124c05c841d033e))) (q (q (w 0xafc00c86670d4e 0x1e63768079032e 0x65c03c869b0ff1 0x129408d842280f3) (w 0x135428586a68237 0xbdc6f5419f8cce 0x4646a282a51956 0x186c46c842301da)) (q (w 0x2e420e84451122 0x18cc25284d50182 0x37bc0f286b283db 0x46c09180ed01e2) (w 0x7b43f287bf02c6 0x1a9c2e9819f057e 0x29c0cb807909aa 0x6405d80c10cce)))) (q (q (q (w 0x5d40e1407985d6 0x1e603c87d08237 0x24520cbc0f118dd 0x67e24c864507f2) (w 0x200a0f6c86b0665 0x1fe410f850b80f2 0x201c3488c768b1f 0x1e4053858f1022)) (q (w 0x23419282208b1f 0x237c2e481a7048a 0x17a45e9878e8bd3 0x17a63ff82eb0fc6) (w 0xbac2f482bf0bcd 0x1bb428580190b1e 0x24aa00cc0791a12 0x9404f40798b46))) (q (q (w 0xd661ac850b8052 0x1e9a2c7c4a90845 0x90460840198032 0x90612084228bcf) (w 0x13d42b783cf1429 0x25e421045e98cca 0x1ace06e80188d5b 0x300a376c2b701e5)) (q (w 0xf1c26946f5804a 0x5540ae8549027a 0x237c18c8c091186 0x1e1631986e705e6) (w 0x1bb605388690dd9 0x6d42a485cb11bd 0x2634022856d04d2 0x2ce4096800f0c66)))))) (q (q (q (q (q (w 0x2e241fc83fb0c2e 0x1e24012812c8f13 0x21a437680ff1672 0x1fe43598019014e) (w 0x1ab635686748d67 0x1bb606880e1001d 0x10623c4c087013d 0x29c43445178a2e)) (q (w 0x1efe15e8c328f17 0x13d462087631b15 0x1d8e34d843f0916 0x27aa3e5c0190d66) (w 0x1fce0ba87df9296 0x2cec332881f0ade 0x1da405c89ec909f 0x62429c621186a))) (q (q (w 0x2514144478b8f16 0x2cdc435c1750ed2 0x188444c87c3103e 0x292c59781bc9123) (w 0x1da4144826f003a 0x22420dec17513d6 0x1074183878b0932 0x2b3a3c5c01901fe)) (q (w 0x1f2c3c548918e16 0x1d8c00c478b8d66 0x1ace359878b0fae 0x2d620dec55d0379) (w 0x6c43c247638c3e 0x179a3c2c8df01fe 0x71c0e08bdb006e 0x179e11d855f0512)))) (q (q (q (w 0x1e2e144826f14ad 0x88245ac0ff10dd 0x186c15149038b8a 0x11740ae49458c1a) (w 0x11760468c4b02aa 0x18724a5c2f10fc1 0x1914134497987f2 0x213a39dcb3b0e76)) (q (w 0x213e31088530c26 0x184c2fd86d71669 0x122c310885313d6 0x2e44ea46d782ea) (w 0x10624c1c6210832 0x2df24eac5211a46 0xc5c5c249e5896a 0x2c5c5e181e293db))) (q (q (w 0x162430886470a46 0xcd40f14a2f8ace 0xfe425a8bb50596 0x2c1c1c0848b14f6) (w 0x122c36842cb9006 0x1cee517873a866b 0x1e863d08d150f5d 0x30ea517c56316cd)) (q (w 0x292c35b4a3f960e 0x9b4137801d15aa 0x5d44f587690512 0x2ec1204a6b8aba) (w 0xe3461a8a57003a 0x5d45638d331162 0x29c40184a50f7a 0xc7c461854894af))))) (q (q (q (q (w 0x1b9c46f8c090b7e 0x6431980ff173a 0x1b9e13f841d0f8e 0x1ff400c81170379) (w 0x9fc51f8a570dce 0x2cdc24c884e837b 0x1d643fd81bd0f86 0x21542b787de837b)) (q (w 0x6ec62a46e782ea 0xa0445841bb8aa2 0x1f7e19987db152e 0x1f42120cbdb0481) (w 0x88c2f842e585ca 0x213e2718333079e 0xf943c3885d02b9 0xaaa1dfc3bf0776))) (q (q (w 0x83c126878710ba 0x5941df85f111be 0xbdc2d1884f02c6 0x200c25286730cde) (w 0x2f644c1835504d2 0x184c3048589115e 0x1f4459d86450c6e 0x6f42db849905e2)) (q (w 0x1fcc70841bd8ff2 0x29744ff856f0f8a 0x1f3442987e0877f 0x6cc1b647cd905e) (w 0x6ce2b685410a7e 0x1eec4a989c70f8e 0x38423ddc41d0f92 0x6cc4e347c790a6)))) (q (q (q (w 0x1eec3e387cf1392 0x1f34252866f0b46 0x182430886130c6e 0x10741df88550cca) (w 0x6ea0d9c7c50c42 0x6ca0ddcb530b4a 0x27fa0d9c1bd05e2 0x184c3e28a5d0f8e)) (q (w 0xbc4310837b111a 0x298a0d9c1bd0366 0x9bc2118119003a 0x1da40ba89eb0512) (w 0x6ce24c81b2877f 0x8ec4158a6b0fb9 0xbc419987bd0f77 0x20e23e3c1bd0366))) (q (q (w 0x1b9e41587dd0dce 0x1f3e31080dd0831 0x249441787f30fc1 0xe6c2d187cf0c1a) (w 0x15bc0fe859d0bb6 0x184c3e6459d8dce 0x199631088550cca 0x643d187a10f61)) (q (w 0x1b9c332856f0b3a 0x1f143dd832d05ee 0x1f1c0b187bd05e2 0x167624c81bd0366) (w 0x17942eb8c9f0e71 0xbc43dd46658666 0x32ac62386650f92 0x1996252833309c6))))))))) (q (q (q (q (q (q (q (q (w 0x12943e883bf0ff5 0xbc43e287bd0cca 0x6ce0de81b30b3a 0x98a2cec2f113fd) (w 0x3fc4e6426383e2 0x1b9e31b8aaa8ccb 0x2fba3d0cc8f0f35 0x126c61d47bb836a)) (q (w 0x6f40d988390c86 0x35746238a708f8b 0x8e419784e31956 0x1f1e2528333045e) (w 0x2d2404f47c98f92 0x51c26983bb10c6 0xc6444e8155027a 0x237c04680ff133a))) (q (q (w 0x5943d9879b05e6 0x1f1433387c902c6 0xeee2db81bd083a 0x16dc269ca0b0f79) (w 0x140c34447c58776 0x15bc2ca85db0b46 0x126411d880310aa 0x8ec2af832d05ee)) (q (w 0x2d4c6a585dc8f93 0x1e143fe47cd8b4a 0x1c2c3ba87cd083a 0x13fc32885e702de) (w 0xbec2528a990cce 0x157c19681b30f92 0x1f140b187bd0476 0xbc43e885b70776)))) (q (q (q (w 0xafc3a887b08bcf 0x12942f382f10032 0x58c3de855f0f92 0xc9c0d983bb0f8a) (w 0x168c59941b38b6e 0x215453d856f0bb6 0x209c702823b19da 0x6cc3e181bd1046)) (q (w 0x1b9c5a943bb8932 0x15ac62845e792a6 0x18842928b530ade 0x1fcc3098aaa8dcf) (w 0x20823c2c62110a6 0x1e1440f86b30dce 0x33b417882f30fae 0xbac3f4823b0776))) (q (q (w 0x6cc3e181bd1046 0x32ec22e41b38932 0xeee5458a20837b 0x5d44f5878b0ed1) (w 0x1e2e13689ea8d67 0x2a323e1c05b1a89 0x351408f812300ae 0x1f2602d892c8f8b)) (q (w 0x169c3e6c35d0625 0x1f3e62384e28b4f 0x238c0e380370481 0x294a3ebc175186a) (w 0x288427084df02ca 0x174c2db80a70ca2 0x1fce1f283808fc3 0x1dfc0e086ff0345))))) (q (q (q (q (w 0x249c2da81711a5a 0x2b40bb87069057 0x13e429685fd0382 0xf419483bf1056) (w 0x1f1c17d84230842 0x2a6431f88a7193e 0x13540d987e1129a 0x174c3de855d0b6e)) (q (w 0x17dc27c892682ef 0xe2c28783bf82e2 0x1452383c38f1516 0xe241c2850f077e) (w 0x5dc4a6870709be 0x174c3de855d0b6e 0x1d621dfc4d50366 0x11e43aa8ad50fae))) (q (q (w 0x1574053865109be 0xddc1b981170f7a 0x6cc34788031532 0x311c2db83bf09aa) (w 0x6cc34783bf1006 0x1acc3ac43bf89aa 0x29c2108423007a 0xbc43ee450f8aba)) (q (w 0x28543eec7670faf 0x137c287838f0716 0xdc359450f8aba 0x29c4728175038e) (w 0x15743ff87590476 0x1f863de85b7077e 0xf541c483850fb9 0x1ef42ae850f0fc2)))) (q (q (q (w 0x25321dfc5b7077e 0x1e2c68f450f894a 0x1e2e50a88e5192e 0x127c25187ff0eb2) (w 0x6cc2ae83bf0a1e 0x1f763de85b709aa 0x176a3f0c5731429 0x282c3ff482b935e)) (q (w 0x16dc3de850f109f 0x1f7426d84d50366 0x1f141bc43bf877e 0x139447c83de8f8b) (w 0xde43e287451a8a 0x264c26f47c58e22 0x29c35947dd89c2 0x109c078894b10a7))) (q (q (w 0x138c62383a70f6e 0x1a3c1df87bd0aba 0xe9e0bb84d50366 0x643d885af0f99) (w 0xe9c0b187b705e2 0x1ef42ae85b702ee 0x13540d9868f077e 0xe241c2876682ef)) (q (w 0x1c1c17884df0f46 0xdcc65581630f6e 0x1ef42ae85b702ee 0x6cc34785d3077e) (w 0x2934527417789aa 0x1f1402d8ab7024a 0x5d44a543a78aba 0xe241c285148e0f)))))) (q (q (q (q (q (w 0x1c1c1dd838589ca 0x127c3db8163074e 0x1a3c0bb84a50946 0x6cc05386510ba6) (w 0x1ef42ae85b709aa 0x15744294177877e 0x1084211803d0fae 0xa8a1ddc1770f7a)) (q (w 0x18bc1918cc704d6 0x239469981990482 0x643d182bf0f62 0x8ec505816305e2) (w 0x1ef41df855d0776 0x16dc19381770d4e 0x1f821ddc4d50366 0x58c3d9851587aa))) (q (q (w 0x15742db83bb1956 0xeee0bb83bf0f7a 0xe9e3d98163074d 0x5dc25183bf1416) (w 0xeec24f87bd0b6e 0x1e2c04d47078ca2 0xe9c383816309b6 0x1ef41df855d0ca2)) (q (w 0x127c25185b702ee 0x5d43eb409b8776 0xe9c5458384874f 0x26c28a87b302c6) (w 0x1ef42ae83bf02ee 0x1f3a04dc7fb0b6e 0x8342da4177894a 0xf467443858cde)))) (q (q (q (w 0x3a1d3c4210846 0x2a940d943bb8066 0x1f1c40143bf89aa 0xefe2db83bf0f7a) (w 0x149a28ac4a51005 0xefa2dac3810a06 0x6f21dfc5b709a6 0x93407f889d0632)) (q (w 0x10743c788df03be 0x1a3c2db83bf02ca 0x6f63ff84d50366 0x1dc470381d90609) (w 0x11e43a687530e2e 0x137c50a838f065a 0x11e611d80a70ca2 0xa1400780330481))) (q (q (w 0x2174182889d0586 0x1c7c178832d0fa2 0x11e41e789fb10c6 0x1e3c46f8201011a) (w 0x199c11d816302ca 0x135419385d30d4e 0x27e44aa424189fe 0x1464290856b02da)) (q (w 0x140c13485951952 0x3b41ad815d09a2 0x23419284230842 0x237c22481df03c2) (w 0x59406e878f0482 0xc9c2e986a70476 0x1ef40de84d50366 0x188404d85b7077e))))) (q (q (q (q (w 0x58c3d341bd8932 0x58c0de87a68483 0x2fd20dec5b7077e 0x1c8c2b582f10e5a) (w 0x237c2d1856f03be 0x1ef43ff8bbd142a 0x188428786a70c86 0xc9c04d84d50366)) (q (w 0x6f426d849d0b6e 0xac447041b3877e 0x18841788898837b 0x2d9404d81b315d6) (w 0x169464f409b8366 0xb0e4dd87d08367 0x237a1dfc49917b1 0x26c15b80ff183a))) (q (q (w 0x67e0cf83808893 0x11e62ec838f1441 0x134e06080bb0d75 0x139226dc4490f4d) (w 0x2c84701447988f2 0x32e2287c1990a56 0x8dc7018c5504d6 0x237c19981a50bae)) (q (w 0x2af4621452b8372 0x2c1c6a882f713ee 0x1ffc31784db0d1e 0xc8c29545d78b6e) (w 0xc8c622844d0a1e 0xf4404d80a70ca2 0x136c07780f101da 0x13842118cab0842)))) (q (q (q (w 0x1f442db85d709c6 0x159c2c485ee8a1f 0x17f411187df0ff6 0xbec2d185290666) (w 0x200c54c88a7193e 0x311422680f1079e 0xd742718cab0846 0x26c2708651014e)) (q (w 0x200a294c7ff09b6 0x14a4622844d12a6 0x29c328883d0842 0x1f4427084e31956) (w 0x643fe85b70a1e 0xcfc364444d8892 0x49420f8d45002a 0x128c23c433f823e))) (q (q (w 0x1bfc19f4479893e 0x30405d8d94867f 0x27ec23c433f867e 0x113219fc33f093e) (w 0x113223cc7ff1c26 0x24aa23cc4790a2a 0xcfc2d18643093a 0x6e426d844d08f2)) (q (w 0xcfe32880a70136 0x145223cc1a512fd 0x1ff43e8844d067e 0x254417884490032) (w 0x1136113833f89b6 0x146226dcc89067d 0xfbe1f783950722 0x327a287c31d067d))))))) (q (q (q (q (q (q (w 0x32ac62287fd07e6 0x12940bb84e109c6 0x11241df88030482 0x16dc19f80a70ca2) (w 0xe8440143bf8a1e 0xefc0b3833f0a96 0xe8622681678136 0x84a1dfc16709b5)) (q (w 0x76c00c86cb1142 0xf0c291836d009a 0xefc66f8bf909fa 0xcfc2a581670742) (w 0x1fea04dc41d0136 0x1fe20b3c7bd0dae 0x59c3e841db8136 0x27520b3c1db15d6))) (q (q (w 0x1b4413442139906 0x184430986450426 0x18840b385890eee 0x59e17881db0916) (w 0x122c3e887850ff5 0x76c0b38b650f7a 0x190c2f4421385e2 0x12ac0f28c5c867f)) (q (w 0x1b9c5a98bbd193e 0x200c2d285e70743 0x1e9c11d843f067e 0x188432887bd0ffe) (w 0xcfe27f848b16ca 0x377c2d283a10ea1 0xafc3de87ff0476 0x2d94328833f022e)))) (q (q (q (w 0xc9c0ed848b02ce 0xbc410984ff0b6e 0x327c69a872e8427 0x15d42b9854d0a62) (w 0x200c27c85a50376 0x2d943de87ff0ff6 0x84c34885b702ce 0x2640e341bb83b6)) (q (w 0x1d1c0f583dd0666 0xe2465a8713141e 0x8ec64f8b53177a 0x1ef43ff88030b4a) (w 0x84c34881bb09fe 0x59c5b2809b0ca2 0x2663fe85b703b6 0x35743a389d707b9))) (q (q (w 0x15d42b987390e26 0x35da0b3c5db0bba 0xfe448b41bb8bf6 0xcfe08782aa8427) (w 0x17f437b826f0d5d 0xe866bb866b0342 0xefe24586210e35 0x25ec09880d110ed)) (q (w 0xadc21f80ff01e6 0x3463d381db0132 0x32f468f823716a5 0x169c4b08c9f06c2) (w 0xbec17c85a50a9a 0x1126073841881e7 0x19bc1b085f919f1 0xbec17c89610626))))) (q (q (q (q (w 0x136e2968420889b 0xe8465e80c11ba5 0x19b44b0831306c2 0xe8617d82f909f2) (w 0x334455080ef119d 0x2a6449084230b62 0x30462f450f8cea 0xb2a287c9210a1e)) (q (w 0xb2e0ed869b066a 0x144c458838d0fbd 0x35743ed817b0232 0x108c07786b70bfa) (w 0x19a426d853306c2 0xbec17c84f9089a 0x406086da82f7 0x174c0bdc3a102f6))) (q (q (w 0x13c41f3819e866b 0x122c287849d0ee6 0x1d6432883350d36 0x16dc0ed82cb0372) (w 0xc743fd809901a2 0xb2e0778c20833f 0x25841898361195d 0xc141628dba866b)) (q (w 0x109a003c0070e3a 0x1a162c0f106c2 0x18bc17b86790596 0x1e419a4007904e) (w 0x35dc41380070597 0x3043ed400789f2 0xb146398007060b 0xa12003c4f91aee)))) (q (q (q (w 0xcd21d0c26f0176 0xc4c1b083a1060a 0x1a226c4f91aee 0x168c492868d093a) (w 0x209c321862f089a 0x26c0dc80c905ee 0x88c23c88de800f 0x31cc19a85a3065a)) (q (w 0x208c4eb87950372 0x12741d082ca889b 0x209c32181b9089a 0x127403c42cb860a) (w 0x1400082c5066a 0x209c32181b90596 0x1c064809b0d56 0x67c1df40078136))) (q (q (w 0x67c1d780071006 0x1e06880990b6e 0x1e003809b1a55 0x32f203cc0f302f5) (w 0x17e4668816714ee 0x21244b08ac906c2 0x12a43ff85a50a9a 0x194403c850f0956)) (q (w 0x1ffa03cc1b90136 0x2a4a064c1b901e6 0x2b241b0816714ee 0x169c2a68c9f12c2) (w 0x1e406487d70b4a 0x1c3fd81b90136 0x16dc068819f075e 0x1cec3bb40078132)))))) (q (q (q (q (q (w 0x2d4a03cc69b0916 0x1bdc11b87130af6 0x1bc2064c1a1197a 0x377c0ed40f384da) (w 0x8dc35a8b5282cf 0x32429885fb1972 0x1b920bdc5a501e6 0x5ec0eb822d197e)) (q (w 0x10941ae83a102f7 0x327c54181b909fe 0xd740bd419f8b4a 0x3220bdc5a5193e) (w 0x2c9442484ab05f6 0x5ec29a852f0bee 0x327c0cf80ef01e6 0x59c3ff85a51506))) (q (q (w 0x1e427f81b90ca2 0x16dc04c800703b6 0x3a43e840c981a2 0x89c064875881a3) (w 0x26400381db00f2 0x130467a40078ffa 0x1c04d87ca80f3 0xcfa003c2f103b6)) (q (w 0x18cc67d4099836a 0x148204dc1ab055e 0x173a064c19106aa 0x86429e80f38786) (w 0x1a243098cd5086e 0x78a0b3c62f0d0e 0x192c56c853f0b26 0x26f467786110c92)))) (q (q (q (w 0x5ee18886970b76 0x22a20cfc5570a5d 0x11b432c41a18852 0x76e3488bfc83af) (w 0xb2e1fb84390859 0x272a182c1651285 0x1a8427843358b7a 0xe86302842c867f)) (q (w 0x195a1d7c1a512b9 0x13044f043bf8ade 0x113608382aa8853 0x78a23cc38d0b05) (w 0x1a840b5448b84b2 0x15c42ad85da82d7 0x143e3488a1e89b7 0x227a289cb9706dd))) (q (q (w 0xd409245158566 0xcae137832a8a53 0x3402295c04f0555 0x29c3fb452d8bfe) (w 0x156e4fa81c48a9b 0x15222b9c4bd09e1 0x1ef22bdc4fd0f72 0x316c09245a798b6)) (q (w 0x175e3168c628b9f 0x176e24984bd09dd 0x84a1d0c5ff0741 0x10ac1b84213890a) (w 0x171c1b38bf086e3 0x179e07b89e68857 0x3c03680ff0255 0x2e415e87bf0bce))))) (q (q (q (q (w 0x1c5421042bd8f4e 0x290438245e790f2 0x3dc5a645e996de 0x4cc0978b4f0f1e) (w 0x19ae187887481ef 0x19e650b804f185d 0x14ca355c46706f1 0x2a8409180370072)) (q (w 0x8ac1168a528d5f 0x18a407488868457 0x1c2c3ba85868d6b 0x1b261ea8a028b0f) (w 0x1472365c0ff1bb1 0xa140b685f9077e 0x1c40343bf8512 0x16243b146d1814e))) (q (q (w 0x1b6e21e84f28daf 0x12b2373c38f1999 0x12ec2eb42d385a6 0x136e11d84da8baf) (w 0x309a378c3ad10bd 0x57431683c50796 0x1c1e1dc836e8797 0x1b6e34c84bb0db5)) (q (w 0x1c4e2988b190a5d 0x13ba38ac6a90d09 0x11f427747178726 0x1cb6089813e8e37) (w 0x21ca35ac48d0d69 0x2ec23986b70952 0x1cbe3aa80c1018a 0xaaa39dc0370241)))) (q (q (q (w 0x1d1e31a8113061e 0x22923a6c1131339 0x19623a9c43d0202 0x30c35b476388c6) (w 0x15c43b24767817a 0x1dc60fe8c828ecb 0x145a3bbc43f1ad5 0x17cc2f885a10c4a)) (q (w 0x187422f83808a2f 0x2ee22d0c4fd06ce 0x644064851f0ac2 0xb423c2c4fd06aa) (w 0x25e2168c6bd07f6 0x16ac43c478b8c92 0x35dc58a47a39b0a 0x24c44f547b989f2))) (q (q (w 0x1f1623784e48f7f 0xaa19ac3670669 0x162c28c402b805e 0x926124895c8f8f) (w 0x9a23e5c5f912ed 0x2c0c21984530782 0x10ba219c63107ee 0xe02229c3c3078e)) (q (w 0x343a3e6c497090a 0x13e429983130416 0x1f3e2448a268417 0x1e0a3ebc1e90665) (w 0x2fcc32b47db89fa 0x10946ca83ad0b0a 0x17e413784230182 0x13823efc2830512)))))))) (q (q (q (q (q (q (q (w 0xea41ef47e19aea 0x532424c4e509c2 0x12cc5e54853927a 0x215626382688967) (w 0x2b1a439c4850829 0x3743bb4877868a 0x221e25e8cce8eef 0x4cc20a802513c5)) (q (w 0x22362468777169e 0x139244cc695150d 0x1a1244ec46d07ea 0xfac58448a592ae) (w 0x245e5328b029163 0x2db2490c3c51a41 0x15d62ba8b5303ce 0x32ca492c36b16d5))) (q (q (w 0xfac1c0492d899e 0x24b6316892c9263 0x187249ec24b138d 0x2bc058843108b6) (w 0x10cc059861c8163 0x2c420a841708ae 0x13f4318862507ee 0x2ce31883348163)) (q (w 0x9a419ac58b1385 0x2c600580b0882f 0x10ce5938bbb06dd 0x116e0898635086d) (w 0x1f4e3ea80130fa5 0xdb23eac6351685 0x2b8a4a1ca170cf2 0x1a5c5be494b8c5e)))) (q (q (q (w 0x9ce139868c929b 0xef41dc884b1089 0x212e2d286d4908b 0x10da4a8c4f91461) (w 0x143a14dc61b0536 0x18b452d450f8976 0x2ca4a9c5c10996 0xe1433940b38ac2)) (q (w 0x255e1b58b80870b 0x18d413e810d054d 0x9843508d6c92f3 0x93e073824e9307) (w 0x28e248ac4851229 0x2c242454485890a 0x2a8a245c07b15ca 0x2a7a4c9c62506aa))) (q (q (w 0x99c1d149af8d2e 0x2ff410e88ca84cf 0x2e8a4ddc6430d0e 0x8742e849bd8222) (w 0x13f42b18522938f 0xa41ce83568a47 0x84020800e8053 0x7c45c84021815e)) (q (w 0x17e46fc40af8592 0x1a2c0aa439d91da 0x4ee13d813b0556 0x11d22d3c5a70241) (w 0xaaa1bac47b06ea 0x6c44b48475843a 0xa2c445447b8c66 0x2c31384fd1346))))) (q (q (q (q (w 0x26c416480b507f6 0x189c13a84fd0c66 0x6340fe851a8017 0x42423d40b58c4e) (w 0x13f400580b503c6 0x22b44cf400b84ea 0x1512164c6270322 0x18cc16489d9168e)) (q (w 0x78c20089b09117 0x146c1b6858d06fe 0x268e31380090322 0x1e0c026847b11a5) (w 0x3c27e8275036a 0xb2400749b18016 0x13f418782ad0f76 0x1fe2164c00b04ea))) (q (q (w 0x75c40947bb9856 0x200c31c87bb100a 0x172c1b687828f77 0x2446981b112d2) (w 0xb7a4d8c4fd1362 0x222c2528be3047a 0x203c40d87f1104a 0xb243dd89b11076)) (q (w 0x8f6005827509fa 0x2d42cf82dd03c5 0x268c28f851b06a6 0x25a40da800f0322) (w 0x13f431985410a7e 0xb26005862704ea 0x234428d819106ad 0x1874200837d0b3e)))) (q (q (q (w 0x9d427e86330bd6 0x16ec4d8800b0c4e 0x13f405a42df8592 0x17842f184ea8f77) (w 0x11541be83570a32 0xb3c30e840108b2 0xac41558443047a 0x1e0c4b1804d12ca)) (q (w 0x9d427e8633036a 0xb242d1800b0c4e 0xe5e23183969117 0x78c005888b001d) (w 0x13aa445c7bb05be 0x18741c0845908aa 0xb342de85e10bc6 0xd4c11e84430b3e))) (q (q (w 0x32740c8851f0a36 0x18cc0f182df1116 0x168c313827509fa 0x8f63dd89b10592) (w 0x172c23d8d4f0f05 0x9d427e823d0362 0x189c5aa423d8592 0x9a43e383808593)) (q (w 0xaac167861d07f2 0x9d429e836d009a 0x2b6416481e30c4e 0x16f4319823d09fa) (w 0xb7e0da8d2e8593 0xb7c22ac929001d 0xb242a282df836a 0x18cc11e84fd0016)))))) (q (q (q (q (q (w 0x3c0c884548593 0x13f416f854088ab 0xb7e319823d0016 0xaac4b280b51141) (w 0x6d43c1804d08f6 0x2c13a84fd08aa 0xb2416f8633047a 0xdac4d440b585be)) (q (w 0x16f42cf423d8c66 0xd4c28d838105ba 0x189c27e800f1572 0xb24697851e8593) (w 0x6c43dd81e3118a 0x9d431985450a7e 0x2d411e800b0c4e 0x19842cf42c989fa))) (q (q (w 0x78c30e81b10d9a 0xd4c1c088c507fa 0x3c0c8851f0a36 0x189c13a86330f76) (w 0xd9c27e823d0016 0x193a005c0b50592 0xb3c2cc85951142 0xff447540b586fa)) (q (w 0xbb418c8a8e8593 0x2c29d82750c66 0xbc45dc8520859f 0x1fda16fc6270516) (w 0x11662a582f18026 0xb3e3fa82cf0016 0x1b3a23dc2f10fe9 0x63418c82ab009a)))) (q (q (q (w 0xb7a0c8c2750322 0xdec084800f06aa 0xa8c155804d06da 0xb3c13a84fd063e) (w 0x2c2b0853b0c66 0x64429042df9226 0x115c1cf83808323 0x115e31389930192)) (q (w 0x16841a780b50321 0x3c08686bd17aa 0xfdc524861d08ae 0xb3c16f836b06ce) (w 0x9d427e86330a76 0x193a05ac00b0c4e 0xd3c20c8495099e 0x117c57b845f07ee))) (q (q (w 0x43435e82d1086e 0x9d41fb861d016a 0x646313863309fa 0x32432f839f1771) (w 0x271a167c6271326 0x15245ea83c70cfa 0x18cc08a81b5086e 0xb3e07582ce85bf)) (q (w 0xb3c00780d70321 0x18cc1fb861d05be 0x1584313827509fa 0x11d206bc0b50016) (w 0x18cc0f1857b0362 0xbb40c8c0b504ea 0x18cc31382d1059f 0x26842bd42d189fa))))) (q (q (q (q (w 0xab44d282d51222 0x2d431382750c66 0xb4608482d085ab 0x2d7216fc64b12a9) (w 0x644327837d0f0a 0x13f413a861d05a2 0xb7c16686270c66 0x13f413a861d016a)) (q (w 0x15ea16fc6270c66 0xbb416f8539059a 0x9d430e80b50016 0xb7e313863309fa) (w 0x9a41c084950831 0xbbc2bd81e30b96 0x2d416f86450c8e 0x18cc27e82750c3a))) (q (q (w 0x54467a42df8c4e 0x125c1ca8413088a 0xbbe3528bb903fe 0x14841778c570701) (w 0xfe413486270516 0x17244d085cb0562 0x18cc2bd819103c6 0x2c2b0827509fa)) (q (w 0xb7e16f80d7016a 0x301a04cc6330131 0x262177c627031a 0xb7a1cac5d11142) (w 0xd3c17782d505b6 0x7841ca439f89fa 0x43c0c841e184ea 0x3c0da854903c2)))) (q (q (q (w 0x1584319839f01d6 0xdec16880b50016 0x64627e834f05de 0x7861c0878b138d) (w 0x206c6608cf51049 0xe56401887d0d4a 0xe541cfc0070fed 0x7841e385c7077a)) (q (w 0x9d417b821d1222 0x168c0c885610c4e 0x13f431981b50a92 0x26400580d7016a) (w 0xb7416f40b584ea 0x3243c282d50b2e 0x64405a800f01d6 0x2d6168862709fa))) (q (q (w 0x1fdc08982db059d 0x1fd4005854b0026 0x15343fa400b816a 0xe645788580816b) (w 0x187c340867b1376 0x10045788c568193 0x148c064854906d6 0x18cc63882ab1142)) (q (w 0x187c0da800b09fa 0x11041cc81da8193 0x148c5788c570a42 0x2c27e83211142) (w 0x35e2ca86430c3e 0x315c29b887f0881 0x165430f84fd0a36 0x2bc40fa8a2e8323))))))) (q (q (q (q (w 0x18cc1b580d70322 0x255206bc00b09fa 0x32413d80d705e6 0x3261c081b509fa) (w 0x4542218bdd0889 0xe042ca80c90206 0x187433f82aa8193 0x9a4578852081af)) (q (w 0x13f45fc800b0c4a 0x110c64884468207 0xaac150861b056a 0x22a464841918622) (w 0x76e2218447057e 0x20643e08d3d0fcd 0x7405f8b5083c3 0x21b42368bc70812))) (q (q (w 0x1f441c180330026 0x76c2a584ff1002 0x13f431985450322 0x2c00781b517f2) (w 0xe0408781030fea 0x262081c00f0192 0x16640f188a104f6 0x18cc2a485c90206)) (q (w 0x3c1c081b509fa 0x64613485188207 0x17240f184430b32 0x1a14303827b0a6e) (w 0xc4434c8cd50556 0x78a0edc4fd0c66 0x321c0c280a98152 0x7d631985630d8e)))) (q (w 0x9a40fa82bf10dd 0x76c00584430c4a 0x6d41c0836b009a 0xdac222800f0206) (w 0xedc00f0206 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,16980287575),(5,15504023733),(8,9798991877),(9,6980034645),(12,1139537711398584407),(13,8389492787),(15,46731727372293),(16,10134659209),(20,14228693133),(21,990910679572848773),(37,999917878961823879),(42,144128933447737351),(57,756695457309204614),(58,92369178460297),(59,1080969475564830864),(60,1153045213960863951),(65,17181450409),(66,108313439240333),(74,8302021206160155213958),(76,127006345150599),(77,127006345175209),(83,16979255381),(84,9408947458769260167318),(87,1564849),(88,69823915677937673894011027),(89,1085494519158989007),(90,16980295892),(91,8080619758073133826195),(100,42374274387271434518202543740659228804),(101,8412530502476195242009),(104,14295408692),(107,5172623589183797923290388723187862),(113,7859141737249454194841),(121,1080995317645107374),(123,972878684850651152),(126,972861642084778119),(129,5172586446448372734541592215568516),(141,3837377660033761067016),(155,628947897750361596845895303334),(157,9076725930254492942480),(159,140199679279254),(168,1004423673317326988),(179,77380661375799829842083990),(180,69827377356839),(181,132506252222633),(187,572010484829118496),(189,9408947495606926762177),(200,604186074354943536047425495246),(202,604183654732200676539210301577),(203,391835709717291015),(205,563009334029361188),(207,495452590436827177),(208,977399330800861350),(209,1324114368627269641),(217,572019281995980887),(221,468430990323638319),(222,9076897062090248994964),(223,3959857172),(228,936844939492425864),(235,68727664812117),(237,5172586446448372734541589128560772),(238,220455974060076),(240,8855401031265233322046),(246,1819524072808456224),(249,9445818464106941382829),(250,631423173033967626710173401238),(251,98967322140813),(255,138554573168781),(261,2555860940064782192764921791856684),(265,17114554581),(266,1107986675551035542),(269,999920073891299476),(271,1148557008704381141),(275,16108011625),(277,27203819665191654117482543),(280,16980353120),(281,122060555886739),(282,2271852729299684337512623165022254),(286,1044962122311327879),(288,83569393803297),(292,12953460881),(295,14295408774),(298,106115355779217),(299,132504104681649),(305,1080969475564880040),(307,594282553745472044725884289164),(308,1031444175731146949),(312,1148541612991119529),(313,631424986976148929156377723034),(328,9445872513899338350798),(333,9076798001593164652711),(336,104465954029718),(340,382835107532316694),(348,1148524018992881814),(350,106114213675029),(353,17114013748),(354,463922444504342535),(355,7084364967106554347584),(356,76473634987712128990503090),(357,9076811516241478590662),(361,3542202753600629358668),(363,140750441873553),(364,12013584516),(369,1085493417432424617),(370,16980123700),(372,8301732974134400450693),(375,8449626711987857039533),(376,14362148949),(384,174830805057599),(385,508960089911697440),(386,53330676359185),(387,8892371092701013287062),(388,12953575596),(389,140204712976577),(393,495453140528439366),(394,11954053164698966728708),(396,1564844),(398,15436906601),(405,3689731649850717667334),(410,9003096602489420095684),(412,140202632241302),(415,8892344075504718577857),(428,8412652158497456267406),(440,1035947224662728838),(442,1567320846489067604),(444,224306412503116),(450,110621398517234025747955790),(451,4612235519711716900941),(459,77379554454056315170578525),(462,563012079385419817),(463,16980295893),(464,1103503968993730758),(467,3763559178885583716428),(471,12953395367),(472,38387453479846891496267846),(474,382845004546236437),(475,1148512474322116758),(477,9798975495),(479,8560320682276428357652),(485,9408839394920540651670),(503,604187283280763150677002821838),(505,499957289911566423),(506,68725181653069),(518,563001636642578458),(520,1139534415213011140),(521,990910679573102740),(523,604187585475324561788092661965),(525,9261364524272049627284),(532,1013430876934627473),(533,9408884439714182652111),(535,999917878962077846),(537,631423777459952433327488295118),(538,3285287),(548,9003002017000365523077),(550,9076766462650535428249),(551,292763115857379348),(553,1076479072627450006),(554,70126147164364877029589126),(556,15638118485),(557,122060220809414),(558,5152286701149666042906178862850184),(572,13429734148748914237484),(573,14363033704),(575,139103322218702),(577,139103053717710),(578,120410818642060),(579,16980353230),(581,8892267494514810273925),(583,792729751416569992),(589,1153060609606852813),(599,3689763195391356551244),(600,4649007398023202455628),(601,9076811514592278274198),(617,1842001386330562566),(621,4612194985665198825513),(637,106115288473640),(641,17114587340),(643,454917993894551572),(645,936857034120347781),(647,77078356133924276428005582),(648,20605305822063862181305002000046735396),(649,609136020754362200886062203079),(650,869299193432580246),(651,2854838430085597199352003123322540433545199764),(654,1062977070777794724),(659,999912929481638033),(660,144128933514870791),(661,9076694405056497369223),(662,134702926594214),(673,1148557009375387829),(675,1837521980522930254),(680,486445391383175204),(684,1080989269927731296),(685,2109625631959061982451267304226820),(697,1153045214430683344),(698,572019281996062765),(706,68725651185700),(707,37480722248663321169739820),(711,69825095983126),(713,633898146676441616215547707565),(718,16979066932),(723,6198790635076284760084),(730,9408821374473576038545),(731,2072640),(732,38085258954455229361668140),(743,5608458739296181100564),(747,1148557009174143191),(749,1153060607929024727),(754,1819524076029878304),(755,70126220681077911467049047),(756,14610384306913283522592),(757,140204578291884),(773,29139474219027),(785,83569058422837),(800,288265014660677676),(809,17114603644),(813,508960090515578897),(817,4612176966318283071541),(818,106115221471385),(821,968380035106226326),(828,1148550411634647175),(836,1153061708313116862),(837,113260906021007),(841,1013423728363749521),(847,722987208043732522256977526788),(853,15053106167432971141196),(854,609136323133165828765366542398),(855,31435871794176983291863047),(856,218254266122244),(857,31435797930627401569869830),(858,123709488275637),(859,222652312633348),(860,3318039),(861,224851335888900),(863,885524789128048197636),(865,3318025),(866,69827176177711),(868,4169459613798752854093),(869,127006345175193),(872,139103254085719),(873,1819524076835577921),(874,14905541237436853002284),(875,1139543212379906212),(876,1040435979876712617),(877,9408852905719489896601),(878,3689691127350883926025),(879,8254824484),(880,906210496653181138926179983422),(882,4685981960860726730799),(883,4021822604766240997454),(884,1040431031470203030),(885,1008875592206417944),(886,117108257235078),(887,3252517),(888,28715308972093318854197292),(889,959364587232329875),(890,972885831676231813),(892,3252519),(893,1842018978516606982),(894,9408965509455546138777),(895,3350823),(896,216057927548972),(897,1787960941393371154),(898,217707194990636),(899,126457864577158),(900,222105241501740),(901,224854020571180),(902,33852284393686771224117264),(903,572024230469156911),(904,213861052039244),(905,98531513050719486512644174),(906,5172638446277916394758454241657022),(907,9445746397715736699085),(909,9445746397715938083029),(911,3350847),(912,9408915964910768808070),(913,1148555359436914863),(914,3219781),(915,3252549),(916,3099287204209620992004),(917,17114833087),(918,140202162405542),(919,8214690355266556165292223898001429),(920,3763397025106856566790),(921,3252551),(922,3318087),(924,222657145061452),(925,175654130839355399),(926,217709342736460),(927,224307217989731),(928,222108194734179),(929,572017632124248084),(931,118210453455014),(932,3318097),(934,122060220498065),(935,9445818456959444811983),(936,55615273684231603673088087),(937,123709488152729),(938,3318109),(940,2072628),(942,3318111),(943,1040435979876663446),(945,14832083066),(946,4612194980714175078420),(947,1824004580007124998),(948,468429891147571241),(950,15301681193),(952,1099004218327990445),(953,9335137992517187502287),(955,123709353918617),(957,1955562061586669551620),(958,132506252222648),(960,1955562061588078952454),(964,936828446482432135),(966,77380587606840682627981486),(976,1080943082923106385),(977,4686036006805034360880),(978,1581180),(988,3837386693622905561120),(991,563005484932964393),(993,15089828488003660734473),(994,563003285104599072),(996,238713322386694149),(997,68727060865075),(998,14832804046),(999,9445818456959042101453),(1001,963886880570277940),(1002,999917878962176153),(1003,59927746158624),(1004,122057469034646),(1005,1044962122512515238),(1006,831929559901816493596499083329),(1007,37782732284078652932694038),(1008,123314012683421475182051360),(1017,1085487370991141009),(1045,5172633493307947764658478781366320),(1054,56631359103055),(1055,1107989974287294614),(1056,69827377741886),(1057,46733204037657),(1058,77380661294731738014687439),(1059,1071984270166614182),(1060,101553901355201108105232400),(1061,122106193817084351612461100),(1062,1015872),(1063,131945757745184),(1064,1013422079700615318),(1065,76170444067904166254772364),(1066,8449613206687674122437),(1067,9408839395470833500310),(1068,140202162692249),(1069,8523849820),(1070,10268893316),(1071,3320765255823988736044),(1072,8302025742199402438809),(1073,936832844864536709),(1074,9408852909568586088641),(1075,9445881516150925017260),(1076,119307280056404),(1077,66498890031568349148127273),(1078,119307280056406),(1079,140200081932438),(1080,140200082030742),(1081,9002997515050207035540),(1082,968378385838784662),(1083,887265758219247657),(1084,69827377872990),(1085,1108009217821393049),(1086,69827377872958),(1088,1035953273654026336),(1089,117108257234996),(1090,1153061705292906672),(1091,68010047315149913253265540),(1092,1148522370933604502),(1094,73752777004220178804973716),(1095,1148519071996018838),(1096,33854018585804027250196524),(1097,101715093651496),(1098,1841985443277717510),(1099,105015844151461),(1100,77077913376038260135559344),(1101,115458788458643),(1102,563003285440143392),(1103,855785096015585430),(1104,17114325164),(1105,14429986997),(1106,42540468498610616544782824196476829840),(1107,69825498669118),(1109,1148517421923115158),(1110,73753035317191154599231637),(1111,1153060608667254963),(1112,1085480221883375756),(1113,140203907358889),(1114,140200081932441),(1115,968375086901149846),(1116,127007486173270),(1117,84122639843460),(1118,10268876934),(1119,62126769250321),(1120,972878684850552965),(1121,76775054650753708889129102),(1123,201766424133708),(1124,33854018585810625662386222),(1125,9445881522749001547998),(1126,31133160660864922755940356),(1127,2140029502323630850052),(1128,623995533130310267332200071364),(1129,16980025518),(1130,37783101318059662709833774),(1131,563007134804353069),(1132,69825498636358),(1133,16980336855),(1134,936861432166858888),(1135,2072750),(1136,9076897063741395484820),(1137,3837377660034230853670),(1138,4169419059958408093734),(1139,508966138500735024),(1140,69827377856604),(1142,68727664943149),(1143,1581247),(1144,1148555360443424943),(1145,508960090515308561),(1146,130300517498972),(1147,131956697178221),(1148,436871705521209361),(1149,122060489080982),(1150,83015275585556),(1151,563017029805252677),(1152,32946549349750620708782124),(1153,72845418439608621499465870),(1154,125350030385157),(1155,116562259910788),(1156,68725651185684),(1157,563000536660877337),(1158,15503515688),(1159,563009334029361220),(1160,12953493678),(1161,1482926),(1162,1126021967331893458),(1163,1040453574210543748),(1164,382835108740366361),(1165,79172421296209),(1166,1139538264443338925),(1167,13221142548),(1168,15436669071),(1169,13826097307),(1170,1040450275608535175),(1171,314473646348514927369418973228),(1172,8560320698775009263749),(1173,140204511707358),(1174,140203907539137),(1175,936845491127328910),(1176,1085487370991157393),(1177,9076626829064135942164),(1178,8892267487367984693388),(1179,1745043),(1180,1148553160883421371),(1181,72543814246061062355009672),(1182,139104395731121),(1183,122060220833945),(1184,9445881518900375175340),(1185,9408924972111030304974),(1186,116011228922022),(1187,8302025743849005637831),(1188,9002984003701568995476),(1189,1148550411030372524),(1190,9408965510005369061569),(1191,140201625510042),(1192,563012082741321796),(1193,1148557009375387855),(1195,8523368657784918950023),(1196,631424986976148929156377723030),(1197,79167588868105),(1198,1581230),(1199,9445881521099733999806),(1200,495453140528439334),(1201,1107994922089595015),(1203,38387490413869084560539692),(1205,73752444818694071368491141),(1206,16174817457),(1207,140753663172792),(1208,9445818456959444779215),(1209,1153045214162247888),(1210,9445818456959042117839),(1211,68727664943205),(1212,118209849376915),(1213,972878684850667653),(1214,9445863504498644156591),(1215,1071953480082833553),(1216,127005942497455),(1217,8892402629996791210129),(1218,14832099453),(1219,1148524020201046182),(1220,123709958054101),(1221,15435898921),(1222,9076843046387410083975),(1223,122604070346814),(1224,572025879736934494),(1225,8449599695888791535749),(1226,140753663172789),(1227,131956697014313),(1228,12953575605),(1229,9261364533069014925476),(1230,122057334636689),(1231,8449437547608159715461),(1232,1108016912322150575),(1234,9002839869819446468756),(1235,9408852906269715611798),(1237,1144040764491153513),(1238,4685981960860727042096),(1239,9408924972110560370878),(1241,122058140147862),(1242,1040437629144105110),(1243,1581108),(1244,56631627399206),(1245,77380661434359821083853020),(1246,9076798001593970188423),(1247,864790642713690136),(1248,131951059410985),(1249,9003096605238333579460),(1250,1139534415213011092),(1255,77380661402831873436532908),(1256,37783101318059662709923844),(1257,16106987561),(1259,508942496181723153),(1260,9076694401757962453124),(1261,73751264213560905203613829),(1262,37782363340203724858834988),(1263,15301746793),(1266,77380661420846272550281435),(1267,12953395350),(1268,127005539819670),(1269,55528894382121),(1270,1153061708514320577),(1271,563012082606710825),(1272,1747442840008957956),(1273,140204712845505),(1277,1837530776884428881),(1278,12147925126),(1280,123315119582654135588864081),(1282,119860458823823),(1283,387322213545590788),(1284,567488191557648428),(1285,62126769381408),(1286,14429888659),(1288,123315119582646988293447712),(1289,76775645023141753129345174),(1291,1148550411634647238),(1292,572010485097603104),(1293,17114833121),(1294,1153061709319692478),(1297,34155991781788153232621605),(1298,140204712902849),(1300,792728651904958600),(1301,2072749),(1302,67708037221178442230464662),(1305,563003285440167968),(1306,69827377897573),(1307,68726725288021),(1309,175375997321260),(1310,53330676416537),(1312,8389361723),(1313,9408965508355497582782),(1314,69827176046639),(1315,3542180230654153293840),(1317,468422192754098183),(1320,4169459613798484017169),(1321,4132476041012858945552),(1322,30225285519868054475153412),(1324,3099287203109908037636),(1327,468396903785209861),(1328,9408979020803647135934),(1330,14429642884),(1331,68725651152941),(1332,15089828479207433445385),(1334,8892375605646690926742),(1337,1004420927289540672),(1338,468430992672219143),(1340,382828510462550021),(1342,139103724568726),(1343,140754603188439),(1344,9445701345220748083264),(1345,56630687506439),(1346,1135029716073300092),(1347,77380661380308928101482672),(1348,486445941273698372),(1352,118210252128422),(1354,200664764760108),(1356,69825297129531),(1357,1157494381789184064),(1358,117661570228367),(1361,9003002018100078477460),(1363,12818325536),(1364,14967038078),(1366,631425591586592153365460287678),(1367,572024229395554336),(1368,68727664844845),(1369,69823350923296),(1370,2576168106353119658525710400978976),(1371,3837377657284981891077),(1372,108312969494662),(1373,549499084701319205),(1375,436871705521192977),(1376,67076786151443),(1377,571992889958408224),(1378,9076798002144061317270),(1379,463926291520200745),(1381,1085481321462112396),(1382,33853944789827131569438764),(1384,563003286044188704),(1385,8389353557),(1386,1819489987478298665),(1387,727940178934488086356751859717),(1388,1085495069049110703),(1389,1076464776895651990),(1390,9408979020804318355649),(1391,9076798001594171441302),(1392,314465183056012789434441646124),(1393,9408947495606255362220),(1395,73752887684684622807072900),(1396,4686036002406786629717),(1397,15436415081),(1398,9076883578782177681577),(1399,633902378211985201893505482950),(1400,98967322140804),(1401,1824027674583752780),(1402,1783495277937418316),(1404,140202162454706),(1405,121502545199136),(1406,563003284902903825),(1407,9261364504478491115668),(1408,8892267488467496321164),(1409,8523395679932774531204),(1410,140202162454709),(1412,1085481871150817420),(1413,9445881521099734130863),(1414,792713258406576263),(1415,14631403599),(1417,1026922432013565992),(1421,33853944789819434383802372),(1423,468430992672694351),(1425,35737148006417),(1428,5172623582532897679568863211782182),(1429,131407076188294),(1430,33853944789819433645621292),(1432,101166210342935),(1435,1026943871617933408),(1437,9445872513900143747292),(1438,139104395731128),(1439,9335137996365948010660),(1442,855785096015429767),(1444,689131017068421252),(1445,609136020532996765652402487430),(1451,69827377766485),(1453,828746454143213701),(1454,10134634628),(1455,1237124),(1456,9076770979996407218326),(1457,74357424264358696855126184),(1458,16107503721),(1459,77077581330138582339649705),(1460,1031425481885761669),(1463,563000535318634528),(1464,52232909922324),(1465,1139534415213011077),(1466,1026913084218613784),(1467,13221666901),(1468,633901773564598946642567635120),(1470,9445881521099398504670),(1471,9445881516150522241214),(1473,1153061708313141438),(1474,1153061708514320574),(1475,14647165178680061501444),(1477,15435898981),(1478,9076770979996205965462),(1479,4685909894469454929945),(1481,9002984002601856114836),(1482,436884902143926289),(1483,9076798002144061571207),(1484,8191327264457945718919),(1485,9076838537839242788999),(1487,972894627769270408),(1488,508960090515251217),(1490,972894627769155719),(1491,114905475432540),(1492,1130525566757953671),(1493,572025879736934462),(1494,990900230252822661),(1495,1085481871150817416),(1496,9003002018649833898131),(1498,9408852908469007302810),(1499,1013431976446263501),(1502,4169459613797343305769),(1503,1085480221950484616),(1504,1062977070777794597),(1506,609136020754362200886062203014),(1507,68725986992196),(1508,1107983376009314367),(1510,1108005919353659542),(1511,125906229469332),(1512,140201893871766),(1513,62128917061649),(1514,968378385436033174),(1515,139104395731097),(1516,1148557009375502556),(1517,468400752277233669),(1519,8781695141205238923414),(1520,1031425481885646996),(1522,132503299301521),(1523,17114833137),(1524,1013422626436186257),(1525,1144046262788145329),(1527,1040435979876712614),(1528,9408911461862038323398),(1529,1837528577726980174),(1531,88859885128367218314510342),(1532,127008962560169),(1533,1842018980395655174),(1535,122057334636686),(1536,67707742059747067812823188),(1538,1013431976379072665),(1541,563000534513369133),(1545,72846562344937562689806512),(1546,73752334255331463746543741),(1547,117110136447109),(1548,118759605084296),(1549,101166815166614),(1550,101166815191190),(1553,68010194600840240605266056),(1554,292756517445337105),(1556,9261373532570816012438),(1557,572025879535558743),(1558,68725986992148),(1559,1148550411634647206),(1560,8560329705974331154566),(1561,828755250437587079),(1563,3468379737510098706453),(1566,2292152472784079615701248995540996),(1567,9261364524271848161428),(1572,10134208599),(1574,116561924366501),(1575,9335137996365679403184),(1577,140753663172761),(1578,60480052568102),(1579,9335083949870810767524),(1580,68726255427661),(1581,83572547723273),(1584,3837386660635610390535),(1586,2990417),(1587,121510263562405),(1588,47833453633555),(1589,77379554490089514397761688),(1593,51682885181459),(1594,1044928033289609351),(1596,27203708975707367282163756),(1597,4169432590551519699012),(1598,68725584339012),(1600,68727664713805),(1602,38387564205351728073662512),(1603,1148545463832322223),(1604,16107995241),(1606,34156250045217882449068076),(1608,9408852905719624155286),(1609,1153054010859307213),(1611,508963937866604583),(1612,1148555360443572417),(1613,8707854109071898083473),(1614,125906229338245),(1617,38386900045993434027507756),(1618,123709689569425),(1619,15101305038),(1620,1022438075987951764),(1621,53332622811168),(1622,1148555359906676908),(1624,8191327264456402321558),(1626,5839134799),(1627,1475820599486753849348),(1628,30225101070441715888963590),(1630,2140029502325107515398),(1633,495453140528029734),(1634,122060287959187),(1635,454892702778335252),(1636,1107985025880760470),(1637,968389931314954393),(1641,1918569482702643314692),(1642,138001461330070),(1643,7969682573058819367045),(1644,9445746397716005118097),(1646,8117526774614708363397),(1647,130857387729065),(1648,572025878663061566),(1650,972894629849669782),(1651,15302197353),(1652,3763541157889266212870),(1653,1035951070872674400),(1655,9445881521099197178046),(1656,972895729361297544),(1657,12012920852),(1662,968375085223280776),(1663,118210453504166),(1665,31131795439656287464644612),(1666,3837161484502867968005),(1667,436884902143983641),(1669,68726725238869),(1673,563003285439946777),(1675,8523849836),(1676,2576175538225075449395465706487852),(1678,46733808017433),(1682,3959857188),(1683,572024229798355023),(1684,123709488275664),(1690,69826370871355),(1692,3837206520499544596488),(1693,490945691066671136),(1694,62126769553449),(1697,15053106176229332729888),(1698,1842020078028251140),(1699,8389492795),(1702,1107989974085869718),(1704,53330676531225),(1707,104465954029703),(1709,1010196855158192875277879296077),(1710,1819524072808636460),(1711,8191282214715092287632),(1713,1108020213608800409),(1714,35738288988177),(1716,122058744201366),(1720,554003234286264358),(1723,468430992672546863),(1726,391835709247488007),(1728,6789203551128319410278),(1729,123710024589453),(1730,508963938873499696),(1731,5839118358),(1733,1085491219885859022),(1738,15089900570886466060292),(1743,9408875429213171417238),(1745,1148550412104376542),(1747,53882311630898),(1749,572025878461669447),(1750,69827377684559),(1754,1819524072808480800),(1765,117270416693095596282044460),(1780,1837538475210555468),(1782,4021858607171692167176),(1786,3556933651),(1787,572019281391763503),(1788,29140413947945),(1789,7305658333200229924999),(1790,132506252427473),(1791,1148524019798188182),(1792,3763586205431351590988),(1793,1148522370530853014),(1798,68726725247027),(1802,132506252222617),(1807,752176461297090601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x166424b893b04cd 0x2c0fb819303de 0x40c02480450702 0x76c21f8269001e) (w 0x335415a871483df 0x166429b88a10ebe 0x10fc0f785210a3e 0x13f4319862504d2)) (q (w 0x1340648381036a 0x3260ed800f0206 0x1464483839909e1 0x2284340867b0b32) (w 0x1344b182a10c0e 0x6d42a0836b0882 0x146a0f7c63309fa 0x78c2cc81f795e2))) (q (q (w 0x2c27e860704f6 0x99e00987f4843b 0xaac17b81e183c2 0x7bc15a821d059f) (w 0xe040da8633190e 0x2d941b580c9009a 0x7be007810303b6 0x335434684e70d09)) (q (w 0xc445b281e0843b 0x7bc29b821d05ee 0x6d431980c90882 0x3c081804d06d6) (w 0xedc0c28c748193 0x76c06481e18ac6 0x3260078103009a 0x40e19184c302b9)))) (q (q (q (w 0xa1a0c8c6250321 0x4fc13580fd0172 0x2d943e981b5008a 0x784005816d06d6) (w 0x166427e8191009a 0x32600783810192 0x32428d8607059d 0xdac1c085990322)) (q (w 0x13415c81e116ca 0x18cc27e800f036a 0x6d43198c870152 0x2372054c00f009a) (w 0x241c04f40c989d2 0x165462b85210052 0x88403b80c90d52 0x1a14303827b03c6))) (q (q (w 0x228466a82ab0d1a 0x2c27e86330326 0x78402480450702 0x3c0da804d0572) (w 0xa651580a90a6e 0x1a1401481030d51 0xae4024863319aa 0x2a429b81b5009a)) (q (w 0xafa014c323001e 0x1340da886f0016 0x882014c029001e 0x2a62e486850682) (w 0x13f4677853703ed 0xaac303800b19aa 0x13431981b50622 0x78c2cc833d001e))))) (q (q (q (q (w 0x12466a82a10152 0x6d418882ab04f6 0xa4007804d0c66 0x9a40fa40298702) (w 0x6145b340a98c4a 0x35c1cd827b0a36 0x158c27e863303ea 0x181c09f40c999be)) (q (w 0xa405484010192 0xe040da836b009a 0x11a42064029801e 0xecc22588c88153) (w 0x19cc33882070baa 0x18e432b838f065a 0x9ec44b40c990b6 0x8141c4885e81af))) (q (q (w 0x2904199832f0cba 0x319c36b40fd96de 0x231a081c5891386 0x216c32b86e1071e) (w 0x18e432c844b0c72 0x64643e88410766 0x76e420820d10f1 0xdc20f7c69713d9)) (q (w 0x12f44c441f5809a 0x876186851483ef 0x19aa167c6030f19 0x18d422642d18226) (w 0xb6e265884485ab 0x245216ec43f173d 0x18bc0bd42df87f2 0xc3626883ca82f7)))) (q (q (q (w 0x169a1a0c0bb0c15 0xb437a4371822e 0x8ae1158234805b 0x109211ac54f0d5d) (w 0x10241c581210dba 0x247c1df43958816 0x4c2a580c50733 0x4c2a583988737)) (q (w 0x16142b78bc08733 0xede1a284050cba 0x7f60ff81fd10a5 0x7fe24084b709e1) (w 0xefe34a864913c9 0x259a19fc481067d 0x1ce436a87111b96 0x2f3c5bb851c878f))) (q (q (w 0x15bc68b43cb8312 0x21e21e5c3cb0803 0x18bc4a043f387e6 0x195c2bf8d5c881b) (w 0x12ba226c6390192 0xd24205445795d2 0x3c46a286fb0693 0x18cc576891288bf)) (q (w 0x17ac107854088eb 0x7ca273c62b0c22 0x152c2dd83bf1bfa 0xa6434344e98d2a) (w 0x12d40e781d50526 0xd5c1c080250c92 0x6142fa83e107ce 0xc74129858d05c6)))))) (q (q (q (q (q (w 0x1a542a584e915d6 0x1a54450868883ab 0x4c20181d50986 0x100c0ea88a08527) (w 0x12045da42998026 0xe042e181e30282 0x273c30682930b82 0x130c20181d50532)) (q (w 0x13c20a0c6950026 0x130c0a0869507ce 0xa20a0c1410922 0x2fe4618800d0012) (w 0x361be837b09fa 0x89a014c69909e1 0x5045b28c89001a 0x3620e80130a96))) (q (q (w 0x2ed410d86051159 0x6141c0813d0902 0x2fc419c85c716ce 0x1084211835b01da) (w 0x130c00684fd0806 0x152c5b28c89044e 0x13ba0c2c0130282 0x23443038e030cf6)) (q (w 0xe041ab84430902 0x1341e1800903c2 0x2fe40d58cdf1862 0x244c3e8400989fa) (w 0x61424e80088357 0x2d946448227001a 0x29c201841d0282 0x17f2004c0130a96)))) (q (q (q (w 0x1074618400d9c02 0x322427e8b650a96 0x284a0a0c013044e 0x12a4006826b021e) (w 0x36b40a081ad0bce 0x13fc29286391902 0x322411388011006 0x4c2a580a716ca)) (q (w 0x61605388008283 0x20020eac00b0fa1 0x7860ea80a70732 0x1dfc1c284a906f1) (w 0x7540f08bfb0437 0x174c31c8c811b5a 0xcc29280090282 0x2440180a71002))) (q (q (w 0x30cc15d87d083c3 0x339c01980b917f6 0x140456086b08527 0x1e9c149840b120a) (w 0x1cf41bc842508be 0x36b425487fb19d2 0x6b431c8c810bce 0x78467388011006)) (q (w 0x4c2a580a70066 0x10920f0c5250012 0x1cf467486b1015a 0x3c418387a68527) (w 0xa66673841d01da 0x1fec20585091a2d 0xaee05380131002 0xaf615e844d0fc5))))) (q (q (q (q (w 0x314171c4750fa1 0xa64212835b057a 0xaec39c87fb19ce 0x2b4c31c8c810a4a) (w 0x200c05388011b5a 0xa6600481410026 0x334c008c2330021 0x2fec37d84250f4e)) (q (w 0x127415d829919d2 0x115c1d3837908c6 0x32040f0852515a6 0x244018dad0c72) (w 0xa6605380131002 0x2b6415dc1e50fb1 0x1dac68b858301fe 0x32041d38711093a))) (q (q (w 0x2b4c3d386391b5a 0x174c009854b1006 0x13fc29280090282 0x75215ec29909fa) (w 0xaf40788395018a 0xaf614c84ff000a 0xde437d839903a9 0x2b4c31c8dad1902)) (q (w 0xaf414c80091006 0x12740088292860f 0x115c1d3800d08c6 0x1e9c31c8dad1902) (w 0xaf4183880315a6 0x78429280090026 0x86a008c29909fe 0x4440041e19bd2)))) (q (q (q (w 0xe6c3e84011814e 0xc74575854b0796 0x29c40080091006 0xf1a10dc0130022) (w 0x3fc3f18c1d0576 0x1274575816b056e 0x18e464087fd07e6 0x174c5c58ad31b5a)) (q (w 0x200400488030282 0x1e9c0098011014e 0x2d5c3fc40098436 0x2b1c41040119006) (w 0x112c32c4141903e 0xc24151421b8c76 0x243f34293855a 0x12ec5cb42998fca))) (q (q (w 0x3545d842bb8c5a 0x12f438b8972857b 0x4c40228886860f 0x4043a9843d12f6) (w 0xd5e1f68b008673 0xdf605380071015 0xb4a1cac5870bb1 0xdf440b439996e2)) (q (w 0xe6e1d68daa86fb 0xeae1d583a910f1 0x62c1aa8ca90a3d 0x129456843c78c4a) (w 0x82410685348797 0xfce26488fa841b 0x13ca225c4b70e35 0xe82226c4ef0726))))))) (q (q (q (q (q (q (w 0x15544d643a18a26 0x9d415789da88af 0x4f4240846088bf 0x192409e827288c3) (w 0x22944be826484e7 0x7c6188834303e2 0x99632484c90d0d 0x2a1a1a1c1730d75)) (q (w 0x11f443044758d2e 0x180457f44c987f2 0x13ae13a88b689d3 0x10f407d83ff134d) (w 0x140645c838089e7 0x492289c54f1511 0xcca28ac11f0f86 0x27ec3e2451d845e))) (q (q (w 0x350c251849f06f2 0x14d62bf8d168a47 0x27c229bc4a503b5 0xd4420945398e22) (w 0x15364d08b628a77 0x1ce21d0c6050741 0x1f5c68b455588de 0x15fe03e89348af7)) (q (w 0x59a2c0c099001d 0x14f434641678226 0x190c354459f886e 0x169e06c8cd68b43) (w 0x195207ec0fd09c9 0x16f623784df0712 0x7c22e8c5eb1255 0x7c634c827105ae)))) (q (q (q (w 0x17ba138c1ef1285 0x128c26f45e18b16 0x179e24684ec8bc7 0x17d664e885d107d) (w 0x1d3a301c4bf12e1 0x24443e844bf897e 0xe2e1c588fe8c17 0x14e231dca5f14b1)) (q (w 0x19243434539803a 0x51c58446458c56 0x368a323c08d02b6 0x18340de464f8b76) (w 0x92424741bd8c0a 0x2e9c050424992ba 0x1f4400587ea891f 0x197e244853a8017))) (q (q (w 0x38e13a82b101c5 0xe9e2528dad074d 0x1efa230c4b708c1 0xe3458d466188c6) (w 0xab615687d08cd7 0xb4233dc26f0bf9 0x12ec20642d1958a 0x20740048810881b)) (q (w 0x19fe4ca87d08cfb 0x1a0602180410541 0x202a357c31116fd 0x257235ec8170012) (w 0x152412b80490442 0x2640da813b0c32 0xc3c49b800f021e 0x10044c1413b8c66))))) (q (q (q (q (w 0x17c42c58568836b 0x4ec3be833b0be6 0x200c43c85a3036a 0x5ac278849d0986) (w 0xdec17588010d42 0xe8a09dc48907ce 0x130c40180810802 0x1a8427883510912)) (q (w 0x12241f382eb1002 0x106209dc7ff0276 0xdc400780b9175a 0x18040ac80ed021e) (w 0xfb449b82df027a 0x1a840b584b709e2 0x1e20b5c3f90f4e 0x12340b5838107c2))) (q (q (w 0x1ffc09d830f0d42 0x200a03cc7ff1c2a 0x13c4231885b0d5e 0xbac40083e10972) (w 0x1e43fa80090fee 0x10da09dc7ff0d42 0xfb41b880ed10a2 0x324c1c083fd067e)) (q (w 0xc3c25e87a70d42 0x26543e880c50276 0x18d43ff86a10106 0x1fd43d380090fee) (w 0x228c3e8407980f2 0x1ffc70a80788277 0x2cf4008880080f3 0x1e415a896f0d2e)))) (q (q (q (w 0x3fc4da40118ffe 0x200a0b5c2b505ce 0x5d456641b590b6 0x6640e281c303ce) (w 0x3fc09582a100a6 0x1ef442d846f08ce 0x26dc31c8d271a2e 0x200440187fd15d6)) (q (w 0xad43ff816b167a 0xcdc06e80790ff2 0x443fa896f0d2e 0x279a008c2b50ffe) (w 0x2a8a008c01101fe 0x23f410e416b8c4a 0x5844ae85cf0f7a 0x95e3d387f90f1e))) (q (q (w 0x2994012802f0395 0x251420a8419088a 0xacc1d7821d0a5a 0x339c3b4421d8496) (w 0xeea19bc7bd0ff6 0xd540918a07126e 0xcfe0b08345066e 0x1c9c4018af509c5)) (q (w 0x14e41a58b0b07a6 0x2a8c3008625066e 0x118c20e8635067e 0x11b43fa846708de) (w 0x30405c878f02c2 0x1ef462d87a70176 0xd3c09e8b0e867f 0x351419b814d06f2)))))) (q (q (q (q (q (w 0x104c0918345010a 0x316c19f87f7088a 0x2e4060821d0f7a 0xc3c3c7816104ae) (w 0x119c23784630f4e 0x2574173846d0fea 0x2163fc82eb1002 0x9a40d7808b1205)) (q (w 0x105415e83f9001e 0x145a10ec3550c4a 0x88212bc3e50b8a 0x2da044c1af0112) (w 0x349c56640b784fa 0x200c6fc86391a2e 0x16fc2e1826b0ffa 0x3c0d7808917aa))) (q (q (w 0x299412b8269016e 0xd3c10e8445081e 0xd1419b84ff06aa 0x119c2378463061e) (w 0x92c173846d0fea 0x21404187bd12ba 0x1ffc00882eb1002 0x1c3205bc0790ff2)) (q (w 0x349402b81c711ae 0x1fec67381750d66 0x2a8c222421d8f7a 0x189423180b70826) (w 0x21404b8083043a 0x1e9c237895d0402 0x1fe423687f5064e 0x1e400882eb1002)))) (q (q (q (w 0xcc46740858ffe 0x9bc136817302de 0x39c1428289001e 0x1ef404280b901aa) (w 0x1fd44ae82010106 0x1fe4175880108da 0x9b454a408380f2 0x21668b82850b06)) (q (w 0x25e25385b310f1 0x345c05bc1eb0511 0x1ac404b873c81ab 0xa24137817d0ef6) (w 0x2afc3de421d850a 0x92e130825d0f1e 0x35404280971599 0x259c26c866e810b))) (q (q (w 0xacc36c87fd046a 0x21410e81750f7a 0xa2413585fb04da 0xc3c06a8d17050a) (w 0x200c31c846708de 0xbac40080830d2e 0x1e9c03c87f90ffe 0x69411040858022)) (q (w 0x21e44ae808d0b46 0x25e0b084d90f1e 0x87628282810bf9 0x17ec36c82350ff9) (w 0x87610e828304d6 0xaf42228a6510e9 0xa0c1e3826b001e 0x1fec0f586250ace))))) (q (q (q (q (w 0x118c68b821d159a 0xacc05c846d0fea 0x2abc1bc86bb0066 0x18e4187825d012e) (w 0x119c04186971006 0xbac40087f908de 0x2ec06087ff00f2 0x25e00887a7010a)) (q (w 0x264c3fd8ce70235 0x1fdc01d8937001e 0xcc02b81970246 0x1ef455783790d76) (w 0x121456589308077 0x98403d895d1612 0x3c044895c8237 0x24dc13085a30236))) (q (q (w 0x58426c878f10f2 0x30405d80970076 0x200c31c80850172 0x119c3fa80830d2e) (w 0xc3c231846f08da 0x1fe43ff82eb1002 0xee00887a700f2 0x24411085c30369)) (q (w 0x20e187895d035e 0x1384401849d1295 0x1e3c0b082e710b6 0x24dc041800f0236) (w 0x1fe43d380c50fea 0x24244b682eb1002 0x1e43ff82eb1002 0x123a041c03b0022)))) (q (q (q (w 0x5540ae8143093a 0x1e3c0078087021e 0x92c55f893701ce 0xc3c05c8c2d0fea) (w 0x1fe43ff82eb1002 0xec00887a700f2 0x216c40040118f7a 0x20a044c2eb010b)) (q (w 0x22cc0da40118022 0xbac400803b0022 0x160a008c9b70ffe 0xee1c483df18ca) (w 0x3462041c6d11025 0x2ec65c409788de 0xd4c1c0411b850a 0x92e25a8644843b))) (q (q (w 0x2174007827d1111 0x98657985e484af 0xa12173c3e909e9 0x1984435401b8036) (w 0x32e06587d0866f 0x1fda19fc30f1aad 0x238200cc8010032 0xfd442f40e981d2)) (q (w 0x29c61688008697 0x4b42d38b4886e3 0xeee24f8422875f 0xf1e1c087cd0a75) (w 0x56a1fac3f910e5 0x244a1fcc08d064a 0xfc2200c6490e46 0xfc6491814d00f6)))))))) (q (q (q (q (q (q (q (w 0x1f9a169c63f05a5 0x232a207c7e5014e 0x2352244c5c70996 0x101432e448f8b56) (w 0xaf225cc90f050a 0x1f2c25c42bd891a 0x23413144b98ae2 0x1ec012850b014a)) (q (w 0x17c431b88f484c7 0x142425744cb8d06 0x2e4a257cc810caa 0x134429344f5888a) (w 0x14263008c3e8a0b 0x3142fd85071231 0x27402287068a0f 0x142e490807d125e))) (q (q (w 0xe0228bc57b1ab9 0x1ec5518351090a 0x1ad43e8452d8f9a 0x14ee26789408a73) (w 0xe0206dc0db0fa1 0x15a65c2854984ca 0xdfe1bf84c50865 0xa1213cc2790fa1)) (q (w 0xccc102844f18f2 0x119c2704433865e 0x169e300899a8af7 0xde220bc625082d) (w 0x29142ee45b3870e 0x28d408d45bf8b5a 0x171631c88ed04da 0x1d422e7cc850661)))) (q (q (q (w 0x79c36f45f18aa6 0x79e3eb83330cae 0xb6a2f9cc930701 0x1f4216dc6db0d32) (w 0x60c3e842ed85da 0xa3e14787d08307 0x1f42322c83f0fa1 0x3943e842e185c2)) (q (w 0x34e06987d081cb 0x1f42067c0cf0fa1 0xa343e840df81be 0x3ae07587d0851b) (w 0x1f42314c6290fa1 0x61c3e846278c4e 0xabe15787d0830f 0x1f42158c2b10fa1))) (q (q (w 0x9dc3e8427584ea 0x6260c487d084ef 0xafa0c6c18d0fa1 0x9fc0c942bf84fe) (w 0xbd613f82f48327 0x1f42145c28b0fa1 0x26943e8466191c2 0x1a8646987d08d07)) (q (w 0x1f4210ac2150fa1 0x267c3e846af92d6 0x1b1e50687d08d6b 0x1f420cac1950fa1) (w 0x2c4c3e845438a86 0x1b3e58287d08d9b 0x1f42368c8610fa1 0x2f843e846d596d2))))) (q (q (q (q (w 0x1b765f287d08db3 0x1f4236fcc170fa1 0x33243e846e199ba 0x1bee64e87d08deb) (w 0x1f42383cd4d0fa1 0x22ac3e842c7858e 0x1c564df87d08e1b 0x1f4238bc9fd0fa1)) (q (w 0x26c3e846e98dd2 0x1b2e36587d08137 0x1f4238dc27f10a5 0x11543e8474f9332) (w 0xbbe17787d088ab 0x1f420fec27f03f9 0xa4c3e844c98992 0x13ae27587d08527))) (q (q (w 0x1f42274c4e90fa1 0x17d43e8445f88be 0x38e07187d08beb 0x1f42074c0e90fa1) (w 0x9fc00c41bd837a 0x9fe20087d08033 0xa2200bc0170815 0xa1200fc0c7003e)) (q (w 0x168434444018172 0x18722d0c62b0d1a 0x223213bc64b04ee 0x18b456f461d887e) (w 0xfe61fc81aa8ed7 0x2b32322c2b10c89 0x7a468b477f88ce 0x206a3c1c16f0382)))) (q (q (q (w 0x1e16407882503ee 0x10445c684b304d1 0x32a3c5c3f70872 0xff4230478d83aa) (w 0x17fc307828e8f77 0x1f0e0b78dec8f83 0x12ec36d839310c9 0x1b6e08084368727)) (q (w 0x71a2c1c38f0b05 0xfec57347c580ae 0x24241db8bc687f7 0x9e437943b788da) (w 0x351c0ba85828de7 0x14aa0ecc1d91a4a 0xab4150452b809a 0x65c26945838e9e))) (q (q (w 0x324c2b445158a2a 0x1d3e26186950ad3 0x13d443882bf01a1 0x13d630086130c2a) (w 0xcba3e3c097171d 0x17fc1d045178a2e 0x1f2e34a8b7e8743 0x7860f0871f05f9)) (q (w 0xbf636e807b1595 0x11bc23381e91569 0x195c0b186c50666 0x15ea0f4c63910b6) (w 0x41c074471f8942 0x3a631486350562 0x20aa01fc03f1979 0x15e411b88a10c6e)))))) (q (q (q (q (q (w 0x1eea11bc1e511da 0xbec6fb47bb8c92 0x133c35388ae8fa3 0xbcc46f899d13d2) (w 0x1f5e21e87d48fa7 0x1462415c0c50511 0x35c241fc0c5123e 0x21f2422ca450406)) (q (w 0x43421b48538b62 0x302a086c63507fe 0x18d433045f98bf2 0x19743318bc690c3) (w 0x314219466388da 0xd22219c1631432 0x130466c4349818e 0x21ae2ca838090cb))) (q (q (w 0x1b44015885d0379 0x10da015c0e31106 0x7b2094c42d0252 0x14b2368c7c90d6e) (w 0x23b4425452d81ce 0xe1c25484ab0e72 0x1d462d286390ea2 0xe1c69a82fb1945)) (q (w 0x23b42d28bab1322 0x12ac1d8484b8c72 0x132a1d5c3ab0b5e 0x29c40e43b188c6) (w 0x1c842a244cb9022 0x318436847218a82 0x3d4001806090e7 0x1c7c39c851680c3)))) (q (q (q (w 0x1ef228bc16515fa 0x9e414741898312 0x246c3d04279819e 0x21d608386f48f43) (w 0x6aa43fcbc70309 0x157c0094887975e 0x22362ab80129117 0x1ef244bc5530025)) (q (w 0x37430e406780ce 0x7460e887bc8c3b 0x66a451cbbf0701 0x8bc385419b82ea) (w 0x2b0c197833305f2 0xb6e21e82da914b 0xb4a1d9c3b31121 0x1ff2169cd070712))) (q (q (w 0x6aa448c7f7112e 0xabc13a82a3034a 0x77c04381b69153 0xc8c267874d02ba) (w 0x1a141f586a89157 0x23410c820f0142 0xf1a10cc4f50356 0x1f340a844f5888a)) (q (w 0xb0c3d3468589a2 0x22ce13a8d9e915b 0x9d445982af10e1 0x4c10c88069167) (w 0x204c0418ceb00fe 0x141438388ab0702 0x1e54191813f07e6 0x18bc19382751166))))) (q (q (q (q (w 0x22b40b1815f022e 0xc8c31788a88433 0x152664985488e0f 0x13c41c886e10885) (w 0x11361c08ca7089a 0x184c22685cd0355 0x1136261895f1706 0x329421481f50799)) (q (w 0x8844a780770292 0x130c33b81ab0126 0x1dc47881aa80ef 0x1d3c139844d064e) (w 0x166a03bc1170986 0xd4465483a308aa 0x2040728bb70886 0xe4403a80308127))) (q (q (w 0x3942b5809307d2 0x225c3c840318102 0x1d63cc87930f36 0x329c176828b0061) (w 0x286c14b80770702 0x3c3a782730e0e 0x18bc089810f0212 0x58c10c87f90986)) (q (w 0xc619188ad022e 0x52417486e100e9 0x13a40ad81951572 0x24ac10b86010c26) (w 0xa8c2a68b630daa 0x3c072874f0062 0x44c08781090e0e 0x18bc13a84c30646)))) (q (q (q (w 0x57c0b182190ff2 0x8040d54031915a 0x136c6a388e70b72 0x1ef411d86670ae2) (w 0x1c8203ac62f046e 0x6ac654856d0362 0x9fc6528263091a 0x2403a87971012)) (q (w 0xc9c0ea85250c5e 0x130c32787170136 0x1de13a83230132 0x12340d585090e45) (w 0x9fc6528263101a 0x206261879b0012 0x9d404c871700ee 0x130c32783230136))) (q (q (w 0x1ef4040855f064e 0x9d404c87171002 0x130c32783230136 0x57c3fb83271436) (w 0x44c084800f0f4e 0x9d407f83230132 0x24c424540778062 0x208c325814f05fa)) (q (w 0x1a1403a8aad07f2 0x209400988070426 0x1ec0418b3701ca 0x1e5440f881316be) (w 0x1494193815f02c6 0xc8c04d811303aa 0x13d2040c03100ee 0x200403a87b305fa))))))) (q (q (q (q (q (q (w 0x1ec00382130d0a 0x59400987870f52 0x3c38b86eb16ea 0x26c04087af0f56) (w 0x9d419180990212 0xc40ea85250cce 0x1d616180770226 0x1de13a89e90355)) (q (w 0x1e42018c03100ea 0x1a0a03ac7930012 0x10c18c82a70bfe 0x6aa040c2750d02) (w 0x4ac01187c10dea 0x24e07f82b101be 0x6f4040889b001d 0x3fc15880db0256))) (q (q (w 0x43c5a240818126 0x10643e0831f1572 0x123406881ab126e 0x722049c60d0bfe) (w 0x1e44652807b0046 0x1e9c004815f001e 0x266084810f0102 0x8c0138c2300e9)) (q (w 0x2643d5800f02be 0x8e040810f0212 0x155c42083290381 0xa843de849d0332) (w 0x8a04cc89f1366 0x5b418c8099130a 0x1f0434188010356 0x11842ff82750eb2)))) (q (q (q (w 0x18cc35e860d0c12 0x18d401880930cfa 0x50c1f487888047 0x10c34981550702) (w 0x18343048461053e 0xbb418c4099810e 0x1d404c82a10137 0x2d7c38b87a702be)) (q (w 0x18d4049802301ca 0x2c2440c40238102 0x200431c81ab12ee 0x1ad43ac807b102a) (w 0x6aa049c27501ca 0x24c5af8099842a 0x1a92049c7f50012 0x110c25b84ef0eb2))) (q (q (w 0xfa41f68381194e 0x19f403a809307c6 0x2043d3815f0046 0x70a03ac3270062) (w 0x3c013809d12b6 0x1cc0cc8217041e 0x22a415187bd15d6 0x260418f816d021e)) (q (w 0x6ac49b828f0cc2 0x1e9c03a862901a2 0x1ce011808104ea 0x1cc03ac1130131) (w 0x58c3ca40238046 0x5943d640738f0e 0x18d403a409382be 0x2cdc1ad82e280eb))))) (q (q (q (q (w 0x4c21285591102 0x83c0ca809c8287 0x18a40d586df011a 0xc641518143100e) (w 0x39435a82ed00f6 0x9d404c80ed16be 0xbc60a88068133 0x39435a87c10286)) (q (w 0x17fc13a80ed16be 0x83c22e402f8c1a 0xc640d581950542 0x39435a82ed08be) (w 0x117204ec5ff04ea 0x93418f800f0d02 0x201c41181ab126e 0x18cc41080130ea2))) (q (q (w 0x20c412802f013a 0x58c40988270132 0x24c03980750f4e 0x27601880230102) (w 0x2746758c1d0355 0x209404c8633005e 0x58c41388130106 0x24c03980750f4e)) (q (w 0x8e04080310046 0xbe2be838b0a25 0x1fda039c0810f4d 0x24e3fa80758012) (w 0x3943a6807d0299 0x120409e800f012a 0x25625e86c70226 0x191c0468d8306ad)))) (q (q (q (w 0xfb417681ab0632 0x56c14a81568133 0x1cc0af878e813b 0x2adc3fd40998132) (w 0x20d2072cd5d0d6e 0x20ec41c882f12a2 0xcb463980e50287 0x20b20a6c1c703d6)) (q (w 0x31cc68b80e502e2 0x50c19681c7029a 0x9a400780330fee 0x183420c834506a2) (w 0x88c10780530556 0x54c4f480a1013e 0x2fa404d81ab02a2 0x7fc24e838100fe))) (q (q (w 0x18a43de827509e2 0x1234432893701a2 0x1a945b280730a72 0xabc19380310eb2) (w 0x27204dc0990046 0x3c09e84b7010e 0x26c1f483f10702 0x1234068893710ca)) (q (w 0x1d6401180990d4a 0x25204dc3270062 0x12dc635809d010e 0x15cc2214095827a) (w 0x2541c082e707d2 0x52404e4095994e 0x254260808f10ca 0x26401886a50102)))))) (q (q (q (q (q (w 0x26c01183270eb2 0x1fe4039815f0f1e 0x15ea011c07302c6 0x1c7c57040318436) (w 0x18d45e44073955e 0x256307829a8103 0x226a04cc695097d 0x344c0c2409b8212)) (q (w 0x27e1e58184813b 0x105a050c0e7078d 0x18ac24440e586f6 0x4f6316837e8213) (w 0x6120a1c43d0725 0x187c081414d95a2 0x53e13a82928207 0x10320a8c2b10be9))) (q (q (w 0x18b429d41538d2a 0x5c6569818482b7 0x123a0cac2071089 0x18ac39041bd8b5a) (w 0x70e315859e8383 0xeaa0e4c6390d89 0x30c00b41f586ba 0x7fe27c8234802f)) (q (w 0x1ef2107c2510f79 0x60c3de421984a6 0x8d612187bc8307 0x1ef211bc25b0f79) (w 0x159c3de424384ba 0x9462b187bc849b 0x1ef2129c5650f79 0x97c3de425b8566)))) (q (q (q (w 0x91e12387bc84bb 0x1ef2122c2450f79 0x1b43de406f80de 0x1ae03587bc80db) (w 0x1ef2032c0650f79 0xadc3de4187830e 0x98e15787bc84bf 0x1ef20d2c1a50f79)) (q (w 0x6b43de41a7834e 0x62e0c587bc835b 0x1ef20d4c1a90f79 0x72c3de41cd839a) (w 0x74e0e987bc8397 0x6da0e7c1cf0f79 0x6e40c941b78372 0x9ce0dc856a8327))) (q (q (w 0xafa038c1b900e1 0x12bc0c241b98372 0xa2e3e18d1684ff 0x147c28c81f90325) (w 0xa4e486854483f3 0x1a5c12184fb1109 0xa4e3198292852b 0xa5e415850d1a39)) (q (w 0xc3c15081a512b9 0x21e214dc25b0226 0x36d214fc5a309b2 0xace0af82af9646) (w 0x1aca15bc6250a41 0x35432042bf9496 0xb9e0cb86d085c7 0x1ac456a81d90bd1))))) (q (q (q (q (w 0x1dd43c080bb0d6e 0x76628a81970f92 0x13941d4821b01f9 0x1ee435885e88437) (w 0x86c270434583fe 0x48400a82868437 0x94c0e743578182 0x1420e7c25d121a)) (q (w 0x3c1fe83810116 0x299431a810d086e 0xc8c1868d5e80a3 0x3a045c113027e) (w 0x18540e1410d8352 0x4fe66582b91bfe 0x2ab4346853d1809 0x17242d042b98c66))) (q (q (w 0x1d9c204435d864a 0x135c2df885e86ff 0xe2e31c846f094e 0x91e10c824703c5) (w 0x8460d282110541 0x57430989210db5 0x40431684cf12b2 0xfdc1a884488727)) (q (w 0x243412d89868747 0xf1e11b80a48757 0x96c1b6804d0ebd 0x6da1b6c2930612) (w 0x243fa43cb810e 0x4cc012885c879b 0xad43bb80dd19ca 0x18643564025887e)))) (q (q (q (w 0x3b415082a705ee 0x4ce319890d0846 0xfa660c8067001d 0x7321f6c0070fe9) (w 0x45415043f18316 0xf4090440d8352 0x157419b40398072 0x22e267808a866f)) (q (w 0x104a025c04b036d 0x38a20bc497069e 0x2d2c5b04419830e 0x13f40c589288887) (w 0xd544a4444984a2 0x1156490815c889b 0x2d82221c3f70885 0x1bb2022c041008a))) (q (q (w 0x1176097813100ce 0xa8415380d703a5 0xa840d281e281af 0x9ee44788a104f6) (w 0x74a22fc1890db1 0x238a0e9c90d04a6 0xd0c1bc44618aba 0xd0e46a85771a4a)) (q (w 0x1f6a240c38f1659 0x282a244c90d04a2 0x194586448b8046 0x35e06b81d0891f) (w 0x12be15180af0399 0x341225bc2fb10a5 0x35dc37844bf80b6 0x259c338831310f2))))))))) (q (q (q (q (q (q (q (q (w 0xb12189c63909f2 0x6940a744c1894a 0x28b20a7c2e10c16 0x5aa26dc36f0ed6) (w 0x2de2274c269092e 0x13d649e85610b12 0x146459f8c4f1899 0x2cec1668611048e)) (q (w 0xb36126861f0b12 0x42423f8d631375 0x2f12084c4bb0c5a 0xaee31684bb0576) (w 0x16ec44c81f309cd 0xe0418b824a83e7 0x169a0a1c2db0286 0x63e2cc818f06a6))) (q (q (w 0x18ac1d586151931 0x11f425a84f08497 0x112c4ba838085b7 0xf2a183c439060e) (w 0x133c37e4353811a 0x19c036800e8797 0xf2e32183ca8897 0x9f4225447d8d52)) (q (w 0x97c07f88710262 0x198223ec47d0882 0xfa2067c0f9019e 0xfa613a88930d5e) (w 0x198438680df0219 0x37e449862f019e 0x18bc267832312b1 0xf0c29584da821b)))) (q (q (q (w 0x10c4495842f0c36 0xf0e31784cf0646 0x1aa408984470c86 0x2d635480b508fa) (w 0x98c0d4811509d5 0x11ee113847a822b 0x59e267832302cd 0xbc205ac47b016a)) (q (w 0x142c450447b844e 0x2ea4595842c88fb 0x18b434386890c26 0x127457d88ae885b) (w 0x2a9c3478a611112 0x97c083827b0b22 0x86a23fc0130fee 0x11fc400821b88da))) (q (q (w 0x1a3c53f447f816a 0x97c0378c18896b 0x59425a84410f26 0x14404a8af88883) (w 0x142c0378bbf16b6 0x864333879d150a 0x14612f810704f6 0x11e40bf86ef0edd)) (q (w 0x11b400f8585178e 0x7940288a370cc6 0x97c2e9810704f6 0x59422082c305e2) (w 0x14605a801308fe 0x37c067812707d1 0x97c317862708be 0x2f9c1db880081bf))))) (q (q (q (q (w 0x14418e80df0a96 0xfcc1c04051816a 0x2f9c05a40df861a 0x133c61483c2824f) (w 0x19aa0bfc62d0226 0x342c05e80c3068a 0x1e9c258840918fa 0x139427083a90ffa)) (q (w 0x4c2e9889d16de 0x199c400824108da 0x2f602880b5024e 0x190c34789530521) (w 0x6143fb813d063a 0xc742a583b71002 0x12bc0d281aa8187 0x6242a5826304ea))) (q (q (w 0x2f4061862f063a 0x1fd405a8051088e 0x33c2028c7f90fc6 0xef427840b584be) (w 0x1a4428785d70926 0x28ec17f40bd8976 0x1fdc05e88008187 0x112c05a40bd8012)) (q (w 0x1fdc26a886d09e6 0xd7c29740b58012 0x27442fd832b191a 0xa14144847103d6) (w 0x210c4858d1d0036 0x7c05a87a7018a 0x89c56987ff0972 0x2d602880bd0ffa)))) (q (q (q (w 0x57430989211921 0x2f631684bb12b2 0x3c1fc806b05d1 0x2f436384bb0222) (w 0x25ec5cc800e817b 0x13cc44981010672 0x1fdc25d84d510da 0x4f617688a0824f)) (q (w 0x1e9c45f878f017a 0x1ffc3f180b5024e 0x1fd402880090fee 0x2f63298050816b) (w 0x25c430d896306dd 0x10f412f87d7180a 0x6c14b866a824f 0x1e9c0628d1d003e))) (q (q (w 0x18b40a9812703ca 0x2d434a85d30976 0x243fb80bd00a2 0x150c40040bd80a2) (w 0x2f605e80b5024f 0xf842e083b10131 0x1a5464987bb0702 0x8640a9c62d0976)) (q (w 0x14405a869502b6 0x14400487f7017a 0xc5c1c940518fea 0x200205ec051016b) (w 0x7ae028815b93e6 0x26dc3fc8d130f4d 0x2f602880bd03d6 0x10b20f5c051052a)))))) (q (q (q (q (q (w 0x7ac2238317099e 0x2f602880bd0d2e 0x18b40f5c25b03e1 0x1e20f8c0bd00a2) (w 0x14405e81f10ba6 0x1a640b340bd8fea 0x86605e847a83e3 0x1e9c06283710ff1)) (q (w 0x14410c87f7052a 0x2f404987f5017a 0x2942028c051136e 0x1aa40b34093847e) (w 0x199c54d8a80817b 0x2cb400d42198ba6 0xfcc2da4227837e 0xa140dd8a088483))) (q (q (w 0xd1c63d41bb837e 0x239c1a585de84f7 0x24411042919a16 0xa7405781ca8123) (w 0x208444b8812852b 0x47c5348124852f 0xb0e1ae88de853b 0x1ed2174c1850fed)) (q (w 0x21ba178c3b711be 0x24343d3810704be 0x186c42b42ff80a2 0x199c55483231522) (w 0x45c2238051121a 0x3140b1811f01da 0x2f44218432b8ff2 0x111c1958a730226)))) (q (q (q (w 0x18ac33382ff022e 0xbc217fc051121a 0x263402680d704be 0x94464387db0382) (w 0x35e486862b09fa 0x4c3d5825f1169 0x24343fc80d71912 0x45c689801881af)) (q (w 0x14417f80d70ff2 0x426348810881af 0x10f4083825f1961 0xbc648684bb0f4e) (w 0x314142826b0e59 0x35c028890d05e2 0x35e06b80090fee 0x1cb2081c10317b1))) (q (q (w 0x94c2dd890d108e 0xbfe02880d705e3 0xc6c225824703a5 0x97c5ef8bef01f2) (w 0x16ec129890d108e 0xba40288d130f4e 0x3e617f80d70ff2 0x18440f9842b1b15)) (q (w 0xefc34a84bb16fa 0x94c07c807503e7 0x257206bc05101ae 0x3e63158541034e) (w 0x25720adc15b01ad 0x3e627e80f90b92 0x12e43fd42ff84a2 0xbfe17f831b8ffe))))) (q (q (q (q (w 0xbfc2a580f913bd 0x35c028815b0ffe 0xeac30c829281f3 0xbfe185880082b7) (w 0xa840ad804d0381 0x186412d890d0622 0x35c02884590756 0x12744a6404d81f2)) (q (w 0x11b432a84df0c6e 0x2b741e7856f1002 0x94c3fc84750bda 0x13412186970b76) (w 0x50a026c0d700a2 0x92c02640f98d32 0x2fba026c05101ae 0x9d4131890d027a))) (q (q (w 0x292026c04d00a2 0x2bba028c07d041e 0x4446fd407d8c56 0x35e1b581ad00ca) (w 0x164a026c04d0fe9 0x24e4433807d048e 0x94c2dd862b0986 0x88203ec695077e)) (q (w 0x69c192808d048a 0x2b6c656413d8b92 0x2520a1c1df0642 0xa844448a4301e6) (w 0xf2c223817e812b 0x2560a1809481e7 0x3cc05388911031 0x56e19380bc81e7)))) (q (q (q (w 0x34f440b8d771411 0x20620bfc55f1116 0x18f40bf8831111a 0x161432c816f0bee) (w 0x199c0ad880108da 0xa5a0adc0f3009a 0x1aa40ad882302ce 0x1f8a079c32701e6)) (q (w 0x29c3fb80f313e6 0x3cc05e87e682b7 0x5fe026888b02b6 0x215a04ac6150129) (w 0x111c08983c30c26 0x5fc3338aa9016a 0x33541a9868a816b 0x44c086830d02ba))) (q (q (w 0x30041358400821b 0x69e07f82b51bfe 0x20040d38d130f55 0x134445815b016a) (w 0x133c08640b582fe 0x5fe05f840882b7 0x136a05ac0b50ffd 0x186c295868d08a6)) (q (w 0x18b442b842f0c26 0x1fa4188815a834f 0x208c14b804d01e6 0xc8c08640b5816a) (w 0x134086c4bb01e7 0x85c0db415b816a 0x56c03a80b4835b 0x133c51282c3016b))))))) (q (q (q (q (q (q (w 0x4fe188813e82b7 0x4fa0adc15b1001 0x133c32880bd020e 0x75a09fc0b502b6) (w 0x186c0e141c18c7a 0x14f43a341c390de 0x10c4309861b0d1a 0x18ac2238113085e)) (q (w 0x194405e830f099e 0x4fe09f80b502b6 0x186c19182b905a9 0x3e425d87d70c26) (w 0x3e609f80b50212 0x2be408986150385 0x6e469e82f70213 0x56e02684bb064e))) (q (q (w 0x2d40ad81f10fc5 0x2d63ff80f9027e 0x13407cc88b0fed 0x256205ac7ff016a) (w 0x133c0808d3d05ee 0x2004321804d0c5a 0x133c1ae86a0827f 0x2d4400813f136e)) (q (w 0x4fe05a89b70fc6 0x1d620adc27703c5 0x28f43da41c3816a 0x13411d81c3104a) (w 0x2d42ce413f827e 0x2f209fc801027e 0xab436741c38ca2 0x175432e41e38386)))) (q (q (q (w 0x2d40f1813e83e3 0x1da086c04d021a 0x1ffc05a810d0226 0x3e602680f900ef) (w 0x155c4cb81d51061 0x1dc07c88190026 0x69a03bc04d016a 0x1dc3fa40b5888e)) (q (w 0x18540a1895c80ef 0x148a07cc2b51bfe 0x8ec51e410d8a2a 0x11e02381ac827f) (w 0xd320d3c39d0915 0x9bc2058cc708d6 0x2fe00180bf02fe 0x20020bfc34d0815))) (q (q (w 0x1fda0d6c07717ce 0x19aa0f1c1850432 0x16143318a3702de 0x11b448480c7080e) (w 0x6b402680770ba6 0x17ac0c7800e8433 0x2ab433c8561190e 0x86610c87f8831f)) (q (w 0x86610c80230665 0x157441081d5103d 0x35dc06142478aae 0x19642c285f702de) (w 0x314a061c46d0382 0x5be3f687b10d2e 0x1faa13bc17b0fc5 0x19fa0a8c151136e))))) (q (q (q (q (w 0x1912156c0770d2e 0x9dc3f642b9820e 0xb0e2a585570022 0x37c0ac8139031d) (w 0x199c3f5811314e6 0x37c26789ae81bf 0x71c10481a281bf 0x5ba0c7c17511c6)) (q (w 0x30c0c78d1301be 0x10d432882f700ee 0x199c10c83010e3a 0x1fb2061c1ad009a) (w 0x155c06fc277125a 0x1dc02680c30a96 0x66459440c38432 0x29cc3c682c70fda))) (q (q (w 0x199c15687150226 0xb0c316841d009a 0x1dc2e9804d0186 0x6b4236821905ee) (w 0x4400587ec8187 0x21fc06383148017 0x4c2ae846d06e2 0xc0438c87250016)) (q (w 0x1fdc00985570aba 0x174c02686670186 0x1fe410c81ad00ee 0x30e1c68b2c8017) (w 0x2a6c4968a1d0fe1 0x19aa063c5d30cce 0x30b45e3865d003a 0x12ec2a4401d88da)))) (q (q (q (w 0x1dc3e586950c5a 0x2c00482f70fee 0x1340f9898a8017 0x63e3fb854b00ee) (w 0x1da005c00b0659 0x2c3f140c7818e 0x1fa20d1c077125a 0x78c03b41f3925a)) (q (w 0x68c3fb41e3861e 0x78c06341a38026 0x1db40818800818f 0x1da081c04d00ee) (w 0x1342ab854b01be 0x155c00887ec81bf 0x78e03b85d3009a 0x128c556863704fd))) (q (q (w 0x285c1ad8421093a 0x1fa43f5846d10fe 0x29c0c2854b02f6 0x1342ae81710646) (w 0x78c03b80df0fee 0x63a005c1a30016 0x2e00581a30012 0x29e51b80c3178d)) (q (w 0x174c3fc80c38382 0x6b4117822509fe 0x37e026800b00ee 0x63e08984cf0169) (w 0x299c03b85d3014d 0x29e2368a410016 0x344c32c8d7102dd 0x29c101820708da)))))) (q (q (q (q (q (w 0x2d2053c00b00ee 0x5441568a730226 0x13fc053862d0cce 0x7cc19180df018e) (w 0x20b205ac07701be 0xd1c28840df97ce 0x27ac3b485fb04da 0x89403b85d302ea)) (q (w 0x1dc06f800b009a 0x37e05a8077024e 0x2b543a480231091 0x30c520866318b2) (w 0x8bc112823908da 0x1efc20282888187 0x49e40f814102ea 0xc8c31682b9031d))) (q (q (w 0x13406f80c3024e 0x2d400580770ba6 0x1343df80a681bf 0xab438a40a788da) (w 0x29c093c0cb0cce 0x31c0f98013009a 0x1fdc03b80b501be 0x29e026898b0026)) (q (w 0x180432483350701 0xe041e785e0816b 0x31e24e84c509be 0x2d41c0858d1825) (w 0x321c55686490bd6 0x2cc063865102f6 0x29c2dd846d0ac2 0xc8c03b800b0446)))) (q (q (q (w 0x2d600981ad0fee 0x11b43df892d0fd5 0x2c0d680c30fee 0x4c03b85d3009a) (w 0x30c05a8127016a 0x2c03b85d3009a 0x2d63fc81ad0026 0x29e05a8103014d)) (q (w 0x29c2368a670039 0x2d42ae80770ba6 0x763fc804d0016 0x88c0a9404d8ca6) (w 0x7402680770016 0x2e3fa801d00ea 0x28f428e822503b1 0x3fc120401d82c6))) (q (q (w 0xbf403488a2809b 0x29e0ba82be80d3 0x18bc34a83230ad1 0x30e18b8b82816b) (w 0x3a063c8590015 0x28a2032c06500d6 0x44c4ac40df841e 0x2f4321862d0646)) (q (w 0x1fc2474103899e 0x49e2968381001e 0x23020a0c93f0f4d 0x2304007406d80da) (w 0xee469441518896 0xfdc15d862d0596 0x40e00581030872 0x44c31680950549))))) (q (q (q (q (w 0x40c188825b012b 0x54e09e88de8207 0x10dc701836b05b1 0x5be486862d14ca) (w 0x2a8c1a882130701 0x1cac0b7417b81ce 0x1884241817b07ee 0x2f605e800b0206)) (q (w 0xfdc05e836708b5 0x42205ec00b0206 0x40c05e831104b6 0x264a05ec00b03ee) (w 0x115422d40e781ce 0x44c191800b07ee 0x113205ec0bd05e2 0x4fc3f141038c4a))) (q (q (w 0x5060a0800a82df 0x8ec68382f70129 0x24fc0dc81410fc6 0x116a04ac0bd0016) (w 0x2894400417b86b6 0x5bc0a04095812a 0xbfc0a0c7ff017a 0x70c3fc87ff012a)) (q (w 0x59c19e8108812b 0x2f404a831101e6 0x1d34285845a812b 0x50c08481b681e7) (w 0x2be44378615009e 0x6e4191811308b6 0x2f41fb892d127e 0x56a027c00b012a)))) (q (q (q (w 0x9a41c084fd05de 0x5741868921011a 0x18a41fb862d086e 0x13c4db8140812b) (w 0x18a417e852c8213 0x10dc23e80948283 0x5040078b9b0222 0x1b1c1fb862d0dba)) (q (w 0xc143c740958426 0x2c3f180950223 0x10743d380cb0212 0x25605e804f018e) (w 0x42404a82e115c5 0x13e3fc804f0c5a 0x133c02781f70015 0x256134816a809f))) (q (q (w 0x2f64c580e50ed9 0xda40d481a1086d 0x113c6da40c78c6a 0x11b446d880081cb) (w 0xb5a0a0c4e50213 0x1f8c46d84fb0d46 0x13c40184d504c2 0x42427041438ffe)) (q (w 0xe040a087a10286 0x3a084c7ff0606 0x4c467e80d9018e 0x40411984fb0896) (w 0x118c24e82610fc6 0x200c18184e509c6 0xc2429340c7809e 0x9843f1810100a2)))))))) (q (q (q (q (q (q (q (w 0x1bc0278803093a 0x20042f285b68283 0x1e840a084e108da 0xe9439c80c7079e) (w 0x28643ff83030212 0x1fd43d3804f1006 0x18d412d82d0818f 0x111c24e82610fc6)) (q (w 0x13c40184d5022e 0x138a084c0ed0ffe 0xd408488f3187a 0xc0c50c8125002e) (w 0x200c3ff80c50552 0x31c00bc04f0fea 0x22f4187840c818f 0x118c119844b19fa))) (q (q (w 0x1f8c27d849d09ca 0x13c401838304c2 0x1bc03f83c68213 0x1f8c08483cf0f42) (w 0x200c3ff838304c2 0x17943f14109809e 0x1fc39c80a5046e 0xf3c3d083d100de)) (q (w 0x1e9c50c810909c6 0x1fd440187ff002e 0x5e0638383009e 0x28a052c25f19f9) (w 0x392051cbbf140a 0x13c40180a50172 0x112c17587e3018f 0x11ac119880115e6)))) (q (q (q (w 0x1274272846308da 0x26a072c04f1006 0x112c084c3ff019a 0x200c3d38af3018e) (w 0x97405140c7809e 0xf5c3c7806f0147 0x86c40088db018e 0x31e3d380e5079e)) (q (w 0x31c072c29b0fc5 0x32ac1158332818f 0x2efa0a0ca9909c6 0xe043c7806f04ba) (w 0x236c0a083a507a6 0x11b440082eb0fc6 0x1e9c06384e309c2 0x13c4018a190ba6))) (q (q (w 0xbac21987e2818f 0x28cc272880108d6 0x10220a1c803094e 0x50e062814309ae) (w 0xf4c46d80a30f1d 0x138c1e785d30282 0x20042db804f1006 0x494029814315a2)) (q (w 0x200c50c80c7018a 0x5e00b804f0fea 0x1bc5ad88bb0149 0x36405240a384be) (w 0xa9413e844b001e 0x29612f8635081a 0x28c18c808701bd 0x1e3c0378101014a))))) (q (q (q (q (w 0x1e92037c7a702ca 0x1f8c04487e308da 0x5c027880300de 0x1bc0b180e480df) (w 0x200a00bc7f5002e 0x2b4142406f809e 0x243467f4087940e 0x28e5ab88008113)) (q (w 0x218a052c4cd0e99 0x64c04684cd07de 0x187c48e88df0e9a 0x2ef42b787a10a36) (w 0x1ff411d85a508ae 0x187c13987a70ffe 0xb3a056c4d5002e 0x5740ab831f0292))) (q (q (w 0xe04266845b1242 0x185c3d9810711b6 0x5ea063c6110936 0x16941c0819f099a) (w 0x126c06387fd11b6 0x2b4308861709ee 0x13c19386a7002e 0x28443ff40ad89aa)) (q (w 0x2b40b18a19114a 0xe02056c06f002e 0x16542cb88db014a 0x200405685b6814b) (w 0xa0a056c06f16ae 0x15d41a489611a06 0x1ff43fd85a502ea 0x5c05688030ffe)))) (q (q (q (w 0x19b404940ad809e 0x1d32049c65b172a 0x1f4c24384cd05e6 0x1f8c049878f014a) (w 0x44c17587ff09aa 0x1bc05680a3002e 0x1b0439280be8147 0x1b4202fc05f0d7e)) (q (w 0xdc02f834102c6 0x8ec4728093038e 0x20042db834902ea 0x28c3ff87fb0636) (w 0xe0201bc01700de 0x55426681471162 0xbcc18f808d0e9a 0x17e46d811311be))) (q (q (w 0x23c2bf84cd17fd 0x151a047c11307ca 0x24e25384d9114a 0x24845ea861b0251) (w 0x18d418f815d042e 0xf4c0a040a3820e 0x1e3a052c16509c6 0x1f8c04980a500be)) (q (w 0x11b4232880105d6 0x24e02788030ba6 0x229427283d706f1 0x138425084a702ca) (w 0x200402f878f02ca 0x24c027880316ae 0x1f8c5eb808480bf 0x24c027880300be)))))) (q (q (q (q (q (w 0x24c3118017006e 0x2cb201bc037002e 0xb8a02fcdf913d6 0xdc3fa4085837e) (w 0x9740478126806f 0x94428d4093926e 0x2b62668854814b 0x2fe1fe84c701e5)) (q (w 0xe02063c69b060d 0x1a6c25e8c930ee6 0x26434a85f281bf 0x237c4f480a28133) (w 0x1f5430d808b0d4a 0x2634038408b8202 0x20dc236880c80e3 0x93c4c9800e8147))) (q (q (w 0x4e4477815881e7 0x13f411e80f28203 0x42c080412984a2 0x1ec03582488203) (w 0x42e3188b9a80d7 0xfc2044c25b0111 0x15041b3800f17d6 0x2434149823d12f2)) (q (w 0x4e6128863509fa 0x49c0a0c24511bd 0x236c179874d099a 0x236c04941278c42) (w 0xd9c43540938c42 0x51e27483808287 0x116c30d804717a9 0x12f43a640479242)))) (q (q (q (w 0x31c34d82cc8293 0x11c0ae40c78926 0x3860708102808f 0x4c409780cd0895) (w 0x158456c895c8207 0x44c023413189fa 0x2fc12c899c808f 0x172c1b640bf898e)) (q (w 0x243409b854103be 0x4de27e82510c66 0x1c6a0aac72f0e81 0xd5415b8771004e) (w 0x1894127800f03fa 0x5666be8780804f 0x12a442081db0c81 0x576300841a82b7))) (q (q (w 0x29627e86250149 0x13f448682510a81 0x1560b0805482cb 0x26624682130131) (w 0x121432681fb05e9 0x1b9c32b416785be 0x29b20b5c63910b6 0xf1454e416f921a)) (q (w 0x112c095417b9186 0x4ce12f8132831f 0x97c07f8937031d 0xaf41d7418f81ba) (w 0xd64016862510ba 0x10fc2f3837b0792 0x2d20c9c0dd0eee 0x6a419f40b58986))))) (q (q (q (q (w 0x29020cfc937001e 0x1ac0cf41a188ce 0x204404e882680d7 0x136463988cc8347) (w 0x7243c041ad88de 0x7061fd800e836f 0x70e2d584a70cdd 0x4e20b2c63302c9)) (q (w 0x49a09bc13704b6 0xa7c1104127926e 0x257442d808d0362 0x34e4387408d861e) (w 0x96c03541398452 0x71e1be883280d7 0x76640d82eb0fcd 0x9442448143107d))) (q (q (w 0x93a0a1c61f09fa 0x93a0efc9c5124a 0x295414441e38f12 0xfc29841f39086) (w 0x694151403f8a5e 0x8b42ea803e83f7 0x15e42fd81bb065a 0x18bc0f541bb850a)) (q (w 0x1be456b86b083d7 0x354106864083fb 0x171206ac1bf1756 0x23b42c7815b01e2) (w 0x1a6406142038c72 0x77e21c81de8187 0x190442083b310f9 0x8261798148840f)))) (q (q (q (w 0x1f6403dc07b16b9 0x19465280510e36 0x1cba09ec4c3027a 0xa2c68b8d5d071e) (w 0x1e2a106c0c910b6 0x83e31a8b7314ca 0x37a10bc9331a79 0x86624980df91b6)) (q (w 0x86e41a804f102d 0x88641d804f1035 0xe12080c101001d 0x402112c77915ea) (w 0x39c0fc80ad0216 0x13f42b086250f9a 0x712080c3f70166 0x42e31c8a4502d2))) (q (q (w 0x8ae6a386e71481 0x29b440f844916bd 0x94c48681e51562 0x1cbc41088071aba) (w 0x216c1c780c903d2 0x262117c6390cae 0x1940e740998986 0x65417d8d06839f)) (q (w 0x2de05b801a832b 0x8ce08982f302dd 0x118211bc69d09e9 0x5a631c8a4502d2) (w 0x237c007831f1689 0x39e49b849901ce 0x47a122cabb050d 0xf6c2e742498a52))))))) (q (q (q (q (w 0x182128c23f11e6 0x18608f81250492 0x1ff40b2c1650ff5 0x49c3c742598b46) (w 0x27ea093c8010fea 0x28042ec425d8c7e 0x34d4385858704c2 0xf5469d85d884e7)) (q (w 0x25fa12cc25904e6 0x206c3c988df0282 0x168c3fe890d024e 0x19bc12e84e28283) (w 0x34d4364870b04c2 0x18406282590282 0x179436186b904a2 0x114439c414182c6))) (q (q (w 0x141c2ef837507b2 0x19b433485fd048a 0x8fc4eb826f0156 0x1ae4361806101ea) (w 0x594124811f0b56 0x1fe2030c5a30ffa 0x1fdc055c7f503be 0x288c14441df8f0a)) (q (w 0xe6431f86730652 0x141c13d873907ba 0x57c0b281df1a3a 0x1ff42d185ab00c2) (w 0x1ae46fa80f480c3 0xdcc1d4839482cb 0x8fe0ef8b71095a 0x9ec5b884770811)))) (q (q (q (w 0x1d0c11f81df0a0e 0x1d2c3ab876100c2 0x1ff40df870b0e12 0x77c3fe40618282) (w 0x18603080c50282 0x13c5e981530f25 0x87c40941419006 0x5044018077009e)) (q (w 0x88410d85d300ef 0xb4c387406180c2 0x1f4417d85dd1b0a 0x50611686e50b5a) (w 0x50410d80770441 0x1862e9884d00c2 0x200203bc06f0fed 0x1fdc0a0c2530466))) (q (w 0x18603087ff0ffa 0x1ffc4ef89370251 0x200400b81410932 0xb22094c7fd00c2) (w 0x2ac062814319e6 0x18c44ef84fd0c3e 0x157 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,16980287575),(4,15100207189),(5,2089172),(6,36876001084446672572481586),(8,1581168),(9,6980034645),(11,968390474627194920),(12,1040449171868319797),(13,68726724927508),(14,309518863323354477546592083993),(15,5704687621),(16,10134659209),(17,4362502177),(18,123709353894041),(19,41875550212574576816410826907057176629),(20,9408852909568586023105),(21,8302025743848870977588),(22,118760477499525),(23,563017030543646797),(24,68725987041312),(27,968390475097317429),(28,39034340671495),(29,33853944789822183766851600),(31,272378244514564304672924205096),(34,9076770979996406718599),(35,1035949974515859497),(37,69521425955105633276846121),(38,1148530067917447313),(39,2089175),(40,936843839980765224),(42,436862909226819591),(47,277331514832676017345067860009),(48,307040565577607418278238814233),(50,80274080735272),(51,84121834545192),(52,72845824204915201929158708),(53,117110941556776),(54,972878684850528296),(55,1761406),(56,609136625549358398486132850729),(57,21104030036372685446239567487525290016),(58,15101247573),(59,1032278),(60,15101075568),(61,83022926979213),(62,1148550411634614312),(64,968371787560828991),(65,139103255052384),(66,38388006747047918009958420),(67,3173078684104019460100),(68,127008022994984),(69,5213173546460689231917642299941008),(70,571986635314549098580183621665),(71,132505581248657),(72,8781505959783715618951),(73,9335137987019024769064),(74,69219120722232883017269396),(75,314474553005990655443782287404),(76,140203907621077),(77,14094074003),(78,436896998315434009),(79,572010484829167648),(80,981903480318443653),(81,9298239993615932465245),(82,8707903660213207859240),(83,31435797944142600042094633),(84,563001636575420442),(85,5132021623005954704323375459008537),(86,1031446924644491461),(87,1564849),(88,69823915677937673894011027),(89,1085494519158989007),(90,17114734817),(91,68723033874452),(94,8892312545358517182505),(95,8892366591853251969169),(97,140203706294465),(99,9335137994716412043304),(100,572025878998425662),(101,8412152194057900466201),(103,9076897063739516411956),(104,14295408692),(105,10000425012),(106,2576175538829575279699880288100372),(107,1040449721154461736),(109,10268876852),(111,1139543211977179351),(112,8449581681490282094725),(113,117108995465268),(114,14428930088),(115,9335083943823496642710),(116,118211795427380),(117,117107988668468),(121,8449599695888791519366),(123,972878684850651152),(124,1148539963723423894),(126,37782510945688110338940960),(128,596756922851213214126017257513),(129,972878684850667560),(132,14429659283),(133,4686036001853406519304),(134,309519165554809374606010613785),(136,79171347292201),(138,118206560108584),(141,30225101070441715889020934),(147,968342095243051024),(148,4361025104746039371318885582438425),(152,132506655170753),(153,8523084882622097842216),(155,9372026980363983659048),(156,38387896287282397079478280),(157,14429986868),(158,2843688055824533221726753444262429880538800168),(159,508960088569225241),(163,8449590688689537269908),(164,123709487939729),(166,436900846740611104),(167,135252882653224),(168,7969822186296400986152),(170,172880392081269098627370528808274730622997),(172,26296092138679772628852756),(173,38388006868658302826790956),(174,1130524467246309524),(178,14942250038411292475398),(179,76170517976495794316017717),(180,4686036000204541780009),(181,4686035997458246041678),(183,8892375605646690795560),(184,6107619413),(187,572010484829118496),(189,9371954913422083604630),(191,11953940566460871114756),(193,95118829191208),(194,8322211925),(195,90718635196456),(196,125905154768936),(197,125905155432488),(198,125905692565556),(199,14295441448),(200,4686036006255144214590),(201,8301994214253030219921),(202,38387232159455900179226649),(203,391835709717291015),(205,4612172464368526991401),(207,959372835851108392),(208,68725987041339),(209,76775054641706370546966553),(210,11745419304),(211,563012080190726185),(212,11208286248),(213,1425460),(214,20771276762516965103651250812682969092),(217,572019281995980887),(218,17046675548),(219,314474551308664991540586905606),(220,864792843481686057),(221,171523084407769312473129526962303346737172),(222,38388006967750691788636218),(223,3959857172),(224,73752887684684618646208644),(225,572024230469443663),(227,126458199507046),(228,69827377504303),(229,6789194543930004275240),(230,8560118009300832780328),(231,8892371065211679023144),(232,8560118003803140194344),(233,8892371076208808493096),(234,15504023604),(235,68727664812117),(236,117656066375744),(237,69827377741871),(238,220455974060076),(240,21103766315527213498263997697036337198),(241,7859249806046110253192),(243,562985691106353184),(244,572025878662881305),(245,1148549861475885096),(246,1819524072808456224),(247,140203907473601),(248,563012083278118961),(249,2028451426191809965570451338067972),(250,572025879065714767),(251,15101255893),(252,604184865318429929678664278057),(253,9076653869361316356136),(254,982955827027276422986642554886),(255,463926289104052231),(257,2576175538829095592293070528643097),(259,314474553042879621847283253292),(260,139103322169489),(261,2555860940064782192764921791856684),(262,1416267478572188027413512693434695112351457288),(263,1139536614907371733),(264,828759649960509480),(265,17114554581),(266,1107986675148177460),(267,609122115450641532800848961556),(268,139104395993303),(270,1031444175261311109),(274,980486899010303955421402611788),(275,309518863433985395795408814100),(277,4612118413475276505147),(279,2687544710527731236270378426793278676846977045),(280,16980353120),(282,106114751782952),(283,1139543212379906241),(286,1044962122311327879),(288,1148530067917422737),(289,132504104607784),(291,1008864047334326313),(292,17593863929863),(293,1148544913673560104),(294,132506789388328),(295,14295408774),(296,38387564205352826578403345),(297,132506789404712),(298,106115355779217),(299,9408695262686410227844),(301,12953526312),(303,12416393256),(305,12415565864),(306,1153061708849963198),(307,14227931223),(308,1031444175731146949),(312,9408924972111030304961),(314,1466420),(316,9002839860471919697972),(326,12416360500),(327,9002839868169239298100),(328,2535581007550171734135710301929516),(330,7047484988658572918824),(331,8486511197878252994645),(332,1013427578131185728),(334,15089828483055858384913),(336,104465954029718),(343,14905541204446269349905),(344,12416393268),(345,1819524072808325137),(347,8707894651364685938852),(348,1108003718585065524),(350,1099002018633785491),(354,463922444504342535),(357,9076811516241478590662),(363,140750441873553),(365,9445881507354026614992),(366,1013427024415604872),(370,16980123700),(371,314463066513378650913555816466),(372,14362312789),(374,1417268),(382,1085481319381639220),(386,53330676359185),(393,2576175536109455283082613892792364),(396,1564844),(398,15436906601),(410,9003096602489420095684),(411,7969952775289411379241),(416,29139474259987),(417,20771479616322655425964912011175411718),(427,238718269719232517),(440,53332153114644),(444,224306412503116),(447,1824008432324386822),(451,4612235519711716900941),(453,21104030014091880470053096371689832492),(459,77379554454056315170578525),(460,29017724939481407440912404),(461,69827377619015),(462,563012079385419817),(463,16980295893),(464,9039940546092263465166),(465,9003002018100078551173),(467,38388006918203398031073356),(469,1148544911525953576),(471,7969682573058819375249),(474,382845004546236437),(475,8560320643241886785589),(477,53332421566486),(486,15101231191),(502,16979255380),(506,1098998720098902164),(519,1139528367697559616),(520,1139534415213011140),(521,990910679573102740),(523,1031443076219510932),(524,959350842195345448),(532,1013430876934627473),(545,74357424381469331945603206),(551,292763115857379348),(558,7969952807728494854184),(559,1031425479670136872),(576,33853944789828779494457388),(581,62126769471529),(599,74357498024310094588837928),(601,9076811514592278274198),(603,572025879065534511),(607,3837161484502868107269),(608,4685936918815997894663),(612,1013430326977044532),(613,1144053407936053374),(617,1842001386330562566),(629,968375086095712308),(640,1040451374381850710),(641,17114587340),(642,1148531717184864401),(651,4686035998007196393489),(654,35737148137504),(657,15053106176229332672544),(666,69827377799213),(667,572025878663061551),(668,123709488275508),(680,486445391383175204),(682,14942425702990713929806),(685,2109625631959061982451267304226820),(703,1085481871016599694),(704,1040435979473797252),(705,106114013380660),(706,68725651185700),(711,69825095983126),(729,1010196855490247782702537982030),(731,2072640),(734,563017030140936269),(735,4686022496006152257583),(738,314474553079579449162203340806),(744,1148548761762775212),(749,1153060607929024727),(753,436899747228942415),(760,6788973838407111000151),(764,563017579560869933),(769,9445881516150522314959),(782,1099002018432221337),(787,16443547700),(788,16443416628),(797,257516917532217056534332588038),(800,288265014660677676),(815,8302007727800557142149),(816,9076897063739315093556),(818,106115221471385),(829,67076786397203),(830,1144038014773264510),(832,104465953792135),(847,722987208043732522256977526788),(853,15053106167432971141196),(856,218254266122244),(859,222652312633348),(860,3318039),(861,224851335888900),(862,1035951623716372582),(869,127006344945716),(870,1026922426577354792),(873,1819524076835577921),(874,1031425481684066356),(875,1139543212379906212),(878,132503030603828),(884,1040427731458900020),(887,3252517),(889,959349193935314996),(893,125904350126132),(895,3350823),(896,216057927548972),(897,1787960941393371154),(898,217707194990636),(900,222105241501740),(901,224854020571180),(904,213861052039244),(905,98531513050719486512644174),(907,10000318516),(909,76170444067899766597582901),(915,3252549),(916,3099287204209620992004),(919,8214690355266556165292223898001429),(920,3763397025106856566790),(921,3252551),(922,3318087),(925,175654130839355399),(926,217709342736460),(927,224307217989731),(932,3318097),(934,122060220498065),(937,123709488152729),(938,3318109),(940,2072628),(942,3318111),(945,14832083066),(946,4612194980714175078420),(947,1824004580007124998),(950,15301681193),(952,1099004218327990445),(955,123709353918617),(957,1955562061586669551620),(958,132506252222648),(959,2535578531972177098388667116388396),(961,38388006927186405009727526),(977,4686036006805034360880),(991,563005484932964393),(994,3837138962656105013255),(995,21104030009139818081420627422470307865),(998,14832804046),(999,9445818456959042101453),(1006,831929559901816493596499083329),(1007,37782732284078652932694038),(1008,123314012683421475182051360),(1017,1085487370991141009),(1054,56631359103055),(1056,69827377741886),(1061,38388006967746843095261249),(1062,1015872),(1063,131945757745184),(1064,1013422079700615318),(1069,8523849820),(1070,10268893316),(1071,3320765255823988736044),(1072,9002979483055283142708),(1076,119307280056404),(1078,119307280056406),(1079,140200081932438),(1081,21103604058719614348968641140684431378),(1082,1108003717578432564),(1083,887265758219247657),(1084,69827377872990),(1085,1108009217821393049),(1086,69827377872958),(1089,117108257234996),(1091,1085481869137477684),(1093,62128246136873),(1094,56630687997993),(1095,1148519071996018838),(1097,101715093651496),(1098,1841985443277717510),(1099,62129319895125),(1102,563003285440143392),(1104,17114325164),(1107,69825498669118),(1118,10268876934),(1119,62126769250321),(1124,33854018585810625662386222),(1126,31133160660864922755940356),(1130,37783101318059662709833774),(1132,69825498636358),(1133,16980336855),(1135,2072750),(1140,69827377856604),(1142,68727664943149),(1144,1148555360443424943),(1147,131956697178221),(1148,436871705521209361),(1152,32946549349750620708782124),(1156,68725651185684),(1158,15503515688),(1163,1040453574210543748),(1170,1040450275608535175),(1171,314473646348514927369418973228),(1179,1745043),(1185,9408924972111030304974),(1187,8302025743849005637831),(1195,8523368657784918950023),(1198,1581230),(1203,38387490413869084560539692),(1207,140753663172792),(1216,127005942497455),(1218,14832099453),(1221,15435898921),(1223,122604070346814),(1224,572025879736934494),(1225,8449599695888791535749),(1230,122057334636689),(1237,1144040764491153513),(1243,1581108),(1244,56631627399206),(1246,9076798001593970188423),(1248,131951059410985),(1250,1139534415213011092),(1257,16106987561),(1260,9076694401757962453124),(1262,37782363340203724858834988),(1268,127005539819670),(1271,563012082606710825),(1283,387322213545590788),(1284,567488191557648428),(1285,62126769381408),(1291,1148550411634647238),(1292,572010485097603104),(1306,69827377897573),(1310,53330676416537),(1312,8389361723),(1315,3542180230654153293840),(1321,4132476041012858945552),(1330,14429642884),(1338,468430992672219143),(1340,382828510462550021),(1342,139103724568726),(1345,56630687506439),(1361,9003002018100078477460),(1366,631425591586592153365460287678),(1367,572024229395554336),(1368,68727664844845),(1369,69823350923296),(1372,108312969494662),(1375,436871705521192977),(1377,571992889958408224),(1379,463926291520200745),(1382,33853944789827131569438764),(1384,563003286044188704),(1401,1824027674583752780),(1402,1783495277937418316),(1406,563003284902903825),(1409,8523395679932774531204),(1423,468430992672694351),(1425,35737148006417),(1430,33853944789819433645621292),(1432,101166210342935),(1451,69827377766485),(1453,828746454143213701),(1454,10134634628),(1455,1237124),(1464,52232909922324),(1465,1139534415213011077),(1475,14647165178680061501444),(1478,9076770979996205965462),(1479,4685909894469454929945),(1488,508960090515251217),(1490,972894627769155719),(1493,572025879736934462),(1503,1085480221950484616),(1510,1108005919353659542),(1514,968378385436033174),(1517,468400752277233669),(1523,17114833137),(1527,1040435979876712614),(1529,1837528577726980174),(1531,88859885128367218314510342),(1538,1013431976379072665),(1549,101166815166614),(1554,292756517445337105),(1557,572025879535558743),(1558,68725986992148),(1559,1148550411634647206),(1563,3468379737510098706453),(1572,10134208599),(1577,140753663172761),(1578,60480052568102),(1580,68726255427661),(1584,3837386660635610390535),(1588,47833453633555),(1593,51682885181459),(1600,68727664713805),(1611,508963937866604583),(1613,8707854109071898083473),(1617,38386900045993434027507756),(1618,123709689569425),(1620,1022438075987951764),(1626,5839134799),(1627,1475820599486753849348),(1633,495453140528029734),(1634,122060287959187),(1637,968389931314954393),(1648,572025878663061566),(1673,563003285439946777),(1675,8523849836),(1682,3959857188),(1683,572024229798355023),(1684,123709488275664),(1694,62126769553449),(1698,1842020078028251140),(1699,8389492795),(1704,53330676531225),(1709,1010196855158192875277879296077),(1710,1819524072808636460),(1714,35738288988177),(1716,122058744201366),(1720,554003234286264358),(1723,468430992672546863),(1726,391835709247488007),(1728,6789203551128319410278),(1731,5839118358),(1738,15089900570886466060292),(1747,53882311630898),(1750,69827377684559),(1790,132506252427473),(1793,1148522370530853014),(1798,68726725247027),(1807,752176461297090601)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8c405580df0ffd 0x1ff409488010ff2 0x71a030c7f700c2 0x18420e80198032) (w 0x22604487e280c3 0x5c24a83a3001d 0x1fe41c0860704fa 0x52446d84cd17aa)) (q (w 0x35c3a681130632 0x7940448b230f1e 0x200403087fd121a 0x44c53e40618032) (w 0x3094104878e8113 0x222055c7f9018a 0x1ff403082eb0372 0x31cc17340619002))) (q (q (w 0x62044c4a502c6 0x6141f6401980c2 0x154c128812680c3 0x100c00c85b702c6) (w 0x9240b2870881af 0x58c0df844f023e 0x2b44de800e824f 0x2b61fb82691326)) (q (w 0x1fec0ff86b7055d 0x236c551878f015a 0x18d424c809b0126 0x2e41fb86210ffe) (w 0x65409380bb0182 0x21a04dc41d02c6 0x1ffc049878f00b2 0x47c0928035083a)))) (q (q (q (w 0x2e40568aa2806b 0x126446d8937006a 0x149404d831d0c6a 0x16dc06b862102c6) (w 0x13c40180170032 0x21e0c287f4806b 0x26e1cf80938fee 0x2c2654035806a)) (q (w 0x155c1a08872815b 0x1fec08980e681af 0x155c06b8175006e 0x640b183270372) (w 0x1fda06bc0350b6e 0xd42db80d70112 0x2f9c505881881af 0x1bc0568007103a))) (q (q (w 0x16dc01a80d702c6 0x2fdc2d78362806b 0x3d41ab85fb007e 0x1cd435c80030002) (w 0x6fc38086f70e12 0x29d439d85328003 0x9bc35b80038072 0x1c2400082850bf6)) (q (w 0x32dc0904001837e 0x9bc0bc8003140e 0x57c14282890bf6 0x1074000c001089e) (w 0x27143fa40038b6e 0xd400180b90ff2 0x1ccc3ad40038032 0x14bc1d68713095a))))) (q (q (q (q (w 0x19c433a85f70c7e 0x201cc5b105f6 0x107401c8003018a 0xe00c80350b6e) (w 0x201fc3ed0fed 0xfc00480c50072 0xd42db80030106 0x31c3ff40018032)) (q (w 0x153c01a87f90ff6 0x26c00c80010aa6 0x1fd410787fa8003 0xc43b84108007) (w 0x16dc05587f90fea 0x20c03a803f0007 0x6401a80010006 0xe037803e8003))) (q (q (w 0x100c00cc00b1005 0x19ba000c0010006 0xe2d8819d1ae2 0x200201ac25b033d) (w 0xe2c47440018002 0x21f442088a7037a 0x20e07287f68073 0x1cf451a8b871a49)) (q (w 0x23b40e182030c82 0x21406086390b7a 0x26e29b84a51082 0x12941cd8c3702ed) (w 0x23240d081e08157 0x16f4042809b0156 0x129429b8c2b1082 0x7a400086390106)))) (q (q (q (w 0x2b603b809b8002 0x28430a88f112b9 0xd431583ab0426 0x11143f187f51006) (w 0x15426940c78ffa 0x27406340d7853a 0x26c05684d5083a 0x3960058810818f)) (q (w 0x94c2f783910a05 0x57447b8aad0b76 0x111440180a50826 0x5b42b786510ffa) (w 0x34946a380b908c6 0x88c50481bf1482 0x28f40f382f7040a 0x31c19381631aa2))) (q (q (w 0x2b420e809d01ca 0x26e00084d50136 0x404181e900ed 0xde4233885a814b) (w 0x21042de808509a6 0x349c29b84a503d2 0x35a056c6390982 0x5846b4852301da)) (q (w 0x96c050878f09a2 0x200c01a806b0426 0x107426a84450fc6 0x29404e80ad01ca) (w 0x1aaa01ac0010136 0x330c142406b88de 0x16a42a984dd192e 0x3046ca8522813b)))))) (q (q (q (q (q (w 0x6b421340c78176 0x233206bc3bb09b2 0x2a0c21284d31ab6 0xeec05d80c10aa6) (w 0x138a063c0c70232 0x2fda073c4a3196a 0x138c143841f0bf6 0x35143a283df002a)) (q (w 0x1ac38886ff053a 0x3c4092846f08ce 0xa1a07ac0e7023e 0x16400a803b1c1a) (w 0x32dc57e8378802b 0x82c00ac0151a8a 0x1384272849f083e 0x6fc05680e701ea))) (q (q (w 0x47c07780f1024a 0x166566801a8077 0x5207ac46708de 0x3d427084e5093e) (w 0x3bc41e803b0a9e 0x56092811f01e2 0x1aec02c817d0511 0x20f4233846f00d6)) (q (w 0x5426c82c518e6 0x2c7c2f14015816e 0x5600a89088077 0x3042698d4500a9) (w 0x15403587e080ab 0x3654035405595fa 0x16607380bb0182 0x127c52983890cb9)))) (q (q (q (w 0x15402c84e109ca 0x46a02ac01501ce 0x1f7c140842506c2 0x19742be88cc81eb) (w 0x2ec06080f50416 0x17e432c411b9482 0x13e401d811a8243 0x35c09080f50a9e)) (q (w 0x30402a81190776 0x401a80ad002a 0x16200ac09b014a 0x28240df8a4102c6) (w 0x354451e81e7040a 0x294056801502c6 0x1fea00ac0010136 0x1ff43f18137146a))) (q (q (w 0x200a01ac6670ba6 0x1fe43fe87e30496 0x1e43f14035806a 0xd402ac7f90077) (w 0x16646a8d16806b 0xd600080150069 0x107c2fd83570d3d 0x134c38580d51aee)) (q (w 0x1cf41bc85c50dde 0x345c1c38a830ae2 0x6cc2d2899111da 0x7d431c85531756) (w 0x7ac401407980aa 0x1e42e987f90fc6 0x4041803500aa 0x134c2d94035802a))))) (q (q (q (q (w 0x1084078836480f3 0x20e1bb84a90b1e 0x11cc062801f03e5 0x15dc39a87550106) (w 0x28d468b86d311da 0x26e31c81c910b6 0x329409e814b03c5 0x84c49b848d00ca)) (q (w 0x19443fe88030f1e 0x2407288bf064e 0x212a04dc09b0ff2 0x6fc0dd40a58aa6) (w 0x2672060c5530036 0x3294028871b00f6 0x84c49b848d00ca 0x1944401878f0986))) (q (q (w 0x39406087f90172 0xc9c04d8897014a 0x62c5ae4051917e 0x14d40e7816f0ff6) (w 0xacc6ae878f03ca 0x94c064872f126e 0x1443fe87ff0fea 0x2442d8d17071e)) (q (w 0x1d5c041847280cb 0x6fc05b870b0e6e 0xe3c0e4800900ca 0x8ba032c85b1a2e) (w 0x36b4493407b818a 0xbe403d80b71946 0x72431c88230192 0x19442d8d17071e)))) (q (q (q (w 0x1f43ff406580a2 0x1943fc87fd1006 0x400a803500a2 0x4640f38d5c80cb) (w 0x1cbc254858f1082 0x345c1c781f502d6 0x1dea03dc00910b6 0x5f442f84a9058a)) (q (w 0x6fc05b8289165a 0x345c1c781f5096e 0x1ec3fc407d90b6 0x1ffa03dc05100fa) (w 0x394401807d8132 0x1ec3fc80998012 0xd400a805100ca 0x197c28040518002))) (q (q (w 0x245c31882cb02ce 0x1ff43fa84bd0872 0x432880b90fee 0x3140288035064e) (w 0x1a941f083a080cb 0x12341fb84ef082a 0x1fd425e84391a52 0x432886670fee)) (q (w 0x149405c8035064e 0x1dc02880c500ca 0x19600a87f900a2 0xa2428681c903e5) (w 0x7c05b801b0816 0x1ee0fb87f4803f 0x194028801f0fee 0x543fc8001006a))))))) (q (q (q (q (q (q (w 0x1fda00ac05100ee 0x8ec3d1401f83ee 0x5d411389dd0abe 0x2dc0df82890392) (w 0xd6062890908e2 0x1d745b885ab0959 0x1904384884110fa 0x21e41c3839880a3)) (q (w 0x14411485ad0f46 0x2dc31c80550abe 0x1fd40628035037e 0x400a84d5003e) (w 0x9bc06a800c803f 0x2bd439986b106c6 0x15c43c83870942 0x190408585ad00b6))) (q (q (w 0x157c0df80b70072 0x3631c81c30eca 0x240201ac6410071 0x349c5638551114e) (w 0x14d469282070c82 0xe631c817502d2 0x1f3404a80b90109 0x133426388410006)) (q (w 0x1ff44c58047093a 0x1ffc01c87fb0202 0x3ca001c7e3061e 0x118c23383430066) (w 0x157c01a8a411a8e 0xce31c81c311da 0x2ec019820112b9 0xc4f7800d0ff6)))) (q (q (q (w 0x7a43f187f7126e 0x344c3fa40038ff2 0x400f87f90006 0x16c0fe4003802a) (w 0x2eac39f867b0d6e 0x214384870b0e0a 0x35f40db81bf0abe 0x291a006c63911da)) (q (w 0x16fc255805d070e 0x340ed81390b5a 0x35f40df81b702b6 0x3631c88ed0abe) (w 0x7e6be80b7036d 0x4642c78dad02d5 0x1d94006403383da 0x282c08e820c801b))) (q (q (w 0x369a023c55f014a 0x8ac2bb81b302aa 0x13541368a411a8e 0xea028cdad0012) (w 0x1cbc019401f803e 0x18e442d8657071e 0x2426a801f0076 0x7e00080150006)) (q (w 0x162006c4d50019 0x15c03c40339b5a 0x56c01981390b5a 0x23b42af89ef00a2) (w 0x13540238dad0c72 0x54001801f001a 0x1ccc041400d8002 0x2ac2de82251192))))) (q (q (q (q (w 0x14dc61584a5015a 0x954046401f8c72 0xd45d082c10f1e 0x7c2af88ed021a) (w 0x21043fe87e3010a 0x14dc25280ad0112 0x18e4001800d0ff2 0x1dc001c0150002)) (q (w 0x1efc1c780a6801b 0x264006401f8336 0x15bc15b40338006 0xd6144801b02da) (w 0x1aec2118d8717e5 0x85c25f826f01da 0x35f400d8909050a 0x9a00dc23b0abe))) (q (q (w 0x21bc151810f0c32 0x6c08e81c50332 0x6e417b89370c5e 0xc9c11d8a0b1a7a) (w 0x27bc3fd85d30ca2 0x200c00480e5091a 0x34019855f0006 0x177200dc001002a)) (q (w 0xf3c65285a31382 0x6c3f180290186 0x394261848d0426 0x157c2e9800d0012) (w 0xc40180150066 0x7e2ae801e8037 0x242013c00b0345 0xcec00785c3035e)))) (q (q (q (w 0x25bc050893712ba 0x1f8c34b81ef062e 0x11143ff8213003a 0x5400088030ff2) (w 0x3400d8027083a 0x1364211401d8006 0xa614485850232 0x46406380d703e1)) (q (w 0x5cc1ce822902b2 0x562019c10d0052 0x4341ce8909013a 0x157c019855a808f) (w 0x4340148173073a 0xd5449b85808067 0x13f4142803504d6 0x18dc3b1815c806b))) (q (q (w 0x140c1c085c70d1a 0x18ac01a80b9082e 0x290401940358426 0x2ec08c811d01ae) (w 0x5cc01a87fd008e 0x27bc3fd810d0052 0x111409f87e3062e 0x9c00e88030ff2)) (q (w 0xc006841d0036 0x63d38001002a 0x40c07d810502a1 0x40c036885c8007) (w 0x2006c00104be 0x63c000401588ba 0x7600388008037 0x108a00cc01b0031)))))) (q (q (q (q (q (w 0x23642528371076a 0xa61e687f8804f 0x6400d80270fe9 0x663fb801b0052) (w 0x97c00b843b0029 0x5600c8001020e 0x54000886d0019 0x2e92006c019083a)) (q (w 0x18d40838443008a 0x28400740158002 0x544928bcd126e 0x408383f7171a) (w 0x563fc80370c6a 0x54000843b006d 0x1074000801510da 0xe041f386a4802b))) (q (q (w 0x13c4a384ef09da 0x12f40008753087a 0x1e7417b8d64802f 0x118c248885b10a2) (w 0x18d4259800d002e 0x43a9843d020e 0x37c04585da802f 0x33141d780170926)) (q (w 0x10f4083812f097a 0xcb200bc001002a 0x8e40e281990102 0x331430d83af0f3e) (w 0x14c00b84bd10f6 0x3431a8107025a 0x400a843d009e 0x1240a28156802f)))) (q (q (q (w 0x3c0828753097a 0x5400b80cd01b2 0x262a00bc7e30002 0x41400683f712ae) (w 0x42455c40198002 0x200430f86d7066a 0x8f44e98001076e 0x262c2a5876d09fa)) (q (w 0xcd200dc00d0fea 0x21ec5818605043a 0x2f400d87f9097a 0x1db40598bcd0702) (w 0x3400b89d31316 0x9e00081070c6a 0x6c40088db0701 0x262c3b680b3076e))) (q (q (w 0x10ec43687f513a6 0x152c20e8001004e 0x5200bc00d002e 0x5c1878ccb10f6) (w 0x9a200ac0010c6a 0x189400781f90162 0x421d801901c2 0x1db405984fd0a96)) (q (w 0x3400a898b13a6 0x1fd40eb80548033 0x8dc40086390032 0x274c4c5876d00ee) (w 0x5c19380150abe 0x200200ac00d083a 0x5e00a8403007e 0x36b401e889500d5))))) (q (q (q (q (w 0x17c137842311b2 0x16f417c8467037a 0x30ac252885b1a2e 0x45c29b863919c2) (w 0x1fda00cc00d0002 0x9e133801b802a 0x326a014cca90ee1 0x125c1f5858b069e)) (q (w 0xfd41344033809a 0xf8c0c940358c4a 0x3408887f8806f 0x200c1918032807b) (w 0x400d80190ffe 0xf142bf85d08067 0x285c1f281b10782 0x1162dd8943185e))) (q (q (w 0xf43fc8033002d 0x3400f87fa8067 0xcc00fc01b0026 0xa438d4033802e) (w 0x9043e6826900fe 0x18bc13280ff0a0a 0x406e86251006 0x174c354803d0032)) (q (w 0x34f417b8327000e 0x3400d87f90066 0x6600b801f002e 0xbdc19682390f1d) (w 0x186c16e80430556 0x217400780370c1a 0xfd41aa8269082a 0x3743bb848d057a)))) (q (q (q (w 0x400c843f001a 0xb6c1c0401f8c4a 0xa634a86030f9e 0x10fc19b801f0ff5) (w 0x6400b800d0002 0x7d43c1877e8033 0x1ff40cc8d1710b6 0x12942de81310cca)) (q (w 0x314c34b88030c72 0x343f187ff056a 0x6400084ff0036 0x3e200bc7f9002e) (w 0x387c095401f81fe 0x270415a80ff0cca 0x406e800d0fc6 0x95a019c0190ba6))) (q (q (w 0x40958b5b00c6 0x6c00080dd1892 0xad416b86a30622 0xde00d80070002) (w 0x1a8c01b849d003d 0x1c3f182b505ae 0xcc2e980010036 0x200a00bc019002e)) (q (w 0x314c34b87fb0072 0x43ff88010fc6 0x64006801b000e 0x1fea00fc0170ff2) (w 0x6c003880113de 0x1e00b801f001a 0x1c00080250fc5 0x5401f40078032)))))))) (q (q (q (q (q (q (q (w 0x1e0038026802f 0x14fa00bc403002d 0xbdc31980ff02f6 0x129461588410b46) (w 0x13542a580150cce 0x13f400b88010036 0x1c00680011316 0xc14022878e802f)) (q (w 0x5c40182710fc6 0x1c00a89d31316 0x34003876d001a 0xb42148070802f) (w 0x1ddc24682dd006a 0x100c434854b01ba 0x3fc4c5863309fa 0x5c3fc800d000e))) (q (q (w 0x34003876d0002 0x32041d387f88003 0x200c00481710c72 0x155c04987f70fea) (w 0x4005800d000e 0x1e3ac8001802a 0x75404780bf028d 0x26da006c0010226)) (q (w 0x1c40040158002 0xcbc598811e800f 0x66000848a802f 0x1fca00dc0010de5) (w 0x3c0318887177e 0x1b74034885d0036 0x6e00082131106 0x1f8a00fc5390fed)))) (q (q (q (w 0x7c3fc4025802a 0xe24566401f8002 0xb6000863a804f 0x40c480e30f4d) (w 0xac443087f68067 0x1e9c44186fb10ba 0x3a201ac0010c4e 0x6d201bc7a70002)) (q (w 0xac0c68463111e 0x38c37d885d0562 0xe60008275000e 0x200c6ae855501f9) (w 0x14740738031065e 0xac40c68023111e 0x38c3f186fb10ba 0x40038275136e))) (q (q (w 0xd43fc80330f4e 0x100c43480388063 0xc601887a709aa 0x7340e880af0d01) (w 0xce00081a904c6 0x413180d108bd 0x349c28b878e806b 0x7c3f18639001a)) (q (w 0x1c3fb87fd00ee 0x406889b703aa 0x35741c38af2801b 0x2eac2d28991034e) (w 0x18e43fe801f0fc6 0x44db81d5000e 0xd400687ff00ee 0x30ac55987c6801b))))) (q (q (q (q (w 0x19541c48b2c803f 0x5742318a4109ca 0x6ac10088f10c6e 0xe0400f88030c5e) (w 0x1ff4222841707ea 0x45c31384ff0ba6 0x1474068841d03aa 0xd400680070046)) (q (w 0x3600084d50062 0x9d40d7810f1c05 0x4fc3ff401f8002 0x360188035001a) (w 0x2acc42d84811a2d 0xc628e84ff1586 0xe600080070046 0x1fe401c80b51005))) (q (q (w 0x8c006884f0ba6 0x26dc3f18001006a 0x75401a898b0002 0x224c3d3400d8002) (w 0x343fa40358002 0x139425080268073 0xb92013caaf09c2 0x16c092403d8002)) (q (w 0x10e000828e807f 0x342022c00105d9 0x414640478002 0x13600080ea8093) (w 0x189a028c0010c51 0x413a40558002 0x166000818080af 0x6aa02dc0010cc1)))) (q (q (q (w 0x410a405d8002 0x18e000870280bf 0x32a032c0010e51 0x436640698002) (w 0x1b600086d480d7 0x1c5a038c0010df5 0x437440798002 0x20600086ca80ff)) (q (w 0x13aa041c00103a9 0x426440858002 0x22e00080d28113 0xac2046c0010275) (w 0x406d408f8002 0x24e00082fc8123 0x62204ac0010b05 0x40c340998002))) (q (q (w 0x8e00080228137 0x98a015c0010055 0x40c1409d8002 0x2ae0008874814f) (w 0x117a056c00104f1 0x406740af8002 0x2ce00081148163 0x106205ac001029d)) (q (w 0x412340b78002 0x600082b88177 0x1eda05ec0091031 0x2c33e40bf8016) (w 0x22f412680328183 0x264006880d0f52 0x12ba061c09d015e 0x31612688df034a)))))) (q (q (q (q (q (w 0x15403880ad001d 0x1e2056c09d0132 0x31e04e80af0166 0x27c01980ad017d) (w 0x2400987f90a96 0x27e3fb8099001a 0x2fe01180c3018e 0x2034126803300f1)) (q (w 0x2740578099001a 0xa840d2805c80f3 0x47c076832f05ee 0x8c04e80af0172) (w 0x22c00740bf817e 0x274057805700da 0x25740d281cc801f 0x3143f8406d8486))) (q (q (w 0x26402b80b50fde 0x762045c0bf013a 0x2fc0c2808b0c6a 0x274036408b80f2) (w 0x934019800e80db 0x28c204400f8132 0x2e4006800f1046 0x22c328809d015e)) (q (w 0x1b414c400f80f2 0x2fc04c800d049a 0x3c05e800f018e 0x72a007c079018e) (w 0x2b442e80670422 0x69404e809900e2 0xcc00b87a88067 0x2bc05c88df034a)))) (q (q (q (w 0x5e0068023013a 0x31c40280a501c9 0x5c40780831016 0xba200bc00d001e) (w 0xa5a019c017018e 0x2bc05c8083185a 0x3c0638067813a 0x21e2036c0170066)) (q (w 0x45c2d2885b072e 0x27c35e80c10d4a 0x174c041800d0016 0x31c0118327001e) (w 0x1b40198651002e 0x3401e840e802f 0x252019c0c7002e 0x8d40d281cb0042))) (q (q (w 0x26400687e512ba 0x5e00b809d015e 0xcc4008067001d 0x31c03a8017018e) (w 0x5e00c800f802e 0x18e4236802711d1 0x23c048805a8043 0x13fc08980210f5a)) (q (w 0xe428e863500aa 0x1eb2013c00f0046 0xbdc46a80011432 0x157c69e87a30522) (w 0x147431a80270476 0x8c01c8ac31566 0x11c40bf4027801e 0x3184019c76706fe))))) (q (q (q (q (w 0x20c27f88210176 0x2bcc568403d801e 0x29e402c803d113a 0x1c243778727004e) (w 0x14745598ac30e0a 0x3c01c802309fe 0x23c4ec8c04804f 0x263c31a805700e2)) (q (w 0x23c00080b105ee 0x9c3d3863500aa 0xce27f8032804f 0xc600780230061) (w 0x8ec2af87c50065 0x1bbc39380590062 0x2b0c53c87050e12 0x13fc013851d1566))) (q (q (w 0x1bc00780390046 0x223441a4027800e 0x34072800f0106 0x9c3fb40318016) (w 0x147401080ba804f 0x3c01184ff0026 0x240138039030a 0x3401880270072)) (q (w 0x363f18017004e 0x5e006808d0fed 0x3c01c888b0021 0x1fec006c00d002e) (w 0x2cc127805a801f 0x14401b8069013a 0x1fd400681130c6a 0x13404d8042802f)))) (q (q (q (w 0x5c3fb402180a2 0x2d5c00340178ff2 0x1e9a00bc7f9002e 0x11418c4027811e) (w 0x18d402b8113054a 0x1d243ee4031813a 0x14d42de8d5d012e 0x210443c82f90b5e)) (q (w 0xce0078639094a 0x17442e807f0ff9 0x5344054037816e 0x12940118133094a) (w 0x1f8c01987a7006e 0x306a019c017000e 0x2d7c02e809d034a 0x274010c0570042))) (q (q (w 0x145c2338a52806f 0x16f45578b8f09c6 0x18e400b84a502c6 0xce00380330fc6) (w 0x5c043801d002d 0x14dc28e8072803b 0x8c25286390b7a 0x7401987e3002e)) (q (w 0x2604414401d802a 0x1ac02b85f100ba 0x5c51a800d094a 0x1faa00bc007003a) (w 0x643f54033946a 0x7400b8a35001a 0x5e3fc8015000e 0xd9200cc0630bf9))))))) (q (q (q (q (q (w 0x65c0778c691b0e 0xb6016803e803b 0xa01cc0491389 0xe00b843d04be) (w 0x17a01ec1f7002d 0x2dcc01c863514ca 0xe640088df0fee 0x1eac21f89850055)) (q (w 0xae00b8039007a 0x12a001c0030fed 0x21040c8849d0a4a 0x405582a705ee) (w 0x15c31a8107011e 0xc0038017087a 0x21b404880f68003 0x5c26a83310472))) (q (q (w 0x2a400281348073 0x259c4dc866d06c6 0x205c0cc8c550b5e 0xe417b80810542) (w 0x1ccc37180ff18b2 0x2b0c559870503ba 0x44028023011e 0xac00780031562)) (q (w 0x63d380070c72 0x92001c091025d 0x86440040018002 0x11a41bf4005802e) (w 0xae62c81ff0626 0x17201cc07b002d 0xac08987fd13d2 0x8c5598ac30e12)))) (q (q (q (w 0x2ac4018803900ae 0x1431c800f0002 0x243408980848003 0x42ae831d013a) (w 0x5a000c00d001e 0x63fb80010076 0xcc4029822303a5 0xa9c07680230246)) (q (w 0x18cc48682a305ee 0x1ffa002c057013a 0x14430e40018002 0x5c00487f50057) (w 0xd63d38001006a 0x1c1400ccc730031 0x13e401784b71946 0x8c0028ab30d7a))) (q (q (w 0x1c31c8ab10042 0x3c0008017083a 0x5c3be87e2800b 0x1601a809d000a) (w 0x4003c0611001 0x9c01587a68043 0x21a40014027802e 0x400b800909aa)) (q (w 0x9c3d4808f01fe 0xe00080170012 0x13e40178ca30031 0x1c140008639001e) (w 0x7401686b08033 0x1c2c38287310e6e 0x642ae8009032e 0x5c0118ac31566))))) (q (q (q (q (w 0x400786391562 0x9400280210006 0x282c01840018ffe 0xe3fb80230002) (w 0xcc0004005909a 0xc0028015001a 0x651a80008007 0x1fec00080070005)) (q (w 0xc840fd4001801a 0xe317809d00ae 0x26ac00980311039 0x149401b80e50016) (w 0x172002c00d0002 0x440140038006 0x40018834800f 0xa54020824e8007))) (q (q (w 0x228402880a70086 0x36045f780070016 0x15c0028003121a 0x392001c001013a) (w 0x6c3c740058002 0xc18287e28013 0x1ffc3d380050012 0x2600a87f9000e)) (q (w 0x2243ff8dfd0051 0x1c00484d510d2 0x192002c0050f4e 0x2afc47c823917b6) (w 0x7c0e040098006 0xfd419180a100ba 0x3e006804700a2 0x24c282810f0381)))) (q (q (w 0x65c004878f001e 0xc8c3f18023008e 0x1dc3b684450022 0x1440028117009e) (w 0x343fc87ff000e 0x1a002c0010006 0x4072800500fa 0x9400180231416)) (q (w 0x2c00340018806 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h36 h41 h44 h58 h59 h60 h64 h78 h79 h80 h91 h94 h100 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4112 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,(R Z2112 u97 97),(R u121 Z2931 121)⟩,⟨(R u78 Z291 78),Z1296,(R u78 Z2359 78),Z3257⟩,⟨(R u79 Z545 79),(R (R Z1576 u15 15) u27 27),Z2544,Z3517⟩,⟨(R Z908 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2774 u53 53),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4134,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1180,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨(R Z403 u80 80),(R u91 Z1388 91),Z2385,Z3310⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u91 Z1597 91),Z2592,Z3613⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1941 101),(R Z2804 u117 117),Z3922⟩⟩,⟨⟨(R u65 Z116 65),Z1206,(R (R Z2270 u100 100) u124 124),(R u57 Z3118 57)⟩,⟨Z473,Z1447,(R u79 Z2417 79),Z3352⟩,⟨(R u79 Z660 79),Z1650,Z2642,Z3668⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1995 101),Z2840,Z4024⟩⟩,⟨⟨(R Z164 u36 36),Z1228,Z2325,(R u94 Z3193 94)⟩,⟨Z500,(R u94 Z1537 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3445⟩,⟨Z795,Z1785,Z2674,Z3757⟩,⟨(R u85 Z1066 85),Z2045,Z2887,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1140 21),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨Z332,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2366,Z3261⟩,⟨(R u91 (R u79 Z550 79) 91),(R u79 Z1582 79),Z2553,Z3524⟩,⟨Z924,(R u37 Z1908 37),Z2790,Z3900⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4141,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1189,Z2200,(R u121 Z2982 121)⟩,⟨(R u1 Z414 1),(R u91 Z1392 91),Z2394,(R Z3316 u124 124)⟩,⟨Z601,Z1614,Z2606,Z3637⟩,⟨(R u91 Z970 91),(R u37 Z1960 37),Z2813,Z3929⟩⟩,⟨⟨(R u65 Z127 65),Z1216,Z2276,(R u121 Z3143 121)⟩,⟨(R Z480 u14 14),(R u94 (R u85 Z1475 85) 94),(R u79 Z2424 79),Z3412⟩,⟨(R u94 (R u78 Z707 78) 94),Z1732,Z2646,Z3694⟩,⟨Z1024,(R u101 Z1999 101),Z2850,Z4030⟩⟩,⟨⟨Z178,Z1234,Z2335,Z3226⟩,⟨(R u78 Z504 78),(R u94 Z1541 94),Z2469,Z3473⟩,⟨(R (R Z800 u14 14) u15 15),Z1809,(R (R Z2697 u100 100) u124 124),Z3774⟩,⟨(R u21 Z1080 21),Z2052,Z2901,Z4070⟩⟩⟩,⟨⟨⟨⟨Z35,Z4123,Z35,Z35⟩,(R u85 Z1157 85),Z2164,(R u121 Z2939 121)⟩,⟨(R u79 Z343 79),(R u91 Z1369 91),(R u78 Z2370 78),Z3293⟩,⟨(R u79 Z556 79),(R u91 Z1586 91),(R (R Z2563 u58 58) u178 178),Z3553⟩,⟨Z929,(R u101 Z1932 101),Z2794,Z3907⟩⟩,⟨⟨⟨Z87,Z4150,Z87,Z87⟩,Z1194,Z2219,(R u121 Z3039 121)⟩,⟨(R u65 Z440 65),(R u91 Z1423 91),(R Z2408 u15 15),Z3321⟩,⟨(R Z616 u80 80),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2616 u59 59) u179 179),Z3644⟩,⟨(R u91 Z980 91),(R u37 Z1971 37),Z2824,Z3933⟩⟩,⟨⟨Z139,Z1220,(R (R Z2299 u41 41) u173 173),Z3158⟩,⟨Z489,(R u85 Z1490 85),(R u79 Z2428 79),Z3420⟩,⟨(R u79 Z763 79),Z1756,Z2651,Z3745⟩,⟨Z1039,Z2019,(R Z2856 u117 117),(R (R Z4038 u36 36) u100 100)⟩⟩,⟨⟨(R Z190 u100 100),(R u57 Z1254 57),Z2346,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z521,(R u94 (R u78 Z1545 78) 94),(R Z2485 u80 80),Z3493⟩,⟨Z896,(R (R Z1815 u97 97) u100 100),Z2764,Z3814⟩,⟨(R u94 (R u85 Z1104 85) 94),(R Z2060 u100 100),Z2909,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4129,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1168 85),Z2168,(R u121 Z2943 121)⟩,⟨Z371,(R u91 Z1376 91),(R u78 Z2374 78),Z3300⟩,⟨Z566,(R u91 (R u79 Z1591 79) 91),Z2588,Z3608⟩,⟨Z936,(R u101 Z1936 101),Z2798,Z3911⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4164,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1199,Z2250,(R u57 Z3106 57)⟩,⟨Z459,Z1432,Z2413,Z3326⟩,⟨(R u79 (R u78 Z645 78) 79),Z1641,Z2627,Z3661⟩,⟨Z989,(R u101 Z1985 101),(R Z2832 u53 53),Z4017⟩⟩,⟨⟨Z152,Z1224,(R u101 Z2313 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u78 Z496 78),(R u94 Z1530 94),Z2439,Z3428⟩,⟨(R (R u79 Z773 79) u80 80),(R (R Z1761 u97 97) u100 100),(R u60 Z2658 60),Z3752⟩,⟨(R u21 Z1046 21),Z2027,(R (R Z2880 u64 64) u184 184),Z4042⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u121 Z1271 121),(R Z2354 u14 14),Z3245⟩,⟨(R u91 Z541 91),Z1557,(R u57 Z2490 57),Z3501⟩,⟨Z900,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2768,Z3821⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),(R u57 Z2925 57),(R (R Z4105 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4113 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),Z2117,(R u121 Z2932 121)⟩,⟨(R u78 Z293 78),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2361,Z3258⟩,⟨(R u91 Z546 91),(R (R Z1578 u15 15) u27 27),Z2547,Z3519⟩,⟨Z920,Z1905,(R Z2776 u53 53),Z3866⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4137,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u121 Z2979 121)⟩,⟨(R Z404 u80 80),(R u91 Z1389 91),Z2387,(R Z3311 u124 124)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u91 (R u79 Z1598 79) 91),Z2593,Z3632⟩,⟨(R (R Z962 u17 17) u27 27),Z1957,Z2806,Z3923⟩⟩,⟨⟨(R u65 Z117 65),Z1213,(R (R Z2273 u100 100) u124 124),(R u121 Z3132 121)⟩,⟨Z474,(R u21 Z1458 21),(R u79 Z2418 79),Z3357⟩,⟨(R u78 Z702 78),(R Z1657 u80 80),Z2643,Z3670⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1996 101),Z2841,Z4025⟩⟩,⟨⟨Z172,Z1230,Z2329,(R u94 Z3204 94)⟩,⟨Z501,(R u94 (R u78 Z1538 78) 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3446⟩,⟨Z796,(R (R Z1787 u33 33) u36 36),Z2677,Z3765⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2046,Z2888,(R (R Z4067 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4117,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1142 21),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R u121 Z2936 121)⟩,⟨Z333,(R u94 Z1325 94),Z2367,Z3262⟩,⟨(R u79 Z551 79),Z1583,Z2557,Z3525⟩,⟨Z925,(R u37 Z1910 37),Z2791,Z3901⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4144,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1190,Z2205,(R u121 Z3036 121)⟩,⟨(R u1 Z417 1),(R u91 Z1393 91),Z2399,Z3317⟩,⟨(R Z612 u80 80),(R (R (R Z1627 u28 28) u30 30) u160 160),Z2610,Z3639⟩,⟨(R u91 Z971 91),(R u37 Z1961 37),Z2814,Z3930⟩⟩,⟨⟨(R u65 Z128 65),Z1217,(R u37 Z2278 37),(R u121 Z3144 121)⟩,⟨(R Z484 u14 14),(R u94 (R u85 Z1481 85) 94),Z2425,Z3415⟩,⟨(R u94 (R u78 Z714 78) 94),(R (R Z1734 u33 33) u36 36),Z2647,Z3696⟩,⟨Z1036,(R u101 Z2000 101),Z2851,Z4032⟩⟩,⟨⟨Z179,Z1235,Z2340,Z3227⟩,⟨Z505,(R u94 (R u78 Z1542 78) 94),Z2482,Z3475⟩,⟨(R (R Z801 u14 14) u15 15),Z1811,(R (R Z2698 u100 100) u124 124),Z3810⟩,⟨(R u21 Z1083 21),Z2053,Z2906,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4124,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),Z2165,(R u121 Z2940 121)⟩,⟨(R u79 Z346 79),(R u91 Z1372 91),(R u78 Z2371 78),Z3294⟩,⟨(R u91 (R u79 Z557 79) 91),(R u79 Z1587 79),(R (R Z2565 u58 58) u178 178),Z3557⟩,⟨(R Z930 u81 81),(R u101 Z1933 101),Z2795,Z3908⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,Z1195,Z2220,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u65 Z446 65),(R u91 Z1425 91),Z2409,Z3322⟩,⟨(R Z617 u80 80),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2618 u59 59) u179 179),Z3645⟩,⟨Z981,(R u37 Z1972 37),Z2826,Z3936⟩⟩,⟨⟨Z141,Z1221,(R u101 Z2304 101),Z3166⟩,⟨(R u78 Z491 78),(R u85 Z1493 85),Z2429,Z3424⟩,⟨(R u79 Z765 79),Z1757,(R u60 Z2652 60),Z3746⟩,⟨Z1040,Z2020,Z2859,Z4039⟩⟩,⟨⟨(R Z191 u100 100),(R (R Z1256 u17 17) u27 27),(R Z2351 u14 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z533 u15 15) u27 27),(R u94 (R u78 Z1546 78) 94),(R Z2486 u80 80),Z3495⟩,⟨Z897,(R u37 Z1873 37),Z2765,Z3816⟩,⟨(R u85 Z1106 85),(R Z2062 u100 100),Z2910,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4131,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1169 85),Z2169,(R u121 Z2944 121)⟩,⟨(R Z375 u136 136),(R u91 Z1381 91),(R u78 Z2375 78),Z3304⟩,⟨Z567,(R u91 Z1592 91),Z2589,Z3609⟩,⟨Z942,(R u101 Z1937 101),(R Z2801 u117 117),Z3914⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4167,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1200,Z2253,(R u57 Z3111 57)⟩,⟨Z462,Z1434,Z2414,Z3327⟩,⟨(R u79 (R u78 Z647 78) 79),(R u94 Z1643 94),Z2630,Z3663⟩,⟨Z990,(R u101 Z1986 101),Z2837,Z4019⟩⟩,⟨⟨Z155,Z1225,(R u101 Z2316 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u78 Z497 78),(R u94 (R u78 Z1532 78) 94),Z2444,Z3430⟩,⟨(R (R u79 Z774 79) u80 80),Z1765,Z2660,Z3753⟩,⟨(R u21 Z1050 21),Z2031,(R (R Z2881 u64 64) u184 184),Z4043⟩⟩,⟨⟨(R u78 Z284 78),(R u121 (R u91 Z1274 91) 121),(R Z2355 u14 14),Z3246⟩,⟨Z542,Z1562,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3503⟩,⟨Z901,(R u101 Z1889 101),Z2769,Z3823⟩,⟨(R u94 (R u85 Z1110 85) 94),(R u121 Z2100 121),(R u57 Z2927 57),(R (R Z4106 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4114,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1131 21),Z2135,(R u121 Z2933 121)⟩,⟨(R Z296 u69 69),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u78 Z2362 78),Z3259⟩,⟨Z547,(R (R Z1579 u15 15) u27 27),Z2548,Z3521⟩,⟨Z922,(R u37 Z1906 37),(R Z2777 u53 53),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4139,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1187,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u121 Z2980 121)⟩,⟨(R Z405 u80 80),(R u91 Z1390 91),Z2388,(R Z3312 u124 124)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1599 79),Z2594,Z3633⟩,⟨(R u91 Z967 91),Z1958,Z2811,Z3925⟩⟩,⟨⟨(R u65 Z118 65),Z1214,(R (R Z2274 u100 100) u124 124),(R u121 Z3137 121)⟩,⟨Z475,(R u21 Z1462 21),Z2420,Z3359⟩,⟨(R u94 (R u78 Z703 78) 94),Z1712,Z2644,Z3689⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1997 101),Z2842,Z4026⟩⟩,⟨⟨Z173,Z1231,Z2330,Z3205⟩,⟨(R u78 Z502 78),(R u94 Z1539 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3449⟩,⟨Z797,(R (R Z1788 u33 33) u36 36),Z2680,Z3769⟩,⟨Z1076,Z2047,Z2895,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1144 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2937 121)⟩,⟨(R u79 Z334 79),(R u94 Z1326 94),(R u78 Z2368 78),Z3263⟩,⟨(R u91 Z554 91),(R u91 Z1584 91),Z2560,Z3545⟩,⟨Z927,(R u37 Z1911 37),Z2792,Z3903⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1191,Z2217,(R u121 Z3037 121)⟩,⟨(R u1 Z420 1),(R u91 Z1421 91),(R Z2404 u15 15),Z3318⟩,⟨(R Z613 u80 80),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2613,Z3641⟩,⟨Z972,(R u37 Z1969 37),Z2815,Z3931⟩⟩,⟨⟨(R u65 Z129 65),Z1218,(R u37 Z2284 37),(R u121 Z3150 121)⟩,⟨(R u78 Z486 78),(R u94 (R u85 Z1482 85) 94),(R u79 Z2426 79),Z3417⟩,⟨(R (R u78 Z719 78) u80 80),(R (R Z1735 u33 33) u36 36),Z2648,Z3742⟩,⟨Z1037,Z2009,Z2852,Z4033⟩⟩,⟨⟨Z181,(R u57 Z1242 57),Z2341,Z3231⟩,⟨Z512,(R u94 (R u78 Z1543 78) 94),(R Z2483 u80 80),Z3488⟩,⟨Z883,(R (R Z1813 u97 97) u100 100),(R (R Z2699 u100 100) u124 124),Z3811⟩,⟨(R (R Z1102 u30 30) u150 150),Z2057,Z2907,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4125,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),Z2166,(R u121 Z2941 121)⟩,⟨(R Z349 u69 69),(R u91 Z1373 91),Z2372,Z3298⟩,⟨(R u91 Z558 91),Z1588,(R (R Z2567 u58 58) u178 178),Z3560⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),Z2796,Z3909⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4153,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1196,Z2221,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u65 Z447 65),(R u91 Z1426 91),Z2411,Z3323⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u94 Z1634 94),(R (R Z2619 u59 59) u179 179),Z3649⟩,⟨(R u91 Z982 91),(R u37 Z1973 37),(R Z2829 u53 53),Z3938⟩⟩,⟨⟨Z146,Z1222,(R u101 Z2307 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z492 78),(R u94 Z1527 94),Z2435,Z3425⟩,⟨(R (R u79 Z771 79) u80 80),Z1758,Z2654,Z3747⟩,⟨Z1041,Z2025,Z2863,Z4040⟩⟩,⟨⟨(R Z192 u100 100),(R u121 (R u91 Z1265 91) 121),(R Z2352 u14 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z538 u15 15) u27 27),(R u94 Z1548 94),(R Z2487 u80 80),Z3496⟩,⟨Z898,(R u37 Z1875 37),Z2766,Z3817⟩,⟨(R u94 (R u85 Z1107 85) 94),(R Z2063 u100 100),Z2911,(R (R Z4103 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4132,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1170 85),Z2170,(R u121 Z2945 121)⟩,⟨(R Z400 u80 80),(R u91 Z1384 91),Z2382,Z3305⟩,⟨Z576,(R u79 Z1595 79),Z2590,Z3610⟩,⟨Z943,(R u101 Z1938 101),(R Z2802 u117 117),Z3916⟩⟩,⟨⟨(R u1 Z103 1),Z1201,Z2256,(R u57 Z3112 57)⟩,⟨Z463,Z1437,(R u79 Z2415 79),Z3328⟩,⟨(R u79 (R u78 Z648 78) 79),(R u94 Z1645 94),Z2639,Z3665⟩,⟨Z992,(R u101 Z1987 101),Z2838,(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨Z158,Z1226,(R u101 Z2317 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u78 Z498 78),(R u94 Z1533 94),Z2450,Z3441⟩,⟨(R (R u79 Z775 79) u80 80),Z1782,(R u60 Z2662 60),Z3755⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2033 u36 36),(R (R Z2884 u64 64) u184 184),Z4046⟩⟩,⟨⟨(R u78 Z287 78),(R u121 (R u91 Z1277 91) 121),Z2356,Z3251⟩,⟨(R u79 Z543 79),(R (R Z1574 u15 15) u27 27),(R u121 Z2516 121),Z3505⟩,⟨Z903,(R u101 Z1891 101),Z2770,Z3824⟩,⟨(R u94 (R u85 Z1111 85) 94),(R u121 Z2102 121),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R (R Z4107 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4115,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1133 21),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R u121 Z2934 121)⟩,⟨(R u79 Z331 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3260⟩,⟨(R u91 Z548 91),(R u91 Z1580 91),Z2551,Z3522⟩,⟨Z923,(R u37 Z1907 37),(R Z2778 u53 53),Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4140,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1188,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2981 121)⟩,⟨(R u1 Z408 1),(R u91 Z1391 91),Z2390,(R Z3315 u124 124)⟩,⟨Z595,Z1606,Z2600,Z3635⟩,⟨Z969,(R u37 Z1959 37),Z2812,(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z126 65),Z1215,(R (R Z2275 u100 100) u124 124),(R u121 Z3138 121)⟩,⟨Z479,(R (R Z1470 u30 30) u157 157),(R u79 Z2421 79),Z3376⟩,⟨(R u94 (R u78 Z705 78) 94),Z1729,Z2645,Z3690⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1998 101),Z2849,Z4027⟩⟩,⟨⟨Z175,Z1233,Z2332,Z3211⟩,⟨(R u78 Z503 78),(R u94 (R u78 Z1540 78) 94),Z2467,Z3471⟩,⟨(R (R Z799 u14 14) u15 15),Z1808,Z2686,Z3773⟩,⟨(R u21 Z1077 21),Z2051,Z2897,Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4122,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1156 85),Z2145,(R u121 Z2938 121)⟩,⟨(R u79 Z335 79),Z1338,Z2369,Z3292⟩,⟨(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z1585 79) 91),(R (R Z2562 u58 58) u178 178),Z3548⟩,⟨Z928,(R u37 Z1913 37),Z2793,(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4147,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1193,Z2218,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u65 Z434 65),(R u91 Z1422 91),(R Z2406 u15 15),Z3319⟩,⟨(R Z614 u80 80),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2615 u59 59) u179 179),Z3642⟩,⟨(R u91 Z979 91),(R u37 Z1970 37),Z2823,Z3932⟩⟩,⟨⟨(R u65 Z130 65),Z1219,(R u37 Z2290 37),(R Z3155 u117 117)⟩,⟨Z488,(R u85 Z1488 85),(R u79 Z2427 79),Z3418⟩,⟨(R u79 Z761 79),Z1755,(R u60 Z2649 60),Z3743⟩,⟨Z1038,Z2011,(R Z2855 u117 117),Z4035⟩⟩,⟨⟨Z184,(R u57 Z1245 57),Z2343,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z516,(R u94 Z1544 94),(R Z2484 u80 80),Z3491⟩,⟨Z894,(R (R Z1814 u97 97) u100 100),Z2753,Z3813⟩,⟨(R u85 Z1103 85),(R Z2058 u100 100),Z2908,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4126,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1167 85),Z2167,(R u121 Z2942 121)⟩,⟨Z353,(R u91 Z1375 91),(R u78 Z2373 78),Z3299⟩,⟨Z565,(R u79 Z1589 79),Z2579,Z3606⟩,⟨(R Z934 u81 81),(R u101 Z1935 101),Z2797,Z3910⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4163,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1197,Z2222,Z3105⟩,⟨Z455,(R u91 Z1428 91),(R u79 Z2412 79),Z3325⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u94 Z1636 94),Z2626,Z3651⟩,⟨(R Z985 u81 81),(R Z1983 u167 167),(R Z2830 u53 53),Z3939⟩⟩,⟨⟨Z149,Z1223,(R u101 Z2310 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z495,(R u94 (R u78 Z1529 78) 94),Z2437,Z3427⟩,⟨(R (R u79 Z772 79) u80 80),(R (R Z1760 u97 97) u100 100),(R u60 Z2656 60),Z3749⟩,⟨(R u21 Z1044 21),Z2026,Z2869,Z4041⟩⟩,⟨⟨(R Z193 u100 100),(R u121 Z1268 121),(R Z2353 u14 14),Z3239⟩,⟨(R u79 Z539 79),Z1553,Z2488,Z3500⟩,⟨Z899,(R u37 Z1879 37),Z2767,Z3820⟩,⟨(R u85 Z1108 85),(R u121 Z2093 121),(R u57 Z2923 57),(R (R Z4104 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4133,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1171 85),Z2188,(R u121 Z2977 121)⟩,⟨(R Z401 u80 80),(R u91 Z1385 91),Z2383,Z3306⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u91 (R u79 Z1596 79) 91),Z2591,Z3612⟩,⟨Z946,(R u101 Z1939 101),(R Z2803 u117 117),Z3917⟩⟩,⟨⟨(R u1 Z104 1),Z1202,Z2262,(R u57 Z3117 57)⟩,⟨Z469,(R Z1446 u124 124),Z2416,Z3351⟩,⟨(R u78 Z651 78),(R u94 Z1647 94),Z2641,Z3666⟩,⟨Z1001,(R u101 Z1988 101),Z2839,Z4023⟩⟩,⟨⟨(R Z163 u36 36),Z1227,(R u101 Z2322 101),Z3192⟩,⟨Z499,(R u94 (R u78 Z1536 78) 94),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3443⟩,⟨Z794,Z1784,(R u60 Z2665 60),Z3756⟩,⟨(R u85 Z1060 85),(R Z2034 u36 36),(R (R Z2885 u64 64) u184 184),Z4048⟩⟩,⟨⟨(R u78 Z288 78),Z1288,Z2358,Z3252⟩,⟨(R u91 (R u79 Z544 79) 91),(R Z1575 u27 27),Z2541,Z3506⟩,⟨(R Z906 u17 17),(R u101 Z1895 101),Z2771,Z3825⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),(R u121 Z2930 121),(R (R Z4110 u36 36) u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
