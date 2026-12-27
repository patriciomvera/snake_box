import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s2722927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436415078) (lf 57349) (lf 57349)) (lf 8560081976655523119240) (lf 745551) (lf 2007267)) (node (node (lf 756688309476966532) (lf 1925204) (lf 756688309476966532) (lf 756688309476966532)) (lf 106114751783057) (lf 6174711828) (lf 1139548161054572732)) (node (lf 47832446984199) (lf 4094124083) (lf 14967038159) (lf 3178801)) (node (lf 122056126677134) (lf 17114325167) (lf 136904835915945) (lf 9664225296))) (node (node (node (lf 1089541) (lf 136351522422836) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 7315529805) (lf 16712114357)) (node (node (lf 1187857) (lf 139653278580836) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 9076770979996205891734) (lf 1148553160883421374)) (node (lf 12282159239) (lf 35738221977645) (lf 1876069) (lf 3227975)) (node (lf 1859747) (lf 12953551024) (lf 68726792429613) (lf 10201096216))) (node (node (node (lf 13221798021) (lf 13087801408) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 6376005711) (lf 1121531563521933528)) (node (lf 225194276496244755) (lf 32988906012692) (lf 16846119067) (lf 3227925)) (node (lf 119307280490633) (lf 139101174472877) (lf 9003074085041038983332) (lf 3342685)) (node (lf 8412490009117514285188) (lf 55531042086981) (lf 13503584176538450182222) (lf 12215148598))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 8781650092566125265038) (lf 17114816731)) (node (lf 10182981044251920580612) (lf 34088551858214) (lf 69825364418639) (lf 3195173)) (node (lf 14832328853) (lf 11732696719620923932718) (lf 9076870068535266394278) (lf 3211631)) (node (lf 127005875298439) (lf 127008023109831) (lf 16040927409) (lf 1335403)))) (node (node (node (node (lf 548883) (lf 16912810108) (lf 548883) (lf 548883)) (lf 385069) (lf 1695949) (lf 2023651)) (node (node (lf 13758505101) (lf 125358687682646) (lf 13758505101) (lf 13758505101)) (lf 97318390276241) (lf 52232641372183) (lf 2089087)) (node (lf 10268893331) (lf 8254906427) (lf 14967054545) (lf 3309875)) (node (lf 35736342700049) (lf 35738356162593) (lf 16712016041) (lf 125353990062096))) (node (node (node (lf 2483200005) (lf 12214362166) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 6241755149) (lf 17114800375)) (node (node (lf 44533509529617) (lf 138553901154406) (lf 44533509529617) (lf 44533509529617)) (lf 3959840787) (lf 14564384921) (lf 3195139)) (node (lf 7896026202252887867526) (lf 11658630518499585720364) (lf 55531981545509) (lf 3244363)) (node (lf 10773132750418740527108) (lf 811075) (lf 15906676941) (lf 125354526933016))) (node (node (node (lf 4764803079) (lf 126456722931776) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 5302181903) (lf 136905708339416)) (node (lf 10403111059) (lf 103915996881045) (lf 68725718556749) (lf 3211543)) (node (lf 118757524684936) (lf 16980091061) (lf 61029808365607) (lf 3293535)) (node (lf 56628003266567) (lf 125907840311429) (lf 16040911055) (lf 1597475))) (node (node (node (lf 1140924423) (lf 1597547) (lf 1140924423) (lf 1140924423)) (lf 11745419407) (lf 1513254010252525584) (lf 2072701)) (node (lf 12147925139) (lf 100617327796375) (lf 17114587355) (lf 3162407)) (node (lf 103364428988556) (lf 106115691372719) (lf 9076870067985174806694) (lf 3309935)) (node (lf 8486322024707295297670) (lf 963883583311200390) (lf 130857723298000) (lf 16912449571)))) (node (node (node (node (lf 1335429) (lf 12080144436) (lf 1335429) (lf 1335429)) (lf 876603) (lf 1695939) (lf 2056403)) (node (node (lf 918828891648401540) (lf 136353804124246) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686289) (lf 51682885550102) (lf 69827176546398)) (node (lf 12282175639) (lf 16845873339) (lf 14899970264) (lf 3211583)) (node (lf 1335331) (lf 35738289045536) (lf 876643) (lf 138548129792016))) (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 14832738501) (lf 17114783975)) (node (node (lf 936845489248256140) (lf 16912449643) (lf 936845489248256140) (lf 936845489248256140)) (lf 12148170899) (lf 1794139) (lf 3293443)) (node (lf 18143619768329) (lf 139101174472891) (lf 468429893160960036) (lf 3178833)) (node (lf 125905692598437) (lf 1859779) (lf 15906480301) (lf 136349643374616))) (node (node (node (lf 4765048839) (lf 138551351017536) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 14966989007) (lf 8389615707)) (node (lf 29138736029715) (lf 1098981675319574676) (lf 1810651) (lf 3326231)) (node (lf 1269907) (lf 35738356244535) (lf 495453140528414758) (lf 3228003)) (node (lf 100617059377319) (lf 5839118407) (lf 16040714415) (lf 1335380))) (node (node (node (lf 9739988966106397196292) (lf 16912449603) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040452239) (lf 1712333) (lf 68726792364093)) (node (lf 12147925125) (lf 855784546461073558) (lf 1827031) (lf 3309863)) (node (lf 120958896734348) (lf 140200686117039) (lf 8121032807) (lf 3219847)) (node (lf 128104984289447) (lf 57179973926980) (lf 130857454665904) (lf 12080971828)))) (node (node (node (node (lf 1597575) (lf 125356405981236) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 1053962173398220994) (lf 1728691)) (node (node (lf 13892722831) (lf 15301697636) (lf 13892722831) (lf 13892722831)) (lf 12953460881) (lf 122609976533143) (lf 1148555360443678942)) (node (lf 118209782161559) (lf 1548349) (lf 1859683) (lf 3350935)) (node (lf 811043) (lf 106115624304816) (lf 1925347) (lf 11275534360))) (node (node (node (lf 11074117765) (lf 136351656640566) (lf 11074117765) (lf 11074117765)) (lf 12685025453) (lf 15906480269) (lf 16577781943)) (node (node (lf 1543675923) (lf 138555109113976) (lf 1543675923) (lf 1543675923)) (lf 33538661834773) (lf 8255168603) (lf 3178761)) (node (lf 17593863946248) (lf 106115557138605) (lf 9003074085041039229092) (lf 3178845)) (node (lf 99517413499013) (lf 5167947781) (lf 1957999) (lf 1376419))) (node (node (node (lf 13355786375) (lf 14362001475) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 16040714439) (lf 114248139091603012690067514)) (node (lf 46730922074117) (lf 1499191) (lf 2072797) (lf 3244321)) (node (lf 14698111123) (lf 69823350956079) (lf 131407277777095) (lf 3178861)) (node (lf 127005875314855) (lf 6912794631) (lf 140203773255855) (lf 15302156388))) (node (node (node (lf 92919001325701) (lf 14362001492) (lf 92919001325701) (lf 92919001325701)) (lf 35737416605713) (lf 14698602707) (lf 68726725247036)) (node (lf 30238247673863) (lf 1107989974220062870) (lf 140202699612375) (lf 3244331)) (node (lf 14966841499) (lf 17114325179) (lf 136904835916005) (lf 10939924496)) (node (lf 128104447385737) (lf 57179973910536) (lf 811059) (lf 1597608))))) (node (node (node (node (node (lf 155653) (lf 1376363) (lf 155653) (lf 155653)) (lf 1044928033423917192) (lf 876623) (lf 2007251)) (node (node (lf 9731940485) (lf 16643981396) (lf 9731940485) (lf 9731940485)) (lf 12953460911) (lf 5704810516) (lf 1139548160517701820)) (node (lf 10256632912558071889926) (lf 8254890043) (lf 17114587351) (lf 3211569)) (node (lf 122058542629014) (lf 9371810785588751548590) (lf 16712016101) (lf 13087408144))) (node (node (node (lf 1409359877) (lf 138550545711156) (lf 1409359877) (lf 1409359877)) (lf 1532067) (lf 6241755205) (lf 16980549861)) (node (node (lf 26940249612297) (lf 15435915366) (lf 26940249612297) (lf 26940249612297)) (lf 3557187603) (lf 9076798002144061472918) (lf 9408965512754617893054)) (node (lf 14429642887) (lf 68723839311925) (lf 57731139264549) (lf 3342663)) (node (lf 1351717) (lf 1597507) (lf 13429720636300764741676) (lf 13087473688))) (node (node (node (lf 1105927) (lf 12885590080) (lf 1105927) (lf 1105927)) (lf 15906218149) (lf 7449747535) (lf 136905708437736)) (node (lf 10134659219) (lf 29140413874196) (lf 9224371956933029675162) (lf 3277077)) (node (lf 84122707067016) (lf 16980123837) (lf 1892455) (lf 3211615)) (node (lf 8412526040113556504708) (lf 46734412128261) (lf 13503516619794991923246) (lf 12885426211))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 1712209) (lf 17114816699)) (node (lf 10182981059645083369476) (lf 34088551858198) (lf 1576312102422495310) (lf 3227941)) (node (lf 14832607387) (lf 106115691405495) (lf 8781695141208057757862) (lf 3244399)) (node (lf 6715398561535624495238) (lf 118211393151111) (lf 16040730801) (lf 1925283)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047027838) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 1679555) (lf 2023635)) (node (node (lf 11610988677) (lf 126458199326806) (lf 11610988677) (lf 11610988677)) (lf 11879686313) (lf 6308945990) (lf 69827243663455)) (node (lf 100615582834835) (lf 3959840795) (lf 14832836817) (lf 3326259)) (node (lf 158331889188880) (lf 35738221944865) (lf 1925227) (lf 126453501706256))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 14027432133) (lf 16712130791)) (node (node (lf 2951695242168969052172) (lf 139653412798566) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 92484965266054652776169490) (lf 136903762043033) (lf 3227907)) (node (lf 1253401) (lf 11658900734477227950124) (lf 59930162274341) (lf 3260747)) (node (lf 10773348923200854310916) (lf 1614019) (lf 15906676909) (lf 126454038577176))) (node (node (node (lf 4764852231) (lf 12885778496) (lf 4764852231) (lf 4764852231)) (lf 8707709976289488437388) (lf 7449862223) (lf 136905574121688)) (node (lf 14161207443) (lf 134702322458773) (lf 1567303803656110156) (lf 3227927)) (node (lf 118757524668552) (lf 16980091053) (lf 56631493189671) (lf 3318163)) (node (lf 56628540137479) (lf 112163408068740) (lf 16040911023) (lf 1335363))) (node (node (node (lf 1677795335) (lf 1925315) (lf 1677795335) (lf 1677795335)) (lf 16040452263) (lf 1712335) (lf 68727732019293)) (node (lf 10268876933) (lf 105015642742935) (lf 1827035) (lf 3211559)) (node (lf 120956615032972) (lf 12953575607) (lf 1908841) (lf 3342703)) (node (lf 97318121824421) (lf 1035941177349128326) (lf 130857723297968) (lf 16912769148)))) (node (node (node (node (lf 1597573) (lf 13087703092) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 1794255) (lf 2056371)) (node (node (lf 1216014783430647814) (lf 138552827412566) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 106114751733905) (lf 122610110881991) (lf 69827176546366)) (node (lf 14429659287) (lf 12819325083) (lf 14899970256) (lf 3244351)) (node (lf 303139) (lf 35738154827808) (lf 1007723) (lf 139647641436176))) (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 15906480325) (lf 17114783959)) (node (node (lf 936845489248256136) (lf 16913358972) (lf 936845489248256136) (lf 936845489248256136)) (lf 12550856883) (lf 6376104027) (lf 3318163)) (node (lf 18143619751945) (lf 12685107381) (lf 486445941139210276) (lf 3211601)) (node (lf 99517145063557) (lf 1613893) (lf 139104127590605) (lf 138548666662936))) (node (node (node (lf 9597689991) (lf 139650862661696) (lf 9597689991) (lf 9597689991)) (lf 7449485359) (lf 16040730831) (lf 8389615675)) (node (lf 46730922074131) (lf 1098977826827436180) (lf 16980353243) (lf 3162395)) (node (lf 1532059) (lf 69823350956091) (lf 468430992672604198) (lf 3309923)) (node (lf 96218610196615) (lf 6912860231) (lf 140203773452495) (lf 14362001443))) (node (node (node (lf 92918464454791) (lf 16913031292) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 14027432081) (lf 68727664902236)) (node (lf 1237015) (lf 1107989974220161190) (lf 17114587343) (lf 3326247)) (node (lf 10403111055) (lf 17114341567) (lf 8121032805) (lf 3309947)) (node (lf 128104447402121) (lf 43985163288584) (lf 129757943038128) (lf 12215189558)))) (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 1679437) (lf 9224480056518695862450)) (node (node (lf 13892706439) (lf 15772450916) (lf 13892706439) (lf 13892706439)) (lf 7084346957107568115856) (lf 9076798002144061571270) (lf 1148555360443678910)) (node (lf 12282159251) (lf 35738222026805) (lf 6913040483) (lf 3293509)) (node (lf 1351843) (lf 12953567420) (lf 2056427) (lf 98966247473176))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 11879686285) (lf 8707854109071898083468) (lf 16577650871)) (node (node (lf 3422724115) (lf 139654620758136) (lf 3422724115) (lf 3422724115)) (lf 29140480991253) (lf 6376087579) (lf 3244303)) (node (lf 17593863929864) (lf 12953559221) (lf 8707908163813707907236) (lf 3244381)) (node (lf 125906229502117) (lf 6778691653) (lf 69826438291535) (lf 12080021539))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 13893165199) (lf 17114833147)) (node (lf 46732801155093) (lf 34638307680279) (lf 16980353229) (lf 3293473)) (node (lf 14698373275) (lf 69823216705591) (lf 128108608413863) (lf 3244397)) (node (lf 127004935774343) (lf 56630687948871) (lf 9372022478413690945710) (lf 15435874339))) (node (node (node (lf 92919001391241) (lf 15301640276) (lf 92919001391241) (lf 92919001391241)) (lf 1369121227842879504) (lf 14430134419) (lf 139104127525053)) (node (lf 47830433718279) (lf 9076653868811560468630) (lf 14967070935) (lf 3260715)) (node (lf 12819030159) (lf 12819292335) (lf 128108608659625) (lf 11275468816)) (node (lf 128104984289417) (lf 647245) (lf 8188084274) (lf 1376340))))) (node (node (node (node (node (lf 155655) (lf 1925288) (lf 155655) (lf 155655)) (lf 1044931881915957384) (lf 876635) (lf 2007219)) (node (node (lf 95117487743109) (lf 16912449620) (lf 95117487743109) (lf 95117487743109)) (lf 11879702673) (lf 50583239688212) (lf 9335178535360133824700)) (node (lf 10256777027746147745798) (lf 4228341811) (lf 17114587343) (lf 3195187)) (node (lf 122058542629006) (lf 1581121) (lf 15638241449) (lf 9664364560))) (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (lf 1925307) (lf 7315497029) (lf 16980549813)) (node (node (lf 44532435656713) (lf 15772467302) (lf 44532435656713) (lf 44532435656713)) (lf 3959873587) (lf 9076798001593970114710) (lf 3162371)) (node (lf 14429905047) (lf 68723839311917) (lf 59930162520133) (lf 3162443)) (node (lf 55528894341157) (lf 565315) (lf 13429788191944845393964) (lf 10201235480))) (node (node (node (lf 1543577607) (lf 117660629778496) (lf 1543577607) (lf 1543577607)) (lf 12684992653) (lf 6375989319) (lf 136905708437720)) (node (lf 10403094675) (lf 32988905898004) (lf 1810525) (lf 3293461)) (node (lf 972861642219094152) (lf 12685058221) (lf 57731273252903) (lf 3244383)) (node (lf 1368103) (lf 55531042021381) (lf 13503584176538449985582) (lf 12886237248))) (node (node (node (lf 7305658333200028598407) (lf 876611) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040468655) (lf 5436465169) (lf 16846119099)) (node (lf 10268876947) (lf 30239925518358) (lf 1576329145188302926) (lf 3309861)) (node (lf 12684796045) (lf 12953575611) (lf 9076843046387410583718) (lf 3260783)) (node (lf 8486322024707362447522) (lf 127007486173319) (lf 15906709713) (lf 16643981347)))) (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 483375) (lf 1794253) (lf 2023603)) (node (node (lf 13758472325) (lf 14362173526) (lf 13758472325) (lf 13758472325)) (lf 106114751766673) (lf 6308945942) (lf 69827243532351)) (node (lf 118207768879251) (lf 4501284810151336230938) (lf 122060556402896) (lf 3178813)) (node (lf 158333969637400) (lf 35738289143856) (lf 893035) (lf 15771762704))) (node (node (node (lf 4630814725) (lf 12214501430) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 14832771277) (lf 16712130775)) (node (node (lf 792713258540826760) (lf 16643981419) (lf 792713258540826760) (lf 792713258540826760)) (lf 12282405043) (lf 16711884953) (lf 3252619)) (node (lf 18143619768341) (lf 106115557187765) (lf 486445941139456068) (lf 3293515)) (node (lf 99517413531813) (lf 1630403) (lf 16980484301) (lf 10201423896))) (node (node (node (lf 2617434119) (lf 15772155968) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 4058707078566841466894) (lf 2056315)) (node (lf 7748434236364146507923) (lf 846776247694688404) (lf 1567320846287716428) (lf 3277079)) (node (lf 155037179535378) (lf 9298023808194401697964) (lf 61029808136231) (lf 3342687)) (node (lf 10846928735012479320070) (lf 125357547602052) (lf 17114718415) (lf 1597603))) (node (node (node (lf 1677795333) (lf 16643981379) (lf 1677795333) (lf 1677795333)) (lf 12819226767) (lf 14027448465) (lf 68727732019261)) (node (lf 12147957909) (lf 135802505322663) (lf 14967038159) (lf 3227943)) (node (lf 120958896783508) (lf 140200686117047) (lf 66527500755045) (lf 3252619)) (node (lf 92919941079177) (lf 7047012421) (lf 1071986469257216176) (lf 17046683683)))) (node (node (node (node (lf 1204359) (lf 12080283700) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 1925327) (lf 1859795)) (node (node (lf 9731956871) (lf 139652339056726) (lf 9731956871) (lf 9731956871)) (lf 12953460905) (lf 135804250415303) (lf 69827176415294)) (node (lf 100615582834823) (lf 16845889723) (lf 14899937488) (lf 3277119)) (node (lf 319523) (lf 106115691421873) (lf 1941739) (lf 10200834072))) (node (node (node (lf 13221568645) (lf 12214689846) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 13758931085) (lf 17114783927)) (node (node (lf 936845489248239752) (lf 17046683755) (lf 936845489248239752) (lf 936845489248239752)) (lf 12282388627) (lf 8255152219) (lf 3326211)) (node (lf 17593863946260) (lf 139100906021045) (lf 130307766132901) (lf 3293521)) (node (lf 125906229469349) (lf 5704884293) (lf 139104127590573) (lf 139648178307096))) (node (node (node (lf 10134560903) (lf 688195) (lf 10134560903) (lf 10134560903)) (lf 4228243495) (lf 14027448463) (lf 8523833435)) (node (lf 46732801122323) (lf 9002857884217955877012) (lf 16980353229) (lf 3195163)) (node (lf 1794203) (lf 35738356211759) (lf 495453140528185382) (lf 3342691)) (node (lf 127005338443943) (lf 6912925767) (lf 140203773452463) (lf 14362632278))) (node (node (node (lf 92919001325703) (lf 17046683715) (lf 92919001325703) (lf 92919001325703)) (lf 1450033) (lf 14027432081) (lf 68727664902204)) (node (lf 30238247673875) (lf 1107989974220161174) (lf 1827023) (lf 3162411)) (node (lf 12819062935) (lf 12819325111) (lf 1621361843598311524) (lf 3342715)) (node (lf 97318121808009) (lf 57179302821896) (lf 1007715) (lf 12886278208)))) (node (node (node (node (lf 1597587) (lf 12080472116) (lf 1597587) (lf 1597587)) (lf 1433763) (lf 5436448837) (lf 16980582645)) (node (node (lf 13892968591) (lf 136354743648356) (lf 13892968591) (lf 13892968591)) (lf 1466419) (lf 8191327264458147414166) (lf 1148555360443547838)) (node (lf 14429642899) (lf 68723839311931) (lf 106993846205060452603936802) (lf 3342661)) (node (lf 1368227) (lf 106115624304816) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 1695823) (lf 9372063017957162926262)) (node (node (lf 1812127763) (lf 139654889193596) (lf 1812127763) (lf 1812127763)) (lf 33538661720085) (lf 549490837760466970) (lf 3178773)) (node (lf 119307280507029) (lf 139101174472885) (lf 9003056068993060733092) (lf 3277149)) (node (lf 125906229436549) (lf 5704818693) (lf 69826438291503) (lf 12080930868))) (node (node (node (lf 13355835527) (lf 15301640259) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 14966972559) (lf 16980599003)) (node (lf 46732801122309) (lf 30239992635415) (lf 1826911) (lf 3326241)) (node (lf 10403094669) (lf 69823216672815) (lf 131407143297191) (lf 3309933)) (node (lf 127005875364007) (lf 56630687883271) (lf 16040960209) (lf 15436374118))) (node (node (node (lf 684626317392527492) (lf 15435874388) (lf 684626317392527492) (lf 684626317392527492)) (lf 106114751783081) (lf 51132995510293) (lf 1139548161054703836)) (node (lf 47832447000599) (lf 1531963) (lf 17114587355) (lf 3309867)) (node (lf 14966841487) (lf 140200551833775) (lf 16712016103) (lf 98965710602256)) (node (lf 792726454291169416) (lf 745549) (lf 2023669) (lf 14362673238))))) (node (node (node (node (node (lf 548871) (lf 16644374648) (lf 548871) (lf 548871)) (lf 1044931881915941000) (lf 12175328519692063703106) (lf 2056439)) (node (node (lf 11611021453) (lf 17046683732) (lf 11611021453) (lf 11611021453)) (lf 106114751766697) (lf 1761367) (lf 1139544861982818492)) (node (lf 10256777044238822162438) (lf 4228341787) (lf 14967087321) (lf 3227955)) (node (lf 122058542596238) (lf 35738356260897) (lf 136904835899561) (lf 117657408552976))) (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 7315628109) (lf 16443547829)) (node (node (lf 44533509398537) (lf 136354877866086) (lf 44533509398537) (lf 44533509398537)) (lf 3691405331) (lf 16711885015) (lf 3187075)) (node (lf 118209782145159) (lf 68723570810925) (lf 59930162520101) (lf 3195211)) (node (lf 55528894275589) (lf 581699) (lf 16980484325) (lf 117657945423896))) (node (node (node (lf 2617319431) (lf 125357211287616) (lf 2617319431) (lf 2617319431)) (lf 15906349229) (lf 7449731143) (lf 1121531563521933528)) (node (lf 14161191059) (lf 99517816152213) (lf 68725718605909) (lf 3326229)) (node (lf 118757524684948) (lf 139100905971885) (lf 61029808365639) (lf 3277151)) (node (lf 56628540203047) (lf 97926681115943859833552900) (lf 17114718439) (lf 548899))) (node (node (node (lf 1122313) (lf 1925187) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 5436448785) (lf 9372081034554964132026)) (node (lf 99516071190675) (lf 34088551759894) (lf 14967070935) (lf 3326245)) (node (lf 14832607373) (lf 140200686117051) (lf 9076870068535266164902) (lf 3285391)) (node (lf 8486285992611741450374) (lf 127008023044231) (lf 15906513073) (lf 16644333688)))) (node (node (node (node (lf 1204357) (lf 105565196386356) (lf 1204357) (lf 1204357)) (lf 876591) (lf 1925325) (lf 2056419)) (node (node (lf 13758734477) (lf 15772336214) (lf 13758734477) (lf 13758734477)) (lf 12953460909) (lf 5839044630) (lf 69826438225983)) (node (lf 10268893319) (lf 12819341499) (lf 122060556402896) (lf 3277117)) (node (lf 158333969637392) (lf 35738289143840) (lf 909419) (lf 136349106503696))) (node (node (node (lf 9463472261) (lf 117659958689846) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 15906513101) (lf 16712130743)) (node (node (lf 936828446616682632) (lf 16644923512) (lf 936828446616682632) (lf 936828446616682632)) (lf 12550840499) (lf 136354006220952) (lf 3260675)) (node (lf 13745439023113) (lf 12953559227) (lf 486445941139456036) (lf 3342667)) (node (lf 95119098552453) (lf 1728707) (lf 16980484269) (lf 15771828248))) (node (node (node (lf 4764917767) (lf 136352327729216) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 14027448519) (lf 8523849851)) (node (lf 1220629) (lf 1098981675319574692) (lf 16980353243) (lf 3293463)) (node (lf 155037179789339) (lf 1564735) (lf 495453140528414790) (lf 3195235)) (node (lf 10847144907794593103878) (lf 1630279) (lf 17114718383) (lf 688163))) (node (node (node (lf 1677860873) (lf 16644595832) (lf 1677860873) (lf 1677860873)) (lf 16040583343) (lf 14027448465) (lf 68727731888189)) (node (lf 99516071190661) (lf 135801968320663) (lf 17114587351) (lf 3260711)) (node (lf 120958896783500) (lf 12953575599) (lf 7047274597) (lf 3187075)) (node (lf 97318121824393) (lf 4765294601) (lf 130857723101360) (lf 17046986878)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 1794243) (lf 1859763)) (node (node (lf 11745239183) (lf 126459138850916) (lf 11745239183) (lf 11745239183)) (lf 11879653521) (lf 122609976631495) (lf 69826371108926)) (node (lf 118207768879239) (lf 9224227824150620029082) (lf 14765719760) (lf 3326271)) (node (lf 417827) (lf 106115624304816) (lf 1958123) (lf 10939990040))) (node (node (node (lf 10000375941) (lf 15772074038) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 14832738445) (lf 16577781975)) (node (node (lf 1204243) (lf 17047576702) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 6241869851) (lf 3350935)) (node (lf 13745371906056) (lf 16980091067) (lf 9003074085041039229124) (lf 3342673)) (node (lf 125905424130181) (lf 6778626117) (lf 9298226494919463764140) (lf 1376291))) (node (node (node (lf 11208302727) (lf 1597524) (lf 11208302727) (lf 11208302727)) (lf 3154436111) (lf 14966972615) (lf 8523833403)) (node (lf 29138736029701) (lf 1098981675319459988) (lf 1810637) (lf 3326235)) (node (lf 14698373275) (lf 69823350956087) (lf 495452590436827174) (lf 3211625)) (node (lf 100616656707719) (lf 5839052807) (lf 131407143362735) (lf 15301640227))) (node (node (node (lf 92918464454789) (lf 17047249022) (lf 92918464454789) (lf 92918464454789)) (lf 35737416622097) (lf 1712273) (lf 68727664771132)) (node (lf 47830433718291) (lf 1107986125593821334) (lf 2089183) (lf 3195179)) (node (lf 14966546575) (lf 140200551866551) (lf 15638257893) (lf 83572547584016)) (node (lf 128104984289445) (lf 57179973926920) (lf 1007667) (lf 1376323)))) (node (node (node (node (lf 873787397950718084) (lf 15772057652) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 6241787981) (lf 16712114405)) (node (node (lf 927837190414786694) (lf 138553766936676) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691421747) (lf 9076798002144061571222) (lf 1148555359906676926)) (node (lf 118209782145171) (lf 68723570860085) (lf 15504023779) (lf 3211591)) (node (lf 1466531) (lf 12953567408) (lf 68726792429645) (lf 105563317338136))) (node (node (node (lf 13221666949) (lf 12885450816) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 5436465223) (lf 2039929)) (node (lf 3422740499) (lf 32988906012708) (lf 14967087323) (lf 3195157)) (node (lf 119307280507017) (lf 12953559213) (lf 9003074083391570215076) (lf 3293533)) (node (lf 6641602578041397330052) (lf 6778560517) (lf 61029808201775) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 15302418532) (lf 11208417415) (lf 11208417415)) (lf 4058562945784431820814) (lf 16040714383) (lf 16980598971)) (node (lf 10182836929063844724740) (lf 34638307581975) (lf 69825364451415) (lf 3178789)) (node (lf 12684845205) (lf 11732417495893935570990) (lf 9076870068535266394310) (lf 3342701)) (node (lf 127005338427527) (lf 98531217821735768159698950) (lf 16040960177) (lf 1925155))) (node (node (node (lf 756683911430455428) (lf 876628) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879702697) (lf 6174711876) (lf 1139548161054703804)) (node (lf 47832446984211) (lf 4228358203) (lf 140202699579599) (lf 3326251)) (node (lf 104463940632718) (lf 17114325175) (lf 15638257833) (lf 100065222246416)) (node (lf 1044931881915957412) (lf 647235) (lf 2056437) (lf 15302197348))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x122a32cc5930cb1 0x183417c48bf87aa 0x36c09a42f185e2 0xb3430282d685f3) (w 0x3c40dc8345059b 0x230615682f48373 0x230e07881b30599 0x5a2462c64f0d29)) (q (w 0x89a463c23f0482 0x2421b3c36706e2 0x17fc34148c9886a 0x36c16046838d0e) (w 0xcec1684687853e 0x18cc27f849a9197 0x154c2fc82e4919b 0x14ec3008540919f))) (q (q (w 0x1a9c36f81aa8a77 0xe5a2a0c00b0d4a 0x9c404f48d183de 0x183430b856091a7) (w 0x182c308869891ab 0x2366037813891af 0x106246dc5f705c5 0xb8a46ec4f509d6)) (q (w 0x18cc24f48df853e 0x544074816891c3 0x424087801e91c7 0x127430584a291cb) (w 0x128e3b386ee893b 0x1bbe41185a71031 0x239e31086251171 0x89a474c6070cf9)))) (q (q (q (w 0x153a475c36506de 0x17f432448ed8a36 0x1dc439346498c96 0x23be32d86808c97) (w 0x23c632d83470d01 0x20f2479c381044d 0xbc247ac37306d6 0xdfc17a48f786fe)) (q (w 0x161c42348f98c6a 0xbd247dc7f5109e 0x23e441348fd8c76 0x193c34848ff90a6) (w 0x240e30e86449203 0x1a4a482c4f1093d 0x196c33f49078c9e 0x242e15688f89213))) (q (q (w 0x6b40da889b044d 0xd5c34a490d8336 0x192488c64f121f 0x1dc436a491383b6) (w 0x1b2636481028dab 0x89a48ac60d05a1 0xa7c1614917850e 0x96c12b82e09233)) (q (w 0x246e14a83a084af 0x2476310861d1045 0x1b3a48fc5a70d05 0x1d2c39646b38d66) (w 0x1b3e10984070dfa 0xbda490c62d0c89 0x18bc322492383ae 0x249e15882d0924b))))) (q (q (q (q (w 0xe62224c4490915 0x6b41664399852a 0x189419e86809253 0x24b61b9839e9257) (w 0x24be26283190d01 0x1bfe10986b70dfd 0xbd2498c6030941 0x75c17849338c6a)) (q (w 0x61a49bc36b126b 0x17e4298493986e6 0xd2431286809277 0x24fe32f8226927b) (w 0x2052365c76d0d95 0xab4168494181da 0x1b4635b86d09287 0x7a4a2c237044d))) (q (q (w 0x1a0a437c7e710de 0x252626d89478b5a 0x252e15a81510199 0x25360ec86390acd) (w 0xbc24a7c34905a1 0xddc113495183a2 0x25561b582f492a7 0x255e0cd819d0405)) (q (w 0xe424acc59d0d05 0x8f4113495b86ae 0x12721b2c36f06ca 0x3cc0a4495d89e2) (w 0x25862d385e892bf 0x258e305861905ed 0x14324b2c65d0985 0x18d417b496789aa)))) (q (q (q (w 0x1bf637e821292d3 0x24f2322c6290c89 0x5540c0496b89b2 0x25be22c85da92db) (w 0x115c25f84310831 0x19f225fc5150a2e 0xa541cf49718c0a 0x16bc14585f292e7)) (q (w 0x24e627b893892eb 0x23924bbc6070d01 0x239608987d510b6 0x67c3e0863b05ed) (w 0x18944a74979833a 0xd0c1d0497b855a 0x25fe1ab82e692fb 0xb824c0c64f0ced))) (q (q (w 0x39400f498386ae 0x3ac0a5498581d6 0x2626332861a930f 0x262e203864b0ec1) (w 0x17dc487498d8b86 0x196c34c498f9306 0x1be43b686aa9323 0xd1c11349938016)) (q (w 0xc8c33a4995866a 0x266614f82be932f 0xb4a4cdc3190ce9 0xeec23f499d855a) (w 0x55426984c2933f 0x268e0aa84c29343 0xb824d2c5b30a71 0xa7c17049a78bf2)))))) (q (q (q (q (q (w 0xcdc1a582269353 0x6041898382866f 0x1adc35a49ab830e 0x1ade15880cc8d6b) (w 0x19ca4d6c0cf0909 0x8fc11349af8b3a 0x230416982d106ea 0xacc30d49b1855a)) (q (w 0x14da4d9c4790cca 0x249a4dac47f0766 0xacc113492781d2 0x26e63278672936f) (w 0x186a4ddc3571351 0x188432149bd8cba 0x27063158642937f 0xe6a4e1c3230ced))) (q (q (w 0x187432149c586c6 0x27261dd8846938f 0xfa24e5c34f1351 0x140c22b89cd875a) (w 0xc641ce49cf80c6 0x113c2d8841893a3 0x274e1d685f10bd6 0x273c34c85ff0c85)) (q (w 0x15762ae855b0c56 0x273e2f8823d0bd1 0xfa24eac5e90b6e 0x198c113445788ae) (w 0xe7c19f88ea93af 0xcbc1cd49d98742 0x2776079813893b7 0x190a4efc3bb0909)))) (q (q (q (w 0xc8c34349e18c3e 0x27964ef883093c7 0x2a4efc0db13bd 0x14da355c6ad0d56) (w 0x9841ce46ad8c3e 0x10bc2db49e784ce 0x60a4f4c5eb0be2 0x11e44c449eb82a6)) (q (w 0x27b61dd88189313 0x4d24f7c59d0bd9 0xeec41849f181e6 0x27d6212867293e7) (w 0x6740ee89b705e9 0x27e615682ce93ef 0x1a4a4fdc1d5044d 0x36c48c49fd869e))) (q (q (w 0x264e4c9821293ff 0xb02500c1bb13f1 0xc8c06d8a038bee 0x1fd43f88a059386) (w 0x1be637c8212940f 0x101a504c5f50a59 0xcb411347298e52 0xd1419982269417)) (q (w 0x268a507c84d141b 0x5c2508c66109fa 0x8fc1684a13898a 0x285e06d82c2942b) (w 0x1dea50cc153062d 0x16d429c4a1b80de 0x287e1d98482943b 0x2a510c5f70d29))))) (q (q (q (q (w 0xe5a352c6a70d4a 0x3f424746a786d6 0x28961a788c09447 0x285a4ebc59b13ad) (w 0x11fa513c193032e 0x7643fa4a298766 0x28b60ec880a9457 0x4d2517c1550831)) (q (w 0x1a6a518c0f3019e 0x113c1f44a338cb6 0xb921f4c3ad0be2 0x181417a4a35853e) (w 0x28e606b813a946f 0x19da51dc0870161 0xb0251ec2c10bee 0x1dbc3694a3f8646))) (q (q (w 0x290604581708da7 0x1a8a521c2910161 0x28ac4134a4586f2 0x291e03d80b29457) (w 0xfda524c1c51375 0x33c2404a4b80ce 0x293e4e4847e949b 0x115e1d6849908ad)) (q (w 0x1d0a24cc0670285 0x2912325c4070c96 0x3cc2474a458cc6 0x294e134809e94a3) (w 0x191a52ac1510301 0xce45054a578c3e 0x29662ce86789417 0x89a523c297148d)))) (q (q (q (w 0x1922197c32f067e 0x288c44a4a5b895a 0x20f41e78649094e 0x156c52d855d0f6a) (w 0x28ba2aec55d145a 0x23740c3818308b6 0x10cc29c4a2d875a 0x113c2874a2f8a7a)) (q (w 0x19fc29a82ce94bb 0x248625389208a6b 0x19fc3098237059d 0x25c0594a5f847a) (w 0x18ac2be864294c3 0x29962ea822694c7 0x126a533c4ed0935 0x120a534c47909ce))) (q (q (w 0x22cc5054a6b8776 0x13dc34e4a6d867a 0x29c64e4848294df 0x23fa539c51b0aa1) (w 0x70416748ff81e6 0xbda53ac219055e 0x1b3a53bc06100c6 0x158253cc5bb0b7a)) (q (w 0x15c0a44a7b8a3e 0xe841b4832e94fb 0xcbc4e24a7f873e 0x29fc1478283044e) (w 0x204c40f88dc938b 0xe8414788ea91bb 0x27b42414a818736 0x2a1627885149507))))))) (q (q (q (q (q (q (w 0x1452543c11912f1 0x145a544c46b09da 0x1442545c47109ae 0x2a3e2738a8d89a2) (w 0x156e250855b05ed 0x2a460a48031028d 0x26163e288411309 0xb32549c57d0c91)) (q (w 0x9841cf4a9581da 0x1a0430982d0952f 0x11fc24184c5019e 0xda414782269533) (w 0x2a6e1cd83a106c6 0x124254ec1dd05e5 0x1364340449187aa 0x18d41b682f2953f))) (q (q (w 0xc401982cc9543 0x2a960a9816c9547 0x99c175805f03c5 0x2aa62d3867e954f) (w 0x123a555c67f1165 0x98c4a24aad87aa 0x2abe02c8564928b 0xb4416b82af1289)) (q (w 0x185c16942d78742 0x99434d4ab18c02 0x2ad61b3839f1567 0x2a55bc42f0a2d) (w 0x18c42b046b58d6a 0x2aee277849c9573 0x147c2bb86370ac9 0x2afe11e853e957b)))) (q (q (q (w 0xbca560c34f0735 0xbda54bc369152e 0x78417b4ac380ae 0x2b1e04b8186958b) (w 0xb4a4a9c37d12a5 0xbca564c627037a 0x99c17b4acb84d6 0x2302566c2ad1182)) (q (w 0x28541694acf8c72 0x238627788e0942b 0x61a568c3d51091 0xdec569c2f104d2) (w 0x2b5e13082f095ab 0x2d256cc9531181 0x146c2a94adb88ee 0x26c256fc3d515bb))) (q (q (w 0x18d456c49b1959a 0xdb431a88c095b3 0x2b8e1ea83f495c3 0xe7a572c9d70d35) (w 0x17c1794ae791d6 0x2a1e16c8a8695d3 0x89a575c26513ad 0x28ca576c3410662)) (q (w 0x157a577caed04ca 0x2b5c1cf4af18a3e 0xdac1784ad786d2 0x1a742e789d695e7) (w 0x44447c4af58d42 0x23cc57a4af7855a 0x23ce31885c7148a 0xce619c828f0741))))) (q (q (q (q (w 0x19f457cc60f0a7d 0x89c1bc869c95f7 0x165433f4afd93ae 0xe6c16882d70c26) (w 0x181c35042d7867a 0xeec44f469f8d3e 0xe412081c08d43 0x234e22f88d295ff)) (q (w 0x294a464c03b1191 0x6745534a5380b6 0x2bfe0cd8afe954f 0x199a0f2c19d03c9) (w 0x165c2ed46678b36 0xfae1d683ea8bb7 0xf321e5c3ab0795 0x6740f143cd8756))) (q (q (w 0x7a60ce81e883c7 0x16da0f3c19d03cd 0x66c0e045b78b2a 0x6fe0cd81be8383) (w 0x25ba0e1c19b0385 0x18844fc496f8b2e 0x2c0e31788c09603 0x26fa4cec6211339)) (q (w 0x66c4a24b058c5e 0x2c1e07688ca928b 0x168a2d2c58d0b49 0x6540e645a38b1a) (w 0x73e0ca81ce839b 0xf1a155c1970555 0xe9c1ef43c7874a 0x6a60c981a887bf)))) (q (q (q (w 0x17022e2c58f0b89 0x163c2e145c18b1e 0x14762c8851c8b87 0x23c20d5c1930355) (w 0x48449b48f18c4a 0x269631189a4926f 0x2872507c7c5141d 0x15bc56f4a1d8c46)) (q (w 0x2bee3118afa95bf 0x12fa52fc34714bd 0x18e44fb44bf8756 0x274e10d89d293ef) (w 0x29d247fc0fd11fd 0x13842244a758446 0x29e62c78a788893 0x150254cc6251531))) (q (q (w 0x1ac400545418326 0x1aa6354800a8d63 0x84a005c6af0015 0x1bdc10946af8dea) (w 0x84e37d82128deb 0xaaa37bc7070555 0x1c2415546fb8e0a 0xaae38582aa8e0b)) (q (w 0x101a383c725080d 0x1cac20347098e4e 0x1c9639684068e17 0x1472203c72f080d) (w 0x1d5428e47278ea2 0x1cb63a7851c8e57 0x196228ec7530a39 0x1dcc32c472f8eea)))))) (q (q (q (q (q (w 0x1ba63b786e88cb3 0x1c1a357c76f0d5d 0x1dc435f47078ede 0x1b863b886e08d7f) (w 0x1bd2354c7710d51 0x1dc437d46f58ee2 0x1c263b887088df7 0x1b02396c7710e59)) (q (w 0x1db437146c18eda 0x1bb63b686ec8dc7 0x1bda390c76d0e41 0x1db439346f78eda) (w 0x1d3e3b387648e4f 0x84a005c7670015 0x1d9c38542138ece 0x1b163a586c48e17))) (q (q (w 0x1c6a36dc74b0db5 0x1d2c39a471b8e96 0x1cfe3a5873e8e6b 0x1ac23a4c74b0e91) (w 0x1d2c39246b18e96 0x1c5e38c87168e4b 0x1b5a373c7190dcd 0x1c6437946d78e32)) (q (w 0x1b1e38c86c68de7 0xaaa36ec7190db9 0x21ac00f42ab8e32 0x1046208801e8e33) (w 0x7a1d7c3af003d 0x1f2400f43ab8756 0x1d46434801e8e97 0x7a1d1c3a3003d)))) (q (q (q (w 0xec400f43ad875a 0x102e205801e8763 0x7a20bc417003d 0x217c00f47538ff2) (w 0x1d9642b801e8eab 0x7a3b3c841003d 0x21dc00f476d90e6 0x1dc642d801e8edf)) (q (w 0x7a3b9c82b003d 0x1e8c00f477590c6 0x1f26409801e8f47 0x106200fc783003d) (w 0x1f3420c401d803a 0x4e00984188f07 0x1e0a00cc0190831 0x1f8c38c44198fc6))) (q (q (w 0x1d2e0c8874a8e33 0xe8a3a8c7e10ea1 0x6841d843a38f96 0x1cae0cc872a8763) (w 0x1cb228ec1990a39 0x664393472d8332 0x1d4e3dc87528e4f 0x1d923aac7d90ea9)) (q (w 0x1f143b347658fa2 0x1db63f5876c8ecf 0x1dc23b7c7ef0edd 0x1f043b947718faa) (w 0x1dd63ee87748ee7 0x1f223c1c7970f45 0x1de400f47a38f7a 0x1de63128a5e803f))))) (q (q (q (q (w 0x2bba3e4c9f705e1 0x167429f4395872a 0x24ec15f47cd8cf2 0xa8c15089928ff3) (w 0x285401981c09027 0x74437482b85a6 0x210645780130032 0x76442bc6390ac9)) (q (w 0x16a423885e890b7 0x80c11b81c290bf 0x21a614f82c090c7 0x206a435c9531265) (w 0x171c2f5487387aa 0xeec45048778afe 0x27de0d982d29267 0x2bbe3128a5f855a))) (q (q (w 0x20c2584c5731141 0x15cc43d4b0b8ae6 0x258c0eb83ae961b 0x2c46235850c961f) (w 0x15cc40c4b1389e6 0x2c5e2b9889e962b 0x80c17983771289 0x171c2bf88d5040a)) (q (w 0x23521bbc1d90c6a 0x1e8a58cc5c70afe 0x158258dc1150216 0x2c7e2e38b1d83b2) (w 0x1a7434f823915d5 0xe7a575c39f0736 0xdc6576839506e2 0xe6a1cac369073d)))) (q (q (q (w 0x16e4349437186e2 0x2c8e01e82ce9643 0x98c1138a75055e 0xb5c1d0839b0ef2) (w 0xb3457f817094eb 0x2c9e0d18530964b 0x1a0c340823d127d 0x24fe32d869c847b)) (q (w 0x29d619e862514e9 0xb4401e82430381 0x1a0c3408613059e 0xa3414082268487) (w 0xa3607a86aa8503 0x532594c0e90ec9 0x184425040bd817a 0x2cb61578a189657))) (q (q (w 0x197427d84791341 0x11ec08e80cc9343 0x47607481510562 0x3d4597c2a705c5) (w 0x2cce29285fa9663 0x24fa59ac0cf0905 0x24fa59bc6330a06 0x197c3404b398c66)) (q (w 0xcac109870e9677 0x1c3e00586c28657 0x1d9a59ec4dd0d29 0x2cfe0098019003a) (w 0xb825a0c0830169 0x643b74b438bee 0x12025a2c8b70026 0xdcc1ce4b47898a)))))))) (q (q (q (q (q (q (q (w 0x25404380ac9693 0xa3607c828c815b 0x16342c986751161 0xca638683289697) (w 0xbfc1b082130e29 0x1c362c9867286c3 0x19da38ac2a50bf5 0x94c3494b4d8ca6)) (q (w 0xe9423f4b4f84a2 0x1c1c3ac85a496a3 0x2d0c5a745a58b1a 0x1cc25a1c251049e) (w 0x1bdc37c4b538e0e 0xb9a5abc30516ab 0x1c325acc251049e 0x8b433c470d8b1a))) (q (q (w 0x2d761e0847e96b7 0x38a5afc31d1699 0x13c2a9470f8e1e 0x94c1278a7296c3) (w 0x2d9628d852e96c7 0x2d9e222844b0a9d 0x14b25b0c04d16c1 0xcf44fc4b698a36)) (q (w 0x109c2994b6b8c4a 0x184c3404b6d8846 0x1a525b8c2d516df 0x14b25b9c3530cae) (w 0x18945b84b75884e 0x2dde2e3869e96e3 0x19f25bcc51b16c1 0xd4c1c74b7b8b3a)))) (q (q (q (w 0x19ac29385fa96fb 0x2826504867496ff 0x14ca5c0c0410755 0x16bc0e04b838ce2) (w 0x7400c87548383 0x8bc5ad4b858026 0x2e1e312888496b7 0x29b619e87eb14d9)) (q (w 0x2e025c4c34f0d29 0x3cc24e4b818336 0x2e3609282fa9717 0x14ca59fc84d167d) (w 0x107423f4b8f8346 0x16342c8852c9723 0x2e5632b86929727 0x24225cbc5cd1321))) (q (q (w 0x2e6631283470b5e 0x23ba4fec5b913f9 0xa3c1ce4b9b8c4a 0x168a5cec37315ea) (w 0x170a5cfc7250eba 0xc944c94ba18ed6 0x2df618e8b7c9747 0x2e962e581dd0ac1)) (q (w 0x7400980190ee1 0xc644c04ba7911e 0x2eae32f86849753 0x2b925d6c36715e9) (w 0x2b96147828306ce 0x170a5d7c3bf07e9 0x19744204bb18ed2 0xa6614c839c9767))))) (q (q (q (q (w 0x19fa5dac9491081 0x9bc57e4bb78cbe 0x2ce65cc8b391322 0xfd25dcc5cb0acd) (w 0x183c2af4bbb8766 0xe0457a4bbd8d32 0x2f061a48b70977f 0x2d1645b801d1689)) (q (w 0x2ba5e1c12511f1 0xa0c113417b82f6 0x66c1674bc5851e 0x184c1694bc7833e) (w 0x2f2e1e784a49793 0x18542b24bcd81e6 0xcec1664bcf894a 0x2f4e19d8bc697a3))) (q (q (w 0xb425eac3190cf1 0x11ec1d74b239646 0x2f661568bc297af 0x275c11383790d35) (w 0x27525edc291050a 0x25c0584bdd8b9a 0xe0434d4bdf850a 0xdec54e4be18b9e)) (q (w 0x2f6e5ed85f0953b 0x19fc59181c1059d 0xf7a0e0c6070c1a 0x2d8c1c84be38e46) (w 0xedc2cf852c97cb 0x2fa65a8885497cf 0xfc25f5c5030d45 0x7a41004bed87a6)))) (q (q (q (w 0xd540e382e097df 0x2fce0e582e497e3 0x1bf437c86b1051a 0x110c21f854e97eb) (w 0x2fe614e85fa97ef 0xbe059802f0161 0xbca5fdc2790725 0x28c44604bfd83a2)) (q (w 0x3006328867697ff 0x6a2601c4f90935 0x15fc58f4c058466 0xf1406c8484963f) (w 0x30262dc8550980f 0x1a242af855d0ac1 0x11641f5455d8c52 0x18422b45598ab2))) (q (q (w 0x199e18a866688af 0x302e35787590b45 0x303600586cd0205 0x27a607c0ed05a1) (w 0x30460c1818104da 0xb5a609c41309d6 0x18bc48142d78c4a 0x169c33e4c15895a)) (q (w 0xdb431a8370982f 0x2bb45e2839486e3 0x200254dca9b0662 0x18e45624c1987aa) (w 0x18c42e38ae4958b 0x306e1dd83f495cb 0x241260ec05907d5 0x2aba60fc4a90226)))))) (q (q (q (q (q (w 0x15c2b44aaf80ae 0x308e00987529843 0x127a612c59d0a59 0x3ac0b84c278232) (w 0x258c2504c298116 0xd9433f4c2b8232 0xd964ec83430736 0x2ad619f8ab5065d)) (q (w 0x30b600e80191845 0x14f2617c5711001 0x234c3514c319562 0x9a431c81e69867) (w 0x30ce3098c32986b 0x30de2d581bb0a71 0x30e607280eb0ea5 0x190a61dc51f0a71))) (q (q (w 0x9bc5654c3d8b06 0x46c09087529597 0x31060748752987f 0xab43178ae91605) (w 0x310e02f81e695d3 0x311631585790c85 0x123407b80fb0d69 0x11242264c47880e)) (q (w 0x169c4748c3c8893 0xf541fb444d8c3e 0x1a7456589d69893 0x14c2625c9530d3e) (w 0x146c2b78c4d8776 0x314613081e6989f 0x2b22500c3451401 0x3c46204c5381e2)))) (q (q (q (w 0xc945ad83929883 0x13241e1848496b7 0x12021e1c7090d52 0x65c1704c558966) (w 0x1bc3c04c57832a 0xe9c231847707e6 0xe9c5114781874a 0x316e1a7890698b3)) (q (w 0x36c2414c5d8b72 0x2512630c3a518bf 0x318e1d0839b0626 0x204419d891b0fed) (w 0x193c2fd4c6598c2 0x261e03c898698cf 0x2152634c46307e5 0x16243fb4c6b8906))) (q (q (w 0x31be14f85fa98db 0x173c34f4c718752 0x1a7c138818698e7 0x31d623b851284e3) (w 0xb5263bc3a714a1 0x6d41664c79837a 0x18c42e3869898f7 0x29762768a5c98fb)) (q (w 0x2fa263fc3a7091d 0x13cc34f4c81898a 0x4c1d14c838b9a 0xfd2642c46b003a) (w 0x11540c34c8780ce 0x32261a1868288ab 0xfcc645c4630a25 0x3cc26e814300ce))))) (q (q (q (q (w 0xe9c42c848f0916 0x120c06784a9074a 0x24b2646c3a510aa 0x11c46424c8f852a) (w 0x318e63182cc990b 0x31aa648c4f70d3d 0x318442a4c6b819e 0x325637181aa9927)) (q (w 0x144a649cc931021 0x1e045f48c97898a 0x1e0662c885909e2 0x19f264cc65b12d5) (w 0x2f8264dc4c50b5a 0xd5c1c64c9d8cb6 0x32863148c9c993f 0x1452651c06f0275))) (q (q (w 0x12b40a34ca588da 0x2cf659e849e994f 0x50a482c4a71209 0x18ac3204ca980f6) (w 0x32b630f8c3c9957 0x2162642c8671909 0x32be079811318fe 0x1902636cc6d0c91)) (q (w 0x32aa658c62b0afa 0x18424f4cab8af2 0xf8c24e4cb38936 0x190265bc123196b) (w 0x14e2320c62d094e 0xf2c29e4cb98b4e 0x32f62c186489977 0x81265fc4dd0a19)))) (q (q (q (w 0x2cd40a24cc180ea 0x18946494cc3874a 0x33163118c169927 0x2af255bcab70d05) (w 0x2152663c3e703b6 0x43c0a14cc39986 0x178e2f1839c9993 0x20a2665c33b02d9)) (q (w 0x13dc28947818f02 0x32366408c8c9053 0x333606780f30931 0x189c667c1b505a5) (w 0x1e0464687a099a3 0x13ac00c8c848f03 0x145c288847108d6 0x1fda3c0c78110ce))) (q (q (w 0x13bc2864c858b0a 0x1e0664087808a1b 0x17ba5dbc5a7176d 0x45c65a4c8184c6) (w 0x32d628f853c991b 0xfd24b2c4e712c9 0x19c669c3a5074e 0x2aa63118aa899ab)) (q (w 0x335e27486610985 0x336622884530d3d 0xb8a66dc3a918cd 0x337e14f8cdd86ae) (w 0x13dc28a4ce181fa 0x339623c8cb299c7 0x191a673c4d10985 0xc8c15f46478b02))))))) (q (q (q (q (q (q (w 0x11d404480b499d3 0x33b61a4891e99d7 0x17aa677c1a30a75 0x1e41d14cf18ba2) (w 0x3b40b64cf380ea 0xe942b6852c99eb 0xacc4a24cf78752 0x80c10282f705e2)) (q (w 0x15c443087f703b2 0x330a67cc78110ce 0x1fda661c7810232 0xad417b4cfb99e6) (w 0x1fdc0ec8cf319fb 0x334c679c57110c2 0x19c3c081190c76 0x33ce679878099ff))) (q (q (w 0x295c4368cff1985 0x52252bc7810c76 0x295e52b885918ee 0x31ae1d28c6b028d) (w 0x295c635810b19f5 0x15ec3fb4a578f02 0x295e6428a5698d7 0x295a63bc34f0719)) (q (w 0x33c0a14c85895a 0x33ee03384831987 0x33e267fc3a519a6 0x32bc42a8cff19e6) (w 0x321443687810c72 0x18ec17d4c6b98d6 0x33ce2b88cfe990b 0x305e311865b182d)))) (q (q (q (w 0xbc267cc2590b89 0x33cc42a4cff9712 0x31ae6358861195e 0x295c63584ad10d9) (w 0x14b42628b7a94af 0x31ae15d85fa96f7 0xbd2636c4ad18d9 0x32bc67d4cf38c32)) (q (w 0xe9442a857319a6 0x295c42e8c6d10da 0x31b60ec82f694af 0x30aa657c1190291) (w 0x30ae31d805700b2 0xe3267dcc7705e1 0x24fa680c34f04ea 0x271a681c63506fe))) (q (q (w 0x13143424d058afa 0x342631382d29a0f 0x39c1694d0b855a 0x50a686c627036a) (w 0x13bc34c4d0f8222 0x2e5e2798b969a23 0x76443085710aa5 0x1e041d483a7038a)) (q (w 0x34562b8854e9a27 0x14e268bc05d030d 0x15fc1004d198b56 0x346e3c081d904ea) (w 0x2d5c1c7830116a9 0xb6400488650f8e 0x6d468540098f02 0x2044432c7f70f8f))))) (q (q (q (q (w 0x120c067878118c2 0x21541d28a570f42 0x2d5e1a482d496ab 0xab452b87a11926) (w 0x4cc1fa4c938f02 0x324c4388b7f0012 0x153c11981a304b2 0x15b456e8cf70a62)) (q (w 0xea41d38b5510ba 0x33c5f48c611022 0x295c3d083a50906 0x346c1c9400990aa) (w 0x334c3fb80670266 0x68c64988710ce2 0x20441d485310a5a 0x120c0678be918c2))) (q (q (w 0x215452b87a1074a 0x262b9800910c2 0x33c004886510b9 0x215463088110906) (w 0x295c3d08781074a 0xab406788ca8013 0x204431384830f02 0x1e841d2885518c2)) (q (w 0x2196004883f14ae 0x232e1d483a50a61 0x68c14a8cd503f9 0x1fdc2b98d131196) (w 0x2441f886510ba 0x10242358bdc8013 0x4c00e876490cb 0x2cb2465c8810032)))) (q (q (q (w 0xf9c5eb4b2d86f2 0x2d5631b849d093e 0x244e1f380951225 0xb941a880b91325) (w 0xb3a4c9c2e117e2 0x245a5ebc1b5055e 0x9fc2f5491784fa 0x2f7634183370b96)) (q (w 0x2fa60ea827f0409 0x157a649c63905e5 0x18dc4e64cd58c62 0x101a67bc5610ac6) (w 0x159a689c4270966 0x1b3a68dc5c70c62 0x6fa68ec35b06ba 0x9640e641bf8082))) (q (q (w 0x216a68fc54f0aa6 0xcdc5d54d218a3e 0x37435a4bab844e 0x743c14d2381aa) (w 0x34963d780130032 0x2596267847912c9 0x349e308860b14dd 0x91c694c30f044d)) (q (w 0xbc2695c6810cfa 0xc40fe4d2d8222 0x204c1604d2f807a 0x18cc23c8c029027) (w 0x34c619386769807 0x27c1f0845d0949 0xa8c0168c0c9a67 0x11f416082c5053e)))))) (q (q (q (q (q (w 0x464254849c981b 0x34862bd8d209a6b 0x109c5bf82331815 0x1be2605c6770cea) (w 0x8cc33c4c95992a 0x2a5a69bc327057e 0xe6c1978ab50c26 0x123a54bc63506da)) (q (w 0x2ad608082e500a2 0x65431489830fd9 0x65c6744d39832e 0x3943a54d3b8326) (w 0x1eea69ec1471522 0x6541724d3b9a76 0x35063df8d3f832e 0x1d2a6a1c0ef1591))) (q (q (w 0x3c43a54d458242 0x296652c853a9a8f 0x1eda6a4c3d50aa5 0x6445064d4b8b12) (w 0x6640ca8d489a9b 0x354625686449a9f 0x26026a9c1190941 0x16143db4d55898a)) (q (w 0x355c62687d69aaf 0x355e2b581990326 0x1f3a491c1271245 0x64c6264d599aae) (w 0x49417b4d5b8332 0x2a7631c8a9c9abb 0x3326afca0d0599 0x3bc3a54d618c06)))) (q (q (q (w 0x3a46a34d6381ce 0x359615682f703ae 0x35140d980310405 0x30c6ac82eb0063) (w 0xbcc02f8d469acf 0xab46b280c31ace 0x30c17780309a8f 0x3532018cd471ab2)) (q (w 0x17f416782ef8fbe 0x7fa6a6c2ad1a8e 0x35340e882f104c6 0xbc26a6c0311ab2) (w 0x1d2a6acc1d106f6 0xbc418b81d7018a 0x6b46ac822706ea 0xc46a6803d0592))) (q (q (w 0x1f7c0c88d470c0e 0x319c3f44031855a 0xf60cc81970c4a 0xdec178811b1a89) (w 0xb4c0d982ef03a2 0xc4156803d05a2 0x1d2c0d98d5e807b 0xbcc08d812103a2)) (q (w 0x1fb431a88f906fe 0xab43ef8191007a 0x137424640318062 0x29ea177c6a3007b) (w 0xc43db4a7b83ba 0x341e683847e8063 0x35160cb81951305 0x1f6c0da85a71875))))) (q (q (q (q (w 0x18942b985710fae 0xd3c59b4d478ad6 0x6544c18c570fda 0x358c0a34d4d832e) (w 0x257e079895f00ea 0x1edc4af80311a81 0x1f6c3188a6e92bf 0x19346a7834f0fda)) (q (w 0x6542fd8c571306 0x246a6a0c199032e 0x35043e18d5f867a 0xc43df87b71a8e) (w 0x12a43e984ad0fca 0x3f43e9495f92be 0x65c0ca8d4d05ca 0xc43df895f0f2a))) (q (q (w 0x1efc5608c5692bf 0x257c3e1833d0062 0x34e669c864292bf 0x28ca6a0c1bb1439) (w 0x315a519c5c70c62 0x1cc4894d47869e 0x34fe07e8d3e9227 0x190a6a6c42507e1)) (q (w 0x10cc1e54d638b12 0x1a8c30884a49acb 0x18a463387ec9acf 0x1fa40cc81970c86) (w 0x257e6a5862112be 0x17ea633c6290c85 0x1f6a6a5c199032e 0x1edc6a7c5811a9e)))) (q (q (q (w 0x34fc3ca4d698ad6 0x35ae2d186749a7f 0x50c03c80750e95 0x13dc0c187b702a2) (w 0x315c3f680f3069e 0x65c0ca8d4505ca 0x34fc07680310f7e 0x155a3a5c0310f7e)) (q (w 0x29bc2dc86111796 0x18cc0cc81950d3e 0x2ddc3ed45578a06 0x1d2c3e985030aae) (w 0xb940798c57069e 0x35143f68197032a 0x2d522abc0310f7e 0x89a3a5c1131522))) (q (q (w 0x16ac5e5ca0b17ae 0x6d40ff853903aa 0x1edc14a86270a3e 0x6442b585730fae) (w 0x1f0c4af87e50fbe 0x7545e54c578aae 0x64414a85ab03fe 0x14e42ab87c30fbe)) (q (w 0x15ec28f8627036a 0xe5c3e14bcb8f6e 0x356c3e74d3f8aae 0x315c5e587d71a8b) (w 0x2ee60ea8bb89797 0x315e2b1844f19ed 0x35b6313832d17ad 0x155c3e1833b1a7d))))))))) (q (q (q (q (q (q (q (q (w 0x245c01887bf1a8e 0x6442ab87c31ada 0x3512018c7b70fbe 0x1f6c01887d70ada) (w 0xc64af87e51796 0x27322abc98b0b89 0x50a3edc56108b2 0x1eda4afc11500ea)) (q (w 0xc469d4bcb852a 0x34fe3ed885a9a77 0x2d226a2c5c70ab9 0x1f0c18c87ed1796) (w 0x352c69d82bf0c9e 0xc43dd8193032e 0x2f2e6b486428fdb 0x356a69dc4c51451))) (q (q (w 0x136466287d70ae6 0x17ec32687ed0fd2 0x6663f28199032e 0x1eec0c981970585) (w 0x36c24041938062 0x1f963178bca8faf 0x355c321860706c9 0x66430e87df0322)) (q (w 0x353a0c8c7ed0fd2 0x18743db8d390ad6 0x1f0c3f687e90332 0x1f943df41918322) (w 0x1fa40cc861d0322 0x114428b41918fda 0xd9632a85fa8333 0x29ea228c37b030d)))) (q (q (q (w 0x6443e747b78c72 0x190c300855c8323 0x35122aec57d0b8e 0x129c32447c38afa) (w 0xa6e11c829a8fbf 0x1f3a3f2c0410795 0xc601887bb144e 0x11c42f947bb8f2a)) (q (w 0x135455b47cf8b5a 0x1fb61a189488fd3 0x1e52513c3190741 0x6443e980310952) (w 0x5246158d3c8063 0x6443e981190062 0x51c3dd41918f76 0x65c0ca82e501e6))) (q (q (w 0x33c0c887bf0062 0x295c3d040318326 0x64e1d4851c8323 0x1caa0cac3a90e4d) (w 0xea439641978752 0x1c9e62c81908a3b 0x1572395cc610321 0x15b456e455d8c62)) (q (w 0x1e562b68a728e5b 0x2c7a3d0c56d16f1 0x189c50047bb8c62 0x1f4e31689048f7f) (w 0x248a482c623176d 0x48c48949238c76 0x28062bf8be89227 0x344a52bc33b19e9))))) (q (q (q (q (w 0x189c5eb4a7b8b1a 0x24562fe8914956f 0x2d9256ec57f1771 0x13245ae4b1f8ada) (w 0x2d96632819096bb 0x702432c41510c9 0x189412141c18bfa 0x2de631b8d328487)) (q (w 0x312a2adc6390ab5 0x15fc5ee4bb78c6a 0x158c30485669773 0x159e3148cac8ac7) (w 0x2e425e5c2b11a19 0x18cc59c4b91883e 0x2f5e26c8cec9673 0x120a5eec125104d))) (q (q (w 0x8cc2d2865518d6 0x14b429883f10842 0x1a625f4c56d0a36 0x17f42e98c4b89e6) (w 0x65c2fd4c598bfe 0x3fc16d86b518c3 0x123446283d707aa 0xc416c87810916)) (q (w 0x319623f83bb077a 0x190a676c1a70585 0x3f42464cf58c5e 0x1974269893c9a1b) (w 0x34ce2c489c69a27 0x288a69cc4330d05 0x10c43f24d3d87aa 0x113429b85391a8b)))) (q (q (q (w 0x3dc247444d8b4e 0x162467a4d4787aa 0x353e25785109a97 0x355e17f830105c1) (w 0x94c12889a70aa1 0x356e1ea854e934f 0x3f409b4d698a36 0x2e1644d8b849adb)) (q (w 0x35be32d86350c35 0x35c62d783470d05 0x22f26b9c0470399 0x208c3d9883b15ee) (w 0x35de07b848c9aeb 0x35e603a81d70405 0x45e08b810d0edd 0x35ee384874309c9))) (q (q (w 0x12926bec875116a 0xb926bfc63308f2 0x11fa6c0c0ff054e 0x2e8a6c1c4c913ea) (w 0x120423f86770056 0x1af406f4ba38062 0xfda6c2c0310d4a 0xf442458d878882)) (q (w 0x43407381469b13 0x36360e981fc9b17 0x18c42b4859714c9 0x6660cc851094cb) (w 0x3f407f81011b09 0x364626c86849b1f 0x364e31984ef0949 0x365623884d70a25)))))) (q (q (q (q (q (w 0x19da6cbc37314dd 0x6245fd4d99864a 0x9b41228d2897f7 0x60c0c0816b02da) (w 0xb84026810484db 0x18c24e410585c6 0x16424e4d2980be 0x137c3484d9b80aa)) (q (w 0x236c3494d9d8caa 0x36865a3850e9b3f 0xc426f84e10d9d 0x36962b983f09b47) (w 0x369e239846d0025 0x29e26d4c5b50cf9 0xc43524a798062 0x2e018800a8d4b))) (q (q (w 0x1ad2354c0310d51 0xc435546b58062 0x1ac601886b08d57 0x1bfa37ec0310df9) (w 0xc437c46ff8062 0x1abe01886ae8df3 0x84a37ac0310de9 0xc436742138062)) (q (w 0xcae018832a8d9f 0xd82387c0310e1d 0xc414643618062 0x2fd60188bf4851b) (w 0x311a1e1c0310785 0xc44c94c478062 0x34760188d1c9327 0x204a606c0311819)))) (q (q (q (w 0xc460548138062 0x348e0188d229817 0x812018c0311929 0x1e9264ac07503ae) (w 0x21ba6d5c8790956 0x73a6d6c0e501d6 0x1bf26d7c6b10de2 0x1b7c0d54db18d62)) (q (w 0x7642bd85609b67 0x1ec0fe4db58a3e 0xbdc0e882269b6f 0x36e630386130cbe) (w 0x36ee37c86ed0399 0x240a6dec61d1a95 0x146c6264dbf894e 0x18a431588aa9b83))) (q (q (w 0x371635a84069b87 0x134e26d84d31a49 0xc8c1a98c0b057d 0x26a2605c5f50bf2) (w 0x127a6e3c1c706ba 0x372623d863b023e 0x7fa69cc4311a71 0x25c26e5c2050066)) (q (w 0x12a428b49718c26 0x92412381709b9b 0x27ee0ce89fa9b9f 0x1ce42654dd18ac6) (w 0x12de25b8dd38e0e 0x2d565aa83eb0939 0xafc16080290a81 0x120c15e85329bab))))) (q (q (q (q (w 0x155215ec3bb0ae6 0x6541eb81c90b7a 0x1b3c20387291a46 0x37661e8848a9baf) (w 0x348c0cb4ddb89c2 0x1b226eec3d507ae 0x69415f46c98d52 0x378605c8d849bbf)) (q (w 0x26da6f1c2530b85 0xbc417a89b783a2 0x26dc4354de58c5e 0xed46e2486b85e2) (w 0x31b631c8c6c936f 0xa7c6f3c0fd05c5 0x37ae0ec85689bd3 0x14e26f6c2951009))) (q (q (w 0x165420785370fca 0x18e46da4def8b32 0x37ce02c89cc9be3 0x2c726fac53b1135) (w 0x15dc2b04b1d8c72 0xa746f388369bef 0x157a6f3c2cf13f2 0x15a26fcc56100c6)) (q (w 0x16642cb81e114ee 0x37f60f888049bf7 0xfc26ffc0ed0285 0x9640e74e019916) (w 0x166c312867e9c07 0x36c09b4e058b2a 0x38262cb8c909c0f 0x310e1798c4305e9)))) (q (q (q (w 0x382e2fe860d160d 0x158a706c6310d35 0x1bfc5d04e0f879e 0x14e40df85369c23) (w 0x385606788689c27 0x1c6270bc0eb0285 0x29f270cc0e701de 0x1744d54a7d80be)) (q (w 0xeec6fa4e1b80c2 0x37d60d185950766 0x107c25984411b89 0x122c24783f10172) (w 0x162c1dd848308fe 0x15fc4024e1d90ce 0x388614b878c9c3f 0x88444d890d0a71))) (q (q (w 0x388e2cc8595044a 0x2c762cc85971639 0x1c62712ca2105c1 0xc6416680f101d2) (w 0x18c4351834f071a 0x213413a85970b36 0x20140f581db1bda 0x31407883ac9c4f)) (q (w 0xb3c2fe81830abe 0xc6414e80f3059a 0xd5c64f898305ce 0x7ac71388b70706) (w 0x1f8c2cb81c503b6 0x9d42cc82250442 0x37b442682d9100a 0x18c470d8cf69c4f))))))) (q (q (q (q (q (q (w 0x165c71385610ac6 0xb642cc84150442 0x17f46c84e279bda 0xc8c0e288b30ac2) (w 0x166c1c689a90632 0x9d42cc85950b2e 0x1a8a714cded109a 0xd3c1ab88b70c62)) (q (w 0x207a715c5970b36 0x21347158e271c52 0x389e402857f1bda 0x207c555c3231555) (w 0x127e4b1849e9c53 0x38b67138125106d 0x29aa717c3191555 0x22043d78e3181b6))) (q (q (w 0x127c15684a9103e 0x226c0ec8e2d18da 0x20dc2cb86391b6a 0xe3224fc8051c4e) (w 0xab41a7881f1c5e 0x37ec6dac2f10c0a 0x15a424f89cd00c2 0x389c41b863903b2)) (q (w 0x165420a85970b36 0x37b442682750b32 0x122c447449f900a 0xf3c24f84dd07ce) (w 0x389e281849e9bf7 0x389c4c7c98f116d 0x127c26e8ded109a 0x165c2cc8561038a)))) (q (q (q (w 0x156a713ce1f0c6e 0x20dc0ec8b1d1b6a 0x273424984971c4e 0x10542cd84571bf6) (w 0x37b442682750b2a 0x37aa249c49f100a 0x125e2cc85970c72 0x156e2cb8e1f0ac5)) (q (w 0x7140f88cd5131d 0x165c24b88370ab6 0x20146f6884d0b32 0x124e249849f09ba) (w 0x303c4598323103d 0x127e0c487af1b22 0xe4418c82970f1a 0x16542cd8357193e))) (q (q (w 0x17f46f6884d04ea 0x166c24f455b8c1a 0xc6430685fd0b2a 0x37b442682750722) (w 0x213413a8e21071a 0x624710449f9bda 0x34b458ec7af131f 0xe4c1a78ded109a)) (q (w 0x36d66f6884d04ea 0xc642ca859b1555 0xb4451882f09557 0xc641c38aab103e) (w 0xd3c69687af1b6a 0x21342ad8837093e 0x127e30685fd1bda 0x2292518c319181d))))) (q (q (q (q (w 0x18cc4478493155a 0x2b7a6dac49f116e 0x18cc4478db505be 0x127c45b8635106e) (w 0x124c45285fd1c46 0xe345188b1c9b6b 0x183413a8db50722 0x2c766f6884d0bfa)) (q (w 0x17ec1ed84b909c9 0x1d0c28d848f091a 0x264a6dac58b0dea 0x69c6da810105be) (w 0xafc1608351034a 0x9d4433858b071a 0x124c452829f17e2 0x1aaa4c9cded109a))) (q (q (w 0x120423f802b01aa 0x1a142628ab51b6b 0xc6c37c88b31102 0x264c18c83210646) (w 0x219c2ca858b0b36 0x124c452829f17e2 0x22024c9cded109a 0xc6419188b31a0e)) (q (w 0x14dc0d183b3057e 0xa7c4c9889b0a72 0x223c41b8b1d103e 0x127c45b86330c6a) (w 0x16642ca859b0bfa 0x1a1224fcded109a 0x220431185371a76 0x166c18c83231166)))) (q (q (q (w 0x22da4c9c5990b2a 0x2faa58ec35717d6 0xbea5f5c5970b36 0x220430280db13e2) (w 0x20dc1a783871556 0x263c1c949f186ae 0x20dc69687af13e2 0x37b4426827506ae)) (q (w 0x13dc35149f1869e 0x27c469dc8b71a0f 0x27c62cb859b069e 0x22cc6f5c4d90d05) (w 0xe346fdc3190646 0x213413a859513e2 0x34b43d749f19bda 0x388624f89f09c3f))) (q (q (w 0x341a713c1b30e31 0x31dc24f85970b36 0x31de6f6884d04ea 0x34066f68d011099) (w 0x327c41b82ad05e5 0x9d463b88b71a02 0x207c24f8ded109a 0x189c7114c779c42)) (q (w 0x48438c4d019136 0x388e17b88c30236 0x243c48385bd1b45 0x193c711883706ae) (w 0x37b442688670b16 0xb9a716c493114a 0x1392717c72d0912 0x123c5d183db098e)))))) (q (q (q (q (q (w 0x162c2fd82a705ba 0x71c6f6884d10ce 0x38ce24988a50396 0x11fc29783c50351) (w 0x1d0c719866d0cde 0x71c37c86f50dc6 0x15b428d858b1c5e 0xc741928493114a)) (q (w 0x229445f8ded109a 0xd3c683466d8926 0x22dc2cb859b0cda 0x2d747168e23106e) (w 0x22cc4408325063a 0x37b442686050c4a 0x2ab2336c319103e 0x38b617b8e2381e6))) (q (q (w 0x223c24988a5055a 0x38ce69e87ae9c5f 0x38d624988a51462 0x34ea71bc0290351) (w 0x165c2cd834f06ae 0x50c16382029a77 0xb8c07980fd0f5e 0x38bc41b8e35053a)) (q (w 0x223c6808c770cda 0xb1e24f8e21103e 0x33c03a8d6d0f5d 0x7d455182cd0e32) (w 0x34ec1634e3980ce 0x20dc71a82b11c72 0x31dc18c866d1c5e 0x127c6f6884d111e)))) (q (q (q (w 0xb1e710881f1a02 0x165c2cd834f1639 0x8c411a852e963b 0x3b4089814298ef) (w 0xa5c3c681890f5e 0x213413a8b1d0722 0x80a69dc81f1bda 0x47c15689231c4e)) (q (w 0x34ec41b82ad05ee 0xb1c710881f093e 0x38be1568d5c9c4f 0x1ebc03981890f19) (w 0xb3407480ed0e32 0xe341c883191546 0x7d47178837163a 0x388440f82c71c4e))) (q (q (w 0x37b44268275093e 0x1d46c5871883eb 0x166c3198d10858f 0x18a44e3449f8b2e) (w 0x34460bc816c963b 0x18bc67a86051c59 0x229444781f5115e 0x288c41b4e218926)) (q (w 0x1ebc44783d51c42 0x7d445784ad094e 0xbc2710c493114a 0x38843244e27824a) (w 0x327a0fac1f5115e 0x44417b4e218646 0x388671088b29c5b 0x38be03c81b30405))))) (q (q (q (q (w 0xbca71ac0ed05a5 0x4042474e398c0a 0x7d44024e3b87ba 0x1944263867283eb) (w 0x38fe52881429c7b 0x7d2720c4d90cf9 0xdfc5374e438b0a 0x165c1a78c909c8b)) (q (w 0x390e72188049c8f 0x1ebc6f385fd0cd9 0xc8c40f82cd01da 0x391c13a838d0632) (w 0x20140fb8ded109a 0x226c24f888f03ea 0x27c440f4de79c86 0xc6433f8e050bfa))) (q (q (w 0x9d42ca859b071a 0x20146f6884d1c8e 0x22926f3cde71166 0x1a6426e8493117e) (w 0x223c6f388af0c52 0x379e2cb859b093e 0x7d4702c5891009 0xd5c71388369c87)) (q (w 0x258c2524e27869e 0x44c24e4e49824a 0x207c6c88e209c97 0x186464f8319059e) (w 0x16542cd84a50c06 0x37b442688b704ea 0x7de0fa81f71bce 0x10541108e1b07d5)))) (q (q (q (w 0x37b46f382d90926 0x156c45b41f783ee 0x7de27881f71bce 0x38862fe860d059d) (w 0xe420fbc1f71009 0x1ebc4c7c805131e 0x9d40fb81131c9b 0x21346f388b706ae)) (q (w 0xa5c40241f79bda 0x30740a24e4f8f1a 0xab47144c1d8942 0x21342ca859b0c0a) (w 0xe346ae83191bda 0x37b442682751c4e 0x20dc31d8de7116e 0x28c41c641f783ee))) (q (q (w 0x35766f6884d04ea 0x3932713c1891c9d 0xbdc1a785fd1aba 0x37b4426827505e2) (w 0x223c24988a51c46 0x389c1c94e2983ee 0x207c13a85fd1556 0x389e3d78ded109a)) (q (w 0x389c179834f131d 0x213471482750f5e 0x389e716898f9bda 0x389c2fe8aab19f5) (w 0x207c13a898f0222 0x263e6f6884d1c52 0x1ebc6ae866d193d 0xf544f88a23103e)))))))) (q (q (q (q (q (q (q (w 0x7d413a85851136 0x18f444788af114a 0xd5c24981f71c86 0x379c45b898f106e) (w 0x18f64028ded109a 0x20dc0c4834f1c3d 0x9d464f8393071a 0x379c45b8ded109a)) (q (w 0x19b640282970f1a 0x2f9c41b8da31221 0x207c45982ad063a 0xc645558c770cfe) (w 0x146c6b485bd0cda 0x162c2cd85851136 0x124c45288670b2a 0x18f430281f7111e))) (q (q (w 0x21340fa856b100a 0x7d66f388b71bda 0x7de02b81ef03cd 0x18f669482eb03d1) (w 0x16540f881eb0a71 0x34ea336c1f50b32 0x20dc0f289bb0ab6 0x124c0fa81f7038a)) (q (w 0x7966f6884d0442 0xfaa2adc6ff0ed5 0x7ac29d498f80c6 0xf2c40289f183e2) (w 0x7d42ca840f001a 0x193c509867699f7 0xf2c01f88b30646 0x2324311881f069a)))) (q (q (q (w 0xa5c3368d0113e2 0x226c67d81e703e2 0x103c11282210436 0x213424981f50b2a) (w 0x277424e48c99bda 0x2134278818900de 0x32bc3d749dd9bda 0x7dc14b878d13ba)) (q (w 0x2014110849303ea 0x232456f888f03ca 0x124c4528415131e 0x1eba0f2c1f5038a) (w 0xd3c06d82f50222 0x20dc191838d0906 0x188c1d989bb1166 0x27c440f85fd0c0a))) (q (q (w 0x165444d8d010cda 0x213444081c504ea 0x19b60fa81f11bda 0x9d42ca8dfb0725) (w 0x223a464cded109a 0x2ffa4eec4a907aa 0x207c16688371c42 0x232418c834f06ae)) (q (w 0x7ac13a83930722 0x1cb44ee87af0312 0x19b414b878d03ca 0x37b442681f5038a) (w 0x7964028493114a 0x9d44c98e470719 0x79445b8ded109a 0x207c0fa880503e2))))) (q (q (q (q (w 0x7d440281f11a02 0x34d40f4466d9136 0xf5444784ef1a52 0x19b439683cf13ba) (w 0x22940fa81c50442 0x19b60f288b70926 0x22dc31f849f095d 0x2aea464c66d03ca)) (q (w 0x18cc2778beb0c7a 0x1cb44c783d5111e 0x7d40e284150442 0x79445b8493114a) (w 0x37d424141e59192 0x22cc06d8323058a 0x37bc3138623103e 0x213433687af1102))) (q (q (w 0x37f40f2889b1bda 0x68c15f41e583ea 0x31c07887188c7b 0x18bc156899d0c36) (w 0x1664110859b03d2 0x22bc31081eb0926 0x38ca336c1f503ca 0x2484324888f095a)) (q (w 0x22bc3108493114a 0x75c41b81f103ca 0x2292336c1f50cda 0x7d40e2849315be) (w 0x794457861f1136 0x18a464f88b68927 0x33d43218aab106e 0x37b442682750926)))) (q (q (q (w 0x794457866d103e 0x223a249c1f503e2 0x22bc3248493094e 0x20140fa81f103ca) (w 0x7c6327867483cb 0x16542cb81e50bd5 0x347c35886f083eb 0x19b65f88bf48927)) (q (w 0x7d2464c1a30589 0xeec29649939c0a 0x16542cd8e4093e3 0x2aae02e83ea9427) (w 0x2fd255dc34f1bd1 0xe7a5f5c0d701a2 0xeec4404bff86d6 0x118c1fc85851136))) (q (q (w 0x17bc23b878d00de 0x165c0f285eb0ad6 0x1e363d788050b2a 0x14b23d7c0f50269) (w 0xafa67dc531180a 0x1b940d44d018542 0x34ee263847e9a53 0x137c2454d5d8776)) (q (w 0x1abc3ac4de787aa 0x2d4e5a984689bdb 0x1e8424480fd1a3d 0x34c09b4def8a36) (w 0xf743964df581ee 0x1ac35487029bf7 0x2e526fec27b00da 0xd246c84e0586a6)))))) (q (q (q (q (q (w 0x36462ca859b0c4a 0x341a70fc4c90ce5 0x12cc3394d0786fe 0x4b42404e278ca2) (w 0x3ec35a4e29891a 0xc7c33a4e2d81ee 0x14ac15f4e338ca6 0x165c2cd8d069c83)) (q (w 0x1844e64d078c6a 0x76424b82f11c87 0x341c45b4e47882a 0x1c2c39e84cc9a0f) (w 0x2292726c4e10e7b 0xc1c0a74497892e 0x393e37a86ea860f 0x3946220844507e1))) (q (q (w 0x1bf2727ce4f039d 0x22ca729c35906a6 0x1a3c2454d919b22 0x71445283d50aaa) (w 0xd3c46082f10c72 0x79c02b8dfe9cab 0x226a72bc78d0442 0x75c3968e190f8e)) (q (w 0x1e344c988af038a 0x347c3d0848e9c33 0x19d428d8a7b0de6 0x38d4518890d1302) (w 0xf5470c82f70bfa 0x8844028c6d114a 0xab416c8867044a 0x395446284e10c9e)))) (q (q (q (w 0x22bc6c8878d0222 0xb1c72b4a319326 0x13c43a581491522 0x12a431d811905ee) (w 0x1f8c1568a31111e 0x1d404f42c78f1a 0x10541108ca90286 0x1e344d580ed0f1a)) (q (w 0x6cc0fe4a318442 0xb9c38c81c500f2 0x28c40798109021e 0x1a243c681e5100a) (w 0x20dc48884dd06ae 0xb1e6c8884d058e 0x28c61b581e5073d 0x7941a7833b072d))) (q (q (w 0x273470585689c6b 0x1054110859703c6 0x3082110c78d0b32 0x3b4705814300b2) (w 0x30863c685990b2e 0x157a72ac0ed0f19 0x8844e6856903e6 0x10542cb8c211c16)) (q (w 0x39540a184870b32 0xef435a42218f1a 0x2ab41fa810101fe 0x101c11088a507aa) (w 0x50c03388811b06 0x20dc3c688670b16 0x168436742219caa 0xe8418c867517ce))))) (q (q (q (q (w 0xa9412c8ac91136 0xb9c38c829d0bf2 0x3cc084810f05c6 0x112c26f8e550442) (w 0x162c71a88c50d26 0x1e3432781e510ce 0x36441638a31106e 0x2a446cd87188443)) (q (w 0x44c163c78d0292 0x223c2548d8b09e2 0x2fa2110c78d0442 0xeec6ad8adf0a9a) (w 0x226c452851b1bb6 0x20142c288810afe 0x219c2ca85970bd6 0x22bc110881f03ca))) (q (q (w 0x31c60f48af9326 0x2a440a38c2b0e32 0x46431d84a90292 0x38525f4c78d1327) (w 0x17f43018c1d0632 0x1364509857f0d06 0xb8c07985eb100a 0x2fa441b829f06ae)) (q (w 0x22cc457888f0952 0x7942ca84150b2e 0x88440f884d0f1a 0x22940e28d48915f) (w 0xd646058e471a5a 0x121c3c6858b069e 0x2a40518c4897d3 0xe3412985c30316)))) (q (q (q (w 0x1da45f48693071e 0x376c20387250dba 0x219c2c58881098e 0x19d44c084270256) (w 0x207c191878d0c9e 0x201442688af0442 0x28c4c9888e8147 0x348c6e940a38f1a)) (q (w 0x112c2598a7b009a 0x244443482e30d26 0x20dc14f83571376 0x19d44c084270146) (w 0x2134457864f0646 0x88440f88670b16 0x2a622384068147 0x1654457c4d91911))) (q (q (w 0x376c55a8dc49327 0x162c44084c701aa 0x109c014829f10ce 0x19dc4348675057e) (w 0x264c459829f0c9e 0x28c441b8221103e 0x1a4c12c8da297d3 0xe5c1a788c51352)) (q (w 0xc9c18f88811b06 0x219c2c58be90632 0x264c459864f03ca 0x28c441b8221103e) (w 0x162e089878c8443 0x162c0a380e5058d 0x88444784a909e2 0x125a051c78d0146))))))) (q (q (q (q (q (q (w 0x8863c683cf13ba 0x8846368e191149 0x18d415682f7100a 0x22941758a648443) (w 0x45455682ef139a 0x86c31a822101e6 0x8943f185970b36 0x121c45b8599082a)) (q (w 0x118c2f742218f1a 0x2f2c44d83bb07f2 0x19c03a80790e32 0x1e340f285950b2e) (w 0xbae0e282e6858f 0x229426e8e2b14ca 0x3cc1e789dd091a 0x201416381431c7e))) (q (q (w 0x220411088371caa 0x166411287e30436 0x88642688b70f1a 0x20140a582c71101) (w 0x28c3c682211caa 0x28c45b81e5125a 0x26442fe8a128443 0x1a62163c59709ee)) (q (w 0xbbe27b85970b36 0xf2c262803b02e1 0x226c6ea853f1a6e 0x18c445289dd1c3a) (w 0x3740d182ef0bfa 0x2ad415f80cf01aa 0x341c41b829f10d2 0xb1c459834d0646)))) (q (q (q (w 0x103c112821b109a 0x22dc43385990b2a 0x2204110881f0146 0xdcc704421b8f1a) (w 0x86e05188b70436 0x1614262899f1135 0x16542cb85eb0a22 0x86c27b880503ca)) (q (w 0x79644080a3116e 0x22dc0f2849f111d 0x8ac15f40a38146 0x28c2b581f483cb) (w 0x7d62fa85508147 0x154210dc0791c2d 0x1b32110c25504ba 0x26a2082c1050016))) (q (q (w 0x1aaa112c34f038a 0x13c6f042c781ba 0x19941ba831685df 0x2834113801d02a2) (w 0x25404b80990ea6 0x103e05187b9055a 0x123a20ac4f71a05 0x40435a4497888a)) (q (w 0xf74247449f81fe 0x11fa2c5ce2d0d6a 0x9a40f345958966 0x25a41bf818700b6) (w 0x16661a48a9e8b2f 0x11fa185c30b0979 0x2f0225ec3c116ea 0x12d42fd459b89b2))))) (q (q (q (q (w 0x165e27b85968e33 0x122c3c6c4471201 0x13d461647e389c2 0xd246898d4f1292) (w 0x100426648058146 0x20de27b8c74903f 0x1ca437c84c716bd 0x219e2638c00909b)) (q (w 0x82c106884d1011 0xd2426c8b248417 0x22066ae8406909b 0x200c3fb848b07a2) (w 0x200c3fb8880911f 0x2d7444784891b0e 0x4bc716884d1012 0x3643fb80cf0a42))) (q (q (w 0x1ad4440488f94d6 0x226e2d086749103 0x20245ae83d71101 0x12342478445109a) (w 0x3640678521111e 0x29ac40187f701a6 0x17dc1858704911f 0x229618287048617)) (q (w 0x22ce31c836b1181 0x22de26884d7167d 0x5a2496c33d0485 0xcec1668aff18c6) (w 0x353a4c9c0a30a42 0x18c45ce49dd89b2 0x347463b889a9427 0x284c4054a3189be)))) (q (q (q (w 0x2dd639c84cc9427 0x1b3c3ac86531ad5 0x19d25cec4c70e0e 0x2bcc41d4bc18ca6) (w 0x1c1c5ce8b7497d3 0x2e761ab869296eb 0x22c2600c6590bf5 0x163444c89b917ae)) (q (w 0x1c625ebc4df080e 0x1c141ea84cd032e 0x108c71686b10e82 0x302e07d80f701fa) (w 0x224113840f08a1 0x5b40b881bb02a6 0xef4605440f85aa 0x170a228c7f7056e))) (q (q (w 0x1d8415585fb0a8e 0x111c12e83c3080e 0x193c2638901118a 0x223c15b8b7308a2) (w 0x120c21188030fee 0x3dc07e848b0902 0x1d4a155c48d01f6 0x5446208a0d18f2)) (q (w 0x165c0c181e103ba 0x202c1bf896909ee 0x1ffc31387b90556 0x1fcc15680f3111e) (w 0xaae051848d01fa 0x11cc0aa81511845 0x165c3bd818303c2 0x3684037837f12d2)))))) (q (q (q (q (q (w 0x138425783f71016 0x38b4203843d0882 0x1fdc09584870c7e 0x120424184231006) (w 0x12240798c5509ba 0x3f43f982ad0556 0x1ee420742ab8146 0xf0e05182ad0c4e)) (q (w 0xaae24183bd0555 0x103e24783ef026d 0x5fa155c4830556 0x98402d822702a6) (w 0x1a9c17887bf1882 0x3f43f9894306d6 0xcec31387b901e6 0x103c24144518146))) (q (q (w 0xaac3fa8451081f 0x202a155c88f0ffe 0x194432a8809082a 0x65c203830b0bf6) (w 0x11f41ea83b507a2 0x1ac43f98803056e 0x17ea185c48b0fee 0x12d44058695114a)) (q (w 0x107c287840709ee 0xfe4257819708c6 0x11fc26283d507a2 0x121c31f848b0616) (w 0x1fdc3588803056e 0x6ec1e180908617 0xd2416a8171037a 0x13944dc880909b2)))) (q (q (q (w 0xfec1fe841b084a 0xf0e26e82ad0c4e 0x20246cc85a31c4d 0x143c20384d90972) (w 0xfdc25784630882 0x121c31f847d0786 0x1d3406787ff1006 0xfd426e87f70ebe)) (q (w 0x1fcc079830b0912 0x4bc2288e2d0fea 0x1fdc09580fd01f6 0x34c06c888f0ffe) (w 0x1054105430b8556 0x137c2fd880b0e0a 0x1aac0c984070972 0xf541eb86b10d6a))) (q (q (w 0x111440187f70fe6 0x20241268ba28417 0xa941688349141a 0x101c25c85fb053a) (w 0xf5c35886b50326 0x1fdc15b820b07aa 0x1ffc31387b91006 0x82e05187f5088a)) (q (w 0x82a1e1c54d05cd 0x11f4247848d076a 0x34c06c80cf111e 0x1ad2105c30b0556) (w 0x1fdc228c40707ae 0x12cc24784451006 0x132440288088b2f 0x82c23f84c50b2e))))) (q (q (q (q (w 0x36409584870c7e 0xc2c24682ab01a6 0x1ad45eb8a128417 0x11f41ea83d71002) (w 0x34c06c87b90fee 0x1234247844509ba 0x82c447833b0616 0x6f43a945978556)) (q (w 0x2ad414e82d502a2 0x332c20386b50086 0x165c23f84c50966 0x34c06c88030fee) (w 0xc2c246848f088a 0x33c19d89430fe6 0x223c3ff86270556 0x353a105c3b50416))) (q (q (w 0x82c23f82ab898a 0x137409584870c7e 0xb12105c30b091a 0x18d4455430b8ce2) (w 0x101a2cbc2f70c72 0xe9c263880587a2 0x9741af488f903a 0x260448088c505fe)) (q (w 0x1c163588704914b 0x13843278d83080d 0x38b44024a1389be 0x6941624805874e) (w 0x12d40544bd78642 0x2a672986950d2e 0x23e4404829d147d 0xd3c3e44a3f882a)))) (q (q (q (w 0xf5434a82291002 0x201435884b50152 0x108c40187f71c5a 0x1fcc07d80f701e6) (w 0x2882054c0a301fa 0xb450b82c5070e 0x202c1f7813b0152 0x120424187f5147e)) (q (w 0x3cc24587f101b6 0x82c24680fd0fe6 0x82c71887f08153 0x20242d388ae947f) (w 0x108c4018805098e 0x279c17d48058ffe 0x1a041ce8607047a 0x201211ec0a30c46))) (q (q (w 0x122c0548a3f077a 0x36c2408483091a 0x353a054c20b0fe2 0x131424380a909ba) (w 0x82c3f880db0902 0xd7a054c63f0256 0x82e12e84070e2e 0x2c92402c3251135)) (q (w 0xcec592489b868a 0x3b44bd4a3f81da 0x1b3c18e8b74964b 0xc745e04b75898e) (w 0xef41e88dc49817 0x308619e83a0983b 0xbd2611c1e10ac9 0x2e26303864d1712)))))))))) (q (q (q (q (q (w 0xd8c1b4819d044d 0x30ae05182f505ee 0x1a0c5b8859d171d 0x2e3e23183f896e3) (w 0x30b61e88b5307f1 0x31262c985910bf5 0x101a49ec65b1279 0x1a542238c798caa)) (q (w 0x111c39e4c898d2e 0x332e34a86970caa 0xed460e8ddd06c9 0x2dba681c0d50776) (w 0x19211ec23d0c46 0xbfc34a4065812a 0x305c4f94b6f8cae 0x147c66a4d07907a))) (q (q (w 0x35ae2bb8d498b8e 0x361e41884151141 0x11dc2388019013d 0x28c289818708d6) (w 0x1ce41e887069b23 0x64a266c423099a 0xf441ea87398e4a 0x19bc6d0c5fb1b37)) (q (w 0x1ca26e2c423099a 0x211a704c4c9098e 0x28c41887d9152e 0x340618f8d009c17) (w 0x1cba40fc3fb103d 0x24a181c4b50606 0xc242fd409384b6 0x122c01582ee84b7)))) (q (q (q (w 0xbbe0c8848d08fe 0x2bea70ac00d0121 0x169c48f83191192 0x385e02283f695f7) (w 0x38661da83d71839 0x19f4235865d1689 0x387626c8d950a26 0x38ae0cf819d05e5)) (q (w 0x302705ce0b1141 0xc2439740c181fe 0x26a42aa81970bf6 0x188c29e4309853e) (w 0x147c2e38df68e5f 0x40c2474df78c62 0x2c20386cd088a 0x35406e81911a46))) (q (q (w 0x30d602d8c348017 0x264271ac60f0a6d 0x14da71fc6310baa 0x3fc5974e478aee) (w 0x395601183f8965f 0xd9a723c51f1c8d 0x28c11343678146 0x12fe05184be844f)) (q (w 0x1f22475c0a311d5 0x28c4d847c98146 0x276605189d89363 0xcda4f4c0a313d1) (w 0x28c50643378146 0x282e0518a0a941b 0x28b2197c0a3065d 0x28c4ea4a2d8146))))) (q (q (q (q (w 0x29fe0518a7e93ab 0x23ca540c0a31501 0x28c4a248f38146 0x254e0518952928b) (w 0x2bb2573c0a315cd 0x28c4ca4aed8146 0x2bf60518afc932b 0xdda56cc0a315b1)) (q (w 0x28c00943778146 0x29d60518a748027 0x62140c0a30501 0x28c00e40198146) (w 0x2ce60518b38803b 0x2f125d6c0a31759 0x28c5ed4bc58146 0x2b960518ae497b7))) (q (q (w 0xdc254dc0a31535 0x28c4e243718146 0x2ede0518bb6938b 0x2a5a631c0a318c5) (w 0x28c6954a978146 0x245e05189169a57 0x2eaa5dcc0a31771 0x28c6d34bab8146)) (q (w 0x9b6051826c9b4f 0x37426f2c0a31bc9 0x28c4fd4dd18146 0x21ae051886a93f7) (w 0x1b22051c0a31b71 0x1f726dcc1910172 0x6743ec87ef1bee 0x3966084876c9caf)))) (q (q (q (w 0x2b8a329c6530e29 0x1e7c088814300ce 0x388c0a14715904e 0x292e525814295c7) (w 0x61a72dc0130f45 0xdac17882f5186a 0xbc261ac2ad0222 0x189c5834e5d8242)) (q (w 0x397e1aa86fc960f 0x2cca550caa10ee5 0x1abc1944b338cd6 0x398619d839a8653) (w 0x1eaa731cd1d1af5 0x39963cb87b511e6 0x399e009801d0ee5 0xb4c4b4813d0a21))) (w 0x23c45db819b033a 0x1db209ec2ad0c4a 0x643ba48f1803a 0x734c013003a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,991299),(5,144295509982560145972425375716587975385094),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(23,936845489248256133),(24,32040223829836485148057604),(30,14965989398),(50,7305658333200229924999),(73,1216014784571498502),(81,76473819180403598646591638),(84,6198651001501764984857),(86,792728651904909447),(94,155037179535383),(96,3209981194294503047187),(130,1744450652739608897723787269685252),(139,9371914347487110922366),(142,14429888659),(158,77078356052853982758346905),(189,7674705805214861066376),(200,548888),(201,222108194734179),(202,218259904036963),(203,224307217989731),(204,14765719759),(212,1315079681447600132),(213,1315106069726666756),(220,12148121733),(223,887308094182588581),(224,9335165015761937146024),(225,1026919682631049348),(230,1324087980348203014),(231,1324114368627269638),(241,819750800968704134),(242,270245118056210477),(243,1035923583082487942),(244,1035927981531652230),(248,69827377856572),(250,554003234286264358),(251,1035925232752582793),(261,18445188599786478742658568088633950262),(265,1806001728584532012),(269,92919001432197),(272,468430992672546863),(274,105014568083509),(275,102266259734690),(286,5132016672759906699228910445674646),(289,9335079442970970595496),(299,30239925592079),(301,53880298102834),(310,8191345249715840270484),(312,1148539963522277526),(320,869296994543485073),(326,14647012062339038109700),(332,106115624304785),(333,7084401001952498221200),(341,1117014767741108317),(350,4464598510128509460533),(355,119989023840511190087385094),(358,103366241058964),(363,1139516820744847508),(373,91813382119446),(375,28413151353713248478363669),(376,104465886920854),(380,382835107532316694),(385,15053110685878018875453),(387,155037179830299),(388,555361760671196353894436574677335617740838),(389,4612176961917619044372),(404,32038895677780574549164076),(405,37480611392548597437677612),(407,106115557081250),(411,139100905914530),(412,12953493677),(432,38085074315869460290191404),(434,69825565777970),(435,1148524020670759074),(440,1148557006153900194),(443,1148544910854791304),(458,106115154444463),(460,106115624304809),(465,80273342496835),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(481,4095641094161963606038),(483,11953940565911115702276),(485,13691822212),(486,15302434948),(495,12027736550504854511622),(500,8781695131860396802182),(501,126457663250566),(515,15053020595190753755202),(517,923326993851793540),(519,391859898503315476),(520,932334193106534532),(522,17114833079),(523,986377388634980484),(524,119860593524899),(548,38387453479846891496267846),(550,9335174031760238092514),(552,2150158273491163044394182490865668),(554,999914030134444182),(555,14966907031),(584,56631157776406),(585,2109625644049131934423140899274756),(587,52232641437718),(588,84122707066889),(590,999917878962077846),(591,15089828501749569347588),(593,3285287),(603,32039965692530637859733531),(606,468429893161099341),(607,118761216073925),(614,307041169708493865358073569346),(617,1139532215585275928),(646,1148538865755807952),(654,216060880781411),(666,626473226745188906012513837234),(669,1062977070777794724),(672,30225580658762184805892100),(683,311994441502525245713119985710),(684,131407277514886),(685,1652879341253935148),(686,17114800359),(689,1071984270166769830),(691,17114800357),(709,123616465476724470424158212),(714,52232909922372),(715,6752310062980900307046),(716,139105000128693),(717,139100368961684),(721,1639370194458083372),(722,37480722203628425615786028),(731,1135037413527748780),(736,1648386740300070990),(737,1648378493358686254),(738,1648386740299874350),(749,1144045712428351662),(753,1076475222860218556),(798,90713736257586),(800,136905574121687),(802,140204444647640),(803,9187586568371612352681),(804,16712007896),(805,12950091770787864870978),(809,68726053888055),(812,14905536733288342437946),(819,1144052860663316671),(822,144296838723723622877905568947629688242180),(833,139104060407996),(835,382838957366747161),(847,140203706269886),(848,1135032458745126981),(850,1751936540138848260),(851,106115490046128),(852,1769950938648330244),(853,1787965337157812228),(854,9187541525778134745284),(855,1751958533056086060),(856,1823994134176776196),(857,3318039),(858,1842008532686258180),(859,7748447747163028619411),(863,3219733),(864,3252501),(866,3318037),(867,3350805),(868,19949268380100378662846468),(869,3252503),(871,262470492037476332793191841836),(872,3350807),(873,3186971),(874,3219739),(875,3350811),(877,3318049),(878,3350817),(880,3219749),(881,3252517),(883,3350821),(884,3186983),(886,3252519),(887,1067452076055625780),(889,3350823),(890,1769972931565568044),(891,14646976032994075500562),(892,1783483730447679532),(893,14499402080404399087634),(894,1819512527466643500),(895,1842030525603495980),(898,163425616602537183589726994436),(899,14352044320389790793794),(900,14499618272979467206722),(901,14794766178158820032578),(902,8389484636),(903,25389877416323669033009156),(906,3894589105588620925069340369666072),(907,3350847),(908,53882311630898),(909,3318085),(912,3252551),(914,14942340130748496445506),(915,5839020087),(916,14610298737421724516418),(917,5704802357),(918,544992186539229222),(919,9335097462319832662180),(922,3318097),(924,262474119626695511910847709250),(926,37480611536681379444654146),(927,3318109),(932,3318111),(933,8523395679932774629529),(935,3285359),(936,80273342496875),(937,92368775725188),(938,1026900988382969956),(946,80273342496852),(947,864771401797632064),(950,1134987379439861884),(951,1143994578694602878),(952,963850593599782998),(953,819735405523927094),(954,1035908187637710950),(956,139100369068205),(960,1491011),(961,684627416702812184),(966,572025878461669447),(970,544996034964398118),(976,544992186538844167),(977,810728206269186100),(983,247715573369307155),(987,8781695141208258961583),(989,1148544913740587177),(991,125906363785389),(993,140204444541154),(995,1031424932129874068),(996,1040435979809554582),(998,604183958513249628683049336892),(999,139103791849648),(1001,136903627784342),(1003,50583239565337),(1005,609136625549358436973200851078),(1007,16712007895),(1009,69827377684559),(1010,13691822245),(1012,139102718107836),(1014,16980222145),(1020,3837377668281373466660),(1026,563017030409134125),(1033,2150098844208105591415719610859524),(1039,191323345494095),(1044,17114562768),(1045,73752887527039391577047177),(1051,17114562705),(1056,1117012568181407864),(1062,1139536062198382740),(1067,8560329705973257527462),(1069,8560329705973257527465),(1071,130857454837965),(1073,574473093641759578005508784260),(1074,1148556459015700687),(1075,68725584339004),(1076,32989040254996),(1077,77076031587433920668647574),(1079,1116972980930379896),(1081,1035926876180766772),(1083,1148547662855143593),(1088,20771337619646878078534935480564236292),(1095,8275668814486387619084215821852724),(1101,8412706189046990569620),(1106,96114288695359378257608758),(1111,16980476097),(1113,1040437629077069974),(1115,121509860868160),(1119,6912983127),(1120,1107989974220185750),(1121,103366241099909),(1122,69827377741886),(1123,95118830026900),(1124,90713736257556),(1125,119860593524820),(1126,9408812373322977894598),(1127,3837386676579804168214),(1128,7121298999746523095177),(1129,131401304367238),(1130,1071984270166614182),(1131,140203706269907),(1132,17593863946257),(1133,67624126308374),(1134,122609238179892),(1135,34088551882774),(1136,1148536666665402518),(1137,103366240919692),(1138,84122774044758),(1139,134702322122872),(1140,1139546511787262172),(1141,106115691282594),(1142,495453140528439366),(1143,1148557009576755388),(1144,76170370343991457789018236),(1145,1148544913472061602),(1146,106115690905654),(1147,140200014823574),(1148,140200014921878),(1149,1049444274347475008),(1150,968378385771675798),(1151,58035006949893827085934615),(1152,69827377872990),(1153,139104933036248),(1154,139103590383803),(1155,69827377872958),(1156,1148557009576886460),(1157,140200014946454),(1158,6863004042621361627236),(1159,572024229194113079),(1160,572025878461554743),(1161,1040449722765156487),(1162,135802303979668),(1163,869296994543542434),(1164,30240126828564),(1165,12953551017),(1166,136905640345652),(1167,139103590645948),(1168,16712106199),(1169,968374537145360519),(1170,136905573990583),(1171,134153036538003),(1172,846776247359185044),(1173,1139548159443738805),(1174,9335079442971306139816),(1175,1139548161053532221),(1176,9076901584935490994326),(1177,1144039658134085701),(1178,855784545856962695),(1179,106115154387079),(1180,140200685781134),(1181,468429891147554852),(1182,140204712886453),(1183,1148557009710989502),(1184,84122639433780),(1185,1098981675453816980),(1186,105015844151461),(1187,139102986543292),(1188,16980222140),(1189,945856537129287827),(1190,8781695141206178586793),(1191,1139544858291486868),(1192,855784546259771542),(1193,1148522920622260386),(1194,1107991623487602838),(1195,127554691555464),(1196,139102986403949),(1197,571992890495336480),(1198,118761685827734),(1199,824251650810216583),(1200,1139541563179573456),(1201,116010759012502),(1202,139102919516314),(1203,1139532766012637389),(1204,1148518522240155798),(1205,16980590773),(1206,122060488753294),(1207,1144045712428294318),(1208,139104060407987),(1209,12953567401),(1210,1139538263033618601),(1211,1139546511787131068),(1212,118208439959606),(1213,139100503318676),(1214,16980123824),(1215,571992890495254550),(1216,69827377725500),(1217,571992890495352870),(1218,864775251094978624),(1219,118758598451333),(1220,74357940935341591244529842),(1221,13540387581146570522690),(1222,274854729019115366590001463342),(1223,126457663250599),(1224,1148557009711120606),(1225,869294245160321125),(1226,1139514621721690274),(1227,563017030878896181),(1228,32989040255012),(1229,103912238432364),(1230,1121496924677243028),(1231,6778749013),(1232,16980336855),(1233,1126021967399051474),(1234,9335097462319832735908),(1235,3837386668333064380454),(1236,34088551882790),(1237,76774980764688875326193806),(1238,81919790981188),(1239,130300517498972),(1240,74357940741665912989597844),(1241,74357940935341591244529847),(1242,73753182904656193364131925),(1243,2150158272886700103058918511525892),(1244,69827377856604),(1245,571992890495377446),(1246,76473634987712128990462130),(1247,136905708339381),(1248,136905574121703),(1249,563017029805154357),(1250,12953510050),(1251,139104933036264),(1252,1026926273861558336),(1253,105007051874342),(1254,117661570228358),(1255,130857454665901),(1256,106115624206397),(1257,8781695134059420057773),(1258,9298230997419579539660),(1259,1148555905367113890),(1260,12953452706),(1261,12953567419),(1262,1139547060066500760),(1263,454914145603985433),(1264,136905708339429),(1265,4612068860133533720601),(1266,8412535003326976540692),(1267,106115489980583),(1268,9298230997419579277484),(1269,122058542899350),(1270,1026919676791791668),(1271,1071984268623085677),(1272,486445941139456085),(1273,1026920776303419446),(1274,563017029805252677),(1275,9002826357370692731013),(1276,1098981675453816996),(1277,1040433780048076967),(1278,131404458352762),(1279,382836208453320729),(1280,127005338443912),(1281,67623992074260),(1282,4612100396326712680473),(1283,58035080926042198874169369),(1284,4612172464368527114300),(1285,869298644079460514),(1286,103915996954786),(1287,864795044452089920),(1288,140202498285778),(1289,1010197460063806521014512951362),(1290,1098977826827509908),(1291,382835108740366361),(1292,1126004373065261234),(1293,92368640614409),(1294,9335097462319832473764),(1295,13221142548),(1296,69825297104947),(1297,47833453879321),(1298,1107986125795016767),(1299,12953452605),(1300,13221199957),(1301,1040437078246555702),(1302,112163542253718),(1303,9003056068993060806820),(1304,95044101807836033148280069631324533193782702654349367),(1305,140204712976574),(1306,30240126844950),(1307,1108020211259728022),(1308,238708374114467845),(1309,936845491127328910),(1310,563000534983155732),(1311,8412706195644597207193),(1312,990895283725566085),(1313,936843839980814476),(1314,1148553160883421371),(1315,936841641494454414),(1316,752170961121763381),(1317,5645379307870068801606),(1318,9999974485),(1319,1026926274331451456),(1320,10134151238),(1321,113260906021007),(1322,122055858217102),(1323,990898033041555609),(1324,70126147029229946415054908),(1325,16712007833),(1326,990910679707410631),(1327,9002835366219214913669),(1328,936845491261546632),(1329,16712106215),(1330,631419243840446821342454792354),(1331,9076770979996205965510),(1332,1108005919353659590),(1333,6778691604),(1334,869298644079460476),(1335,140204511772862),(1336,1026926273861517332),(1337,495453140528439334),(1338,9335079428127093751970),(1339,1107994922022486151),(1340,314470321470415540720478142508),(1341,15053034108739421585474),(1342,118758464233607),(1343,106115154444450),(1344,12953551010),(1345,1026919676791652372),(1346,14497276112),(1347,118209782243481),(1348,14497276111),(1349,1769677),(1350,14899962072),(1351,14698610903),(1352,118757524684933),(1353,16711999704),(1354,103366241058969),(1355,140200686051490),(1356,1139514071965147204),(1357,139101174423714),(1358,127005875388591),(1359,139105000128700),(1360,631407757274128914108319301686),(1361,103366240837765),(1362,120958897053844),(1363,105014636109975),(1364,139105000005820),(1365,126457663250575),(1366,6912925718),(1367,9076843046387410083975),(1368,124806717800596),(1369,9408965512751396298927),(1370,47832447205383),(1371,1031427681311695017),(1372,9408911461862038323366),(1373,860235361274994713),(1374,1040457422433992870),(1375,73752924623199418436657316),(1376,12953550911),(1377,9076622340863510519943),(1378,1040432131183132807),(1379,999903582626168977),(1380,1031423832416747653),(1381,1108016912255041711),(1382,1107986125795221654),(1383,1040435979809628310),(1384,1035933473250533440),(1385,999903583163244694),(1386,122058073038998),(1387,106115154436246),(1388,9408663735841026490518),(1389,96766755176584),(1390,1108012515215138985),(1391,56631627538470),(1392,1148524020133961878),(1393,689132115975790679),(1394,1148544911525945506),(1395,106114684649634),(1396,1121500773102297223),(1397,9408947485158948716706),(1398,1139516821281816738),(1399,9334876759545986842757),(1400,9076870068535266418886),(1401,106115154362518),(1402,9408947485158747242658),(1403,140200014946457),(1404,9261364533069014925476),(1405,9335083946571133788180),(1406,9408947485157673500834),(1407,125355601207437),(1408,1121499673590669476),(1409,1121500773102297238),(1410,136904768413877),(1411,1031430429688086681),(1412,1144039658134380649),(1413,1026920778719633462),(1414,125352446599252),(1415,63777589254200074196631684),(1416,122060556402895),(1417,140202498261199),(1418,1026919679208005684),(1419,1135032458745421929),(1420,1148544910586355878),(1421,6752319063033396625460),(1422,140204713124072),(1423,544994935452770340),(1424,131400163344446),(1425,1098981675319574661),(1426,139100503318681),(1427,743151119899574340),(1428,815233455163998292),(1429,9261373529272213880982),(1430,1148555356550946997),(1431,47832917008403),(1432,34088551653395),(1433,4612176966318350180402),(1434,9999917124),(1435,140204712845502),(1436,9408979010357816631458),(1437,1139544860908814523),(1438,609131789255712075314554159166),(1439,981897982156210240),(1440,936845489248206981),(1441,69822679752751),(1442,1144034165945630846),(1443,14831755284),(1444,140200686092464),(1445,16912310332),(1446,68725651243067),(1447,69827176046639),(1448,6174711875),(1449,32039854998555396720312336),(1450,549710667369995814319500083332),(1451,9335151479123860553876),(1452,30239858483222),(1453,563000535318634528),(1454,68726255427661),(1455,68725651284027),(1456,468430992672219143),(1457,468430992873758767),(1458,12952707139),(1459,468430992672809039),(1460,486445941273698372),(1461,1139516820879220900),(1462,468429892825489444),(1463,69825297096763),(1464,626464157735272228321751769156),(1465,69825297129531),(1466,170158797759884624772029103481517764886572),(1467,140203236507838),(1468,571993285661066193087746924678),(1469,626473226744607871285798346820),(1470,572025876515348512),(1471,4612176966318350024741),(1472,108312969494662),(1473,37782769240639187515318308),(1474,1026940575633997924),(1475,134702322122836),(1476,9261089781600605954142),(1477,999917878962077719),(1478,9076766462650871070886),(1479,114905944981512),(1480,5704917069),(1481,58830852235332),(1482,69826370846779),(1483,140204713099471),(1484,140204712566957),(1485,1148557007965880501),(1486,572024230267854903),(1487,269902968788186869195566759980),(1488,1837529677708247086),(1489,170161456337568176345163591477007782920198),(1490,9076843046387410460847),(1491,981902380337037398),(1492,103912372674652),(1493,76473561164703735578198178),(1494,9408947485158948569250),(1495,468429891281420293),(1496,1819515279198765102),(1497,9335183041156771053688),(1498,9335169513865214394488),(1499,9408839377326408302754),(1500,9335115477817450897570),(1501,108308875231240),(1502,77078097870501145153880262),(1503,9408947485157740609698),(1504,68726724984891),(1505,140202162446514),(1506,106115355779234),(1507,134153036538019),(1508,1130537659036631188),(1509,1031423831812808851),(1510,9076798001593969074199),(1511,609136625549340423124380074134),(1512,106115020128404),(1513,134153372082339),(1514,103912238317660),(1515,454899300049461268),(1516,140202162446517),(1517,77078097870501143609884817),(1518,968379483134885942),(1519,114360954527884),(1520,140204511772847),(1521,15053002578593220976646),(1522,31435871794158843363450912),(1523,563007134804754509),(1524,9298028299147228971062),(1525,144296838723706290810587421937615168020501),(1526,468430991464718404),(1527,4706088535477877643381044008779910),(1528,463906499438460975),(1529,463901001544548359),(1530,144296838723706290810476723457673614475268),(1531,468430992672694351),(1532,12013486178),(1533,292766964148019217),(1534,9076653868811560542377),(1535,12953510064),(1536,122106156919084357356306482),(1537,1148538315999994054),(1538,1315111018065862660),(1539,454914145603756037),(1540,1076417492459208742),(1541,68726725025851),(1542,1886474563802689492889026456379398),(1543,1098981675319574681),(1544,8191282194922742087814),(1545,986372990856986758),(1546,139104932520089),(1547,140204712960220),(1548,126455112196167),(1549,468429892288561160),(1550,17614096576441723279861470218716069894),(1551,135254360342681),(1552,139101174407344),(1553,74357498236005667501957255),(1554,1067410293070250052),(1555,74357129233564152391721113),(1556,990895283725607045),(1557,9076667379610442629270),(1558,17614380537604419101869493894460342280),(1559,126455112474729),(1560,73753035317174659844440212),(1561,631423777164660390964994629766),(1562,8191223664072585445529),(1563,9003056068993060610221),(1564,92369245610118),(1565,9003074085041173471396),(1566,136905708437733),(1567,100616589467780),(1568,99517077823622),(1569,74357424264358147099312296),(1570,136905574113509),(1571,2150168177918503742550628370685956),(1572,876594),(1573,1148555360443678927),(1574,468429893161099300),(1575,56631627522084),(1576,1035925232349929606),(1577,125906229543045),(1578,52232909922324),(1579,71939646596776409890603142),(1580,140204176105679),(1581,105011884302446),(1582,131404458352765),(1583,46733808017433),(1584,1837535725022380082),(1585,869298094323490964),(1586,314474553411778489919564587063),(1587,140204444647656),(1588,114903663280136),(1589,549493034166034453),(1590,1040432131183288470),(1591,67076786413621),(1592,67074706038837),(1593,140202632265903),(1594,14899970193),(1595,468429893160902701),(1596,123315119627687931564097602),(1597,1031427680908943508),(1598,140204511650014),(1599,5839020054),(1600,1071986467646464175),(1601,17114456254),(1602,7932955736241568268438),(1603,75323526398020),(1604,1010197459362776192571587182654),(1605,14899970129),(1606,8191327264457945718919),(1607,17114341545),(1608,17114710206),(1609,1040435979809603750),(1610,8560113505701406646407),(1611,14899871837),(1612,17114833077),(1613,1139548161054449757),(1614,140204713099439),(1615,571992890830938160),(1616,140204713124015),(1617,17593863929873),(1618,122060287893649),(1619,136899466543252),(1620,761192459732680849),(1621,1121530463137865944),(1622,16712122597),(1623,972895729294188680),(1624,136905574113496),(1625,9076798002144061571207),(1626,9003056070092773687460),(1627,999917878962151559),(1628,9335151507164830122148),(1629,73753035317191154062360708),(1630,16711983320),(1631,120960776274015),(1632,8560081976655523029127),(1633,84122706968597),(1634,139105000005852),(1635,1040457422433755271),(1636,84122572750983),(1637,2576173060833507544699557974130750),(1638,84114183200777),(1639,9003042531802678108308),(1640,1031423832416919700),(1641,6979870728),(1642,9408911461862038323398),(1643,1148538865957093530),(1644,140201759989950),(1645,69827377520690),(1646,571992890495352854),(1647,571992890495377430),(1648,4685864843627626668057),(1649,17114530000),(1650,9076798003793396162695),(1651,1126021967331868826),(1652,562985691106394148),(1653,112711754195080),(1654,454892702778163205),(1655,1062977070777794597),(1656,1062977069301235887),(1657,1108001519562055830),(1658,136905574121655),(1659,71939646596776409689276550),(1660,1648386740299874343),(1661,88255422209552704338296836),(1662,1107986124788383891),(1663,6752256010987735302238),(1664,68723436593188),(1665,172881056431560996360063363657586268348422),(1666,139104933036263),(1667,76472675477742134621675574),(1668,1031423832416878740),(1669,1031424932129833108),(1670,51682885427225),(1671,100615582810248),(1672,1004423676002009236),(1673,16980336821),(1674,544996034964373574),(1675,999908531435126919),(1676,9003056068993060544676),(1677,1148545463832068262),(1678,2576128490155799620174094440783916),(1679,88859885128367218314625030),(1680,1040457421293019305),(1681,15089819494550180372486),(1682,981897982155882520),(1683,17114489022),(1684,1819482839713095684),(1685,76473782561661418252648610),(1686,104465886920857),(1687,792726454291046533),(1688,563017029805056045),(1689,139104933036201),(1690,999917328065290393),(1691,563000534513369133),(1692,139101979844796),(1693,68725584339012),(1694,56630687752217),(1695,4990047236500344315675665480597638),(1696,9335097462319832539309),(1697,1031423832416788613),(1698,14832672933),(1699,56630687506451),(1700,1148545463832322246),(1701,136905573720233),(1702,490949539357368390),(1703,1117014768144269464),(1704,140204444647577),(1705,74356907868128918665355417),(1706,121504558719036),(1707,33539064520742),(1708,100617059377302),(1709,495453140528414807),(1710,68726255476821),(1711,139101174407337),(1712,9039706321523815121043),(1713,136905708437673),(1714,15906414724),(1715,631423777755100336306609701014),(1716,495453140528439383),(1717,140203236565190),(1718,391843405828882440),(1719,77078356151936474907336882),(1720,139102986346669),(1721,1324087980348203017),(1722,9297726534876007923736),(1723,51682885181459),(1724,8560113501852780404871),(1725,38085074455495893286748226),(1726,9371513495230343659596),(1727,9408839397120100843670),(1728,47832447107091),(1729,68727664713805),(1730,19949194593122984313012228),(1731,1139536058506838070),(1732,57180443762696),(1733,972895729159970963),(1734,6494042136800291520647),(1735,26296571794562482562048004),(1736,8191345280504581963926),(1737,1148536116573946006),(1738,1818829),(1739,140204511772865),(1740,563017029805154349),(1741,262473515126851682402793218114),(1742,69826371084375),(1743,572017629976780822),(1744,2474716445160298588493794146533426),(1745,2576128491667288936085707345477676),(1746,544991085618315332),(1747,119860794368133),(1748,9335178535359664062637),(1749,1121515609998917656),(1750,1116976830227726456),(1751,30830043577577798159613956),(1752,262463237744553761983627837444),(1753,1747451633954234372),(1754,14647129172424775868422),(1755,6494015113553259995281),(1756,1992356458997481521156),(1757,32038674285319895036256262),(1758,139104932520105),(1759,139104933036247),(1760,468430992874053668),(1761,136905774579814),(1762,17614299415394551831093160898097291314),(1763,572013781216305199),(1764,999917878961954963),(1765,1044931881915957381),(1766,120960709165209),(1767,130306893258900),(1768,71939646596761015184359593),(1769,32039965719555534293139522),(1770,247607957346947703477347958790),(1771,778587062877608577486785420080947178257873043168740868117),(1772,6308945999),(1773,8523538511),(1774,247617931981227830882779701269),(1775,454896551270432813),(1776,19949194593124084025966596),(1777,1648378493358686257),(1778,75262642858011976906588310),(1779,69825901322327),(1780,391847256133115929),(1781,16980476092),(1782,1643872141999194156),(1783,5963328036398969960842355181559831),(1784,1071983720276615337),(1785,117661570228361),(1786,391859898503290888),(1787,140203236565158),(1788,9076870068535266394247),(1789,4464575992130506637319),(1790,163422896224259102404061036553),(1791,99516071198856),(1792,999920070535200836),(1793,1324119320187691014),(1794,69826370871355),(1795,382835107062530056),(1796,119688268305299409180672066),(1797,1026889990984433718),(1798,1148555359906750654),(1799,1071984270166507591),(1800,33551602663459632861003820),(1801,604186074354943536044875022504),(1802,918828891648401543),(1803,468418346409451527),(1804,262470492369558261266127536146),(1805,76774980796219570812993671),(1806,9372085534306435055742),(1807,563017030879060045),(1808,135802303979684),(1809,10134282327),(1810,572008833883758630),(1811,68726725271643),(1812,3468402264857574121497),(1813,135252682399907),(1814,15089828501747556081668),(1815,8560104494653659881605),(1816,55531041890329),(1817,68726724976693),(1818,9261364533069216522436),(1819,1315079681447600149),(1820,1108020211259728038),(1821,56630687752199),(1822,68726725238869),(1823,1148557008704356527),(1824,4021845109568224796722),(1825,117661570228375),(1826,140204511772855),(1827,1099008066954502340),(1828,9076798001593164685478),(1829,999917878962077849),(1830,2576173060833544438195403048452162),(1831,32040297616812779986280454),(1832,57180980633668),(1833,14905541226988472623148),(1834,468418346275217413),(1835,89618654216292),(1836,9297848146914723266684),(1837,65894058146388948185825332),(1838,104465886920839),(1839,122105418783589787358388268),(1840,12953567413),(1841,2150170653798250262905154383044652),(1842,8191129071434288906264),(1843,8043708269823003770934),(1844,1035947774888738918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722927,get4 s2722927 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722927 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6a735c0a90f31 0xdcc7304e6d9416 0x1bc410681cc9cc3 0x15441ee86b10e0a) (w 0x1c120e6c51b11da 0x171410682591bf6 0x2ec2c5876b039a 0x146c2fd8c070902)) (q (w 0xf7614a8bfe839b 0xe7c1cd832d122d 0x1e7c3da8bff86e6 0x39844284c078f2e) (w 0x398619d891a9bf7 0x1e7a737c57f1a35 0x1ed2738c80f0fae 0x2ad2739c8250fae))) (q (q (w 0x39de6918e75853e 0x39e614a833915cd 0xe7c1d0833f06cd 0xf3c5284e7b852a) (w 0x16143138c3094a3 0x6472d4c31836a 0xa1c1b34e5b803a 0x346273ec39b0742)) (q (w 0x14da68cc5850362 0xcbc5a485df0bc2 0x1a7c2fe86090b9e 0x1ee426e837315d6) (w 0x202c3ff847f0766 0x34243ec45e1933e 0x1782575c19f0336 0x3cc5254b49991e)))) (q (q (q (w 0x35ec2228441091e 0x323e1b9839a9497 0x6c4684c5ab0a75 0xa544ec4e7f8b0a) (w 0x1f32741c7ef1d03 0x31ec55887cd8632 0x123a742c1b50c4e 0x3a0a743c4411c2e)) (q (w 0x2a822f0c5e11692 0x67c0088017033a 0x2ab44244aa18036 0x2d2642387f50af6) (w 0x185c2ce8bd505a9 0xecc5a4853d0a76 0x1f1c41380fd08fe 0x6d43cf8851019e))) (q (q (w 0x211c73886270fea 0x2d26240899f0bc2 0x1a72435c37f10d5 0x4441bf88f90c26) (w 0xc3c1a64bd58c6a 0x2440a8818302d2 0x1ec03a80f30ece 0x21245718aad00f2)) (q (w 0x13746188d9511e6 0xecc73f80cf0f8a 0x2d2442387f508fe 0xd362f08853133e) (w 0x23e46548c33030d 0x18d44af811106fe 0xfec1fe84e48bc3 0xd361a684809693))))) (q (q (q (q (w 0x2f4e3128bd305ad 0x23ac619c917072d 0x4c00e87529953 0xd9c48b839e9ce3) (w 0xd9e73e83410662 0xd3473ec343191d 0x5b418989169d07 0xd0c26c897d0736)) (q (w 0x245a4bec7ef019e 0x3a261d0839b06c6 0xcc457689170729 0x25f424043959d12) (w 0x3a0e1a68e831016 0x31ca5f0cbe115f9 0x3a2e4ca8c738702 0x2e645f0860d05a2))) (q (q (w 0x89a746c6250cb6 0x17744c84e8f8702 0x196c34086830bfa 0x10bc33e4e918a26) (w 0x336450885fd167e 0x196c1c08d27127e 0x13642898e91066e 0xd3442987c509ba)) (q (w 0x36c3ce434d9d06 0x162a693c80d19b3 0x3a0e3cd881b01a6 0xe44355810116b1) (w 0x1bf2749c355165e 0x267c3d44e9596b6 0x3a565af8e949d2f 0x2d8468f4e939d26)))) (q (q (q (w 0x3a6e29581aa9d33 0x3a541c98251071d 0x3a76191867884a3 0x236a74fc80d1076) (w 0x236e6c18679070e 0x3a1641d8e851061 0x236e23f842511b5 0x1e6a750c5f7057d)) (q (w 0x35ea4e1c7b31386 0xeec7424ea38f02 0xecc24080cf1d4b 0x1e046c78e6b08fe) (w 0xac7518445091e 0x3a8e24082b708fe 0x3a140e688f31065 0xecc15b87810f3a))) (q (q (w 0xb340d6819b08fe 0x120406786770632 0xfbc23f4e859cd6 0xde450c4ea7891e) (w 0xb4412685ff044e 0xb8c028829d1746 0x3a9c09c838705ce 0x363c2478e9701a6)) (q (w 0x66c0da81ad1d0a 0x2d7c33b8319059a 0xadc3c0834d09ba 0x120423f802b019e) (w 0x3a8c25c84011cd6 0x11fc29086a09d0b 0x3a8c618889e9d47 0x12040678e6b1d0a)))))) (q (q (q (q (q (w 0x1fca742c47f0766 0xecc24080cf1d4a 0x19c6c44ea588fe 0x123a754c1431b13) (w 0xadc755c4451b1e 0x3ab6240847f0056 0x144357835505cd 0x361606f8d850d7a)) (q (w 0x14942a586ff032d 0x2cbc6c085fb06aa 0x363c2478d850176 0x35ec25c8e271b32) (w 0x2d7c7528ead1b0b 0xac15b8781069a 0x3a96095848108fe 0x15ec4548d8f1559))) (q (q (w 0x6d43138ab10a7a 0x3a94404883b0d42 0x33c15b87811d0a 0x120423f802b0766) (w 0x1d143a48e929d0b 0xac6c784e511b6 0x236e23f83fd07f6 0x2202749c3b508fd)) (q (w 0x6d417388a100a2 0xc6409c82cd070e 0x11146bd88671d4e 0x1ed40698a2301fa) (w 0x202c45e883d1d4a 0x1e041a68e931d0a 0x120423f802b019e 0x123c09783f69d0b)))) (q (q (q (w 0x3aaa749c4450882 0x3a96240847f0056 0x1aac3ad88810b45 0x4e41c382e700a2) (w 0x389c4338d991d4e 0x32d2753cd7b0972 0x644784cb58af6 0x15ec41948f18026)) (q (w 0x1114225853b0a9e 0x68c2958d7b1062 0x219c2fb85f5057e 0x3a7c191859d0cee) (w 0xecc3c087f3101a 0x3ab61a68e8508fe 0x34dc15f852b1ba9 0x39d414f8e9d0646))) (q (q (w 0x34de23f848101aa 0x34c51180fd1d4d 0x11fc015879b1d4a 0x3612752c34d0902) (w 0x34dc752812b1d56 0x11fc01587811d5a 0xd347428b5f0902 0x3a7c74e88da9a6f)) (q (w 0x12043c08d37084a 0x236e1a68e8508fe 0xafc6ea822b0719 0x17ec0e381929a6f) (w 0xc6c19086590df2 0x148418482df1a6e 0x1114225848f0d42 0x2d2435886ab1af6))))) (q (q (q (q (w 0x73a184c74d053e 0xb941aa854b8a96 0x155232cc48905c6 0xa7c69b82df0b8a) (w 0xc6c19086fc9b0b 0x64c5f88d851bab 0x196424786a10a42 0xc2420084b90bf6)) (q (w 0xa7c3b586b10de2 0x208c06a8e771cea 0xac3c088db1076 0xd34742848108fe) (w 0x236e3e38e968613 0x2d446c2ce931af5 0x6b45db4e858902 0x228433c8319059a))) (q (q (w 0x3a141e0842515d6 0x137473587c711b6 0xab423f8481019e 0x2bdc40546798612) (w 0x2bdc4504e858612 0x33c74287c7133e 0x19e633c83090902 0x4e41c3838b04bd)) (q (w 0x170402880490096 0x3ec3b186f9091e 0x14942fd87050dee 0xac5af8b51039a) (w 0x366433b82b708fe 0x1d52025c48101a6 0x228447c81210236 0x39ac46d81b30096)))) (q (q (q (w 0xb4431382cd05b2 0x120406786770632 0x2bdc499404b855a 0xc6416886270096) (w 0x100425c8e270cee 0x33c18482ad0cf2 0x12e1a6847f0902 0x17dc74e83231c81)) (q (w 0xbea0e6c9c30f36 0x206c1bf81d91632 0x112c24788ed01e6 0x73406d8d7b088a) (w 0x120423f8b510782 0x39cc31a8e6b069a 0x1eaa0e6c3090096 0x68c2a7853b0af6))) (q (q (w 0x167415f84450896 0x17d474e83231af6 0x270c3cd87a90bee 0xd3423f83b316a2) (w 0x36140e68e6b0096 0x2d221e0c48116a2 0x348474184018e9a 0x38b420045c1879e)) (q (w 0x1e6c40c85c1091e 0x7341e084251d3a 0x11fc0158b510612 0x39ac025834d0902) (w 0x11fc29089ec839b 0x73425c89c301b6 0xf06025834d0902 0x3484200caad1035))))))) (q (q (q (q (q (q (w 0x170640c83cf0912 0x123c716875f0b45 0x366406d83c10b82 0xff425c8e271386) (w 0x2d441848e6b039a 0xd34240847f0056 0x3a8433b41cd8096 0x35ec2228e868783)) (q (w 0xc8c21288670016 0xb643f884b99d3a 0x12c0e6812b16a2 0xd34184848108fe) (w 0x13742f088248b83 0x170424080cf0096 0x4ac25c8309039a 0x120423f8b51039a))) (q (q (w 0x12e18482d9069a 0x7443b68a0d1185 0x38ac17981210236 0xab431a837f11f2) (w 0xd360258ea2839b 0xd3444f8a4d0f8d 0xd3602588090612 0x33c06d85e10f65)) (q (w 0x22f41a688230902 0x1374184804b1012 0x16142d3853a8097 0xd3670c847e8613) (w 0x123c32c83511801 0x363c00280bb165e 0x123a25cc19101be 0x196608085c187ae)))) (q (q (q (w 0x19e60cf819b05a5 0x9c23b1c51b0a61 0x2ab444b42718702 0x9c453780f30c62) (w 0x36c3d448db8702 0x443b949c39032 0x22c3b94af78036 0x5b40a98151044e)) (q (w 0xcda57bcaf702e2 0x1f6426c8e9111b6 0x12c32d84dd133e 0x2c662c2853691b7) (w 0x12c46d84d9182d 0x188c2d38e1c91b7 0x137446d899f1142 0x3a2c5cd404b8096))) (q (q (w 0x2d2649e81cc91b7 0x2363b9808d1ccd 0x121c26e863f1a9d 0x30060258b9b898a) (w 0x35d407684c91495 0x1e0402584b31932 0x37ea525cc010256 0x395425c493d927a)) (q (w 0x1afc251893d0906 0x108c3a187470e92 0x35ec27284c9083e 0x1e0402584b3098a) (w 0x128e6008a4b0256 0x3b452b833b18c5 0x3cc0768ea88973 0x30042518445091e))))) (q (q (q (q (w 0x189c0da8cb48947 0x24f61d989c90d7f 0x2edc44dc7bf1135 0xab43dc8e6b01da) (w 0x295e24b8d7a9497 0x74450688c30746 0x38ac17980f30236 0x12cc1bf88f90242)) (q (w 0x131452584c90c6a 0x292e15684dd0096 0xd14507895317f9 0x2ede3e28635055a) (w 0x32417981d70ecd 0xb341208ad912a6 0x18d4156817102da 0x283449442419186))) (q (q (w 0x128a631c37d12a6 0x2edc1204a4b9496 0xf543ba42418f8a 0x7642478a0d1186) (w 0xbcc079810b03a2 0x18d41568c631182 0x1eec3ee4bb781da 0x6844b480f3155a)) (q (w 0x3b44af8bb7033a 0x4f47354bb7855a 0x13145258b491012 0x4f625184dd0096) (w 0x128e25984c91af5 0x292e51184450096 0x295a5a4c4871a9d 0x295e02584c90966)))) (q (q (q (w 0x3cc0a18d891af5 0x20442598a5794ae 0x1e8a6bac04b0992 0x361607580e5021e) (w 0x2bf400c860b1421 0x10f473f8d9504e2 0xecc6c289ed1af6 0x39407584830f46)) (q (w 0x131426e8d75019e 0x1ef43f888110966 0x4f40258c010992 0x2ab40798270887b) (w 0x3a42508ce3f1036 0x12cc6bd4d75866e 0x208c5088d749b0b 0x12c26284dd087a))) (q (q (w 0x12a09ec13d0f7a 0x3484439443d9b0a 0x2afc0fe4a11879e 0x181430b89ed0362) (w 0x1d417882f712a6 0x2c6c3d183b303ae 0x33c07280eb0906 0x24d255fc6350f7a)) (q (w 0xa2c1134935822a 0xc1c0604b1b84fe 0x120c01686ab165e 0x39d414f8e770586) (w 0x3f420743078dae 0x1f0419b8af69b0b 0x36262f0880895ef 0x89a1b8caa106e1)))))) (q (q (q (q (q (w 0x24dc3b64aa182a6 0x1db26fdc80910a2 0x362449a82b501d6 0x2024088837f11f2) (w 0x387669184829b13 0x35ec27284230e9a 0xc1c39d44e58966 0x12cc272881f0e82)) (q (w 0x39ec3cf43079cea 0x38ac73d473b8f2e 0x36ca720c36d0c6a 0x19d4352852b0466) (w 0xb0416285f7005a 0x36c07d80f718be 0x1fcc73d88269cab 0x2a5c3fa4e678f82))) (q (q (w 0x24d44c24e738f72 0x39cc720837f0bc2 0x348442445e19cce 0x26161e789c907aa) (w 0x178660084dd0bc1 0x3032741c47d1ca1 0x123c74184831c2e 0x385e6bd84450882)) (q (w 0x300409581910966 0x4f4191804b0992 0x12427245e18bc2 0x394672883f907e2) (w 0x341e41d84c51a0d 0xf546ba8e3f1065 0x144c2318d0707e2 0x13743e085e11076)))) (q (q (q (w 0x3622683c04b098a 0x137468385e1082a 0x10543f945e19802 0xd9c41d4d079012) (w 0x36ca1b3c7c1104e 0x303448c86a5064e 0x394423e83bb077a 0xb643c08d7b0882)) (q (w 0x123c07f84c90966 0x12cc6c4cd7b088a 0x1e0452584c91cea 0x12c09e85e105b2) (w 0x152e2a585fa9b67 0x1e040258db3060d 0x4f609e85e105b2 0x178631381b513f1))) (q (q (w 0x36ce1bd8375044d 0x71445082f10f7e 0x31b4455855511da 0x1114225848f01e6) (w 0x347a741c2ad0fde 0x3a0c6be4d1f8a36 0x132440584b3104a 0x3a1609e883d0096)) (q (w 0x7140ec85551155 0x123c47a80f305e2 0x12c25184450896 0x4f4405883d10ea) (w 0x23d669088aa8947 0x21d421e8e55092d 0x214c191804b0992 0x385c742813d0946))))) (q (q (q (q (w 0x3a1425188530646 0x12c26488750966 0x39d46c4443d827a 0x131442984b9104a) (w 0x1ed402584c90966 0x4f443a843d1496 0x12cc0768a56892f 0x10f452587b50992)) (q (w 0x128e09e804b10ea 0x21a4220847d1ca1 0x128c41283231af6 0x12cc264843d092e) (w 0x10f609e88750096 0x33c39e84230905 0x12c259897b1d06 0x10f445e88751016))) (q (q (w 0x125e09e883d027a 0x3942251c1531865 0x12cc6be841f0846 0x4f424b882510ea) (w 0x11f457d4a4b8096 0x131472889330766 0x2094525844110ea 0x4f421e88bd092e)) (q (w 0x184c2cc44978096 0x18941a48c0f1497 0x10f445e8c0114af 0xc1c4124c01827a) (w 0x21d421e84971802 0x20ea025c04b027a 0x3cc246413d839a 0xc1e57088fe839b)))) (q (q (q (w 0x120221ec0dd1b71 0x3cc57042ef85de 0x1fc43f987f5091a 0x23fe3758d1e892f) (w 0x17ea600c4590d31 0x33b435a85290606 0xc0e24182c30582 0x10f2607c1ad13f1)) (q (w 0x39ea619c48b009e 0x12326bdc80f0f7a 0xab41834d7d8096 0x399c39d8d7b01e6) (w 0x1e6a183ce6b1afa 0x39ac1838d0d180e 0x2ffc40643078096 0x293a603c7c1104e))) (q (q (w 0x2b8424080cf0f8e 0x125c603848d01e6 0xa1c0e6886a9b13 0x203c3de836d073e) (w 0x9026dcc497180e 0x12340798ae101da 0x301c6dc8d89098a 0x9c47364241892e)) (q (w 0x123407984f706e6 0x125e3dc87f50fe2 0x11fc5ff83bb15d5 0x2b42570c481019e) (w 0x11fc568c48b127a 0x12e2570cae117ff 0x5443b344b9898a 0x50c136802100ea)))))))) (q (q (q (q (q (q (q (w 0x24f424180cf1b1e 0x64424583d51092 0x3cc3e284c50256 0x544136493d89ee) (w 0x12e449e8d7c980f 0xc1c120849715c2 0x12c24b8d7b0096 0x39ac64c813c8483)) (q (w 0x6744b487c0827b 0x6b457e4307833e 0xc6427b8915059a 0x38a474a8251049a) (w 0x1ac40678e6b0f3a 0x11fc015848b009e 0xc1c24080b916a2 0x904485848d01e6))) (q (q (w 0x4f4025848d01e6 0x3a40788782827b 0x121c27b8d4e8483 0x4f4262863f04a3) (w 0x23dc0ec8872827b 0x203424680f30916 0x4f6735804b027a 0x143a24bcc1d0905)) (q (w 0x378401184af171e 0x125c26284f708fa 0x121c17784c9098e 0x3fc16c87810c7e) (w 0x122c686848d0202 0x399224bc04b027a 0x1e6c27b8b9907aa 0x343424584970f66)))) (q (q (q (w 0xbba09ec04b027a 0x7bc2f842ef8256 0x50c2bf85c71a36 0xf541fc883308c6) (w 0x2b6224bcbb7079e 0x8c24b87f31136 0x644067847d1bc2 0xc1c262804f0256)) (q (w 0x3b444d449781e6 0x12e618387f315b2 0x18c42ea857b0abd 0x31ec4198ab1141a) (w 0x2edc4f983d5036a 0x3b425c8307079e 0x131407984970906 0x12e664583f8892f))) (q (q (w 0x13dc0a180671c32 0x1314095819101da 0x118c414489b898e 0x3cc0a1806707f2) (w 0x3fc079889a9053 0xbbc246848b092e 0x31b415a87a2892f 0x257c0a1887300f2)) (q (w 0x226e3f8880d157e 0x1e403a81510f45 0x242e3de814304da 0x120c35580230971) (w 0x6441e88e191c12 0x13dc26384c50256 0xbbc24b889b01fe 0x1234079848b009e))))) (q (q (q (q (w 0xecc61889f285df 0x12e62bd853c892f 0x24244cf85a70ffd 0x189427b8271132a) (w 0x22a244dc7b91012 0x6d41ea8ab10972 0x12e61d986a10c4e 0x189433c84f71d19)) (q (w 0x122c067889b0972 0x1234079848108fe 0x226e025813d05de 0x147c49ec8730915) (w 0x6c431185b50a7e 0x1fc423f83b313da 0x21cc3188afd1046 0x3cc24584f704e2))) (q (q (w 0xbbc44d87bd091a 0x236a44dc04b027a 0x236e3dc880909ee 0x131446d84b91051) (w 0x12342458c9901da 0x226c025813d05de 0x20a61388d748973 0x208c24680f309ee)) (q (w 0x226c26284b90f7a 0x4f6025813d05de 0x131c2fd85291b89 0x1204241848b0cde) (w 0x3862177c9190582 0x219c16084830546 0x226e1908dde8973 0x94239dc0db0e75)))) (q (q (q (w 0x94631f8481098a 0x1cee09e8e6b0e76 0xc8c433872b0699 0x13c06d843c869b) (w 0x4f4025848d0916 0x25a631188ee91b7 0x2afe3508d211151 0xd32128c8db04a1)) (q (w 0x13dc31f84870556 0x123412880ff0916 0xd36025813d0e76 0x1ecc39dc4d91051) (w 0x13dc3cb80f3069a 0x12c1288d0d091a 0x21243ee8a9684a3 0x38244cf8e0b1a42))) (q (q (w 0xf541e883d70d56 0x122c0958191079e 0x3540258e671ce6 0xd36128813d01ba) (w 0x27c0b884d70031 0xe7411382810476 0x117c197815302aa 0x24e413881830d3e)) (q (w 0x1ee43fa84f706e6 0x377432885fa8477 0x382423f899f1c32 0x1aac24583d11053) (w 0x12c1a6829f1cea 0x37406a812b0322 0x31b21a6c251027a 0x1fac73d48db856a)))))) (q (q (q (q (q (w 0x38fc6ba49399cfa 0x214442484f709b2 0x122c1ea89390f8a 0xd3424680f30476) (w 0x122a11dc04b019e 0x39cc7208483130a 0xa1c1cf434d9cce 0x12c1a6493986da)) (q (w 0xa7c177434d8476 0x64409e804b069a 0xbbe11d82510256 0x1fd43f983711011) (w 0x13143118da8869b 0x214432d848114e2 0x3cc183886b1272 0xc1e1a68367091a))) (q (q (w 0xb411883030a81 0x246416084810906 0xa7c73a848d01fe 0x12c11d82ef060e) (w 0x9440958191027a 0xbbe704847e8477 0x37435583d11c32 0xc8c43384b901aa)) (q (w 0xc1e027812b0322 0x20241a6c4f70e75 0xa2c2f543678f72 0x373c1b8c57f0b8e) (w 0x18c43f5827115fa 0x6c465a44b989ee 0x23c41d986a118b2 0x131426884d708fe)))) (q (q (q (w 0x1fac1388afd0972 0xf54454863109ee 0xd444d444b981e6 0x31f239dc1cf0dfa) (w 0xf541a687dd09ee 0xc1c1b384b90cb6 0x123424580cf01e6 0x94409e804b0476)) (q (w 0x12e600c8e7086cf 0x123424583071a0d 0x4f4128823b0096 0x24e655f883a90d7) (w 0x30346c3831912d1 0xeec49c84c50322 0x13c1e7812b07aa 0xc1c43584830902))) (q (q (w 0x944025848d0916 0x21ae09e823b06ce 0xc0c01683210a81 0xa7c07f89190582) (w 0xd9c240848310d6 0x1234245804f060e 0x94409581910476 0x89a09ec04b027a)) (q (w 0xf54455423b86c6 0x1fbc73c882484a3 0xc0e09e88531016 0x31b430b857f10b5) (w 0xf3c1ea88ab06c7 0xd9e41e848b1016 0x21d406e86ab1051 0xf4407f8e75053e))))) (q (q (q (q (w 0x123407983670916 0x20a609e804b0606 0x120c24084c71c31 0xd9c07f848b1052) (w 0x12c24680f310ea 0x2b5c5764367827a 0xeec2a048299d12 0xb04241802d0462)) (q (w 0xa7c73a80ff1232 0x22f44be8829107a 0xc0c24680f306ce 0x21d4405804b10a6) (w 0x2ba181c13d0fde 0x31b41284367812e 0x202c0798825055a 0x12342458d0d107a))) (q (q (w 0x24ca128c13d0096 0x15061e783d511ea 0x122c12880db0906 0x12c3da8d0d107a) (w 0x31b2128c13d1016 0x2c6c2f94829855a 0x15fc2ce816d0666 0xa4231853302a2)) (q (w 0x267c44083f9098a 0x2f2c450893316ba 0x19c03c80750ede 0xf541e888ab0286) (w 0x3cc05c848b009e 0x1fbc43a804b091a 0x33c09e880b04a2 0x22f452b825090d7)))) (q (q (q (w 0x22aa435c13d10d6 0xecc1ea89330d7e 0x202c02584830916 0x89a435c86b027a) (w 0x934440c337154a 0x169c450889b0e76 0x1fbc4058bb90b5e 0x22f426c88ab053e)) (q (w 0x33c12883d5060e 0x37435486eb0d62 0xc0c246848b009e 0x209406a88750096) (w 0x4ac619813d10d6 0x21ac412848d04a2 0x22f239dc04b027a 0x246418381a30e5e))) (q (q (w 0x22ac41e857b0a3e 0xecc1ea85411266 0x1234245873b0906 0xc0c128886b104a) (w 0x12e025813d1016 0x2cbc09ec255039d 0x366c5fc42519b02 0x131451f8993160e)) (q (w 0x2ab41288e1908fe 0x196426f80cf091e 0x39ac26e8c350fe6 0x284c379864f1b06) (w 0xfd2181c7f70096 0x1ad40338541877a 0x3cc24480b90286 0x33c3fb8a130606))))))) (q (q (q (q (q (q (w 0x12c61a87f30cb2 0x366a181ce6b09ba 0xb6c26385fb1326 0x200456787f318ca) (w 0x122c1a780f307aa 0xc0c6c18695091a 0x33c16b88090c9e 0xc0e02587b90fee)) (q (w 0x1ad407f8aad04a1 0x30d437887f30cb2 0x137426f8725080e 0x22cc40046f18fee) (w 0x3b416b472f87aa 0x3fc70c84c71012 0x122c079872f0fe6 0x108c1de86f1091a))) (q (q (w 0x376c18184830902 0x1ee473587f50fe2 0x2142181c04b0fee 0x3862378c82712f6) (w 0x1e5c73c472f81fe 0x21ae0ec8c928e77 0x138426f83a708a1 0x1cec06c80d31b06)) (q (w 0x114602583030c9e 0x2d94459ce2d1425 0x1cec06c8451091e 0x1d9a228c04b0606) (w 0x2a7408d8a0f1186 0x1ad442480431052 0x34c06c82ad0b16 0x20fc3cf88271426)))) (q (q (q (w 0x23d6025830308a2 0x211a49cc4a302d9 0x17e41738a3119a2 0x1ad455a8051053a) (w 0x3f451180d301b2 0x1c9c50984510f3e 0x138418180cf11ea 0x1146025864f1b06)) (q (w 0x1a9a47ac7c11cf1 0xc0c19d88f5052a 0x23d60a98ca88d4f 0xc0c3538d850e75) (w 0x484566496988a2 0x54c0a882270ece 0x2454461816d035a 0x162a4bec7c5059a))) (q (q (w 0x16846d188490552 0x19d41268a9d1666 0xf144be8319141e 0xe9432787c7108e) (w 0x3882154c2ad098a 0x283c113897d835a 0xbdc178837b06ea 0x3c43b381d70242)) (q (w 0x209c15682a901d2 0x25a43e2879f1b0a 0x120c24083a51426 0x193c6c1830308a2) (w 0x23d40b642a98096 0x22cc2e086b488a3 0x204450980d301b2 0x25a6154804b0f36))))) (q (q (q (q (w 0xcbc19f827d15cd 0x1e8a4c9c7bd130b 0x5bc0c180370186 0xe5c49c828711ea) (w 0x203449b836b1326 0x25a42408d85098a 0xaa43de880f0f36 0x242154c4dd0606)) (q (w 0x5a41cb84370526 0x10de47a88eb08a2 0xb340cd81ad0366 0x24e606788f58676) (w 0x25a61a48a4b05a1 0x33c49c88510c4a 0x264e6af87b29273 0xab4615811b1bf5))) (q (q (w 0x6b40d982d71076 0xb5e16689150336 0x46c2fe89f71bf5 0x7441568be905e6) (w 0xcf4536883b06d2 0x264c6c282d785ae 0x28c66af883a93ef 0x357c51fca6b113d)) (q (w 0x2dac3f54a4b8bc2 0x30c6fd4a978336 0x245c0e88be91a5e 0x357c525832d14da) (w 0x24e44fb8a31152e 0x264c6c283030552 0x27de18182a91272 0xbc4090811b0ecd)))) (q (q (q (w 0x250c4ca81d106f6 0x28c631287c515de 0x60a525c1d71cb9 0x292c3b380c3018a) (w 0x27e459181ad1b66 0x28c41a482ad0f8a 0x21443128d85104e 0xc0c49c89f70f3e)) (q (w 0x208a49cc2a909ba 0x18fc243893913ba 0x152a154c2a909ba 0xb8c172868d06ba) (w 0x1c4c70488a48a97 0x2e439d80d90d56 0x111c246804f074e 0x12c245864f0d22))) (q (q (w 0x24e4686873a9273 0xb5e06782d68e77 0xb5c49ccd0d1325 0xb5e18182a90e76) (w 0x2ccc2fd85470325 0x1a445b78bc1060a 0xe9410543058c9e 0x1cbc2458691088e)) (q (w 0xe942238725060a 0x131c241848b0d22 0x2314240848d0992 0x1a9a105c04b0c9e) (w 0xc0c16b820b1272 0x283c48a42d78552 0x3cc17888c103a2 0x1bc4462848d069e)))))) (q (q (q (q (q (w 0x1a9e6868827019e 0x7440628317044d 0x28c52582f10ece 0x27e459181ad1b66) (w 0x28c431282ad0f8a 0x1bc66d98950818b 0x3cc0628347132a 0x82c42887c5091a)) (q (w 0x1e7c68688270d4e 0xaa4181804b05ae 0x1c4c44788a4818b 0x38b46c186ab0916) (w 0x2044327848d01f6 0xe5441142d79a1a 0x34c06c82d7068f 0x3434406880f0f7a))) (q (q (w 0x82c1a342d78f36 0x1e6c686880d05ae 0xaa406287bd101e 0x123a062c3030096) (w 0x1ad407f82a71b42 0x23d2154c3bd0776 0xb5e062830301da 0x3b43e389c90e29)) (q (w 0x209c08888291092 0x27ec2b043478256 0x1a4c2bf81530b72 0x146c68e884902da) (w 0x14c426285a10a32 0x211c4e4899f0a66 0x245463d81a3035a 0x193c0958191059a)))) (q (q (q (w 0x1c4e03a8cc88d4f 0x212238ac109180d 0x1d9c03c8ae31402 0x283c26287130e2a) (w 0x137435383191302 0x360c3e284e109be 0x3b402583470c9e 0x6cc1588766868f)) (q (w 0xd24353c2cd05a2 0xd1c42886250e26 0x31418182d701da 0x7440ec81f6868f) (w 0x44469683970286 0x290422841f786d6 0x17ec6cd899f098a 0x1e8c01086b5054e))) (q (q (w 0x6440798109091e 0x196438987bd0256 0x242a228c1f7101a 0xef4397c47f098a) (w 0x1e43d180b70d56 0x203432c84510286 0x1c4c095819103ee 0x284c6c18729130a)) (q (w 0x137409581910c9e 0x203c3de84e109be 0xd1c02580c50606 0xe8414388ea83ef) (w 0x245c57344518736 0x114439dc3410662 0x24dc154880c911f 0x3ac07287a30086))))) (q (q (q (q (w 0x33c5098d830906 0x223c411864f03ee 0x137c1a387bd101e 0x4ac0c883030096) (w 0xda411d41f7818a 0xf5412e8bb08477 0x122c6ed89010e4a 0x23145ff8d83098e)) (q (w 0x7dc09581910c9e 0xb5c18180c50096 0x1d40e681428553 0x21441a486250d4e) (w 0x3140fb82d70552 0x2b4424142a98606 0xc0c16b82a9019e 0x7ec2b142a983ee))) (q (q (w 0xd3c2dc839711a2 0x208a0fdc8c51202 0x1ef40fd82d7911e 0xd1e263898c83f7) (w 0x24044c08d8304ba 0x4ac0c8864f118a 0xf540258ddb018a 0xc6416b81f70916)) (q (w 0x122c1e7887303f6 0x1ef424680f30286 0xc0c06281f7101e 0x17aa062c2a90096) (w 0x7ee40c86ef0b0a 0x314067820b05ad 0x7dc15487bd101e 0x8435a40c58606)))) (q (q (q (w 0x4243f9875304a2 0x1bcc3fb810f0222 0xeec0508c2c83ef 0x189c0f087ff00fe) (w 0x1ee415689b105ee 0x24543278d8309be 0x50c55180671002 0x2ab424783d703ee)) (q (w 0x39ac02587f71426 0x367c70182e680ff 0xf5c03f87f306ae 0x284c379848f155a) (w 0x1aaa03fc04b0fee 0xa743f98ab501fe 0x189c105c2d11362 0xfd41dd83bd0ffe))) (q (q (w 0x3cc244814300ce 0x39ac3dc891500fe 0x13843278d830e52 0x1fe3fb804b09be) (w 0x1fca154c6391599 0x73c0fb82a912fe 0x123c55683d71002 0x2b4a0fbc24d0de6)) (q (w 0x327c1c687f3069e 0xeec2348b7504f2 0x50c03383f507ee 0x9340fb80f30912) (w 0x1fc18c8981141a 0x284c6c187090e66 0x13743dc87f70c9e 0x39ac02584e109be))))))))) (q (q (q (q (q (q (q (q (w 0xab466e87f280ff 0x1894025894f053a 0x82a0fbc07f1012 0x3cc3dc87f7122a) (w 0x2b5424f87f28417 0x101c394820b132a 0x19c1fa83b5077a 0x7dc07984890286)) (q (w 0x1fdc03f88090c4a 0x138426f84dd0f72 0x39ac076804b1cd6 0x73c3798ba080ff) (w 0x153412c805103ef 0x82e2478d9f05ce 0xef4241802307e9 0xaa626c871484f3))) (q (q (w 0x1cf216bc3bd136d 0x11fc1f88303883e 0x1fe03f80c486d3 0x23141a78acf1831) (w 0x26c431c8c18893f 0x1fcc24f88090c4a 0x9640fb449f8f72 0x1a5c71284470a9a)) (q (w 0x1234245804f06ae 0x3b424f41f78096 0x123424580f303ee 0x12c0628e6b00fe) (w 0x36cc2fe8bfc80ff 0x230c0dc82d3141a 0x1ad224fc2ad0366 0x103c353c0d301b2)))) (q (q (q (w 0xe9c509879d07ae 0x1e0a452c04b091e 0x1a9c468c797093e 0xfbc6fa88d091eb) (w 0xf5c47a84831c32 0xe9c50984df00fe 0x48408d804b091e 0xa460243ef914a)) (q (w 0x1eac28d85310a5a 0x1a9c53548d18f52 0xf5c3d5889711eb 0x22943e38829155a) (w 0xe9c509807f07de 0x2a621f7c04b091e 0x6404648a58692 0xfe4037877f08da))) (q (q (w 0x106c20f815502a2 0x11fc287816d02e2 0x386426c8349080e 0x137c26e80d30d4e) (w 0x12c3ce83a709c2 0x18fc24384af07ae 0x123c3ce883b081e 0x254408d8782811b)) (q (w 0x28544ca8db31496 0x1ecc3128aef1286 0x22a249cc2ad0f2e 0x2616414894f92f6) (w 0xe4a4c9c97b113d 0x6a409982310456 0x1b7c20f8b6d07f2 0x1a9c352847f080e))))) (q (q (q (q (w 0x3641eb8e191326 0xe9c27084df01a6 0x1fc02589390f8e 0x23449c840f018a) (w 0x23603f848f07de 0x1a9c1f7c2d70905 0x12c27084df1426 0x26de07d80f70f02)) (q (w 0x166a4fbcb711075 0x20ec4fb8831036a 0x1e0426c834905ae 0x3dc07d89b71076) (w 0x138426f807f0f3a 0x23424dbc08d0096 0x1ea450983bb0dce 0x22ca4fbc04b0322))) (q (q (w 0x27dc09780d919a6 0x3cc41487c70096 0x27de03f89b7011a 0x1ea43d587a11a3d) (w 0xb340a9890c941f 0x2bac56a8a0d02da 0x283c45983c5121b 0x13141d28a130de6)) (q (w 0x13744fb84810906 0x20a43e384890096 0x1fc4db808d01e6 0xe3c18086fa93ef) (w 0x1bac347868b0bf6 0x253c6f788ed0a36 0x3dc244812d1326 0x1bee1d282d68603)))) (q (q (q (w 0x3ec180894f8906 0x20a44fb893901ee 0x23407989b70f8e 0x138426f807f018a) (w 0x1384105408d8096 0x327a105c04b06ae 0x14cc2a186711bc6 0x327a180c7a911a2)) (q (w 0x193c1928675045e 0x24e62de8b7491a3 0xa741268a0d05a9 0x64c32985fb1b46) (w 0x148431381b51272 0xac014847f0602 0x241c07e879700fe 0x2cbc50986b50dce))) (q (q (w 0x1da4105810106ae 0x137c3278d830e4a 0x234468872709c2 0x137c1f7804b018a) (w 0xd5c597872709c2 0x31410581010096 0x107c1f84301811a 0x137c16b836891a3)) (q (w 0xd5c597872709c2 0xc0402581010912 0x23604680c50416 0x36cc17b8a0d12f9) (w 0x292c0eb812115aa 0x1e5c3ce8241055a 0x3dc07d82d68603 0x137c26e8301081e)))))) (q (q (q (q (q (w 0x33c24183a509c2 0x40416b43018096 0xc041ab820b165e 0x2340678483074a) (w 0x138426f807f018a 0xeec2d1408d8096 0x1d7423e8d991372 0xc063278d830e4a)) (q (w 0x1e44618a011419 0x20cc38987150ee6 0x1dd21b4c4dd0f82 0x15a23aec7dd093e) (w 0x18e40ec82f313fa 0x2ec2fd85190eba 0x1dd23aec2ad016e 0x20a249cc7dd0e2a))) (q (q (w 0x37c01089390222 0x2ab41b4895f0eba 0x193c26e848f079e 0x406f43698256) (w 0x13141b480b90206 0x137c03f830108fe 0x284c36886c709c2 0x314046812b0322)) (q (w 0x44448643698096 0x1c523aec3bb092e 0x13143ae490d8036 0x13741b484810906) (w 0x20ea1b4c08d00fe 0x50c088875d914a 0x1cf420f83f900ce 0xfd2452c12b0322)))) (q (q (q (w 0x24e61eb848f008a 0x138426f847d1149 0x25f61b4808d0096 0xeec24b8c311325) (w 0x11fc1d9836900fe 0x26544a1449792fa 0x1f1c350862515aa 0x25f61dd811115d6)) (q (w 0x15ec0a18e231065 0x2ac43b9853d00f2 0x1c4c31381b51796 0x25f61d9897d13e6) (w 0x120a4c9cdb31a59 0x13741b4849712fa 0x234076807f011a 0x9e46c7848286d3))) (q (q (w 0x12c1ab8b2f05ae 0x82c2448101018a 0x4ac0c883690417 0x31426f84e1011a) (w 0x38245d1408d8096 0x231408183590d96 0x13c1d38b730c9e 0xda6025848d0916)) (q (w 0x322424bc25d0b85 0x22943a783fd1b3a 0xef436686d108fe 0x13c1d386c90206) (w 0x2e41b4848b07aa 0x4ac0258ddb091a 0x3682081c0c5011a 0x1b2e1d3864f098e))))) (q (q (q (q (w 0x1e43b987c70ea9 0x1b2405b81430e26 0x13c1d3812b01e6 0x40c24183bd0776) (w 0x1fc046848d0916 0x364716410381da 0x360c1b484c7080e 0x11fc24583a70c9e)) (q (w 0x12c24684830172 0x33c4c2875c86d3 0x1eaa366c0f30906 0x1b32368c79d1052) (w 0x122c24683d506d2 0xd92366c04b1bb6 0x38b43828365832e 0x3dc1de83bb1c32))) (q (q (w 0x1fc1ea86d10d9a 0x13c1d380f316e6 0x314046848d0916 0xda203fc1030096) (w 0x12c2458901088e 0x40e28d84bc81ef 0x31404681f700fd 0x1fc4088890a80ff)) (q (w 0x18fc2438d4f101a 0x120c067807f09ba 0x2c62046c47f098a 0x206c5b086ef0a32) (w 0xb5c70c8c6d091e 0x188c3d180b7056a 0x50c4af882300f2 0x204406280cf0602)))) (q (q (q (w 0x27b41d984e109be 0x12c40681110776 0x2de046807f0fe2 0x1e8c49a8e7f1b65) (w 0x1ef448580eb01ca 0x2dc24084c50222 0x137440687f113da 0x2de04683b300fe)) (q (w 0x101c5088e2d091d 0x20441de83b513da 0x138404680b70f36 0x12c3f8880d09be) (w 0x17d434a408d80fe 0xa41788531069e 0x28446f081d91032 0x20343f8881110e6))) (q (q (w 0x122c02780f300fe 0x12c046848d0906 0x14642b440b78256 0x19546ce85fb0b72) (w 0x107c31c81d9188e 0xf3c40883f910e6 0x1c143a0881f0916 0x1e6c06c812f0d4e)) (q (w 0x11fc07b80b9016e 0x20343f888110906 0x122c0278b7300fe 0x12c062808d091a) (w 0x2dc50889ec816f 0x1fc4406808d0916 0x1384105408d80fe 0x204404681f709be))))))) (q (q (q (q (q (q (w 0x1fe02580c500fe 0x107c1fc80671a1d 0x24e424180cf0016 0x4ac02584df00fe) (w 0x22a43ee8394811b 0x76c57b40b79092 0x17742b140c583aa 0x144c2bf8bb901d7)) (q (w 0x223c41340f78f82 0x20cc06280f68417 0x123c556883b079e 0x2c067843d0992) (w 0x137403f89390906 0x23409584c509be 0x23623f804b1736 0xe32062c233057d))) (q (q (w 0x144a07bc6931bc6 0x12641fc430188d6 0x33c49c800b083e 0x1fcc088848308fe) (w 0x1fc04680a91cd6 0x6aa005c04b09be 0xc8c16286750466 0x36cc4f58226811b)) (q (w 0x1f145388e7f06d3 0x60a24ccad507ba 0x1262251c32f0946 0x1fc025864f011a) (w 0xef4088847d0766 0x39fc11344998776 0x1b9c24c873c897b 0x138426f8423080e)))) (q (q (q (w 0x137400583a50096 0x1b365a7838c8933 0x26e4292c5251bad 0xc9c18f85fb1b06) (w 0x193c4c084810572 0x1b461d2807f0096 0x39fc0a88db30305 0x144c26c86a10eda)) (q (w 0x1c164af81110766 0x66c3f583090fb1 0x118c03c83b30e0a 0x330c70c806707ee) (w 0x1fc24080cf01aa 0x1c161dd8111074a 0x1d3e0cd83090fd5 0x126436884dd0e09))) (q (q (w 0x12c26f84e10016 0x137c211873c8933 0x1b4602583a509c2 0xe9470c82a30d95) (w 0x3a0441346cb8776 0x1f041de83bb011a 0xe9450986e70c9e 0x11f424c807f0096)) (q (w 0x14942fd47058016 0x26e469882b9063e 0x1c14292c9810902 0x137c03f864f1b06) (w 0x12c00583a509c2 0x1c142118e4c8e0b 0x12c00583a509be 0x82e3e0820a8ebb))))) (q (q (q (q (w 0x10c3b981b70611 0x138426f82d713e6 0x35400583a50766 0x33c26e807f0552) (w 0x1c1441d875d0902 0xaa624c87c10096 0x1e7c1b58ad50945 0x123c07988b30f2e)) (q (w 0xef41dd86cb011a 0x193c6c184df09ba 0x11f41d28a130dce 0x8cc0168e9a811b) (w 0x12661918675058a 0x1fc00582a90119 0x138426f85250096 0x193c6c1800b074a))) (q (q (w 0x2a046c07f0096 0x2772251c08d0da2 0x1ecc26e863f090e 0xaa403f84a30fae) (w 0xaac3eb408d811a 0x121c154808d0f3a 0x23626e807f0c7e 0x5443a98c29044d)) (q (w 0x61c0c1805b02a6 0x2b541b5832f05e2 0x131423e84990fea 0x14943f981110f72) (w 0x193c6c18a130dce 0x138426f84dd00fe 0x12c735800b074a 0x2bb41cd405b811a)))) (q (q (q (w 0x11464583f68553 0x136416b8e19091e 0x2024368848101aa 0x2c1d2808d00b6) (w 0x12c26e84df09c2 0x1aac704400b80fe 0x120c23f80d501ba 0xc1424c835e808b)) (q (w 0x1c2439286e30e22 0x360c23e84c71c12 0x111c022825d0c9e 0x1cac245804f1202) (w 0x35406e8db080b7 0x26042408d3116de 0x2404027825d00b6 0x2314395848d0916))) (q (q (w 0x2c03f804b0c9e 0x21241ca88a880b7 0x1b22046c1d9033a 0x36c06a80dd009e) (w 0x1cac24684830916 0x3182155c00b00fe 0x1b2419082a30dfe 0x13341ac8655181a)) (q (w 0x13c21183a51996 0xf541dd83bd16e6 0x23432a8cfe860b 0x38d2046c3a5099a) (w 0x33142c285a70c46 0x38b45d08d9c8933 0x332c18284cd06b2 0xf541de8423074a)))))) (q (q (q (q (q (w 0x1234245804b1bb6 0x232182c07f0016 0x23624580f307aa 0x128e37a871106bd) (w 0x12c24683050119 0x236155805b0016 0x20ec15583050415 0x123202dc05b011a)) (q (w 0x12043eb800b1866 0x120a02dc07f00b6 0x1fc1838305087a 0x122c0278e6b0152) (w 0x236005805b091a 0x360c02284c70d95 0x2022022cddb0c9e 0x2343fa80451536))) (q (q (w 0x1ee43fb807f0096 0x1234245804f0fe6 0x1202046c00b00b6 0x2a403f808d087a) (w 0x16c246848b009e 0x8c40d5400b8016 0x65c15e8dde80b7 0xd6c37a8a7b0bf6)) (q (w 0x1bac37982550d1a 0xf542a582e505c6 0xb643c0829f0912 0x2344203408d89c2) (w 0x9e407f86b505ae 0x1e0473a808d091e 0x137c03f800b05b2 0x170a046c04b09c2)))) (q (q (q (w 0x1cf46448d9d06ba 0x2a63b582d90f02 0x82e4d48e030d2d 0x1be4055822d03c9) (w 0x82c1ae835b0126 0x107c21483f900e2 0x1ae4375818d0152 0x1a9435486bb0db2)) (q (w 0x120c06e8e770d56 0xf546ed81f7053e 0x39d4245804b008a 0x1e0403f848d01fe) (w 0xd92022c00b05b2 0xef41dd82d70d6a 0x376c1ea804500e3 0x1e0473a829f0096))) (q (q (w 0x123407f848b05b2 0x2c686800b00fe 0x138416b4045811a 0x39d423f804b09be) (w 0x120406a82d90f02 0x23603f800b008a 0x12040468d030915 0x39d414f804508fe)) (q (w 0x1fc02582d90f02 0xd3c435400b8016 0x164c6ad86931146 0x228a022c5910b1e) (w 0x163c0e281d90aa2 0x27c444c404b8b22 0x356c4518d2100ff 0x200c2c8858f0b1a))))) (q (q (q (q (w 0x1afc44c408d8016 0x163c6ad88a30776 0xecc00588030b22 0x22640678cce8127) (w 0x2262054cb930906 0x24c5c980a90c4e 0x16442c985fb053a 0x24e005881d1006)) (q (w 0x356c0468a510b2d 0x12c14e858f008a 0x164c2fd829f106a 0x2c40180930b22) (w 0x29fc13e832e8017 0x180c35b40459d12 0x21bc50681511286 0x50c25680791042))) (q (q (w 0x257c0888ad5028e 0x24e0888146811b 0x66c3de899d0fcd 0x2ff2046c08d0153) (w 0xb4450a8a0d1b66 0x2ae156862f0c42 0x636090811b10dd 0x6b448a8db31181)) (q (w 0x63456a8a0d059a 0x2ea20f2c49f0156 0x22c0b58169098a 0x18bc1798db302ea) (w 0x22e090811b0f46 0x3cc04581d90801 0x22e00588210152 0x3ec09782d707e9)))) (q (q (q (w 0x137c1ea81758802 0x206c069881109c2 0x2343cd808b18da 0x33c05484dd03ca) (w 0x1f6c2b2408b8016 0x5d213cc58103ef 0x138426f8a6310e6 0x2c41080d31022)) (q (w 0x7943cd808b0c0a 0x33c26e808d0152 0x27b41f8408b8016 0x16042c3846310e6) (w 0x247426c8cf50a26 0x2a40f288211046 0x1374067808b0016 0x206c43985548117))) (q (q (w 0x319c1798581038a 0x1a7c2ff86130b72 0x2094317837f0d3a 0x23605481e51042) (w 0x21bc11380c9062d 0xb3446185ff035a 0x7440eb8a0d1286 0x18d463188c105e6)) (q (w 0x22aa064c2ad1176 0x3cc1be8aad14c6 0x28340e88acd05e6 0x324317862105a2) (w 0x1592064c00b055a 0x1604200417594ee 0x236005808c8557 0x22e067808b09ba)))))))) (q (q (q (q (q (w 0x2b344608a0d1a21 0x28543788a0c857b 0x135c15e85fd122a 0x63427a84eb1082) (w 0xab4054849f03ca 0xb5e00580cf057b 0x2aa182c8bf114d 0x26c2055c00b0152)) (q (w 0xc1e3178621039a 0x2c06780a905ae 0x3ec35842d78116 0x8a40ec86fd0802) (w 0xd641a98de505e2 0x3644628811069e 0x734653879b01a6 0x208404580cf0152))) (q (q (w 0x24f20e6c00b05ae 0x73448e8cf50b02 0x2c16b88210116 0x32606780c88117) (w 0x209406784f70119 0x7362ae881a811b 0x2a404580c90119 0x792045c00b019e)) (q (w 0x30aa046c4dd019e 0x245446181ad031a 0x213c156833b059a 0x2a40468307019e) (w 0x8d4194408d819e 0x203a0f2c25d0193 0x33c054808d008a 0xaf2022c00b0116)))) (q (q (q (w 0x2834607408b8016 0x17f4046c37b1b66 0x75c0c682f705e2 0x22c07480f110de) (w 0x22e00587e7055a 0x28340e8808d05e5 0xaf6310862f055a 0xaf45318aad0fb9)) (q (w 0x1dd215ec0f30c42 0x1d5417981d91b82 0x68c31781211b66 0x17845e381ad055a) (w 0x3a407882bd1602 0x2ae04586210156 0x2c0c17b819d0119 0x188431782ad0156))) (q (q (w 0x2ab4454408b8116 0x2ae28c8c08811b 0xaf60058d4b1041 0xa2c16bcdf30409) (w 0x216c1378459044e 0x185c178858111aa 0xc1e31782f70566 0x2c410861f1505)) (q (w 0xaf604582bc862f 0xaf2194c0210d61 0x1160458045062e 0x2872045c5811381) (w 0x2ab445342bd8362 0x9fc0fe81d5062f 0x6cc4618079141a 0x1f9c084810f10de))))) (q (q (w 0x15fc18b436581e6 0x1bc3c7441f8016 0x10f6262899e8853 0x390a24fc0f3083d) (w 0x229c2b285610b92 0x17f40798487155a 0x127c17381c50c02 0x2c41c835701e6)) (q (w 0x424087886e899b 0x152e59a82cc8a4b 0x230c0d682cb086d 0x1f9c19d854b0676) (w 0x133442783bb0016 0x2cb8016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,991299),(5,66527433515093),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(23,936845489248256133),(24,32040223829836485148057604),(30,14965989398),(34,55314591724304939516338228),(37,824251651749404776),(45,1315106070867517444),(50,7305658333200229924999),(56,21103644621068987125300122600188559366),(63,8412201745202163761237),(69,136905574113449),(70,1135033558256771094),(73,118759537975444),(81,76473819180403598646591638),(84,824248351939559476),(85,1076485112491466790),(86,792728651904909447),(91,8486326525555257425984),(94,155037179535383),(96,3209981194294503047187),(98,490925348289396781),(100,32947139582506186584784942),(117,8744801653059497803942),(123,906210496653136089734894305340),(129,468430992874053709),(130,1744450652739608897723787269685252),(139,9371914347487110922366),(142,14429888659),(158,1324114369768120326),(186,609136625549358419929361334407),(189,7674705805214861066376),(198,1116993323036344440),(200,548888),(201,222108194734179),(202,218259904036963),(203,224307217989731),(204,14765719759),(212,1315079681447600132),(213,1315106069726666756),(220,12148121733),(223,887308094182588581),(224,9335165015761937146024),(225,1026919682631049348),(230,1148554806257565748),(231,1324114368627269638),(241,819750800968704134),(242,274855635860936928313903366196),(243,1035923583082487942),(244,1035927981531652230),(248,69827377856572),(250,554003234286264358),(251,74357498236005668575559814),(253,71937727887663422805671988),(261,727947130258135529607255203846),(265,1806001728584532012),(269,92919001432197),(272,468430992672546863),(274,105014568083509),(275,102266259734690),(285,869299743725289634),(286,5132016672759906699228910445674646),(288,815235105438089240),(289,9335079442970970595496),(296,10847144930335655092230),(299,30239925592079),(301,53880298102834),(310,8191345249715840270484),(312,140202632142998),(316,616568497025439369822693802118),(320,869296994543485073),(326,14647012062339038109700),(332,106115624304785),(333,7084401001952498221200),(340,1139516821348925602),(341,75264229264489862274646038),(350,9335097462319832473769),(355,119989023840511190087385094),(357,337600819284788602045787981924125343670357),(358,103366241058964),(363,70125593671962976278880422),(373,91813382119446),(375,119688268305295010664316994),(376,104465886920854),(380,382835107532316694),(384,14899970255),(385,37480611536681379645997122),(386,1117019159478911063),(387,616563962926232836933973983382),(388,1139536612960837796),(389,4612176961917619044372),(395,1117019159478853654),(404,1824030971037630470),(405,37480611392548597437677612),(407,106115557081250),(411,139100905914530),(412,12953493677),(419,20771439044079435217917081348699865134),(422,140204712411286),(432,38085074315869460290191404),(433,1040440377856041110),(434,74960079298654151489028183),(435,936844939492425864),(436,8191178623127905386646),(440,1148547662855119017),(443,1148544910854791304),(458,1139516820879122594),(460,106115624304809),(465,80273342496835),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(480,563000534983155748),(481,4095641094161963606038),(483,11953940565911115702276),(485,13691822212),(486,15302434948),(494,12953510057),(495,12027736550504854511622),(500,8781695131860396802182),(501,126457663250566),(503,262470492295739757021829939206),(512,1035926876180611094),(515,15053020595190753755202),(517,923326993851793540),(519,391859898503315476),(520,932334193106534532),(522,17114833079),(523,986377388634980484),(524,119860593524899),(527,74961997760010874952261654),(532,1116971880478351369),(539,58337607546889627984101508),(542,14831886421),(548,38387453479846891496267846),(550,9335174031760238092514),(552,106115489931426),(554,999914030134444182),(555,14966907031),(584,56631157776406),(585,2109625644049131934423140899274756),(587,1648378493358686271),(588,1139536614571671721),(590,999917878962077846),(591,74961997760036714616381525),(593,32038895686787773938122796),(603,32039965692530637859733531),(604,119860593524904),(606,8449491593552198967458),(607,118761216073925),(617,1139532215585275928),(626,2555846082063858667129638861840390),(646,1148538865755807952),(654,216060880781411),(658,1116976830361927800),(666,626473226745188906012513837234),(669,1062977070777794724),(672,468421095188398085),(677,846776246754517060),(683,311994441502525245713119985710),(684,131407277514886),(685,1652879341253935148),(686,17114800359),(689,1071984270166769830),(691,17114800357),(709,123616465476724470424158212),(714,52232909922372),(716,139105000128693),(717,139100368961684),(721,1639370194458083372),(722,37480722203628425615786028),(731,1135037413527748780),(736,5838651399),(737,1648378493358686254),(738,1648386740299874350),(749,1144045712428351662),(752,1031427681043259561),(753,1076475222860218556),(798,90713736257586),(800,136905574121687),(802,140204444647640),(803,9187586568371612352681),(804,16712007896),(805,12950091770787864870978),(809,68726053888055),(812,5838921735),(819,1144052860663316671),(822,144296838723723622877905568947629688242180),(828,134152566628500),(833,139104060407996),(835,382838957366747161),(847,140203706269886),(848,1135032458745126981),(850,1751936540138848260),(851,15089819494548301324294),(852,1769950938648330244),(853,1787965337157812228),(854,9187541525778134745284),(855,1751958533056086060),(856,1823994134176776196),(857,3318039),(858,1842008532686258180),(863,1040457421158785193),(864,3252501),(866,3318037),(867,3350805),(870,4686022469615054454831),(871,262470492037476332793191841836),(873,3186971),(874,3219739),(875,3350811),(877,3318049),(878,3350817),(880,3219749),(881,3252517),(883,3350821),(884,3186983),(886,3252519),(887,1067452076055625780),(889,3350823),(890,1769972931565568044),(891,14646976032994075500562),(892,1783483730447679532),(893,32039855016569794759639046),(894,1819512527466643500),(895,1842030525603495980),(899,14352044320389790793794),(900,14499618272979467206722),(901,14794766178158820032578),(902,8389484636),(903,25389877416323669033009156),(905,92919001415815),(906,8191345249715773145235),(907,3350847),(908,53882311630898),(909,3318085),(912,3252551),(914,14942340130748496445506),(915,5839020087),(916,14610298737421724516418),(917,5704802357),(918,544992186539229222),(919,4503140641507574829041204895186996),(922,3318097),(924,262474119626695511910847709250),(925,1139516821281775778),(926,37480611536681379444654146),(927,3318109),(932,3318111),(933,8523395679932774629529),(935,1031432078150099068),(936,80273342496875),(937,92368775725188),(938,1026900988382969956),(945,468430992873914404),(946,80273342496852),(947,864771401797632064),(950,1134987379439861884),(951,1143994578694602878),(952,963850593599782998),(953,819735405523927094),(954,1035908187637710950),(956,139100369068205),(960,1491011),(961,684627416702812184),(966,572025878461669447),(970,544996034964398118),(976,544992186538844167),(977,810728206269186100),(983,247715573369307155),(987,8781695141208258961583),(989,1148544913740587177),(991,125906363785389),(993,140204444541154),(995,1031424932129874068),(996,1040435979809554582),(998,604183958513249642429562200156),(999,139103791849648),(1001,136903627784342),(1003,50583239565337),(1007,16712007895),(1009,69827377684559),(1010,13691822245),(1012,139102718107836),(1014,16980222145),(1020,3837377668281373466660),(1026,563017030409134125),(1033,2150098844208105591415719610859524),(1039,191323345494095),(1044,1040432131384615062),(1045,73752887527039391577047177),(1051,17114562705),(1056,1117012568181407864),(1062,1139536062198382740),(1067,8560329705973257527462),(1069,8560329705973257527465),(1071,130857454837965),(1073,574473093641759578005508784260),(1074,1148556459015700687),(1075,68725584339004),(1076,32989040254996),(1077,1040435979809603753),(1079,1116972980930379896),(1081,1035926876180766772),(1083,1148547662855143593),(1088,9335043388884110295188),(1095,139101174309026),(1101,454899300049502253),(1111,16980476097),(1115,121509860868160),(1119,6912983127),(1120,1107989974220185750),(1121,103366241099909),(1122,69827377741886),(1123,95118830026900),(1124,90713736257556),(1125,119860593524820),(1126,9408812373322977894598),(1127,3837386676579804168214),(1128,468425493705179204),(1129,131401304367238),(1130,1071984270166614182),(1131,140203706269907),(1132,17593863946257),(1133,1040432130579153043),(1134,122609238179892),(1135,34088551882774),(1136,1148536666665402518),(1137,103366240919692),(1138,84122774044758),(1139,134702322122872),(1140,1139546511787262172),(1141,106115691282594),(1142,495453140528439366),(1143,1148557009576755388),(1144,1135026966690889852),(1145,1148544913472061602),(1146,15089891562590451212294),(1147,140200014823574),(1148,140200014921878),(1149,1049444274347475008),(1150,968378385771675798),(1151,118478567708927282362368006),(1152,69827377872990),(1153,139104933036248),(1154,139103590383803),(1155,69827377872958),(1156,1148557009576886460),(1158,999920073824174227),(1159,572024229194113079),(1160,572025878461554743),(1161,1040449722765156487),(1162,135802303979668),(1163,869296994543542434),(1164,30240126828564),(1165,12953551017),(1167,139103590645948),(1168,16712106199),(1169,968374537145360519),(1170,136905573990583),(1171,134153036538003),(1172,846776247359185044),(1173,1139548159443738805),(1174,9335079442971306139816),(1175,1139548161053532221),(1176,9076901584935490994326),(1177,1144039658134085701),(1178,855784545856987271),(1179,106115154387079),(1181,468429891147554852),(1183,1148557009710989502),(1184,84122639433780),(1185,1098981675453816980),(1186,105015844151461),(1187,139102986543292),(1188,16980222140),(1189,945856537129287827),(1190,8781695141206178586793),(1191,32039855016569791471304710),(1192,855784546259771542),(1193,1148522920622260386),(1194,1107991623487602838),(1195,127554691555464),(1196,139102986403949),(1197,571992890495336480),(1198,118761685827734),(1199,824251650810216583),(1200,1139541563179573456),(1201,116010759012502),(1202,139102919516314),(1203,1139532766012637389),(1204,139104596959380),(1205,16980590773),(1206,122060488753294),(1207,1144045712428294318),(1208,139104060407987),(1209,12953567401),(1210,1139538263033618601),(1211,1139546511787131068),(1212,118208439959606),(1213,139100503318676),(1215,571992890495254550),(1216,69827377725500),(1217,571992890495352870),(1219,118758598451333),(1220,74357940935341591244529842),(1221,13540387581146570522690),(1222,274854729019115366590001463342),(1223,126457663250599),(1224,1148557009711120606),(1225,824253300950188185),(1226,1139514621721690274),(1227,563017030878896181),(1228,32989040255012),(1229,103912238432364),(1231,6778749013),(1232,16980336855),(1233,1126021967399051474),(1234,9335097462319832735908),(1235,3837386668333064380454),(1236,34088551882790),(1237,76774980764688875326193806),(1238,81919790981188),(1239,130300517498972),(1240,74357940741665912989597844),(1241,74357940935341591244529847),(1242,73753182904656193364131925),(1244,69827377856604),(1245,571992890495377446),(1246,76473634987712128990462130),(1247,136905708339381),(1248,136905574121703),(1249,8412526029114077519893),(1250,12953510050),(1251,139104933036264),(1252,1026926273861558336),(1253,105007051874342),(1254,117661570228358),(1255,130857454665901),(1256,106115624206397),(1257,8781695134059420057773),(1258,9298230997419579539660),(1259,1148555905367113890),(1260,12953452706),(1261,12953567419),(1263,454914145603985433),(1264,136905708339429),(1265,4612068860133533720601),(1266,8412535003326976540692),(1267,106115489980583),(1268,9298230997419579277484),(1269,122058542899350),(1270,1026919676791791668),(1271,1071984268623085677),(1273,1026920776303419446),(1274,563017029805252677),(1276,1098981675453816996),(1277,1040433780048076967),(1279,382836208453320729),(1280,127005338443912),(1281,67623992074260),(1282,4612100396326712680473),(1283,58035080926042198874169369),(1284,4612172464368527114300),(1285,869298644079460514),(1286,103915996954786),(1290,1098977826827509908),(1291,382835108740366361),(1292,1126004373065261234),(1293,92368640614409),(1295,13221142548),(1296,69825297104947),(1297,47833453879321),(1298,1107986125795016767),(1299,12953452605),(1300,13221199957),(1301,1040437078246555702),(1302,112163542253718),(1303,9003056068993060806820),(1305,140204712976574),(1306,30240126844950),(1307,1108020211259728022),(1308,238708374114467845),(1309,936845491127328910),(1310,563000534983155732),(1311,1135032458745126932),(1313,936843839980814476),(1314,1148553160883421371),(1315,936841641494454414),(1316,752170961121763381),(1317,104465886945415),(1318,9999974485),(1319,1026926274331451456),(1321,113260906021007),(1322,122055858217102),(1323,16980025497),(1324,70126147029229946415054908),(1325,16712007833),(1326,990910679707410631),(1327,9002835366219214913669),(1328,936845491261546632),(1329,16712106215),(1330,631419243840446821342454792354),(1331,9076770979996205965510),(1332,1108005919353659590),(1333,6778691604),(1335,140204511772862),(1336,1026926273861517332),(1337,495453140528439334),(1338,9335079428127093751970),(1339,1107994922022486151),(1340,314470321470415540720478142508),(1342,118758464233607),(1344,12953551010),(1346,14497276112),(1347,118209782243481),(1348,14497276111),(1349,1769677),(1350,14899962072),(1351,14698610903),(1352,118757524684933),(1353,16711999704),(1354,103366241058969),(1357,139101174423714),(1359,139105000128700),(1360,95669055668379),(1361,103366240837765),(1363,105014636109975),(1364,139105000005820),(1365,126457663250575),(1366,6912925718),(1367,9076843046387410083975),(1368,124806717800596),(1369,9408965512751396298927),(1371,1031427681311695017),(1372,9408911461862038323366),(1373,860235361274994713),(1374,1040457422433992870),(1376,12953550911),(1377,9076622340863510519943),(1378,1040432131183132807),(1379,999903582626168977),(1380,1031423832416747653),(1381,1108016912255041711),(1382,1107986125795221654),(1383,1040435979809628310),(1386,122058073038998),(1387,106115154436246),(1389,96766755176584),(1390,1108012515215138985),(1391,56631627538470),(1394,1148544911525945506),(1395,106114684649634),(1396,1121500773102297223),(1398,1139516821281816738),(1400,9076870068535266418886),(1401,106115154362518),(1402,9408947485158747242658),(1404,9261364533069014925476),(1405,9335083946571133788180),(1406,9408947485157673500834),(1407,125355601207437),(1408,1121499673590669476),(1410,136904768413877),(1412,1144039658134380649),(1413,1026920778719633462),(1414,125352446599252),(1415,63777589254200074196631684),(1416,122060556402895),(1417,140202498261199),(1418,1026919679208005684),(1419,1135032458745421929),(1421,102266461036706),(1422,140204713124072),(1423,544994935452770340),(1424,131400163344446),(1425,1098981675319574661),(1426,139100503318681),(1427,743151119899574340),(1428,815233455163998292),(1429,9261373529272213880982),(1430,1148555356550946997),(1431,47832917008403),(1432,34088551653395),(1434,9999917124),(1435,140204712845502),(1436,9408979010357816631458),(1437,1139544860908814523),(1438,609131789255712075314554159166),(1439,981897982156210240),(1440,936845489248206981),(1441,69822679752751),(1442,1144034165945630846),(1443,14831755284),(1444,1117014768143761495),(1445,16912310332),(1446,68725651243067),(1447,69827176046639),(1449,32039854998555396720312336),(1450,549710667369995814319500083332),(1451,9335151479123860553876),(1452,30239858483222),(1453,563000535318634528),(1454,68726255427661),(1455,68725651284027),(1456,468430992672219143),(1457,468430992873758767),(1459,468430992672809039),(1460,486445941273698372),(1465,69825297129531),(1466,170158797759884624772029103481517764886572),(1467,140203236507838),(1468,571993285661066193087746924678),(1469,626473226744607871285798346820),(1470,572025876515348512),(1471,4612176966318350024741),(1472,108312969494662),(1473,37782769240639187515318308),(1474,1026940575633997924),(1475,134702322122836),(1476,9261089781600605954142),(1477,999917878962077719),(1478,9076766462650871070886),(1479,114905944981512),(1480,5704917069),(1482,69826370846779),(1483,140204713099471),(1486,572024230267854903),(1487,269902968788186869195566759980),(1490,9076843046387410460847),(1491,981902380337037398),(1493,76473561164703735578198178),(1494,9408947485158948569250),(1495,468429891281420293),(1497,9335183041156771053688),(1498,9335169513865214394488),(1500,9335115477817450897570),(1501,108308875231240),(1502,77078097870501145153880262),(1503,9408947485157740609698),(1505,140202162446514),(1506,106115355779234),(1507,134153036538019),(1508,1130537659036631188),(1509,1031423831812808851),(1510,9076798001593969074199),(1511,609136625549340423124380074134),(1512,106115020128404),(1513,139101174407316),(1514,140202632208537),(1515,454899300049461268),(1516,140202162446517),(1517,77078097870501143609884817),(1518,968379483134885942),(1519,114360954527884),(1520,9408965512753543741602),(1521,15053002578593220976646),(1522,31435871794158843363450912),(1523,563007134804754509),(1525,144296838723706290810587421937615168020501),(1526,468430991464718404),(1527,4706088535477877643381044008779910),(1528,463906499438460975),(1529,463901001544548359),(1530,144296838723706290810476723457673614475268),(1531,468430992672694351),(1532,12013486178),(1533,292766964148019217),(1536,9408965512753544028359),(1537,1148538315999994054),(1541,68726725025851),(1544,8191282194922742087814),(1545,986372990856986758),(1546,139104932520089),(1547,140204712960220),(1549,468429892288561160),(1551,135254360342681),(1552,139101174407344),(1553,74357498236005667501957255),(1554,1067410293070250052),(1555,74357129233564152391721113),(1557,9076667379610442629270),(1559,126455112474729),(1563,9003056068993060610221),(1564,92369245610118),(1565,9003074085041173471396),(1566,136905708437733),(1567,100616589467780),(1568,99517077823622),(1569,74357424264358147099312296),(1570,136905574113509),(1572,876594),(1573,1148555360443678927),(1574,468429893161099300),(1575,56631627522084),(1576,1035925232349929606),(1577,125906229543045),(1578,52232909922324),(1579,71939646596776409890603142),(1581,105011884302446),(1582,131404458352765),(1583,46733808017433),(1586,314474553411778489919564587063),(1588,114903663280136),(1589,549493034166034453),(1590,1040432131183288470),(1591,67076786413621),(1592,67074706038837),(1593,17114579119),(1594,14899970193),(1595,468429893160902701),(1596,123315119627687931564097602),(1597,1031427680908943508),(1598,140204511650014),(1599,5839020054),(1600,1071986467646464175),(1601,17114456254),(1602,7932955736241568268438),(1603,75323526398020),(1606,8191327264457945718919),(1607,17114341564),(1608,17114710206),(1609,1040435979809603750),(1610,8560113505701406646407),(1611,14899871837),(1613,1139548161054449757),(1614,140204713099439),(1615,571992890830938160),(1616,140204713124015),(1617,17593863929873),(1618,122060287893649),(1619,136899466543252),(1621,1121530463137865944),(1622,16712122597),(1623,972895729294188680),(1624,136905574113496),(1625,9076798002144061571207),(1627,999917878962151559),(1628,9335151507164830122148),(1629,73753035317191154062360708),(1630,16711983320),(1631,120960776274015),(1632,8560081976655523029127),(1633,84122706968597),(1634,139105000005852),(1635,1040457422433755271),(1638,84114183200777),(1641,6979870728),(1642,9408911461862038323398),(1643,1148538865957093530),(1644,6715299436706505596949),(1645,69827377520690),(1646,571992890495352854),(1647,571992890495377430),(1648,4685864843627626668057),(1649,17114530000),(1650,9076798003793396162695),(1651,1126021967331868826),(1652,562985691106394148),(1653,112711754195080),(1654,454892702778163205),(1655,1062977070777794597),(1656,1062977069301235887),(1657,1108001519562055830),(1658,136905574121655),(1659,71939646596776409689276550),(1660,1648386740299874343),(1661,88255422209552704338296836),(1662,1107986124788383891),(1664,68723436593188),(1666,139104933036263),(1668,1044961020786090148),(1669,1031424932129833108),(1670,51682885427225),(1673,16980336821),(1674,544996034964373574),(1675,999908531435126919),(1676,1099004218327802025),(1678,2576128490155799620174094440783916),(1679,88859885128368867582066694),(1680,1040457421293019305),(1681,15089819494550180372486),(1682,981897982155882520),(1683,6715425574331791884309),(1684,1819482839713095684),(1685,76473782561661418252648610),(1688,563017029805056045),(1689,139104933036201),(1690,999917328065290393),(1691,2028404388097684947838993942331398),(1692,139101979844796),(1693,68725584339012),(1694,56630687752217),(1695,4990047236500344315675665480597638),(1696,9335097462319832539309),(1697,1031423832416788613),(1698,14832672933),(1699,56630687506451),(1700,1148545463832322246),(1701,136905573720233),(1702,490949539357368390),(1703,1117014768144269464),(1704,140204444647577),(1705,74356907868128918665355417),(1706,121504558719036),(1707,33539064520742),(1708,100617059377302),(1709,495453140528414807),(1710,68726255476821),(1712,9039706321523815121043),(1713,136905708437673),(1714,15906414724),(1715,631423777755100336306609701014),(1716,495453140528439383),(1717,140203236565190),(1718,391843405828882440),(1719,77078356151936474907336882),(1720,139102986346669),(1721,1324087980348203017),(1722,9408979010358152118434),(1723,51682885181459),(1724,8560113501852780404871),(1727,9408839397120100843670),(1728,47832447107091),(1729,68727664713805),(1730,391859900516605972),(1733,972895729159970963),(1734,6494042136800291520647),(1736,8191345280504581963926),(1737,1148536116573946006),(1738,1818829),(1739,140204511772865),(1740,563017029805154349),(1743,572017629976780822),(1745,2576128491667288936085707345477676),(1746,544991085618315332),(1747,119860794368133),(1749,1121515609998917656),(1750,1116976830227726456),(1751,30830043577577798159613956),(1752,262463237744553761983627837444),(1753,105015642783906),(1754,14647129172424775868422),(1755,6494015113553259995281),(1757,32038674285319895036256262),(1758,139104932520105),(1759,139104933036247),(1760,468430992874053668),(1761,136905774579814),(1763,572013781216305199),(1764,999917878961954963),(1765,1044931881915957381),(1766,120960709165209),(1767,130306893258900),(1768,71939646596761015184359593),(1769,32039965719555534293139522),(1770,14905446628856040955950),(1772,6308945999),(1773,8523538511),(1777,1648378493358686257),(1778,75262642858011976906588310),(1779,69825901322327),(1780,391847256133115929),(1781,16980476092),(1782,1643872141999194156),(1784,1071983720276615337),(1785,117661570228361),(1787,140203236565158),(1788,9076870068535266394247),(1790,163422896224259102404061036553),(1791,99516071198856),(1792,999920070535200836),(1794,69826370871355),(1795,382835107062530056),(1796,119688268305299409180672066),(1798,1148555359906750654),(1799,1071984270166507591),(1800,33551602663459632861003820),(1801,604186074354943536044875022504),(1802,918828891648401543),(1805,76774980796219570812993671),(1806,15089819495650564677638),(1807,563017030879060045),(1808,135802303979684),(1809,10134282327),(1810,572008833883758630),(1811,68726725271643),(1813,135252682399907),(1814,15089828501747556081668),(1815,8560104494653659881605),(1816,55531041890329),(1817,68726724976693),(1818,9261364533069216522436),(1819,1315079681447600149),(1820,1108020211259728038),(1821,56630687752199),(1822,68726725238869),(1825,117661570228375),(1826,140204511772855),(1827,1099008066954502340),(1828,9076798001593164685478),(1829,999917878962077849),(1831,32040297616812779986280454),(1833,14905541226988472623148),(1835,89618654216292),(1836,9297848146914723266684),(1837,981897982156111924),(1839,122105418783589787358388268),(1840,12953493673),(1841,2150170653798250262905154383044652),(1844,1035947774888738918),(1847,1148544911861424294),(1850,47832447229959),(1851,123615875171906914477318165),(1852,106115020169378),(1855,125907236135081),(1856,12953395362),(1863,1148522920823586978),(1868,88859885128367218314625047),(1870,563009333223759925),(1872,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722927 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11dc05881670a1d 0x81402a807d012e 0x1f9c506827f1b96 0x59c59382ce82cf) (w 0xb9c14e85f9038a 0x12bc48884dd05c6 0x121c1dd8365093e 0x20e41ab80f30016)) (q (w 0x10da0b3c2cb0016 0xb2e19d88c31252 0xeec00587e7166a 0x1140b38437909e) (w 0x172c2b041678016 0x127c3b188a6893f 0x28340d181f903da 0x180c30a82d105a6))) (q (q (w 0xac40a880cd0c16 0x1c4c0a1807910de 0x2102266c7e701da 0x3654235859789a2) (w 0x7fa346c5150a22 0x9fc1dd841f164e 0x107e00587e7141a 0x107c1dd8b270a95)) (q (w 0xb8c17385f9038a 0xeec26687b101fa 0x2c41c800b06ae 0x2c21b8167008a) (w 0x11b4239884082cf 0xd94257868c883f 0x2c45d848709ee 0x89c4eb8b2c86cb)))) (q (q (q (w 0xd960b38364886f 0x13361dd800b0999 0x121c25784f70d19 0xd9400588bb099a) (w 0x3584168416782ce 0xd9615880e902a2 0x2ed2266c4770a2d 0x251a2a5c65d09ea)) (q (w 0x13ac04b8841132a 0x31d423b8a4709ea 0x13d442046b78fce 0x16642a58d4e8d73) (w 0x295c45c834911ce 0x152e26288b9090e 0x37422ccca01062d 0x2ab445385cb07d2))) (q (q (w 0xac407382d303f2 0x166403c807510de 0x121c4ca833504fe 0x13d418043358fce) (w 0x19742d6884107d3 0x35c419a86810d06 0x152e005854a866b 0x3bc1648d8d10dd)) (q (w 0x304a164c14301ce 0x7e43e7415982b2 0x39c0ac82d31082 0x1e403a886f0562) (w 0x1f9c4ca827f0592 0x21020acc8b911ce 0x1a04341865d0b5a 0x22e447383e902b2))))) (q (q (q (q (w 0x17ba0acc8b90d6e 0x265433d827f0ba2 0x59c2a5899e83f3 0x7fc4fd831682cf) (w 0x2834199834504fe 0x15c43742c98fce 0x2c6c074820703fe 0xb2455b82cd1186)) (q (w 0x22740da87e70b0a 0x1e443742c98016 0xfc218bc7130286 0x3b418b454b8842) (w 0x3cc07e87b11796 0x2c44e88390592 0x2b20b3c167008a 0x161429c40ad80e6))) (q (q (w 0xd2454a42c98b4e 0x1ade2da82268b33 0x19222ccc1b50b31 0x1b2625686bb8b12) (w 0x18a46b146cb82ce 0x10de50684368da3 0x1b6603c80750ed9 0xb32378cd650a71)) (q (w 0x240a382c0ed141a 0x27cc2414711895a 0x1f6e6e088328ebb 0x26fa452c9a50795) (w 0x1ea2459c1670b12 0x240e41888971a7a 0x240a485c62114c5 0x18ac16980cf14d6)))) (q (q (q (w 0x188402288b30c1a 0x1eaa48ec6cb02ce 0x1a9c20349299b82 0x93432c8dae9273) (w 0xb8c14e82d1141a 0x21241ab80fd05ce 0x34c06c89150676 0x2ab46e18483019e)) (q (w 0x1e043ed892901fa 0x18ac0d1819b0c42 0x247436580450776 0x18ac48181671166) (w 0x1b2c0b380451166 0x191e31586468d97 0x1884169860d1ac5 0xfc6b247db836a))) (q (q (w 0x358a01fc53d0a72 0x18843ed803f0c12 0xb4a3edc1b50b0e 0x22ce304860d007e) (w 0x59e0b387db0d95 0xb3415781ad044d 0x240e50686cb85a2 0x1e8a056c2890159)) (q (w 0x329c389891d8212 0x208459a84ad130e 0x59c3cd89ed0016 0x24f607e897e9253) (w 0xa1c48b88eb13b5 0x71449e880f122f 0x251e3de8203040e 0x158410282651c35)))))) (q (q (q (q (q (w 0x71426e82790aca 0x121c1c2893d1222 0x203441286010bfa 0x2b9c11f83a092fb) (w 0x261600681c292ff 0x7ac4cec23704f2 0x206c4be880f12fe 0x1ef42438947155a)) (q (w 0x209430085fd01fa 0x16846d141eb901a 0x267c0e3852d0992 0x2abc13c49479036) (w 0xb8c2fc82a5128e 0xd5c49e8911038a 0x3f41558781090e 0x2c4108045101a))) (q (q (w 0x276249ec6010bfa 0x1004557827903de 0x20940f5893d101e 0x3f415587bd090e) (w 0x27b4022880d1252 0x59c00588211032 0x8120f5c6010bfa 0x18042fe8203133a)) (q (w 0x2ab43e1881a8557 0x114406892901fa 0x59c41081eb0c02 0x135c00e41eb8016) (w 0x298c200493d89a2 0x203449480fd03d6 0x2c4108823008a 0x1b243cd41eb82ce)))) (q (q (q (w 0x24a600581671042 0x298c200c0fd0801 0x2084022880d0c3e 0x7ac49481670016) (w 0x218e431820483d7 0x1b24494ca230f35 0x114406808b10e6 0x59c41081eb0c3a)) (q (w 0x2dec23f40458016 0x7ae2ec86a282cf 0xf2a2ecc26f066d 0x14e42158947836e) (w 0x161c33e860f0d5a 0x62446c46ad8c3e 0x25f626c851091b3 0x7e24cecbbf15f9))) (q (q (w 0x10f419a41f988d6 0x174c3188990866b 0x165e26b85968ba7 0x269627484f31081) (w 0x1df24dbc27f0be1 0x27ec24f49db80de 0x183c32f89dd844e 0x133c26a8e5a93e3)) (q (w 0xe6c2da88ea93ef 0x1cee39d89fd8cfe 0x17ec24182bb0a61 0xeec022851b141f) (w 0x32546e5886e9423 0x264c636828b056a 0x264e0ec87e70222 0x235422c8b1b05ad))))) (q (q (q (q (w 0x76463683630566 0x132470e840685af 0x13844884a13898e 0xeec0808a13143b) (w 0x1b361ac86cc9427 0x28c61918a03132d 0x1b62520c06b026d 0x12b40a48ca701ca)) (q (w 0x291c0878e58948f 0x158a4c3c4ad130e 0x7641834a478b72 0x2946670883a860f) (w 0x29b635580210ea9 0xc5e3f38715062d 0x21ba53dc1890f1d 0x257c03c81f319fa))) (q (q (w 0x1aac3a24a7f8286 0x40407f8d368e8b 0xa7c191835719be 0x2a560ec82789507) (w 0x120a54bca1f0a79 0x36cc6f24a99805a 0x2a961918868953b 0x2ad62fe86090a79)) (q (w 0xeb2509ca130ced 0x9840f44ab794ee 0x1b3a55fc2070406 0x120a568c4c9098e) (w 0x9541b045298a52 0x21ba1b0cde905ca 0x37b42d14ad3856a 0x22746e088a695b3)))) (q (q (q (w 0x7f42c2857f0346 0x75c1ba8b1b040a 0x50c072886f126a 0x27521bac21b0fce) (w 0xf2c28588d31cfe 0x3946ca87150302 0x373c2f9471582a2 0x36cc38a85070a12)) (q (w 0x258c17a8a7f03de 0x5440a380cd0c16 0x1ec43782b501ca 0x86c3f3837500ea) (w 0x2a0a0f7c00b0222 0x337c32783231426 0x21b40f7883906eb 0x7be00580451172))) (q (q (w 0x22ec283c4f717a9 0x2c42787b103de 0x183c4e6855e8e2b 0x15fc63e85c710ca) (w 0x148455688a70c62 0x23ca49ac00b090e 0x6dc55f82070516 0x1e449a889d0b0a)) (q (w 0x1f9c27b8525021e 0x7bc45d80f30016 0x1ec438a800b109e 0xde44f547158016) (w 0x33c21e8316926b 0x39fc44e83bb0906 0x2c6ca821b0796 0x13dc1388935044e))))))) (q (q (q (q (q (q (w 0x7bc45d800b0fce 0x1c5400587b1109e 0x13ac238884083df 0x12bc28b85110332) (w 0x182454b47158256 0x131438a49d58bfa 0x7bc45c8487140a 0x7be022800b109e)) (q (w 0x37ca4f5c7e713b1 0x245c4f54a1388d6 0x7be00581ef0fce 0x165c48bc4710a2d) (w 0x1a3427584f51082 0x76409082788d1b 0x193c50887ab060e 0x121c3d487970f6a))) (q (q (w 0x38c43c449eb8c5e 0x2b2c42d85da94ff 0x144c2f884f508ae 0x4d22edc477052e) (w 0x2afe06d8a7f0312 0x212254ac62f1529 0x2afc508c8471422 0x3cc09085db152a)) (q (w 0x18143178045090e 0x187c35d84ad13d6 0x7bc2c48d4b0c02 0xe3a2edc4c50c9e) (w 0x5f40584abf8312 0x29fc23b80870a26 0x28441458323157e 0x27ac2438307153a)))) (q (q (q (w 0x180430f86bb095a 0xd3c262864f008a 0x352c30285db05ea 0xbdc0ce81ef0c5e) (w 0x352c302862f0bb6 0x48454a417d83de 0x352c30f8a4e8bb7 0x27ac022817d140a)) (q (w 0x180430f86bb095a 0x317a0bec1ef1a96 0x352c30f8a119266 0x1aec25689eb02fa) (w 0x1146a586010c3e 0xdd43cf417d83de 0xdd63c080450f3a 0x187c6b188c913a9))) (q (q (w 0xc8c7188a831062 0x232606d87810b12 0x22fa4eac0db14e1 0xc7c193835d1b46) (w 0x22c3438de91092 0x1140f789d50c3e 0x293e264848093d7 0x7bc464882713d6)) (q (w 0xdd402280db0f02 0xdd60be81ef0d92 0x1ed442989e31079 0x1b24022817d06ea) (w 0x17fc537417d83de 0xdd63148d4b06fe 0x33c0b6824502d5 0x19840aa848317c2))))) (q (q (q (q (w 0x1ea469283bb09a2 0x13dc6ca879710ca 0x23261e78d48848b 0x27ae556848f0f56) (w 0xdc4006803517dd 0x39fc0d885ab0796 0x9c449a8afd1636 0x29fc07989ea94ff)) (q (w 0x1e5c3148589048a 0x7bc36483751b2a 0x20c2122c17d09ee 0x232441949eb9c62) (w 0x317a464caad091e 0x2bf473f8a7f8766 0x1f0446480f304e2 0x18a42c484f713d6))) (q (q (w 0x1140f7868706ea 0xd82464c0450646 0xa7c07e8687064e 0xdd412288c9104e) (w 0x5f434481ef008a 0x91630f8a3e82fb 0x36c45e8a511a96 0x1140f786c90f66)) (q (w 0xbe41c38de886c3 0x20ec464c0fd0d0e 0xd8436487b306ea 0x7bc022817d10a2) (w 0x161c30f8cf482fb 0xdd62c0864886c3 0x76454a8aaf0555 0x160404586010c5e)))) (q (q (q (w 0x28fe27b85108557 0x2782155c3610555 0x16ac2f949e18b0e 0x12b4643814894a3) (w 0x66c0ce81fe9507 0x70e6e581c2952b 0x1ea213cc62b04f1 0x2a547404a9d8d92)) (q (w 0x5f42c48aaf852a 0xc64560417d83de 0xa7c07e868705c6 0x2afe0e58db083df) (w 0x2b4e10d8ad318d9 0x229a523c3cf148d 0x3cc17149939326 0xed439e4ae1853e))) (q (q (w 0x82a571c4830902 0x37435486eb06ae 0x11424680ff0202 0xc840d5420b917e) (w 0xc5a575c2c10586 0xc5e26c84dd0222 0x1144cf881f09c9 0x2c436817d0cd2)) (q (w 0x1964691874119ba 0x33c18b8839053e 0x1ec4436817d008a 0x210218bca6b0016) (w 0x213a272c4cf09aa 0x38023a0c7e7111e 0x122426e84d90776 0x2c0be8741062e)))))) (q (q (q (q (q (w 0x12260888cc2862f 0xc1240fc3170919 0x20e2182c95f15a6 0x21b445d83050416) (w 0x207c07980cf062e 0xd32182c00b0f62 0x1d0218bc0f30fce 0x2c0be8317060a)) (q (w 0x397a182ca6b103e 0xcdc477431786a2 0x11c45d9474189b2 0x61a40fc3e9198a) (w 0x25d42f48db308be 0x25d62c285a708d6 0x188c662860f0591 0x2b4c0d880a295a7))) (q (q (w 0x2bbe31185a70cfa 0x33142f9865f1635 0x1f9c2c285a7103e 0xc1444e84d9103f) (w 0x1a32182c00b02fa 0x56c113468d895e 0xacc24f822695ef 0x18e46d982fb0c2e)) (q (w 0xc1424387149607 0xc16005817d09b2 0x2d1c26e812b1691 0x1f9c1ca471581b6) (w 0x2c66364879c960f 0x2c9e06d8dbd19be 0x3852596c0cf194d 0x1a04609816b0696)))) (q (q (q (w 0x31d4692865d02aa 0x106c59684d907d2 0x3cc0808d23080e 0x644067861d164e) (w 0x2c6426f84e109ba 0x11406d817d1b7a 0x3054419434b860a 0x2c9e25685148837)) (q (w 0x106e30e808b0835 0x106c69382ab0f55 0xadc243820b117e 0x36c0c8830502fa) (w 0xfba105c34b008a 0x40407f834b8322 0x11427084df19be 0x5f46de8b190416))) (q (q (w 0x131457d43ef860a 0x120c24083b313e6 0x106e30e858919ea 0x114105817d060a) (w 0x2cce6de8780965b 0x1141f78ce11659 0xeec35a819687df 0x195424185fb077a)) (q (w 0x2cb46ec834a965b 0x123407f81010416 0x2c6445f8045053e 0x5f41828b331b7a) (w 0x343420d40ff87de 0x5f402283ef01fe 0x22a07fc20b060a 0x19340b3420b8c3a))))) (q (q (q (q (w 0x59e1dd851b141e 0x18746de808b1065 0x27840b388308697 0x18746de883d0c52) (w 0x5f418280450696 0x1e5c3a0434b81fe 0x1b243da43ef9942 0x1d0630e81668837)) (q (w 0x106c30e8d5107dd 0xfbe07f817d060a 0x2a5a20dc92f0581 0x27fc34081a30c1e) (w 0x1a1c45083190b0e 0x36c30e84d91c62 0x18a455d893e925f 0xfbc68684dd125e))) (q (q (w 0x5f402280ff0696 0x66c16440ff860a 0xd2e3ee888e82fb 0x1ea44f086070e75) (w 0x1eac3cb80450e82 0x1b243cf861d0116 0x7be0f7804487df 0x131418c897713c1)) (q (w 0x1d042408687108e 0xfbc06d861d03de 0xc6422841ef808a 0x7bc42487dd0d0e) (w 0x1874045804507de 0x1f041b087d883df 0x7bc447861d02ce 0x59c47d43ef808a)))) (q (q (q (w 0x18fc1f7882719ea 0xfbe30e804503de 0x22c33480b71065 0x2de0f783ef0c3a) (w 0x2a0a0f7c00d0795 0xf5455683bb01e6 0x18741a189fc87df 0x1cee38886070f72)) (q (w 0x1ffa20dc41b0901 0x2dc3cc83ef0e76 0x1cee1a18a9e87df 0x2dc30e8a631001) (w 0xfbe05b87f507de 0x190c4e0862f1065 0xe6c3bc88ea8e83 0xabc29a48fb9842))) (q (q (w 0x2f1c3bc82270cbe 0x1de606182f68a6b 0x190c2bc8a6b0ffd 0x1fca2bcc0db0c3a) (w 0x24be2bc88011a7a 0xdac56b8e2b0551 0x24bc4008aad01e6 0xdbc29a42a98af2)) (q (w 0x29d419e8c210736 0x18743f887b9137e 0xaa61f780b70552 0x36c3f9829f0835) (w 0x181c1f780b70c3a 0x7021cdc2a90c5e 0x1ee419e89fd067a 0xaa4303839b0fe2)))))))) (q (q (q (q (q (q (q (w 0x1cea0e0c0b70c3a 0x7043fa42a98c3a 0x29ac44c40b7816e 0x22644f088028383) (w 0x1c443d680db14d6 0xfbe0678bd28737 0x29ac44c87db1005 0xe6c40e43ef87de)) (q (w 0xe6e05b884b07de 0x24ac2628a4d1229 0x164c637881d067a 0x18bc41a86070b22) (w 0x2de05b884b0736 0xe6e05b856b138d 0xaa21f7c61d0899 0xfba154c39b0c0e))) (q (q (w 0x15bc05b441b8ad6 0xe6c154862b1092 0x113420d8846889b 0x2dc1cd86090552) (w 0xe7450c8bc4816f 0xf2c1a08d388553 0x14dc29c8041037e 0x147c31185a70aee)) (q (w 0x2c1828806837f 0x223c403439b816e 0x113605b841b8fce 0x6f429acd390795) (w 0x1c46576839c8af3 0x158239dc6231971 0xcf42bc492f8baa 0x169c0df85390a6e)))) (q (q (q (w 0x30bc3ff86230a3e 0x14d429b41bf8ad6 0x147c16485a7036e 0x246c0df45358c46) (w 0x273249fc5730af3 0x169c22787a91982 0x172c2f885eb1ba2 0x27ec14a8a9515da)) (q (w 0xcc624383310682 0x15cc0df893f0696 0xd2e226839b0ad6 0x200c44c83310a69) (w 0x228c005856b0ae6 0xcc605b834b115a 0x26d21a5c0cf143d 0x247c55484c50c1e))) (q (q (w 0x22721cdc6230b4e 0x15c4005493f8a76 0xcc6198844d12ef 0x1c5607e87150919) (w 0x20e24dac6231139 0x16c34349c7960e 0x31bc40e405b93fe 0x27f606d8d8493c3)) (q (w 0x271c19880b70e29 0x1c5605b8821100e 0x271e2f585cb15d9 0x1bbc14a85358a6a) (w 0x19a43de8b151036 0x169c29a4a0f8ad6 0xe5414a88311066 0x1d3a29ac00b0ad6))))) (q (q (q (q (w 0x66c0d087d9114a 0x14d23a7c6690022 0x15ac0df874f0ae2 0x283c4fe800b0ae6) (w 0x2c2b98571037e 0x2f120dfc3310e2a 0xcf42bc4331920a 0x6fc226800b0ae6)) (q (w 0x133c26a8b3e837f 0xdc62d78370889b 0x18c411389fb125d 0x15e62d685f28a6b) (w 0x213c38ac5730015 0x28a3a7c0b7037e 0x17b2051c60f057a 0x10ac5d585cb04fe))) (q (q (w 0x14dc0db83cb0862 0x212428f82bd0592 0x1f142d387f50ae2 0x2dc427800b0ad6) (w 0x6fc3a788470c46 0x6fe2d78226816f 0x130a218c28514c1 0x180c2ff874f82ae)) (q (w 0x241613085ea914b 0x2412497c5d10bd1 0x8fc29c426b84d6 0x181c3048aa91c26) (w 0x24162c185a70c46 0x8de70982370a71 0x291a4fdc11105f5 0xd4c53c4a0f838a)))) (q (q (q (w 0x3a3a50cc6950d22 0x13644774a6186f2 0x241430e8c3c94eb 0x2a0e6d98186920b) (w 0x59a54bc65d0971 0x187453188010ade 0x24143ff41678fe2 0x15dc61d416782ce)) (q (w 0x59e0b38806920b 0x1f2254fc24902d1 0x1ac46ea47c99b66 0x1ade32f86b69577) (w 0x2b5e2d984db0cf9 0x1a0a583c7251ca5 0x136419b86810d6e 0x2c6627c8d7e8d6f))) (q (q (w 0x350a596c62d1b7d 0x187c6554b33855a 0xb2631182c8966b 0x2e920bec1a102f9) (w 0x188c56b4b3f8c72 0x2ce62818b3895af 0x39225a4c637179d 0xa9c0604b518c76)) (q (w 0x240e33c89028183 0x1b2a4bfc19b12fd 0x188c35b46cb978e 0x26c633c89b08d6f) (w 0x22ca3a5c4f10e95 0x160c1f748b38bfa 0x2d963278c6487df 0x2e224d3c1c7134d)))))) (q (q (q (q (q (w 0x13646ba4b6b8c26 0x946002825096db 0xb5a5b7c35b1729 0xe9403842d78afe) (w 0x5f6311817c80e3 0x1d2a5b8c56f1ad1 0x394486474b8952 0x24363158d0481cb)) (q (w 0xfbe656860907dd 0x6fa5bdca6b0ffe 0x2e2634086830cbe 0xf2c29d4b93866e) (w 0x7060e080fe972b 0x3fa5ccc89901fd 0xfbc4504b9b8ade 0x2e6258eca6b163a))) (q (q (w 0x29ac58e856b0b0e 0x328a58ecb7b016e 0x15bc3a04b998312 0x2e8605b80ff0c3a) (w 0x1ab6356827f0be5 0x2e8467a83ef1061 0x33d441a4ba18c3a 0x7025d0c61d1742)) (q (w 0x206a0e0c56b0b0e 0x2e846708d3d0416 0x206a2c3c0b70382 0xfbc54e4ba1921a) (w 0x2dec58e858714d6 0x26fc303896a87df 0x2dec0e083ef0b0f 0x184c17d41c1816e)))) (q (q (q (w 0x13ac35c43ef8c0e 0x704243868c8d73 0x15ac2b789928d1b 0x1ae44ba88409327) (w 0x28c66284cf09aa 0x1f9c0888993113a 0x59c182856b0d1a 0x1a12051c1c1115a)) (q (w 0x169c16484c50c1e 0xb0c18c81a30902 0x2274311829f0582 0x59c4108a6b0382) (w 0x28e0e080a31072 0x348416b84591c85 0x38d434249759be2 0xda24c9c4c50766))) (q (q (w 0x201a54ecdb3158e 0x1b2a563c89d0b32 0x7e42e480ed136e 0x1354267884108d6) (w 0x15bc07988a702b2 0x201c18283350ad6 0x18943f388ad0cd2 0x2b1c0e0868d0146)) (q (w 0x28e0e0868d0146 0x7aa0acc1550305 0x7ae28281c18702 0x25a219ac2671bed) (w 0x59c05180cf0c3a 0x15bc5d04167900e 0x59c40e80451386 0x1ab2282c0a301b6))))) (q (q (q (q (w 0x148426c86690dde 0x15ac28287bd0d6e 0x59c06d881d008a 0x268c69245058146) (w 0xfa430786150a12 0x7542e5849f0be2 0x16b413f862b1962 0x15bc3d58b931772)) (q (w 0x15ac30e879709b2 0x59c05b87ad01fe 0x169c35645098a0a 0x15ac28487a90d6e) (w 0x14143cb87ad01fe 0x14160b380b709b2 0x1412284c56f1031 0x1fa282c1670d92))) (q (q (w 0x141203fc58d0b22 0x2dc444c45878b0e 0x15ac07f858f1146 0x2dc3ed808b0b0e) (w 0x22e0b385050c3a 0x3742282c9950d95 0x16bc440821f0b96 0x27342b788a71772)) (q (w 0x207c1f48713113a 0x121c26c856b0fce 0x33c0b388ad060a 0x22c05180db0f62) (w 0x25a2045c08b1042 0x22c31280a3019e 0x120c4c984808117 0x28e045800b0ad6)))) (q (q (q (w 0x2c0b3c5730ffd 0xe1c50143058116 0x1a3621583ca8b0f 0x9ac6628607093d) (w 0xe6c23f8995098a 0x188c28f85370766 0xd5c3f9426b8b4e 0x241411f8e128d5b)) (q (w 0x15ac617823f8a3e 0x30ba35bc5a70c46 0xc141cd86b704d6 0x22c00587b90ad6) (w 0x28cc1b8895284d7 0xdc6584800a860b 0x14d658d89d30a69 0x31f41bc8cd509fa))) (q (q (w 0x1ade32d8a330b8e 0x18c435b819d0ac1 0x2c2b583710b8e 0x21da35bc26b0116) (w 0xde458d82270b5e 0x22c1b88a33193a 0x1adc0d0860904d6 0xc140d087ba86e3)) (q (w 0x22842b688aa860b 0x1b2e38a808a8d6f 0x1b2c377c571112d 0x22c00583710e2b) (w 0x1e2426284cc86e3 0x36c2578b990902 0x44416b44cd8256 0x18fc24384cd0f52))))))) (q (q (q (q (q (q (w 0x1b2c40c87d904d6 0x9b2266c08b016e 0x13ac0aa8483019e 0xfa45c28ddb00e2) (w 0x3cc18c84d91292 0xa7c73a8b2f1a6e 0x1334418835719be 0x217444c87d91032)) (q (w 0x150c05b83710d96 0xdc6045800b0e2a 0x13362d384d91771 0x1b2e1b8826b02fa) (w 0xc2231ec63d0591 0xc641d982c50346 0x188c13580a30906 0x15c440d40a38b4e))) (q (q (w 0x13545cb8e688613 0x22ac60b8635099e 0x2c1b886cb0ae2 0x18245cb47158116) (w 0x135418c863d1cd2 0x305c484829f099e 0x169c31188ab1066 0x9ac00587150ae2)) (q (w 0x18f604586cb06e2 0x12644af810b1701 0x1eac26c8ad315de 0x1c562b880cf02fa) (w 0xd5c14f8e751a6d 0x207e2b888328f77 0xe6c18c87150f76 0x1cac05180d501b6)))) (q (q (q (w 0x2c2b580b70c7a 0xdc4290826b0116 0x2c36583090d96 0x3b448140a38116) (w 0xdc63128504816f 0x18944ca8b3b044d 0x14162b986ee8737 0x6843f785c71571)) (q (w 0x15cc3d4463d833a 0x28046f98dd08d97 0x1f62377c21f0b96 0x284c2f847158ae6) (w 0x9fc2e58a011ba2 0x35c41cd821f843e 0x1c542b58487168e 0x22c005826b0146))) (q (q (w 0xdc410a821e90ef 0x1c542828877019e 0x22c005856b090e 0xec2045c0a304d6) (w 0x7e400c801d0026 0x133c26a860f1552 0x6d40be8ad30592 0x22e13580a30116)) (q (w 0x28e30786010d01 0x1fea0fcc10f1239 0x69c409421f8116 0x1232135cbd7058a) (w 0x46c3d142c981f6 0x204e2e585f086e3 0x21de0cf819d05ed 0x1f22440c29d05f5))))) (q (q (q (q (w 0x2ba3e4c63910ee 0x5ce0aa81731b4e 0x2640c3490982d6 0x1354465491d89ea) (w 0x98c1134969899e 0x76431c8d3e84c7 0x232c2758d4e9327 0xec41d6885a9347)) (q (w 0x2ee42d689a290b7 0x5ca4d1c9690fa2 0xefc49d41738106 0x53a49dc1a719da) (w 0x53e24684bb0daa 0x288a4dbc2a10581 0x3f46cf85b91c1e 0x1baa175c0fd05d6))) (q (q (w 0x36bc0e780c1029e 0x954035806d05fe 0x37a41728d6d10d2 0x3f416c8781053e) (w 0x53e23688ca8183 0x17741008df30ac5 0x15fc28983010bce 0x11b44c289cc88db)) (q (w 0x15fc28980eb0602 0x25c42f288d481d7 0x121c1f489a288db 0x22c26c87fb0116) (w 0x334c0978c7e8bbb 0x26161e7846091ab 0x12322eec90d0bb9 0x1af407049a389be)))) (q (q (q (w 0xafa070c1910d4a 0x236a35ec0e10052 0x25405748db8216 0xa7c35e88689387) (w 0x44416b87fa8d7b 0x22c3e885dd090e 0x62e36e818a9403 0x232c2d784eb01d5)) (q (w 0xfa434189490ff6 0x1af418c84d9123e 0x26ec5978101038a 0x2804416835719be) (w 0x20542ee812b090e 0x223a075c08b110e 0x1b7604586bd8fa2 0x1fea500c6231209))) (q (q (w 0x22c07588430dba 0x169c2bb823e81d7 0x182c30c82f2847f 0x196c1c08d2a8dbb) (w 0x280e3078aa88703 0x2e22509c4e918f9 0x33c41134ab995da 0x183c32f82bd1636)) (q (w 0x174a563c5850b4e 0x16bc2f745d389e6 0x25a458d822708d6 0x1a7c2fe838106f2) (w 0x1f4427b8c731322 0xe066b8839a86f3 0x2dc2569c35b0df9 0xcf47094aef8b72)))))) (q (q (q (q (q (w 0x331448f860f0682 0xa141134b1d8b4e 0x2cee0f08c92850b 0x2cba5bdcbc70f79) (w 0x125c3484b89869e 0x6746db801e892f 0x6c00880170336 0xd541a88e4e9743)) (q (w 0x211a5d1c8df05ca 0x10ac29b4ba58ae6 0x15c4455442f885e 0x2eae23584b89753) (w 0x1c725d8c9c50fe9 0x1a2c2fd471d9c5a 0xb7428d8b71117e 0x2eba345cadf155a))) (q (q (w 0x351c2494b7180da 0xb7c2aa449387aa 0xd5c1754baf891e 0x2ed605c80e09767) (w 0x1c0613d86af0e01 0x1a52356c6ad1015 0xafa5dbc65706b6 0x1bac0d386f50636)) (q (w 0x40444d81cf1b5e 0xa7c4d48b2f05c6 0x157c4e982269773 0x183c3308663167e) (w 0xdb42e38ae51c1a 0x228c414880286db 0x1f842bf836c95cb 0x20d444688b50c76)))) (q (q (q (w 0xc144584bbf9146 0x200c5df884b132e 0x20d445a85930b1a 0x49457243059146) (w 0x223441a8305103a 0xf3c0e28b50860b 0x16442c7854f0aa2 0x22342778571106a)) (q (w 0x1562182c305116a 0x180c34c849b1966 0x13bc32286490bfe 0xc14456863b094e) (w 0xc1645a888d106a 0x156640e89971095 0xc02322c45b030d 0x17245784ae589b2))) (q (q (w 0x126e301849a95e3 0x1d325a8c46b0a29 0x100c271835f0e2e 0x265c202820f0422) (w 0x2892107c5930b1a 0x2404107881d024a 0x223431d858f120e 0x83e4588305106a)) (q (w 0x2fe2108c3eb0949 0x228a1afc5930b22 0xbec0ec804b0ae2 0x1a4c1a7880306be) (w 0x18ec2c78593024a 0x12e41a888d060a 0x83c0258b2d1159 0x49417a404b911a))))) (q (q (q (q (w 0x16442c78d14841f 0xd7e3178954860b 0x382201c59d132d 0x10160c886ab1c12) (w 0x115627a84550a1d 0x168a38bc11905f5 0x11042454425884a 0x28960e38a7292ab)) (q (w 0x5fc22e8053013d 0x78a22ec13f0306 0x29ce2b0855f00c6 0x2a04573832d1789) (w 0x15bc5b4432d8672 0x133c2884bbf8776 0x2f1665983ea9783 0x2f1e09c8bcd07ed))) (q (q (w 0x133c31f89a11a9d 0x2f3e3198d96979b 0x1f44421888f0ff5 0x21ec577887c97a7) (w 0x1fec6628c7d06f2 0x19745e084a910f2 0x3aa1bcc4cf179a 0x21ec345887d12d6)) (q (w 0x21e41bc8887198a 0x133c5e08bcd0952 0x2b544ca43798cba 0x4443348b870d02) (w 0x91c57b81828d17 0x2bbe32e867d1a56 0x2bde56f81c505ed 0x17f4302862310f6)))) (q (q (q (w 0x21f408887d115de 0x130c0ad81be95df 0x2bbc34086830c06 0x3ac56a87d10cba) (w 0x20b420a81110d16 0x12a43e8887906f2 0x2f04267865d179a 0xde60888ad4837f)) (q (w 0x130c0c186031a55 0x1f541bc81550cba 0x2f0426784a90222 0x2f020c1c1bf0116) (w 0x26840c1863f095e 0xde613783828307 0xd062d783410d05 0xa0604b82810e21))) (q (q (w 0x294c469846d1909 0x129402e83eb0502 0x56c1b58125030e 0x259423c863b0826) (w 0xa0627384cf0a26 0x129c14081830fcd 0x205a0c1c4e71782 0x38e2140c8150116)) (q (w 0x1bc3c2446d8bfa 0x1a2e04587648987 0x6c00880170faa 0x1f541ca87fc8e23) (w 0xe543fd41838306 0x1f441ca821e95ab 0x2b520c1c1830116 0x1f541ca421f8fa2))))))))) (q (q (q (q (q (q (q (q (w 0x2bbe1dd8b6895ab 0xb641ca812512f1 0xe5610f808b15aa 0x87c56ac08b0ff9) (w 0x38c43ff4b87872a 0x24b410f87990fe2 0x8f210fc39509b2 0x60c20c823b024a)) (q (w 0x22bc2da85b3170e 0xdc04841838686 0x129201bc16f02da 0x13b4289844f024a) (w 0xd0c34086110306 0x87c3118b870c76 0x2a1c3ea418389b2 0x8ee56a87fa843f))) (q (q (w 0x232a11ec63b1aa5 0x1c421cacba70116 0x60e0c18a9b150e 0xfaa2dac6331321) (w 0x12e2496c44f0032 0x392a543c4cf09aa 0x13542678515125a 0x13b4543492d8952)) (q (w 0xf84725492d925a 0x12a44968a8709da 0xd0c3f484b8925b 0x12a428884e70332) (w 0x13b46524199925a 0x23a62fe88e8925b 0x1fa2543c4e71781 0x223a3f4c4a90686)))) (q (q (q (w 0x66454387e90832 0x17f424d41998952 0x14542278e4a8937 0x666254819909da) (w 0x19f23f4c6071655 0x24c63f488e91262 0x291e4808a470915 0x2a6e09c80230269)) (q (w 0x2b56192831d1b45 0x2cae5ad8b5f0df1 0x2cf25c3c36b11f9 0x2cf630386110c9a) (w 0x154a4f8c57f13e1 0x1e8409c80470092 0x2d665ac83909783 0x4e415280471b61))) (q (q (w 0x2d6417182e71536 0x2cdc3b74a9b9662 0x20b25acc34f06ae 0x21125e6c82f0116) (w 0x6fa5eac8430016 0x12b45494be189d6 0x99c53e81e697d3 0x249430282f505ee)) (q (w 0x249631784ad0d92 0xaaa53ec62f1c89 0x36ca155c581160a 0x7142368dcb0516) (w 0x21f43e88d4b15be 0x1d925fcc58917df 0x1fec43d8bf90242 0x2fe63fd84870556))))) (q (q (q (q (w 0xbdc0eb8bef0ec9 0x18bc6b185890c0a 0x2ff63028af697df 0x1f445fc830717dd) (w 0x2fbe3fd848710f6 0xad4317811b15ed 0xc1a57bcbef10f6 0x2fe624387d10236)) (q (w 0x2fbc5fc8af710f9 0x129c35d4af78ff6 0x17dc201853a97df 0xc8c16282c10346) (w 0x35e403c885a8807 0x2fe646d81d90406 0x1c425ffc5b70bd9 0x162454a4711965a))) (q (q (w 0x2a5614a8a94980b 0x5c00886bb0ea5 0x1d4a35dc4ab0036 0x1f843e8856f01fe) (w 0x1d9c00d8011002e 0x4400b86bb0faa 0x15f40fb4c078036 0x67460387dd0c56)) (q (w 0x5c3f386bb0342 0x10cc00883ca8d77 0x66c2c1853d0a72 0x1aec3ec81a10c3e) (w 0x2802219c7970fce 0x6c3a946bb8b4e 0x1d92500c0170022 0x444ab80671836)))) (q (q (q (w 0x280438a801b002e 0xf3c0cd86bb0eaa 0x1a2c3b886370aca 0x5c00d80110fd6) (w 0x18f24abc19d0342 0xd3c38b877306ae 0x5c008819f0036 0x18f238bc19d0c6e)) (q (w 0x18dc2b085b9120e 0x255c38b819d0342 0x5c0fb47178fba 0x1c520fbc1a1033a) (w 0x102400583cb156a 0x241c2dc8cf70fa2 0x18e43f7877306ae 0x1c5c3ea81f70c62))) (q (q (w 0x6840ce819b12ae 0x5c00887dd0ece 0x108c46847178036 0x23462bf87b88fdf) (w 0x374a38bc7170fba 0x192c2714957884e 0x16d2603cd5d0c97 0xd5c6cf4c0989de)) (q (w 0x15c40058764981b 0x1c5c00b80110036 0x2fb2607c4330f2e 0x6c3b24bed97ee) (w 0x1ef260ac0170022 0x3b43de46798cf2 0x17f43018c1e982f 0x6c3b88c170cf2)))))) (q (q (q (q (q (w 0x1e5c60780170022 0x13e427f8418982f 0x188c2d3853e9833 0x23ba29fc1a10336) (w 0x37408244db89b6 0x1faa082c29f01aa 0x21a418c832309b6 0x180c17081cb020a)) (q (w 0x150c3e583eb094a 0x1dcc14f8c150e2e 0x44c319834f0812 0x87c11183830a06) (w 0x303c3b8821d182e 0x4400d87670866 0x1b3a111c797002e 0x25243f54383888a))) (q (q (w 0x21a426dc3190646 0x6c00b80110ee6 0x72c3d082e4983b 0x1be437186ab0356) (w 0x412610c7e10f96 0x30b64d48c298396 0x1f2c1158c2106a2 0x35406e84db1332)) (q (w 0x1c5c14f8bf1183a 0x87c3b98c150ece 0x1e5c2198c0f182e 0x30c600d80170022) (w 0x1f2c1ab8c291375 0x30543b38717183a 0x303c60b821f0ee6 0x5c00887970866)))) (q (q (q (w 0x1ec1004c298036 0x1f6404f8585052e 0x239444d8503030e 0x30c41c683511842) (w 0x136c4cc8c290ede 0x2fc460e80d501ba 0x66c2048a010446 0x1dc438b821d033a)) (q (w 0x1dcc14f8c150ece 0x1e5c2198c0f043e 0x305c00d80170022 0x116c22f8d66813f) (w 0xfac58c421d8c66 0x61a111c0170832 0x1dbc60c8223043a 0x4400d834f06ae))) (q (q (w 0x30b4434421d802e 0x239410e8c150f96 0x305c10f8773013e 0x1c5c2a18c0f0ee2) (w 0x4400d87670866 0x106210ec797002e 0x2b8424e42239342 0x136411184ed14ba)) (q (w 0x1dcc3b384a916b2 0x88e00d80170022 0x1faa163c0d5058d 0x87410f83230446) (w 0x303c3b8809f182e 0x4400d87670f2e 0xf642aa409f802e 0xe6404f421d8396))))) (q (q (q (q (w 0x127452e83ea843f 0x5840af821f02f2 0x1f4a0afc0170a86 0x116c0c041798c06) (w 0x13c410fc49d1822 0x1e5c472877102be 0x57e008801b002e 0x57c0a0829503f9)) (q (w 0x1e5c04f819d0336 0x50425481468283 0x1e5c47287710f72 0x50600d80170022) (w 0x50405082931741 0x50604f87970f72 0x28042c48a95013d 0x5043e889770fce))) (q (q (w 0x18442e682108283 0x57e319869d0d3e 0x2dea111c44f07d5 0xa4e3de833d0c4a) (w 0x10ce0d0819b145d 0x1ef222fc3190d0d 0x67c06780db16ae 0x18943de449d8336)) (q (w 0xb0224ec0db093a 0x144226dc5f70cde 0x3b45e84717885a 0x23960cd8797013e) (w 0x132c35884df0591 0x1cfc06b80db01a2 0x13144ac852c8593 0x1cfe0928a9c8997)))) (q (q (q (w 0x2566254811312b9 0x257615686251add 0x1ac24bbc4c50ced 0x32ca500c0d301b2) (w 0x14d466a4a2f89ce 0x15fc30786610cc6 0x1dc229acc7d0b8e 0x1dc2570c0e701de)) (q (w 0x1dc258cc10b022a 0x1aa25abc07500f2 0x8845f24b5981a2 0x1ac2494b7b8a36) (w 0xf84578449380da 0x30ac159822695e3 0x1ac02681389743 0x18dc1f08a6697a3))) (q (q (w 0x8d4117839294cf 0x1ac07c813897cb 0x215e28f8856981f 0x33a2608cc570be1) (w 0x10fc4aa4c15853e 0xf1e20e83c692ab 0x188c35d89471c8d 0x26d630e89b4928f)) (q (w 0x52a5aac4f116a9 0x17ca084c1090db2 0x1fc260bc5a90b0a 0x13c440b4c198d92) (w 0x30861378226983b 0x30a61d9849913d9 0x396a2bcc4750af1 0x208a616c46b08e2))))))) (q (q (q (q (q (q (w 0xa064118281165a 0x1f0e65886010f85 0x3082618cbef0fe1 0xc3c2f985f1048e) (w 0x30ce197839c9843 0x30d614a87bd13b1 0xaac1b085091035 0x14262e589e886c3)) (q (w 0x61219fc32f067e 0x11d472d4c3b82aa 0x2a04141832e88eb 0x30d43f849d993b2) (w 0x30f630f8c44986b 0xa0e1418aed0661 0xfaa198c63715e1 0x1292578cc0319ca))) (q (q (w 0x1aaa601c1250c76 0x309a622c06d00d6 0x251c3f84c278c76 0x311e1848b150b4e) (w 0x233262cc4d11859 0x114e229844f11ae 0x2fca466c7bd0e95 0xba42524bf396c2)) (q (w 0x26472d42e98c32 0x173427f85b498c3 0xcc62bb83308b6b 0xf7a24bc4970d29) (w 0x318e1f883f90092 0xbfc33981e51201 0x79632788c51302 0x11425a0c0771681)))) (q (q (q (w 0x31642884451865e 0x18cc5d64c658a2a 0xad408f82f6975b 0x16142f64c678c76) (w 0x139c2768e5a98db 0x76432283ea9913 0x1916579836b126e 0x2a6a49bc22d0721)) (q (w 0x9bc4c8422d845a 0x264632d869d1a56 0x146c5b18bc11b61 0x147c2bd82bc9537) (w 0xec21a83ca857b 0x10d606b8b588077 0x8e6187823904c5 0x9448c426383fa))) (q (q (w 0x4da51cca3901ae 0x113c5ff4b599436 0x9fc56e86ef0812 0x3403a8862889f) (w 0x27044df860104f2 0x9e62c084ab0c56 0x7743db826f05f5 0xc3c168426f8c72)) (q (w 0x32c567430f855a 0x31e31380c7061e 0xc544a180c3159d 0x18e4063861b0622) (w 0x30e31382ad0a3e 0x14e4123803f05a9 0x147c0ee82270376 0x30c00d8627055a))))) (q (q (q (q (w 0x31c1568778818f 0x91c16a40c78c72 0x32e31381bb0a72 0x32c113811b04dd) (w 0x147c00d80c3018e 0xfc56440c3855a 0x5d2063c627037a 0xab428f863903c2)) (q (w 0x32c42d87528197 0xab428f80c70186 0x31e3138c368187 0x32e31c83e71845) (w 0x440cd84331975 0x15dc313851f0186 0x5d623c89bc8187 0x1e9a0eec1271589))) (q (q (w 0x1fea0f0c7a50116 0x2c40b426f8016 0x2242187c8151042 0x2f92255c8830116) (w 0x64436784070316 0x112c259898c8317 0xe3434a869304a6 0x265c21386691696)) (q (w 0x1bbe19189810c9e 0x3223bcc2b31289 0x4ac2ee40c985fe 0x216e19e88fa85ff) (w 0x169c7238d450d75 0x15840ea8a0c90c7 0x6d401f88b318f6 0x23ee2bf851f0c4e)))) (q (q (q (w 0x19d407b84271315 0x19dc259864f1302 0x241c462844b0c9e 0x1f74468863c81ef) (w 0x106464d848091a3 0x1dc40d0819f02ea 0x6c00880170116 0x1ef471887d882eb)) (q (w 0x12740ba86250c46 0x1dc431985b50fa2 0x4400d865b0d16 0x15c472b4175802e) (w 0x1a24468468b8ae6 0x1cb467c88ec91a3 0x250c1ec88f49287 0x2fb420387090ec2))) (q (q (w 0xeec5ae8d5d0a36 0x7c2628c748ec3 0x6c2778b99090a 0x7a47ac0170022) (w 0x62426284ef18ea 0xb5418c838f08fe 0x33c06d87bd0c4e 0x440cf801b11ea)) (q (w 0x1d843ec819b002e 0x1f2c3f0868b11a2 0x1f3416a48f58d12 0x36c23e87bd0c4e) (w 0x6840cd819f019e 0x13bc63a419f8766 0x7c24084c50343 0x4400d819f1732)))))) (q (q (q (q (q (w 0x23443b087d9002e 0x1a243e587e10d16 0x5d43f5834f11ea 0x2c3e841758fa2) (w 0x1f1434581750faa 0xe3a0bac689013e 0x4f4172419f825a 0x2804535413d85c6)) (q (w 0x26423b0c06b0dca 0x156a3e5c4d90c46 0x152a2adcde31686 0x1fbc35889b90772) (w 0xee62de8a790dfa 0xc941c6822f0ce9 0x194c2a482e0845f 0x2cbc26f83b9054a))) (q (q (w 0xb643c0858f118a 0x22fa1dcce3b07aa 0x35321dcc3b90d1e 0x10863f789b90842) (w 0x152e462825d1201 0x31d2347c1191631 0x4945c347cd89b2 0x1f8623c8a2e8fb3)) (q (w 0x2e32229c4ff08a5 0x5f456344ff8c76 0x8fe311823e82fb 0xdb2468c5731835) (w 0x181c4f8436d8c6a 0x251611c8c2091eb 0x3842064c58d0191 0x169c4a3498b8b1e)))) (q (q (q (w 0x1c363868b2a928f 0x2f02082c1910209 0x15b454d49bd8ada 0x20bc64f88449383) (w 0x15c445449f1912a 0x1d5408a8828945f 0x76446d8b151c5e 0x4562b9856b1a42)) (q (w 0x2ccc0da8d790ee9 0x45440d85051796 0x1c1208ac56b0ae2 0x15c4459883315ba) (w 0x4544068b0b036a 0x278441a41158ad6 0x208a2c8c5930b22 0x100a46dc7b301b6))) (q (q (w 0x2786005856b143e 0x3a741e0859d19dd 0xf0619183b308fa 0xd3c07988810bf5) (w 0x22063278907091e 0x35aa2acc58d0ab1 0x7400c8013075a 0x9845394a9b968a)) (q (w 0x284a539c5ed0ac2 0x13ac2894a138cc2 0x1aac1774ac589a2 0x1f1c1a5853a958f) (w 0x16740f8434b836a 0x17841a5831915bb 0x2c664a98af48697 0x2c62595c32517f5))))) (q (q (q (q (w 0x13dc29a4b198c6a 0x2a6c2b98b849667 0x284c4e7846b08e2 0x85c344856b0b8e) (w 0xf2c01a8206842f 0x39fc0d885f308e2 0x30bc282828b0b56 0x275a10bc56b042e)) (q (w 0x31f434f8167066a 0x1a2434585c70a6a 0x273e2358460866b 0x39a24ebc0cf02e1) (w 0x298434f4a9b8ae2 0x85c27b86890d16 0x1a2c5304b458016 0x298600582170d12))) (q (q (w 0x89c0ad84d119ad 0x2d142e68a9b0b9e 0x298457a860b066a 0x1a2434584f7042e) (w 0x11c428943358016 0x135c27b833514c3 0x1744b64335866a 0x17ea4b6c9cd0032)) (q (w 0x1bc239ccc490e72 0x147c31386bf036a 0xf3c2dc88808de3 0x22066908df10c72) (w 0x164420386fb1c39 0x360c3f184df1102 0x17dc005856b148e 0x2a6e39582a30bf2)))) (q (q (q (w 0x121c54d89751075 0x76c02180170116 0x2c2b5800d0de2 0x121c4ba883c9537) (w 0x25d6243897495eb 0x376c52384df0e49 0x360c5a2c5fb0326 0x1e0441d88350c9e)) (q (w 0x22c57a8a9b12ea 0x5c2a1800b0ad6 0x2d124bac1db0a42 0x15ac3278d830b22) (w 0x2a6e3c085430016 0x39dc12880710905 0xb643c0829f0de6 0x1c4c46d40719bb6))) (q (q (w 0x101c1da8483019e 0x1c40cb8c6f0caa 0x1e0429080431bb6 0x2a6c04588b105b2) (w 0x1bc40ed85210a86 0xa7c005856b001a 0x2a6e19a897505b2 0x1ed414a80750401)) (q (w 0x246406088530346 0x22f4005856b13c2 0x3cc6614af58116 0x1aa403a86eb027a) (w 0x36c06e80d50f6a 0xa7c3c08a9b15ea 0x150c19a897505b2 0x25b24bac1db0086)))))))) (q (q (q (q (q (q (q (w 0x17b42b185a907ca 0x54c2dc8c2d1636 0x203c1368b9d02aa 0x13143cd8c35021e) (w 0x120c23f80cf0d4e 0x220440682a70df6 0x1c9439c84070326 0x291c6ed84dd09be)) (q (w 0x208c408864f1b06 0x1bc44ba881d104a 0x15ac045848703b6 0x5c2a183350016) (w 0x64e2908043001a 0x262c2b1824d1c35 0xd5c5ce822f0b72 0xa9432782d90a86))) (q (q (w 0x360c26e84df0e72 0x15ac3278a470fc6 0xb643c085430016 0xf9604588090fea) (w 0xf94196c32d0fe1 0x291c26f8739053e 0x5c2a183350ad6 0x1f8c3278d830a42)) (q (w 0x22c0c988090e4e 0x50c3cc43e58016 0x200c06784070d4e 0x131c26f8b649103) (w 0x193c6c180431102 0x22c40487270fc6 0x64c1f2805700be 0xf9640186fa80bf)))) (q (q (q (w 0x12042638739054e 0x150c393805f0906 0x193c6c185210086 0x22c0c988090fc6) (w 0x1fcc06187f080bf 0x1ce415183e49103 0x120c24083a5098e 0x360c29080430a86)) (q (w 0x22c40487e30c9e 0x2d2c203496d9102 0x125c2fd84df0572 0x1cac691876b032e) (w 0x1f8c02f888112da 0x10c2a1864f1b06 0x22c0c988090a42 0x17e19a81931016))) (q (q (w 0x20a41a786ef1629 0xf740908b3b108e 0x64e42e81670a86 0x36406787130f51) (w 0xa9c37d86ab0906 0x1ce414e81931616 0x15cc44c885d0e52 0x193c6c180430a86)) (q (w 0x15ac52384df0fc6 0x59c0ed808b162e 0x17c00583351612 0x64e26280e480bf) (w 0x86c37d875508fe 0x122c07980b909be 0x2c2b98899091e 0x2cbc0728a6c832f))))) (q (q (q (q (w 0x11fc1ab84c51c12 0x65c1e783ed022a 0x59c58a8e79108e 0xcd458487e30e2a) (w 0x217444c808b162e 0x168a08ac00b0ae6 0x10143af89b91a62 0x193c06e80d51a46)) (q (w 0x24440ec8b0a832f 0x20a60b3856b148e 0x211c41484dd0229 0x17c0cb8b151cc2) (w 0x1f8c3278d8302ce 0x22c58b83351612 0x15cc3d4885d1132 0x2fc37d41158016))) (q (q (w 0xfb4263848f0e72 0x15cc6c184830902 0x137c24b40bf8016 0x45224bc76b080e) (w 0x217424b80bf0d4e 0x360c3f185731132 0x2c240458b170c9e 0x45619a85430016)) (q (w 0x123c58580f305ad 0x1c5408a83d70cb2 0x456005848702ce 0x203415c897701c9) (w 0x50c03c87730de2 0x3943b942b9819e 0xae424084c50436 0x15ac24389930f3a)))) (q (q (q (w 0x3cc28f805f0016 0x137c39c84dd091e 0x193c6c187e30916 0xae608a85210a86) (w 0x8a43fa85a3132d 0x2cfc3ac8369138a 0x200c44087f30e0e 0x137c6c182b90f72)) (q (w 0x14842b5864f0fc6 0x3cc00581150a3e 0xae624584dd091e 0xae440589931079) (w 0x15ac24383d70cb2 0x147c02f83350016 0x170215cc007022a 0x20d215cc2b901f6))) (q (q (w 0x2fa2e0c8031326 0x1f8c3278483074a 0x1e043538496817f 0x2fc06d88811326) (w 0x150c2b584870b82 0x360c3f1800b0a3e 0x131428843a58c9e 0xfb426e847f0e0f)) (q (w 0x2c1d28a231a1a 0x12bc15c811500be 0xe9631f84870256 0xfb406c80d3158d) (w 0x20f45118d8507a2 0x22d443a880b1326 0x2c2b58487074a 0x45428f805f066a)))))) (q (q (q (q (q (w 0x177c10343a58572 0x1bc447d8539006a 0x147c31386bf036a 0x4f466683f287db) (w 0x382437583d112aa 0x35423f86ab0d52 0xa7c4f083c101ba 0x150c2b583ed104a)) (q (w 0x2c40588b50d16 0x264c41e8e8110a6 0x15ac34587b51016 0x64415c851f00be) (w 0x121c19a8115074a 0x7e439743c18016 0x2444010802b09ba 0x1b1c407825101be))) (q (q (w 0x125c06781970de6 0x15ac1f68591017e 0x2c0c885210a86 0x27c3278d830fc6) (w 0x8437841f985b2 0x1bbc597879b0d6a 0x1e7c3d68357092e 0x150c005856b03f2)) (q (w 0x193c6c187e30322 0x11fc0c9875283f3 0x137c06f83e50042 0x65c3638b2f09ba) (w 0x2fc24b83571222 0x7e43cc88030fea 0x1f8c0c885210a86 0x20320c9c64f1b06)))) (q (q (q (w 0x65c440899307da 0x27c0c985c1017e 0x14842a1856b090e 0x1f8c00581910a3e) (w 0x2aba0c9c64f1b06 0xe9400581930ad6 0xf0402f81150572 0x2fc0cb832c83f3)) (q (w 0x64c0fc87b91006 0xf0432787e31b06 0xae4290805f0a86 0x64e08a83a50322) (w 0x12f20cbcc79092d 0x275c0b6803b02a6 0x1eec0e78319049a 0x33c29088511376))) (q (q (w 0x1aa4375847f098a 0xed424180d501ba 0x20ec32c8071032e 0x17c28f84871326) (w 0x150c45e8ddb1162 0x1fac40483ed1046 0x2c2b58335022a 0x3a04045819310e2)) (q (w 0x22c0c988090fd6 0x2f2c389877480bf 0x1a9c18480210f56 0x2fc03886b5019e) (w 0x1414617865904a2 0x360c43081970de6 0x28bc3f188a30c9e 0x15c402f8ba90116))))) (q (q (q (q (w 0x1dd2038c3350016 0x28403c845d02a2 0x4446ac895f0126 0xd641a9818b0912) (w 0x265c0678867069e 0x21244f083230dde 0x193c6c187ab138a 0x218445187dd0fc6)) (q (w 0x1c440f834b0612 0x28bc2b58505185e 0x15c419a8ba90116 0x2fa050c05f0016) (w 0x28406d840f01f6 0x1c440f834b0612 0x30bc2b585711146 0x2ea40458a2f0a0a))) (q (q (w 0xcd402fc00b00be 0x7c4119899880e3 0x8f43b940a1864e 0x19da05fc3ad075e) (w 0x2e1208ac6510966 0x21ea0b6c47108d6 0x1a9a0c5c8890116 0x64e09d813901f2)) (q (w 0x1ac35a86a70f5d 0x8420c9c19300da 0x5631d8015023e 0x213c42180711089) (w 0x73e07782cc832f 0x188c2d38af91551 0x8465f4892483f3 0x190211ec3cf12b1)))) (q (q (q (w 0x151451142518b06 0x13c438b8a848573 0x52402c8b54865b 0x44c4ac84a91522) (w 0xcd6045887c8293 0x1f321a5cc550c95 0xcd444543a589e2 0x11c41808e68866b)) (q (w 0x144c19a89a109b2 0xf0619a84f109b2 0x24021e8c4450f19 0x89a1f2c4430882) (w 0x110e30b82b31a32 0x117612a825d0aa9 0xf1e1fb83c707e9 0x1452244c4fd02b1))) (q (q (w 0x10b428a445388a6 0x12b4084442d8a22 0x18fc47380cf11b6 0x126a084c809110a) (w 0x9144424497978a 0x2142084c1790212 0x236c20741799736 0x18fc4738a5b0f66)) (q (w 0x42444988850b12 0x3cc3e941099012 0xd7c0bc88a8848b 0x1ecc07e883b060e) (w 0x3cc1228893130e 0x187c44f88850212 0x1fac45886030c0a 0x1b2440441099012))))))) (q (q (q (w 0x3f467a883a82f3 0x224c08481790f66 0x2320bcc8090b12 0x5e4449810914c6) (w 0x23c2046c80917de 0x3cc1af410988e2 0xa9412d8b3082f3 0x33ec36f86af0d4a)) (q (w 0x1d8c5b480290466 0x55467342458a36 0x23403888b884b7 0x198427e869c86bf) (w 0x158c02e8272897b 0x2f2202ec57703be 0x362c36c41df8bfe 0x22141af88930296))) (w 0x22141af88930952 0x27381da 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,991299),(5,66527433515093),(9,119860593524869),(10,69521425950599287018021011),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(23,936845489248256133),(24,32040223829836485148057604),(27,8117486230121823289488),(29,1613965),(30,14965989398),(31,9003056068993060470933),(34,6235476935654773530676),(37,7181353014),(45,88255274563518880117104644),(46,71939609694261269792940167),(47,139646097612885),(50,7305658333200229924999),(56,8120885333),(63,125351507066965),(69,16979255381),(70,16913473660),(73,118759537975444),(79,12886237208),(80,572025875844210733),(81,139103456428220),(84,824248351939559476),(85,1076485112491466790),(86,95119098388615),(91,1098977826559041689),(94,155037179535383),(95,534855082711522775972787028022),(96,3763527634444456501268),(97,127008962437301),(98,490925348289396781),(99,1044961022799421613),(100,4021678473083544305710),(101,8560329705974398378119),(112,3099161102320341663748),(114,122060555886739),(117,1144053409076641879),(123,314474552821518694062750154812),(127,6235476935654773530689),(129,468430992874053709),(130,212951378718396210410770571270),(132,1135026966892232828),(138,68725852823612),(139,9371914347487110922366),(142,14429888659),(158,10847144912743133528070),(160,10939588632),(164,118211325739161),(167,981899631423266900),(172,122060489080982),(175,77077507502623843809411206),(179,125355600846953),(182,125358957011044),(185,698140965102223493),(186,1148523470914871417),(188,1121502422369714199),(189,7674705805214861066376),(190,1139548709803647145),(193,16980123831),(197,139103523487844),(198,1116993323036344440),(200,548888),(201,15089819494550314680345),(202,218259904036963),(203,136353804714048),(204,139102650900633),(207,2398355985746165424149),(208,140202498252945),(212,1315079681447600132),(213,1315106069726666756),(220,12148121733),(223,1139532766213251156),(224,9408965512753544028335),(225,574473093641755076055350427813),(230,1148554806257565748),(231,846776246755074181),(238,1040449723704950919),(239,138000857333908),(240,139102583455768),(241,819750800968704134),(242,38388006936216147407142964),(243,1035923583082487942),(244,1035927981531652230),(245,1148555360443424943),(247,13691822215),(248,69827377856572),(250,554003234286264358),(251,1108013067185864867),(252,1139536612960993444),(253,71937727887663422805671988),(261,139104932913321),(263,1108003718585311410),(264,136901479833750),(265,1806001728584532012),(267,140199343366249),(269,92919001432197),(270,495453140528062471),(271,67103352950410354069995654),(272,468430992672546863),(273,126457864577158),(274,105014568083509),(275,102266259734690),(278,17613609744134922034277388468646780950),(279,563017027993190445),(283,604186074354943536044875063464),(284,105016045478050),(285,16980295848),(286,14429659207),(287,9335092958717722132648),(288,815235105438089240),(289,9335079442970970595496),(290,1182081070102621274382749162847808695665074182),(296,136905574097111),(299,30239925592079),(301,137453853434066),(305,57733181517058012800630920),(309,2150185501824687082370019671310342),(310,8191345249715840270484),(311,92367097757783),(312,140202632142998),(313,1135006623242330236),(316,75264155693712743333150873),(320,136901278269492),(321,1139536612759576738),(322,837766849014022289),(326,14647012062339038109700),(329,139101174259764),(332,106115624304785),(333,7084401001952498221200),(340,9224241336049080877218),(341,1121523315171057833),(348,3874280174073072115737),(350,1139537714687090857),(355,14647097636781151133702),(356,8214690354359640390107274043138069),(357,869294245227544724),(358,103366241058964),(363,8523359632990726799510),(372,74357129229051205103542439),(373,70126220505415531538866201),(375,119688268305295010664316994),(376,104465886920854),(380,382835107532316694),(383,139103723773977),(384,14899970255),(385,37480611536681379645997122),(386,66527634972742),(387,75264155630643656852258966),(388,1035926878462746676),(389,4612176961917619044372),(391,1117010367412502580),(395,14905446628856175190060),(404,1824030971037630470),(405,37480611392548597437677612),(406,14497276109),(407,106115557081250),(408,127008962699471),(410,139103657705574),(411,139100905914530),(412,12953493677),(415,623991906020791995925701984418),(416,139102986444973),(419,20771439044079435217917081348699865134),(421,262472003489939295253937274900),(422,140204712411286),(431,138546787311701),(432,75263528301731913011109940),(433,1040440377856041110),(434,103366240944275),(435,936844939492425864),(436,8191178623127905386646),(438,9408884439711967797410),(440,6752319061932744146996),(442,136904701575337),(443,1148544910854791304),(444,9372022455321329352886),(448,1139531664151920802),(449,2150170653798176453410861072367660),(458,1139530566855147724),(460,106115624304809),(461,9335043392732535292066),(465,80273342496835),(466,16980304017),(469,887298196832829572),(470,896305396087570564),(471,950348591616016516),(472,124804368744580),(476,314474553005995162341541863468),(480,16980426854),(481,4095641094161963606038),(483,97926828761958441661038596),(485,13691822212),(486,15302434948),(488,69827377619015),(494,12953510057),(495,12027736550504854511622),(498,69827377635407),(500,1802447),(501,126457663250566),(502,8560329707621384003746),(503,1130507972356915350),(512,8486312969671767654425),(513,70126147029208501911461908),(514,2535563671855190409825249164050436),(515,15053020595190753755202),(517,923326993851793540),(519,391859898503315476),(520,932334193106534532),(522,17114833079),(523,986377388634980484),(524,119860593524899),(525,139104865493112),(527,1117012568382251128),(528,572025879132741702),(530,1639370194458026028),(532,1116971880478351369),(534,14899937485),(535,9003056068993060839629),(536,114360954527880),(537,1099005867796832419),(538,14499438108649850052614),(539,1148517422460141730),(542,14831886421),(545,73752924429535288409530530),(548,38387453479846891496267846),(550,1139532215585603648),(551,41875671929316933228195573195106255017),(552,106114550407330),(553,1148539965267435727),(554,990910679170400406),(555,14966907031),(558,468430990793498671),(559,851227062508625945),(566,134702926586022),(570,8043721781721263382580),(580,140202430939286),(584,56631157776406),(585,257522661627167861782427672585),(587,609140554521360683072675791054),(588,1139536614571671721),(589,1103503968993730758),(590,1139500321626857493),(591,9076843046387410395302),(593,32038895686787773938122796),(597,139104865665144),(603,32039965692530637859733531),(604,119860593524904),(606,140204243116222),(607,118761216073925),(609,79170474549257),(613,76471494534826903252738116),(614,1139537714687058082),(617,1139532215585275928),(621,563017579627978772),(626,1139547059999326328),(639,968378385771675814),(642,126459139006569),(643,17114259609),(644,76170886965428709299183788),(646,1148538865755807952),(654,216060880781411),(658,1116976830361927800),(660,454917993894551572),(666,1148544913472037026),(669,1062977070777794724),(671,139103590449315),(672,468421095188398085),(677,69827377741871),(683,311994441502525245713119985710),(684,864790092891242603),(685,2576140874392781205153698860638252),(686,17114800359),(689,1071984270166769830),(691,17114800357),(700,1139538262832316561),(707,4538191810746502094868),(709,123616465476724470424158212),(714,52232909922372),(715,136354274590840),(716,1139536611954204825),(717,139100368961684),(721,1639370194458083372),(722,37480722203628425615786028),(730,140204712845519),(731,1135037413527748780),(737,1648378493358686254),(738,1648386740299874350),(745,140204712976591),(748,1139542110183596194),(749,75264155684703895750516887),(750,139103724306519),(752,1031427681043259561),(753,1076475222860218556),(798,127558852305022),(800,136905574121687),(802,8191250691168042033302),(803,1121530463137759401),(804,16712007896),(805,32040039506532928642973762),(809,68726053888055),(819,1144052860663316671),(822,144296838723723622877905568947629688242180),(828,134151358545972),(833,139104060407996),(835,382838957366747161),(838,14027366532),(839,824242854582845526),(847,140203706269886),(848,1135032458745126981),(850,1751936540138848260),(851,15089819494548301324294),(853,1787965337157812228),(854,1144014372185055295),(855,1751958533056086060),(856,1823994134176776196),(857,3318039),(858,1842008532686258180),(859,9371981942711529709673),(860,136354408792184),(861,139103724937380),(862,139101174308948),(864,3252501),(866,3318037),(868,16711491737),(869,1026904286045216792),(870,572024227247915055),(871,262470492037476332793191841836),(872,140204444647593),(873,3186971),(874,3219739),(875,3350811),(877,3318049),(878,116011228913830),(880,3219749),(881,3252517),(883,3350821),(884,3186983),(886,3252519),(887,38388006918186353922916405),(888,8560329707621384003716),(889,3350823),(890,1769972931565568044),(891,14646976032994075500562),(892,1783483730447679532),(893,32039855016569794759639046),(894,1819512527466643500),(895,1842030525603495980),(896,3910970979345934680080),(898,815247201072857241),(899,14899937373),(900,14499618272979467206722),(901,14794766178158820032578),(902,14610384306913283522592),(903,25389877416323669033009156),(904,16980582563),(906,125355265302633),(907,122060287910093),(908,53882311630898),(909,3318085),(910,11990775497364351410180),(912,3252551),(914,14942340130748496445506),(915,5839020087),(916,14610298737421724516418),(917,5704802357),(918,544992186539229222),(922,3318097),(925,1139538264443338916),(926,37480611536681379444654146),(927,8191322743263783567505),(928,1121530463203934262),(930,1580799754298769412),(932,3318111),(933,127008022741145),(935,9224371956933029675195),(936,80273342496875),(937,92368775725188),(938,1026900988382969956),(942,1026920776303296532),(944,10810246937489835237385),(945,468430992873914404),(946,80273342496852),(947,864771401797632064),(950,1134987379439861884),(951,1143994578694602878),(952,963850593599782998),(953,819735405523927094),(954,1035908187637710950),(956,860288146155643045),(960,1491011),(961,684627416702812184),(970,544996034964398118),(976,544992186538844167),(977,810728206269186100),(987,8781695141208258961583),(991,125906363785389),(993,140204444541144),(995,1031424932129874068),(996,127005875339414),(997,9408979023552896024738),(998,16980361361),(999,139103791849648),(1003,50583239565337),(1004,118210453495986),(1005,136904567070889),(1007,16712007895),(1008,1108005919353659527),(1010,13691822245),(1012,1130522268155822230),(1014,16980222145),(1015,57180846399558),(1020,3837377668281373466660),(1026,563017030409134125),(1033,1044962121103048879),(1045,73752887527039391577047177),(1051,17114562705),(1056,1117012568181407864),(1062,1139536062198382740),(1067,8560329707622524969126),(1069,139101174407330),(1071,130857454837965),(1073,1139544861647347933),(1074,1148556459015700687),(1075,68725584339004),(1076,32989040254996),(1077,1040435979809603753),(1079,1116972980930379896),(1081,1035926876180766772),(1083,135252212474006),(1095,139101174309026),(1101,454899300049502253),(1106,1103503969262198971),(1111,16980476097),(1113,1112516666678747300),(1115,121509860868160),(1119,6912983127),(1120,1107989974220185750),(1121,103366241099909),(1122,69827377741886),(1123,95118830026900),(1124,3210116310531607797785),(1125,119860593524820),(1126,1040449723503419444),(1127,3837386676579804168214),(1128,544991085953859592),(1129,131401304367238),(1130,468422194498838549),(1131,140203706269907),(1132,35735805804561),(1133,9297969744653746610197),(1134,122609238179892),(1135,34088551882774),(1136,1148536666665402518),(1137,103366240919692),(1138,12148039704),(1140,139104798736604),(1141,106115691282594),(1142,495453140528439366),(1143,1148557009576755388),(1144,1135026966690889852),(1145,1148544913472061602),(1146,9335183031808640229538),(1147,140200014823574),(1148,140200014921878),(1150,968378385771675798),(1151,118478567708927282362368006),(1152,69827377872990),(1153,1098977826559041684),(1154,1099008066954502308),(1155,69827377872958),(1156,66496491662127333733630085),(1157,16711999669),(1158,16980582631),(1159,572024229194113079),(1160,572025878461554743),(1161,1040449722765156487),(1162,135802303979668),(1163,14765719757),(1164,30240126828564),(1165,12953551017),(1166,113812205387921),(1167,139103590645948),(1168,16712106199),(1169,968374537145360519),(1171,134153036538003),(1172,6641512461512252776500),(1173,1139548159443738805),(1174,118761685901457),(1175,1062977069368598703),(1176,76473265944738765915865238),(1177,1144039658134085701),(1178,140202632241302),(1179,292768064733552672),(1180,2150158272886700134584116373004294),(1181,468429890140667909),(1182,14832746643),(1183,74962108724252676436459620),(1184,84122639433780),(1185,906210194384796718875747663942),(1186,1044949475578585250),(1187,1139537714687344809),(1188,16980222140),(1189,945856537129287827),(1190,8781695141206178586793),(1191,32039855016569791471304710),(1192,855784546259771542),(1193,1148522920622260386),(1194,5839134799),(1195,32947139713126520442175554),(1196,14430027929),(1197,571992890495336480),(1198,9408979012556504359093),(1199,824251650810216583),(1200,1139541563179573456),(1201,116010759012502),(1202,139102919516314),(1203,1139532766012637389),(1204,139103053660244),(1205,16980590773),(1207,1144045712428294318),(1208,139104060407987),(1209,12953567401),(1212,118208439959606),(1213,139100503318676),(1214,16980361432),(1215,12953452709),(1216,69827377725500),(1217,571992890495352870),(1218,8781650092566124806215),(1220,74357940935341591244529842),(1221,4095636594410358423596),(1222,274854729019115366590001463342),(1223,126457663250599),(1224,77078356160953570572337314),(1226,1139514621721690274),(1227,563017030878896181),(1228,32989040255012),(1229,103912238432364),(1230,1148553159809269922),(1231,6778749013),(1232,16980336855),(1233,69825095983126),(1234,1148554259388268664),(1235,468430989786751023),(1236,34088551882790),(1237,76774980764688875326193806),(1238,81919790981188),(1239,130300517498972),(1240,9076897063191639670932),(1241,74357940935341591244529847),(1242,139104663568484),(1243,32989308690452),(1244,69827377856604),(1245,571992890495377446),(1246,36573806527539157284364295),(1247,136905708339381),(1248,1349339381350536310497796526711815125044707332),(1249,936828446482432135),(1251,626468995062089370050976153762),(1252,1026926273861558336),(1253,105007051874342),(1254,117661570228358),(1255,1071978770998018190),(1256,106115624206397),(1257,8781695134059420057773),(1258,8412580035473550254105),(1260,1581218),(1261,810727101253754889),(1262,609136625549358421578226147490),(1263,454914145603985433),(1265,4612068860133533720601),(1266,8412535003326976540692),(1267,106115489980583),(1268,9298230997419579277484),(1269,8412534999476605460505),(1270,1026919676791791668),(1271,1071984268623085677),(1272,76774685616783690067050544),(1273,1026920776303419446),(1274,563017029805252677),(1275,1139532215585505332),(1276,1098981675453816996),(1277,9076653868811560468633),(1278,391859900516835353),(1279,382836208453320729),(1280,14942245541958624911366),(1281,139103590703292),(1282,4612100396326712680473),(1283,58035080926042198874169369),(1284,4612172464368527114300),(1285,869298644079460514),(1286,103915996954786),(1287,1044962114592628775),(1288,9371972879434429931545),(1289,17114652891),(1290,1098977826827509908),(1291,382835108740366361),(1292,2576168108166656024956687278940204),(1293,92368640614409),(1294,4686035992509705363511),(1295,13221142548),(1296,69825297104947),(1297,47833453879321),(1298,4058752127208975163439),(1299,12953452605),(1300,13221199957),(1301,1040437078246555702),(1302,112163542253718),(1303,1135033558257049705),(1304,563009331411722260),(1305,140204712976574),(1306,30240126844950),(1307,1108020211259728022),(1308,247727118711201797),(1309,936845491127328910),(1310,563000534983155732),(1311,17114562776),(1312,13745371906055),(1313,936843839980814476),(1314,1148553160883421371),(1316,752170961121763381),(1317,104465886945415),(1318,9999974485),(1319,68725181620244),(1320,1044961021591421101),(1321,113260906021007),(1322,122055858217102),(1323,16980025497),(1324,70126147029229946415054908),(1326,990910679707410631),(1327,9002835366219214913669),(1328,14899970253),(1329,16712106215),(1330,631419243840446821342454792354),(1331,1040450275608510671),(1332,1108005919353659590),(1333,6778691604),(1335,140204511772862),(1336,1026926273861517332),(1337,4990062093292194452270971035762856),(1338,140204713083068),(1339,1107994922022486151),(1340,314470321470415540720478142508),(1341,9150233644881338966041),(1342,140204511797431),(1343,108307600023577),(1344,12953551010),(1345,8191178622027722571918),(1347,139102919524567),(1348,14497276111),(1349,1769677),(1350,14899962072),(1351,14698610903),(1353,16711999704),(1354,127556302217379),(1355,1139548708260118696),(1356,46731727372293),(1358,8191178622027722571921),(1359,1067456477390913684),(1360,95669055668379),(1361,103366240837765),(1362,562985691240636436),(1363,105014636109975),(1364,139105000005820),(1365,126457663250575),(1366,6912925718),(1368,124806717800596),(1369,9408965512751396298927),(1370,1112516666678870180),(1371,74356280534697629862477956),(1372,9335151500565344010402),(1373,2150098845719558045365482201071620),(1374,1040457422433992870),(1375,17614360195764928077432756408097587204),(1376,12953550911),(1377,9076622340863510519943),(1378,1794256),(1380,1031423832416747653),(1381,1108016912255041711),(1382,1107986125795221654),(1383,1040435979809628310),(1384,2535563671855448907461402672087084),(1385,122106193731488467680346156),(1386,21104029996757999467943174895263260718),(1387,139105000005837),(1388,32947139744644019507281964),(1389,96766755176584),(1390,130300651741244),(1391,56631627538470),(1392,7896021699202881994838),(1393,37480611523167831783391252),(1394,16980361423),(1395,106114684649634),(1396,1121500773102297223),(1397,88255274473445787856699396),(1398,1139516821281816738),(1399,486445941273698389),(1400,631423777459952433327488295118),(1401,106115154362518),(1403,1121521663822454868),(1405,9335083946571133788180),(1406,9408947485157673500834),(1407,125355601207437),(1408,1121499673590669476),(1409,70126220757663846895992982),(1410,136904768413877),(1411,2576128490155799620174094575067180),(1413,1026920778719633462),(1414,125352446599252),(1415,63777589254200074196631684),(1416,122060556402895),(1417,140202498261199),(1418,1026919679208005684),(1419,1135032458745421929),(1420,1148539963052490914),(1421,102266461036706),(1422,76473561146694287958220968),(1423,544994935452770340),(1424,131400163344446),(1425,1098981675319574661),(1426,139100503318681),(1427,136904097530009),(1428,815233455163998292),(1429,562985690569318417),(1430,16980582615),(1431,47832917008403),(1432,34088551653395),(1433,140203236073634),(1434,136904701681880),(1435,140204712845502),(1436,1148557007630278818),(1438,9261238420729274294334),(1440,936845490858893445),(1441,69822679752751),(1443,14831755284),(1444,70126220933327874010955926),(1445,16912310332),(1446,68725651243067),(1447,69827176046639),(1448,14899937487),(1449,32039854998555396720312336),(1451,7895967656007152246870),(1452,756683903913345044),(1453,563000535318634528),(1454,68726255427661),(1455,68725651284027),(1456,468430992672219143),(1459,468430992672809039),(1460,486445941273698372),(1461,1130504121851306078),(1462,1148557008099983522),(1463,69826370822199),(1464,468429891281559557),(1465,69825297129531),(1466,170158797759884624772029103481517764886572),(1467,140203236507838),(1468,571993285661066193087746924678),(1469,3837386693622905561120),(1470,572025876515348512),(1471,4612176966318350024741),(1472,108312969494662),(1473,37782769240639187515318308),(1474,1026940575633997924),(1476,105009199374355),(1477,999917878962077719),(1479,114905944981512),(1480,5704917069),(1481,1139544860908699810),(1482,8707908163812231250052),(1483,140204713099471),(1484,35735805788177),(1486,572024230267854903),(1487,269902968788186869195566759980),(1488,74356059173766546995822742),(1489,2150187977402165231818591191613446),(1490,1026926276277772352),(1491,981902380337037398),(1492,1144040757646008425),(1493,119860794851496),(1494,9408839394919600980130),(1495,33249297426088228964261943),(1496,100616589557824),(1497,70126220505415531740192793),(1498,3099161103420054618116),(1499,69825297080375),(1500,17614340000019892293845105676510470190),(1501,108308875231240),(1502,77078097870501145153880262),(1503,59380540940373),(1505,140202162446514),(1507,4990022472863264538348699038982152),(1509,1031423831812808851),(1510,139102583701558),(1511,140204511518913),(1512,21442624430087),(1513,16979230784),(1514,963875881494577216),(1515,454899300049461268),(1516,140202162446517),(1517,77078097870501143609884817),(1518,968379483134885942),(1519,114360954527884),(1520,139102918746196),(1521,15053002578593220976646),(1522,59927746158624),(1523,563007134804754509),(1524,16711999641),(1525,144296838723706290810587421937615168020501),(1526,468430992672677956),(1527,16711868585),(1528,463906499438460975),(1529,3837386691972967055367),(1530,144296838723706290810476723457673614475268),(1531,468430992672694351),(1532,70126220757662197494333593),(1533,292766964148019217),(1534,74357977635137014018646103),(1536,9408965512753544028359),(1537,999917328870719671),(1538,136901010202787),(1539,2535563674273669517611378934382658),(1540,140204713033943),(1541,68726725025851),(1542,572017630178107414),(1543,30238717452295),(1544,71939646596776407676010630),(1545,986372990856986758),(1546,562985691240636452),(1547,1031438677635891369),(1548,136901278507060),(1550,122607626797108),(1551,135254360342681),(1554,1067410293070250052),(1555,8191327264458147291289),(1556,76472675468758574866931764),(1557,9076667379610442629270),(1558,119860794654772),(1559,126455112474729),(1560,136903627538484),(1561,869299193499730082),(1562,12953485364),(1564,92369245610118),(1565,122060489080974),(1566,16711999717),(1567,100616589467780),(1568,99517077823622),(1569,74357424264358147099312296),(1570,1787965337627672585),(1571,9334971334585184231476),(1573,1148555360443678927),(1574,468429893161099300),(1575,56631627522084),(1576,1035925232349929606),(1577,125906229543045),(1578,52232909922324),(1579,71939646596776409890603142),(1580,121510062096436),(1581,105011884302446),(1582,131404458352765),(1583,46733808017433),(1584,8043699249427126542388),(1585,98531291680774055686422596),(1586,122060287672372),(1587,118209782268051),(1588,114903663280136),(1589,549493034166034453),(1590,8781713154505847472297),(1591,67076786413621),(1592,67074706038837),(1593,17114579119),(1594,14899970193),(1595,468429893160902701),(1597,1031427680908943508),(1599,5839020054),(1600,1071986467646464175),(1601,17114456254),(1602,7932955736241568268438),(1603,75323526398020),(1604,1004420928095289396),(1606,8191327264457945718919),(1607,17114341564),(1608,17114710206),(1611,14899871837),(1615,571992890830938160),(1617,17593863929873),(1619,136899466543252),(1622,16712122597),(1623,972895729294188680),(1624,136905574113496),(1627,999917878962151559),(1630,16711983320),(1631,120960776274015),(1633,84122706968597),(1634,139105000005852),(1635,1040457422433755271),(1641,6979870728),(1644,6715299436706505596949),(1645,69827377520690),(1646,571992890495352854),(1647,571992890495377430),(1648,4685864843627626668057),(1649,17114530000),(1653,112711754195080),(1654,454892702778163205),(1657,1108001519562055830),(1661,88255422209552704338296836),(1662,1107986124788383891),(1664,68723436593188),(1668,1044961020786090148),(1669,1031424932129833108),(1673,16980336821),(1675,999908531435126919),(1676,1099004218327802025),(1678,2576128490155799620174094440783916),(1679,88859885128368867582066694),(1681,15089819494550180372486),(1682,981897982155882520),(1683,6715425574331791884309),(1684,1819482839713095684),(1689,139104933036201),(1690,999917328065290393),(1691,2028404388097684947838993942331398),(1693,68725584339012),(1694,56630687752217),(1696,9335097462319832539309),(1699,56630687506451),(1701,136905573720233),(1706,121504558719036),(1707,33539064520742),(1708,100617059377302),(1709,495453140528414807),(1710,68726255476821),(1721,1324087980348203017),(1723,51682885181459),(1728,47832447107091),(1729,68727664713805),(1736,8191345280504581963926),(1737,1148536116573946006),(1738,1818829),(1740,563017029805154349),(1745,2576128491667288936085707345477676),(1746,544991085618315332),(1749,1121515609998917656),(1750,1116976830227726456),(1751,30830043577577798159613956),(1753,105015642783906),(1754,14647129172424775868422),(1757,32038674285319895036256262),(1758,139104932520105),(1760,468430992874053668),(1763,572013781216305199),(1764,999917878961954963),(1765,1044931881915957381),(1766,120960709165209),(1770,14905446628856040955950),(1773,8523538511),(1779,69825901322327),(1780,391847256133115929),(1781,16980476092),(1784,1071983720276615337),(1788,9076870068535266394247),(1790,163422896224259102404061036553),(1791,99516071198856),(1794,69826370871355),(1795,382835107062530056),(1796,119688268305299409180672066),(1807,563017030879060045),(1808,135802303979684),(1809,10134282327),(1810,572008833883758630),(1811,68726725271643),(1813,135252682399907),(1814,15089828501747556081668),(1816,55531041890329),(1817,68726724976693),(1819,1315079681447600149),(1821,56630687752199),(1822,68726725238869),(1827,1099008066954502340),(1831,32040297616812779986280454),(1833,14905541226988472623148),(1837,981897982156111924),(1841,2150170653798250262905154383044652),(1844,1035947774888738918),(1847,1148544911861424294),(1852,106115020169378),(1855,125907236135081),(1856,12953395362),(1868,88859885128367218314625047),(1872,67623992074276)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722927 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a4086847b11c1 0x9ce1398808821b 0x2d4a27ec56d16d1 0x24e22a2c4c70992) (w 0x164628d83d917ce 0x16da2e0c6a717c5 0x7c2124c2490872 0x2e7a21cc5a118ee)) (q (w 0x16de39287691286 0x4da328c59f1c3d 0x2e72071ce2d01c6 0x158c41285b90c9e) (w 0xa0424783cf1cde 0x3f40e28c35101e 0x150c4394281901a 0x1a2e5658c428cb3))) (q (q (w 0xd5c07e82b905cd 0x162414082e68573 0xae440d835701fa 0x203c40e8045101a) (w 0x30643cd8815186a 0x203460c89288503 0xae432c81cc8573 0x1141b08281104a)) (q (w 0x116243881d102a 0x1fc20e6c2910509 0x30c440b4045808a 0x187c1284045808a) (w 0xa06301849684a3 0x19ca142ca010df9 0x311409c42b995a2 0x101c2d18e3c86c3)))) (q (q (q (w 0x32433b44978ebe 0x290a064c64f1372 0x1c440a4659810e 0x1afe02288210d53) (w 0x369423189ef0a59 0x1ef40928b030516 0x18e40ec85610a32 0x1144108b15079e)) (q (w 0x14842bf894d13da 0xf9c1b146c7902a 0x319c6e587a3024e 0xd8e2bf81d9052a) (w 0x23441e784f11691 0x1b6640a80451042 0x1a4c5358a011ca5 0x27b467d47138bea))) (q (q (w 0x1ac3b08713162a 0x2c0c11486d900da 0x148436385b9024a 0x2054408881d0f7a) (w 0xd8c407857f03b2 0x208a1b1c0451042 0xc54483861b0c46 0x47c15a82fb069e)) (q (w 0x6c43d1822708f6 0x110a17dc7bd036e 0x241c1a784ff0c0a 0x16e417d86bb1046) (w 0x147c6f88cc7093e 0x7642bf83631032 0x1afc40b86390f7a 0x11f40f242fb904a))))) (q (q (q (q (w 0xbee17d87f083cb 0xc5617d88cd0f35 0xc543f887bd05ad 0xb5e17d879b0222) (w 0x203a17dc1d911ee 0x7fa18ac28711b2 0x1e6c3be83150afe 0x3cc0ec807900ee)) (q (w 0xddc16b431585f6 0x15418a837086c7 0xdc218ac2fb06c6 0xc540d7837700aa) (w 0x1a8a0d7c2d705f6 0x89c53285d508ae 0x21ac30986170566 0x18e43de81af12a6))) (q (q (w 0x6be17d81d905ae 0xfe4391843f07bd 0xb5e09786a707ea 0x92a0d7c1af0fe1) (w 0x27b427e42fb8076 0x247c34188190b3a 0xc56022882109b2 0x140c1b1c4a918c9)) (q (w 0x1141b1830e86e3 0xc24022830f09e2 0xd8e0d780451042 0x11441081af0611) (w 0xfbc4c784a486ef 0x140c5378c830c22 0x18ec0d7882506fe 0x1141bb830f024a)))) (q (q (q (w 0x49431d8cf287df 0x110e0228377061e 0xfaa204c4091459 0x110c25284091a2e) (w 0x13c4092863b035e 0x10260228377061e 0xecc4f68e7f0fe1 0x31b2221c06f07ea)) (q (w 0x1d8467d44578b56 0x27b428d8b7111a2 0x208440884571032 0x11dc14887f1008a) (w 0xf3c4b784430efa 0x114187881b094a 0x382441142918d12 0x13140d4867d0dc6))) (q (q (w 0x1d8c5f6859d01b2 0x146c5778a6b133e 0x207468c881913da 0x18543f882291022) (w 0x36cc14886110c06 0x1ef4278840906f6 0xd8c3cd81af1036 0xddc18781250c76)) (q (w 0x15520d7c3ef008a 0x11741c8824f04a6 0x6be0d788148523 0x3182187c46f08e9) (w 0x1ec05a80b30112 0x205a187c30f052e 0x208440a807106e2 0x1e40a24363808a)))))) (q (q (q (q (q (w 0x87c0a881610f46 0x396c6468113061e 0x58626b8c8909a2 0x11e40898b3d04b5) (w 0xd5c278850f185a 0xd8c41281af101a 0x1aa440b416182c2 0x1144108161043f)) (q (w 0x12a410f4161901e 0x1fc2187c0451042 0x247a0b0c30f02c2 0x31d43be423f847e) (w 0x91423f8b99098a 0x1e540e3881513da 0x1e6c408881d0a42 0x87440784ef02c2))) (q (q (w 0x208418481af101a 0x2bf21b1c81b008a 0xdc631984ef0f7a 0x81c1bbc05703d1) (w 0xa2c2c281b103fe 0xfbc1b1881887df 0x16e43f881af06e2 0x100440643638b9e)) (q (w 0xd8c1b8c1af102e 0x1e6a1b1c1610f36 0x20521b8c16106e2 0x16142ce881915de) (w 0x30b42f885ef0612 0x1a6433186611636 0xd8c1b884ef0c66 0x1fc402288210f7a)))) (q (q (q (w 0x276c1fc43639036 0x17bc1b8c46308ee 0x20644f68aef0b3a 0x26e46058ad087df) (w 0x167411785bd0b76 0x7ec2f5864f120e 0x20741f785210b0a 0xd5c40d87f11022)) (q (w 0x20340b0879b102a 0x6bc4078363104a 0x7ee02288210612 0xa5c4ad81890ef9) (w 0x1e6c0d7880d04ea 0x100640787f102c2 0x7ee1b1882503f6 0xe3c204c12d0905))) (q (q (w 0x30a418a8c0d0632 0x16e4483882309b2 0x20941ab81fb102a 0x203c406881b06c6) (w 0x1fc40b0879b035e 0x3e416b848283f7 0xdc42f842d7981a 0x1f3c62382d70b72)) (q (w 0x205426c8c290802 0x6bc406881105fe 0x15fc2a181610f36 0x208440787f103f6) (w 0x31544a742d7808a 0x256c173812d01f2 0x2cc44c5855b04b2 0xd1a17fc44b06ae))))) (q (q (q (q (w 0xbfc1068b5f0992 0x241c11788c50896 0xb5c411864f102a 0x2034408881d06ae) (w 0x5843cd81af101e 0x20920b0c1fb0a86 0x1fc40fd81611666 0x1b41fc41618f7a)) (q (w 0x16dc2c88a6a83f7 0x27b45778d5d17da 0x146c5f38811103a 0x2084184881b1032) (w 0x2eb41148815008a 0x58441284ef0f7a 0x30b43308bce841b 0x294410642d782c2))) (q (q (w 0x13bc3de8bad051e 0x11fa106c161104a 0x161440a89ed192e 0x17344fb8823041a) (w 0x13bc3de853518b2 0x1144108071102e 0x83640a87f1104a 0x2eb4106845707dd)) (q (w 0x13bc29a881b052a 0x1144108071102e 0x20543f888250f7a 0x2eb2106cc5902c2) (w 0x205c2778161042e 0x114410881500e2 0xb5c28942ff8f7a 0x205c27782ff041a)))) (q (q (q (w 0x2084412881500e2 0x13c4289420d808a 0x3f401e851285af 0x6bc40682d7102e) (w 0x197466289ec807b 0x6fe0228821037e 0x1d0c09b84e303c9 0xef43948709051a)) (q (w 0x204440e8071076a 0x20840d7880d00de 0x208c1e88815008a 0x23741fc83f7037e) (w 0x30b43be84b100de 0xf4231847708e2 0xf61068161070a 0x23740d7c471182d))) (q (q (w 0x58458a87f1052a 0x6fe01e80451042 0x796022821f1041 0x17fc3328d1913b9) (w 0x6fc12d421f8a3e 0xcc472d821f08f2 0x18dc0b08295035e 0xc2458a87f103ca)) (q (w 0xf42b580451042 0x3e4520403d8f7a 0x6fe26c803c835f 0x193c33b83191501) (w 0x5843de81bf1046 0xf601e84c5041a 0x319440a80711839 0x1e6c0228821061e))))))) (q (q (q (q (q (q (w 0x1a9c3a6403d807a 0x1165b384e315c6 0x17ba0b0c45b1555 0x1734235869f0472) (w 0x133c26a8ba709e6 0x1f5466285a71552 0x13cc18041bf8cb6 0x836505803c83cb)) (q (w 0x87e267865d1989 0x2e9a16bc5731111 0xf217fc4cf09aa 0x108c4fa4309867a) (w 0x13a42798ba6861f 0x147c2bb80c6862b 0xa941ad830c867b 0x182c4d843478cae))) (q (q (w 0xdbc19743638c06 0x26004886c86df 0xdc6449835f1109 0xaa630285ff0551) (w 0x96a11bc5df046d 0x269c12f425b89d6 0xd7412b85bd038e 0x97e51c828c84af)) (q (w 0x2afa1f7c31f1699 0xa7c46f82e504aa 0x10060e8846c84ab 0x221a211c4ef1631) (w 0x115e44a844380e2 0x11d65d380711195 0x15602b805505e1 0x13ce445807110f9)))) (q (q (q (w 0x191229ac57f17f1 0x8cc162455b824a 0x16de19381f10b23 0x2a7a139c2730f65) (w 0x17564638539048e 0xaf447a88631989 0xf261e48012857b 0x1bfa2efcd270eb9)) (q (w 0x12b43cc4645864a 0x1a8e57b88788cc7 0x1aa63ff8e310f31 0x2a4c25382ab0d46) (w 0x30f4582803d17d2 0x2fbc09442ab8afa 0x3c15587f30d92 0x18842ef400f801a))) (q (q (w 0x2fa44168c3d14c6 0x18042ed8c3e8253 0x4a45498a63094e 0xc1c354400f801e) (w 0x2a4c43b84a70d46 0x18ac0078211187a 0x4a42be8b05007a 0x17241f08562801f)) (q (w 0x8460788b288253 0xaae2c0862b137d 0x1ed2183c0db081d 0xaac01e84ad13fa) (w 0x202c1ba8895001e 0x172625383748557 0x191a155c2ab1016 0x9f40ff45db8c42))))) (q (q (q (q (w 0xaac44346a983aa 0x192452482788557 0x16043d2800f187a 0x40401486b084f3) (w 0xafc160889b062e 0x1e044d482e51b02 0xaaa080c29f05b2 0x113a13cc2790aba)) (q (w 0x250448182150b96 0x36ac24386210cd2 0x9e401e87a50bb6 0x27c1f685810c56) (w 0x9e401e8581070a 0x9e4486888484f3 0x210c3e88e8084f3 0xcfc1d0427984f2))) (q (q (w 0x82c3158295195a 0x1e9a105c581152a 0x193c637433f97d2 0xfb4291899887db) (w 0x147463743ed8646 0x193c1f685750eae 0x1e7c07f8b330556 0x150c31f8be90f5a)) (q (w 0x3c485803d013e 0x3fe105833f04f2 0x18740f084ad0c8d 0x41207fc0ff011a) (w 0xa7c17182e1009a 0x3fe2e480fe8417 0x3fe07f86631525 0x9e62568717164d)))) (q (q (q (w 0x1fea19fc24f0719 0x242c01e43ed8776 0x210c0458844889f 0x148e506803c8a3b) (w 0x1fea13bc2770df1 0x70c354437586ea 0x70e10a81d504fa 0x2d622bac7b913b1)) (q (w 0x13b41f08b8b125a 0x36c547832d0972 0xcb625380ff089e 0x2a54228c1c308a1) (w 0x113c15b832d0b02 0xcb42538b34865b 0xcb42538374865b 0xc8c3838980865b))) (q (q (w 0xdd445b851086eb 0x32c430184f114ce 0x243404684a7089e 0x1f0c155432d865a) (w 0x1142196c4a7065a 0x1f5415b87fd0b02 0xdd661e832d089e 0x3fc007868710f1)) (q (w 0x113c1ba88450646 0xcb6486832d1126 0x31619380c50ce9 0x17cc05a8c3d0491) (w 0x1fec261829708ee 0x103c033890d01fe 0xcb400780fd026e 0x3a043fd437581fe)))))) (q (q (q (q (q (w 0xdd406d8cdf1086 0x3fc00780fd089e 0xcb424381f70556 0x3e2ae857d0c56) (w 0x17fc24d8c010501 0xa06278888881ff 0x29a2155c3b30805 0x13ac546432d8c5a)) (q (w 0x9e45d58b2686eb 0x12b41ba848b09ba 0x9e6007880107aa 0x29f434f86130d15) (w 0x3c317837f09ee 0x103e27384b886eb 0x113e23c84fb0e9d 0x1dea228cb390079))) (q (q (w 0xcec01e449b88ee 0x13ee54484b88987 0x17bc2aec64d135d 0x1a1c01e457d8d32) (w 0xf219dc3190676 0x35c09b45819646 0x72c14245c980da 0x14a450b4285838e)) (q (w 0x202294c0db0bf2 0x201a017c0b3005e 0x245a2edc801001e 0x187654484b909aa) (w 0x259a315c4ed1621 0x13b4572464788e2 0x173c640869a8cc7 0x140e281899c8d17)))) (q (q (q (w 0x3f43f9862f1361 0x3b401e469981e6 0x104c27c8af081db 0xac6158803c89f3) (w 0x2eaa34dc9811015 0x9ba354c5131b2a 0x3a82137c00b0d7a 0x2f941c989970456)) (q (w 0x2f7c19b46bf8642 0x2b1446589490112 0x13643e8847707d2 0x53e239814e8d8f) (w 0xf21a2c3450079 0xb3c01e41ad835a 0xb4e169803c859f 0xf20dcc1b90079))) (q (q (w 0xb4401e46d99182 0xb5616a803c85a3 0xf2166c2cd0079 0x230c01e470791c6) (w 0x3c6078803c8e27 0xf2074c0e90079 0x3bc01e40e781ce 0x1886310803c81df)) (q (w 0xf2312c6250079 0x6cc01e46278c4e 0xab6156803c8367 0xf2157c2af0079) (w 0x6d401e43338666 0x6ee0dd803c836b 0xf20dec1bd0079 0x25ec01e43498692))))) (q (q (q (q (w 0x1cbe4fc803c8e2f 0x281a39ccb010079 0x26c401e4743856e 0x1d5e582803c8e9f) (w 0xf219cc3390079 0x285401e475d9546 0x1df64ca803c8ed3 0xf23c6cacd0079)) (q (w 0x2ac401e47959592 0x47608e803c8f37 0xf23d1c82b0079 0x90c01e47af95d2) (w 0x1eee5ec803c8487 0xf23decc410079 0x31ec01e47bf8f7e 0x1f4e495803c8f87))) (q (q (w 0xf23f1cc530079 0x342c01e47c78f8e 0x20365e5803c8fe3 0xf2407c9150079) (w 0x388401e48119a26 0x205e592803c902b 0xf240cc96b0079 0x2b3c01e459b8b36)) (q (w 0x906120803c9037 0xf221bc4370079 0x178401e436586ca 0x207673c803c8bc3) (w 0xf240fca570079 0x1c1401e42cb8596 0x2086459803c8e0b 0xf2411c9270079)))) (q (q (q (w 0x166401e47db8fb6 0x2096426803c8b33 0xf2414cd410079 0xadc075439b8736) (w 0xe061c0803c81d7 0xf2415cdff0079 0x257401e484d91ca 0x30e061803c90c3)) (q (w 0x156242dc85b0079 0xadc46d4559856e 0x1bc6378803c90d7 0x8fa063c0c70079) (w 0x77c01e423f856e 0x73e0e7803c83bf 0xf2438ca5f0079 0x2b8401e427384e6))) (q (q (w 0x2de05b803c90e7 0xf21b1c3630079 0xadc11b42118422 0xcf619e803c846f) (w 0x70a2efc2b70bbd 0x1a6401e41c3856e 0xade1e28482807b 0x21f2013c0270905)) (q (w 0x13e21e2c883001e 0x246c3fe44f98952 0x1f544ec46998686 0x2314225864a90eb) (w 0xfda440c64f0d26 0xb12451c3e507a2 0x1dc2458c0dd1532 0x14ea459c1210236)))))))) (q (q (q (q (q (q (q (w 0x10ae2d485f30856 0x19fe33f859d15dd 0xc5e0808317067d 0xcfe1e2808b1115) (w 0x22de157833305a9 0x1912460c79b0a79 0x134463a4645863a 0x207442144e989d2)) (q (w 0x168a40ec7d106ae 0x1d64461c6b116e2 0x29e435786fd1c4e 0x15340e582a50842) (w 0x241c2de82e705c6 0x23362b888c51662 0x191437e875f1185 0x192c08a8e27063a))) (q (q (w 0x2e6423448c38842 0x168c1df83f9048a 0x311427183fd1c4e 0x1cc43ac87470d62) (w 0x1abc10986fd0df2 0x230c2a68983054a 0x34f42b888cd01f2 0x8bc48385bd0b76)) (q (w 0x84e4628b310c9e 0x26040f8811512ad 0x1d940e58328877f 0x21541e783e30e5a) (w 0x84e10987a48653 0x2e644de80210e1d 0x1e143d287650312 0x273c04c89590136)))) (q (q (q (w 0x4742dc84f10652 0xa9c18e86fd0646 0x389c2d1851b0bf6 0x138c3af822f07fa) (w 0x21541df86450e9a 0x16ec243887f0b7a 0x193c1ab88c5120e 0x143c25482128043)) (q (w 0x8446584d708e2 0x19143a684e30962 0x16ec2de83bf0646 0x215443f8907118a) (w 0x861ab84f1090e 0x311418783d718d1 0x1be47318e4f0a2a 0x30405080d105ca))) (q (q (w 0x137427084df053e 0x123440e835d06b6 0x34f443e857f05d6 0x21fc07e87fb095e) (w 0x18fc43c812b10aa 0x28cc44342138c9e 0x210a153c34f06ae 0x1fea153c2a704de)) (q (w 0x1f445868623057a 0x21e4137887d078a 0x3474483426f878a 0x244c5a087648653) (w 0x6243c28477052e 0x21f44c58b430722 0x84c08e864f045e 0x112c1df831d0dde))))) (q (q (q (q (w 0x21541ab88c5120e 0x84c01087fb10fe 0x2f340c188428043 0xf743fd43bf890e) (w 0xefe1df883b10a2 0xba21afc08b06bd 0x18ec57987d90ab6 0x20ec40484f1024a)) (q (w 0x1fca174c37110a2 0x2bb41cc43d78306 0xba41eb81830f82 0x89c15982f48733) (w 0x1f1428e81250c76 0xf5e47e88268567 0x25c4252845b0899 0xacc2d783d70c32))) (q (q (w 0x49427881870c76 0xe6417488270a3a 0xd3c126835906ba 0x309c08c83628567) (w 0x17f430682d285d3 0xf5e27784528733 0x267a017c477005d 0x168a1eec3bb1706)) (q (w 0xc8c33b8997084e 0x2254079834c889b 0xc8c6f58892869b 0x1b243fe44538632) (w 0x9744d4455b9122 0x3b40a5425d84b2 0x1ff407687c28297 0x161410346af8632)))) (q (q (q (w 0x6d44068b5704ea 0x7f455980b68e1f 0x27c4172834f038a 0x3cc4178385071a) (w 0x77c4068b570d5e 0xb4c14e87f10732 0x1c3c0da862701da 0x20345ab80ed0286)) (q (w 0x1f0c3fe40b78ffa 0x2dc42280ed0986 0xdcc4b987fc816f 0x21d442242e5908a) (w 0x1c3e2fb86748d5f 0x1cb62d581bb0a75 0x2c72398c92f0ef9 0x1c43fd44998932))) (q (q (w 0x1ad602486b48e8f 0x1fca12ec25d0d25 0x1f4c3cc868108be 0x117e3fd81990306) (w 0x32f23a6c31b136d 0x11544c744ad895a 0x1ab408c895905e2 0x1ff425488c5069e)) (q (w 0x201c34487fb00e2 0x23a43088c1e8233 0x1ff431185a70cfa 0x12b408c835f1012) (w 0x4662a187fb0f32 0x1674595849b0bd1 0x1d5c3a1899715a2 0xd4c2c185b90b76)))))) (q (q (q (q (q (w 0x201c32789010d5a 0x1d1c1af854b118a 0x1fec3fb88030ffa 0x108222ac3850d12) (w 0x1bfc5008497009e 0x2cac46c8b991ca6 0x200c6178c750ef6 0x1fec1a983590fee)) (q (w 0x201c2dd880909e2 0x202412888c51202 0x46422a85430a42 0x88c62885ee8937) (w 0x49464284a500c6 0xd3c35685b909e2 0x184432686950d22 0x169c33e897111d2))) (q (q (w 0x46422a849b0c46 0x2a5a031c6890a86 0x46666287ed0cc6 0x14445448471081d) (w 0x1fd2111c4a91b9a 0x18e031840f8aea 0x264222ac5b30971 0x8ec311863309de)) (q (w 0x13bc530423b8f72 0x13e458984b88937 0x2f1a256c6330952 0x62423184b908f2) (w 0x1dec50d851303ca 0x30bc256879918ea 0x13bc31987f50a86 0x14462548510895b)))) (q (q (q (w 0x944403849b0959 0x18c24dc80b0aea 0x12b606d8b9880c7 0xaae06d82ab18bd) (w 0x1fec0388279100d 0x18c45f87fc8a97 0x198423c825a80c7 0x8fc13283808b67)) (q (w 0x15dc21787cf12c2 0x1041e586230a3e 0x188c2d386bb1c8e 0x99603188010f72) (w 0xaac46280c30d59 0x12e2217c7fb0d12 0x15dc2e38a1310be 0x1fec03887fd0662))) (q (q (w 0x103a2f4c00f100e 0x20242f4880b085e 0x20043cc857704ca 0x88c3fe426580c6) (w 0x3c40387fb00e2 0x18e13280631002 0x125a111c22b1331 0x1ab448342658882)) (q (w 0x171c405442f9016 0x1edc4d982268bd3 0x96a308c6370a3e 0x13040c246ad8c26) (w 0x99c13486ad0c36 0x12e423c861103c6 0x13743dc85ab0b52 0x157c1f08df900c6))))) (q (q (q (q (w 0x61631b851f0ac2 0x37242548c5f0f31 0x2e043468a730186 0x14dc29c83b30082) (w 0x1fec03184dd030a 0x10631b851f1bf2 0x1f5a0c2c4a9184d 0x2ec2185c0db0616)) (q (w 0x1ee40c287990556 0x2024301806309ba 0x1fec02086270c46 0x28d407981868983) (w 0x1fcc0f1826704d2 0x71402086270982 0x18c26e8df90ac2 0x1aa2020c6370a3e))) (q (q (w 0x17fc03184dd04b6 0x17a402041e38c06 0x172c11b8c3284cf 0x14443cc82ab0fea) (w 0x1ee41338907069e 0x1fec28f806309ba 0x8de0f180410b72 0x8de11b823f1011)) (q (w 0x2e7411fc64d1989 0x8ee3f9823b1016 0x1a0c32e85d708a9 0x1fd4184845f0736) (w 0x147c3dc88290476 0x30c0f180410b72 0x178c28941e3846e 0xd3c3fa85cb041a)))) (q (q (q (w 0x1ee43448907085e 0x1042dc806309ba 0x78c40482370186 0x82a020c0410bd2) (w 0x15dc02041e381b6 0xcb43f083ea8083 0x202211bc62d094e 0x8ee4838693047e)) (q (w 0x1fcc09281591b21 0x137411d834f06ba 0x20042de824d00c6 0x24dc1c741598082) (w 0x1e64254861c8477 0x1fec3e6877b095a 0x46432e87f50692 0x18c26e891f198a))) (q (q (w 0xfdc21082648233 0x1be437f86ab07b2 0x2cac06980d916fa 0x1dec50d8b990312) (w 0x1fdc40187f518ea 0x20243fd857109ba 0x18c29085750f32 0x2004128880702b2)) (q (w 0x137428881190082 0x109423f40d380c6 0x35cc1fb41199372 0x11142208b9d0aaa) (w 0x13242598ad114f2 0x1bd43af86eb0232 0x15c418e83250c8a 0x112c70241598c9e))))))) (q (q (q (q (q (q (w 0x7d211fcb9f15b2 0x126a127cb4f049e 0x106020880101a6 0x1fec02080710ff9) (w 0x3c69e880081a7 0x99413c879884cb 0x1043fe80d3100e 0x201c13c87fc84cb)) (q (w 0x1dea020c04101a6 0x160c63a8757095a 0x9943f980410f32 0x15d43fa87fb09ba) (w 0x10603180d3100e 0x18e0078413046d 0x26ac400824d02b1 0x256408983e108b6))) (q (q (w 0xc8c17487f31222 0x1fec3fb88031302 0xe1402084c50a42 0x34e25484ed0d12) (w 0x30e40698251100d 0x202427684a9191a 0x135c26884b909b2 0xf5c40540d38082)) (q (w 0x152c3fe84a901a6 0x10426b84d10972 0x1c419887fc81a7 0x134425c87fb100e) (w 0x364a0acc04109ae 0x54c1bc82d10c32 0x61c23080cf02c6 0x48c04d84810302)))) (q (q (q (w 0x26e28584ed098a 0x89c18c81eb0d35 0x183430982af059a 0x1d4c3ca81bd0372) (w 0x47404d87bd02a7 0x135c26884b90f72 0x136440487430c4e 0x1ff41c28041098a)) (q (w 0x1fec403879900e2 0x202c32681c08137 0xc6429189810cee 0x6ec21141638f72) (w 0x70652687fa8377 0x1bf40f5c5bd120d 0x47c25242379ca6 0x1202132c63b08f6))) (q (q (w 0x9943a980431402 0x202c3278d99046e 0x58c16681bd0376 0x1ee4401809b0c76) (w 0x1c43fe84ed0fee 0x56440081c116be 0x1e641c28743100e 0x202426b84d10972)) (q (w 0x10426287fb09b2 0x6f408e87528137 0x12541f18163059a 0x1c43fe84ed0136) (w 0xe143a188070382 0x134425c80d30f32 0x1fec26c880909ae 0x54a04dc041098a))))) (q (q (q (q (w 0x1e643a187b9023a 0x1fec1c28041098a 0x13b40e0809b196e 0x12e440380710ffa) (w 0x136440484d709a2 0x1fec0698041098a 0x13b42538cb68137 0x1ebc3df8db282a7)) (q (w 0x54c3fe8d3d0fe6 0x135c26884b90f72 0x131426c88090e86 0x1fec1c287990082) (w 0x2ab20a9c00f1002 0x200431387fd007a 0x26c0a987bd001e 0x131426c88090e86))) (q (q (w 0xe1406987990082 0xf604d82510ff6 0x1064d4804d11bd 0xb5201ec03d081d) (w 0x36c412409b935a 0x34e01e87fb019e 0x1a0a0a9c3cf11a1 0x13646048b370bb2)) (q (w 0x58e06e82b682b3 0x19342fa8c250d09 0x12a4543861c8377 0x6f64048c5f0f32) (w 0x1ffc1f687fb0b3e 0x348c53541c1807a 0x2bbc0248c630e46 0x7045c883f107f2)))) (q (q (q (w 0xfb424387fb0fee 0x7061fd803d0ffe 0x202426c83490485 0xf43ff87fb16ba) (w 0x15bc2ed41c18382 0x59e01e87ff02ce 0x365427d41c18382 0x8de253806309e2)) (q (w 0x1e8406c8a011a51 0xbba121c8d91732 0x34c0d488090dc6 0x1fdc401848301b2) (w 0x1d8c119851b17da 0xfb427e87fb02ce 0xf43ff8237100e 0x1ffc1f687fb18be))) (q (q (w 0x12d42d240d3807a 0xaec23f8b7f0bf6 0x2342132c2330906 0x1b9c67d8025047a) (w 0x166c4048d3b080e 0x34c3cc826501da 0x13f43b18bed0346 0x200c28d8237100e)) (q (w 0x1ffc1f687fb0fee 0x34e0e08167007a 0x8de1fc843f11a1 0x1b1406f80bb16fd) (w 0x14b467d86e50ec2 0xa41f6847f0fee 0x33c0d1859b1012 0x59c01e87ff14d6)))))) (q (q (q (q (q (w 0xc6416640bb8ff6 0xfb405d85271412 0x33c0d1859b1012 0x59c01e87ff14d6) (w 0x17d440240bb8ff6 0x101c3738cfb0352 0x202469d80bb046e 0x200c0d180290b36)) (q (w 0x33c0e083ed0fee 0x201c01e87ff14d6 0x59c0698801001e 0x236406f40bb8ff6) (w 0x1c841ef8005009e 0x37e70485450d82 0xe4a11ec3490d05 0xf7a053c0a5014e))) (q (q (w 0x29c46880df0002 0x1c843998c6308d2 0x29e69d8e090e12 0x1a7c2b48aa71b25) (w 0x202c27785c711ae 0x37e31b83cf07a2 0xf943bd81a11015 0x29c06f8da508ca)) (q (w 0x167411e880907ba 0x2ec29885330a32 0x200c535847f098a 0xfb424387fb0fee) (w 0x201c0e0803d0ffe 0x59c0698801001e 0x149c3358c6a814f 0x1fe4241847f0177)))) (q (q (q (w 0xfb43fd83231412 0x29c0b3803d0ffe 0xfb43fd80a7037a 0x29e207803d0ffe) (w 0x194420386f31d31 0x202c32784df09c2 0x122c55687f306ea 0x9e41ea87991446)) (q (w 0xd7c3fb880302ce 0x201c00788010a36 0x29c3fe87fb00e2 0x21d201ec03d0ffe) (w 0x9f401e40a78116 0x66405386bc81a7 0x198c0f040df807a 0x223c01e416781be))) (q (q (w 0x68625587110333 0x6860d08b2d0835 0xc020ccc7d10331 0x13b406d8481098a) (w 0x59e0cc80a702ce 0x1c540ccc1c31571 0x1f3c2b98b85099e 0x59c2b5803d052a)) (q (w 0x18040ad89dc837b 0x25941a081bd02b7 0x251c38a8b85099e 0x1f3c2b981670c6e) (w 0x6f62b5803d052a 0x6f4282821f1cd1 0x15ac0b382950f9e 0x9ba0dec03d0ae2))))) (q (q (q (q (w 0x6f62b881bd014e 0x706420800f1cd1 0x18dc0ad87e70331 0x25941a087e7114e) (w 0x15bc0e084cf00c6 0xa543e78167037a 0x190444e415b8ad6 0x56c01e4199936a)) (q (w 0x56e0de856b0332 0x19743e783c90795 0x139433e82830932 0x188c12885a70fce) (w 0x59c0de856b02b6 0xa54602888e82b7 0xf40de815b0956 0x6665f088ca82b7))) (q (q (w 0xecc1dd81f90ea9 0x1214009801d0032 0xe820dec4c5099e 0x6f434185130bce) (w 0x27fc18c81a309e2 0x6f60b3868701b6 0x17f44f3849f0f55 0x1a042f2822715de)) (q (w 0x144c0ab859d0146 0x33143d488af0686 0x139c4b2865d0682 0x6f43cb8d25099e) (w 0x664053815b02ce 0x37c0d081670fda 0x29c149885a814f 0x55e0d982cc81bf)))) (q (q (q (w 0x19fa0adc3bb0f51 0x3c31f833f0ade 0x59c3038d3282cf 0xcfc3128d3d10f2) (w 0x7820b3c00f0c7e 0x59e0c581670d92 0x25f20d0c81f03c1 0x6ec22b890f09ba)) (q (w 0x21e41dd84d914ea 0x37c28e85730c4a 0x243c0a78cbe8377 0x1a04443864d0cba) (w 0x23643c284d911de 0x12bc0dd808b01fa 0x4ac28e818b0956 0x189406f81670342))) (q (q (w 0x686363878482cf 0x21e20b3c34902cd 0x78469e81bb9c62 0x12ac007833f0d92) (w 0x21e20dec1670316 0xd4410541c194d6 0x70443c82c70df2 0x146c5f88bf30376)) (q (w 0xa7c44d82d90f02 0x37c2b98bd502ce 0x70e0de888d0316 0x7e6023805111a1) (w 0x1f544dd834d1469 0x36bc1aa820a843f 0x58c06a821f03f2 0x15cc5ea82d90f02))))))))) (q (q (q (q (q (q (q (q (w 0x2e45d1416381be 0x21e2002c29f000a 0x62c0b381c102c6 0x62c0dd81c3037a) (w 0xd4412a40b982ce 0x3f46f480d1066a 0xb643c0812b0bba 0x2ab20b1c08b10fe)) (q (w 0x2cbc07041c385be 0xc5a0e1ce3b0386 0xa9c0208bb90d62 0x58c0e18335000a) (w 0x21a44cc8101034e 0xa7c44d82d90f02 0x21fc06f857317aa 0x25240cc40058116))) (q (q (w 0x1418c84d907d2 0x6f40c580b90116 0x2e601e800582ce 0x4062e9896911dd) (w 0x6d437881cf03c1 0x40444380eb1766 0x15ec153838d0632 0x37c04588430c46)) (q (w 0x2aa40be89688203 0xe340b1c319123e 0x22c42180b9007a 0x16e4648416781be) (w 0xd3c1ab8baf08ae 0xcd41ea81670333 0x22c42180b90202 0xcd2080c03d01be)))) (q (q (q (w 0x1f443118571057a 0x1f4426641678116 0xa7c69b41a78116 0x7842cc82d90f02) (w 0xcd41ea8e3b1446 0x2cbc1c58521034e 0xf40b381010712 0x37c04588430172)) (q (w 0x22c0cc88428203 0x58c1c7419981be 0x69c19a83d50332 0x210c01e81670202) (w 0x40604580b901be 0x9720b1c6330a05 0x1604437416786ba 0x35642fe85231046))) (q (q (w 0x292c15687e70db2 0x21c420085228333 0x6640c680f10e26 0x1cc43741998fce) (w 0xbca0d3c03d00ee 0x2c3d241bd84c6 0x73e3e3803c8387 0xf942dd84e10891)) (q (w 0x82e03887a483f3 0xf20d8c1b10079 0x167c603421f8b0a 0x1c448389b90896) (w 0xd3c46287ad0322 0x131c038888084bb 0x1eb40c8825d0992 0x1bbc061425d869e))))) (q (q (q (q (w 0xae2131c1910a86 0x1d7c08c42679816 0x2e7a08cc6710c8a 0x4644c081150992) (w 0x16ec2de811584ce 0x64411786950d26 0x98c3d5864f0f5a 0x1e7c1a7825d0f52)) (q (w 0xf208cc7a506d6 0xdfc3da425d8bc2 0x13142be41198232 0x7660ec803c84c7) (w 0xfe41f880230d69 0x99e1ab86ee8047 0x9a607a80f90d49 0x28d470380470279))) (q (q (w 0x16c36f86e904d2 0xd740508ad2808f 0x221c045889480b7 0x20b4038882e827b) (w 0x9be27388a484d3 0xf2023c29f008d 0x38ec0ca407b80f6 0x219c3948527080a)) (q (w 0x31bc4cc89971302 0x374191864f1b06 0xc8c4348a1d01aa 0x1f6c2298686832b) (w 0xf400285a710f2 0x156c3d380df108a 0x36f401e40058c7e 0x12ba002c005105e)))) (q (q (q (w 0x73414d826113f6 0x217c2f785170b0a 0x16e41f48ba708e2 0x197c34a8691069e) (w 0x23a44b8864d0cba 0x22542d387d5198a 0x7360028699037e 0x13740e6890f105d)) (q (w 0xfa45d384710a26 0x1364662864d0cba 0x6fc44a8699108a 0x73659085ee837f) (w 0x2aa417f817d0079 0xf20bec1bf123e 0x205c41741bf8afe 0x1a3a13cc17d0172))) (q (q (w 0x7440de82f700f2 0x1fe419b81a30ffa 0x114c34188e912e2 0x6f626c88890faa) (w 0xcd401e81a30a69 0x6f42ce8bbf0a66 0x20bc2b987d504f2 0x222443c83bb0172)) (q (w 0xf20dec55b02fa 0x81c01e41b38366 0x55e0ab803c840f 0xf213cc1ad0079) (w 0x76c01e407580ea 0x6d60da803c83b7 0x9f6300861705a1 0xb4a0a0c1410fb9)))))) (q (q (q (q (q (w 0xb2a073c0e70562 0xf4095884d01da 0x7f60fe803c8527 0x55a0eac1d50079) (w 0x1b4401e40ef81de 0xa6e364803c82af 0xa9e45d8ba90015 0xac626b84711b99)) (q (w 0x92a101c2030079 0x112c4c5428f851e 0x17dc5108b9d056f 0xaee0be88888573) (w 0xa45da42bd8ae6 0xbcc0e885228597 0x1cba174c2ad1c56 0x10dc0d68a6f0bfe))) (q (q (w 0xba471582f303a2 0xf41bf8635055a 0x1e3c0388784835b 0x257c3b242e98f0e) (w 0xf45ab821b00e2 0x252c04984a91056 0x24e08880ed06c6 0x36cc17b85fd0ed1)) (q (w 0x86e156805500ae 0xcc6d983990db1 0x24c10d886f0372 0x329c41583631296) (w 0xe14095809f0222 0x18bc3a7409381da 0x248c01e421b8c42 0xcc1b342ef855a)))) (q (q (q (w 0x1d943c2814f0106 0x24c10580710312 0xba20a7c11b0242 0x62401980391212) (w 0x46c0a787a70ee2 0xe631f80930242 0xe20a7c9510079 0x148c6d9814f1aaa)) (q (w 0x1da433c83710632 0xab438b880f0732 0x182c303825b0bfa 0xe631d81ad08ae) (w 0x48445980710421 0xc26038877085ff 0x82c3d343178422 0x57423989c2865b))) (q (q (w 0x15c48e817f0032 0x182c303825b05da 0x2b401e415d812a 0xba40ae82f11b66) (w 0xc5c19680170312 0xe407880e905fe 0xe631f80930c76 0x1d940908ac31385)) (q (w 0x6e41a280870e0e 0x5cc0b440ad855a 0x148a0aec0830eba 0x20c0b4c15d17be) (w 0x48408d82110eca 0x1f440568db30db2 0x36cc0b486d8815b 0x1f5407881b90106))))) (q (q (q (q (w 0x5ce02b89c282d3 0x148c04383650ee2 0x1b6417b878d1b66 0x1c43ea81691166) (w 0xba423b82ad015a 0xcb40c480390c7e 0x2c3c01e40ad8126 0x36cc0dc8ab71806)) (q (w 0x13c408e88770db2 0xab401c80ad024a 0x744130802e8073 0x2ba017c0970242) (w 0x3c43ca80830f46 0x96c0c6841f0332 0x11b436e86070c5e 0xdec04b802f05e6))) (q (q (w 0x3c40ae402f855a 0xe543338c42812f 0x18843178d4b0c36 0x102c20883b1001e) (w 0x25c0c68417075e 0x48409282ad0a46 0x2040bd40978236 0x1ce40b28d4b1886)) (q (w 0x11dc00786210c5e 0x440cd87e70152 0xab4090802f012e 0xbe01c8093035a) (w 0x9043c188710079 0x1ec431081210236 0x1e2a040c0390126 0x4940078787155a)))) (q (q (q (w 0xbc04081890f1e 0xf2017c03901e6 0x3a400f808183ae 0x18bc10d82f701e2) (w 0xe415681890f1e 0x2041204097805e 0x1ec4317821b05ee 0xe404982ad012e)) (q (w 0x2bfc0b94093805e 0x11dc6a58cad03ce 0xbdc3c685230e72 0x3c310862f10ee) (w 0x25e049802f055a 0x15435c80891385 0x25432c8db3153a 0x2102054c4770fce))) (q (q (w 0x79c12d8bdf0112 0x24740cc86070c16 0x11dc36c881b05e2 0xd9443740ad8152) (w 0xdec6d985230372 0x25c3f380a9015a 0xbe01c802f0126 0xf201cc08105ed)) (q (w 0x49436c40939496 0x2a61fe84e2812f 0x2b62cf830f09f9 0x138a057c3ad1805) (w 0x13b420c415d98aa 0x10cc1e5416589ce 0x1d920b9c3ab02d3 0xecc0b9862718be))))))) (q (q (q (q (q (q (w 0x2af434684be82e7 0x5cc3cb81410952 0x1dca0b9c3ab033a 0x5ca0bdc18301be) (w 0xf20b9c3cd043e 0x187c0b4417f8402 0x1d9403887e70b06 0xf341d581730ee2)) (q (w 0x5ce2c4803c82d3 0x50404f857f1529 0x12745354141807a 0x5a429f87550eca) (w 0x50204fc09f0eda 0x5ec04f41418256 0x173c5b6409f8eda 0xe540ccc4ef1812))) (q (q (w 0x27c208840b082e 0x38c43aa41ad8eda 0x5a406d84d915f6 0x1dd20ebc76d0eca) (w 0x18dc3aa859d177e 0x12843f48cc51262 0x2fc66f80f309b2 0x1dbc0eb8d250952)) (q (w 0xeb40bd8767035a 0x105c1ca8765075e 0x27c208840b0eda 0x5ee1af8854817f) (w 0xc5204fc01b013d 0x199422741ad89de 0x79e2808cb683af 0x1562100c1251165)))) (q (q (q (w 0x136411e42118b26 0x8f631188628437 0x17200ac47b0029 0x21dc5d0405d8b96) (w 0x98631984f88483 0x2302174c58d15b1 0x16f451242ed8c4e 0xc561d385c085ff)) (q (w 0x3fa18bc58f1319 0x94c12740ff8bfa 0xcb62b68942849f 0x1cc219fc64f0d99) (w 0x15cc11b43418cf6 0x7e61ed81f8846f 0x9a1a1c5710771 0x36c082402781b2))) (q (q (w 0xd3628d89bc820b 0xf2143c2870079 0xa2c01e42898512 0xa5614a803c8517) (w 0xf214bc2970079 0x1e401e427f84fe 0x1de03b803c80f3 0xf2039c0730079)) (q (w 0x74401e41f383e6 0x74e0e9803c83a3 0xf20dbc1b70079 0x7fc01e41ed83da) (w 0xf6102803c83ff 0x105c1ca83ad12b1 0x1db404f840b0822 0x12943038818840b))))) (q (q (q (q (w 0x13c41d783ad01e6 0x104420b8395017e 0xd8e3b6809f0816 0x8b61c8822d071d) (w 0x8b40c487cd003d 0x1dbc1ab84f106c6 0x1d4406f84510ece 0x105c1ca80bf0746)) (q (w 0x1db404f840b0822 0xe52102c2050f06 0x102c2088417015e 0x1dcc3b6809f075e) (w 0x8045b540af840a 0x1d9404580af09ba 0x105c1ca863b0c36 0x1894156840b0822))) (q (q (w 0x8143b988610ede 0x2fc04f83af0762 0x6d429e40af8eda 0x23ac15440bf8c4e) (w 0x1d9c29e853b0b56 0x246418c83230346 0x1d9414f80db0582 0x256460187830ee6)) (q (w 0x5a41d880bf09e2 0x87c1d783ad015e 0x81614a803c8403 0x2fa116c1d90ac9) (w 0x256423a40bf843e 0x8b631c822c8553 0x102c20b84110551 0x21ba0a0c141075a)))) (q (q (q (w 0x1f20a0c1410536 0xa540bf816518ea 0x100c2408767098a 0x14ec2d4819d01b6) (w 0x87c0b482010336 0x1f605781410f06 0x157a0b2c5730ea9 0xec42e3863d075a)) (q (w 0x14ac62f419b8ede 0x38c43c1419d8616 0x1d9403e87550282 0xe5c0e8832e80fb) (w 0x4941b5897905e2 0x6fc0cd420185b2 0xaa614a839e8337 0xa541ce430b86d6))) (q (q (w 0x18c40cd43638632 0x18140bc8aac86cf 0x1f43b8862f0c86 0x1a1a0bcc00f0eea) (w 0x5e43b98375944e 0x5043c18765052a 0x278c3b2417982e6 0xde605781410f06)) (q (w 0x18bc6568a6b0ea9 0x5e43b383790ee6 0x5043c1876501b6 0x1d9403e830882f3) (w 0x1f40bc886e80fb 0x1d5c69e877280fb 0x1f40a0878302e6 0x19220bcc00f0eea)))))) (q (q (q (q (q (w 0x5e4437430982e6 0xde643b83ac82f3 0x24821c4c877075d 0x5e43b8807d0c42) (w 0x4e43c1417990de 0x2440b8438b8282 0xa641148d95098a 0x130c5fa80c90123)) (q (w 0xd741ad876501b2 0xe8c2a1815f0ede 0x5043c180af0ea2 0xd3c278876700fa) (w 0x24437e4171819e 0xd6c50084c30192 0x2ddc3b7876506ba 0x4ec06781710eea))) (q (q (w 0x1f43a883a30ece 0x3d407c80f3015e 0xd3c1c584f105b6 0x57a048c1410f06) (w 0x1dbc0afc69f0b8e 0x3cc278809106ae 0x3132048c34f0716 0x2fc71b875502ca)) (q (w 0x17e43b28a010dca 0xe3c170813b064a 0x1f41d881690746 0x4e407c8179015e) (w 0x5c60a087830122 0x219a0afc37302bd 0x1bf44408e3d046a 0x16f43b28a011b06)))) (q (q (q (w 0x5043c187510746 0x17dc34982a5090e 0x125a11ac0af05c2 0x1dac46885c30412) (w 0x1d943538d83062a 0x1a4c712844b046a 0xb842fb815f0ede 0x13c40b887670276)) (q (w 0xe8c09c80f301f2 0x2bc0a087830ea2 0x57e0488179090e 0x15dc3b288d10ea9) (w 0x18dc2b48561079e 0x17ea0b8c1790762 0xb740b887750a92 0x193c48381390b72))) (q (q (w 0x24405781410f06 0x1d92048c15f038a 0x4ec3aa82450776 0x71c0e58571017e) (w 0xec40b487510746 0x5e403e81410f06 0xdcc0ba417182be 0x171c2b4869f075a)) (q (w 0x18cc27781710eea 0x5e41d880910ede 0x1292048c15f038a 0x1dcc31d84f10712) (w 0x4e407983790122 0x1e0c04887730c76 0x2d3c38040918282 0xe441a7809682bf))))) (q (q (q (q (w 0x193c5be880502be 0x2fc3aa80af0ea2 0x1f431d81690762 0x25c5e1876e812f) (w 0x24403e806f055a 0x25e3b381410f06 0x2f9c6ae83d30e49 0x2dec3b288ed0dfa)) (q (w 0x16e45ad8b5f0a36 0x66c2f784c50eea 0xe8c3448633106e 0x5e40b287550ea2) (w 0x11dc03380b50492 0x19a4037801f052e 0x1e0c04880bf015e 0x5a41d8807d0282))) (q (q (w 0x2df4402815e82cb 0x5943b7864f12b6 0x1d443b380970ee6 0x2fc3aa806f015e) (w 0x1f40a087830122 0xe8204bc1690762 0xa5c03e80970986 0x1e0c048806f003e)) (q (w 0xa541d040918282 0xd2a04bc07d0986 0xae20afc12d149e 0xb8c17382a504b2) (w 0x112c0af88cd02cb 0xd5c4888907045e 0x267c3aa415f8c9e 0x1dbc41b84c5017e)))) (q (q (q (w 0x6243b9801f02be 0xe8c04b8767005e 0x1e0c1d881690ea2 0x2bc0bc807d0282) (w 0x7e3b28091090e 0xd345bd86ab0e19 0x25e1b3876e8123 0x7c3b8807102f1)) (q (w 0x5c62b9817882bf 0x18e411681f70759 0x5d60df801f0762 0x2ecc1a782a90ecd) (w 0x25c0ba877305d6 0x1e0c00f8771037e 0x162c3b540978282 0x5d66a383d5065a))) (q (q (w 0x1c2c20386c301c5 0xfdc5fb81751bce 0x2f9c5b88d3d0926 0x1d441d183d51a8e) (w 0x1dd428d815f00fa 0x5043c18171012e 0x5e400f8771015e 0x2e744028164812f)) (q (w 0x1d52057c64f06ae 0xec403e80bf012e 0x84c442409782d2 0x506243810081c7) (w 0x20e041829715b5 0x1441ea85c91b5d 0x2c5c42b8a2e80a3 0xa2c0d8817e82cb)))))))) (q (q (q (q (q (q (w 0x1640b8cb0302d3 0x2c5c517816500c2 0x5c2030c7eb0102 0x7a0b8c1250fd6) (w 0xce019819b98ce 0x22120cdc0790335 0x2c0c2d5853b14fe 0x494019819b0f66)) (q (w 0x158422c89cd02e2 0x59431c80c30a3e 0x30e3f58b17145e 0x2d2013c0270a81) (w 0x216042828900ee 0x1860ec80610185 0x23b2061c21f0bd9 0x9fc11341658b76))) (q (q (w 0x33f404b41718516 0x66e03c807503e6 0x21e20f9c4a70c55 0x1d404b41f789e2) (w 0x121c2ee83348413 0xb0401481aa8427 0x1bd418f82a11a02 0x49c178422d8dc2)) (q (w 0x60c3ce41278102 0x1240278136846b 0xbdc3bc803c8093 0x2040bc404f85e2) (w 0x5e647c88f7056a 0x2d4a0cac19506bd 0x6fc01e4245883a 0xac48c424983b2)))) (q (q (q (w 0xc7c4db402b805a 0xaa621382e88533 0x7aa027c04f0405 0x8841c141eb86b2) (w 0x29e434988ed1202 0x14ba15cc64f0a36 0x27a16dc5a1034a 0x81a04fc011002e)) (q (w 0x74c02b822704f2 0x271c11e891e85d7 0xa0e14185770b4e 0xcb60df81d5093d) (w 0x4c00c801d003d 0x10ea1b3c4d5099e 0xecc1dd8b8502da 0x1cec3e787e482db))) (q (q (w 0xc4430781710a6e 0x19a404f891f198a 0xc4610f86230b4e 0x9fc28c8c250bd5) (w 0xdce0df85cb065a 0xde606d8a7f15f5 0x17ba1c1c0db14e2 0xde42ef438982e2)) (q (w 0x280c39d43798f3a 0x27c10f81b50682 0x2c4c08443418cd2 0x42625482610a1a) (w 0x87c2d5828b0be5 0x1bc0c48bc68717 0x11dc478879108f2 0xe5e235846308e2))))) (q (q (q (q (w 0x58a1cdc99f113d 0x25540ba43a3813e 0xf542498b7107ee 0x23c20bac51b0ae2) (w 0x21ac2548b511b2a 0x227a1d5c371110a 0xeb644287b31c62 0x4c00e801900f9)) (q (w 0xec64f5882c875f 0x320c34e8661075d 0x7fa1d7c63309de 0x4c04b42eb85d6) (w 0x11ac009c01d0032 0x4400b807c8033 0xac4009401d8036 0x3042158ca89151e))) (q (q (w 0x6fc2e581d500ba 0x17614a8c330a3e 0x172c196851f13d1 0x6fc19c83a1041a) (w 0x16401e4339852a 0x172c0ea8c570ac6 0xce410689450c12 0xa540df839f0742)) (q (w 0x21c144824a807b 0x1d403c807c80b3 0x2baa106c2b500fb 0x2c417424b8bf2) (w 0x11f40114339905a 0xd3c0f1402381aa 0xee613c87048743 0xf260d586e30eb5)))) (q (q (q (w 0xf3610f872d02c5 0xbac1038079012d 0x3b438288b704fe 0x6d431380e7043e) (w 0x1f2c56b81ac81cf 0xf0445443d78cb6 0x20ec1eb85de87b7 0x22a21ebc63300e2)) (q (w 0xa1417343e3882a 0x12a46574285825a 0x984323801287db 0x20ec1eb8b970952) (w 0xf5e31984ef003a 0x436086807d07d9 0x381a1f6c4150f65 0x1b7c352806b16c2))) (q (q (w 0xb142fc82a30356 0xfb406d8e310582 0x8a439588b1021a 0x4361f1801d0846) (w 0x26441f1cb9706cd 0x12a413080ff0756 0x3fe31984ef003a 0x5644d085ad0025)) (q (w 0x21a407f87b3172e 0x7408683d70d0e 0xf8c18840ff8c66 0x4363198505145e) (w 0x38c40c540ff81fe 0xdc40be81bd03c2 0x1a0a07fc07101fe 0x5662da85af06ce)))))) (q (q (q (q (q (w 0x4c113831312c9 0x16d44a481590b9e 0x4a0accb371812 0x9840848b5109ae) (w 0x1e42084c4ef0952 0xe8c2d581b100b2 0x21ac3d983ad1732 0x3fc18c81590212)) (q (w 0x2c641344059803a 0x25242d780b9035a 0x1641b8845302fa 0x7403880ff0632) (w 0x2d44216801280b3 0x3fe27784a904c2 0xec41d9821f0805 0x3fc3ce8cd918be))) (q (q (w 0x29dc1f5410980b2 0x61469a8b510c32 0x2ec24141598952 0x19dc4cb87a90ec6) (w 0x23c326838b02da 0x103423885b109ae 0x46464183af0d3a 0x108c31984ef0646)) (q (w 0xf24226408f803a 0x281416284db0177 0xc8c45880db1c62 0x5b404787aa82db) (w 0x74211822902b2 0x23e31984ef00b2 0x21a46ca83a1075d 0xc8c038808f0212)))) (q (q (q (w 0x1eaa047c05909de 0x108c41980ff0d0e 0x7404782170ae2 0x234a047c0590646) (w 0x122461d84e9021e 0x320c6ca869f08ea 0x78c1a7810989ee 0xc8c34388690f4e)) (q (w 0x1644518410f80e2 0x141c3d380db02da 0xc8c047810f04d2 0x20ea02cc07100b2) (w 0x23e3dd809f08a2 0x43e64184bd0025 0x1d8c41b82430f21 0xe6c44f86a1098a))) (q (q (w 0x18cc27783970716 0x27c0b1822904e6 0xb643c084511152 0x16404f810d011e) (w 0x27e04c8012811f 0x11ac2e6826303c9 0x13bc6ca85b30026 0x4360b1828b0c66)) (q (w 0x5c00f408f811e 0x7e047801b0022 0x33ec3458025171d 0x1b8c382839903be) (w 0x167470481a301da 0x2efc4cf876317da 0x22241b883bb0a36 0x22343ea80b7037a))))) (q (q (q (q (w 0x96038857110b2 0x11d2047c17d0171 0x28fc28a84d108d6 0x56625784f71b2a) (w 0x16400f84f3004a 0x434442401f8c7e 0x9600f87d10332 0x20b202cc2591b75)) (q (w 0x2e24070416d8a0e 0xa409588790212 0x22141918c1510d2 0xa643c8e3b0202) (w 0xa4070c3b9086d 0x1f440b684f718e6 0x7c43e802502b2 0x3fc0cb401f8c7e))) (q (q (w 0xe0a012c01f0c7e 0x1f142da845106ce 0xa6421863f032e 0x1e7c014810d10a1) (w 0x7c3e28197004a 0x8d43d9401f8c7e 0xa62618c8e804b 0x7a07fc5ab1729)) (q (w 0x7c014801d13b2 0x1e0412f8134803b 0xba4518401f85b2 0x185c04d40298532) (w 0x189c29d85390766 0x57a084c59d0137 0x4600d8011002e 0x5e23f83b314b1)))) (w 0xc200dc3190211 0x21a448c8299064e 0x63 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,139104932773974),(4,2031683),(5,66527433515093),(7,2040039),(8,1335381),(9,14631420108),(10,8486502191234995904659),(11,70126146885093315647807548),(12,14631444684),(13,574473395282612384192801513524),(14,17114644601),(15,14646962521644095184916),(16,38388007003764642447548441),(17,1012666387638228292889223798805),(18,869278299288158232),(19,468421095188537349),(20,309515235771033296773925142548),(21,37936842579973),(23,100609676443681),(24,309517050045161398259471777796),(25,7932924201697455186054),(27,8117486230121823289488),(28,1107986125593690247),(29,1613965),(30,1135034112643711028),(31,9003056068993060470933),(32,34088551882759),(34,1382790499314526388741768482492578726093725702),(35,252569994295951702154945961988),(36,39034340671495),(37,7181353014),(39,9076843019995104592008),(40,1764745442952505436582666146332690),(42,104465886683271),(44,33551602465288054177587206),(45,122106193817080500637327413),(46,1040457420957532322),(47,139646097612885),(48,76170886965403966797455465),(49,16711901399),(50,7305658333200229924999),(56,8120885333),(57,9731907719),(58,10268778631),(59,9731907717),(60,10268778629),(61,10268844169),(62,84122438541365),(63,125351507066965),(64,12282290311),(65,9731899525),(66,114360820310149),(69,16979255381),(70,16913473660),(71,139102582915127),(72,1393961288855806964047076799914599220410204164),(73,12752183431),(75,9798992004),(77,584377824689692690899568074804),(79,119860458823823),(80,572025875844210733),(81,139103456428220),(83,139101173375029),(84,1576312102153994317),(85,1076485112491466790),(86,4612235524109293625421),(87,38388006918205595376345110),(91,1031441972680376372),(92,139103523487799),(93,309521885748484892772310228996),(94,155037179535383),(95,125909249589300),(96,3763527634444456501268),(97,1071986469055889584),(98,563017027187785773),(99,1044961022799355956),(100,38388006873149258003284014),(101,8560329705974398378119),(105,12953460911),(111,16980123703),(112,1148513573363982388),(113,76170222414208864461709337),(114,122060555886739),(115,125904954269748),(116,10000425012),(117,1144053409075879989),(118,10268876852),(119,103364361756724),(120,10000310324),(123,314474552821518694062750154812),(127,8560320686677697003652),(128,1139528361589792823),(129,468430992874053709),(130,25995041347460474903633926),(135,140204242993342),(138,1416267481563032157473926918054594930176016428),(139,9371914347487110922366),(140,7047480478460130828312),(142,14429610036),(147,118210252169351),(148,1044962121573064870),(158,139654957023358),(160,139096341798967),(164,118211325739161),(165,118757524570164),(167,104465886994582),(169,896282853078900744),(171,17114800372),(173,1026904283629002776),(174,12913148740845991215124),(176,15436669071),(177,140202162356386),(178,4685941425715100115014),(179,572024226576769071),(180,1044961019242528904),(184,12483698850),(185,2040041),(186,311997463706443362386831654937),(188,1148518520360829048),(189,8322211907),(190,139103590596694),(191,1044931881714614408),(193,16980123831),(197,139103523487844),(198,1116993323036344440),(200,548888),(201,15089819494550314680345),(202,2576128489249363464843607927070744),(203,136353804714048),(205,9076847523593859547273),(206,4612176966317813178393),(207,2398355985746165424149),(208,16979230736),(211,1116972981668618360),(212,1315079681447600132),(213,1315106069726666756),(215,30238247649287),(216,15369347237),(217,11074052148),(218,15369281588),(219,15369281669),(220,11610923060),(221,963825851366285337),(222,1139528363737268289),(223,1908967),(224,117654522871828),(225,684613670793830424),(230,8707800048278948495422),(231,125906363514932),(232,12282355879),(233,11745419399),(234,15503581351),(235,120960977658043),(236,15503646887),(237,15503515783),(238,1040449723704950919),(241,3173222820734921252885),(242,17114562767),(243,118761685901447),(244,1035927981531652230),(245,572025879065534511),(246,11208532105),(247,13691822215),(248,69827377856572),(249,136903963369679),(250,554003234286264358),(251,14965981268),(252,572025879065714767),(253,468418346275250181),(254,96768164659336),(255,127555161342116),(256,118210453495984),(257,127554490237064),(258,127556302192776),(259,127555161325704),(260,84122438541444),(261,83571004596248),(262,824257148368265269),(263,1108003718585311410),(264,105561505751093),(265,139098422296663),(269,16980475956),(270,495453140528062471),(271,1908965),(272,468430992672546863),(273,270246217769164845),(274,105014568083509),(275,102266259734690),(278,118781573940592283442593836),(279,563017027993190445),(283,4464566976134622248968),(284,105016045478050),(285,35738289020960),(286,139103724937437),(287,172881555277462343628405728030493577166892),(288,9076667379610174193814),(290,32039854998555396250550288),(292,127005875372168),(293,88255274626574772458389508),(295,572014334193311791),(296,16711983319),(298,17614360195764928077464281604348329988),(299,4685941425712012869679),(301,16779010258),(302,125906699345972),(306,18112780208601387838662921077085610021),(307,38388006918186353922859061),(308,117659958976566),(309,2150185501824687082370019671310342),(310,8191345249715840270484),(311,1103502869683429563),(312,140202632142998),(313,138546787024920),(315,119687567144357779625836561),(316,11611185204),(318,124807187431476),(319,1450159),(320,125359291662422),(321,1139537714687254690),(322,144296839109091882436402400360247366721557),(323,12953460909),(324,11879686289),(325,1450157),(326,14647012062339038109700),(327,8707732500884695056524),(328,3837386676580475330592),(329,12953264180),(330,1581233),(331,1450129),(332,68723436593172),(333,2039961),(339,9372063008604333727829),(340,4021840619162602684460),(341,70126146709430938135601177),(342,12282388532),(343,12550823988),(344,14497276057),(345,69827310379055),(347,4095636603756207259692),(348,172884213733463819398723349341585698930732),(349,139102583029846),(350,1139528361589940310),(355,14647097636781151133702),(356,8214690354359640390107274043138069),(357,3099219650765100589062),(358,103365100077108),(359,1098981675118133300),(360,1098981675118002228),(361,1098976176620339252),(362,9002857882567748780084),(363,1026938370905677910),(365,4612154448320548741165),(370,140202094542912),(372,4021840609816753848364),(373,70124560519167617329586228),(374,8560320682279046381620),(375,118209782014004),(376,104465886920854),(380,382835107532316694),(381,8707750515283405938852),(383,4685941425715099918383),(384,14899970255),(385,37480611536681379645997122),(386,66527634972742),(387,391859900382388246),(388,2040024),(389,1581239),(391,68727664648261),(392,16980418780),(394,252565763055637102942576877574),(395,33551455035463848864268334),(404,21104030006664844438919634463823945772),(405,37480611392548597437677612),(406,135255434215599),(407,106115557081250),(408,127008962699471),(409,12685107252),(410,139103657705574),(411,139100905914530),(412,963870383936438326),(413,869298637636034585),(414,127008962355252),(415,572025876515356719),(416,9335083947121696170036),(417,314474553374961569013124489260),(418,12684992564),(419,571990141984759834),(420,16980090932),(421,262472003489939295253937274900),(422,4464575992126815543303),(431,8322211925),(432,14647012049694654382098),(433,12953567293),(434,103364160544820),(435,139103053734094),(436,8191178623127905386646),(438,9408884439711967797410),(439,106115691421858),(440,16913186940),(441,9076838511993269559364),(442,7121235892719239733273),(443,1035927981531652233),(444,76472675477756428272713781),(448,1139531663682060340),(449,76472675522755589497593881),(452,1071986467646423202),(453,15369633965),(458,1139530566855147724),(460,135800693096500),(466,16980304017),(479,558494188187418678),(480,16980426854),(481,4095641094161963606038),(482,8053899348),(483,97926828761958441661038596),(485,13691822212),(486,9408870920117193818164),(488,69827377619015),(493,15436054630),(494,4612154448319676391460),(495,12027736550504854511622),(498,69827377635407),(500,1802447),(503,68725651234869),(515,15053020595190753755202),(516,382843353936633879),(522,17114833079),(525,139104865493112),(528,572025879132741702),(532,1116971880478351369),(533,1044961021390094500),(536,114360954527880),(538,14499438108649850052614),(539,1148513574035144756),(540,4686036001857030864941),(542,14831886421),(545,139646433435735),(552,1148557007630123060),(555,139652339056761),(558,468430990793498671),(566,134702926586022),(584,56631157776406),(587,8275532635339926829490472726577196),(593,32038895686787773938122796),(597,139104865665144),(598,382841706011369489),(603,32039965692530637859733531),(609,12953559092),(613,76471494534826903252738116),(617,1139532215585275928),(621,563017579627978772),(628,17114554513),(633,126458199482470),(639,968378385771675814),(644,76170886965428709299183788),(657,103915527094324),(658,1116976830361927800),(660,454917993894682649),(669,1062977070777794724),(672,468421095188398085),(674,309517049787042104611669819408),(683,311994441502525245713119985710),(685,117658012811350),(686,138004615110748),(691,17114800357),(700,1139538262832316561),(707,4538191810746502094868),(709,123616465476724470424158212),(712,490925348289355796),(714,52232909922372),(715,136354274590840),(721,1639370194458083372),(729,17114554583),(731,572025875709927444),(738,1648386740299874350),(740,29138736037893),(746,73753035317191151981904020),(751,8412535036312325374005),(784,16712114228),(786,16980549684),(787,16443547700),(800,136905574121687),(802,15089999660526313381934),(805,32040039506532928642973762),(808,563017030409297997),(809,68726053888055),(812,114360820310158),(822,144296838723723622877905568947629688242180),(833,139104060407996),(835,382838957366747161),(844,139102583791702),(849,1121521665903616084),(850,1751936540138848260),(851,15089819494548301324294),(855,14362001472),(856,1823994134176776196),(857,3318039),(859,9371981942711529709673),(860,136354408792184),(861,139103724937380),(863,562985691106353184),(869,1026904286045216792),(871,262470492037476332793191841836),(873,3186971),(874,3219739),(875,3350811),(876,1107989974219931700),(877,3318049),(881,3252517),(886,3252519),(887,38388006918186353922916405),(889,3350823),(890,1769972931565568044),(891,14646976032994075500562),(892,1783483730447679532),(893,32039855016569794759639046),(894,1819512527466643500),(895,1842030525603495980),(898,783716505988833332),(903,68726724984883),(908,53882311630898),(909,3318085),(910,11990775497364351410180),(914,14942340130748496445506),(915,5839020087),(917,5704802357),(922,3318097),(926,37480611536681379444654146),(927,8191322743263783567505),(928,1121530463203934262),(930,1580799754298769412),(932,3318111),(933,127008022741145),(934,35738087759892),(939,136904768413748),(942,103363288014900),(960,1491011),(973,124805576818740),(976,544992186538844167),(996,127005875339414),(998,16980361361),(1007,16712007895),(1009,125906027847732),(1015,57180846399558),(1026,563017030409134125),(1031,135802303709236),(1032,16980336692),(1033,1044962121103048879),(1034,135802303840308),(1035,139100503089204),(1036,16980590644),(1040,1112516666678607924),(1041,134153036259380),(1045,84122706968628),(1051,17114562705),(1074,1148556459015700687),(1075,68725584339004),(1076,32989040254996),(1081,7895895596213285339188),(1082,14362878038),(1088,314474552821464661863076216894),(1105,572025879132758024),(1115,1098981124422664244),(1119,6912983127),(1122,69827377741886),(1123,95118830026900),(1124,3210116310531607797785),(1127,3837386676579804168214),(1128,544991085953859592),(1129,131401304367238),(1130,468422194498838549),(1132,35735805804561),(1141,106115691282594),(1144,1135026966690889852),(1145,1148544913472061602),(1151,118478567708927282362368006),(1152,69827377872990),(1154,1099008066954502308),(1155,69827377872958),(1160,572025878461554743),(1164,30240126828564),(1168,16712106199),(1177,1144039658134085701),(1178,140202632241302),(1181,468429890140667909),(1182,14832746643),(1183,74962108724252676436459620),(1188,16980222140),(1195,32947139713126520442175554),(1196,14430027929),(1197,571992890495336480),(1201,116010759012502),(1204,139103053660244),(1215,12953452709),(1216,69827377725500),(1217,571992890495352870),(1218,8781650092566124806215),(1220,74357940935341591244529842),(1221,4095636594410358423596),(1227,563017030878896181),(1229,103912238432364),(1231,6778749013),(1232,16980336855),(1233,69825095983126),(1234,1148554259388268664),(1236,34088551882790),(1237,76774980764688875326193806),(1239,130300517498972),(1244,69827377856604),(1245,571992890495377446),(1248,1349339381350536310497796526711815125044707332),(1252,1026926273861558336),(1253,105007051874342),(1256,106115624206397),(1257,8781695134059420057773),(1258,8412580035473550254105),(1260,1581218),(1263,454914145603985433),(1265,4612068860133533720601),(1266,8412535003326976540692),(1273,1026920776303419446),(1279,382836208453320729),(1280,14942245541958624911366),(1282,4612100396326712680473),(1287,1044962114592628775),(1288,9371972879434429931545),(1289,17114652891),(1292,2576168108166656024956687278940204),(1295,13221142548),(1299,12953452605),(1300,13221199957),(1301,1040437078246555702),(1302,112163542253718),(1303,1135033558257049705),(1304,563009331411722260),(1306,30240126844950),(1307,1108020211259728022),(1308,247727118711201797),(1309,936845491127328910),(1310,563000534983155732),(1311,17114562776),(1314,1148553160883421371),(1318,9999974485),(1321,113260906021007),(1322,122055858217102),(1326,990910679707410631),(1333,6778691604),(1336,1026926273861517332),(1340,314470321470415540720478142508),(1341,9150233644881338966041),(1342,140204511797431),(1345,8191178622027722571918),(1349,1769677),(1358,8191178622027722571921),(1360,95669055668379),(1362,562985691240636436),(1366,6912925718),(1370,1112516666678870180),(1373,2150098845719558045365482201071620),(1376,12953550911),(1384,2535563671855448907461402672087084),(1386,21104029996757999467943174895263260718),(1390,130300651741244),(1391,56631627538470),(1393,37480611523167831783391252),(1395,106114684649634),(1397,88255274473445787856699396),(1399,486445941273698389),(1405,9335083946571133788180),(1406,9408947485157673500834),(1409,70126220757663846895992982),(1411,2576128490155799620174094575067180),(1413,1026920778719633462),(1414,125352446599252),(1423,544994935452770340),(1429,562985690569318417),(1432,34088551653395),(1441,69822679752751),(1443,14831755284),(1444,70126220933327874010955926),(1445,16912310332),(1448,14899937487),(1454,68726255427661),(1455,68725651284027),(1456,468430992672219143),(1459,468430992672809039),(1463,69826370822199),(1465,69825297129531),(1466,170158797759884624772029103481517764886572),(1468,571993285661066193087746924678),(1470,572025876515348512),(1471,4612176966318350024741),(1481,1139544860908699810),(1484,35735805788177),(1486,572024230267854903),(1490,1026926276277772352),(1492,1144040757646008425),(1499,69825297080375),(1501,108308875231240),(1502,77078097870501145153880262),(1503,59380540940373),(1510,139102583701558),(1512,21442624430087),(1513,16979230784),(1515,454899300049461268),(1517,77078097870501143609884817),(1518,968379483134885942),(1520,139102918746196),(1522,59927746158624),(1523,563007134804754509),(1525,144296838723706290810587421937615168020501),(1526,468430992672677956),(1530,144296838723706290810476723457673614475268),(1533,292766964148019217),(1534,74357977635137014018646103),(1541,68726725025851),(1542,572017630178107414),(1543,30238717452295),(1545,986372990856986758),(1557,9076667379610442629270),(1561,869299193499730082),(1570,1787965337627672585),(1573,1148555360443678927),(1574,468429893161099300),(1575,56631627522084),(1581,105011884302446),(1582,131404458352765),(1583,46733808017433),(1592,67074706038837),(1593,17114579119),(1599,5839020054),(1603,75323526398020),(1615,571992890830938160),(1617,17593863929873),(1622,16712122597),(1633,84122706968597),(1641,6979870728),(1645,69827377520690),(1646,571992890495352854),(1648,4685864843627626668057),(1649,17114530000),(1653,112711754195080),(1654,454892702778163205),(1664,68723436593188),(1668,1044961020786090148),(1679,88859885128368867582066694),(1681,15089819494550180372486),(1694,56630687752217),(1699,56630687506451),(1707,33539064520742),(1709,495453140528414807),(1710,68726255476821),(1723,51682885181459),(1729,68727664713805),(1738,1818829),(1745,2576128491667288936085707345477676),(1746,544991085618315332),(1750,1116976830227726456),(1751,30830043577577798159613956),(1753,105015642783906),(1754,14647129172424775868422),(1757,32038674285319895036256262),(1760,468430992874053668),(1763,572013781216305199),(1770,14905446628856040955950),(1773,8523538511),(1779,69825901322327),(1780,391847256133115929),(1788,9076870068535266394247),(1790,163422896224259102404061036553),(1809,10134282327),(1810,572008833883758630),(1811,68726725271643),(1816,55531041890329),(1817,68726724976693),(1831,32040297616812779986280454),(1833,14905541226988472623148),(1841,2150170653798250262905154383044652),(1868,88859885128367218314625047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722927 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14f2008c0110fa1 0x89a084c6271452 0x189c196803f116e 0x4428f833d036a) (w 0xabc167410d837e 0x21c14480b4826b 0x5663188bbc816b 0x76c039812300c9)) (q (w 0x5c44e9406587ce 0x13dc52288f302b2 0x284c0df85c70c62 0x57e008801d02b3) (w 0x26220b6c9e307b5 0x13241744185855e 0x1ea20ccc6770cea 0x37f20d6c8470526))) (q (q (w 0x87c0bf41db80de 0xa3451a41df836a 0x33ac04f80b283c3 0x27c2378012813f) (w 0x12a04fc29719d6 0x2ce2c9858f173a 0xa1c06981250481 0x1a442c3869681a7)) (q (w 0xa3c01d853a842f 0x2a0a01dc5ab0362 0x11bc04c86590a02 0x11fa11ac011024a) (w 0xd82120c3d90df6 0xbec29d4243851a 0x97e14585ab0362 0x7cc0318a8b0025)))) (q (q (q (w 0x6dc0bf4063894e 0x2ee1de80ba83e7 0xc22130c4c500c5 0x9844414263894e) (w 0x36541808012850f 0xe943c7428989e2 0x1e3a147c7b1095a 0xa3c14342af895a)) (q (w 0x1cc04b42cf84c2 0x5405a808505f7 0x5600882350e7e 0x5211ac3571101) (w 0x20e200ac4f108ee 0xabc00a830193c6 0x1ec414382cf1172 0xeec49f401584c2))) (q (q (w 0x5bc1238c5f0766 0x21c019809702a2 0x1cfc0ec80b5010a 0x1940df847709e2) (w 0xa1c26282af002a 0xc0400882610f62 0xb3c45c82870f62 0x3654009401584c2)) (q (w 0x13bc2d9808583ca 0x256452e8148810f 0x540a4c0110952 0x444ec4015898a) (w 0x6040b084a482df 0x11e412d81550c0e 0x7ee1de81fa83cb 0x4400a89d9109d))))) (q (q (q (q (w 0xac200ac4c500c6 0x34c10040638952 0x2a8401b40d38c76 0x36c44140378022) (w 0x89e00882268403 0xcda123c01111d5 0x4429142618022 0xabe008832e850f)) (q (w 0x2bf2158c01115cd 0x4422842cf8022 0xc260088bda8603 0x1d2a136c01104d9) (w 0x446d943138022 0xcde0088436865f 0xda21b0c0110e09 0x4458143698022))) (q (q (w 0xe6e0088b92872f 0xe021d0c0111539 0x441b643818022 0xe8e008873e86db) (w 0xdba11cc0110471 0x440b1436f8022 0x39e00880e682c7 0x38202ec01100b9)) (q (w 0x4461940e18022 0xf6008803c8757 0xbaa0b8c01102e1 0x441e642eb8022) (w 0xe260088388875b 0x562141c0110505 0xec12340118022 0x277c44e821f02b3)))) (q (q (q (w 0x220c06d8a3d0632 0x36c51e8319073a 0x106c45c80151106 0xebe3d8884f052a) (w 0x220a1d8c4f10745 0x136418843b9940a 0xebc14788828793 0xa3c1dc88b8851f)) (q (w 0x563d883af002a 0x165c0a281e71b59 0x5425481490226 0x58452a807c828b) (w 0x44c2788959028a 0xf842cb4113802a 0x44c00a814912b2 0x44e1ab81e2802b))) (q (q (w 0x5160ff8377040d 0x1ec200ac2630029 0x220c00a8891060e 0xbc40e883aa8293) (w 0x20e41b580f3052a 0x213c3d8814901fa 0xeaa0a4c0151122 0xdec0a741619026)) (q (w 0x78e25588b8829f 0xbe444141e7802a 0x54448883901fa 0x80409d428f8f62) (w 0x365408742f98f62 0xda2087c63506fe 0xc1e05a8431031a 0x19c214808308ee)))))) (q (q (q (q (q (w 0x13743d8828f05f2 0x80610087b086ef 0x26449e84af0a1d 0xe8405a8a3b034e) (w 0x80409b80f30133 0x544488ce11072 0x1e3c14b847709ba 0x5243d883770312)) (q (w 0x11dc2578ce28403 0x20e4041830686f7 0x22ec1008ce100ce 0x6243c7847706f6) (w 0x1ec400a889106ee 0x1452100c4dd0292 0x255c33a4307895e 0xa3a1bbc64f1302))) (q (q (w 0xa3e087837b14f6 0x46c0c681a70105 0xb1411980ba834f 0xc8c51884831c62) (w 0x8ce18b89008177 0x5ac44180cf0175 0x165c04480b102ee 0x69c04c84f50d72)) (q (w 0x6243c78477052e 0x193c488883905f2 0x5240f387b1002a 0x13dc14740898402) (w 0x1ec400a80891176 0x13ac1d040898292 0x20e404f80b5034e 0x8040a481e71222)))) (q (q (q (w 0x224214847700ce 0x269418340998f62 0xa5c04c88bb19d6 0x224033842908ee) (w 0xe5a044c7b1002a 0x7b40a1409983b2 0xbdc106804e8163 0x13e31c81bf03b2)) (q (w 0x213a0a4c21f03e5 0x2a941af416b82de 0x7a40f7853a82ef 0x87c0b481b10b56) (w 0x2140aa826c834f 0x5dc067843d09ee 0x24d411381a7113a 0x13dc6ca8c730022))) (q (q (w 0x22409581951176 0x20e40b588ad10da 0x388c00a88911106 0x65445d8011114e) (w 0x22b443680890256 0x20e40b580151122 0x15ac57740859106 0xe242f8889d0b3a)) (q (w 0x5c411388d30716 0x39449a81810a16 0x1d403d813f02a2 0x13dc639808500fa) (w 0x65445d8011114e 0x22b443680890256 0x2244441883902d6 0x2d442cb407b802a))))) (q (q (q (q (w 0x22ec27b807b147e 0x22b44368883032a 0x54044812b1122 0x227203dc83902d6) (w 0x7f40d181b1189e 0x204178832f0516 0x229c44181431b5a 0x444044807b009e)) (q (w 0x2272042c08900f6 0x71419785d515be 0x18544b1819b05ea 0x36b4066860b0c06) (w 0x229c15a807502a2 0x21403e810b009e 0x54448808900f6 0x1ee21580fe80eb))) (q (q (w 0x1e9a042c4f7021d 0x1444940898ab6 0x3fe3178cac819b 0x4840bc811b012d) (w 0x287c29d410b82f2 0x36c32780ba821f 0x48600a88788237 0x25fc15882150289)) (q (w 0x3c0a1c2d9027f 0x1d4422829502e6 0xc2c00a882f002a 0x33408d8015108a) (w 0x5160908075002a 0x22542b38e311111 0x1d400a8121028a 0x51603b82fa8243)))) (q (q (q (w 0x4fa0a8c16f1085 0xa5403a8173001e 0x34f4424413f8616 0x4844138075001e) (w 0x32b45384179827e 0x1d409f81790c5e 0x1e4209fc15101b6 0x5e6033806f013e)) (q (w 0x21f20cdc5cd0025 0x48403a800f1a7a 0x32b435141e7905a 0x1d400a81e70c5e) (w 0x48408d835e83cf 0x1dfa0f4c1e7027e 0x2d1c06d88371946 0x79c464883d01b6))) (q (q (w 0x7b60f48121027e 0x13a41848d950335 0x6243bf84f708ee 0x232441e862903da) (w 0x1d40b9812103d2 0x2282090c1e7027e 0x29f4508413f94d6 0x17fc65681e703d2)) (q (w 0x48431781730c86 0x36c05d412180ea 0x79e1af882c8337 0x1e920f4c7cd0f11) (w 0x7b609080750536 0x18bc1b58a370c85 0x2ab407981430f3a 0x5cc044879f052a))))))) (q (q (q (q (q (q (w 0x3c00a829b0f56 0x14ea0a1c12100ea 0x16ac0d3807b006a 0x31cc167828b0362) (w 0x1ed431484f71b2a 0x5cc0c882d9032a 0x1d4007829b0f5a 0x48404481ed0286)) (q (w 0x3fc3ce41ef802a 0x1d4090829b03de 0x294c029817e81ff 0x13a40c08c13118e) (w 0x4c167817102aa 0x21946ca8c73126a 0x1ed406784f70c52 0x22c0c8819502ee))) (q (q (w 0x3cc0a187ad02e6 0x1eac04480ff155a 0x1d400780150536 0x190a029c1ed0242) (w 0x14c3ce862f17fa 0x3fc3d48aad01e6 0x3c14d81730f56 0x1d400a81210112)) (q (w 0x1be472781e0802b 0xb02029c2d90f02 0x1ac1fb4075833e 0xcd4454408b87b2) (w 0x48634c884481ff 0x21a40d7832700a5 0x50e395885480a7 0xbca0bbcbd31109)))) (q (q (q (w 0x484449419583a2 0x67e06d88868243 0xb020f0c71d078d 0x4bc0f041ed8e1e) (w 0x14a40ce852c825f 0x231415b8906833b 0xfca0f7c4a303c3 0x1b6c187818f08ce)) (q (w 0x1b3c22e890683e7 0x379c21085b714f2 0xa641ea857103f2 0x35c2c541fd802a) (w 0x379c21081fd080e 0x351c1ea857103f2 0x37c3d94201802a 0x23c4494025804a))) (q (q (w 0x29c0b68848811f 0x54a06fc8a910fa 0x227c0bf8b4900ce 0x26a401d80f3038a) (w 0xe741a7824705c6 0x27fc27883190346 0xa5405381770d0e 0x6fc14f8015070a)) (q (w 0x121429484ca8077 0x54e0bb89c9108e 0xd9c00981d702e1 0x260c0e2812903fe) (w 0xa7c4a486bb02a6 0x21a418c803b037e 0x7fa0a9c9190346 0x260c3c881c5052e))))) (q (q (q (q (w 0x54c4428851095a 0x6fc14f89190346 0x2684144403b8076 0x5b6442815389b2) (w 0x23c06f803b01b6 0x131411e89e48077 0x20cc41680db06f2 0x22aa01dc03b1076)) (q (w 0xb9444a40df82be 0x8360af883c83af 0x2e64136c3a50f25 0x22f4053819f10a6) (w 0xa3e00a808f02be 0xee00a803b041a 0xcc065861703b9 0x6fc14a820503fe))) (q (q (w 0x27540bb40cb83b2 0x38c414081e883bb 0xc445cc82058342 0x36c5f082888563) (w 0xd9c18881dd0562 0x76409480cb002a 0xecc68441dd837e 0xf3c46883f5113e)) (q (w 0x2d45a480670066 0x13c409283a300ca 0x1e4423b81d9037e 0x7744428851095a) (w 0xec1ed80150196 0x5f40dd88888067 0x28ba019c0331126 0x20ea01dc0150782)))) (q (q (q (w 0x8f4188406180c2 0x2e940c481e8816b 0x11c0538a390502 0x139c00941bb802a) (w 0x1e2414b87cd0af2 0x32c0948ba5095a 0x2c340dd8b0b03b2 0x15cc2b582bd016a)) (q (w 0x120a0ddc0150286 0x15cc0eec0470056 0x18406d80150286 0x5401d81bb110a) (w 0x221a019c0330ad6 0x57c45e403b82be 0x121c109837080c3 0x12cc44040338066))) (q (q (w 0xfbc1ad8bb70b3e 0x24ec02941bb9c66 0x272a029c0150ae6 0xa640d7839d1c9e) (w 0x21f40f4c0db0676 0x59c0508849052a 0xf941ef42138c9e 0x11c0d781fb004e)) (q (w 0x1741b78158804f 0x9a023c1bf10f6 0x11c421402781b6 0x284116871f004e) (w 0x99c109864f02ce 0x36c0a840278066 0x59c01381bb00a6 0x9e01982670c9e)))))) (q (q (q (q (q (w 0x28414a81e9008d 0x772023c64f02ce 0x15cc023884301b6 0x541338213004e) (w 0x2b0448340278066 0x21fc2c782110676 0x177a013c033004e 0xeac157824704be)) (q (w 0x20cc0df81ef049a 0xa642db8827052a 0x11e019882d01b6 0x193c023819b1059) (w 0x31740b040478066 0x12c02340538be2 0x14ea013c781004e 0x6c42d580671776))) (q (q (w 0x27240ce404782d2 0x43a023c047108e 0x11c5d281b10b56 0x2f7404c8b49079e) (w 0x6fc16c8a2b002a 0x2124278884301b6 0x9c01986af0616 0x25c03b8cea808f)) (q (w 0xad41f38a2d16f2 0x61c10a828b0c32 0x4941cb84ff1692 0x21f40fb81bf03b2) (w 0x46c0a186ef069e 0x9ac02483f4821f 0xa8c2958c450ae6 0xb0416286f905d2)))) (q (q (q (w 0x265c213833f0b6e 0x5419189810c9e 0x46c08788788093 0x9e0198027008e) (w 0x193c02d81f31cc5 0xd8c5a540478142 0x1ac5e880470422 0xd3c6d7805109c2)) (q (w 0x3444d18a35091a 0x3f46f4816701ae 0x11e32786690182 0x1e04023816f104d) (w 0x65a023c0270066 0x5431f80470616 0xdda023c027090e 0x1afc09689a31bb6))) (q (q (w 0xd4c02482c91ca6 0x109c1c282110dde 0x193c4cb83231302 0x5431f811b0012) (w 0x260198027008e 0x2252013c15f10a5 0x11e0df836d0196 0xf3c03388d11141)) (q (w 0x91c5a4817f04be 0xb8407981c509e2 0x68c1ce834f05c6 0xa7c44389ff0676) (w 0x6fc14a8047041a 0x540eb815f004e 0x11e00a800901be 0x221c06d82ab027d))))) (q (q (q (q (w 0x5406f81bf0022 0xce0048033008e 0xca023c4f30029 0x4400a80090886) (w 0x260198487008e 0x2212019cdf9012d 0x11e14a80a706ea 0x60c0bb84d906f1)) (q (w 0x144185883a80a3 0x13641c14047808e 0x11e023885102ee 0x17ea028c29f17d5) (w 0x1442e480310a36 0x95c050864f18e2 0xc600a829f0ae2 0x26e448085470e31))) (q (q (w 0x119c39282e91c4e 0x33b41fa83f907a6 0xa34098818f0056 0x1be401886db003e) (w 0x15c412b82990dfa 0x193c63880a1053e 0x16ec25b4031802a 0xfbc5b78347084e)) (q (w 0x36c028831f1c66 0x316c1ce40518062 0x21a401883190b1e 0x109c25d88808063) (w 0xfbc1ad8347176e 0x21fc5fa831f1c66 0xc406d80d701a2 0xa7c12b80a118e2)))) (q (q (q (w 0xa5432780150ae2 0x6623880188063 0x12c4713859d039a 0x23143a485bb09c6) (w 0x193c25186fd120e 0x274416040a78096 0x241c1a782210bf2 0x16dc14c80a70b7a)) (q (w 0xc414a80150ae2 0x36c185882c814f 0x11c0048031014e 0x95c05080508063) (w 0x14600a8571053e 0x23143a485bb02b9 0x29e25186fd120e 0x88418c85f90581))) (q (q (w 0x16f41b4890704be 0x211c10f80a7049a 0x2f7427888431c62 0x14441388450ae2) (w 0x16dc14c884b107e 0x36c4214051802a 0x11c004803100a2 0xa5451388688063)) (q (w 0x832023c015004e 0x75c013804701a6 0xc40af819f002a 0x2a410b4027802a) (w 0xfd41e9854d08d2 0x7c622802b07f2 0x1be45fa87350e92 0x2cc4118831b1baa)))))))) (q (q (q (q (q (q (q (w 0x246443489bb0f02 0xb6414f825706ae 0x545cc80b30ae2 0x1e841258b60803f) (w 0x311409b81070002 0xae37180150ae2 0x29ac018c1a11109 0xac00182a315d6)) (q (w 0x1bf437c86b30dc6 0xe01380091732 0x19545b38ae30061 0xacc34b86930bea) (w 0x2cc5cc85710b7a 0xc00a80270012 0x9c3a6801f0166 0x2bec10240038012))) (q (q (w 0x1e441d8883a8057 0x12041d984c50056 0x9c5cc803118be 0xac15d88928057) (w 0x7c001822917ae 0xe0a18009004e 0x31141ec834d078d 0x7e37c871b0d62)) (q (w 0x33740208abb00e9 0x35c14f825706ae 0xf641e3402b81a2 0x76c4e0871b0d62) (w 0xe4c15983531ca6 0x532023c571071e 0x2dcc32b830d0976 0x1c0c36a86f50542)))) (q (q (q (w 0x11a2028c38d04f6 0xfd41e383b702ca 0x1cd435883d90116 0x93c02840758e36) (w 0x4cc03a8e53071a 0x542b880470312 0x22e06880d701b6 0x7e2b8801f0df9)) (q (w 0x7c12782b30721 0x138a053c0150ae2 0x7d45b381c90e8a 0x1a5c34985f50caa) (w 0xe1c03a8dd50b7a 0xc6c05381890266 0x5405985710116 0x22e06880d701b6))) (q (q (w 0x4a053c31b014d 0x2fec01840c187d2 0xc06d808b0642 0x36c42a8009004e) (w 0x1bb468f40038006 0x1be417483a7000e 0x2a9414c85b70092 0x7c421381eb0ae2)) (q (w 0x12600a83231302 0x7e0f58b7d003d 0x4cc02880751ca5 0x7ac2b8801f0312) (w 0x34406b83230236 0x1e1200fc0150092 0x2cac43c882d0762 0x15c4015801f0452))))) (q (q (q (q (w 0x2cc00180490236 0x7e0048027002a 0x4cc15086bf1b75 0x334c66d8c710aa6) (w 0x7c1d380070752 0xc0f5864f0092 0x5400485710166 0x9b444a4003804e)) (q (w 0x2e64147820d082a 0xc013801500c2 0xae0af88b4803f 0x28f426d80bb0075) (w 0x9c001801f0646 0x57c0cf401f802a 0xe001801f002a 0x15c40058201077d))) (q (q (w 0x5469e83d5060a 0x9e5e6883a803f 0x2c0fe8b990061 0xf54182801f0ae2) (w 0x29c0234031802a 0x4bc5564047802a 0x2f941c9822b163e 0x35c6a380470642)) (q (w 0xc142b8800b0402 0x912023c01507aa 0x12441fa83f709c2 0x11c0c4812d0266) (w 0x15c46f3801f0062 0x7e00a83d5060a 0x1a9438d806b078d 0x162018c6df0dca)))) (q (q (q (w 0x356c2a98aad009a 0x15c40d582c30bf2 0x11e00a83d5060a 0x21a42e4823104a9) (w 0xc146a380fd1232 0x12600a829907aa 0x17e46ad80590aa5 0xb416282c3064e)) (q (w 0x15c4000806d07ea 0x5414c83d5060a 0xc9c2c881ec8003 0x40188047005b) (w 0xf5414c804902ea 0x546a385710016 0x110c04280268003 0x5424380011a7a))) (q (q (w 0x10d447f4001803e 0x34f455680fb025e 0x2c1ea800101ae 0x1712000c0150ae2) (w 0x1bcc6dd876b0b6e 0x154c74c829904b2 0x5ec63f88d51ab6 0xffc00383a90e4e)) (q (w 0xc1ea83050002 0x600a80090ae2 0x59c1ce834f03c1 0xa5401282990c9e) (w 0x1ed43ce88690632 0x1e9c3cf80cb02be 0xe00a80010f56 0x1e43482311231)))))) (q (q (q (q (q (w 0x260d186bb0f65 0x32c3ce80070005 0x43d387ab0f3e 0xa5c4a480368007) (w 0x7fc12684d30516 0x7140d18e4f0252 0x1ecc02083190636 0xd5c43489bb1232)) (q (w 0x6fc3d6819104ce 0x40af87b50f56 0x29ac3d44007802a 0x7e00087a5016a) (w 0x464160829d09fd 0x1eca018c0150646 0x1e740ec8031003e 0xc00087ab000e))) (q (q (w 0x1ea2003c0010f4e 0x2f5c16285b70012 0xc00383210002 0x40af87b50f56) (w 0x40124003802a 0xfe402e815a800f 0x40208069069e 0x1ac402d89a88013)) (q (w 0x11dc3bb80091b5e 0x35406e805308c6 0x1c32781670f4a 0xc0df87ad0322) (w 0x57c3da879d052a 0x1eac3d3879f0196 0xada003c0150002 0x89c48388c505fa)))) (q (q (q (w 0xabc02e825f069e 0x32c3ce81bf02ce 0x193c31b851f065a 0x1ed43d582830f66) (w 0x400a87a702be 0x1e7c00a80070d96 0x28401240078002 0x43ce815f0f6a)) (q (w 0x1e7c00380150196 0x1e00087a70f56 0x764094826f0025 0x16bc11381130f3a) (w 0x9841cd89490d06 0x13643d483bb06e6 0x18dc0df87a5016a 0x57c3da80030f56))) (q (q (w 0x5400380010f4e 0xa745bf82be8007 0x109c0ec82e909fe 0x26041a783530f3a) (w 0x1bbc1338997067e 0xc3d9864f0646 0x57c3da87ab0322 0x5400380010f4e)) (q (w 0xc841118c9e8007 0x6fc09280988013 0x7e11480090f3a 0x57c3da87ab0006) (w 0x5400380010f4e 0x1b2c05a87aa8007 0xc600a80010006 0xd641a982a9132d))))) (q (q (q (q (w 0x193c19189810dde 0x15cc0c880310f66 0x57c3da80070006 0x1c00f8001002a) (w 0x543d3815f0f6a 0x82a001c0010f56 0xe00a80030002 0x1e7a003c15f0f69)) (q (w 0x36d200fc001004a 0x241c02085bb15a2 0xc641ce87a5069e 0x64414c88690df2) (w 0x57c3da8dc70f5a 0x125a012c0150002 0x8743d084210b76 0x374163825507b2))) (q (q (w 0x1be437f87a501aa 0x1ed46e387ad0322 0x542b8800102be 0x10408282ca8063) (w 0xc41ad8d0105c6 0xa540af87b5004a 0xa7c00f80010f3e 0x1e7a012c0150006)) (q (w 0x94000879d01a6 0x992012c0010f4e 0xeec6268bed0206 0xf243d4851b177e) (w 0x40c887b30f4a 0xc600a80030ae2 0xeec6268b6704c9 0x219c50c823f0a36)))) (q (q (q (w 0x26044cb84270f4a 0xc40f5864f0646 0x15c43d68191004a 0x540af87b50006) (w 0xad461540258002 0xb6a018c63b023e 0x2b7429d40378a36 0x87c0db8207006a)) (q (w 0xc404b80370f52 0x2843ce836b024e 0x1e7c14a801f064e 0x57c3da80030ae2) (w 0x8a400080150f4e 0x6946e0401f804a 0x43d283c90f52 0x540018571004a))) (q (q (w 0x46414e820e8063 0xc43d9864f018a 0x7c004879d0c76 0x1e9c0af87b5004a) (w 0xca2004c0150002 0xf5421081f90686 0x7e00a85711bce 0xc2b881c30011)) (q (w 0xdda000c001002a 0x15c400581f91bce 0x2282001c323002a 0x57c09e400982be) (w 0xa60168028804b 0xb644981bd0241 0x4095819104cd 0xde088804e8063))))))) (q (q (q (q (q (q (w 0x2252020c88b0002 0x20bc133804782be 0x4ac0c880150082 0x401686af0002) (w 0x12603180008083 0xf946d240418082 0xdc134404d87a2 0x540208001090e)) (q (w 0xc40758370806f 0xc63448041090e 0x25fc1cf822503fd 0x6fc0188197052a) (w 0x104243863f006e 0x1c401d4031802a 0x1040188037802a 0x54020848709e6))) (q (q (w 0x221a020c5430063 0x504013404f854e 0x7a013c01506e2 0x9a403880a110fe) (w 0x18fc02780270062 0x74000812b0322 0xa00fc0150082 0x21fc000812b0322)) (q (w 0x18fc0188071032e 0xe52001c037002a 0x9e26c8d9507d2 0x2f8401384dd117d) (w 0xdc41af804101fe 0x7a001c0150006 0x2202001c0030616 0x19dc00fc4c9098e)))) (q (q (q (w 0x4095864f0322 0x225444683570646 0x21e400a8041003a 0x9e00186af0006) (w 0x131400080e500f9 0x7444a864f0cee 0xc00a80410646 0x59466180288063)) (q (w 0x644325811107a2 0xcfc44680010256 0x132426e80310646 0xc8c2b88677098e) (w 0x7444a864f10f2 0xc4458027105e 0xfd2013c0150082 0x8c1ec8545014a))) (q (q (w 0x16dc2038d2308fa 0x240450c85bb0d7e 0x13242638571004e 0x409581910cee) (w 0x21e4191888b111a 0x10400e88950c9e 0xc3578003002a 0x1240018001005a)) (q (w 0x77a001c1850003 0x413f81d300e6 0x405b87a6802b 0x8e00080e6803b) (w 0x379c2108b7d0d9d 0x9e1ea829103f2 0x7fc101823900a9 0x6c4dc40298102))))) (q (q (q (q (w 0x211200dc0011302 0xc600087a70526 0x130c411875d012d 0x7fc10380570002) (w 0x189c0da821f052a 0x10641380378002 0x12600089af0135 0x1a9c240404f8632)) (q (w 0x14e000810880a3 0x15600083330269 0x25c078803505d9 0x1540b882eb040e) (w 0x40da8627023a 0x15e2e68c4a80ab 0x1e9202cc35f0199 0xd0202dc00101ce))) (q (q (w 0x4188836708d6 0x1a6000834480bb 0x6e2035c00105a5 0x436c406d8002) (w 0x1f600082d080eb 0xb32040c00105a9 0x40d440858002 0x26600086208117)) (q (w 0x189a04dc0010c49 0x415640a18002 0x29e0008348814b 0x1d5a05ac001050d) (w 0x43cd40b78002 0x316000811c8177 0xc02065c0010ded 0x419540cd8002)))) (q (q (q (w 0x34e00087e281a3 0x204206ac001101d 0x440a40d78002 0x376000881681b7) (w 0xcda072c0011031 0x41b240e78002 0x3ee000836081d7 0xe0207fc0011041)) (q (w 0x441541038002 0x31e00080c6820b 0x9ca064c0010191 0x443941078002) (w 0x43e000833c8213 0x3b2074c00101d1 0x407840ed8002 0x44e00088b681e3))) (q (q (w 0x6d208cc0010731 0x4149411b8002 0x47e000821a823b 0x6ca090c00104f9) (w 0x401741278002 0x4a60008278805f 0x73a095c00104b9 0x4077412f8002)) (q (w 0x4c6000814a81df 0xf2070c00101c1 0x41d6403d8002 0x2fe00080be8267) (w 0xbba09ac0010681 0x40d641378002 0x436000810c827b 0x72000c00103bd)))))) (q (q (q (q (q (w 0x16c1af810700ba 0x6c2648b74803b 0x241c2de85bb045e 0x1ed432787ad0a42) (w 0x46c3c0835702be 0x19043d8815f0f6a 0x74011821f0142 0xdc3cf401d80b6)) (q (w 0x32b200ec023003a 0x1c43d8803781fe 0x87c011801d0f4e 0x8fa00ec05b0236) (w 0x125c32281f110ce 0xc7419282b680bb 0x3fe07b88c5120e 0x229c086c6370219))) (q (q (w 0x1c408687a6827f 0x8c3d5800f0f62 0x4d200ec01d00b6 0x2214188896908d6) (w 0x174404e898480b7 0x4c1fa822708d6 0xecc2d4811302f2 0x31c29c803f04b6)) (q (w 0x181c304860b156a 0xf2410f811b0142 0x19542598694813b 0x15343f7873c818f) (w 0x17d4022410d8b76 0x31c08686930d2e 0xb7446c40458166 0x1bec23486550bf6)))) (q (q (q (w 0x19c1fa83f7076a 0x1cdc08981710002 0x15242408051019e 0x1e0405085bb0a9a) (w 0x72c0e2811b003a 0x2d9c120854e80a3 0x1a4c34b85f50caa 0x2cc40e5804500a2)) (q (w 0x121c059878106ae 0x16c2a183c9145e 0x16541814045803a 0x2fc1d983f908fe) (w 0x5e41e784a50c2a 0x17e40f2855316ce 0xb9c712898301e6 0x28bc278809d008a))) (q (q (w 0xd5c2a187810792 0x121c02d801d0166 0x9441e488b900c2 0x16a400188f0808b) (w 0x18dc1968905044e 0x22a428f810f0662 0xf2408d80a1008a 0x163c00f801a8007)) (q (w 0xd5c3c08021120e 0x16744cd8080808b 0x18243068539007e 0x1b4c3ac40518142) (w 0x8d202dc5a3017a 0x1e04030c4c9098e 0xc0228883115a 0x74243811b043e))))) (q (q (q (q (w 0x1d24054409d84a2 0x8bc33986fd05d2 0x220c04e801a8153 0x46c10f8003008a) (w 0x276128801d090e 0x1e4c000c1450001 0xe340e2818904ea 0x17dc33782e1071e)) (q (w 0x31142a0410d82be 0x1bf437c83d30d62 0x16c186413595a2 0xa9418e8c0b05c6) (w 0x71c0e5813480b7 0xe4437d84088283 0x4d42a882530b7e 0xb9c17080f90bf2))) (q (q (w 0x434117805b0282 0xec29084c9098e 0x2cc42a18ba90056 0xef4336405b82be) (w 0xc94024847f0bee 0x16c00b8b5f0632 0xec10f811b1662 0xa5c00040498056)) (q (w 0x71416f88d90f26 0x154c22385568003 0x4d202dc5f503ea 0xe1c4678c0f01ea) (w 0xd54568819907a6 0x2ac06140f586a2 0x167423b82970a72 0xc9459586750f26)))) (q (q (q (w 0x1324263805b01ea 0x87c08d80a10a42 0x16e1aa803b02be 0xc6430b8a4d0101) (w 0x402d801700a6 0x2840628ba90092 0xec2a1821f0236 0x69a000c15f0056)) (q (w 0xa2c03d842b006a 0x46c0b1813318e6 0x445d84ef043e 0x743c08543013a) (w 0x89a000c00304a2 0x5e196803f0226 0x37c28f810f0c6e 0xc000813f008a))) (q (q (w 0x74050811b043e 0x25a000c251090e 0x4040be400381e2 0x46c10f80448093) (w 0x1241b880e300e2 0x400e815f08ae 0x87c08d8036808b 0xd40ea8148806f)) (q (w 0x44c1e58171044e 0x241405f803f0b52 0x34f4453851f021e 0x46c10f80371122) (w 0x7400080450142 0x7663980e68003 0xd6263804f10cd 0xfe483858f1101))))))))) (q (q (q (q (q (q (q (w 0x65a022c21f00a9 0x4022816f006e 0x212400781968003 0x13245af80a8808b) (w 0x131c32582328093 0x8c3ce404f8992 0x16ec08a40238002 0x193c48388c5045e)) (q (w 0x2cac45186ce80a7 0x2544d5405580de 0x20a00ac0150246 0x5404b805b80ee) (w 0x3141a980550efe 0x15c40f5888109e2 0x1a2424388350f02 0x6c264864f006a))) (q (q (w 0x94441c83850046 0xf2441d821f0236 0x5a00ac001105a 0x54419851f021e) (w 0xf2441d864f00a2 0x4050811b043e 0x8bc02e88c4802b 0x5402040178c9e)) (q (w 0xdc41c40158002 0x400a82690037 0x20f40af801a802b 0x3372000c001002a) (w 0xc741a386d7017a 0x563678407054a 0x12aa00dc08d1171 0x12aa011c37100b2)))) (q (q (q (w 0xec44140358202 0xee0238890806f 0x29406980e9012d 0x87c0148001025e) (w 0x6000812b0236 0x8e1b880250045 0x1cc0c08155013d 0x1aa012c123012a)) (q (w 0x2d744404029824e 0x153418a40419aba 0x4ec11b8d5716de 0x2d0c0ed80d111a2) (w 0x256c1c7823b181e 0xeec05983571662 0x25c036832e808f 0x29409280c505ea))) (q (q (w 0xa028c1370c76 0x144418400381d2 0x166030899e80ab 0x227a02ec4870955) (w 0x2ba030c0010316 0xd5c606848f0786 0x54c444406b81fa 0x1ce000889f0002)) (q (w 0x186039848700c1 0x241c2de805310f5 0x1841ab889910ba 0x225a029c001027a) (w 0x22243d480530626 0x12400b40538002 0x24445ce81eb0896 0x193c44c885d06ae))))) (q (q (q (q (w 0x5e000887b00c2 0x400b816f108d 0x4b46c1834a802f 0x2d0c12c839105ce) (w 0x2e74488844b06ae 0x2d7c4c540498c9e 0x217400b8049009e 0x112c1ab822f1132)) (q (w 0x193c0298b9d1222 0x443d800100c2 0x14c01e884680a7 0x1843348017112e) (w 0x15444440178002 0x21ea00bc001002e 0xf6000801700e2 0x14e000829b0f51))) (q (q (w 0x14c0078d3d112d 0x400b803d113a 0x14e0b980b6802f 0xf444e80171062) (w 0xb43d340178002 0xcb45df83c0805b 0x40c05186070b3a 0x136405380e5023e)) (q (w 0x41c00b80630f4a 0x10400b402d805a 0xf61ab8879111a 0x46202ac88d0081) (w 0x1d417881090162 0x44402a834f0126 0xf41348879002e 0xf6016819100c6)))) (q (q (q (w 0x1e943d6819100b1 0xb6016803d002e 0x1e9c01680510f39 0x3b40a3402d807a) (w 0x18c13187b0807b 0xc2016c02d0112 0x1e7a018c02d00c6 0xc4016805582de)) (q (w 0x16c0128096805b 0x3140c48791004b 0xb643c0816d008e 0x54c278802d002e) (w 0x194c14280908063 0xd2c063851b01b2 0x1245ae801501fe 0x241c2c788c50896))) (q (q (w 0x193c11782d90f02 0xd5c01680171662 0x15cc0168021002b 0x20ea010c0170062) (w 0xc6010815300a2 0x2c1a023c0511059 0x27cc0208d5d009a 0x193c402804b0f02)) (q (w 0x11c028800116ba 0x860108031002e 0x840b7815310a1 0xfc1ad82b88063) (w 0x193c05682d90f02 0x54201fc51b0872 0x13c06440478042 0x35741ae804d007e)))))) (q (q (q (q (q (w 0xb643c080410776 0x11c000801700fe 0x5c2b980210062 0x8402888268063) (w 0x23c010c16f0062 0x136406b80c08063 0xb5c00a8878807f 0x401088450062)) (q (w 0x70200ac02110ea 0x26c052807d019e 0x54449882f014e 0x922018c0170042) (w 0x4e41c8806704ea 0xd3c17b80f3005e 0x29431c81d905e6 0xae46ae88788083))) (q (q (w 0x2164020888b015a 0x20140178b7d111a 0xc416b864f108a 0x544178017005a) (w 0x8443a80010042 0x540a9801a802b 0x8400288908043 0x7a002c0150036)) (q (w 0x6e1ab82d90f02 0x2604192808b07b9 0x36450086e50036 0xb643c084290276) (w 0x6e07c8883115a 0x7e06284f10049 0x1e3c0c4801b11b1 0x5c0168015003e)))) (q (q (q (w 0x98c00a816b000a 0x98c02888388037 0x9da00dc0150036 0x2df44ad8b2b0486) (w 0x4ec59880d90312 0x1e3c21483570312 0x213c028801f1072 0x14016888302de)) (q (w 0x1f7c00a886d115a 0x16200dc01b0ad6 0x20bc00b888d10b2 0x21e40b7884500a6) (w 0x6c00a8891000a 0x4840758032800b 0xc6407980ef01aa 0x13cc07b80af037e))) (q (q (w 0x8bc48383430b72 0xd5c01a81070c9e 0x3b400b8191090e 0x56002807110fe) (w 0x13cc07d81290f91 0x20140888027029e 0x37401781070c9e 0x121c43f80150672)) (q (w 0x1400b80710322 0x65a00ac0050416 0x5402a8487023a 0x1c45864015800a) (w 0x5600280150002 0x2ab40798c870209 0x1400b83bb07aa 0x41407582088037))))) (q (q (q (q (w 0x1422010c0ef0a4a 0x96000827f037e 0x1a4012801b114d 0x121c2558021016a) (w 0x5400288830f62 0x2d403480248037 0x6c2b788a70042 0x5c00a87b10956)) (q (w 0x1200ac005090e 0xfa00dc01700d6 0x121c1b880a71292 0x32c2fd4021800a) (w 0x7ac6d186f91aee 0x2df4279851b015a 0x2154134802f0082 0x193c00d880510fe))) (q (q (w 0x1403884870042 0x140388151002e 0x34f4002401b802a 0xb9c50789068043) (w 0x9645381bf091e 0x123c173854d120d 0x78a013c35701fa 0x84012402d890e)) (q (w 0x6c01680fd06ae 0x63200ac005002a 0x3540428075024e 0xa2010c0930006) (w 0x53c0e8818d08da 0x24c0108003016a 0xe40014021814a 0x1b406d8085031a)))) (q (q (q (w 0x84197812900d2 0x6c00a8839014a 0xd7a00ac01b02d6 0x96c00c401b918a) (w 0x2b5433b84c50a26 0xbfc328801b09ba 0x193c0b7879f06ae 0x1e943ce835f0ade)) (q (w 0x1400b87ab0f5a 0x182c303829b001e 0x2dc3c080990c86 0x23200dc01502e6) (w 0x2dc24381e70172 0x1d02010c00102e6 0x2640028911117e 0x20b401383c4804b))) (q (q (w 0x10f42894027800a 0x9c00b825b0032 0x181c31f802509ba 0x2dc04c86430c16) (w 0x54010801b02e6 0x34f44134017800a 0x6c0b78017008a 0x142438173016e)) (q (w 0x2444e4005802a 0x1a004c0050002 0x54c45e4007800a 0x1401b802302be) (w 0x22ec0668890802b 0x17400280151172 0x45a00ac0151172 0x12a4098803d00f2))))))) (q (q (q (q (w 0x1c0af803b002f 0x18c448401b800a 0x1e4a00dc01b0f62 0x101c00f81930312) (w 0xec1dd8d5d17da 0xac5f3803702be 0x146c3c0856d041a 0x1400d80150012)) (q (w 0x15c2ae83888037 0x4c10c84c50b9a 0x365400e80870032 0x5427786330b66) (w 0x1400d88bb1122 0x4c00580368027 0x2600280090ada 0x3cc27b827101c1))) (q (q (w 0x1ec445d8013155a 0x20e200ac0050012 0x2400980151a7a 0x2941be81948013) (w 0x14444a40138c6a 0xdc0af86b70016 0x400280090a86 0xc05a80848017)) (q (w 0x2c08588ba8007 0xa00ac0050012 0x4c00a800d024e 0x14004800b1176) (w 0x8dc18a88d08013 0x1943c9806f1732 0x24cc06280970086 0x228444a80091156)))) (q (q (q (w 0x60008005006e 0x1444a8017000d 0xc05d832c800f 0x4006812701e2) (w 0x22ac44a8637000e 0xda000c0050012 0x57c002800100be 0x2400888a68003)) (q (w 0x600280011176 0x55c00287b50536 0x2252001c0010132 0x3c45589211a7a) (w 0x2640ab80050132 0x1c0ab883c800f 0x400180050132 0xc02980008007))) (q (w 0x40b788528003 0x57c0b54003800a 0x214a001c0010006 0x4001809902ae) (w 0x16f000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h20 h28 h36 h41 h44 h58 h59 h64 h78 h79 h92 h100 h106 h112 h120 h128 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2722927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4027 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1038,(R u37 Z1879 37),(R u121 Z2932 121)⟩,⟨⟨(R Z191 u100 100),(R Z4119 u106 106),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1216,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R Z3207 u128 128)⟩,⟨Z532,(R u21 Z1452 21),(R u79 Z2426 79),Z3545⟩,⟨(R (R u79 Z772 79) u80 80),(R u79 Z1599 79),Z2682,Z3904⟩⟩,⟨⟨⟨Z35,Z4047,Z35,Z35⟩,(R u85 Z1068 85),(R u37 Z1908 37),(R u121 Z2976 121)⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,(R u57 Z1242 57),Z2220,(R Z3262 u128 128)⟩,⟨(R u79 Z555 79),Z1511,Z2541,Z3645⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R Z1658 u80 80) u92 92) u128 128),Z2771,Z3926⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4066,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u37 Z1960 37),(R Z3099 u128 128)⟩,⟨(R (R Z429 u41 41) u137 137),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3415⟩,⟨Z606,Z1541,Z2593,Z3749⟩,⟨Z932,Z1729,(R Z2827 u56 56),Z3986⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),Z2009,(R u121 Z3143 121)⟩,⟨(R Z481 u14 14),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2399,Z3489⟩,⟨(R u78 Z704 78),(R Z1577 u15 15),Z2642,Z3820⟩,⟨Z982,Z1808,(R u120 Z2892 120),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4032 u20 20),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1044 21),(R u101 Z1889 101),(R u121 Z2936 121)⟩,⟨⟨(R u78 Z288 78),Z4125,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1220,Z2188,Z3211⟩,⟨(R u79 Z539 79),(R u21 Z1462 21),(R u112 Z2466 112),Z3560⟩,⟨Z794,Z1614,(R u120 Z2691 120),Z3910⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4051,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,(R u37 Z1914 37),(R u121 Z3026 121)⟩,⟨⟨Z373,Z4152,Z373,Z373⟩,(R u57 Z1254 57),(R u112 Z2256 112),Z3319⟩,⟨Z562,(R Z1521 u14 14),Z2551,Z3665⟩,⟨(R Z904 u20 20),(R u37 (R u1 Z1678 1) 37),(R u120 Z2791 120),Z3932⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4072,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1112 85),(R u37 Z1971 37),(R (R Z3103 u92 92) u128 128)⟩,⟨(R u65 Z443 65),Z1331,Z2346,Z3424⟩,⟨(R (R Z616 u80 80) u92 92),(R u78 Z1545 78),Z2607,Z3755⟩,⟨Z955,Z1757,(R u120 Z2838 120),Z3990⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4093,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u85 Z1167 85),(R (R Z2035 u48 48) u56 56),Z3158⟩,⟨(R u78 Z491 78),Z1381,(R u112 Z2411 112),Z3498⟩,⟨(R (R u78 Z718 78) u80 80),Z1584,Z2646,Z3824⟩,⟨Z988,(R Z1813 u100 100),(R (R u120 Z2906 120) u128 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4036,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1057 21),(R u101 Z1894 101),(R u121 Z2940 121)⟩,⟨⟨(R Z296 u69 69),Z4130,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1224 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z544 79),(R u85 Z1482 85),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3608⟩,⟨Z830,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z3916⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4057,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),(R u101 Z1936 101),(R u121 Z3036 121)⟩,⟨⟨(R Z403 u80 80),Z4158,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u121 Z1271 121),Z2276,Z3325⟩,⟨Z570,Z1530,(R (R Z2565 u58 58) u178 178),Z3689⟩,⟨Z922,(R u101 (R u65 Z1704 65) 101),(R u120 Z2795 120),Z3937⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4077,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R u101 Z1986 101),(R u57 Z3111 57)⟩,⟨Z462,(R Z1337 u92 92),(R u112 (R u78 Z2359 78) 112),Z3430⟩,⟨(R u79 (R u78 Z645 78) 79),Z1554,(R (R Z2616 u59 59) u179 179),Z3769⟩,⟨Z967,(R u36 Z1770 36),(R u120 Z2842 120),(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4099,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u85 Z1171 85),(R u120 (R u112 Z2051 112) 120),Z3178⟩,⟨(R u78 Z502 78),(R Z1388 u92 92),(R u112 (R u79 Z2415 79) 112),Z3505⟩,⟨(R (R u78 Z723 78) u80 80),Z1588,(R u36 Z2655 36),Z3868⟩,⟨Z1022,(R (R (R u36 Z1839 36) u44 44) u164 164),(R (R u120 Z2910 120) u128 128),(R Z4017 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4042,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z335 79),Z4142,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u120 Z1228 120),Z2214,(R Z3258 u128 128)⟩,⟨Z548,Z1500,Z2488,Z3613⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1654 u92 92) u128 128),(R u101 (R u85 Z2745 85) 101),(R Z3922 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4062,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1104 85),(R u101 Z1941 101),(R u121 Z3040 121)⟩,⟨⟨(R u1 Z408 1),Z4165,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1294,(R u37 Z2290 37),Z3351⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1537,Z2589,Z3742⟩,⟨Z926,(R u36 Z1725 36),Z2806,(R Z3982 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4083,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),(R u101 Z1996 101),Z3129⟩,⟨Z474,Z1341,(R u112 (R u78 Z2371 78) 112),Z3471⟩,⟨(R u79 Z657 79),Z1562,Z2626,Z3810⟩,⟨Z971,(R u36 Z1775 36),Z2852,Z4002⟩⟩,⟨⟨⟨Z181,(R Z4114 u106 106),Z181,Z181⟩,Z1196,(R u121 Z2102 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z520,(R Z1392 u92 92),Z2420,Z3521⟩,⟨(R u79 Z766 79),(R u79 Z1595 79),Z2675,Z3899⟩,⟨Z1031,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u57 Z2927 57),(R Z4021 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4028 u20 20),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1039 u92 92),(R u37 Z1880 37),(R u121 Z2933 121)⟩,⟨⟨(R u78 Z284 78),(R Z4121 u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u120 Z1217 120),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),(R Z3208 u128 128)⟩,⟨(R Z533 u15 15),(R u21 Z1456 21),(R u79 Z2427 79),Z3546⟩,⟨(R (R u79 Z773 79) u80 80),Z1601,(R u120 Z2684 120),Z3905⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4048,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1069 85),(R u37 Z1910 37),(R u121 Z2977 121)⟩,⟨⟨Z370,Z4148,Z370,Z370⟩,(R u57 Z1245 57),Z2221,Z3263⟩,⟨(R u79 Z556 79),Z1513,Z2545,Z3651⟩,⟨Z883,Z1659,(R Z2776 u56 56),Z3927⟩⟩,⟨⟨⟨Z88,(R Z4068 u106 106),Z88,Z88⟩,(R u85 Z1109 85),(R u37 Z1961 37),(R (R Z3100 u92 92) u128 128)⟩,⟨(R u65 Z434 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3417⟩,⟨(R (R Z612 u80 80) u92 92),(R u78 Z1542 78),Z2594,Z3752⟩,⟨Z934,Z1730,(R Z2829 u56 56),Z3987⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),Z2011,(R u121 Z3144 121)⟩,⟨(R Z484 u14 14),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2404 u15 15) u48 48),Z3491⟩,⟨(R u78 Z707 78),Z1580,Z2643,Z3821⟩,⟨Z983,Z1809,(R u120 Z2895 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4033 u20 20),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1890 101),(R u121 Z2937 121)⟩,⟨⟨(R u78 Z290 78),Z4126,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u120 Z1221 120),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3225⟩,⟨Z541,(R u21 Z1464 21),(R u112 Z2472 112),Z3561⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),Z1620,Z2700,Z3911⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4052,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R u121 Z3027 121)⟩,⟨⟨(R Z377 u136 136),Z4153,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1256,Z2259,Z3321⟩,⟨Z565,(R Z1525 u14 14),Z2560,Z3666⟩,⟨(R Z906 u20 20),(R u101 (R u65 Z1692 65) 101),(R u120 Z2792 120),Z3933⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4073,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1128,(R u37 Z1972 37),(R (R Z3104 u92 92) u128 128)⟩,⟨(R u65 Z447 65),Z1334,(R (R Z2351 u14 14) u48 48),Z3425⟩,⟨(R (R Z617 u80 80) u92 92),(R u78 Z1546 78),Z2610,Z3756⟩,⟨Z956,(R (R Z1760 u100 100) u106 106),(R u120 Z2839 120),Z3991⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4094,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1168 85),(R u120 (R u112 Z2045 112) 120),Z3166⟩,⟨(R u78 Z496 78),Z1384,(R u112 (R u79 Z2412 79) 112),Z3500⟩,⟨(R (R u78 Z719 78) u80 80),(R u79 Z1585 79),Z2647,Z3825⟩,⟨Z1016,(R Z1814 u100 100),(R (R u120 Z2907 120) u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4037,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4131,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1225,Z2201,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z545 79),(R u85 Z1487 85),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3609⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),Z3917⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u121 Z3037 121)⟩,⟨⟨(R Z404 u80 80),Z4159,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1274 121),(R u37 Z2278 37),Z3326⟩,⟨Z576,(R u78 Z1532 78),(R (R Z2567 u58 58) u178 178),Z3690⟩,⟨Z923,Z1712,Z2796,Z3938⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4078,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1133 21),(R u101 Z1987 101),(R u57 Z3112 57)⟩,⟨Z463,(R Z1338 u92 92),(R u78 Z2365 78),Z3441⟩,⟨(R u79 (R u78 Z647 78) 79),Z1557,(R (R Z2618 u59 59) u179 179),Z3773⟩,⟨Z968,(R u36 Z1771 36),Z2849,Z3997⟩⟩,⟨⟨⟨Z173,Z4100,Z173,Z173⟩,Z1180,(R u112 Z2052 112),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z512,(R Z1389 u92 92),(R u112 Z2416 112),Z3506⟩,⟨(R u79 Z761 79),(R u79 Z1589 79),(R u36 Z2661 36),Z3871⟩,⟨Z1025,(R (R (R u36 Z1840 36) u44 44) u164 164),(R (R u120 Z2911 120) u128 128),(R Z4018 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),Z1905,(R u121 Z2945 121)⟩,⟨⟨(R u79 Z344 79),Z4143,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1229,Z2217,(R Z3259 u128 128)⟩,⟨(R u79 Z550 79),Z1501,(R u57 Z2490 57),Z3639⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z1655 u80 80) u92 92) u128 128),(R u101 (R u85 Z2746 85) 101),Z3923⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4063,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1105 85),Z1957,(R u121 Z3041 121)⟩,⟨⟨(R u1 Z414 1),Z4166,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1296,(R u37 Z2291 37),Z3385⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1538 78),Z2590,Z3745⟩,⟨Z927,(R u36 Z1726 36),Z2823,Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),(R u101 Z1997 101),(R u121 Z3132 121)⟩,⟨Z475,Z1353,(R u78 Z2375 78),Z3473⟩,⟨(R u79 Z660 79),Z1566,Z2630,Z3813⟩,⟨Z972,Z1782,Z2858,Z4003⟩⟩,⟨⟨⟨Z184,(R Z4116 u106 106),Z184,Z184⟩,(R (R Z1205 u20 20) u56 56),(R u121 Z2106 121),Z3204⟩,⟨Z521,Z1393,(R u79 Z2421 79),Z3522⟩,⟨(R u79 Z767 79),(R u79 Z1596 79),Z2677,(R Z3900 u20 20)⟩,⟨Z1034,(R u37 Z1873 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),(R (R Z4023 u20 20) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4029 u20 20),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1040 u92 92),(R u37 Z1885 37),(R u121 Z2934 121)⟩,⟨⟨Z285,(R Z4122 u106 106),Z285,Z285⟩,(R u120 Z1218 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3209⟩,⟨(R Z534 u15 15),(R u21 Z1458 21),(R u79 Z2428 79),Z3555⟩,⟨(R (R u79 Z774 79) u80 80),Z1606,(R u120 Z2686 120),(R Z3907 u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4049,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1073 85),(R u37 Z1911 37),(R u121 Z2979 121)⟩,⟨⟨Z371,Z4149,Z371,Z371⟩,(R u57 Z1248 57),Z2222,Z3317⟩,⟨(R u79 Z557 79),Z1515,Z2547,Z3661⟩,⟨Z901,(R u37 (R u1 Z1666 1) 37),(R Z2777 u56 56),(R Z3929 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4069,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1110 85),(R u37 Z1969 37),(R (R Z3101 u92 92) u128 128)⟩,⟨(R u65 Z437 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2329,Z3418⟩,⟨(R Z613 u80 80),(R u78 Z1543 78),Z2604,Z3753⟩,⟨Z936,Z1732,(R Z2830 u56 56),Z3988⟩⟩,⟨⟨⟨Z139,Z4091,Z139,Z139⟩,(R u85 Z1159 85),(R u36 Z2018 36),(R u121 Z3150 121)⟩,⟨(R u78 Z486 78),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2406 u15 15) u48 48),Z3495⟩,⟨(R u78 Z714 78),(R u79 Z1582 79),Z2644,Z3822⟩,⟨Z984,Z1810,(R u120 Z2897 120),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4034,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1050 21),(R u101 Z1891 101),(R u121 Z2938 121)⟩,⟨⟨(R u78 Z291 78),Z4127,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1222,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3227⟩,⟨Z542,(R Z1470 u157 157),(R (R u112 Z2482 112) u128 128),Z3598⟩,⟨(R (R (R Z800 u14 14) u15 15) u48 48),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z3913⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4054 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R u101 Z1933 101),(R u121 Z3028 121)⟩,⟨⟨(R Z400 u80 80),Z4156,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1265 121),(R u112 Z2268 112),Z3322⟩,⟨Z566,Z1527,(R (R Z2562 u58 58) u178 178),Z3668⟩,⟨Z920,(R u101 (R u65 Z1698 65) 101),(R u120 Z2793 120),Z3934⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4074,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R Z1983 u167 167),Z3105⟩,⟨Z455,(R Z1335 u92 92),(R (R Z2353 u14 14) u48 48),Z3427⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1548,Z2613,Z3757⟩,⟨(R Z957 u20 20),(R (R Z1762 u100 100) u106 106),(R u120 Z2840 120),Z3992⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4097,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1169 85),(R u112 Z2046 112),Z3167⟩,⟨(R u78 Z497 78),Z1385,(R u112 Z2413 112),Z3501⟩,⟨(R (R u78 Z720 78) u80 80),Z1586,Z2649,Z3854⟩,⟨Z1018,(R u36 Z1821 36),(R u120 Z2908 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4039 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z331 79),Z4132,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1226 120),Z2204,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z546,(R u85 Z1488 85),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3610⟩,⟨(R u21 (R u1 Z842 1) 21),Z1634,(R u101 (R u85 Z2736 85) 101),Z3920⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4059,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u121 Z3038 121)⟩,⟨⟨(R Z405 u80 80),Z4160,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1277 121),(R u37 Z2284 37),Z3327⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1533,Z2580,Z3694⟩,⟨Z924,(R u36 Z1723 36),Z2797,Z3939⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4081 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1140 21),(R u101 Z1988 101),(R u57 Z3117 57)⟩,⟨Z469,Z1339,(R u112 Z2369 112),Z3443⟩,⟨(R u79 (R u78 Z648 78) 79),Z1558,(R (R Z2619 u59 59) u179 179),Z3774⟩,⟨Z969,(R u36 Z1773 36),Z2850,Z3998⟩⟩,⟨⟨⟨Z175,Z4101,Z175,Z175⟩,Z1182,(R u120 Z2053 120),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z515,(R Z1390 u92 92),(R u112 (R u79 Z2417 79) 112),Z3517⟩,⟨(R u79 Z762 79),(R u79 Z1591 79),(R (R Z2669 u20 20) u56 56),Z3872⟩,⟨Z1027,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u57 Z2923 57),(R Z4019 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1065 85),(R u37 Z1906 37),(R u121 Z2973 121)⟩,⟨⟨(R u79 Z346 79),Z4145,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1235,Z2218,(R Z3260 u128 128)⟩,⟨(R u79 Z551 79),Z1504,Z2511,Z3641⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1656 u80 80) u128 128),Z2753,Z3924⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4064,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),Z1958,Z3050⟩,⟨⟨(R u1 Z417 1),Z4167,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1305,(R (R Z2299 u41 41) u173 173),Z3412⟩,⟨Z595,Z1539,Z2591,Z3746⟩,⟨Z929,(R u36 Z1727 36),Z2824,Z3984⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),(R u101 Z1999 101),(R u121 Z3137 121)⟩,⟨Z479,Z1355,Z2382,Z3475⟩,⟨(R u78 Z702 78),Z1571,Z2639,Z3816⟩,⟨Z980,Z1785,(R u120 Z2888 120),Z4004⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4117 u106 106),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1213,Z2135,(R Z3205 u128 128)⟩,⟨Z522,Z1447,(R u79 Z2424 79),Z3524⟩,⟨(R u79 Z770 79),Z1597,(R u120 Z2678 120),Z3901⟩,⟨(R Z1036 u92 92),(R u37 Z1875 37),(R u121 Z2930 121),(R Z4024 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4031 u20 20),(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1041 u92 92),(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121)⟩,⟨⟨(R u78 Z287 78),(R Z4123 u106 106),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1219,Z2170,(R Z3210 u128 128)⟩,⟨(R Z538 u15 15),(R u21 Z1461 21),(R u112 Z2462 112),Z3557⟩,⟨(R (R u79 Z775 79) u80 80),Z1609,Z2688,Z3908⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4050,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),(R u121 Z2981 121)⟩,⟨⟨Z372,Z4151,Z372,Z372⟩,(R u57 Z1251 57),(R u112 Z2255 112),Z3318⟩,⟨Z558,Z1518,Z2548,Z3663⟩,⟨Z903,(R u37 (R u1 Z1672 1) 37),(R u120 Z2790 120),Z3930⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4071,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1111 85),(R u37 Z1970 37),(R Z3102 u92 92)⟩,⟨(R u65 Z441 65),Z1322,Z2335,Z3420⟩,⟨(R (R Z614 u80 80) u92 92),Z1544,Z2606,Z3754⟩,⟨Z954,Z1737,(R u120 Z2837 120),Z3989⟩⟩,⟨⟨⟨Z141,Z4092,Z141,Z141⟩,(R u85 Z1166 85),(R u36 Z2024 36),Z3155⟩,⟨Z488,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u112 Z2409 112),Z3496⟩,⟨(R u78 Z717 78),Z1583,Z2645,Z3823⟩,⟨Z985,Z1811,(R u120 Z2901 120),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4035,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1052 21),(R u101 Z1892 101),(R u121 Z2939 121)⟩,⟨⟨(R u78 Z293 78),Z4128,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u120 Z1223 120),(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3231⟩,⟨(R u79 Z543 79),(R u85 Z1475 85),(R u112 (R Z2483 u80 80) 112),Z3602⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z3915⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R u121 Z3029 121)⟩,⟨⟨(R Z401 u80 80),Z4157,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1268 121),(R (R Z2273 u100 100) u106 106),Z3323⟩,⟨Z567,(R u78 Z1529 78),(R (R Z2563 u58 58) u178 178),Z3670⟩,⟨Z921,(R u101 (R u65 Z1703 65) 101),(R u120 Z2794 120),Z3935⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4076,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u101 Z1985 101),(R u57 Z3106 57)⟩,⟨Z459,(R Z1336 u92 92),(R u112 Z2358 112),Z3428⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1553,(R (R Z2615 u59 59) u179 179),Z3767⟩,⟨(R Z959 u20 20),Z1765,(R u120 Z2841 120),(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4098,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1170 85),(R u120 Z2047 120),Z3168⟩,⟨Z499,Z1387,(R u112 Z2414 112),Z3503⟩,⟨(R (R u78 Z721 78) u80 80),(R u79 Z1587 79),(R u36 Z2650 36),Z3866⟩,⟨Z1021,(R u36 Z1822 36),(R (R u120 Z2909 120) u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z334 79),Z4141,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u120 Z1227 120),Z2207,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z547,Z1496,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3612⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1653 u80 80) u92 92),(R u101 (R u85 Z2742 85) 101),Z3921⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4060,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),(R u101 Z1940 101),(R u121 Z3039 121)⟩,⟨⟨Z406,Z4161,Z406,Z406⟩,Z1288,(R u37 Z2285 37),Z3328⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1536 78),Z2588,Z3696⟩,⟨Z925,(R u36 Z1724 36),Z2804,(R Z3981 u20 20)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4082 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1141 21),(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨Z473,(R Z1340 u92 92),(R u112 (R u78 Z2370 78) 112),Z3449⟩,⟨(R u78 Z654 78),Z1560,(R (R Z2620 u59 59) u179 179),Z3794⟩,⟨Z970,(R u36 Z1774 36),Z2851,Z4001⟩⟩,⟨⟨⟨Z179,Z4102,Z179,Z179⟩,Z1190,(R u120 (R u112 Z2057 112) 120),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z516,(R Z1391 u92 92),(R u112 (R u79 Z2418 79) 112),Z3519⟩,⟨(R u79 Z765 79),Z1592,(R u120 Z2674 120),Z3895⟩,⟨Z1028,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u57 Z2925 57),(R Z4020 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),(R u37 Z1907 37),(R u121 Z2974 121)⟩,⟨⟨(R Z349 u69 69),Z4146,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1239 57),Z2219,(R Z3261 u128 128)⟩,⟨Z554,Z1507,(R u121 Z2516 121),Z3644⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R Z1657 u80 80) u92 92) u128 128),Z2770,Z3925⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4065,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R u37 Z1959 37),Z3052⟩,⟨(R u1 Z420 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3413⟩,⟨Z600,(R u78 Z1540 78),Z2592,Z3747⟩,⟨Z930,(R u36 Z1728 36),Z2825,Z3985⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u151 151),(R u101 Z2000 101),(R u121 Z3138 121)⟩,⟨(R Z480 u14 14),Z1358,Z2394,Z3488⟩,⟨(R u78 Z703 78),(R Z1574 u15 15),Z2641,Z3817⟩,⟨Z981,Z1791,(R u120 Z2889 120),Z4006⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4118 u106 106),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u120 Z1215 120),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),(R Z3206 u128 128)⟩,⟨Z528,(R u21 Z1449 21),Z2425,Z3525⟩,⟨(R (R u79 Z771 79) u80 80),(R u79 Z1598 79),(R u120 Z2680 120),Z3902⟩,⟨(R Z1037 u92 92),(R u37 Z1878 37),(R u121 Z2931 121),(R Z4026 u20 20)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
