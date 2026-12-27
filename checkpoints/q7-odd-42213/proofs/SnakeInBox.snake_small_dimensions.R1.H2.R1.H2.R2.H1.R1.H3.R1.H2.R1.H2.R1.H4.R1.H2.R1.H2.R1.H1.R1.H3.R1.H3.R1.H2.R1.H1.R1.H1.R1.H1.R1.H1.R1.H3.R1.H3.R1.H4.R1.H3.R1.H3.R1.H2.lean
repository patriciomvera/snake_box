import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
private def s2596745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653010145376) (lf 57349) (lf 57349)) (lf 101716973740197) (lf 14832853147) (lf 3383707)) (node (lf 1946329107) (lf 139101174472861) (lf 193520556818524) (lf 3539273)) (node (lf 29140078370853) (lf 954875284410613892) (lf 1135037413930401964) (lf 3441021)) (node (lf 4094009381) (lf 100949364644900102929432590) (lf 16980598971) (lf 105564391079976))) (node (node (lf 4630585349) (lf 12953526453) (lf 68725718556749) (lf 3522847)) (node (lf 117108525670533) (lf 8523358271) (lf 129757943185572) (lf 3424599)) (node (lf 2751782919) (lf 7047012421) (lf 7449944145) (lf 116557896908816)) (node (lf 7449468967) (lf 663569) (lf 141304224653501) (lf 123157382692916))) (node (node (lf 11208302727) (lf 12550824091) (lf 139103053652125) (lf 3309867)) (node (lf 119859250954395) (lf 175926223028272) (lf 9076870068535266394310) (lf 3539297)) (node (lf 10920688686960707141640) (lf 1679555) (lf 679987) (lf 123155772080156)) (node (lf 35737416605737) (lf 8043744303020015894674) (lf 140204578824383) (lf 14227767363))) (node (node (lf 1171471) (lf 68723570810909) (lf 69825364418639) (lf 3277117)) (node (lf 157236471513114) (lf 1597507) (lf 893035) (lf 3441009)) (node (lf 483373) (lf 15906513101) (lf 17114783975) (lf 14228414548)) (node (lf 434227) (lf 188022327492678) (lf 141304224555201) (lf 123159530176596)))) (node (node (node (node (lf 1106053) (lf 139653412798566) (lf 1106053) (lf 1106053)) (lf 101716973625493) (lf 9224371956933029675162) (lf 3375385)) (node (lf 1946329093) (lf 139100905906333) (lf 15101321425) (lf 3293515)) (node (lf 99517413531813) (lf 5302181895) (lf 7449927727) (lf 3383707)) (node (lf 12685025453) (lf 16040714439) (lf 2072701) (lf 117659019165736))) (node (node (lf 11074084997) (lf 1531963) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 10134634630) (lf 516143) (lf 1892455) (lf 3178845)) (node (lf 6912598055) (lf 5436383241) (lf 7315529777) (lf 15771762704)) (node (lf 11879702671) (lf 123159329751244) (lf 1139548160517701820) (lf 138550545711156))) (node (node (lf 2751537159) (lf 35738222026781) (lf 53332690034775) (lf 3391797)) (node (lf 51129237069845) (lf 106115691389105) (lf 9076870068535266164902) (lf 3342691)) (node (lf 10920940892388331913224) (lf 1794255) (lf 2023635) (lf 138548935098396)) (node (lf 4362477609) (lf 1531274456545771540) (lf 9445881521099733975230) (lf 15033172035))) (node (node (lf 7674566190327676371080) (lf 95509714816837451367415836) (lf 140202833862875) (lf 3440961)) (node (lf 123708011454621) (lf 811075) (lf 1941739) (lf 3539313)) (node (lf 1417379) (lf 15906611405) (lf 17248886969) (lf 15033720928)) (node (lf 417811) (lf 14967038151) (lf 3227907) (lf 138552693194836)))) (node (node (node (node (lf 1204359) (lf 17047576702) (lf 1204359) (lf 1204359)) (lf 846776247694688404) (lf 53332555816989) (lf 3490073)) (node (lf 5704425477) (lf 4362592315) (lf 9445746397716005126304) (lf 3375445)) (node (lf 11342749829) (lf 56630687948871) (lf 140203773452495) (lf 3506559)) (node (lf 15906218149) (lf 6510223439) (lf 1711436586065690684) (lf 15771959336))) (node (node (lf 11074183301) (lf 8254890043) (lf 139103053766813) (lf 3424553)) (node (lf 2293768) (lf 140200686117039) (lf 13208364209916567371846) (lf 3342685)) (node (lf 127005338443943) (lf 1477237857080344584) (lf 1657385143260282928) (lf 10940022812)) (node (lf 16040452263) (lf 5704933395) (lf 1720444884832075870) (lf 116561118134336))) (node (node (lf 73733) (lf 35738221977645) (lf 69825498701911) (lf 3522869)) (node (lf 8117288054694580748428) (lf 141300197728433) (lf 7047274537) (lf 3457383)) (node (lf 6789194545579406164104) (lf 1053962173398220994) (lf 2056371) (lf 12080021539)) (node (lf 106114751783081) (lf 14295916741) (lf 17249067261) (lf 876611))) (node (node (lf 1812111379) (lf 103916399665309) (lf 140202699612375) (lf 3227973)) (node (lf 319523) (lf 1859779) (lf 1941613) (lf 3539315)) (node (lf 1532079) (lf 5436465223) (lf 2056315) (lf 1925155)) (node (lf 837768498751226002) (lf 1843415) (lf 3318163) (lf 14362173526)))) (node (node (node (lf 1597587) (lf 20804157478) (lf 53332555767837) (lf 3522845)) (node (lf 83418980840616371454885892) (lf 532543) (lf 15906660517) (lf 3490133)) (node (lf 6641602578041397330052) (lf 127008023044231) (lf 1076488969238724782) (lf 98965710602256)) (node (lf 3288719399) (lf 663629) (lf 141304224768237) (lf 12080144436))) (node (node (lf 1006706695) (lf 16845873339) (lf 123709890863261) (lf 3162411)) (node (lf 102814874558611) (lf 1581121) (lf 13208364209366475784230) (lf 3440993)) (node (lf 1035923583015338118) (lf 745549) (lf 1007699) (lf 10469531676)) (node (lf 1450033) (lf 14698586323) (lf 14093884496544365527102) (lf 12885778496))) (node (node (lf 92918464454791) (lf 68723839311917) (lf 8523620447) (lf 3473719)) (node (lf 8117414157133615890572) (lf 9445602264933595545760) (lf 15638257833) (lf 3342701)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 1126035161941164210) (lf 548899)) (node (lf 106114751766673) (lf 1761367) (lf 17249067201) (lf 16913031292))) (node (node (lf 12013756563) (lf 106115557138589) (lf 1843297) (lf 3408201)) (node (lf 1368227) (lf 11953868503918561476612) (lf 16980484301) (lf 3219847)) (node (lf 1417261) (lf 7449731143) (lf 8523833435) (lf 16912769148)) (node (lf 1387141674136125460) (lf 6376104027) (lf 3449251) (lf 126458870415456))))) (node (node (node (node (node (lf 155655) (lf 15435915366) (lf 155655) (lf 155655)) (lf 103915996995749) (lf 14967070875) (lf 3326223)) (node (lf 3556941843) (lf 103915996946589) (lf 1585320401457348688) (lf 3162443)) (node (lf 29139809902597) (lf 1630279) (lf 1957999) (lf 3473789)) (node (lf 7315234853) (lf 14027448519) (lf 17114816731) (lf 11274838056))) (node (node (lf 2483200005) (lf 12416622761) (lf 68725718556701) (lf 3178789)) (node (lf 117110136348821) (lf 516155) (lf 127558517031076) (lf 3473751)) (node (lf 6912548903) (lf 4765294601) (lf 7449944113) (lf 117657408552976)) (node (lf 7449600047) (lf 6510223377) (lf 1153060609606910172) (lf 126455917625396))) (node (node (lf 13355786375) (lf 16845856923) (lf 8265136760400524181660) (lf 3326251)) (node (lf 981886983818403986) (lf 175926223011888) (lf 9076870068535266394278) (lf 3195235)) (node (lf 10920940892388331929636) (lf 1794253) (lf 1666398938913718322) (lf 126454307012636)) (node (lf 3288703017) (lf 1744981) (lf 140203773386943) (lf 14228676692))) (node (node (lf 9961593105863934074886) (lf 68723570745373) (lf 6376054863) (lf 3350935)) (node (lf 157236471513102) (lf 565315) (lf 909419) (lf 3457393)) (node (lf 876591) (lf 14832738501) (lf 17114783959) (lf 14362001443)) (node (lf 3959857203) (lf 188022797295686) (lf 17248821441) (lf 126458065109076)))) (node (node (node (node (lf 1204357) (lf 16912449643) (lf 1204357) (lf 1204357)) (lf 846777897163571364) (lf 1810525) (lf 3408153)) (node (lf 3557007381) (lf 7084401006900703232156) (lf 17248821469) (lf 3342667)) (node (lf 11611218085) (lf 6912925767) (lf 8523735119) (lf 3408255)) (node (lf 15906250925) (lf 16040845519) (lf 68727732019261) (lf 123156577386536))) (node (node (lf 13221568645) (lf 4228358203) (lf 139103322218715) (lf 3227943)) (node (lf 18790645768) (lf 8523341871) (lf 57731273482279) (lf 3244381)) (node (lf 6912532487) (lf 7046995977) (lf 1657385143260479568) (lf 138548129792016)) (node (lf 16040468655) (lf 1728595) (lf 1153060608667254972) (lf 139650057355316))) (node (node (lf 73735) (lf 68723839311931) (lf 69825498701915) (lf 3424565)) (node (lf 10478164998020038606868) (lf 141300197744817) (lf 9076870067985174806694) (lf 3359079)) (node (lf 101716168335525) (lf 1925327) (lf 2023603) (lf 139648446742556)) (node (lf 3288670225) (lf 1531270608053633044) (lf 9445881521099197104318) (lf 15033983072))) (node (node (lf 7674638247921714299016) (lf 106115557187765) (lf 123710025162959) (lf 3506497)) (node (lf 123708011454609) (lf 1614019) (lf 1958123) (lf 3359091)) (node (lf 1532077) (lf 14832738445) (lf 2105529) (lf 15435874339)) (node (lf 12550840499) (lf 14430036119) (lf 3252619) (lf 139652204838996)))) (node (node (node (node (lf 1335431) (lf 139654889193596) (lf 1335431) (lf 1335431)) (lf 846777897163456660) (lf 68725718605909) (lf 3522841)) (node (lf 5704687637) (lf 4362592315) (lf 1859683) (lf 3391829)) (node (lf 12148121765) (lf 56630687883271) (lf 140203773452463) (lf 3539327)) (node (lf 15906349229) (lf 663631) (lf 1711436586065559612) (lf 138549740404776))) (node (node (lf 13221666949) (lf 12819341499) (lf 139103322218709) (lf 3457321)) (node (lf 18790645768) (lf 105565935583406) (lf 13208364209916567371814) (lf 3318163)) (node (lf 127004935774343) (lf 1477237857751449608) (lf 1657385142991847472) (lf 92369446043676)) (node (lf 16040583343) (lf 6107619411) (lf 1720444884832075838) (lf 117660629778496))) (node (node (lf 2751602697) (lf 35738221977629) (lf 6510338135) (lf 3359031)) (node (lf 8117414157133615939732) (lf 141300197630113) (lf 7047274537) (lf 3506535)) (node (lf 8560118009301034123428) (lf 1679437) (lf 1859795) (lf 12080930868)) (node (lf 106114751783057) (lf 14832804037) (lf 141304359002337) (lf 1925187))) (node (node (lf 10109185075051814354963) (lf 139100906021045) (lf 140202699579599) (lf 3342661)) (node (lf 417827) (lf 1613893) (lf 8389501005) (lf 3252619)) (node (lf 1925295) (lf 6376005711) (lf 8523849851) (lf 1335403)) (node (lf 1482805) (lf 1843413) (lf 3326211) (lf 15772336214)))) (node (node (node (lf 873787397950718084) (lf 20804255782) (lf 68725987057741) (lf 3359007)) (node (lf 99516339626131) (lf 8523358271) (lf 15906709669) (lf 3539285)) (node (lf 1368103) (lf 963883583311200390) (lf 1144045712696787118) (lf 105562780467216)) (node (lf 4228259887) (lf 6510223437) (lf 141304224768189) (lf 13087703092))) (node (node (lf 2617319431) (lf 12819325107) (lf 139103322218653) (lf 3195179)) (node (lf 120407060603027) (lf 1441187619047702576) (lf 128108608413863) (lf 3473761)) (node (lf 1384489) (lf 745551) (lf 1007667) (lf 13087506460)) (node (lf 35737416622121) (lf 14295916691) (lf 141304358985967) (lf 15772155968))) (node (node (lf 79174032212100) (lf 68723839311901) (lf 69825364451415) (lf 3506487)) (node (lf 6375858203) (lf 9445602264933595480224) (lf 15638257833) (lf 3285391)) (node (lf 8560118009301034107016) (lf 7315628109) (lf 2089207) (lf 1335363)) (node (lf 106114751733905) (lf 52232641470535) (lf 141304358772929) (lf 17046683715))) (node (node (lf 14161240211) (lf 139101174472885) (lf 53332690051153) (lf 3424585)) (node (lf 1466531) (lf 14295867589) (lf 16980484269) (lf 3375485)) (node (lf 3288703013) (lf 5302181903) (lf 8523833403) (lf 17046683683)) (node (lf 1387137825643986964) (lf 6376087635) (lf 3482023) (lf 15033262176))))) (node (node (node (node (node (lf 548871) (lf 15772467302) (lf 548871) (lf 548871)) (lf 99517816152213) (lf 14698569883) (lf 3358995)) (node (lf 5704425491) (lf 139100905971885) (lf 193520556818512) (lf 3244363)) (node (lf 10773096719422698307588) (lf 5839118407) (lf 8523735143) (lf 3539325)) (node (lf 7315365933) (lf 16040730831) (lf 17114816699) (lf 13087604776))) (node (node (lf 4630814725) (lf 12953526441) (lf 105180088500219139439820828) (lf 3227941)) (node (lf 117110136283269) (lf 8523341883) (lf 129757540286628) (lf 3490135)) (node (lf 56627600613383) (lf 5436399625) (lf 7449747505) (lf 123154966773776)) (node (lf 11879702695) (lf 123709085573265) (lf 1153060609606910140) (lf 12080472116))) (node (node (lf 13356032135) (lf 1548349) (lf 9298167940976811278492) (lf 3178801)) (node (lf 119859250946194) (lf 106115691421881) (lf 8781695141208057757862) (lf 3228003)) (node (lf 10920940888539839889416) (lf 1925325) (lf 2056439) (lf 10469859356)) (node (lf 4362477613) (lf 51132995510293) (lf 9445881521099734106334) (lf 14362001475))) (node (node (lf 113261375774854) (lf 95507501207548606221221916) (lf 8523604055) (lf 3375425)) (node (lf 106113677893777) (lf 581699) (lf 876643) (lf 3482023)) (node (lf 10994736881380318609442) (lf 15906480325) (lf 16577781975) (lf 14362632278)) (node (lf 3557187603) (lf 1540282755446358086) (lf 1157564759124213952) (lf 14227955796)))) (node (node (node (node (lf 1335429) (lf 16913358972) (lf 1335429) (lf 1335429)) (lf 846777897163571348) (lf 53332555817045) (lf 3424537)) (node (lf 5704491029) (lf 9298023808194401632412) (lf 15101304993) (lf 3359055)) (node (lf 99517145063557) (lf 5839052807) (lf 8523735087) (lf 3441023)) (node (lf 12684992677) (lf 16040714383) (lf 68726792364093) (lf 126455112319016))) (node (node (lf 11074117765) (lf 4094124083) (lf 123709890977949) (lf 3309863)) (node (lf 2293780) (lf 1040447) (lf 57731273252903) (lf 3277149)) (node (lf 88859811084653856798556166) (lf 1477237857751449668) (lf 1657385143260479536) (lf 139647641436176)) (node (lf 12819226791) (lf 5839167571) (lf 2089087) (lf 12885450816))) (node (node (lf 2751537159) (lf 33539064504349) (lf 6510338139) (lf 3473717)) (node (lf 121506840682651) (lf 106115557171377) (lf 1908841) (lf 3408231)) (node (lf 101716705222823) (lf 1794243) (lf 2056419) (lf 11274616867)) (node (lf 4362477585) (lf 1531274456545656852) (lf 9445881518900173848766) (lf 15435874371))) (node (node (lf 7674638256168252850312) (lf 106115557187741) (lf 140202833862871) (lf 3522881)) (node (lf 123158188531868) (lf 1630403) (lf 1925347) (lf 3391859)) (node (lf 1925293) (lf 15906480269) (lf 1908921) (lf 15436374118)) (node (lf 12148170899) (lf 9076798001593970114710) (lf 3260675) (lf 123159664394326)))) (node (node (node (lf 1597575) (lf 170428463464486) (lf 53332555767885) (lf 3326235)) (node (lf 46732801187861) (lf 69823350956091) (lf 13060772241828601151522) (lf 3424597)) (node (lf 11611185285) (lf 98531217821735768159698950) (lf 131407143362735) (lf 10939924496)) (node (lf 15906218125) (lf 6510223439) (lf 14020088513050138345532) (lf 139649252048936))) (node (node (lf 13221798021) (lf 12685107379) (lf 123709890928797) (lf 3506473)) (node (lf 1269787) (lf 139650863194298) (lf 13208337187768711561254) (lf 3375457)) (node (lf 127005338427527) (lf 1477237857751433224) (lf 1657384043480219696) (lf 98966515908636)) (node (lf 16040452239) (lf 5839151123) (lf 1720444884831944766) (lf 123158187999296))) (node (node (lf 139273) (lf 68723839311925) (lf 69825498701903) (lf 3408183)) (node (lf 8117414157133615939724) (lf 7121298999747529801888) (lf 860201) (lf 3539303)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 1859763) (lf 12885426211)) (node (lf 106114751766697) (lf 14295802005) (lf 141304359002305) (lf 1597547))) (node (node (lf 10403094675) (lf 139100906021021) (lf 1008928926708973774) (lf 3342663)) (node (lf 811043) (lf 5704884293) (lf 8389500973) (lf 3449251)) (node (lf 1925307) (lf 7449747535) (lf 8389615707) (lf 1925283)) (node (lf 33538661720085) (lf 15034138836) (lf 3350935) (lf 138552827412566)))) (node (node (node (lf 1409359877) (lf 170428463464486) (lf 53332555702301) (lf 3440927)) (node (lf 117110136283283) (lf 4362592303) (lf 15906414757) (lf 3359063)) (node (lf 3154452519) (lf 1035941177349128326) (lf 7449976913) (lf 9664225296)) (node (lf 7449485359) (lf 794705) (lf 139105067180253) (lf 116560312827956))) (node (node (lf 4764803079) (lf 12819325083) (lf 139103053717709) (lf 3244331)) (node (lf 102265051635858) (lf 175926223028284) (lf 127008828350631) (lf 3490145)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 811091) (lf 116558702215196)) (node (lf 3288719401) (lf 14698602707) (lf 141304358953199) (lf 138551351017536))) (node (node (lf 92368171745412) (lf 33538661785629) (lf 6376087639) (lf 3522871)) (node (lf 157234323734542) (lf 9445602264933327044768) (lf 1908905) (lf 3375473)) (node (lf 385069) (lf 14027432133) (lf 2023655) (lf 1597603)) (node (lf 864788446912544936) (lf 1540282755446358086) (lf 17249050849) (lf 17047249022))) (node (node (lf 7748434236364146507923) (lf 106115557073053) (lf 1585320401457348688) (lf 3457353)) (node (lf 1859747) (lf 13758931077) (lf 15906480301) (lf 3391869)) (node (lf 4094042157) (lf 7449862223) (lf 17114833147) (lf 17046986878)) (node (lf 1387141674136010772) (lf 14967087323) (lf 3514795) (lf 15772418144))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138553901154406) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 103916265447589) (lf 16846119067) (lf 3277077)) (node (lf 46732801122323) (lf 139100905971869) (lf 193520556802128) (lf 3260747)) (node (lf 10773132750418740527108) (lf 6912860231) (lf 7449927759) (lf 3359103)) (node (lf 11879686309) (lf 14966972615) (lf 9372081034554964132026) (lf 116559507521576))) (node (node (lf 10000343173) (lf 105565532881064) (lf 105181121531399715726917660) (lf 3309861)) (node (lf 954862087049461892) (lf 8523341883) (lf 129757942939812) (lf 3539287)) (node (lf 3154436103) (lf 7047012361) (lf 7315726385) (lf 126453501706256)) (node (lf 12819243183) (lf 123709085556881) (lf 1153060609606779068) (lf 15772057652))) (node (node (lf 1122313) (lf 35738222026805) (lf 1826911) (lf 3375413)) (node (lf 1286173) (lf 106115691421873) (lf 9076843046387410583718) (lf 3309923)) (node (lf 10920940892388331929608) (lf 1695939) (lf 2023651) (lf 15771861020)) (node (lf 35737416572945) (lf 1531274456545771588) (lf 9445881521099734106302) (lf 14362894422))) (node (node (lf 26939175854089) (lf 95509714830349899919622172) (lf 8523604047) (lf 3408193)) (node (lf 123705863938193) (lf 680003) (lf 1007723) (lf 3506545)) (node (lf 1433773) (lf 13758931085) (lf 2105577) (lf 15033172003)) (node (lf 483379) (lf 14430134471) (lf 3195139) (lf 15772319828)))) (node (node (node (node (lf 1597573) (lf 17046683755) (lf 1597573) (lf 1597573)) (lf 828761849185206420) (lf 68725987057755) (lf 3473689)) (node (lf 3556941829) (lf 1564735) (lf 17248821409) (lf 3457359)) (node (lf 12148088997) (lf 6912794631) (lf 69826438291503) (lf 3473791)) (node (lf 11611185293) (lf 1712209) (lf 1711436586065690716) (lf 11275165736))) (node (node (lf 13221601413) (lf 4094124059) (lf 139103053766869) (lf 3375401)) (node (lf 18790645768) (lf 140200686117051) (lf 61029808136231) (lf 3293533)) (node (lf 96218610196615) (lf 1477224662940811272) (lf 13577299093589848621104) (lf 10469269532)) (node (lf 11745419407) (lf 6107603027) (lf 69827243532351) (lf 13087801408))) (node (node (lf 2751537157) (lf 68723570860085) (lf 53332690001999) (lf 3506485)) (node (lf 121508719730843) (lf 106115557105825) (lf 860263) (lf 3424615)) (node (lf 101716168319113) (lf 1925339) (lf 2056403) (lf 11275624488)) (node (lf 91880723694654925561987088) (lf 14832804051) (lf 9408965512754617893054) (lf 15436636262))) (node (node (lf 7674638256168252833928) (lf 139101174472891) (lf 140202833862863) (lf 3547567)) (node (lf 303139) (lf 1728707) (lf 2056427) (lf 3506547)) (node (lf 1433763) (lf 1695823) (lf 140753999036600) (lf 876579)) (node (lf 12550824083) (lf 1761493) (lf 3293443) (lf 126458199326806)))) (node (node (node (lf 1335443) (lf 20804255794) (lf 68725987057749) (lf 3440925)) (node (lf 46732801122309) (lf 4362592303) (lf 1892579) (lf 3473749)) (node (lf 12148056197) (lf 127008023109831) (lf 140203773255855) (lf 92368640737296)) (node (lf 1433647) (lf 6510223437) (lf 1711436585126035516) (lf 105565196386356))) (node (node (lf 1105927) (lf 12685107355) (lf 139103322218701) (lf 3522857)) (node (lf 10404369013426366930962) (lf 139650863194286) (lf 13208364209916567142438) (lf 3408225)) (node (lf 783718705347707014) (lf 647245) (lf 1007715) (lf 105563585773596)) (node (lf 8781505959783715618958) (lf 14430150867) (lf 1720444884026638398) (lf 126456722931776))) (node (node (lf 335881) (lf 35738221912093) (lf 6510338127) (lf 3424567)) (node (lf 8117414155484147122316) (lf 9445602264933595545776) (lf 1908967) (lf 3309933)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 1728691) (lf 12886237248)) (node (lf 97318390276241) (lf 990909030104334484) (lf 17249067233) (lf 16912449603))) (node (node (lf 10403111059) (lf 106115557138605) (lf 1144037465621479630) (lf 3375433)) (node (lf 1351843) (lf 5704818693) (lf 13429788191944845393964) (lf 3187075)) (node (lf 1053944579064430754) (lf 6375989319) (lf 8389615675) (lf 16912449571)) (node (lf 1387141674136125476) (lf 1794139) (lf 3416479) (lf 139652339056726)))) (node (node (node (lf 2483101701) (lf 106115288703145) (lf 68725987057693) (lf 3490079)) (node (lf 99516339626117) (lf 69823350956079) (lf 129757943185604) (lf 3408215)) (node (lf 56628003282983) (lf 5436399685) (lf 7449976881) (lf 13087408144)) (node (lf 4228243495) (lf 6510223377) (lf 141304224653533) (lf 117659824472116))) (node (node (lf 4765048839) (lf 16845889723) (lf 139103053717661) (lf 3260715)) (node (lf 119857237680274) (lf 1441187619047702576) (lf 131407143297191) (lf 3514795)) (node (lf 57727112241189) (lf 1695949) (lf 811059) (lf 117658213859356)) (node (lf 4362477615) (lf 14430134419) (lf 141304358887615) (lf 139650862661696))) (node (node (lf 86321394720901) (lf 68723570810925) (lf 8523604059) (lf 3178813)) (node (lf 157236471218190) (lf 9445602263833815416992) (lf 1925227) (lf 3408241)) (node (lf 368675) (lf 14832771277) (lf 2023639) (lf 14227767331)) (node (lf 1466419) (lf 188022797295698) (lf 17249050817) (lf 117661971955796))) (node (node (lf 1220629) (lf 139101174472877) (lf 1585320401457348688) (lf 3490121)) (node (lf 1351717) (lf 14295801989) (lf 139104127393965) (lf 3416479)) (node (lf 7315267629) (lf 7449731087) (lf 16980599003) (lf 98967321215016)) (node (lf 103916265447603) (lf 14832853203) (lf 3547567) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf7240ac2990579 0x113c1ee48178616 0x1bd435c48198622 0x2076240881b8c1a) (w 0x207e0498417015a 0x208604f810d0425 0xab4411c5730b69 0x209e1d683de904b)) (q (w 0x20a62c78539078d 0x20ae15782b102ed 0xf8a416c5390b69 0x20be30486010d3a) (w 0x20ce22988318162 0x7e241ac45307c5 0x20e60f088378126 0x19dc41dc7090d39))) (q (q (w 0x12d429f8218907b 0x17ec2fe86d10cb6 0x48c1f186a30d4a 0x194a41fc30b09a6) (w 0x210e30488418e12 0x21160f080ad042e 0x116441248478126 0x212e37f86fc9093)) (q (w 0x14142d9484d8d6e 0x15242a785c4909f 0x214611b80c48a93 0x1822068c0d101b2) (w 0x2c41ef88539076 0x14ec10b485580aa 0x1c3432d88578b6a 0x1a8435285f90bfa)))) (q (q (q (w 0x216e2a083de90b3 0x168a42ec1e1042d 0xeb41e4485f8afa 0x218e384870690c3) (w 0xf7a432c3ad07c1 0x219e1d6846510b2 0x14ac2c7884b0dbd 0x21ae04581f890d3)) (q (w 0x4e2436c54104a6 0x174442f486f835a 0x21ce3d487ab10e3 0x21d62ef85dd0f69) (w 0x21d43ff85e30f79 0x21e6087815690ef 0x21ee2be85d50b4d 0x21f634e87090d21))) (q (q (w 0x185e32586f50c2d 0x1ef243fc6ff0ccd 0x1efa440c5d90ba2 0x220e44088130bbe) (w 0x21ea442c57d0b4d 0x1c2435a488784f6 0x1214445c7071113 0x223e43e83ca911b)) (q (w 0x1bae30086eb0a85 0x1a8a448c6f50c95 0x191a449c6d10dca 0x1bfc34948959082) (w 0x1e0244cc6b7112f 0x222434e489b89ba 0x227e35f86bc913b 0xafc24288a18cd6))))) (q (q (q (q (w 0x228e43f8648857f 0x1c44241c89f0905 0x229e37a8694914b 0xf74454c5390b61) (w 0x22b62be85a49157 0x1992457c29b0b69 0x174c44248b18e12 0x22d642086649167)) (q (w 0x5da45bc2c1042a 0x7540bb48b98212 0x22f632982149177 0x1fda45fc1e103f5) (w 0x1b72460c55b0abe 0x231636588c38e12 0x56a463c6ff0dbd 0x1ad424248c9821e))) (q (q (w 0x190435986889197 0x832466c165067a 0x27400d48cf83da 0xdec1bf88aa91a3) (w 0xdfe13d85a686f7 0x22ae20582450b4d 0x190e0b285f50c85 0xb5a469c82d07b9)) (q (w 0x235613d81091056 0x5da46bc2870b4d 0xa3c16048d98b02 0x121445082c091b7) (w 0x237e0c3817691bb 0x193a470c6ff0c91 0x239634c88e38d7e 0x7841e588e783f6)))) (q (q (q (w 0x23ae44c848691d3 0xf32476c8b10e0d 0x1afc34c48ef91d6 0x156c2e8856e91e3) (w 0x23d6111856e91e7 0x23de07b80f902ad 0x1b2a47cc18b02ed 0x15e42da48fb8e12)) (q (w 0x23fe2bf840891fb 0xf2a480c43106a1 0x19040b249038a82 0x17c60bc85f10c83) (w 0x562461c8c30e0d 0x10ec46b49058266 0x242641683de920f 0x1ad4300869d0e0e))) (q (q (w 0x4dc0b881f09217 0x243607c82250442 0x1c02487c8b50579 0x24462c988919122) (w 0xb0a468c0a511a1 0x13c425049138392 0x127a48bc0ff122b 0x24661d4835d06c2)) (q (w 0x1faa48dc29b0429 0x85248ec7b10bb2 0x1bf248fc29b121e 0xd94280487f90fe) (w 0x248e2a081f89243 0x17dc07f864903f9 0x249e07f8142924b 0x17f438686a511a5)))))) (q (q (q (q (q (w 0x85432b865b0bf2 0x1282469c29b08a2 0x1bd4350492981fe 0xf74496c70d1257) (w 0x1504498c8af125f 0x234e22888d30a76 0x19ea499c2a10581 0x24de35c89358dea)) (q (w 0x15f42e249398666 0x195e37a86569277 0x16d410a893d8e1a 0x18043838848927f) (w 0x250e37985e89283 0x14024a2c0070c7a 0x251e24f84a30322 0x14040c5819102b5))) (q (q (w 0x252e05c80d69293 0x128c2d083d50425 0x5da4a6c10f0942 0x1bd4318494f850a) (w 0x253a4a9c6e112a3 0xa84411494f84e6 0x1c4a1868492ab 0x227c2424943867a)) (q (w 0x17dc37e859292af 0x256e426859292b3 0x22e4107495d890e 0x180432982189173) (w 0x25860f081f692bf 0xf724b1c6fd0b21 0x13c424f496588a2 0x1a4c37f867892cf)))) (q (q (q (w 0x25ae0c584a092d3 0x22da45ec6011179 0x116424248b78536 0x25b445e86b492db) (w 0x25be0f58176917b 0x15624b8c4f90941 0x5dc4b9c1ef0b02 0x128417e810b0036)) (q (w 0x85217ec4f9093e 0x44c105497583c2 0x9d4144817692ef 0x240622089008513) (w 0x16d24bcc10f0941 0x1164242897b9116 0x210433b497d8542 0x17ce2fa85f292ff))) (q (q (w 0x56c251818b1241 0x17d6111810f0942 0x17940f885830ab1 0x2524280822502d6) (w 0x251c1de83010016 0x23ba4c0c5f506a2 0x1564121807d00fe 0x6c1f383eb03de)) (q (w 0xd940bb84a30222 0x11e4176898109fa 0x163a4c1c04501f2 0x3e409b4985922a) (w 0x22924c4c045130f 0x16c24c5c84908b2 0x1c3423e858f0a3a 0x18042fc86b50df6))))) (q (q (q (q (w 0x1a9228ec69d0d42 0x263e32d898d8d7e 0x233a4c8c201044d 0x208400d88cf8136) (w 0x265614d89749327 0xf224cbc57f0ab1 0x5da4ccc419012a 0x15fc2c0835109fe)) (q (w 0x240414485ab0b4e 0x259e4b3858e9203 0x24fa4cdc2f30945 0x24fe2b98459055a) (w 0x121a4cec39d0909 0xfa42e2499f909a 0x228645082bc9343 0xbb418d49a38902))) (q (q (w 0x180435a8480934b 0x228c15e49a78d3a 0x121a4d5c1f91353 0x17dc35b89ad873a) (w 0x105c4c289af8dfa 0x26c61ec83f4930b 0x12024c2c14b1309 0x269c41a495b92b6)) (q (w 0x4dc11282b2934f 0x17142e68585035a 0xbb42b7831b070e 0x17324d9c04501f2) (w 0x8fc4d049b587d2 0x6b409b82250566 0x3e44d9856f136a 0x24542c8423f808a)))) (q (q (q (w 0x12ec2ae823e922b 0x53409b423f897e 0x16140bb414d834a 0x26de43f85909367) (w 0x26e60f08255123d 0x88c112879f0f66 0x26ee08d80f9026e 0x17f431a89290289)) (q (w 0x13541ce83330cfe 0x4c43c4850100ae 0xc6c19f89bb02ce 0xc0c17687f70fe6) (w 0x162425e80450236 0x1a7441a49298976 0x135419986770c02 0xc0c4ddc39d00ae))) (q (q (w 0x26fe4c78218937b 0x11444e0c1e107c6 0x1a024e2c3031387 0x197419989c78bfe) (w 0x8641ce805709aa 0x27143ca89c983c2 0x26f43bf49c58606 0x46c11089c5938a)) (q (w 0x234c4de87809397 0xb0a4e6c11b0606 0x17dc4b149cf8372 0x24a44e589cc92c7) (w 0x274635f867e9397 0x51c19989d38c6a 0x27560e484d5073a 0xc0c4e589bb0f29))))))) (q (q (q (q (q (q (w 0x27043cb49bb9252 0x27024e5c45111a6 0x272c3d589d788a6 0x26ec11182251397) (w 0x24a608d83031252 0x8943ce89b90f61 0x184a4dcc11b0446 0x26ee05986138bfe)) (q (w 0x15c08d830313a9 0x26e64dc878713b3 0x1e744edc1e1127d 0x1fac4dc87b10442) (w 0x8fc08d892907de 0x26e61d184849253 0x12ec4eec55d0add 0x23439a49299252))) (q (q (w 0x15cc4c2856e93bf 0x12f425d855d0f56 0x27864538700930b 0x13c4179858f079a) (w 0x12f42b984a10946 0x278e25d8093082e 0x27962c985390791 0x17e42fe87010d32)) (q (w 0x20e4325c64b0c9e 0x278c3df82550d33 0x23d44c28093082e 0x15742b7814b044a) (w 0x17a400349858976 0x1a541e445e98bd6 0x7e438085410bf2 0x15622f5c64b0b26)))) (q (q (q (w 0x25a41974695921a 0x69416b49e3879a 0x15041e449e7835a 0x27a6324869303f6) (w 0x27ae0d681a505b5 0x6c2c3840700f9 0x80410481170ab2 0x251a03ec17302e2)) (q (w 0x24342ac85870686 0x89c08c800b006a 0x59c0b8817300fa 0x15bc2c480f9026e) (w 0x128449084a280fb 0x4dc03e816702e6 0x162402280f905da 0x82622c848080fb))) (q (q (w 0xfd41f383eb00f9 0x24a44c284790786 0x157425d84bd047e 0x82635b820880fb) (w 0xfae04982550bd5 0x17e422386b90901 0x24860dc82c08bd7 0x1972494c5ff0c6d)) (q (w 0x24dc19749858bfe 0x7b400d4937890e 0x27be106882113db 0xcca4f8c13102ed) (w 0x15c4f9c39d09aa 0x22fe04988be93eb 0x262a4fbc5410431 0x19424c5c417073a))))) (q (q (q (q (w 0xe744f146518bfe 0x25164a2816493f3 0x84c106811713d9 0x27f604680b293f7) (w 0x128c01583650601 0x27fe08785f50942 0x15642c38171026d 0xc041df81ed0686)) (q (w 0x127c25080350036 0x280602280f905da 0x1e0402b839d126d 0x281602b89d49407) (w 0x1c5c1ce8055126d 0x6940358a03140a 0x16142ec8177035e 0xd741b385591402))) (q (q (w 0x1741df81ed068a 0x43c089801b0602 0x127c25082f3006a 0x46c07c830305da) (w 0x26bc2c74937808a 0xefc0f685590ae2 0x3e417681170036 0x1402500c4f1008a)) (q (w 0x128c1b2813702ce 0x24dc27489ff1402 0x162402280f905da 0x128c07f89e8926f) (w 0x27e433c82f30bee 0x15c4fcc09313e6 0x280620b87950f56 0x275602b89d50f2d)))) (q (q (q (w 0x2752501c0ff1335 0x27e620b805713f2 0x14ec325c64b03f1 0xfae1f582550126) (w 0x17644fc87810efe 0x260a4fcc4171402 0x128c17989e3008e 0x260e1e183030942)) (q (w 0x278e2c281ef0ab1 0x42c00d8177077e 0xe744c18a018222 0x3e423c82ed0bca) (w 0x24c1f587bb008a 0x259a503c4170b12 0x23bc1e482f30a72 0x1adc2fb86fd0d26))) (q (q (w 0x252a4b3c417090e 0x165c0bb801b048a 0x644088836906da 0x127c251894709e2) (w 0x27dc1e3494b8b12 0x23439a894b05e6 0x1a4c37e896700fe 0x1adc30085f70ca6)) (q (w 0x1e9c1ce84870d6a 0x11407c82ed140e 0xc0c08d89f9082e 0x17dc35b84869297) (w 0xe744c180ff13d2 0x176440887ab0126 0x24dc4fc81311296 0x46c2ae83031316)))))) (q (q (q (q (q (w 0xc5c1e184bd0976 0x24de03e84170b12 0x5924a5c39d0659 0x14fc10a463d8c7a) (w 0x260e02b833092cf 0x5da342c6850679 0x9c40bb498b84d6 0x88c4f782718506)) (q (w 0x83408689ec93d3 0x21fc2cb49ed8426 0x154411c88b890ff 0x14e42c9423989de) (w 0x1a4c37e83c71173 0x1b9437149ef8bee 0x26824fcc6bb0dc7 0x88c4f649a18afa))) (q (q (w 0x281e03f80930f56 0xd440bb84fd0941 0x4dc2c185850296 0x26d41f481ad0b8a) (w 0x11407c82ed0ade 0xc0401589808b0b 0x260625084a306ca 0x42c00d89e302ed)) (q (w 0x4c41f389810222 0x16144418a050f26 0xc0c176880d1026 0x46c07c84790aba) (w 0x12f425f84bb008a 0xefc4b94585862e 0x444085801b02ee 0x26d620c88ee92e7)))) (q (q (q (w 0x156412080d70e96 0xc041de8033005e 0xbcc503817706a2 0x167c2cc84fb09f2) (w 0x25cc25084a30b42 0xe7450287950262 0xbb444185d11022 0x46c07c855d0606)) (q (w 0xc5c25e84bb008a 0x23ba4f1c3c30b0a 0xbcc20c8a07873a 0x1eac251874b0126) (w 0x4c447a814b1202 0x20442ae856f01f2 0x2c34a87be9413 0xd441808a050afe))) (q (q (w 0xbb425084a309f2 0x2044022811b0606 0x192437f860a8d2b 0x24c45f80b31417) (w 0x1efa506c2210f56 0x1a5407f8a0d140a 0xf9c504879500ae 0x16144f1856f1342)) (q (w 0x46c2ae830305da 0xf0c25e84bf0976 0x63408c4585862e 0xc041b185ab040e) (w 0x264234ac49f006a 0x3e434a49918296 0x243234ac14b0786 0x8044c881190016))))) (q (q (q (q (w 0x13e41a8857f0ab2 0xbb434a84e90322 0x15bc0a5804501f2 0x12f425d855d07ce) (w 0x24a40a24695862e 0x15c26a89f30d02 0x240c0fd490d8f02 0x1a4e2fb86490d26)) (q (w 0x19b429a85ff0dd1 0x15642b8897c8bff 0x26440ef88bc9323 0x17245ec11b0536) (w 0x22f4486405d8052 0x177c07f811b0606 0x1a542ae83e7073a 0x1a5625e89370b0a))) (q (q (w 0xd142748301093d 0x3e42ae82ed12e6 0xf0c25e84bb008a 0x1a5634a81110262) (w 0x211a45ec09303f5 0x15ac2d34973855a 0x26462a884870816 0x278e2ef82250add)) (q (w 0x166e105859b0ab1 0x46c504c245123d 0x27b401984a2941b 0x3e41768a0d141f) (w 0x75c38d4a11808a 0x28443dd805502ee 0x75e07c804702b6 0x19f41ce899b065d)))) (q (q (q (w 0x1c6e059860f0bf6 0x283a0ebc30303ae 0xbb43dd8177050a 0x75c03f89ec941f) (w 0x3e41768a0f141a 0x7b40f5801b008a 0x3e4176859b03be 0x1b9433e41d7808a)) (q (w 0x1e5a506c60f0b37 0x24c4ef4a0f92e6 0x284603c81f093bf 0x10242ac824102ed) (w 0xd442cf859909f6 0x11417ec2fd0942 0x12ec25e813105da 0x25cc3d3459981f2))) (q (q (w 0x12f409881d70b32 0x283405941d78976 0xfa41f381d68b33 0x157425d89e3062e) (w 0x128427482fc83af 0xa6c42342fd85da 0x1e9c4b883509427 0xef450782ed1426)) (q (w 0x12ec02280f905fa 0xbf60988317097a 0x246c50ac53b115d 0x1ad430086530e0e) (w 0xe745078707890a 0x75c11182fd088e 0x12ec4f186950236 0x75e49b85850aba)))))))) (q (q (q (q (q (q (q (w 0x284c4cd89b50e69 0x23ba17ec39d13be 0x1cdc20c899b9336 0xbf64ef82fd073a) (w 0x1e9c2d281e11411 0x240427484ef0f76 0x278c0eb88f505fa 0x3e42ae82ed0262)) (q (w 0xc5c25e84bb0236 0x75e34a89370b0a 0xe7417ec4590e0d 0x84c4c88210936b) (w 0xc0c143871b00fe 0x275404980ae9323 0x17ec35c860f1322 0x27cc33d867d0bf2))) (q (q (w 0xc0c4da878100ae 0x2344cd45fb873a 0xe7450287330832 0x15c046871a8cfb) (w 0x17ec33e87810e6e 0x12f425d83030236 0x75c34a89370b0a 0x17e435c896c8bf7)) (q (w 0x1dfc02b89f30cf6 0x15438b467b873a 0x16644f9467d80ae 0x25cc33d469580ae) (w 0x17ec2ef856f0442 0x161425d855d0606 0x121a0ebc1d7126e 0x13ec25045fb9036)))) (q (q (q (w 0x128c17983ca8cf7 0x1804329821a8e37 0x16d24c8c2c10cca 0x210c058499b8a76) (w 0x225c30549d58436 0x264e11189929413 0x20341e182ed13fd 0x1ea44b98584941f)) (q (w 0x283e25d84bd141e 0x194c50bc2ad0435 0x15c4f986770c02 0x46c1818a0f0f26) (w 0x75e49b81d70b0a 0x16161f0883b0c8d 0x183c49bc6e50c65 0x286642983e0941f))) (q (q (w 0x28761d68a1b815a 0x78450fc9bf07c1 0x288e22989a69443 0x2b24d9c4ef1365) (w 0x289e1e48a259412 0x28a607780f31179 0xfd2511c3031445 0x75c515c3c308f2)) (q (w 0x3e44f4813683af 0x18c42f585ce93d3 0x71c45b81410fee 0x24fc3fb45eb80a6) (w 0x1c8c2f587b30bb2 0x3fc00d802d00d6 0x84c0ef855103da 0x6bc08d80f9041a))))) (q (q (q (q (w 0x28720d7c1a5035a 0x1bd430645eb8126 0x2b4318c6690c1b 0x86a517c2c1145b) (w 0x17f432d8a318532 0x121a519c8350d4a 0x28d605983cd0652 0x53251bc57d0b8d)) (q (w 0xeb44b2414d81f2 0x28ee147821a9473 0x1efc1f789cd0f65 0x28143c44a3d8f62) (w 0x29061818317147f 0x26941f78a050f0d 0x11408d83031482 0x28143ca4a4183ae))) (q (q (w 0x46c18189cd1487 0x4c451b8a3d1482 0x15740eb84bf035a 0x28f650581fa939b) (w 0x23c520c0510165 0x3e44e68136948b 0x22c434e4a47808a 0xe1c49d89ca9163)) (q (w 0xf6418182ed0636 0x11408d8a470446 0x12ec2ae856f097e 0x247c129873c9397) (w 0x26840f089010fd6 0x1ec41fa879d062e 0x3e423c82ed0fce 0x75c4e684bf0236)))) (q (q (q (w 0x12ec2ae856f0446 0x24ec17e87f69203 0x1ecc4d28387073a 0x11408d890107de) (w 0x26242ae89cb097e 0x27243cf42fd939a 0x78410c49018f12 0xfbc4e289009343)) (q (w 0x1e72480ca370606 0x6b448087871392 0xbf44f18221026e 0x3e42ae83030ade) (w 0x12fc25d80450236 0x26d43f542fd83ae 0x177c0eb811b0f62 0x1eca480c2fd0ba2))) (q (q (w 0x214c05849b5947e 0x1eec46987f2938b 0x273615082bc9397 0x1c1a4f1c95f0d69) (w 0x270c3d94a3f873a 0x11641f78a3f0f2e 0xbf42ef811b0606 0xfbc3fb4a3f9202)) (q (w 0x46c18189c1148f 0x292e22987f69493 0x1eac4808a4907de 0x28fe17e8a3f0ba2) (w 0x4c4111894f13d9 0x20445218a4981f2 0x162408d83031106 0x3e402288d10ba2)))))) (q (q (q (q (q (w 0xfbc18d4a4385da 0x26f44da4a4d85da 0x46c1818a4d062e 0xbf448080450bbe) (w 0x11443834a4f8276 0x29341ce8317136a 0x11408d83030f02 0x29241f789ca8e0f)) (q (w 0x23445218a4f0e0e 0xbf42ef8901147e 0x46c07c830305da 0xac00d42fd808a) (w 0x56c2ab81ed07ae 0x27b40848189041e 0xeec00d470791a2 0x23441078559021a))) (q (q (w 0x27a4222870712de 0xc6c19f83490696 0x88c4f6823907de 0x12f425d855d0262) (w 0xbb407c804511a2 0xeec08b801a8473 0x1e02222c2ed0ab2 0x11142c385d91466)) (q (w 0xbb44688303041e 0x1c3442447078f22 0x11441f186a10bf2 0x1c1c2a885cf0f2a) (w 0xe1c1a487930606 0x6b43c482ed0636 0x15741f7898902e2 0x11425e84bf0236)))) (q (q (q (w 0x8e43c9807d01f2 0xf822fcc2fd08f2 0x15ac2fc46a193ee 0xbf411c879300fa) (w 0x15ac2e645f988f2 0xbf425f855d0b0e 0xbb418d83870692 0xbfc2514707808a)) (q (w 0xeec4b7c01b1203 0x7fc10387070ab2 0x3e425e84bb0aba 0x5cc17681ad02e2) (w 0x26f43fa41ad808a 0x1c1e0f6896e83ff 0x25be17688d1041e 0x6b44b782030889))) (q (q (w 0x3e402284bb097a 0x15041f042038aba 0x194c34e86a0888b 0x180433289128ca7) (w 0x176448689b50ca6 0x25bc07f82030b0e 0x157418181ad0ade 0x12f425d811b01f2)) (q (w 0x17e423c82fd0472 0xc6c1a4824502e2 0xfbc022817305da 0x80e1008706835b) (w 0x84407f8a051219 0x46c18189fb0406 0x3e446884bd0976 0x17e423c82fd0472))))) (q (q (q (q (w 0x80e02282ed035a 0xf5c2058a23035d 0x1740ff801b006a 0x834109855703da) (w 0xe0c101822113ce 0x15740d683ef0636 0x3e402288d1097e 0x11e417e823905da)) (q (w 0x18c4058405d8bf2 0x4da0d7c2c3035b 0x3e423c823900ba 0x26b202ec2fd008a) (w 0x7fe33585fd0d7a 0xbb44ec89ff0f0d 0x1743f384bd0976 0x264a101c2fd03ae))) (q (q (w 0xe0e07c813104e2 0x8322fcc2990581 0x19dc4fa45fd84f2 0x17409887870606) (w 0x80c48e894103ae 0x17417e87e900fa 0x1f9c4ff420383ae 0x11407c82ed026e)) (q (w 0x17417e84bb097a 0x7da02ec20303ae 0x191c37d8591122e 0x24743008255026f) (w 0x28844e185390ca6 0x12ec08d830303c2 0x1f402e879d097a 0x80e17e81d70fd2)))) (q (q (q (w 0x1e7408d83031391 0x1faa383c1d700ba 0x7bc2ac89b3127e 0x42c00d817707ce) (w 0x11e417689810222 0x7843f3804501f2 0x25d2468c11b0fd2 0x4c4468490d921e)) (q (w 0x1f7c18b87070f0e 0x1fa43ce807d0406 0x75c25e84bb0aba 0xfbc0ebc05d05fa) (w 0x276c4e187f48407 0xc0c08d82fd0406 0x234602289a48e0f 0x164a48bc4530909))) (q (q (w 0x1bf40fc893f8a76 0x23422fbc5f70c92 0x954486464987de 0x24364d7859291a3) (w 0x7843298601026d 0x17c44d9413784aa 0x26d419e81310d12 0x4dc3e287630fe2)) (q (w 0x15c4486841b081e 0xa3c14b82910b9e 0x3e42ae830311a2 0x12f425f84bb0236) (w 0xe1c18b836f04aa 0xbf423c86490bca 0x238c0fc413783ae 0x275c3fa43878c22))))))) (q (q (q (q (q (q (w 0x46c18181370406 0x106c4a1413785fa 0x2c4243808f0096 0x1ad41ce8203815a) (w 0x113c32986010c12 0x28844e08449076a 0x1eb43aa811b0606 0x12fe17e87bd0f72)) (q (w 0x4dc25f83ef0f65 0x2224243413783ae 0xc5c3fb839d0ca6 0x75c08d83030c92) (w 0x182435a8202897f 0xe741da86530c02 0xdbc18b87f71442 0xc0c25f840f0c92))) (q (q (w 0x1dec40781d70236 0xae42ec88830fb6 0x121209bc707026e 0xdbe1f18203913a) (w 0xdba25fca0d0161 0x4dc3cf839d08a6 0x4de18b805d0606 0x1ea43fa811b13ad)) (q (w 0xc0c18b813700fa 0x1b0202ec05d05fa 0x174526407d9376 0xdba02ec04503ae) (w 0x1c2433b4137873a 0xbf6384862e83af 0x192a2e7c2ad10cd 0x7da2f8c261012a)))) (q (q (q (w 0x147451c46019352 0x156228ec4170ae6 0x1472121c2430482 0x97c2c8451d88a2) (w 0x227423e464989ea 0x1afc33582c28c97 0xf8235ec4870d7a 0x222610e8707931e)) (q (w 0x83a468c2771315 0x230c29648e3822e 0x1bec48a490d8b62 0x1ed412a86530e12) (w 0x288248ac7ed0f42 0x22540fc4941875a 0x25be42180ac9287 0xfcc3fb89410fd5))) (q (q (w 0x262e181894187e2 0x264e0e484d5028d 0x1fdc32987090c5e 0x15c11083f10f7e) (w 0x1eac47a87950ade 0x46c40083031316 0x157425d805d047e 0xbcc19f8946847f)) (q (w 0xc0c1f883310636 0x46c4a0431b85da 0x250602e88010606 0x128c4c5c3650941) (w 0x18dc4e3831a9353 0x72402b84d5028e 0x23450e431b9022 0x1e541c1874b0c6f))))) (q (q (q (q (w 0xfcc3fb87eb0636 0x46c4a087ab07e2 0x12ec02282ed0606 0x1efc2ee8811097a) (w 0x8fc02e88010bc6 0xe0e4a981468637 0x18cc372860f0161 0x15c4a0c1470c67)) (q (w 0x13542ec87b50392 0xc6c2eb805d0236 0x28b416149af847e 0x17c621185f0936b) (w 0x7dc29c80ff1229 0x1e8412a81e11442 0x194c38486470f6a 0x8e41fa46538fda))) (q (q (w 0x12ec181811b0ca6 0x17443ff85d9097a 0xc6c2eb89af0f16 0x260211cc05d047e) (w 0x175c2e887fd1402 0x11417680f907de 0x4c425e84bb0aba 0x8e418b89af0f16)) (q (w 0x17411f831b0bae 0x8fe23288ae8473 0x275218dc9e10b25 0x283c05944bb8536) (w 0x12f602b84d5028e 0x51a329c31707e9 0x245626a88af80ae 0xf844c0c53d0961)))) (q (q (q (w 0xb640e988d0935f 0x108c43049bd85ba 0x13ec41549c3811a 0x15f413d85a505b2) (w 0xb7c0ec882a938f 0xc6c1e449c985b2 0x16c218dc5730846 0x108c1e449cb8a0a)) (q (w 0x2766461853293af 0x125c26349db8b62 0xcd24f0c55d09ae 0x61c10949e792d2) (w 0xbf434e49e985be 0x209c43e83c88d3b 0x9ec40688d093db 0x27ee35f86d293ef))) (q (q (w 0x5da4ffc4d70add 0xf82500c26d04fa 0x283625b8a059126 0xc6a33fc9fb0cfd) (w 0x15744ff49fb811a 0x28b607482de9447 0x146a519c5990665 0x14f425a4a398712)) (q (w 0x290e41e8330947f 0xa94155845b1199 0x16c41b9835709ea 0x1c34299852d0b66) (w 0x1b3c38486f50dba 0x15cc09184b70d96 0x1b7429943578a0a 0x218443e83e09493)))))) (q (q (q (q (q (w 0x209243ec3ad0616 0x14ec10e482588ca 0x1b9438686590b72 0x293636786d10dea) (w 0x14fc35f86d30969 0x108c2c946a58d4a 0xf843528888949f 0x14fc32e821c8d4b)) (q (w 0x293438984b30cde 0x8761568465104a 0x1b4232ec57313b5 0xbf436546d18dca) (w 0x276e2a8820c85fb 0xf82526c5e31445 0x24b44134a3f947e 0x9c014821294a3))) (q (q (w 0x294e28287e2804f 0x209246fc1a711bd 0x131a528c46514a2 0x15342e34a558086) (w 0x29662aa820a94af 0x83a52dc2f30669 0x6ac2e34a5d8aaa 0x17ce2f9800694bf)) (q (w 0x2986122828f05b1 0x872531c1cb0e59 0xc2c352421d8a0a 0x1fac3fb83ad14cb) (w 0xa360b8828c94cf 0x14b2534c8ed0b6d 0x19b237ec6fd118e 0x24b41ef466d8cde)))) (q (q (q (w 0x14141858a0c918f 0x29ae0e5872a941b 0xcc2536c1cb0e41 0x1b3a0ebc6cb03ae) (w 0x9bc0bb46cb8dea 0x2544eb46cf84fe 0x275e1d689ec8deb 0x1732310c66f0c41)) (q (w 0x7c22e5c5cb0a8a 0x13bc2c341f181f6 0x146627585188b0f 0xf0218ec2ed0639) (w 0xbac18043c185de 0x4e607c81388603 0x140228dc4eb0a35 0x3dc08c450189d2))) (q (q (w 0x173607c886e8233 0x237a437c2411421 0x13ac51c48df81ee 0x13de27084f693db) (w 0xbe2096c0f10259 0xb9418a42f985c6 0x12562728494862b 0x41a082c0ef0209)) (q (w 0x13a44a4410781de 0xdee230837a9293 0x2352506c4cf1419 0x13441ab48d581ee) (w 0x17be2f7800686af 0x1a2f3c5e7000d 0x181403940078bda 0x17b631c816480e7))))) (q (q (q (q (w 0x592302c63b02c9 0x1a0c19e41658c7e 0x18ee343833c8c73 0xcf231fc6890679) (w 0x1a341c0433d8d16 0xe0634783808d07 0x1252343c6c50929 0x1b0c24a46898d92)) (q (w 0x125636384948d17 0x150a346c6ed0a85 0x1bbc2a1468f8de2 0x186e384861a8a87) (w 0x1a0a039c70900e5 0x1bfc34646838e12 0xe0637283808d1b 0x187a308c6bf0c21))) (q (q (w 0x19bc30c461f8d7e 0x17b637b85ec8c33 0x179a31cc6f70c71 0x1be430245e78df2) (w 0x19be37c868a8c0b 0x18aa312c6f30c49 0x1bcc338462b8de6 0x1a1e37986868ce3)) (q (w 0x592003c6db000d 0x1b6c31d41658db6 0x1a2e35986ae8c77 0x18fa2f7c6b30bdd) (w 0x198c301463f8d66 0x185633186148c07 0x6a1a3c3470035 0xbac00d42ef85de)))) (q (q (q (w 0x198e3ea801a85d7 0x6a170c2e10035 0xbc400d42ed85da 0xd061a0801a85e3) (w 0x6a1a6c34d0035 0x1f0c00d46af8f0a 0x1afe3d7801a8d67 0x6a361c7d90035)) (q (w 0x1f1c00d46c58fba 0x1b263e7801a8d8f 0x6a36dc7cb0035 0x1c7c00d46e58f36) (w 0x6e39d801a8ddb 0xd4200cc01906a1 0x3c1a846ef8eba 0x5600a8350801f))) (q (q (w 0x21ba1a8c7750ddd 0x1dcc33146ef81f6 0xb863ad82e08cc7 0x1a22178c0fd05e1) (w 0x3d424a468981ea 0x19be07a866e892b 0x1aba343c0f50d0d 0x1d8435946af8e9e)) (q (w 0x1afe3ab86be8d67 0x1b12361c7790d85 0x1d9436346c58efa 0x1b263b686c88d8f) (w 0x1b9236dc7690db5 0x1c5437646e58ea6 0x6e398801a8ddb 0x17d2378c21f11a9))))))))) (q (q (q (q (q (q (q (q (w 0x17544e345f589ba 0x7940f189448de7 0x7f40fc81030def 0x1bfe14c82168df3) (w 0x1c4c384c985042d 0x78415688250e2b 0x11a423780148e3f 0x1d760c985a68e77)) (q (w 0x83a3bac2ad10b9 0x1e8a3c2c10f03da 0x6cc159479b8616 0x1ebe2be893b0b92) (w 0xf8c1da830d0bd1 0x14143d147c387be 0x1f2e0f086fe8f8f 0xa640f0894310b9))) (q (q (w 0x1f5642c88268f9f 0xe8c0a489530a69 0x82a029c1cb00a6 0xe7419a43a38062) (w 0x1f7650483cc8fb3 0x106404688258166 0x225c48181f890df 0x62c46c48d591c2)) (q (w 0x251246cc5ab0b4e 0x1722481c11f024a 0x74c0bb49438afa 0x112c47e41d983b2) (w 0xe541cd833c91fb 0x254e2268480928b 0x271e28184470b89 0x284627084e30a59)))) (q (q (q (w 0x28e607880ef0285 0x2b2537c6130161 0x1b5c27b4a71811a 0x115419e46d78c7e) (w 0x23f4445848094e7 0x85a53ac40d0896 0x112c2404a7783d2 0x158c4a14a79881a)) (q (w 0x254e206895294f7 0xf2253ec0850159 0x1ad444b8863105a 0x85a416c4810d6e) (w 0x21041e48a7f8a82 0x2b43058609112e 0x2a0e07f82109503 0x1982542c5810b4d))) (q (q (w 0x181a134c26902ca 0x48c25a4007800e 0xab422c85b6950f 0x27405282e09513) (w 0x2a361b485a69517 0x1afa547c0810bdd 0x1afe00780150032 0x1b12548c1210431)) (q (w 0x2a4e408800f002a 0x22b454ac4f10a55 0x2a6628284b0952f 0x16d21cdc39b090d) (w 0x12405842a7854e 0x1384271852a9537 0x2a7e02b80b0953b 0x215a550c62101c1))))) (q (q (q (q (w 0x1b0435a898510c6 0x2a8e20b848690af 0x138427385911015 0x99632f8264954b) (w 0x164a32fc4e70b1d 0x6742d94aa78aee 0xb8c1e34aa98336 0x66410d4aab85ce)) (q (w 0x138432f4aad8336 0x3c407781448cbf 0x2ac60be8596955f 0x262559c24b154d) (w 0x2440594007800e 0xdf4258404f809e 0x9e43a44ab586ee 0x15c0a24ab784f6))) (q (q (w 0x21404084289573 0x1a1431d85e90d5a 0x8442a885a69577 0x139c27185b0957b) (w 0x2b0612282bc957f 0x16c2561c0570665 0x2b1622a848506ea 0x2ca563c03505d5)) (q (w 0xa4c15e4ac980ae 0x5fc5584acb8496 0x2b3609e82189563 0x2b3e0598a0f0291) (w 0x27de13d877913ed 0xf5a562c5371589 0x2b1a568c3b70146 0x1eec35f4ac781ee)))) (q (q (q (w 0x2b4e2bd85b28d7f 0x190256ac81b0161 0x1b1a0e0c1bb0382 0x1fcc00c800f002a) (w 0x2b6633682bc95af 0xaf249cc939090d 0x2ca56dc60d0cd2 0x218c2db46318c62)) (q (w 0x29a653482c095bb 0x21044318a15042d 0x183c2cd8334942b 0x2b86091814495bf) (w 0x2122571c28f05ad 0x285e50b8ae5927a 0x1b52573c2f30661 0x2bae10a8ae9930a))) (q (q (w 0x18fa4dbc9b70579 0x1a12576c4550896 0xf2a577c4550896 0x645494af1912e) (w 0x2b7435a4a939022 0x2bce14c89d495bb 0x121257ac5d11159 0x105c2404af795aa)) (q (w 0x13bc2e2881095f3 0x3ec07b820a95f7 0x2bee2758afa95fb 0x2bfe059881b0909) (w 0x2c0605180a50035 0x2bf2581c2790425 0x121a582c73104f2 0x210410b4b07928a)))))) (q (q (q (q (q (w 0x21fc1614b098cca 0x2c0243fc25909ea 0x265c1a84b01813a 0x2c2e17882ed01f6) (w 0x261a50ac29b1429 0x2c3626384c10362 0xa6c50a86650581 0xa640918990961f)) (q (w 0x120444c83c89623 0xe8e1d1820c9627 0x24ec58ac1b30a31 0x2a3457a4a7b94f6) (w 0x120444585b0951b 0x2c662b985b0962f 0x29a230cc6190195 0x2c258dc4590542))) (q (q (w 0x2aac3e04b1d8096 0x18f4315812c963f 0xcb402583149643 0x2ad42424315866a) (w 0x38e14c80e29647 0x8522e6c5cd02a9 0x862592c2970252 0x2c9e32085ef0256)) (q (w 0x2c8c1ba83710961 0xb94171832c86e3 0x2ca622b84849647 0x2cae26082390985) (w 0x1642596c55b0b5a 0x15cc4344b2f84aa 0x15cc4864b318a0a 0x184036490d8a0a)))) (q (q (q (w 0xad40b882b680db 0x20ac13b89e8856b 0xf042ac42b78bb6 0x2cce371852a93d3) (w 0xf7a52ac04114a9 0x22741ef4b358a72 0x175451b489d8902 0x141c18384b0966f)) (q (w 0x2cee28285b69673 0x121a59ec2a108b2 0x227259fc53313f2 0x12c25a0c95b0a72) (w 0x2d0e1858817138e 0x1cca4cfc99f0b2d 0x151c2514b458502 0x14342bd88cc968f))) (q (q (w 0xf742db85b506f2 0xf5a1bcc83b10c6 0x155c2d4849d893a 0x130a5a4c20d0aa2) (w 0xf7a5a5c4c100ba 0x125c24f4b4d9076 0x2d462788b4f89ae 0x27bc2cb8b5385e6)) (q (w 0x14e45a64b559096 0x25f6242897d0d6a 0x21ea5a6c30b07c5 0x12025abc281087e) (w 0x125c5a5497b92f6 0x1a0a5acc55d09ae 0x20ec285830506f6 0x224c258437b90c6))))) (q (q (q (q (w 0xb7a5adc3e30d07 0x12d25aec0e503b2 0x230c29548939126 0x250a5afc5051396) (w 0x27c4714b618ab6 0x25de13b897691c7 0x26ba5b1c5d90b91 0xcca4d7c83b11f6)) (q (w 0x24b44e54b658cee 0x28361d68a0c96cf 0x11245b4c3b31139 0x21342cb4b6b881e) (w 0x2db620d84f3135a 0x2ac612c8ab10585 0x2dbe07880f30429 0x39c05880550e39))) (q (q (w 0xb6411e88de96e3 0x144c3e64b7385be 0x46c09187db036e 0x85c10c828f055a) (w 0x2dd624b8558836f 0x1f5a5bbc1e103f1 0x20e412282550b4e 0x24c1e5869b0ca2)) (q (w 0xb9c1f7856b0f82 0x2de6200840705c6 0xcc426984970f99 0x24c1e586970b36) (w 0xfbc3e0855900ae 0x157c17182e705ca 0x1eb4112878316f7 0x101c0f986ef16f2)))) (q (q (q (w 0x28245554b79880a 0x235c3eb84170162 0x1f0402b886f0e72 0xfc41f7856b0f92) (w 0x2de43cc82230f06 0x2de6200840705c6 0x2c4307859b13e5 0x15c1f887c905ca)) (q (w 0x1f763ee80ac96fb 0x1c4c31082ad01c1 0x2a25bfc84908b2 0x76c38e4b8180ee) (w 0x1c76023805502b2 0x384058860d0c39 0x17438e82ad08b2 0x2e041f6831d09b6))) (q (q (w 0xd2405a83f10f92 0x2de42af8403080a 0x248230ecb7d0f06 0x11c34d81590cda) (w 0x23420c886f079a 0x1f5c14388209243 0xb844b98b7f0f32 0x17449087390176)) (q (w 0x2e041f6831d09b6 0x2d417183ef0f82 0x157c20184050692 0xa6c5be878316f2) (w 0x1f2202ec61d0f5a 0xc7202ec05d07e2 0x184c056461d89b6 0x101c3778b749243))))))) (q (q (q (q (q (q (w 0x22645554b79880a 0x1f5c5c1c417135a 0xc745bc88f50ba2 0x1e0c2af83490c3a) (w 0x1f2402e87db16fa 0x1761f787c107e2 0x157c02e8b8107d9 0x2aaa02ec403080a)) (q (w 0xf0c1fa461d882e 0x8340f68ac696f3 0x1e1405e4b7d8426 0x88c5be8287046e) (w 0x1e0c1eb87cb0f32 0x2c4056805700fe 0x184c4c28401080a 0xb9417383e10d4e))) (q (q (w 0x2e0604580ac817b 0x9ec14087990e72 0x2f43d685df0b4e 0x1a9c3098401080e) (w 0x2f617282e707c2 0x1f6c5b187cb0f59 0x85c346828f0ae6 0x100c20382e903c2)) (q (w 0xf8435389850d3e 0x1e0a203c2e505ce 0x2e1611180b100ae 0x1e0c3c282ff05c1) (w 0x2e1454580b100ae 0xb9c1f086a70c26 0x1e6454583d705ca 0x1f0405e87d7080e)))) (q (q (q (w 0x1f1420084051456 0xa6c29085b2817b 0x1eb43ed87d70ae6 0x12442f185d70bba) (w 0xb941978331071e 0x13740ab438f85c6 0x148637f87ac880f 0x2084107827903be)) (q (w 0x1ce405d82e1021a 0x15c3c180ad011a 0x15ba086c3f30f82 0xcc41c784cd091e) (w 0x28721c7c2e305ca 0x2e141c7810d00fe 0x100420183f30f82 0x166c3538613130a))) (q (q (w 0xf844c687110d46 0x4363e482e505ce 0xe3e04983f30f81 0xe3c1f983cb0f81) (w 0x2f43e4810d0f32 0xb941f0869f112e 0x2f63e282e305ce 0x436232885907c9)) (q (w 0xe3e04684190799 0x100e228829b10b1 0xb8c17284cd1295 0x140c5ac4b878b36) (w 0x2f25c5c5b71713 0xb941f040bd80ba 0x2a843534b8d85ce 0x11941f2c3e5171f))))) (q (q (q (q (w 0xa6c05a82e705ca 0x83c3c28ac69723 0x1e0c545822107ae 0x86c0f081230f32) (w 0x1a9c4c282ad042e 0x101417382e507c2 0x1f345c887ad0802 0x152c2ad87db0aba)) (q (w 0xb9c04683ca8803 0x27c2fe478585c6 0xab442e87990442 0x1e1439c80bb05c2) (w 0x1a9c34f8985112e 0x2aaa05dc7ad171a 0x177c1bf45fd8846 0x100405d87c08f0b))) (q (q (w 0x152c2ad87db1722 0x17602e87c5017a 0xb8205dc8e503f1 0x83410981ed022e) (w 0x1006229889c817b 0x2052555c3e10f89 0x20ec5c64ac7848a 0x2e4e08b82109723)) (q (w 0x30e0f581ed0185 0x2e3a5cac10f0425 0x4325c7cb8d08a6 0xf92086c2e705ca) (w 0x7e21f2c2e705ca 0x64408c4b97812a 0x2e6e14085aa9733 0x2a1e17482e5150d)))) (q (q (q (w 0x84a5cec2810b4d 0x87c1094b7396e6 0x9fc2d24b9f821e 0x41213fc4fb0afa) (w 0x2841704ba18c4a 0x15f44834ba380ea 0x1c2638486a6974b 0x169a5d3c9850dfd)) (q (w 0x15f405f843f10a2 0x114442c48518ba2 0x2ea617382e512ca 0xa6c5d483ef0f89) (w 0xfcc3e488510fb6 0x2ea627c85a890a3 0x2e4e143809f1725 0xb9c1e388970411))) (q (q (w 0x24c3ee420985c6 0xb8c5c987991757 0xb8c5d54bad817e 0xb9c2b886ea975f) (w 0x15a40a84bb185d2 0x4f40dc878302aa 0xa6c4ca82c10236 0x2ec42d385d10fb6)) (q (w 0x2cc41c8047048a 0x19b44c286130ca2 0x23a434d869101fe 0xb8c17380930796) (w 0x1604062415183c2 0x5443cc45698b4e 0x2eb42058b9311d3 0x21443e082e1017e)))))) (q (q (q (q (q (w 0x1f72428c05d0f5a 0x241a3eec2e3011a 0x9040624b938bba 0x2dca120c05d10a2) (w 0xdfc110809f019a 0xa042ef85510dde 0xe8e11083a290a3 0x33416c823d0189)) (q (w 0x177c2b482810bbe 0x177c2b440c58502 0x166c4fa45698502 0x1f0404983cb0d2e) (w 0x15a421d843f0f92 0x1e6406282250f06 0xb9414088510746 0x17417182e70fa6))) (q (q (w 0x2b2062c24105c2 0x31405f424190a6 0x90441a40bf80ba 0xfbc3cc87c50116) (w 0x906172820d018b 0x1f2412082210189 0x1f02062c2e50866 0x2e439c80c50fba)) (q (w 0x2e6205807900ea 0xb6416f81a711f1 0x302062c7d30eb6 0x286a062c0c5019a) (w 0x33604582e705ca 0x1ce421f85eb0f81 0x1f12066c2e5019a 0x1e643c180cd16f6)))) (q (q (q (w 0x2e40628221044a 0x1ec2ef85a70b4a 0x215c24040b980f2 0x11cc3e487db0532) (w 0x1f6a062c44708d6 0x15ac49d80cd8412 0xfc41c487c10f92 0x157c06283ed07de)) (q (w 0xfbc0a887c0818b 0x316062840b0483 0x8442b584990b49 0x157c2ac80c50f32) (w 0x2eac3e040c58f5a 0x904171840b07de 0x1d4062820d0f32 0x1eb403c807700f6))) (q (q (w 0xe3a03bc7d30032 0x2bd406640c59132 0x10f41b487c90f82 0x1dc5d4840b086e) (w 0x7e430b80ca80ef 0x3365c787c88197 0x1ce2120c299016a 0x1f04205843b0fba)) (q (w 0x9042ee83f30b4e 0x2e43d680770f8a 0x2e614d810c80ef 0x2e4086c3f10f89) (w 0x16d455087128173 0x2e43e487db08b2 0x2e63ed80b50536 0x1952120c2210419))))) (q (q (q (q (w 0xba4173885d0d1a 0x261442e43a383c2 0x1e6415683a288d7 0x1f6c05c87ad0482) (w 0x1d403b85710afa 0xa04060407580f2 0x1e626e878280ef 0xe3a05cc5d116c1)) (q (w 0x33c47440c1912e 0x186434d40cf850e 0x1ce4046838f0832 0xfbc3e487c1019e) (w 0x91405a82e307e2 0xa1c31b8738819f 0x1a9c32888390f32 0xe3e12282e5171a))) (q (q (w 0x1f0414c83f30199 0x2d406787c5071e 0x33403b87ac819b 0x17405f8075046e) (w 0x98404580ca80eb 0xb0c3d6407783c2 0x1e0c0ac871d0372 0x11c5c38b8500ae)) (q (w 0x19b4351811b0162 0xb9c1f086a70c26 0x1e641f787c505ca 0x1f5c20f80b500ee) (w 0x287a05fc7390f92 0x1a7c42580bf127e 0x1f1417282e707c2 0x1ce43e4841f07de)))) (q (q (q (w 0x30c12040bf8fae 0x2fc122825b0f5a 0x2d403b87991516 0x1ce43e487d7083e) (w 0x3fc0dc815480ef 0x28840fb82c30236 0x1f3205fc1e104aa 0x1e0c4d2812313c2)) (q (w 0x15bc2e382250716 0x1f6c2ad85d916c6 0x46c14785710ae6 0x78451082170d1a) (w 0x1a9c4c2869f05d2 0xb9c1f086a3170e 0x30e3e487c505ca 0x30c3cc82210179))) (q (q (w 0x194433680be817b 0x1a9c30980b1008e 0x2fe17282e707c2 0x1e643c181e1036d) (w 0x9e45008225059a 0x176403080bd0ade 0x1f6c06f87ad0ab6 0x26143108b870532)) (q (w 0x1a9c35183e516fe 0xfbc3e283e108a6 0xb9c3e9875b05ca 0x2d403b8ba30f92) (w 0x17603a87d700ba 0xaf2030c4d3150d 0x2e0c3e440779612 0x1743e087d7016b)))))))) (q (q (q (q (q (q (q (w 0x784346405d80ea 0x1f1452887c0817b 0x30e3eb83f107e6 0x172065c9830f05) (w 0x2aaa03ac0750186 0x30e17382e507e2 0x150a066c9850ee9 0x15cc17482e703c2)) (q (w 0x2e34049888e819f 0xfc41f987c50f82 0x1f3206fc2e305ce 0x37c3cc41b789ae) (w 0x15c537423780ba 0x23d406187830d4e 0x2a1a061c5d70ab6 0x135c3c187cd140a))) (q (q (w 0xb9406184cd09ba 0x8dc08680c385ce 0x17602e80750fb6 0x19dc47d8a87036d) (w 0xb8c17280570662 0x252a03ac079099a 0x2cea03cc2e305ca 0x24c1e5410d8536)) (q (w 0xb9c47a8799036f 0x1eb211bc55f05c6 0x17742ef87c9167a 0x225c11b86d10e1e) (w 0x102c10442378d9a 0x1f243d6820982a2 0x23d41f882250f32 0x1f22166c55f0ade)))) (q (q (q (w 0x177c3d685dd0412 0x8dc2584209859a 0xba41728505099e 0x5442058bae846f) (w 0x23d411287990f5a 0x8dc3ed85d10ade 0x75c03042378abe 0x8dc3c1805709a6)) (q (w 0xfbc3e082e305ca 0x1f5c1f880b483af 0x2d61f787c103ae 0x3840ebc61f0cb5) (w 0x2d211bc6ff0532 0xc644f040b580ea 0x4cc26a8782859b 0xc0425142cd859a))) (q (q (w 0x187407f87d712e2 0x15c4948897028a 0x2c8c3e086810cf2 0xfc43e4839d07de) (w 0x131c08d81330f06 0x1f3418c82cd092e 0x1740048075016a 0x13f408c40b58abe)) (q (w 0x1eb414d8b8a859b 0xe8e41e83e0871f 0x135402b83e58662 0xb9c17282230f06) (w 0x37c3e4449985c6 0x6da06fc2e50a3a 0x32a0dbc2e305ce 0x12642b784cd09b6))))) (q (q (q (q (w 0x1a8c2cd855d05c6 0x1f1417282e707c2 0x1e0c11285208a3b 0x2614351859b13ea) (w 0xb9417383e10d4e 0x1f245c3856f0a43 0x225c0db87c107e6 0x7841f0869f0d46)) (q (w 0xb9c172851d0f32 0x46228ec55d0f8a 0x127c25184fd017e 0x10141e0801507a2) (w 0x2d6428885bb16ea 0x17443d687d7092e 0x2400887d30bb2 0x14742b3855d0f8a))) (q (q (w 0x177c1c740bf83e6 0x263438880cf0fae 0x2fc3ed845112ca 0xb9c17281f30dde) (w 0x17405a851d0f8a 0x1e0c0998878817f 0xcb419784d5008e 0xb9410183dc819f)) (q (w 0xb94067420385ce 0xe741d180cf85c6 0xb9c17280bf0f32 0x14742b585670f8a) (w 0xb0205fc05d016a 0x1c4406785b30a4a 0x26343cc866d0b36 0x37c14d86a70d46)))) (q (q (q (w 0x1f5c3d68b8d0ae6 0x17742f187c10fb6 0x2fc3e483f30bae 0x17428e85670ad6) (w 0x1f6a02ec0b50f8a 0x133c25880c30a0a 0x1a8c36882e905ca 0x1a7c44b81b70f32)) (q (w 0x2fe1f987c1171a 0x1f22061c10f041d 0x261410c40cf817e 0x2c21c7c6d501bf) (w 0x33c3e6451d80aa 0x2c542e440cf8f8a 0x15a62ad85258b8a 0x33e02e80b5019d))) (q (q (w 0x1a8c2cd84cf00f1 0x1f3405a87c5171a 0x2c7a02ec0cf00ba 0x34a03cc40b086a) (w 0x1e6439c80e904f2 0x6dc205807f011a 0xb8c1738b1f0796 0x65428040b58f82)) (q (w 0x10d624b84a2819f 0xb8c17380bb0795 0x185e15682168bd7 0x1d640e281c91641) (w 0x85a002c0050fa2 0x140230cc1e10536 0x15745ba461d8326 0x1b4c4e88b228c3f)))))) (q (q (q (q (q (w 0x19a234bc4cf0962 0x27343ed46cd926a 0xf84353866d0bae 0xfc43e282e505ce) (w 0x6dc3cc849913fe 0x225c05f87cd0aba 0xb9417383e10d3e 0xfcc3e083f10f8a)) (q (w 0x1fc5b880d3048a 0x2d41e580790f5a 0xb8c3eb85fd0e72 0x225c353861300ba) (w 0xb9417383e10d3e 0xfcc3e083f10f8a 0x1f342678a9880bb 0xb942ad855d0fb6))) (q (q (w 0x1374065407985d2 0x126403c856f099a 0x6dc3cc805d0bba 0x1a8c44b859b0da2) (w 0x1f143e083e10d3e 0xb9c17283f107e6 0x784290405d85c6 0x15742b788f50f32)) (q (w 0x19dc59184cf0f9a 0x1743e4839d1722 0x2e4433b407980ea 0x1e0c1ce84d51646) (w 0x1e602e87c900f2 0x140c05ac1c90a65 0x1f341108b590f5a 0x1b9c0db80610f32)))) (q (q (q (w 0x19dc4e8889711f6 0xb9426a89f50cf2 0x18602e87c9073a 0x95420581510fad) (w 0x78404985eb11de 0x23d411287990f5a 0x1f041ce80610f06 0x1f142af83ef0ade)) (q (w 0x1f24171807500f2 0xe74101406180ba 0x1e612a81f680eb 0x114c02e80750f91) (w 0x1f0203ac05d0f92 0x1743e483ef1706 0x1a5a05fc0750f8a 0x32e17482e50a0a))) (q (q (w 0x14ec0df80051235 0xa6c2d98ad30a66 0x261443186e71712 0x2c8c340867713a2) (w 0x32c3e685df0f5a 0x1f6c02e87c9073a 0x18405f87d70ba2 0x16840198212800b)) (q (w 0x128c25089710602 0x34e111810f07de 0x1f020a8c88d0b6d 0x34c3cc820907de) (w 0x133426a8783092e 0xe7406587cd000a 0x2fc3eb85d10fb6 0x1f14030805d0f92))))) (q (q (q (q (w 0x48c50b400580ea 0x128c1ea820e80bb 0x1d650480ae80c3 0x121205fc2210add) (w 0x114c24041b7888e 0x82608d81468407 0x154c2518b99093d 0x14862e9885e8933)) (q (w 0xaf22f5c3d50945 0x24c05645fd84aa 0x1c7642d82188d2f 0x5400780190d65) (w 0x6ac28d47d18fce 0x43c0f5820a8fbb 0x21e60e888ba90a3 0x24c39b88d70f2d))) (q (q (w 0x271441348bb811a 0x23e601a811891d3 0x2c5a49fc2870e6d 0x2ce24a5c4170ae6) (w 0x25c2f94965899e 0x216c10b4983810e 0x5da4e2c83b1082 0x169c2d181930466)) (q (w 0x27fe4c2869a939b 0x41237bc6f703f1 0x18f42f786251522 0x60c2cb4a058c82) (w 0x212c470825f03ee 0xa6c22889088307 0x1dac18588d2942f 0x3c42ad855d0ef6)))) (q (q (q (w 0x1d7c4c6886491a7 0x246c18583f30cb6 0x234c3bd876b0ece 0x3cc078855b0aba) (w 0x1dec2b9868e90cb 0x17742eb89850eee 0x3cc07883f50432 0xeb41e183d901ea)) (q (w 0x3bc07980788d1f 0x234e4c6882680f3 0x13743a64a1b8cb6 0xeb420b889c9443) (w 0x96c4ad4a8788a6 0x218c59e4a8b883e 0x2a8656d80ac9533 0x20ca555c4d70ed5))) (q (q (w 0x24e256dc0570616 0xc2c25a4939873a 0x2aac584c0f501e2 0x2c8628284b2963f) (w 0x2ae607780f11571 0x28e2454c8a907bd 0x155c1074a398392 0x3cc07882189647)) (q (w 0xa3c18588889673 0x12343af82d9075a 0xdfc3b1876b07e6 0x8842a2855f0aba) (w 0x3cc078827b017e 0x21943b14b618bba 0x1d32432c3f10ade 0x21941118b7189aa))))))) (q (q (q (q (q (q (w 0x17742668b610eaa 0x1cbc4fe875e96e7 0x1dec2be8b9307e6 0x18d442086111236) (w 0x3cc07881450c5e 0x88c3a68b7301de 0x17745b0875510ca 0x2194111874d00ae)) (q (w 0x18d62ee8b610eaa 0x5144fec95f0c5d 0x3bc07980f100ae 0x18d45108b7316c3) (w 0x152c03083f48c6b 0x1374087856f0a8e 0x18631a822307b2 0x157c510c4dd0add))) (q (q (w 0x18611180610ec6 0xf8a4dfc9bf07bd 0xc2c58486d3131a 0x1d8c3b5845109a6) (w 0x156c2af855d0ef6 0x44c33d4b738ade 0x3c402b8af296f7 0x1d345b982210eaa)) (q (w 0x2bce31a876700c2 0x86432d8611153d 0x1845b0874c96e7 0x1744030caf3099a) (w 0x19643688b2095e7 0x3d407980f11236 0x2dba590c5df0eaa 0x1b5a5b0c29b0cb2)))) (q (q (q (w 0xfbc3af89ad082a 0x11543b1839d0a56 0x1c4c2db88fd08a2 0x246c32d8985113e) (w 0x3cc0788b610dc6 0x16243b7875902be 0x1d5414d86350ece 0x1d9c5c480610bbe)) (q (w 0x1dec590876b0c6a 0x2dba0afc06115e6 0x34a3acc2c1116a 0x1dbe03084cd092e) (w 0x1d9c3b78a170ec5 0x1dac32d898d0c6a 0x246c4c28713099e 0x57e0af80f101e6))) (q (q (w 0x57c3a681c90eb1 0x1820afc77b0536 0x17440af46358bbe 0x18603086350eaa) (w 0x57e28184470b95 0xc0231ac93d0b65 0x1dbe015875986ca 0x105c4f1c9e31359)) (q (w 0x3cc07883ef0ebe 0xfc43b380610eee 0x15c4fe8aae95e7 0x23ec25949fd8e9a) (w 0x1dac506875e955f 0x156c2ae83f30ef6 0x2c862f180f10ade 0x135c3b5838f1611))))) (q (q (q (q (w 0xe3e26680f301e2 0x2c8657987631642 0x15ba58fc4cd163d 0x1d7a5b0c55b0bae) (w 0x2c7c43283f30d1e 0x1d5459c86590da2 0x1a3e57987631642 0x502432c3f30ebd)) (q (w 0x1d3407780570392 0x24dc11087550446 0x3c434782190cb2 0xe3c3b1414181e6) (w 0x11444e5468f95e6 0x15743bd876b0ae6 0x29742fa4b1f8ab6 0x2b4058807f008e))) (q (q (w 0x1dc459c865b0c22 0x1dc6087822300c2 0x16c44e58b890ed5 0x3c406f87129643) (w 0x11442d840df81e6 0x176405f4b6f8ae6 0x18bc4208b3896ff 0x1dec5bf87551472)) (q (w 0x1d343478b6f1473 0x1d9c06f8b1f0ee2 0x1ddc57987630282 0x141451c4b8380c2) (w 0x2c7c3b8874d0d1e 0x1d8c0a0876701be 0x2e0c030877715e6 0x1845ac876a80c3)))) (q (q (q (w 0x5043b38b830a06 0x37e32a8b3880c3 0x18426a87710e99 0x50620f848680c3) (w 0x1a3e10f826b10a1 0x130c3b8c3891349 0x11f44458b209473 0x1b8c281852a9117)) (q (w 0x2c843b5870f16b2 0x1144445858d16be 0x1d42445c39d0ef6 0x1d9a579c06100f2) (w 0x15bc1f985d91116 0x2ae43a6822509ba 0x24dc584876b0aba 0x3c410c86590da2))) (q (q (w 0x1144590488b81e6 0x2c7c2b785d90ef6 0x1d9a584c225099a 0x222c5b88b0907e6) (w 0x7dc10c89850e26 0x3cc0788af30eaa 0x1d7c030875101de 0x8945b8488b91c2)) (q (w 0x156c26685d90ade 0x2c2403c87549613 0x15cc3bd80610ea2 0x2bce4708af280f3) (w 0x20ec47d8b431555 0x15c407a8ab90c5e 0x1dec2ec855b0a72 0x1e426e874d0ae6)))))) (q (q (q (w 0x15bc11289fc81eb 0x2bcc3aa85d901ea 0x1dec07980f10ab6 0x222c47080790ae6) (w 0x225459c407981be 0x1d4407788bf01bf 0x1e603c80f580c2 0xe6a445c65103ed)) (q (w 0x28a43a8439b882a 0x10ec2d3489580c2 0x219607a886493fb 0x196449b84d51571) (w 0x1d36112874d1672 0x1dac228830b1381 0x15bc2ad855d0ef6 0x1d9c030875101e2))) (q (q (w 0x1ddc2ef874d10ca 0x9140fb40f180f2 0x285c3bd857d0b4e 0x2b4045872f087e) (w 0x2384308898d0e26 0x2ce432a865b130a 0x1843a880ef01e6 0x1e43bb80f50ebe)) (w 0x3c43aa88650ece 0xc3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,1703885830509216145507382959587332),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(19,846777897163235461),(39,153937332477957),(41,3984965147611575386129),(46,572025879065796649),(48,140753058324515),(54,7674638256168252801039),(57,15237379927543069704211),(58,22884286472),(59,35738289143858),(60,8389320739),(62,23689592840),(90,13577299091389214629929),(92,140204712902846),(93,1535760461839351828),(94,1878068121400131637),(95,1153056760107901109),(96,1878054376632254493),(97,828761849185247380),(98,1589824000480542749),(101,69825901232195),(102,29059178549),(103,138554371571853),(104,66498963579883003948712076),(105,77682819007700594301771945),(111,2531363),(113,157236471537678),(120,127556301545507),(130,1315075283132653572),(131,1315079681447600132),(134,1720444883556876353),(140,810742502202318980),(150,10847144907794660253702),(155,53332622893126),(156,126455515504774),(160,1585335794821365789),(166,101716705206406),(168,4685968444013859700798),(175,1153061705090981983),(178,14794766160564486242338),(193,15385147558008279416877),(214,2629640),(215,35738154827784),(219,193529012559952),(224,122105418783587037975224354),(235,2547999),(236,8633945523490613641361),(248,102266662445202),(255,21542740060),(257,193520556802135),(260,10921224649951651635208),(270,4686036001857164992550),(283,51681408991258),(284,127006949040254),(287,1720444884831887425),(288,869298094323679380),(289,1108009767241474203),(306,117268165960611931365933084),(308,2515281252579394438835855339831324),(312,8633927506343123763357),(319,1153061709319512237),(324,9335106447525364908189),(326,9298023808193663434908),(339,1720444884831944763),(346,17047224511),(347,42373889006622803336390581270682534036),(351,29319919473864323361112112),(358,8744680027829260558468),(368,80273342496835),(373,887298196832829572),(374,896305396087570564),(375,950348591616016516),(376,124804368744580),(380,1459212463857246212),(382,2941225),(384,116561924366468),(394,812187197062890234389511913540),(397,38388006841633956014825492),(398,126457663250566),(414,15053020595190753755202),(416,923326993851793540),(419,932334193106534532),(422,986377388634980484),(424,119860593524899),(427,21104029996760417319555382554707435554),(439,436900846740570182),(440,108211847831768195333365839),(444,4605276764553147228974948024151162194055495714),(445,15237582613719651319887),(447,9445872513898734166197),(448,128452427041132916653998094),(449,13614165527149926465544),(451,1265544484197122068),(455,15637078051),(461,193520556744781),(465,180875501912134),(480,981902380739747986),(498,3837314625583842885640),(501,563000536660975669),(512,53332488675410),(513,1544804497686716481),(515,828755251310133384),(538,127558852575396),(546,188022327394355),(565,29058646069),(577,1932097572764876880),(586,222108194725954),(588,8560239617486827618436),(590,8744747599968431546516),(605,69823350751240),(606,26391030841364),(607,2695176),(635,1639378441399271468),(640,138554371571884),(652,131407076245678),(653,139654017433774),(654,2293777),(656,1148557009039925468),(658,77380661420849021262217422),(673,1927607717301207090),(676,1153061708313116883),(692,9445881521098660233422),(706,169880385634374),(707,1144052860663316666),(716,22078980104),(717,3481929),(741,1153061708313116862),(742,574473698510493251341944684678),(743,8523538517),(755,14499438098204019703812),(756,14647012050793696116740),(757,1044959372659425429),(758,14352044302795457003554),(759,14942159955973048942596),(760,562996686222671901),(761,15089733908562725355524),(762,9298212979719380738184),(763,15385147558008749203476),(764,21475369008),(765,154487894016080),(766,1441220604597878837),(767,1445714860993806384),(768,2398355985748044693540),(769,3350799),(770,14499618255385133416482),(774,3449113),(776,3514649),(777,3547417),(778,3350811),(779,20804788274),(780,170432825663541),(781,3383583),(782,138554371571901),(783,137454457340082),(784,3547423),(786,3252517),(789,3252519),(792,21542109192),(793,2433032),(794,1400689311288770622),(795,47834460635165),(796,14352044320389790793794),(797,14794766178158820032578),(798,14610298719827390726178),(799,14942340130748496445506),(800,14905446625006743552034),(801,15089914065743839068194),(804,1711436586065240109),(805,1544788004811014224),(808,3547445),(809,1040454673453670599),(811,3449143),(814,38388006954236043609112624),(815,208915598762076),(817,80273342496875),(822,3547457),(823,216060880773186),(824,3252549),(829,1139538264241578148),(830,11275468809),(831,2941257),(833,12654961887705280823366),(834,14610298737421724516418),(835,218259904028738),(836,224307217981506),(837,3318109),(838,1878068121400131634),(839,106115422920873),(841,15384967400829044949012),(842,53331011903508),(843,18791178293),(844,4612100396326377136148),(846,2810153),(848,1540401502702059558),(850,31435871731117794966093862),(855,756685010740740136),(857,954843394345042004),(862,3579082725450198777904),(863,981897982156210240),(865,1134987379439861884),(866,1143994578694602878),(867,963850593599782998),(868,1035908187637710950),(869,3449191),(870,2695489),(871,9335106449725394895010),(872,3481959),(875,307042076882473917298936135724),(877,1008886589873487968),(881,3481969),(882,810728206269186100),(885,1860053722890649650),(886,657604719426961424),(887,12081062043),(888,5192928284428055208616731950260389),(889,631425893227580087885223968928),(890,12544348966810663952413),(891,419245489656327939787882393938688118669316),(892,419245489656327939787882393942537349005318),(894,1715931938416295984),(895,20804280370),(899,170979897262150),(900,23018848306),(906,25703202866),(909,102767254974397362526109716),(910,1540401503171960870),(911,69827377684533),(925,9408893443614701092999),(940,130306356584580),(942,9445872513899875238061),(951,130306356584585),(952,131406002446470),(954,20804788277),(962,1139548159443738805),(973,1035926876180766772),(983,77380661434359819607212218),(993,119998505593084561080991748),(995,1035926878865449012),(997,20804280373),(999,35738154868756),(1000,981901280825409620),(1002,572008835561726014),(1004,1477237858892283912),(1006,139654017433777),(1034,21475369020),(1035,1540287703718486098),(1036,12618036870511105556559),(1037,2892057),(1038,154487894032476),(1039,563003286044188725),(1040,6936804533563372576901),(1041,1720444885033271358),(1042,414377899525832712),(1043,188022797295701),(1044,114860497212369227316109380),(1045,9408893426020367302818),(1046,38386973864503724162400276),(1047,154487692648518),(1048,51682885550088),(1049,53332152991752),(1050,188022998622278),(1051,1387155418501259314),(1052,169330495422517),(1053,3383639),(1054,2810185),(1055,56631157776425),(1056,3383607),(1057,2547993),(1058,4161183764),(1059,5704761397),(1060,210015244755041),(1061,3416445),(1062,3121505),(1063,1720444884832018494),(1064,846779546632364201),(1065,2810137),(1066,51682885648401),(1067,194072325898302),(1068,188574767759422),(1069,188022797295667),(1070,20804255797),(1071,1153061709319864540),(1072,1531274456680013844),(1073,3383679),(1074,1843235),(1075,69824827531326),(1076,37783433363966486458892368),(1077,1387141674136125469),(1078,1387154319325175837),(1079,436895897662758920),(1080,140204713017564),(1081,8707854093673433104436),(1082,141304223498304),(1083,141295566454848),(1084,8633945523490613698722),(1085,1148557007965921468),(1086,463921344993206292),(1087,563000535318659117),(1088,141304357945408),(1089,141295700901952),(1090,1153061709319733436),(1091,1148557007965921461),(1092,3210102802481974493222),(1093,1950091627557437476),(1094,210562987049040),(1095,1544781406935744532),(1096,3121461),(1097,12654934865557425012774),(1098,20670226467),(1099,3416405),(1100,2892117),(1101,128105990062120),(1102,436900847076171858),(1103,3514721),(1104,194068164886588),(1105,2629941),(1106,1724931989905834064),(1107,3449173),(1108,14094852773213029253207),(1109,1153060609605738557),(1110,1153061709319864508),(1111,1333122667527872550),(1112,2810177),(1113,1148557008301686972),(1114,2629943),(1115,571992890159792166),(1116,1711436584052219964),(1117,633901773896568260375270129685),(1118,1387155418031472676),(1119,169330495365156),(1120,16576921686),(1121,3137905),(1122,3023207),(1123,210562785665106),(1124,8560118012050282979464),(1125,226505905651792),(1126,2150158270771006118241827568320546),(1127,846777897163399315),(1128,8633945525140149616802),(1129,235851553103957),(1130,15384967400829514850324),(1131,9445872513898734067869),(1132,633901773306272447823716139170),(1133,175934678769712),(1134,3579091732649453535280),(1135,1053947328648847525),(1136,3416373),(1137,828761849185149061),(1138,2793781),(1139,1535756613347213332),(1140,51682885672968),(1141,187473242849360),(1142,3137857),(1143,3579082728199984545812),(1144,3514709),(1145,140204712984760),(1146,1153056760107802793),(1147,1044936279962443912),(1148,887308094182588581),(1149,3383655),(1150,1720444883154198590),(1151,9335052421375286984858),(1152,1044959372659425413),(1153,17614360195764927671581866039235985412),(1154,70126220762169645747732615),(1155,9445872513899069612189),(1156,14094852773211955454014),(1157,1589840493759094846),(1158,38388006945228844958466096),(1159,170978420703292),(1160,1391681012522254396),(1161,175926223011881),(1162,162730942472230),(1163,193520556761168),(1164,1044959373397991630),(1165,1396185707835703334),(1166,1157541660923166784),(1167,571992890830897190),(1168,3547156),(1169,1387154318989631508),(1170,1878091758349754388),(1171,10921215642752396894246),(1172,3547433),(1173,3449175),(1174,3137879),(1175,1724930340168548422),(1176,38387896201704660659650625),(1177,175930383802416),(1178,3449161),(1179,3481897),(1180,468427693735067656),(1181,9445881522749001547998),(1182,3137847),(1183,9334917296341484306460),(1184,468400752277372936),(1185,9445881522749001416894),(1186,15053020599039849799746),(1187,9298212983020935807172),(1188,76171071437359852419358856),(1189,4686036005155297280085),(1190,636377653311083267420805570729),(1191,9335106447525834768546),(1192,3449129),(1193,193520556793941),(1194,1720444885033271361),(1195,235851754487888),(1196,1878069772278267964),(1197,4612235510914550038588),(1198,4612235510914415722556),(1199,27716370470),(1200,169328817643556),(1201,1878069772278399036),(1202,196819494387791),(1203,170430946590758),(1204,2793801),(1205,1044959370243580068),(1206,193522570109008),(1207,2547732),(1208,1139538264241840292),(1209,8523522101),(1210,170428463489062),(1211,869295895300423853),(1212,1062977070576345257),(1213,4686022487209388245054),(1214,4685909895568966680641),(1215,2695479),(1216,13208364209916567248966),(1217,123615801299355078483943430),(1218,3547447),(1219,95668787273862),(1220,109413085282471),(1221,1044959372122824868),(1222,3514711),(1223,2810167),(1224,35738289045542),(1225,1333101226581344264),(1226,1396185707835727910),(1227,9335160511064878760114),(1228,12544222866021097578525),(1229,1720444882952634419),(1230,23623114846),(1231,4612172460519632535612),(1232,20804182054),(1233,3579091739246523301948),(1234,117661570228358),(1235,436900847076171846),(1236,127558517104804),(1237,2398355985748044693524),(1238,23623114844),(1239,15237506058024617959494),(1240,15034122327),(1241,1148555905367113890),(1242,35738154827796),(1243,4612235516959917588540),(1244,193520556818449),(1245,29058301960),(1246,5192876272810894574414864539975825),(1247,423386199231971366),(1248,423386198426689574),(1249,1531292598621872157),(1250,227055460081726),(1251,9445881521099733065823),(1252,5192928278684144909916849378164881),(1253,1720444884832018526),(1254,633901773896631326170330546338),(1255,175933739245628),(1256,3514697),(1257,2695465),(1258,4161060872),(1259,423388948346871828),(1260,1724939137402404912),(1261,1130506872912519316),(1262,140753059504312),(1263,98966516178965),(1264,15503769766),(1265,53332488372262),(1266,114860497212360430753120276),(1267,1535784652907249672),(1268,619044376919506660841263349906),(1269,9445602263833211363488),(1270,139654017376430),(1271,15385147558010427047996),(1272,70730683680981960566825122),(1273,1477234008789426184),(1274,180326417088553),(1275,869298644079460476),(1276,3023201),(1277,4686035991410395021341),(1278,9445872513899069669533),(1279,2793783),(1280,8633945525139679756445),(1281,127558515990565),(1282,421967748591690494828737884567720993898500),(1283,436899747094626324),(1284,2793753),(1285,2531609),(1286,572013783364050982),(1287,2433305),(1288,202317321011248),(1289,69824693149749),(1290,227057674731585),(1291,14094852773212156780609),(1292,154487222845510),(1293,170980367065173),(1294,47834460635156),(1295,391858252256002086),(1296,140753998643369),(1297,17181761720),(1298,2793492),(1299,50583239802900),(1301,14362091605),(1302,77379554359467531004412061),(1303,35738289045524),(1304,20804280358),(1305,468418346409426952),(1306,106398017173118718021640212),(1307,9445881522749001547966),(1308,609136625549358436973200851078),(1309,20805312550),(1310,1265540635704983572),(1311,108211478896886720403914790),(1312,18790645765),(1313,1544791851490902024),(1314,18790916101),(1315,139652271947862),(1316,1855543526596149296),(1317,1144031961552789599),(1318,127008694083768),(1319,14020088513048594579485),(1320,69827377684565),(1321,1035944471051493460),(1322,9076843046387410083975),(1323,9445881518900173889726),(1324,1022420481855627428),(1325,1477288986652835848),(1326,1022418282630906004),(1327,77380661420849018577494191),(1328,9445602261633180622909),(1329,1143993478645424169),(1330,3837386685927465140262),(1331,628938225310309560297017819174),(1332,4685968442362645954608),(1333,1134986279256465449),(1334,954842291477291049),(1335,3547144),(1336,18791178269),(1337,1010197459362789713817104908354),(1338,572010485097603134),(1339,20804255763),(1340,1585336894333083733),(1341,633902378470275646622342504654),(1342,18791178259),(1343,20804427838),(1344,50583239639060),(1345,846776247694557221),(1346,1153060607593251003),(1347,68725987008597),(1348,210015244632161),(1349,4612235510914549817373),(1350,9445881522749269713084),(1351,122406174359337265258348548),(1352,170427658084359),(1353,1144034165945630846),(1354,1657454962383061072),(1355,911201249575474210252008521808),(1356,1860056472005386305),(1357,18790817799),(1358,202317321011280),(1359,2293801),(1360,35738289143828),(1361,1585335794821406800),(1362,208924121587772),(1363,1711436584052031547),(1364,1720444884831576111),(1366,20804149295),(1367,15237506058024618049574),(1368,14020966716625669070893),(1369,1711436584052072507),(1370,13208337187768711766095),(1371,869298644079050780),(1373,168797668150216573936684183447023231483908),(1374,77380587498732848476881044),(1375,210015244607582),(1376,175934544551998),(1377,1477237857751449641),(1378,14094897809208564785231),(1379,21476384833),(1380,18790817812),(1381,175930249584699),(1382,1396143375027314697),(1383,3837138962656104972296),(1384,8117535783463230546077),(1385,1720444884026376251),(1386,2891784),(1387,981902380337037398),(1388,238048629997628),(1389,56631359103017),(1390,1589840494832894014),(1391,1265568675265019912),(1392,10920940922624901677064),(1393,9445602263833815416895),(1394,170982581968993),(1395,1477288986652753928),(1396,2941239),(1397,197366498344998),(1398,122408425186410819356295234),(1399,119688342092277903713206338),(1400,1878047779361161236),(1402,140204713017532),(1403,53332622835720),(1404,1585335794821480533),(1405,1153056760309465214),(1406,103366442524835),(1407,436900846270316552),(1408,959366236432547868),(1409,7121271974300132548756),(1410,869295895300300828),(1411,123323420585954960334340162),(1413,5132058759699407531524040141357188),(1414,74357498236005667501834374),(1415,69825297129520),(1416,56629211299881),(1417,3579091739247865643028),(1418,131407076245695),(1419,4686022494356415168604),(1420,1720444885033402462),(1421,572017632325673008),(1422,2293767),(1425,950360688592978068),(1426,1396172513696170031),(1427,421967749342159459622477478531063248732164),(1428,193520556703823),(1429,9076870068535266394238),(1430,1148548762434330850),(1431,14020088513050138124341),(1432,38388006945228844958449744),(1433,1914090322020597840),(1434,188024743510103),(1435,9408979023553499766974),(1436,2539555),(1437,1720444883556876350),(1438,1720444883556900929),(1439,4058752123909836505136),(1440,4612122919274464075836),(1442,9334921799940239065116),(1443,135805256892580),(1444,626464158657640977000998150292),(1445,9076870068535266394209),(1446,188023401332823),(1447,15839584452),(1448,15503753325),(1449,15503040581),(1450,15385624957713340080188),(1451,1148557007496159389),(1452,15973802081),(1453,33249297426094277889024070),(1454,5192876272810820796447418223927441),(1455,38387896264764402701156432),(1456,140203303641272),(1457,9408965512753543913662),(1458,1855540226450571272),(1459,1544804499364569182),(1460,436900847076204631),(1461,68725987041367),(1462,68725986926652),(1463,14093884498193632993367),(1465,3355779110),(1466,1126035162276708530),(1467,169328817643540),(1468,15034138709),(1469,1139538264241643693),(1470,7268863942938726662278),(1471,1148553160480530613),(1472,18790916125),(1476,15503056993),(1481,1139548159779184797),(1482,846777897163497620),(1483,11363577188362316300317),(1485,9445872506202152771741),(1486,9445872513898734166173),(1487,869298094323605652),(1488,1787953244006555652),(1490,9445881522747591794845),(1491,29058670642)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596745,get4 s2596745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x285a077c54f07ad 0x2ce44c284030e26 0x17443bd80f10eaa 0x1d9c03c877700c2) (w 0x10a2030c38f10ca 0x1144240407986aa 0x3ce333881481e3 0x18603083ef0ec5)) (q (w 0x1d7a07ac4170d31 0x18606f8061112a 0x125201ac0350601 0xba434340df85d2) (w 0x12561748688871f 0x33a174c2e90cdd 0x175413f40cf86da 0x19be2ad8b7e84ff))) (q (q (w 0x2d8a343c55d1695 0x15f454646898ab6 0x1bc62ea86f08d33 0x29ea36bc4e10dad) (w 0x71443f472f8ac6 0xdee230837a8e9b 0x25f2069c4dd01a5 0x151c264475188a2)) (q (w 0x174434c44c5898a 0xdee1c9837a8993 0x1d5620684150679 0x2260308089151d) (w 0x16ac55e854f0939 0x28c143843f0b4e 0x1d7e24a86ea893b 0x24ea3b1c9e7078d)))) (q (q (q (w 0x10ec39b47678ba6 0x15fc21888d68ed7 0x1dee1b285aa8eef 0x1c76420883b0e39) (w 0x21961858a19015d 0xed41f0487f80ae 0x214c41348958616 0x8b410a4853815a)) (q (w 0x259c259497d8456 0x285e18584b092cf 0x862514c30b07c1 0x5ec0834a7b83d2) (w 0x292e22c8a4a820f 0x16ee2de85bb0ab1 0x16f623282ad1211 0x5400780190dd9))) (q (q (w 0x174449d46ed8e52 0x6640d085328e53 0x14cc0bf86d68333 0x22344e54a8d8a56) (w 0x27664ec85b6911b 0x2a3e2bc845b0b61 0x20da555c45d07bd 0x13ec2d1483783c6)) (q (w 0x154e2a983d69573 0x2bce24283550901 0x1be21abc06106ad 0x18448146f980c2) (w 0x179e03085e69207 0x17a22f9c0610be5 0x1842f745e980c2 0x190603086408bdf))))) (q (q (q (q (w 0x18f2321c0610c85 0x1842f6463d80c2 0x181603086048bdb 0x1f0a0b2c06102c9) (w 0x18446647c380c2 0x70603081c0919b 0x2aea134c06104d1 0x1840034abb80c2)) (q (w 0x2c260308b26800f 0x1bda1bcc06106f1 0x1844c146f780c2 0x1860308a049307) (w 0xafa502c3911199 0x266c4d542bf873a 0x4b258fc2a108b2 0x1ab2590c5ef0c5a))) (q (q (w 0x3240704b278c76 0x21c05b80e08193 0x185435480c900f2 0x2bcc1ba833d0c72) (w 0x186c2718481090a 0x1e6335889f0cca 0x1e205bc5ef0c81 0x15ec58f82bd000a)) (q (w 0x16dc41188fd0b6a 0xcf203cc4590542 0x2b6438940c99306 0x1e6150807901c3) (w 0xdd608285ef0c4d 0x14ca30ac55b0e51 0x157440448fd873a 0x2344294ad98ab6)))) (q (q (q (w 0x3c00a86da963f 0xcf236dc7fd0032 0xc141964b398be6 0x28045164b438722) (w 0x86429f84b2945b 0x25d25a5c98511f6 0x4a428782ab0c6a 0x1dee1b1877a8a1f)) (q (w 0x2d8e0ac802902a5 0x2dc6049808b0e79 0x6560ca819301b1 0x10924f8c0f913e1) (w 0xdd231cc6390d52 0x1aa60fb81f90046 0x2dfe0b381710515 0x15940998319098d))) (q (q (w 0x113c22486849707 0x2e1e1298b96970b 0x288a5c5c2f51671 0x1a6a5c6c2cb0592) (w 0x1692235c28f08d6 0x12825c7c4e909de 0xd1424f8035806a 0x23325c8c4ed09d2)) (q (w 0x274c0a44b97849e 0x10e02189a493a7 0x13ac26180450981 0xe3c342404589da) (w 0xd2c23a8afa871f 0x48c4ba4b99869e 0x86a5d4c9851747 0x15cc4274bab8246)))))) (q (q (q (q (q (w 0x2ebe09189d4975b 0x15cc282863510b9 0x156c3d388110c6b 0x1374250856f021e) (w 0xb2414784ed09d2 0x2e3c4068b8d100a 0x2eaa163c2cb058e 0x48c48a862f1082)) (q (w 0x20141638791051e 0x11f2163c1b9171a 0x159c25042c988b2 0x13b4274814301fe) (w 0x1972165c79109a2 0x48c1654b8d88b2 0x23f2165c7910372 0x176436d88110a0a))) (q (q (w 0xb2c49486e90bc6 0xd3c1a583450372 0x2e42165c79109a2 0xe745c64bb187de) (w 0x13d44664b8d8372 0x1e442688b8c9767 0xbf448a4b8d8a0a 0x141426882fd896e)) (q (w 0x1fcc1858356976b 0x6e45c687fd07e2 0xd5e3c887d309be 0x7e426fc53f142d) (w 0x1a6c348865111f6 0x1f9c1d680950792 0x102c5c782450866 0x1f4e27784e90b46)))) (q (q (q (w 0x23f41ce84830dcd 0xd2c1a286db08a2 0x13443e9840b069e 0x13bc27485a30a0a) (w 0xfbc22144838e8e 0x1e9c2418ad707e2 0x2e3c140827b0b46 0x13bc0dc8357101a)) (q (w 0x13a41a7834b068a 0x171a1abc2cb0f22 0x1f4e40884838ab6 0x13ac27782cb06ae) (w 0x176424142cb858e 0x20344fb8b8e86af 0x184c28e448382e6 0x13ac16383568a3b))) (q (q (w 0xc2c19642c789de 0x127c5d882f30fe6 0x27de27684e909ba 0xe8429986e1126a) (w 0x1bb40dc8505099e 0xd141a7834b03b6 0xb1e16388110596 0xb2e16384d71009)) (q (w 0x1a1c4d283f10ff9 0x13ac16584c1008a 0x20142ae84ed0696 0x218c2de42c7858e) (w 0x15c52d42cb9076 0x1bb601983008b7b 0x127a52dc045130d 0x5b45c6c4a111f2))))) (q (q (q (q (w 0x130a5dbc4ed09d2 0x158459b4a5b94b6 0x2c3e2288b0e9773 0x7725ddc66d1265) (w 0x2ef6163817302da 0x13a44bc4bbf89b2 0x2efc343497989da 0x2efe27684eb0ffa)) (q (w 0x26925e0ca7f07c1 0x1142608bc387e2 0xd2c275855d09b6 0x1165df8bbd09da) (w 0x28da5dec9790f4d 0x5cc27585d10566 0x2efe2ad82c702ea 0x2efc40682551779))) (q (q (w 0x27da5dec2c70f76 0x19a449a839d099e 0x20140dc8bbd0586 0x11616387bb008a) (w 0x171a5dec09310a5 0x1143fe85d70566 0x5d40b984eb09de 0x2e42022c55b058e)) (q (w 0x2c3c3f94bbf87e6 0x2efc3fe8b9107de 0x204416387bb0372 0x228c15d4045808a) (w 0x2c3e20b83ea9147 0x28fa5e2c2591199 0x1140ee4a3f8626 0x116163817302da)))) (q (q (q (w 0x5b402284dd03b9 0x18f2022c173058e 0x111c41f416d8c4a 0x20fe2a5820a858f) (w 0x23325e3c0570291 0x7d41614bc98a12 0x13b427484a09797 0x171c16282b2979b)) (q (w 0x13ac0ba81730ab6 0x296a0bac4ef171e 0x8945db42c58aba 0x1fca5e7c48314b7) (w 0x29c43a34bd187e2 0x1ff4219843b0fce 0x19ac306889f135a 0x2e3c12282bd0cd2))) (q (q (w 0x13bc27485a30816 0x20445e787bb0536 0xb120bac80d02ea 0x5ce276817309d6) (w 0x2172162c22114b5 0xa6c3e9490f921e 0x1f4e27584ef051e 0x88c3d38255121e)) (q (w 0x5d60ba82c50f76 0x245252dc84110b9 0x724160866912a2 0x5cc4028123179f) (w 0x1eec3e981750f22 0x18240564173858a 0x1fcc1858505135e 0x157c04584cf1022))))))) (q (q (q (q (q (q (w 0x15bc3a388050ab6 0x2e3c14087a713ba 0x5d60b9880d0906 0x2dbc386892b1699) (w 0x1fcc2828451058b 0x15bc2ad855f1022 0x13b434388050907 0x5d60ba817309d6)) (q (w 0x5d45a6cbbf0ff9 0x204422887f282eb 0x102c2ad855f1346 0x2e3c2d1856f048a) (w 0x1f4c0b984e909de 0x20320bac1750f76 0x1a1c40281750906 0x2d340b984eb09da))) (q (q (w 0x203428282c482e7 0x176440884510bbe 0x13b42758687100a 0x5d60b985e30ffa) (w 0x5d4162cbb10fe5 0x216c38a85b682eb 0x1414228829b0806 0x13ac34388050907)) (q (w 0x1eec2e8881109da 0x5cc2ee87fd02ea 0x268e0e288cc8fa7 0x18d2162c7d30589) (w 0x274c56146358536 0x1fcc1ce830b00ae 0x5d43dd81c907de 0x1e4407f8b9109a2)))) (q (q (q (w 0x2cb44028979179a 0x175c3fe84ed09d6 0x77c44547d382e6 0x27dc07f85590d02) (w 0x127c5db8bcd07a2 0x2c3c3f3839d099e 0x13bc3e987a704aa 0x20340ba87bb09d2)) (q (w 0x13ac5968805058a 0x5cc2eb87fd09da 0xfcc2f247d38ab6 0x2e44162817502e6) (w 0xa6430041738fa6 0xb1612a81e102eb 0xf4c30589250949 0xd1423c84430166))) (q (q (w 0xd1627684e9069e 0x1fcc16e846b10c1 0xfcc1f8848d0fce 0x1e4402b83450ffa) (w 0x5cc022808b09ba 0x13a42d1840b048a 0x1e9c140874709de 0x1162ef8b8f04f6)) (q (w 0x2dbc386893513e9 0xf641858b990a0a 0x135c40284dd0f22 0x114406817308f2) (w 0xd5c1478bae868b 0x252a1a7c4eb09de 0xd3c408850508b2 0x1fcc1f787e700ae))))) (q (q (q (q (w 0x1e44022880d068a 0x5cc26b880509ba 0xb1e1638afa868b 0xb1c1a7c1231419) (w 0xfcc1f887e70fe6 0x13743c883450ffa 0xb1e0b984d7100a 0x20443f981230439)) (q (w 0x1334163855b0abe 0x13743c88045101a 0x159c0b984d7100a 0x1164446404582e6) (w 0x5cc26e8790843b 0xd1622c8810858f 0x237414785670b8d 0x7240b984eb09de))) (q (q (w 0x1eec1ce855b058e 0x159c57d446b808a 0x156c2d6846b088e 0xd144ab446b82e6) (w 0x201428288fd0dce 0xb1c0e48173099a 0x20441ce80450f76 0xd160b984d708d6)) (q (w 0x1fca235c1ad0581 0xfcc1f887e711d2 0xb1c02b83450ffa 0x13bc2eb856889d3) (w 0xd2e1a287fd0696 0x2ed2275c9af0c11 0x1eec0e4830b0246 0xd2c40882c7008a)))) (q (q (q (w 0x13a422384d7100a 0xd143fe8bd102e6 0xb1e31882c2808b 0x21641a2c85b0e29) (w 0x272a1a5c29b12aa 0x1b2c50b44e9925e 0x272c274870d0a7a 0x112274c30b0a0a)) (q (w 0x26b2022c1730ada 0x24f45d6417380fa 0x2eb447682ba89db 0x9140fc44ef8542) (w 0x1c5622883e28c63 0x7da3a3c0831671 0x240c25a479183c6 0x1eee02b83348f4f))) (q (q (w 0x1f4e31e81210bd1 0x1204242840f1289 0x15dc12785908fcf 0x272a3fec8cd0fe7) (w 0x71415d48058ae6 0x251424242bb84b2 0x14cc0bf852a901b 0x222e20a88cc9023)) (q (w 0x1a8246ec1bf1199 0x26b2350c03d0076 0x181431448e98816 0xd561aa85349207) (w 0x24961b983770659 0x1902481c9030259 0x4b2497c29f052a 0x10ec5cd493d8c52)))))) (q (q (q (q (q (w 0x14dc259494b8bc2 0x255e28289cb12ab 0x20ec229885b0dfd 0x274e0958a3e92f3) (w 0x27de0cf81a30965 0x2662506c1850a69 0x194444b8b870a82 0xdf41b98532942f)) (q (w 0x17cc18983e086e7 0x201c5d2880886fb 0x109a51fc7f90e86 0x24fa31dc63b0d5a) (w 0xfc0a246ad84f6 0x16ca49fc04907c2 0x8bc06e4afb8536 0x7040318293057a))) (q (q (w 0x41c0a340638376 0xc8c05740dd828a 0x41e1d683cb07c2 0x6ee13381650cc1) (w 0x8be17b83051671 0x99e13d85e105bd 0x198627384e50dd5 0x2d36080825103f9)) (q (w 0xe3a153c57b054d 0x18f21c7c3050616 0x1ed25b7c1c3037a 0x93c3c8476b8ed6) (w 0xa4c14e863c8f23 0x1fec21d8744971f 0xbd4186822e9723 0x2e6622987fe845f)))) (q (q (q (w 0xfe431d835b06a9 0x16bc3af435586e6 0xdce10c82170246 0xcc2213c3f9084d) (w 0xf823afc30d009a 0x16bc3754ba5861a 0x158428987668b5f 0x7a42d78a769763)) (q (w 0x2ed627d81188b5f 0x20aa5dbc1c90a69 0x1140bb482b808a 0x1bc602286f082ef) (w 0xa222fac0450be9 0x1141384289808a 0x251e022894684e3 0x2802468c04511a1))) (q (q (w 0x1143794a01808a 0x237e02288de8de7 0x253a367c0450d9d 0x1144de494f808a) (w 0x3e022800e937b 0x23624e4c0451391 0x1140ec48d9808a 0x56022801483b3)) (q (w 0x1cea00cc0450031 0x11415b473b808a 0x2d760228b5c856f 0x21e24e6c0451399) (w 0x1145164879808a 0x11602289f0945b 0x27c62bb81e70dd5 0x19025dfc00f0dc9))))) (q (q (q (q (w 0x17b41324bcd852e 0x2f4615188cc84cb 0x20aa5e9c0190d85 0x545df4bd584ee) (w 0x7544154bd78032 0x292a5ecc2d905be 0x7ac43c4bdb87b2 0x2bf4109820d0de2)) (q (w 0x6435746f184f6 0x21e416e4bdd801e 0x1a3c43c4bdf9056 0x9542cb426784ce) (w 0x21e629d81f68d1f 0x2f4a5f0c4d90869 0x19025e9c00f002a 0x1cca5f1c24704a2))) (q (q (w 0x24c3d04be584b6 0x21e643c859297cf 0x2fa607d80f7041d 0x22125f5cac71165) (w 0x43c5f04bed8512 0x9b413e8bde97df 0x2fb213ec5db17b2 0xa1c5ca4bdf8ba6)) (q (w 0x28dc1c58474972b 0x10c435f4bed9286 0x6400a801a97e3 0x6342d54bf3801e) (w 0x2f7600a8bdc97eb 0xdd6012825106e9 0x14ca5fbc4190e95 0x67c09645098a12)))) (q (q (q (w 0x2fee53d8a7717f3 0xdfe13d89db06fd 0x2e2a133cafd04cd 0x2442f949db85ee) (w 0x14342d94b8b810a 0x10d6087843497fb 0x131a5ffc1810209 0x300626d8a399472)) (q (w 0x2d82601c9ed0985 0x27e42994c0589ba 0x3026046874a980f 0x18ea605c08d0e81) (w 0x2c143ab4c0d86b2 0x22162e88884960b 0x5624fec5dd13f9 0x1adc1014c0f8086))) (q (q (w 0x304620b83c9112e 0x1e8a609c4db13b9 0x2e264e585b11712 0xf2a60ac10b0cf5) (w 0x28941e54c1780ea 0x224c1f04a25875a 0x114420188269833 0x306e4c681068807)) (q (w 0x195432d88970c22 0xba6174893c983b 0x24f61bd830516c9 0x5da60fc4fb02ed) (w 0x253c4288a590cf6 0x6960ab815b034a 0x2cb2428c0e505a9 0x17ca610c4db0a26)))))))) (q (q (q (q (q (q (q (w 0x206640c833d13a6 0x12840c983650a01 0x1d6425041938946 0x308e33686e893a7) (w 0x69244cc89901e1 0xcf20d2c10f11ee 0x24b442748f79716 0x1434590492d9452)) (q (w 0x2bc5d285b300a2 0x1a44309883b10c6 0x26ec3534c258d36 0xe4c02588f69377) (w 0xcb419884210826 0x14ec61248f7878e 0xa6c53b82170436 0x1282612c69b130a))) (q (q (w 0x125c21a85f50ede 0x84a21ac10f09ba 0x43c26e8a5d0326 0x128401987588327) (w 0xdc36440338946 0x26c230845b13b6 0x307453b83cb11c6 0xa6c61287430696)) (q (w 0x201c40487b70636 0xc6e03f8005075a 0x46c0ab8047015d 0x1a8c30986d1096a) (w 0xc6c18583e10d4e 0x1fc087813b075a 0x296447a82450bc6 0xcc2a385550926)))) (q (q (q (w 0x43c26e8c050326 0x83a0c9c3c3086a 0xc6e2a3854b0066 0x23d41fa85dd0325) (w 0xf0c26e810f0636 0x174447a419387b2 0x4240bb44358ab6 0x151e106821303d6)) (q (w 0x1a84058475984e2 0xc4c09588928edf 0xeb43aa8abb06fa 0x103420a8091010a) (w 0x1edc2ec880886fb 0x238e2798bb29127 0x1eaa5d9ca551801 0x64c3d48c0514a2))) (q (q (w 0x30a661182c0984f 0x1ea46138a870f41 0x173c3d54c278326 0x30160c98c051857) (w 0x2d645a785031529 0x30be1e280ac985b 0xf2a618c4030f2d 0xdf61d683c706fa)) (q (w 0x11f44eb8b8b1289 0x2d6c188837d185e 0x255c54785370256 0x1c443d187c71712) (w 0x184c44b86d10d6a 0x1a8c41d898d1826 0x209c2ef86a70d3e 0x23cc3d584511862))))) (q (q (q (q (w 0x162460287a109ba 0x64e0c98005184e 0x1d61e5801f00e9 0xf2a0d0c1a10b65) (w 0x2c821bec3ad184a 0xe8c49241998332 0x73423543a3860a 0x6fc160492580aa)) (q (w 0x3016111819296b7 0x290e5d2830d1485 0x2e2c19e830507c9 0x2c821f2c3ad1486) (w 0x2b7c0584a438076 0x19dc34888f695bf 0xcf418283a3138a 0xf141f2804b1716))) (q (q (w 0xe8e2098421075a 0xca44ed8ab50331 0x1b4437180af0096 0xf8435386a30c26) (w 0xeb451282f7045e 0x86c10b853f10a6 0x104c1d18c1d14ee 0xe8e18089468333)) (q (w 0xa220ccc2990331 0x22cc05c87290366 0x111c43387ab0ab6 0x1ea420587a10ea6) (w 0x1411287970332 0x4ec0c98c0513be 0x1eac3328bea91ef 0x1e8447b87d5138a)))) (q (q (q (w 0x1e5c0cc87a90816 0x4ec0028193044a 0x24b41be48f7980a 0x30741d682170a76) (w 0x18dc53b822e86fb 0xdf417a863b183a 0xdf61fc819908c2 0x1ca4230c1b31399)) (q (w 0x156c31bc57d0172 0x1d4c223837d0f56 0x6643d485dd0816 0x1e5c47b88530f42) (w 0x4ec0028193044a 0x8943cb8299180a 0x1e6a0cccc050326 0xf8408d830313c2))) (q (q (w 0x1a444c2883b0436 0x125c2b4437d8d36 0xe9c1d289470a9a 0x249438c43a58bae) (w 0xe963d583a5074f 0x1242073c0e7074d 0xe963d585d7074a 0x6e4023806d0e31)) (q (w 0xb04058885501c6 0x1a9c33286090c42 0x111c2448827138a 0x1a0c514406d875a) (w 0x17143d1879b0a06 0xe9e2a68493092e 0xbcc1d28439128d 0x1b41be8589078e)))))) (q (q (q (q (q (w 0x1e5c26e83ad01ce 0x6cc5ef43a5844a 0x1ea44a187670876 0x39c03683a7074a) (w 0x1e5c3a983ad13be 0x1eac2eb855b044a 0xeb4433837d0792 0x66460287a10326)) (q (w 0x64c11287970532 0xfc590406d980a 0x23ec10d83e11032 0x24433288411076) (w 0x2a8415e8197010a 0x15f42d382450512 0x10343d487350ad6 0x102c20b8419082a))) (q (q (w 0x1eac3a98005075a 0x8943cb806d0806 0x1004602813b0326 0x1e5c14c806d075a) (w 0x1b60c98c05044a 0x1374087831b11e9 0x14442b0876681cf 0x6660f581768327)) (q (w 0xca1bec3fd0885 0x39a1d2cb9f14b2 0x137c10b40e78446 0x1a9c35189850da2) (w 0xa3c28183a79452 0x12262ad80b90e52 0x124e215843717ad 0x2ba2e2c1bf0c79)))) (q (q (q (w 0x140c26246218096 0x206660e885c898b 0x2156085896b02a9 0x41a47bc85b03f1) (w 0x193c41d861111e2 0x24c41c81078c8e 0x24b60368255124b 0x204c433c29b10cd)) (q (w 0x10024b5c5d7125a 0x282c0564ab5882e 0x2fae4728b86973f 0x7e241ec83d0659) (w 0x7cc0f08be7020e 0x2f9e036825512d6 0x862602c3c10c3d 0x2ad45f34c258236))) (q (q (w 0x114c4294ab5875a 0x1ffc613c09317cf 0x1b455a896b185f 0x175c52887be92d7) (w 0x29444004ab58bc6 0x25ac55a87b50bb2 0xc2c4d78b64956b 0x142c4664b658a0a)) (q (w 0x108420988cc9863 0x41401280749867 0x21da012c5ed0c46 0x205a03ac96b156a) (w 0x14aa325c39d0c96 0x14dc3414ab596a6 0x1a0e274830b102e 0x30425a9c50508a2))))) (q (q (q (q (w 0x214a608c093075a 0x24c608888308a2 0x1d603a896b00da 0xb1a4b5cba1171d) (w 0x20e25d0c055039a 0xab42dc4c35848a 0x1194413898d0e22 0x30de1d68a268b73)) (q (w 0x21043e54c398126 0x24c3e5c0ad0c12 0x8640cf80249877 0x93c12f88bf10ba) (w 0x7844928107183a 0x1b4049813b075a 0x1ac41ac8426804b 0x190c5138a2510a6))) (q (q (w 0x91c60e885d052e 0x1ef4492825304a2 0xeb423c8093004a 0x30443da402580da) (w 0x109e012806d125a 0x94412382971115 0x211c51383770892 0x24c50e8853124a)) (q (w 0x109c3ff87d70f7a 0x9603683ad004a 0x300213ec0e904f9 0x307430b44278aba) (w 0x2b8c42e461783c2 0x1ac64928c1d048a 0x1b430bc0930c2d 0x1ac604986b09117)))) (q (q (q (w 0x2024496c30b1439 0x137460983f516c2 0x24c11283d90786 0x9403a806d1116) (w 0xc4c1888b38804b 0xc4618184c480eb 0x13162298a1b0dfd 0xf22384c709104d)) (q (w 0x22f2445c3cb181a 0xdd604981f906ea 0x2f7a50dc2911799 0x74446c4ae38876) (w 0x2f7e2328852979b 0x7845c38a0b0d2d 0x190c12888389803 0x1d54148829711c2))) (q (q (w 0x113c4238a270c16 0x30ec0364755815a 0x6060c081ba981b 0x162443b88671001) (w 0x6ee01285d10bba 0x940dd85d117b5 0x6ee35a8916804b 0x2ef2433c9ed16b1)) (q (w 0x18ea012c06d004a 0xcb41e3863b8732 0x1a0a5edc6910cee 0x24c49646838a0a) (w 0x30fe14485a6987b 0x1212455c8ab03f1 0x2892620c52b13f2 0x3fc2a684a305e6))))))) (q (q (q (q (q (q (w 0x91426e88bf0b4e 0x24c21d8925020e 0x1d52512cc010e96 0x2ef40498005075a) (w 0x1d5451288008eab 0x2fc62208bf0944b 0x231e22888c71511 0x46c02380ff080d)) (q (w 0x194410c80af117e 0xf7c35389850c26 0x101e0f08093075a 0x30d2515c3d91455) (w 0x102c35385a70ca2 0x24c1d689d707be 0x172414788469887 0x15f42ad8c43088e))) (q (q (w 0x1b42328406988b 0x1ac41228bcc988f 0x1224492840b0efa 0x24c01283ad10fa) (w 0x12243df46b180da 0x111c1d68c470d62 0x2022244c06d080e 0x30e4232840b1166)) (q (w 0x12243fc8925048a 0x304c0368a2b080e 0x3fc38d4407804a 0x169c45f88970a9a) (w 0x102c44d81070d3e 0x24c1d6887d1452 0x9409d8925048a 0x12260368407044a)))) (q (q (q (w 0x25c421380090601 0x86407f811b17c2 0x307424b86b1917e 0x12243db84db020e) (w 0x78404983d90786 0x101e0368407044a 0x2362244c8ab10f9 0x288c3fc41a7834e)) (q (w 0x226e14089fc8e37 0x130a455c8e70791 0xf22473c51513d6 0x20aa44cc3ad1132) (w 0x2f862e48bcd84fe 0x15f42e3838b1285 0x172411d85589873 0x1afc0bb83fd07fe))) (q (q (w 0x22b426485a709f6 0x22b62ad857d0eae 0x2d4e3d18b530f41 0x2c32352c1230d49) (w 0x173c44147718ee2 0x1b8c47e4c478b12 0x206604988189893 0x22fc309813d015d)) (q (w 0x209c08389bf0d4e 0x312e04983ad03c2 0x27824ddc9bb104d 0x313e1818c4d8236) (w 0x190c05783730c11 0x86445f8101027a 0x307408382a50556 0x24c1d681e11032))))) (q (q (q (q (w 0xaac1748542827b 0x1c242b8898d0076 0x310c41389bb137e 0xba60f08093075a) (w 0x2f7209ec13d1895 0x11944dd43738856 0x1c2617189da8a87 0x130c0d581b305b5)) (q (w 0x160427d817713d6 0xa044fe80e91296 0x125c05f875313be 0x150a4f5c5df09ae) (w 0x27ae4f5854380ae 0x902621c08d17bd 0x15442be87ab04f6 0xa0413d89de98a3))) (q (q (w 0x10c461c8bd698a7 0x1eac3a989df1056 0x2fc24d821298ab 0xda427d8c550442) (w 0x31442ef85a70b4a 0x2f5a1b4cc5300fe 0xda45f34c5187fa 0x2f9a629cc270b9e)) (q (w 0x1eac13d824100fe 0x314c2a5855b184e 0xc0c50e454b8b9e 0x46c091880913c2) (w 0x307422382191286 0x78440c828f1896 0x312e04985cf0bbe 0x135c02b88651011)))) (q (q (q (w 0x31562ef87ab017e 0x1cd44a18447163d 0x1e843a9889b1056 0x1bca58fc57d0bbe) (w 0x221c1fa848d891a 0x2c7c110827b15fa 0xf0c1b48c5504fe 0x152c2e783ad07b2)) (q (w 0x307410c43699896 0x23443f46f383c2 0x2b64400889b0e96 0xeb41b485450ab6) (w 0x22ca1b4c54b0b9e 0xeb41e4840b186a 0x2b4305889711c2 0x15f444d8733011a))) (q (q (w 0x12344434c358f16 0x1e2c61a877f0442 0x152c1b487950e9e 0x22b21b4c4070b9e) (w 0x2d6428885130512 0x26ea246c757092e 0x184c564454b80ae 0x102c1e48c4b8d36)) (q (w 0x101c2a1878098ab 0x1e022a1c3690126 0xda420380930a96 0x1d9c62a846098af) (w 0xeb462b84471286 0x101c04987570f02 0x15f461387b510ea 0x11861b485430f7e)))))) (q (q (q (q (q (w 0x46c5f88389098d 0x14ec2b889bf1176 0x125c5ac85030b62 0x23439b83ad09ae) (w 0x48c4ab454388a2 0x1c4436985430f6e 0x101c3c0845111a6 0x1a741f0454386d2)) (q (w 0x130408d8303028a 0xd3c3db85150986 0x126c27c86bf00ae 0x160407f819102ee) (w 0x241c55e85ab0a9a 0x1e041d687b50ed6 0x1ab403f8757080e 0x1e5c04687370eee))) (q (q (w 0x5162a1836908c2 0xbd4117838f0b5d 0x225c41d83cb07c2 0x15c057860b0c12) (w 0xeb42a5845b183a 0x101c3c081450f5a 0x48c532414586d2 0x1e041d6848d0f6e)) (q (w 0x2fc461c828f080e 0x15f445d808d0e6e 0xe3e1b481450f7e 0x1236288894f1159) (w 0x12321c7c38f17cd 0x111c24b87671762 0x15c43289bb0f6e 0x1ed44838737011a)))) (q (q (q (w 0x101c3c083ad071e 0x15f423087970eae 0x5161b481450f7e 0x5121c7c3951575) (w 0x14ec5b34145988e 0xeb422889bf104e 0x1edc091855b0f7e 0x51420387810aba)) (q (w 0x24c379446186d2 0x150e6218736891b 0x1ed42468797120e 0x1edc091846110ea) (w 0x15142ad855d0f7e 0x101c1b48781028a 0xda61ec8b78828b 0x19540578acd117d))) (q (q (w 0x198434686090c8e 0x139c112878f03c2 0x200a203c09309ca 0x118626b878f10fe) (w 0xeb4203856f1442 0xdfa2a5c0930bbe 0xdfe03f808d1722 0x2fc1bf80e708c1)) (q (w 0x177c1d683c30442 0xdfc2a587a486ff 0xdfe0a287b91456 0xdfc2ad85b9101d) (w 0x5160a284e709c6 0x1e5a09ec13d05d1 0x22b44a782e9988a 0x125c5ac85110a26))))) (q (q (q (q (w 0x23d4174437f8eae 0x1e02174c145099a 0xdfc3db82e909a2 0x314c2e788830f7e) (w 0x1e8a174c1450b12 0xdfe3d0877f13d6 0x2fc1bf84650279 0xba443a856f044a)) (q (w 0x2f209ec145099a 0x86434f85710956 0x30740838a290912 0x134c3bf809303c2) (w 0x89405f83ad027a 0x133417488750ade 0x30d43bf413d828a 0x4fc45f437f8f2a))) (q (q (w 0xdfc049848d020e 0x15bc05f8225027a 0x51417484cd10ea 0x1eac13f8b1e827f) (w 0xba443a80bf027e 0x4f609e8145099a 0xf0c60e81070d61 0x784049849707b2)) (q (w 0x1e0447a8797027f 0xba443a84cd09aa 0x1eda13fc13d028a 0x51409e827f099e) (w 0x9fe2e78ad8827b 0x9fc174c4cf0289 0x63408c413d827a 0x2fc20387a484ff)))) (q (q (q (w 0xdfe1d6855d13ba 0x177c1bf82e91005 0x514266813d0f72 0x48609089be827b) (w 0x51624f8bb50945 0x2f3436785131771 0xdfe28984c285d3 0x101e34681e10f49)) (q (w 0x255a230c1ab0a31 0x131a246c8fb10c6 0x2d2c34844ab9806 0x20e22a5c3c90d36) (w 0x188c2d7c8bf17fe 0x139c27284068b63 0x16e650581fc880f 0xe9610f810f0749))) (q (q (w 0x15840bb804506fd 0x188e11389dc86ff 0x1a363fc89fd0e85 0x18234ec8ed1335) (w 0x2e8c5928a7b0522 0x1a6c0808103130a 0x7841d683c91156 0x2408c46ad8246)) (q (w 0x2e340c384a08d63 0x1b4e12987ce830f 0x1e9a379c11b0621 0x1d9e29f81e503c6) (w 0x27a23b5c43b1165 0x1e9e00b80fb01fa 0x260c494883b127d 0x1f3e28c8a368f5b))))))))) (q (q (q (q (q (q (q (q (w 0x1bc03481a903b9 0x9441bc866480d3 0x114403c89330542 0x7762f78be28353) (w 0x307a1bcc50d1861 0x11042d148658b02 0x140c58d487f89f2 0x31442d348ab96b2)) (q (w 0x91405c8c390992 0x15f416082c3051e 0x227c48b48ad8ab6 0x19445a648bb8dce) (w 0x105420686a70dae 0x162432588170a0e 0x234e09e8005075a 0x20f2476c28f1745))) (q (q (w 0x192c1858817078a 0x188a41ec39d075a 0x4f415c862389ae 0x305c5018ace920f) (w 0x72426a83ad00ae 0x255e09e84d7092e 0x102c0f08beb10c1 0x21942d5499b939a)) (q (w 0x2022432c2890b4e 0x51a4ddc907187a 0x91437c804d024a 0x102c43285a7032e) (w 0x194444b8b4d10c2 0x1be6353869f1252 0x6cc4e6840b0d59 0xf7422387290172)))) (q (q (q (w 0x1fec3fc830b0df2 0x15f409e87c90ed2 0x2b8a356c3ad0ab6 0x15a40d983490f4e) (w 0x214c22387290172 0xf0c26a81c90d5a 0x4f42ad857d07b2 0x2e1c17b87668d5b)) (q (w 0x194446a86d1169a 0x94c353869f0d46 0xd2422189cc8df3 0x2e42b481b3067e) (w 0x1be41ee84470e52 0x1d043fc84d50616 0xf0c3e487690ff6 0x156c2be813d075a))) (q (q (w 0x1d9e61c87ce8df3 0x1e9e3a1876d1335 0x1a9a3e7c40b1399 0x1e9c18583dd1752) (w 0x4f41d68767051e 0x1d0a46ac55b0afa 0x1a4441d88170da6 0x2dfc459840b10c2)) (q (w 0x4f415c83ad11aa 0x8cc14546918df2 0x15f44598ab90517 0x26145d187a68da7) (w 0x1b4c20588610d36 0x1ca405c828f0366 0x1ab437c8691088e 0x156c2be813d0572))))) (q (q (q (q (w 0x309c48389bb0126 0x2e45d887ce8d23 0xeb45de8447144e 0x1ab63c5857d0e9e) (w 0x309c3568c3d0f19 0x1a4604986910f2a 0x2332356c4f1176d 0x1b4e328837b169a)) (q (w 0x1fe437cc4650d05 0x1a4630b86908e53 0x243d3c3010289 0x13ec5fa867a8f9f) (w 0x266e0f08b8691ab 0x3c60788bbb0d81 0x2d6428188bb0169 0x1774400813d1177))) (q (q (w 0x234c29a49bb8ba2 0x205c35186e311fa 0x4f40e484d5075a 0x26ec4048a4b073a) (w 0x20041ce84d507b2 0x322469c5d10bba 0x1054206875f1686 0x1344f940c9878a)) (q (w 0x113c22489db045e 0x227c06483c708fa 0x1b843738897126a 0xe7426a83ad0dbe) (w 0x114c41e422f810e 0x23f42818b591012 0x13540e488d3045e 0x4f440087db101e)))) (q (q (q (w 0x1b4a3afc5d10bba 0x1ba436e8295053e 0x72426a88fd13b2 0x2afa14ac39d08a2) (w 0x23f414a86dd10c6 0xa5622881c909aa 0x103414a84e30351 0x7240028899082a)) (q (w 0x1ca20d4c3ad027a 0x17741d681a912ae 0x1eb20d4c4d50ebe 0xcf434086770202) (w 0x1034064850b0dae 0x3c405a8535082a 0x13542c483ad045e 0x4f41ce80050392))) (q (q (w 0x2afc4618a108193 0x72426a84510192 0x142c52440c9827a 0x2e32078c39306f6) (w 0xe6427886d702f2 0x72426a80b50a5a 0x218c15085b6845f 0x142c4822f0dba)) (q (w 0x135409e81c901e2 0x51c02689da845f 0x1a9c41d892917b6 0x130c181811b07ba) (w 0xeb411785030982 0x1404380950b12 0x4f40e480f10192 0x2782026c49709aa)))))) (q (q (q (q (q (w 0x2d418183250412 0x24a449586e307ba 0x2a3c389870d0e1e 0x24c2078c1c909aa) (w 0x3c428184c10606 0x135c24b804d0af2 0xeb434187f90aba 0x4f406487fb09aa)) (q (w 0x17743af81a908ca 0xbcc0a2404d8d22 0x3c60df8be28193 0x17443ca87510279) (w 0x1a442ee878b073a 0x1ab4439404d809a 0x192c351840b0dc6 0x1e6c1ce84d507ba))) (q (q (w 0x6a62c484530f46 0x4f41ce84d51175 0x6a609e83ad0352 0x1e8c3cd82990d49) (w 0x2692117c4d50413 0x13e405c89e10e76 0x12f443989cd0236 0x2cb428885130926)) (q (w 0x1e8411784d7092e 0x16241d683d90352 0x1dfc09e81c90ea6 0x1343d585d10afa) (w 0xa564e28608845f 0x111c51b80b1051e 0x15c5718bb10a26 0x156c2e8875313be)))) (q (q (q (w 0x8bc0d487a10412 0x135409e83ad0f56 0x22aa0d4c04d0efe 0x11e45a9813d0392) (w 0x2192104c3ad09aa 0x1774483422f8876 0x1343bf82090f42 0x82437c87a28413)) (q (w 0x1343bf84d50352 0x141c5e4404d875a 0x82608081f68353 0x129214fc69d1355) (w 0x10141e0437b8602 0x228c0fc407b80f6 0x1bc2202c1e10536 0xecc5554691843e))) (q (q (w 0x99e10f82668d3b 0x151a352cbe90eb1 0x1384471454795fa 0x1d617280748d5b) (w 0x13a20d4c4e30351 0xc5fd44e9899e 0x1a0e26786828da7 0xd52378c3931279)) (q (w 0x71c03143559422 0x71e14388ce80c7 0x28c109843f1691 0x9ec13346f9850e) (w 0x27342058a2684cf 0x22cc26483728e53 0x144428983f5129e 0x1d3c26b8497165a))))) (q (q (q (q (w 0xf641e189570f2a 0x111c4294373809a 0xf6414c8a668ea3 0x20243ca812309a6) (w 0x1ca23acc13d0786 0x111c30a89430366 0x156c1d6876d10a6 0x28ea394c5d10afa)) (q (w 0x111c30489431082 0x18523afc853015a 0x275c2a584470a06 0x152e2688123075a) (w 0x9cc42984470f5d 0x1ca42a5840b0b4e 0x15f42ad813d0572 0x1e32139c7590ba2))) (q (q (w 0x1341b98273125a 0x24fc38442738b9e 0x2614494883b14ee 0xdce1d686e90dba) (w 0x20ec53b8ba50e11 0xca40a4862f1082 0x13c407f8373176e 0xeb4179849f0946)) (q (w 0x199a194c1c909aa 0x1774511437395e2 0x1ca633087548a97 0x1eaa3accc3b0f41) (w 0x20023d6c80f144a 0x174440787ab0eaa 0xeb40f087288eab 0x1d7c256806c8e53)))) (q (q (q (w 0x1eac3d287a30ab6 0x2b450e86090e52 0x1d5409e8759027a 0x1eb409e44ad827a) (w 0x1e8409f84ac8e53 0x1a32256c4dd1456 0x4fc08382450912 0x4f40f089251802)) (q (w 0x1d4405c410789ba 0x30842888493139a 0x133c3d18497165a 0x137460681070ea6) (w 0x12b42ee87290afa 0x1e92083c13d1456 0x9cc09e81071876 0x4fe02a80b2820f))) (q (q (w 0x41a244c5dd07e9 0x1224073410797be 0xf0c13981070913 0x2ba425a410787b2) (w 0x124e4af860884e7 0x287a14fc29f0579 0x2032256cc190a7e 0x227441d840d0d6a)) (q (w 0x2a6a25ac3ad07be 0x12d43538b8b0c26 0x26b225ac3ad07be 0x2b7c30983c50d82) (w 0x135402b839d0162 0xf1609e84030f2a 0x225c3738355078d 0xe643dd867913a2))))))) (q (q (q (q (q (q (w 0x135c24b832907ca 0xd3c378845b0ff2 0xa6c3ea81c909aa 0x1e2c400808d00ae) (w 0x4f400283c50ff6 0xca608383ad0b12 0x10021a7c08d0e61 0xeb41aac8d70816)) (q (w 0x12d21e2c5d10afa 0xf14229808d0e8a 0xca40268107000a 0x17442ad87ae878b) (w 0x2341aa873287cb 0x1342be8107075a 0xd561e283290ba2 0xa6442d88b10581))) (q (q (w 0x8421e2c4c508a6 0x1c740ef862f124e 0x7241e24211937e 0x135c2888b2c878b) (w 0x7ac541445b892e 0x111c49b83e50286 0x134410d82110cb2 0xa3c22d87f90246)) (q (w 0x1ddc43f86db1872 0x1fc1d68c0b050e 0xae42e8855b0afa 0x41c026813d0392) (w 0x84619483550f16 0x2caa194c08d0e65 0xd562e78a930a2a 0x1354091830b0959)))) (q (q (q (w 0x16241aa85cf147e 0x1ddc0638479075a 0x17745c985450a9a 0xd542e7879486ab) (w 0x3dc27c849b045e 0x10ec1438abd0b56 0x134c53243558bba 0x173c60443e58246)) (q (w 0x844083807f06aa 0x641e04355809a 0x13240f5842b0ab2 0x144c4a781771166) (w 0x135c22d8b2d16f6 0x12d62ad857d092e 0xf9425a808d147d 0xf641a783290532))) (q (q (w 0x11e41d683c30b12 0x15f45c985ad027a 0x41c02683550bba 0x8cc159404d8422) (w 0xd3e2868a688423 0x1dba1aac955109d 0x12d6420883b0c1a 0x2efa262c6650cd2)) (q (w 0x11bc234873b0032 0x21cc2ad87af09f2 0x5c42ee85890f56 0x24c3a9822f0b9e) (w 0x10ec2ee813d0572 0x41e08389df06d2 0x41c1ec83c30911 0x6fc321404d809a))))) (q (q (q (q (w 0x2a140bb4107838a 0x15342d3413d929e 0x58412386a886d3 0xc96192848482c3) (w 0x1902244cb9f03f5 0x91c128892f069e 0x14fe41780ac869f 0x1e2a1a7c0f1069d)) (q (w 0x2b9a2a6c78707e6 0x10f45ee462f8606 0x301c242468d885e 0x1cc640d80ac8e53) (w 0x1cee1ce8453090a 0x21ea3a8c43f1735 0xe7457f475585d2 0x74c46c475980ae))) (q (q (w 0x206c101475f85b6 0x1f602b807c8edf 0x1d762be875d10bd 0x24bc15e80f10581) (w 0x17c05080d881e3 0x10ac21b87d080bf 0xb640d382de8143 0x8fc2328b34834f)) (q (w 0x8942ef8c12847f 0x1ebe0e2892e8f5b 0x1f5624b81111201 0x20be219843b0e79) (w 0x92612482570c81 0x95e15e87af0585 0x3c412b815d17c5 0x5761da8b2081e3)))) (q (q (q (w 0x1c5438e86f31151 0x1bce1f987b084af 0x2b430488410c32 0xaac0ae47af809a) (w 0x20ec4e2871d07be 0xc44454415d800a 0x1ed426d84510e2a 0x218c10c86190236)) (q (w 0x2b430488411076 0x1bfa188c1e10f5e 0x1bcc05686091082 0xcba3d7c1e1009a) (w 0x4b4243830d06b2 0x18f4466862b072e 0x1a843e18449089e 0x18f4315812d0002))) (q (q (w 0x111c4ce432f800a 0x217414785c9107b 0x182430988410d82 0x1efc2ae857d015a) (w 0x1ebc3e588830f6a 0x95a188c5890622 0x95e228883b10c6 0x18223d7c2251825)) (q (w 0x1eb418842cb8596 0x217e14c890e8623 0x2a840f3817d065d 0x166c41d82170436) (w 0x2ab430986c10c1e 0xcbe05686091082 0xcbc147883d1285 0x1b043d585d1115a)))))) (q (q (q (q (q (w 0x184430982570cd6 0x1e5c3d080ad0c12 0x157426d87ad07e6 0x4ec188879d0f4a) (w 0x27d2188c04d0952 0x21042cd8219189e 0x78456486090c1e 0x152c3e587810f6a)) (q (w 0x1532197c311044e 0x152e23c804d1592 0x1fac3aa8c390141 0xa3c16583f30ec2) (w 0x134304884110ba 0x152c19785df0aba 0x135c12b42cb8622 0x153605686090a97))) (q (q (w 0x1f2e056881b1359 0x15343ca87550816 0x3222a6c74f0f16 0x269426a83310012) (w 0x278426183030712 0x46c2ae849709ae 0x183c420859b0432 0x153456480570c12)) (q (w 0xcbc0f0831107b2 0xfcc3ce40c98596 0xf8a197c04d0597 0x1e84229871d189e) (w 0x2b24304883b065e 0x32618880c90efe 0xc4612881c50809 0x1b4a197c03f07c5)))) (q (q (q (w 0x101631e85ef0c56 0xbaa2a6c43f187d 0xbec1a880150032 0xb9c1ee42ff85fe) (w 0xc3441842e585ca 0xe642de42e78096 0xeac1d9868507ae 0x8fa2dec3df0f86)) (q (w 0x2614389865b131a 0x404030423f8c32 0x1c74197815c80c3 0x2f2c0a4415d9076) (w 0x184449b866b065f 0x206e0e480b10c1e 0x20f63d6823f0f69 0x271442c86770b79))) (q (q (w 0x13543788465055a 0x14047807f00ae 0x22c3a0843f0ff6 0xfcc064883d0f16) (w 0xe742a588ca8b7b 0x1bca2a5c5bd08a2 0x8fe02687ad047e 0x8bc27c88e70fa1)) (q (w 0x3a41b4857f09ae 0x188c140889b1296 0x1f842ee882f047e 0x22c39e87610aba) (w 0x8be2a5804d0192 0x152c11784791361 0xf7c29c8b88845f 0x121435a88631076))))) (q (q (q (q (w 0x1eea11fc451073a 0x8fc3d0436989aa 0x8bc026879d07e6 0x140f08060845f) (w 0x15c26a881a80c3 0x152e0cf8b20847f 0x1214579803d071d 0x20d434e82030162)) (q (w 0xf6440787db1496 0x19b4494832e871f 0x263444f838e865f 0x135429a438f8c22) (w 0x1e5427885e916de 0x1ebc3a8839d05ce 0x1bfc15188830f7e 0xe3c32d86e710ba))) (q (q (w 0x1f6c3a581e11496 0x16241ec8801101e 0x20c047808b045e 0x2bda1c7c0c907e6) (w 0x14d62298057073a 0x2e9c36045bd8e66 0xe743d684850e6e 0x1d040f084530b7a)) (q (w 0x188e42f87b48b7b 0x15340228013084d 0x2d644ee8513044e 0x1d745ab849709ae) (w 0x174421f85a704ea 0x169c12286230afa 0x17442de843f16ae 0xf641f9838f0afa)))) (q (q (q (w 0x1ec213ac0c90116 0x1dac44d824510be 0x1d521c7c57d009a 0xa3c3d88bed0862) (w 0x1d841ec885d0dfe 0x20d22a6c1e1009a 0x263444f80b1064a 0x114c2a6865b0c22)) (q (w 0x1cf42e8838f0fc2 0x8bc02682750fd6 0x3262ae80c90116 0x1d542d38ac70f2d) (w 0x19b42e8857d0ea6 0x10f422d8bd684eb 0x12143608275085e 0x8bc22987ab073a))) (q (q (w 0x1343ce83f30f42 0xed41ef422f8192 0xc965e68c3884eb 0xe3e0568a0b16ed) (w 0x78404583870159 0x238441d88f6870f 0x1536056860b0c12 0x15622dec84112f1)) (q (w 0x1c411b46238772 0x894510407183d2 0x2ca34ec77f046f 0x10fc5ce45b98b72) (w 0x12fe25f83328de3 0x287c10c853d04e5 0x1bce61284c684e7 0x1d460ac81db0e59)))))))) (q (q (q (q (q (q (q (w 0x9ce256854104e5 0x9ca05bc1e7016d 0x2b22256c1230616 0xa540564755947a) (w 0x133c3c642958532 0x11bc0c9475d89aa 0x1dae26984ac8327 0x146c0a2833f0601)) (q (w 0x130458681b10012 0x125c26b855d13c2 0x57e147815e9037 0x20be1cb841d090d) (w 0xab442c83451211 0x16f435a8202868b 0x20f647685ca8407 0x13a627485390d05))) (q (q (w 0x1d4a341c1230919 0x11941a2485995fa 0xaf40e28a1a868b 0x2c9c21448998586) (w 0x92414b8b5a9137 0x2262451c63f1132 0x8417c42498492 0x2e1217cc333065a)) (q (w 0xcb41ac82f90ce2 0xd6618186f2865b 0x17ca379c82f1145 0x12c2451c08f0106) (w 0x242a1edc53d07b6 0x119427448ab851e 0x2b4044824888cb 0x5860f181608493)))) (q (q (q (w 0x18b42f380891481 0x29042f7462d8c52 0x6ac0aa40898112 0x22c60dc89b4915b) (w 0x15041ed8ae9042d 0x22ee14d879487b7 0x21a2461c39d1539 0x202c20b84cf073a)) (q (w 0x138c27384e10ba2 0x233e49183c89197 0x234e20f826112b5 0x11aa3e9c11d0fa5) (w 0x1f4c10c446b8532 0x235e0f08083011e 0x238e26189890981 0x108c0fc88910b29))) (q (q (w 0x306a2cac261012a 0x1bd2473c61111e2 0x14c205dc0950176 0x3f42ac46f59846) (w 0x20543df48ed81f6 0x1e74026879e91ef 0x24260e584bc920f 0x562485c0550e41)) (q (w 0x2b5a492cb6300b6 0x1343b0492789f2 0x1343e8492d8eca 0x15c56a492f95ae) (w 0x115428585b69263 0xea61c283a8927b 0x24405980210799 0x1adc44b86c10c26))))) (q (q (q (q (w 0xe1e13083868043 0x76058801d0159 0x21043068a770be6 0x28c249fc6650cd2) (w 0xe401d80e303ae 0x740588af9000e 0xa5430486b500e2 0x18f201cc4530b7a)) (q (w 0x822038cab11566 0x297448040e384be 0x103c19e41d7822e 0x1acc568801a8413) (w 0xa562058417083e 0x13de32186d909ed 0x1e236cc45109d1 0x135c251494384a6))) (q (q (w 0x15dc2ba86ac9297 0x4de185813692af 0x20ec4d789c707c5 0x3a450082d892f3) (w 0x263612f8b969313 0x28a24d7c02b1291 0x1824470883b10da 0x21b604580ad0c16)) (q (w 0x151a4d8c423186d 0x131a10fc21f11a2 0x2f5a4ddc0f901fa 0x24b24e3c47308e2) (w 0x2782496c3f307e2 0x219e0b780f910ce 0x2614368871306a9 0x17443b349d78cb2)))) (q (q (q (w 0x72435749d98ab6 0xede1db88ec93b7 0x3f407c80131471 0x27ae29482f893d3) (w 0x14021dbc57d076d 0x158c1db49fd85f6 0x280e1de8350876f 0xd46238847306a1)) (q (w 0x2846095830f096d 0x2332512c3b10791 0x1d6c29e83af13ee 0x13743a749f78ee6) (w 0x28e61ce81409457 0x28ee3a9827b10b1 0x28f6122825510b1 0x26a607e80f71351))) (q (q (w 0x15c05a8a6f0dd1 0x140c266839d1456 0x290661488fc947f 0x292625089a90a01) (w 0x7244fa86cd0581 0xc5c5018b0a8d9b 0x1db436385650996 0x18543be850508a2)) (q (w 0x4c00680170a06 0x159622380fd01f2 0x128a501c9db1481 0xc0407e80f7147e) (w 0x18541db872f067e 0x1b1c223877d0ba2 0x4c006801708a6 0x1b34357472f88b2)))))) (q (q (q (q (q (w 0x130c26584db0606 0x3e4009800d002e 0x136c50144cb81fa 0x4c0068017099a) (w 0x15f41f388ec8d9b 0x1b344dd89ed1407 0x157c39784cb0a06 0x3400b84530d8e)) (q (w 0x1df2397c16f0026 0x16dc4f489bb1406 0x157426585030d9a 0xcfc278837a9377) (w 0x3dc28185190a56 0x1b24267816f01fa 0xdee009800d002e 0x18541a88ac10991))) (q (q (w 0x205c36383b706f6 0x156c2be88ed0756 0x26ec3648b3b0efa 0x19b441d88630dc6) (w 0x121436086b50d76 0x4c00680170e5e 0x276c1604351873a 0x4c00680170446)) (q (w 0xdec51e82bc86f7 0x1b0433685fd0ea6 0x83a1bdc3510ef2 0x3dc00980fb1602) (w 0x17f452d866481f7 0x1cbe1a88779076f 0x1d94476c4ad0d5d 0x1d4c07d83ef0446)))) (q (q (q (w 0x1acc20f84cf0e5e 0x1de41bd89ad082e 0x4c00b800d06a2 0x1b341f789e881f7) (w 0x1db42ae84cb0a06 0x26b420b86b301f6 0x5c1a8877906f6 0x3ee14c8013001a)) (q (w 0x219c4f0845b1349 0x1b221a8c0f90026 0x3400b8351026e 0x29221bdc3d90026) (w 0x132e07e80f702d2 0xbcc35780570fb1 0x132c25284cd09ba 0x212c49a859709e2))) (q (q (w 0x107c23e86b70d72 0x2c1442c8779048a 0x5c3a982211476 0x3f407b8013001a) (w 0x1b3607d8757073a 0x1abc397c1230431 0x132c26b84dd0d92 0x784009800d002e)) (q (w 0x1df414789d88edb 0x278436486831746 0x3400b89f50606 0x1a0e0b780f90026) (w 0x1a0c42cc2370e9d 0x261449a876d0bbe 0x11f436086b50d72 0x157c07d8757073a))))) (q (q (q (q (w 0x5c006837b0d8e 0x1b22341c6cd0026 0x219c278857116be 0x21ec2d585a70efa) (w 0x4c00680170bbe 0x1db61f786b28d9b 0x1b34433c779082e 0x1b1c07d8757073a)) (q (w 0x4c00b800d06f6 0x219c36346cd8816 0x4c00b800d06f6 0x6c20c876c90cf) (w 0x1d5c36688670502 0x341bd86c701f6 0x1a0e3418013002e 0x26a425183ef0601))) (q (q (w 0x3f407b800d099a 0xdec36386830d9b 0xdee0098017001a 0x1a0e2ef82810ef5) (w 0x1b1a054c0a907d9 0x4c006801707de 0x2b4a1f6c37b08a6 0x1b8c546477b854a)) (q (w 0x157c02b885890cf 0x13cc41448598bbe 0x15c515482985ea 0x1aba42cc8590996) (w 0x13426584dd00ae 0x3400b88590eca 0x1d8407d87570026 0x1374476485987da)))) (q (q (q (w 0xd4426586c9099a 0xf64009800d002e 0xd461f68761009a 0x23ec5088b8b015d) (w 0x14ac37486dd0c26 0x129427884f90aca 0xe743ad80fd01ee 0x1b3442c83ed0ec2)) (q (w 0x5c00683510d8e 0x6a4d4c37b0026 0x1f6434186790182 0xfb43b082f30602) (w 0x1b3407d875710b2 0x5c00683510d8e 0xbd419a401b8026 0x26a4370833d126a))) (q (q (w 0xe743b9875b0a56 0x1b3442c83ed0ec2 0xd443638457089a 0x129427c856509e2) (w 0x128c26b86c906f6 0x5c07e80f70036 0x2a200dc013001a 0x146418e85d90a92)) (q (w 0x1404598833f0efa 0x157c0b7816909e2 0x3400b86c90ef2 0x25f44fb40c18026) (w 0x259410a891502fa 0x261449489ef11f6 0x19e433b85410a7a 0x1f643b183530d02))))))) (q (q (q (q (q (w 0x30425282f30602 0x135c35786c90246 0x1de4265841709ba 0xd4436386cd0036) (w 0x111c1f6876110b2 0x5c07d875706f6 0x3f407b8013001a 0x218c544401b873a)) (q (w 0x3de0e48ace8183 0x3ee10b88b50581 0x3f600d892d0ed1 0x5a600d83f10ed1) (w 0x1abc0b484ad0ec9 0x133c07e84cb09ba 0x5c009800d0d92 0x27a418b8bc2801b))) (q (q (w 0x342ae84d713c2 0x6c3b480f90026 0x4e0498ac8801b 0x96450d40178c26) (w 0x39c0f8401b9132 0x140c2e3823b0ba2 0x26b435d86e30a56 0x156427885a70816)) (q (w 0xbbc1788af50ba2 0xe741e1857d0ac6 0xd041a383f10db6 0xaf4122800d069a) (w 0x1db416081c90d5e 0x102c0498a8081f3 0x174447a85a70dca 0x3e426683ef0d66)))) (q (q (q (w 0xb0412281c90d5e 0x3e62be8563057a 0xe7424284470151 0xd1c1f886db05da) (w 0xbbc2b1834d0682 0x3e4335889f001a 0x251c26e86ae81f3 0x1b0433682c10392)) (q (w 0xa541a082f1135a 0x3f6361800d05d6 0xd1c07c83f10db6 0x5a60068341069a) (w 0x1b941f78b0f0d65 0x1b0c1f886db02d2 0xd041a6834701f2 0x2c1a07cc299001a))) (q (q (w 0x13cc2c7416992a6 0x19a43068a9e82df 0xa6c0e482c1042b 0x290a14ac0f90d8a) (w 0x2ff410d80b1003a 0x2104431860d109e 0x1994334853b03d2 0xc5e14d82c101f6)) (q (w 0x29dc10b804b016d 0x183432b80b1003a 0x85c03f896e816f 0x2fcc13481e7172a) (w 0x19a435c82bd0de6 0xc5c0e281bf016e 0x1b9411180fd0b12 0x112c22a86b3108e))))) (w 0x198c1f886db07de 0xd041a3834d05c2 0x3e4362829b001a 0x7ec2950d5e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,207993875794555023565875363844),(6,163),(7,119860593524869),(9,153937332576297),(10,119860593524871),(11,238049972101161),(12,119860593524883),(13,14906410432164667072575),(14,2293765),(16,194069977014277),(18,9482387620504831451221),(19,846777897163235461),(25,1044959372592316565),(26,8707908162163501007045),(28,37782510923156917190033436),(33,117661570228361),(34,1040433780048076967),(38,16979255381),(39,153937332477957),(41,3984965147611575386129),(46,572025879065796649),(47,66498779238544706290983045),(48,6287809437951726278513988089298948),(49,67132504866394728991300484510937063430),(52,515041091128496350622567727240),(54,6235476935654773530676),(56,980563370873363782899528638510),(57,15237379927543069704211),(58,262474421489161483201370275844),(59,35738289143858),(60,572010483352567861),(61,117661972979867),(62,23689764884),(68,14943123743886230568966),(80,9335065932723455115348),(84,74357129229057803179671686),(90,13577299091389214629929),(91,15532635927911988576300),(92,140204712902846),(93,37782068178777850683736093),(94,1878068121400131637),(95,1153056760107901109),(96,227057674862689),(97,828761849185247380),(98,1589824000480542749),(100,1139537711398051893),(101,69825901232195),(102,29059178549),(103,16913375373),(104,66498963579883003948712076),(105,9482765988851678093481),(110,732948758678933967724783665156),(111,27112816739),(112,210560839303228),(113,11363757328498919055401),(115,140751716917417),(119,1130524467044843668),(120,14906410433264178700341),(121,27917819964),(122,4612122914324513988628),(123,3837215523849770270728),(124,9408807831785098477633),(125,35738289061936),(126,7932757550916841496641),(130,1315075283132653572),(131,1842030526073356337),(134,1720444883556876353),(140,810742502202318980),(144,3468379744108309454855),(150,10847144907794660253702),(155,56631359160407),(156,126455515504774),(158,77380587498728999716487330),(159,18790645777),(160,1585335794821365789),(162,76473118397796776538341508),(166,101716705206406),(168,4685968444013859700798),(174,124826276807624029391618052),(175,1153061699789250623),(176,762591013874160361819242381318),(178,1806001728584532012),(180,123323420585954960334299202),(182,1319612968828518444),(183,1711436586065559629),(185,53332488126472),(186,292766964685094948),(187,102266259734690),(192,307041168638452088749129244700),(193,15385147558008279416877),(195,8707908162161353302184),(201,1148557008704381135),(202,8744747577974843482260),(204,815249950523097250),(208,14093884496541143916583),(210,9335097437577800917128),(211,633901772789642016570379354272),(212,33551491928950896100589612),(214,2629640),(215,35738154827784),(219,193529012559952),(221,226505905594448),(224,14905446628855839596585),(227,1139511872942481555),(235,8560248618089079537797),(236,869296994543485073),(238,2150098845719558045365482201071620),(248,102266662445202),(255,21542740060),(257,53332488675393),(260,1010196854899879905402200621122),(264,105565935607982),(266,2629673),(270,572024229798355024),(271,7121258459653295325332),(279,139103724535895),(283,140753998717097),(284,127006949040254),(287,35737685008405),(288,869298094323679380),(289,1108009767241474203),(292,792366253861023416916715479046),(299,15238055566999756218455),(306,262462633392378466706752110620),(307,9335065917328211648672),(308,307041168527758110209454997532),(312,851279847053607069),(313,468430991934406694),(314,188022797295635),(318,77077322904561673680732317),(319,851279296895164548),(324,1139514621251829917),(325,7084410015749225414812),(326,9298023808193663434908),(330,7932757550916841250857),(335,38386863053418398359134228),(339,210015244501051),(346,17047224511),(347,5172571580286572660634116523557012),(349,1441220604597878829),(351,3579091724402914983984),(354,68723839246372),(355,292766964349304840),(356,1585336894333091920),(357,123707138408500),(358,8744680027829260558468),(370,188022797295683),(371,6308945927),(372,9408979015304142626978),(373,887298196832829572),(374,896305396087570564),(375,950348591616016516),(376,124804368744580),(380,99143871166979902219583558),(382,33249297426078881638850598),(383,119861063303365),(384,116561924366468),(392,571992890361094164),(394,812187197062890234389511913540),(397,9113736524086650511524),(402,77380661434359818600587426),(404,756690505009790997),(406,446468079780826202062078250362378486595650),(407,1072087508490764745174706987016),(414,15053020595190753755202),(416,923326993851793540),(418,1040471),(419,932334193106534532),(421,572025878461734977),(422,986377388634980484),(423,122106193731505510781788213),(426,945894393560854487196821340198),(427,1148555359906439358),(428,93700827863180148449271858),(436,180325276221481),(439,436900846740570182),(440,108211847831768195333365839),(441,1445702215133593620),(442,51177002013391246594504174507581915142),(444,314470321581096005162735452204),(446,8265145769249046364316),(447,631419546256495266526410383522),(448,128452427041132916653998094),(449,13614165527149926465544),(451,8389042205),(455,4026966036),(461,193520556744781),(465,9298203972522206658692),(466,8560244119437724524713),(467,4058752127208035860542),(468,131406673617100),(475,68723839320117),(480,981902380739747986),(482,436896998315532329),(493,33249297426092628151787582),(498,463918595878404137),(501,563000536660975669),(512,53332488675410),(513,572010484829167681),(514,551308944146944954005249222221244913467396),(515,229260254863442),(531,8523413693228685508742),(538,1148557008771129513),(546,188022327394355),(557,17114652879),(560,131407076245681),(562,8523669591),(565,4362469384),(577,572013784035156033),(580,29140413874196),(582,15237582619218283315238),(585,18858000422),(586,27381252195),(588,8560239617486827618436),(590,1153060607123431581),(597,76775866388575340004229286),(598,57181517570089),(602,231474914320391),(605,69823350751240),(606,26391030841364),(607,57179973926920),(610,21542658055),(612,140204712763580),(623,13208364209916567281715),(628,69825901346903),(629,10367565622565296332870),(630,1400689311490039870),(631,4686036001304858820656),(635,37480722275684918933962796),(640,138554371571884),(644,13577272069241694453807),(647,572024229797994543),(652,131407076245678),(653,139654017433774),(654,3547153),(656,1148557009039925468),(658,77380661420849021262217422),(666,6510272553),(671,51682885550100),(673,7084252355671165149248),(675,6936804533563708219540),(677,252559717614711136174987067396),(678,423386197755600916),(681,1022438075987951764),(692,9445881521098660233422),(706,169880385634374),(707,1144052860663316666),(714,37783433354946639397535773),(716,22078980104),(717,3481929),(727,11364509447229077258244),(728,14316060556616643444740),(732,270245117116448776),(733,9482775003198496850098),(734,227055661408321),(738,14610298723676486770732),(741,1153061708313116862),(742,574473698510493251341944684678),(743,8523538517),(755,1769950938648330244),(756,1787965337157812228),(757,1044959372659425429),(758,1751958533056086060),(759,1823994134176776196),(760,562996686222671901),(761,1842008532686258180),(762,1135031363059392648),(763,15385147558008749203476),(764,21475369008),(765,154487894016080),(766,1441220604597878837),(767,1445714860993806384),(768,2398355985748044693540),(769,3350799),(770,1769972931565568044),(774,3449113),(776,3514649),(777,3547417),(778,140204713033950),(779,69824827531317),(780,170432825663541),(781,3383583),(782,138554371571901),(783,137454457340082),(784,18790645767),(785,9224480046622621474994),(786,3252517),(789,3252519),(790,10884840047670129213446),(791,1477290092405784584),(792,1387212592636117012),(793,2433032),(794,572025879065534517),(795,77380661434359819607441570),(796,2150173130585465956269840052797468),(797,2515281263158786803705049862651932),(798,1783483730447679532),(799,14942340130748496445506),(800,1819512527466643500),(801,1842030525603495980),(804,1711436586065240109),(805,3800466180031243804754),(808,3547445),(809,1040454673453670599),(811,3449143),(814,38388006954236043609112624),(815,208915598762076),(816,227056332455986),(817,80273342496875),(822,3547457),(823,140203303379125),(824,3252549),(829,1139538264241578148),(830,11275468809),(831,2941257),(834,14610298737421724516418),(835,1071984270166999137),(836,1148555358832697534),(837,3318109),(838,9335047913926496157736),(839,14020088505352482988085),(840,9408978994412616229012),(841,15384967400829044949012),(842,53331011903508),(843,18791178293),(844,1153061709319610556),(846,9445840957362575671336),(848,1540401502701559815),(850,6789217066326523355284),(852,6247145584145743035067464222392326),(854,37782953658532082238308398),(855,756685010740740136),(856,810742502202318983),(857,954843394345042004),(862,3579082725450198777904),(863,981897982156210240),(865,1134987379439861884),(866,1143994578694602878),(868,1035908187637710950),(869,3449191),(871,1139516821281816738),(872,3481959),(873,1396277519539568659),(875,37480722203628425615786028),(876,69825901371479),(877,1008926177124515936),(881,3481969),(882,810728206269186100),(885,1860053722890649650),(886,116561924366485),(887,12081062043),(888,9445872513898264404125),(889,7140200494150643926110192521453597),(890,1445715960773869616),(891,51177427936563469212387987540404125700),(892,1139527816062607517),(894,1715931938416295984),(895,20804280370),(899,170979897262150),(900,32039855016569794759639046),(906,1540300898059345990),(909,1153044662258024544),(910,227055460081702),(911,69827377684533),(916,4058752123909970722864),(919,170431214927913),(920,2891796),(925,6510272532),(931,2150158270771006118239077111218180),(934,68725651284013),(936,5152306501843212663554743433412624),(938,238718270793089044),(940,53332622516244),(942,15436415081),(943,5192923322692747408753945948192913),(947,77380661434359820144066734),(949,6912925737),(951,154487894016087),(952,609138741206458775317888958598),(954,20804788277),(955,1153060607526084765),(957,210015244632123),(962,1139548159443738805),(968,1387177408666705956),(973,1035926876180766772),(979,626467785914823264191076696196),(982,139103724642473),(983,140752992084137),(989,1477237857751433257),(993,14648255077280830210052),(995,1035926878865449012),(997,6510313492),(999,626467785914823264191076696199),(1000,981901280825409620),(1001,262463237744544753136515039236),(1002,1044962121438535813),(1004,1477237858892283912),(1006,139654017433777),(1011,123323420671528301392281666),(1017,1711436585125765173),(1022,517249969098023311461261407400700556984364),(1026,1720444885033345118),(1030,123323420585954960468557890),(1032,1657385142991847469),(1034,21475369020),(1035,1540287703718486098),(1036,47834460569653),(1037,76776124638478325071118504),(1038,154487894032476),(1039,563003286044188725),(1040,6936804533563372576901),(1041,1720444885033271358),(1042,414377899525832712),(1043,188022797295701),(1044,14021056788618216644685),(1045,1148524020670759074),(1046,38386973864503724162400276),(1047,193520556679197),(1048,51682885550088),(1049,53332152991752),(1050,188022998622278),(1051,1387155418501308469),(1052,169330495422517),(1053,3383639),(1054,767600205018302563060527046697),(1055,1112492474403037348),(1056,3383607),(1057,2547993),(1058,4161183764),(1060,210015244755041),(1061,3416445),(1062,3121505),(1063,1720444884832018494),(1064,58337681405931764137042065),(1065,51682885672980),(1066,8560307158836116242568),(1067,194072325898302),(1069,188022797295667),(1070,20804255797),(1071,4362567733),(1072,1531274456680013844),(1073,3383679),(1074,9445872497402972487837),(1075,8620331123931000072023342834090050),(1076,37783433363966486458892368),(1077,1387141674136125469),(1078,463918594737479709),(1079,436895897662758920),(1080,140204713017564),(1081,8707854093673433104436),(1082,141304223498304),(1083,141295566454848),(1084,114859316620739711664037924),(1085,1148557007965921468),(1086,463921344993206292),(1087,1153060609606656157),(1088,141304357945408),(1089,141295700901952),(1090,140204712886460),(1091,1148557007965921461),(1092,3210102802481974493222),(1093,462804624196584106184806590227570263031828),(1094,4686022490508124471376),(1095,1544781406935744532),(1096,3121461),(1097,1157551556527964224),(1098,188023401275411),(1099,3416405),(1100,1819630178432196668),(1101,2515281262251981731506388558430236),(1102,436900847076171858),(1103,3514721),(1104,194068164886588),(1105,1842008535035191302),(1106,1724931989905834064),(1107,3449173),(1108,14094852773213029253207),(1109,1589875680345833559),(1110,72241877799447149084442760),(1111,1333122667527872550),(1112,97311141625876),(1113,1148557008301686972),(1115,571992890159792166),(1116,1711436584052219964),(1117,1144006668691431464),(1118,1387155418031472676),(1119,169330495365156),(1120,16576921686),(1121,202317321011297),(1122,3023207),(1123,572017632325853266),(1124,8560118012050282979464),(1125,9482774930622474100821),(1126,262470492037476332793191841836),(1127,102770058275970783923052564),(1128,869298644079460514),(1129,4612235510914549719069),(1130,9445872504003532390573),(1131,767554863326387013758646296597),(1132,77380587498732848208527522),(1133,175934678769712),(1134,2150158270771006118245676664365100),(1135,105015844151461),(1136,3416373),(1137,74357719601440902301991080),(1138,2793781),(1139,235851083325460),(1140,23624130657),(1141,187473242849360),(1142,50780271476638873341976663),(1143,3579082728199984545812),(1144,3514709),(1145,140204712984760),(1146,1153056760107802793),(1147,1441291531621220412),(1148,887308094182588581),(1149,3383655),(1150,1657385142991986736),(1151,9335052421375286984858),(1152,1044959372659425413),(1153,262474118076930293647676858374),(1154,70126220762169645747732615),(1155,1139528367697461300),(1156,22542538670097),(1157,116557896908809),(1158,38388006945228844958466096),(1159,35738289143861),(1160,1391681012522254396),(1161,175926223011881),(1163,193520556761168),(1164,1044959373397991630),(1165,1396185707835703334),(1166,1157541660923166784),(1167,571992890830897190),(1168,3547156),(1169,1387154318989631508),(1170,70124486732194071538958470),(1171,9335119974269850337366),(1172,3547433),(1173,3449175),(1175,9335034403677772824780),(1176,2891817),(1177,175930383802416),(1178,3449161),(1179,3481897),(1180,468427693735067656),(1181,9445881522749001547998),(1182,1720444883154100286),(1183,1842148723640483846),(1184,468400752277372936),(1185,572010483352510493),(1186,15053020599039849799746),(1187,1135034664614461636),(1188,76171071437359852419358856),(1189,127008761217188),(1190,636377653311083267420805570729),(1191,1139514621721690274),(1192,3449129),(1193,193520556793941),(1194,13208422760010325221414),(1195,4612240021110173220910),(1196,1878069772278267964),(1197,4612235510914550038588),(1198,4612235510914415722556),(1199,27716370470),(1200,169328817643556),(1201,1878069772278399036),(1202,196819494387791),(1203,108210298332288151586324518),(1204,2793801),(1205,32038932580268223836233732),(1206,193522570109008),(1208,1139538264241840292),(1209,8523522101),(1210,170428463489062),(1211,869295895300423853),(1212,8377269068686499480203117646766150),(1213,4686022487209388245054),(1215,2695479),(1216,13208364209916567248966),(1217,15089819494550180372486),(1218,3547447),(1219,95668787273862),(1220,633893309312767021187264168093),(1221,1044959372122824868),(1222,2535563670948496279326199803977774),(1223,2810167),(1224,35738289045542),(1225,1333101226581344264),(1226,1396185707835727910),(1227,9335160511064878760114),(1228,12544222866021097578525),(1229,1387155418836803613),(1230,23623114846),(1231,4612172460519632535612),(1232,20804182054),(1233,2150158270771006118245676664365102),(1234,117661570228358),(1235,436900847076171846),(1237,2398355985748044693524),(1238,23623114844),(1239,623993417214851918167220232325),(1240,562997787881611284),(1241,1148555905367113890),(1242,35738154827796),(1243,4612235516959917588540),(1244,193520556818449),(1246,633883637795502616463772221585),(1247,423386199231971366),(1248,423386198426689574),(1249,1531292598621872157),(1250,227055460081726),(1251,9408843898519966613556),(1252,633902376256405123706014400657),(1253,1720444884832018526),(1254,77380587633858430155210914),(1255,175933739245628),(1256,3514697),(1257,8560307180278472016004),(1258,4161060872),(1259,93998668443485281087635494),(1262,140753059504312),(1263,98966516178965),(1264,15503769766),(1265,53332488372262),(1266,114860497212360430753120276),(1267,1535784652907249672),(1268,1108013067185864867),(1269,812186592784456873911494688817),(1270,139654017376430),(1272,1860055372158091323),(1273,1477234008789426184),(1274,180326417088553),(1276,3023201),(1277,4686035991410395021341),(1278,1135037412521058476),(1279,2793783),(1280,869298643609600157),(1282,2150175605558518084890695901233196),(1283,436899747094626324),(1284,2793753),(1285,2531609),(1286,13577272056596035665965),(1287,2433305),(1288,1612349146718330887),(1289,69824693149749),(1290,227057674731585),(1291,130881604994736979389620253),(1292,154487222845510),(1293,1819512527936544812),(1294,47834460635156),(1295,391858252256002086),(1296,140753998643369),(1297,17181761720),(1298,1531274456545263635),(1299,50583239802900),(1300,188023401275474),(1302,633893309312739995191453434013),(1303,35738289045524),(1304,20804280358),(1305,468418346409426952),(1306,106398017173118718021640212),(1307,9445881522749001547966),(1308,193522435891229),(1312,4058752123908024418352),(1314,18790916101),(1315,139652271947862),(1317,139652338819167),(1318,127008694083768),(1319,14020088513048594579485),(1320,69827377684565),(1321,1035944471051493460),(1322,9076843046387410083975),(1323,9445881518900173889726),(1324,1022420481855627428),(1326,1022418282630906004),(1327,77380661420849018577494191),(1328,9445602261633180622909),(1329,1143993478645424169),(1332,4685968442362645954608),(1333,1134986279256465449),(1334,954842291477291049),(1335,3547144),(1336,18791178269),(1337,1010197459362789713817104908354),(1338,572010485097603134),(1339,20804255763),(1340,1585336894333083733),(1342,18791178259),(1343,20804427838),(1344,50583239639060),(1347,68725987008597),(1348,210015244632161),(1349,4612235510914549817373),(1352,170427658084359),(1353,1144034165945630846),(1354,1657454962383061072),(1355,911201249575474210252008521808),(1356,1860056472005386305),(1357,18790817799),(1359,2293801),(1360,35738289143828),(1361,1585335794821406800),(1362,208924121587772),(1363,1711436584052031547),(1364,1720444884831576111),(1367,15237506058024618049574),(1368,14020966716625669070893),(1369,1711436584052072507),(1370,13577844030244272078917),(1371,869298644079050780),(1373,20605184100368234123130393486312914948),(1377,1477237857751449641),(1378,14094897809208564785231),(1380,18790817812),(1381,175930249584699),(1385,1720444884026376251),(1386,2891784),(1387,981902380337037398),(1388,16576921702),(1389,56631359103017),(1390,1589840494832894014),(1391,57179973910536),(1392,10920940922624901677064),(1394,170982581968993),(1397,197366498344998),(1398,122408425186410819356295234),(1399,119688342092277903713206338),(1401,193520556818509),(1402,140204713017532),(1403,53332622835720),(1404,1585335794821480533),(1405,1720444884832075841),(1408,959366236432547868),(1409,7121271974300132548756),(1412,51509735027119074660946957828498800644),(1414,74357498236005667501834374),(1415,563003285440045109),(1416,56629211299881),(1417,3579091739247865643028),(1418,131407076245695),(1419,4686022494356415168604),(1420,1720444885033402462),(1422,2293767),(1424,252559716987521837668862312452),(1425,950360688592978068),(1426,1396172513696170031),(1428,193520556703823),(1429,9076870068535266394238),(1430,1148548762434330850),(1431,14020088513050138124341),(1432,38388006945228844958449744),(1433,1914090322020597840),(1435,9408979023553499766974),(1436,262470492037476332790507159556),(1437,1720444883556876350),(1438,1720444883556900929),(1439,4058752123909836505136),(1440,4612122919274464075836),(1442,9334921799940239065116),(1443,135805256892580),(1447,15839584452),(1448,15503753325),(1450,15385624957713340080188),(1451,1148557007496159389),(1452,15973802081),(1453,175926223028271),(1454,633883637721724649017456173201),(1456,140203303641272),(1457,8560118009301034123397),(1458,4685941425714160599048),(1460,436900847076204631),(1461,68725987041367),(1462,68725986926652),(1463,1783483730447704105),(1464,116558701961237),(1465,3355779110),(1466,1126035162276708530),(1467,169328817643540),(1469,1139538264241643693),(1470,7268863942938726662278),(1471,864795044384989340),(1472,18790916125),(1473,8560329705974398263431),(1474,119687567288493311217205314),(1475,11363577191111095369757),(1476,115459057173087851018698804),(1477,1842018981268070406),(1478,8707908162161353261224),(1479,1783483730917580844),(1484,1135030259721953367),(1488,35738154598417),(1493,170431215026217),(1494,1720444885033345086),(1495,56629009915912),(1497,609136625549358436971187585161),(1499,13577290084189959888937),(1504,1540401502702059582),(1505,123708884181126),(1506,20771337592410081520240230993746149422),(1507,1333122667527872548),(1510,1148557006153965730),(1511,35738288988198),(1512,262470492037476332793527386156),(1513,1135026966690889852),(1514,9408708777335999340706),(1515,981897982156111924),(1516,633902376256405123706484179104),(1518,981897982156013608),(1520,633902378470293669816944828578),(1522,6198808639032118452264),(1527,127006747828393),(1528,9335047910077265846336),(1529,981897982155915292),(1531,9371648620262064889941),(1532,10847144917140509089798),(1538,75566387103578757971460242),(1540,1144000075715485717),(1541,1008892084881104917),(1543,574468863360720706075104714918),(1544,563003285574426677),(1545,140752992010409),(1546,1139538264241578153),(1550,170979897286676),(1552,1148544913740521641),(1557,1144013267237773364),(1558,13577844077523272212560),(1559,9298167887641705095221),(1561,2535563671855448907461402672087084),(1564,9445881522749001294014),(1565,5704785973),(1568,4058770142156972343376),(1572,1914090321752105008),(1573,22884458516),(1574,15503769639),(1575,15502729255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596745 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140c36484db0981 0xbb417885b71676 0x267436d42e1801a 0xb84388889f07e2) (w 0xa6c14a86af01fa 0xd041a3834d0abe 0x3e607c86c5001a 0x17ba07ec4211051)) (q (w 0x146a14ac0850122 0xb8626384c10362 0xc5e17782ed0151 0x8dc26e85df128d) (w 0xd4626b82e0863b 0xd1c1f885ad08ed 0xbb4054800d069a 0xd4e006855f05de))) (q (q (w 0x234106827917e5 0xbc44a3437b80fe 0x2fbc35743ed85d6 0x15c56a8af888ef) (w 0xb5c13d81f08997 0x2cdc3b381ab02e2 0x111c26586c3179a 0xc7451186af0ad2)) (q (w 0x3e435f85d905d6 0x15641a0834d068e 0xbbc1a986c50ac6 0x2c3218ec2f1001a) (w 0xabc1ab85190ada 0x88411281f102e2 0xc7435943578ac6 0xbc42ac835707de)))) (q (q (q (w 0x3e435f82ef05da 0x341a0834d068e 0xc761a986c50ac6 0x251a1abc447103d) (w 0xd0417582f10ada 0x1b1418e857d001a 0x3418b44cb86a6 0xc5e1a986c50ac6)) (q (w 0x1b94360837b1241 0xc5c223835708fa 0xd341a380f90d7e 0xe7420b800d0682) (w 0x15442be86c30996 0x1b141f786b3063a 0xd1c1f886db06a6 0xc5e0068341069a))) (q (q (w 0x233218ec4d71619 0xd4e20d840f089e 0x102c20f8b0107ad 0x135423b86c886af) (w 0xdee00682eb099e 0x1b6c0ef835713c5 0x23cc5b085bb0d86 0x130417089dd0236)) (q (w 0xbc4213855d09b6 0x88c17782ed05d6 0xc5c56b806d0d66 0x341a68341068e) (w 0xbbe1bd81f30cc6 0x1374006834107d9 0x1744223856886af 0x1b6436281370afa))))) (q (q (q (q (w 0xd5c1f986db07db 0x1b435982ef0d92 0x2b5c1bd81f30cc6 0xd341a08347062e) (w 0x157418e42ef801a 0xbb417888ed0d92 0xc5c56b82ef06f6 0x341a68341068e)) (q (w 0x28a400b86a685df 0x137436486af063b 0xbac178894709ae 0x13417786e5075a) (w 0xd041a3831715ae 0x1b6a1bdc00d069a 0x111c09b447787e6 0x8bc1f686c88997))) (q (q (w 0xc5c56b82ef06ae 0x341a68341068e 0xd041a3834d08ee 0xd5e1bd86b3001a) (w 0xdee1bd83f30d65 0x1b64364855d06a1 0x2b5c17682f10d8a 0xd1c1bd86db062e)) (q (w 0xbb6006834d0682 0x251c26b84ad0d91 0x135417582f10b12 0xd5c357831715ae) (w 0x341a683470682 0x135c23a85688683 0x1b0c2be85d1028a 0xd5c1bd82ed0682)))) (q (q (q (w 0xc5c17582f105de 0x516006834d068e 0x2c62176c5830c45 0xecc4f842ef8a16) (w 0x105c1f787ea85e3 0xd0604185e6862f 0x1453b885d000d 0xeb42c28838869b)) (q (w 0xd5e26e83a486a3 0xdee470884b10f1 0x204c05dc2610175 0xd4a1d2c04d075a) (w 0x121c242819b0522 0x204a0cdc2c3057a 0x1644824353882e 0xfb608787aa80b3))) (q (q (w 0x52223ac3f31001 0x106c24341498c66 0x2bda256c39708ef 0xe743ca854980ae) (w 0xfbc4008a4b1002 0xfb63f583ed07e6 0x20222acc1e10e5d 0x161626b856595b6)) (q (w 0x3da2dbc1e10ea9 0x2d3c2b240f7847e 0xc41ea81190322 0x1fdc1f9880103e6) (w 0x3da11fc79507de 0x3fc3df805709aa 0x1dbc05940f78f2a 0x16da2f3c0570116)))))) (q (q (q (q (q (w 0x203c304884111ae 0x2c4127825f0fb6 0x2c2311c81300ae 0x188c319c9611416) (w 0x125c4a3462380ae 0x10fc311466389ae 0x3fc20585e70e96 0xfbc3fb83f31002)) (q (w 0x198c2b246238f2a 0x198e1f787f70f2a 0x1cb41cf84d515bd 0x6340c780d901ca) (w 0x200433182f311f2 0x28020c7c79500ae 0x39402f806f03a6 0xb427880530e5a))) (q (q (w 0x126424f89190052 0x135440080ff0efa 0xf5c2a985850f2a 0x1e540c7833f05f6) (w 0xb61f787f71002 0x1d2a029c41f0bcd 0x7cc4098053005a 0x1fdc1f988010f2a)) (q (w 0x188c07b823f07de 0xb41178564805b 0xfcc40083ef0fee 0x2902016c79503e6) (w 0x4da029c1c909aa 0xe441b7405f88a6 0x124c058406f889e 0x12e207bc04b0256)))) (q (q (q (w 0x3ec29e86d1033a 0x2c9414b88890cb2 0x1a843a340fb8252 0x18cc22780ad003a) (w 0x121420783170fee 0x203c1ce89ad16da 0x191c41d88410fb6 0x2584327889f0c22)) (q (w 0x23c0ee418f84c2 0x3dc24480fb0106 0xa6448781e10616 0xfbc3fb822f1012) (w 0x7cc07f87db101e 0x1bc42a2823681f7 0x162407d87bf1106 0x46c3a840fb805a))) (q (q (w 0x20cc4e0804700aa 0xc2c1f988011496 0x1fdc11287af1012 0x152a0cec3ef09ba) (w 0x271438e801d04ea 0x184c41d87db03a7 0xdbc36086b5061a 0x4ec229805f090a)) (q (w 0x178c4008a47073a 0xb143df41dd833a 0x3fc07d881303ba 0x199c47b40fb805a) (w 0xae412981fd11c2 0x220a0eec08b01fe 0x1efc07f819d031e 0x3ec3a5847503ba))))) (q (q (q (q (w 0xb63f583ed005a 0x165a07dc05715c1 0x18ea0c7c26309ea 0x125c4a5419d8726) (w 0x1b0450b86b683bb 0x5f40bd81fc847f 0x125c56c8b2a83fb 0x78404589aa84c7)) (q (w 0xc5e5768640858b 0x1c721f6c45902a1 0xdbc35a8303189a 0x1921b7c39d090a) (w 0xcb409b4065836a 0xfcc3d0839d135a 0x133c4bc86770d6a 0x156c3d287990f36))) (q (q (w 0x15f411787a30786 0xfbc3cf87a90ba2 0x72422382be865b 0xcfc1b18b4f0ad2) (w 0x84451b42bf8f2e 0x15ba108c5d10ab6 0x135c28c4475844e 0xafc221834908ea)) (q (w 0xafe23c855b0276 0xc0402380090b99 0x125c179836310de 0x1dfc26e8c15094e) (w 0xa3c1458189057e 0x9143ce85d10afa 0x21cc0638b7f0422 0x1ea41968af50b5a)))) (q (q (q (w 0xd8c5a787668423 0x2e461c847117ae 0x17442ad8b7f0422 0x16b4439832d120e) (w 0x84606387a915ea 0x2e405684471039 0x1d4c1088bcd13be 0x21cc063840b0f3a)) (q (w 0x8463d4832d0b5a 0x2f5c23985170c29 0x1cd443f82890862 0x1d4c4398af50422) (w 0x241c2e8857d0b5a 0x2cca108c7a9065a 0x121c3d186bb099e 0x102c2188bd708b6))) (q (q (w 0xe742e8875310ca 0xffc30f8b14857f 0xafc4e684430692 0x140c0d981770476) (w 0x13ec4e380b90c2a 0x15f43a984f109f2 0xcb448384790ba2 0x6cc0bb42bf8f52)) (q (w 0x8ce05c86150466 0x156c367828b0ecd 0xd8c5a784410ba2 0x8440c68233138e) (w 0xcb4483875315ea 0xafc2d688730f52 0x3ec5078a9e87ff 0x2dfc11b877f0eba))))))) (q (q (q (q (q (q (w 0x11045a787a307fe 0x63411989c706c6 0x21cc57a821101fe 0x156c2d68753057e) (w 0x1ea419689070ba2 0x8ce1f887a08423 0x1ea419689070422 0x1b6411787a28423)) (q (w 0xafe3d482110f56 0xfb410882a10f55 0x8443d5839d0a0a 0x2b40258aba865b) (w 0xe441f6c01d0162 0x12142408af30c12 0xffe22c8857142a 0x4fe1cf85fb027d))) (q (q (w 0xcb43cb85df046d 0xafc3cf855f0f52 0xe7e53a83fe865b 0xcae179832b1859) (w 0xfbc3ce829b073d 0x8443d587a50f32 0x1e8c3d487ad0f2e 0xcb615f879f065a)) (q (w 0x15c4ef841902e5 0xe7e39a832d0efe 0x1e7415f83ef0f3d 0xe7405a439f873e) (w 0xffe3d184d30f8e 0x184c244ca9f0efd 0x1b9c54a44998dd2 0x27cc0b389d1171a)))) (q (q (q (w 0xfbc40d830313da 0x2d64281849709ae 0x84402b84d5073a 0xafc3cf832d0efe) (w 0x189457744b98f52 0x1e943cc848d01ba 0x1eec17b82f50246 0x1b743708929126a)) (q (w 0x134c278852b0dd2 0xcb43bf80570f46 0x8443d587c70f3a 0x259a246c39d0972) (w 0x87228bc9850d96 0xe7424685a50ae2 0x12e43d182110f56 0x1ea42ef839f0502))) (q (q (w 0xafe15f879f07de 0x1eac1ff8a990db9 0x1e8c196877f0422 0x84615f87970972) (w 0x1e843d483f3120d 0x8443d083f10422 0xafe1f8879e8423 0x26ba196c3a115bd)) (q (w 0x44425084a306ca 0x1ad44318b88873f 0x15cc20b847d07ff 0xffa246c39d0422) (w 0x12da1ffc2110ae6 0x12de26989f50cfe 0x11862e3846105ad 0x1c644dc89c50d69))))) (q (q (q (q (w 0x1d4c14782af16ba 0x1c6428e86c08973 0x12e416c80e5090a 0x12e622985d9073a) (w 0xa3c1f28a230f45 0x1dfc3ce82d9075a 0x1e8413e83f301d2 0xf962ec87530972)) (q (w 0xe8425f8a230f35 0xb7402b81d90e32 0x133413e80e90efe 0x9b42ad85d90ade) (w 0x1d4c1f28a010562 0x1e8c609877e83b3 0x114c1ce805f0a92 0x1e7c0ec87a10bb2))) (q (q (w 0x1dac1b787a283b3 0x1e7c22982250efe 0x295c343426d83b2 0x10b406c427d8ab6) (w 0x13f40c88bd70066 0xd742484191819e 0x2d3c08a83010872 0x20ac2e181910942)) (q (w 0x116c07482110b12 0x17641f9849709ae 0x4563a985131402 0x10e406a807b0485) (w 0x33c0c581770a02 0x280408a82db030e 0x125c1f982630a26 0x1d4c3b587a309ae)))) (q (q (q (w 0x156c2d682110b12 0x8943bf879f0bb2 0x9b43d080e903b2 0x3560f387d280f7) (w 0x2a8c08ac3ef0f39 0x2a7c30986c1073a 0x1ec1f887a10422 0x1ee2ec855b0d3a)) (q (w 0x5a203ec07d1359 0x212c360818f0c86 0xa8c154860b0c26 0x1e644ef8a81015a) (w 0x1ec39a841f0f4a 0x45410883f10f42 0x1e744ef89b082d3 0x1e7c03d87350422))) (q (q (w 0x28843bf418782d2 0x24d41ce879b1586 0x133451189ad0d72 0x1e8420f879f0ade) (w 0x894244418f8422 0x26b43608613031e 0x107c0b485d90ab6 0x1cd41f987a10422)) (q (w 0x99203dc18700f6 0x1c320b4c2a50556 0x61e2d987130a2e 0x63e22c848d0f39) (w 0x63a0c8c3ff0909 0x63e03d87ab07de 0x63c3cf84510321 0x63e03d87ab073a)))))) (q (q (q (q (q (w 0x1e84165807b1855 0x63c119407b831e 0x64662589c2831f 0x7665648a0910c1) (w 0x1ee0c7807b0f3d 0x17a2032c38d00c9 0x1c220c7c0510096 0x5a2119c30f060e)) (q (w 0x102c10141698536 0x9b629c8afa8407 0x2f82152c5630649 0xa9216dc5d50ac6) (w 0xe4423e43258baa 0x13645c1435d88aa 0xab40a8436f892e 0xffe5c580ac87cb))) (q (q (w 0x1492216c44d1199 0xa745e244898b06 0x123656582c10586 0x234a1c8c3911651) (w 0x248c4cc44918ae6 0x225c3608651012a 0x6cc28d40958d6e 0x125c26c8c148973)) (q (w 0xbc1b383008a2f 0xd060478340805f 0x1cfa28cc67d015d 0xef44cb451d8116) (w 0x6b60d689128a4b 0xbb628882ed0029 0x26e04d809f0289 0x27e3c3804d0f11)))) (q (q (q (w 0x77224fc2ff093d 0x125c17f849f059a 0xd9c5a742cd89ae 0x5c42c3436786da) (w 0x135c131436d93da 0x8340f6814484c7 0x20aa2a2c213022e 0x103c502454b801a)) (q (w 0x15965798481090a 0x15a610b8bf90431 0x14222c2c22b042d 0x2c622d9c071037e) (w 0x86a0d1c8230346 0x2822e3c3ad0e0e 0x13643ea40a18866 0x98e254826289b3))) (q (q (w 0x13da0ebc0a503ad 0xc1403744f789c2 0x3ee26980fa80df 0x2d92172c2e50f85) (w 0x15419645cd899e 0xb8e1718374865b 0x27aa038c65f00e1 0x24c3d443758a4e)) (q (w 0x179e30b87a88a4f 0x274a2fdc00f0289 0x185e24b8bef021e 0xa32311c5cf1025) (w 0x11641f2428d82ce 0x15d41fc859287cb 0x18ee0c780b087f3 0x1054206841707d9))))) (q (q (q (q (w 0x2c402583fe87db 0x197e130886a87ff 0x2bea116c22d0b09 0x2f42070c29b01c2) (w 0x8641ef8377033e 0x210441d83e110ba 0x178c16c458583c2 0x146216cc22104f2)) (q (w 0x13dc295451980fe 0x19fe1f887ee8cc7 0xfcc3f14683809a 0x24c44d646838d06) (w 0x85c53081f88d3b 0x223c51446af83c2 0xd641f046bf875a 0x307430c46c39076))) (q (q (w 0x22fa363c7a90a4e 0x13745108b4701fe 0x225c04983cb05e6 0x1a7c012806d0ca2) (w 0x202c51484cf0d4e 0x185c3634025875a 0x21dc4098497073e 0x201c26d8c1316c2)) (q (w 0x1fa43c98479004a 0xf6c1d340258fea 0x921edc4e90536 0x1fa2012c3f107e6) (w 0x30ec3de46c787e6 0x9411187a9044a 0x264a012c6c70f26 0xf8418189e10236)))) (q (q (q (w 0x1dac4038057075a 0x183c49b86091076 0x9402b80b10d8e 0x1b2628989b28d8f) (w 0x1b362e485cb02f2 0x61a367c24500ed 0xfc43fa46db8a0a 0x1b92363c6c70dcb)) (q (w 0x1b0a372c0250ed6 0x307430484d7092e 0x15740f080930026 0x88451146c3875a) (w 0x1fa436182110e0f 0x201c1f883f30fea 0x1b1c3de88770dca 0xc72012c02508f2))) (q (q (w 0x12bc454431d875a 0x19bc29388528d87 0x1ffc22983c50f7a 0x149e2668793004a) (w 0x188a363c0251731 0x100c3de45278a4e 0x100e40980250ffe 0xcfc311c0090745)) (q (w 0x1b9624b82e1161a 0xf2c4c189450a55 0x1a7c35188970dc6 0xd945e983f7104e) (w 0x128428182f309e2 0x135c5ac849703ba 0x1f5c40580ff08b6 0x7841d681210a4e)))))))) (q (q (q (q (q (q (q (w 0xfde01287ff0f26 0x1f4c1ce81850a5d 0x140c1188b6f0286 0x202c24a8b59017a) (w 0x21c2f488070fae 0x7dc0fd8983012e 0x1a8c49486510dc6 0x149c3eb86a70d3e)) (q (w 0x1e4c0f083ad0242 0x204c1fb80250ffe 0x2c32043c827100e 0x1b1c0434097934a) (w 0x26fa043c7a90bce 0x1ffc0f0812308a6 0x21c3c983ad004a 0x17cc40640878f52))) (q (q (w 0x24404286b50092 0x1a9c41d840d14de 0xeb4413889d10a6 0xa5c36688cc8093) (w 0xb041cd822b051e 0x184c33586c11226 0x113c2248a9f0c22 0x202c0e48049088e)) (q (w 0x201c2ae87790fae 0x100c01287ff0f26 0x1c1c3de40498572 0x12640380870092) (w 0x943ff83c50f25 0x21c4638882810f 0x2d642818049075a 0x12601287ff100e)))) (q (q (q (w 0x126024876b0f25 0x30ba043c6d9100d 0xd6450e40bd804a 0x22045104121983a) (w 0x50e11282b90ab6 0x61624b839f0c2d 0xf0c26684cf100e 0x2f403682110446)) (q (w 0x1c22024c80b0092 0xf341e483af0762 0x21ec264837c8463 0x7043e988ae86b3) (w 0x6761d7819c8383 0x112419e894508ed 0x2eda1bec7e7089e 0xf161ce813b0932))) (q (q (w 0x6b208ac4170229 0xe741e28b3f0b1a 0x98c2eb85030f42 0x16b426a81c91446) (w 0x15c03d87970422 0xf141a287aa878b 0x4ec113876b0f46 0x11441a543c580f6)) (q (w 0x92c0f380768697 0x227c49f837c87ef 0x264433581270807 0x19aa093c1bf0582) (w 0x2dc35c44038806 0xfdc15d864306fa 0x84403d8797024e 0x100a23bc7a50f32))))) (q (q (q (q (w 0x11dc3328669096a 0x11de10887990f4a 0xec01e85c70131 0x400180b1015a) (w 0x85c01f84448003 0x1824420883b0436 0x96c0b286070002 0xaec16082bd037e)) (q (w 0x1e6a000c3f7098a 0x18f4315812d0952 0xb042a081bf07c2 0x19ac10d82170576) (w 0x182430888411076 0x1ec3cb83f70f4a 0xc2c09640038422 0xee0df863d0c56))) (q (q (w 0x21041a6832700d9 0x1dfc01d82c10cca 0x7405680b107ee 0xf143d280010006) (w 0x1ec3cb825904b6 0x20ec5e0403b8422 0x263c53b403d9082 0x18ac2f4812d112a)) (q (w 0x199416081bf0c7a 0xfdc3cc803b007a 0x1e940008003003a 0x1ec3cb8259078a) (w 0xa54165403b8422 0xec4c881bf0c82 0x2b41fb879904b2 0x1e843d280010006)))) (q (q (q (w 0x1e5c10883c508ee 0xfe419e400380f6 0xf442584f306ee 0x199c49f89b7138a) (w 0x1dc15e853b0cca 0x1e643d280010006 0x603d87970422 0x3fc4f0862f03b9)) (q (w 0x25440a38bc70236 0x1e5a001c057126a 0x6000807b0532 0x190201dca190161) (w 0x415f403d852a 0x1c400d8b5a807f 0x214025818f0bde 0x184c42580ad0162))) (q (q (w 0x26b436086b70cda 0x1e8408a821080db 0x106c31f4071807e 0x19a435c801b135a) (w 0x96c20f86bc8037 0x1adc29c89588133 0x4b600186e0822b 0xe745ac8503016a)) (q (w 0x1b205ac4d50392 0xe2036c9ad0042 0x1e940364165883e 0x1e5c01f87a10f32) (w 0xfbc3ce807100f6 0x610880010f3e 0xfe53e863b0d09 0x1c64a9839b0722)))))) (q (q (q (q (q (w 0x13da03dc5031511 0x4e2108c2ab02fe 0x14419a41398082 0xb2e1a48488857f) (w 0x29dc0c7822d0c79 0xd264688000864f 0x2b5a077c0ef0de1 0x21a6c42b086e)) (q (w 0x11bc56b43c584f6 0x160c2e4444588d2 0x2ad419a44778ac2 0x95c1ce86770dba) (w 0x288c26b85031106 0x943ff82b916b2 0x125622985488913 0x1dac40384d50911))) (q (q (w 0x1226110879300ae 0x122624483ef0fe9 0x126652c85eb0425 0xa942b18bcd08c1) (w 0x1fa2230c00d0afa 0xd7411844b58832 0x133645089ac86bb 0x1fa206ac1e901a9)) (q (w 0xb2a0f4c7f50092 0x21043ba44f788e2 0x105c1e445278c8e 0x160e0ed815a8ac3) (w 0x3d223fc09508fd 0x116441640f58126 0x179e57287748b8f 0x25ea2f5c3450fd5)))) (q (q (q (w 0x181e228889d0a72 0x29fa317c24f16ed 0x107c39e4677930a 0x1dc447146bd882e) (w 0x46405381670022 0x135c24b855d0062 0x7744fe84a08063 0x464053c4d7092e)) (q (w 0x4b609688fc8d8f 0x1492366c5df017d 0x59c5c646f183e2 0x45c5c647078a36) (w 0x251c28083010942 0x59c09a89a5067e 0x125c47184c30982 0x1bd637a82c2826b))) (q (q (w 0xf32388c08f0e8d 0x2ad43ec471992d2 0x1a1c281839d09aa 0x1aa2343c4d7092e) (w 0x2e32397c1f90106 0x1b8c34347358a02 0x1c3438789350d0f 0x1a1e2cd86868e8f)) (q (w 0x1ffa3a8c53b165d 0xe245e14753804a 0x1d5e00783a28eab 0x150e3d885430f65) (w 0x6360c4818d02a5 0x3e23adc5d90f5d 0x88c0e382871042 0x1d8e12c864281f3))))) (q (q (q (q (w 0x1cfa3a8c75103f1 0x1a3b6c73d009a 0x2b441385391516 0x1b04309889d003a) (w 0x120435a883b04ea 0x63c0378684800f 0x13c457a476f8106 0x15c0e481488ee7)) (q (w 0x10c422087d08ef3 0x1b1652a86c48eff 0x1fdc02683c30309 0x1aba3cbc4db0446) (w 0x1efc2f1822501d2 0x196c327883904aa 0x24c1d288e70e96 0xfd40f0804d0092))) (q (q (w 0x1fdc1e187970002 0x15c0e4846a874b 0x1e5e17981dc8d5f 0x15c01d479981fe) (w 0xe943ca87f7075a 0xa5419081c08077 0x2acc5588091010a 0xeb400281d9078e)) (q (w 0x225c186804d0092 0x183c49b860b1096 0x11aa042c6110cd6 0xcf431f860300c6) (w 0x1404284210826 0xc1402b804d0092 0x19ac304861b061a 0x15c058880f0c22)))) (q (q (q (w 0xec3fb83a50f2a 0x178c54388008077 0x884026804913ba 0x135c3fb803b0f7e) (w 0x108420985848077 0x16dc0ec86090202 0x1241d680050026 0x203c031c093009a)) (q (w 0x1e5401d80010fee 0x188c3b8403b874a 0xc0c2cc8330810b 0xd941d18009161a) (w 0x3fc0ee84a105e6 0x15740498057117e 0x125c2c4813b0786 0x14ba080c4d509ae))) (q (q (w 0x1ac531872d0742 0xd840ee81190052 0x2e341b384f106ca 0x59c0d581b50e6a) (w 0x1b8c37289ed09aa 0x98c28181010c9a 0x15742c4849709ae 0xa609d81f30786)) (q (w 0x2a4c080c00b0de1 0x14545c684f90f4e 0x6d624b816702e2 0x146c586833f0f9d) (w 0x6d40e0c49713da 0xf0c2ae84d704c6 0x4ec01488130076 0x2384079402983e6))))))) (q (q (q (q (q (q (w 0x6d61f8803a81e7 0xb5411c80e51249 0xcfc25c82e10fba 0x98c1b7839f0746) (w 0xec1e1855d092e 0x9143a5822509b6 0x2c3c07a85f10f7e 0xa43ca81e11026)) (q (w 0x1efa07ac1b51002 0xa43ca87ad1876 0x14c449086e88053 0xa407a41d9873a) (w 0x1c644f80708053 0x2002079c0f31071 0xb560da80f5816a 0x1b9418c809b0a89))) (q (q (w 0x88405f82790bbe 0x4ec26b82d50f7e 0x401d83c30aba 0x9e41ab42d58052) (w 0xa400083c30f7e 0x3e2182c2d50f2a 0x23d401d85e506de 0x136c2ae80290002)) (q (w 0xc1415c82d50f2a 0xac2fa40f9836a 0x23d430b8bef01a6 0xb5626b84970aba) (w 0x2cc182c6870c1d 0xb543ca80570643 0xa4000803b0786 0x6d440080f91812)))) (q (q (q (w 0xa41ea87ea8053 0x7cc11785e48077 0x6d601586c481f3 0x55c0ad81890089) (w 0x84c0f581ed036a 0x3e40008a5d041e 0x157426d802d0ad6 0x2db43b740f98052)) (q (w 0x140dc81af136a 0x6d65b58255101e 0x1bc00286570035 0x78412a807716d6) (w 0x23341cb819a8037 0x184c0bd866b0d82 0x2c40d786330c22 0x86408d8155008e))) (q (q (w 0xa5c14881b50036 0x204c12a8b6b00ee 0x23d4000822f03c2 0x1e5426d806f01f2) (w 0xb440780050aba 0xec1f787f70f7e 0x3d440080290fd6 0xa43f583f30f7e)) (q (w 0xa41f987ea8037 0x3d61108b028077 0x20041ce805715bd 0xee17984d50076) (w 0x65452a80e500b5 0x128417d80a71292 0x157426d849709b2 0x16e11283d50f5a))))) (q (q (q (q (w 0x1d2c130841f133d 0x125c250805b09e2 0x1eb440984db005a 0x1ebc2f18801073a) (w 0x16e00d80290fd6 0x87c09881d102a5 0x8941ea805b0002 0x1df401d879509b6)) (q (w 0x6c01487eb005a 0x6e01487eb07a6 0xee00080a301e9 0xa4016801b03b9) (w 0x1a9452e8c208037 0x187424c40298146 0x125c25081dd05f6 0x184c41d81d2805b))) (q (q (w 0x267400286c10d6a 0x4ec254845305ce 0xa6087802880b7 0x49a053c10f0059) (w 0x141be8643052e 0x8342aa8c2081eb 0x3e611180a30d4a 0x100c44f829101e9)) (q (w 0x556002866b098a 0xaf20cac29107ed 0x5540028127064e 0x1b044c286130162) (w 0x286a093c19501ea 0x1a840938297080a 0x184c41d80b1003a 0x3d436086b5130a)))) (q (q (q (w 0x83207ac195000a 0x10d4610828d0aaa 0x6ea093c22309b6 0x136c0c241558b7a) (w 0x5561ce8154830b 0x8da0cdc6490ff9 0x9441bc41b58bc6 0x149411d80b88377)) (q (w 0x7bc30f41d388e2 0x9b41e3421f8b02 0x22b4261422f8e26 0x8ba11dc04502ee) (w 0x265432a8985112e 0x85c06a821a845f 0x146c47140d5800a 0x18dc2888bf084db))) (q (q (w 0x3a148c55d0c2a 0x6a007c7a70202 0x2f544de4101868a 0xd0c16642979392) (w 0x14540e042cd85da 0x70626b855d08b6 0x66628981990b75 0x2cb2193c98b03b9)) (q (w 0x5d21abc55d0ee2 0x18da0bac4a101fe 0x29443c343658ba2 0xe5e12d80e086f3) (w 0x1e4a1d2c29b0c0d 0x1e3c44c43c797ca 0x3d43c943f79226 0x1eca07ac78f0f12)))))) (q (q (q (q (q (w 0xe5e2b9873f072e 0x17ea1e3c3c70f01 0x1abc3da4015802a 0x6400a44038f16) (w 0x125c0428134802b 0x1b620b806c8033 0xdb42c3817111c5 0xe8c0f683430c3e)) (q (w 0x15743728497028a 0x2a6c1cd8b38810b 0x1d1c03d404f809e 0x1ee3c08b5900ae) (w 0x24ac10d8c4f07c1 0x2bec389870d130a 0x19dc38944058536 0x101614d8afb080a))) (q (q (w 0xc9a0c8c08d0321 0x1b92193c4d7092e 0x80430f86c906da 0xd0c1e083270226) (w 0x1dc400889e90032 0x157426b84970446 0x10dc10385aa88d7 0x24ba21bc97109f2)) (q (w 0x4f42d385150afe 0x10ac2ce8c04827b 0x2d3c1008207027a 0x2dec21b830103ba) (w 0x1dc4008800908d6 0x135c2ae89e9092e 0xa6c5e7413d8446 0x1ec402687b28403)))) (q (q (q (w 0x27c1008262840f 0x81c24b84c30236 0xfd42b5813d026a 0x157400084d70446) (w 0xe5c2028542827b 0xf0430f820501a2 0xd9c193801106da 0x643aa85030686)) (q (w 0x6142b986e5026a 0x123c245801b0ea6 0x4f45118b610bba 0x135c000855d07ea) (w 0x130c08d84ba81a3 0x135c24b855d04c6 0x416a878b00ae 0x3fc0a4413d87e2))) (q (q (w 0x1b8429684f10942 0x125c26a81c90006 0x140c3c5805709ae 0xfc400082d5027a) (w 0xe06883f10f6a 0x3463da83f10f65 0x4f628884731275 0x4100c2230805)) (q (w 0x1262102c00307e6 0x5240d780ff048a 0x135c02b84d50392 0x1ed400082050f16) (w 0x25320a4c00307e6 0x136c47a81af892e 0x42ae82050292 0x77c06141498006))))) (q (q (q (q (w 0x30e30488410432 0x30c05880471191 0x136c00089e10236 0x96c07c87408187) (w 0xa42f240f9848a 0x52426d855d11ea 0xa6000800307e6 0x6340c482390185)) (q (w 0x29745918b2d0332 0xa40938547021e 0x23d42f285ad0ed2 0xfcc0a484db0aba) (w 0x162014c0010006 0x2e840a287251162 0xa403f80a5013a 0x136c47a85e501f2))) (q (q (w 0xfcc3da80010aba 0xa60a487530006 0x2c8c14181991659 0x1664ee821314ba) (w 0xc1f980290805 0x400183f30402 0xa633781008007 0x296000800309ae)) (q (w 0x29e0008221014d 0xc9c250861d0425 0xc6404281170066 0x1764042c6e507ce) (w 0x125c26b82d50bbe 0x2943f683ef0e36 0xc110855d0952 0xc1108a4d0002)))) (q (q (q (w 0x2141fa40038002 0x125c00184790aba 0x288c2ef84d70cde 0x2122042c0010442) (w 0x6c04284890e8e 0x135c511866f0bbe 0x884001813b00ae 0xfbc04240a58002)) (q (w 0x5a2042c0a50f12 0x2962b985b514e2 0x29422a844b0679 0xffc07e858f09ea) (w 0x184c44b884b10c6 0x257436086b70d6a 0x15cc1ce80051546 0x8840c240a5882e))) (q (q (w 0x1eb405380010f5a 0x2042c08509b6 0xa626b80850052 0x111c22885c90035) (w 0x15742a783ab07be 0x13d429840858006 0xe7407a8503038a 0x1e4c1a5801b04fa)) (q (w 0x182436e8a9f0f02 0xf6401480030952 0x1e0401c8792814f 0x31c00280570187) (w 0xf5c23b82fe81eb 0x26b4242840b088e 0x3d405886130d82 0x424e80a3073a))))))))) (q (q (q (q (q (q (q (q (w 0x95c00d827d0a22 0x29c41d80850052 0xfd424e8a230ada 0x4001847907b2) (w 0x15c1828a9e810b 0xc0148781014f 0xc06380050072 0x1ef426a87788073)) (q (w 0x16407f80390f26 0x28c01482570036 0x1be42ae856713d2 0xfd400080850ad6) (w 0xe6001847907b2 0xe43048a9f0185 0x14042856b0df2 0xfd406380290002))) (q (q (w 0xe6001847907b2 0x16637c856b0939 0xe601c805b0005 0x714291877b04d1) (w 0x24d44998315037e 0x1b0435c82f50cda 0x26b42668675067a 0x29d400283ed07fe)) (q (w 0x21614d893d073a 0x6fc0e2822d1199 0x1b0449982bd0736 0x21430886130cd6) (w 0x144208863127a 0x1212042c29b14ea 0x1ad41ff839b14e6 0x29d41ce80850c12)))) (q (q (q (w 0xa6c002878f0f0e 0x21600184a9016a 0x2d6428184d50259 0x21403d40c38006) (w 0x31c000858900b2 0x2bb202cc0030052 0x105c434864109e6 0x6f40e18b190ef6)) (q (w 0x30c3a387b10a06 0xfbc1ce84d516b2 0x1ef43d980570ae6 0xa400287b90f02) (w 0x1ee00180b50006 0x1e4c1f780a50f0d 0x16403d87890f1e 0x1b202cc0390006))) (q (q (w 0x13245ee406d800a 0x174409e82870eee 0xfbc3c3806d0f26 0x42ae87890f1e) (w 0xc05a807b8006 0x21602c801b0072 0x15ac376800916f9 0x11c423b89470746)) (q (w 0x125c1f780010686 0x2d5430540a589ae 0x8a413280b101eb 0x1d5c193811302ee) (w 0x105c0de81c3014a 0x1ee406387bd0186 0x116c26b849700ae 0x9c43d983ef0f62))))) (q (q (q (q (w 0x2143c08b590a26 0x400180290072 0xe602c801b001a 0xe42e88bf110c9) (w 0x2145ac845b0a26 0x6c00680290006 0x2e0c1fa403980b2 0x51202cc0a30136)) (q (w 0x10c2f28319038e 0x144c5b184c702b2 0x1a9409881ab0a2a 0x11e424b8b5900b2) (w 0x23d411180290006 0x10e26d855d0002 0x2d6400140398072 0xf3c1b380d680b3))) (q (q (w 0x7ac11e861f05da 0xfbc05183570566 0x9c402180290aba 0x125c00680010366) (w 0x21602c80390b82 0x10c147805300f5 0xf6402c80390a06 0xc23c808507ea)) (q (w 0x99407a8a9e80a7 0x6f40e182b30452 0xa443de80c3082e 0x14c3dc87810f62) (w 0xc2df85c3010a 0x340148043018e 0xad402c80390366 0xe626b80290072)))) (q (q (q (w 0x1bca021c0a70005 0x19ac3c78781000a 0x2c430986c10c22 0x12a442086d3031e) (w 0x1ccc0148003000a 0x63a029c62b0072 0x182405680b10102 0x1e3c002868500a6)) (q (w 0x2da2029c0390e66 0x18da02cc4490822 0xf1c22d85d10d1a 0x15a442d844707ee) (w 0x20402580890c5a 0x184c41d80ad0162 0x1ad400d866d130a 0x107441783a50d82))) (q (q (w 0x1ccc037805900a6 0x12a402187810e9e 0xa401c80050aba 0x10e001847907ea) (w 0x10c3d980b50f11 0xa021c0290006 0x2341904053816a 0x15c02987370f62)) (q (w 0xfbc00180290072 0xcac1e640538086 0x184c44b86e30166 0x26b436086b70d76) (w 0x2340018419073a 0x14c3c380390e66 0xfd201cc04307de 0x179424b81af01a6)))))) (q (q (q (q (q (w 0x88c014800308f2 0x136c2ae800111ea 0xb40c240038072 0x136c0008223021e) (w 0xe426d8003086a 0x142c35640038002 0x5dc289801a8053 0xb628182290ef6)) (q (w 0x5201ccadd0901 0x174426485a707fa 0x2c0f840438afa 0x3fc29388be80a7) (w 0x1ee12982c480b3 0x21c431b84f90889 0x1f7a040c5dd0eca 0x20400d808592e6))) (q (q (w 0xc0f980c907ea 0xd45a740818aba 0x1f7a01ac4d7092e 0xc0f980c900b2) (w 0xf34066869a80b3 0x6c02c81dd05e6 0x204205834d0326 0x3243ef83f50126)) (q (w 0x261a02cc00303e6 0x2064f0814b0d62 0x167c1c485151446 0x2d3c0ee8ad709f6) (w 0x2d641e9842f087a 0x32402c83f30fda 0x202044c00303e6 0xc0f983890a2a)))) (q (q (q (w 0x2426c80968103 0x8d4176409b892e 0x21c431b804309f2 0x23542ae81770a36) (w 0x2dd2052c4d7092e 0x127a061c3b90afe 0x5c40f880c3124e 0x52c2138011014a)) (q (w 0x2354040809b0232 0x3243b2855d1446 0x135c24b800303e6 0xb840d88c0e8103) (w 0x87a04dc51b0fba 0x5dc09983470776 0x26c1c4851513c2 0x2d43c485170222))) (q (q (w 0x15ac2ef85d10f66 0x125c3b2855d0102 0xfcc3f68b5909ae 0xc0f980c900b2) (w 0xda43c440818112 0xbac32c81330b36 0x27840bb821f0eea 0x116c1c485150036)) (q (w 0x1fb41ce8b590eca 0xc0f980c907e6 0x125c26b867b1202 0x2040ee83d105e6) (w 0x9bc2d3409b80b2 0x443d981f10bbe 0x15743c48097016a 0x125c00181f30192))))) (q (q (q (q (w 0x10c28d409789ae 0x8ea052c171046a 0x25c05280451766 0x15fc06186ef11fe) (w 0x19ec1e8809b15ae 0x224040832703ba 0x1641f987ed16b2 0x15743b2849709ae)) (q (w 0x16600181f30192 0xfa427d804513c1 0xd0c47f80350f4e 0x135c24b805907de) (w 0x7c400586ef0aae 0x1ec2005c00303e6 0x11c2dc809300f2 0x145c022824502b2))) (q (q (w 0x6c3ee856b0bbe 0x168c38385a901fe 0x5427c832710e2 0xc0f985510016) (w 0x135c24b805907de 0x2bec3d8400b96b2 0x18244708863117a 0x1ec2022c1e10c16)) (q (w 0x1f94481407992e6 0x22f40be8247163a 0x194449982bd1236 0x2bec389866d130a) (w 0x11403c81e10536 0x65c1f3861f0ae2 0x146c170813b0f5a 0x21c438380ff0036)))) (q (q (q (w 0x149400a84f9064e 0x7cc2ae84a90016 0x2d6428183ef0006 0x2e02c84d7092e) (w 0x16bc12e824d02d9 0x1b0401080950ca2 0x2fc43d88737135a 0x52010c40b0f72)) (q (w 0x1332022c4310882 0xa6c509873d04a6 0x5dc00d81970042 0x4ec3d6851706fe) (w 0x102c00684d7092e 0xfbc001800b008a 0x167c383402180b2 0x1574113847511e6))) (q (q (w 0x135c24b800303e6 0x1e9c029861e8103 0xf9c5c684f90b3a 0x157428d82e102ce) (w 0x1641f7800303e6 0xd62029c4d7092e 0x14c2be82db05d2 0x2c02280210102)) (q (w 0x3402c83ef07e2 0x30ec3da400b96b2 0xfbc00587e10f5a 0x2e001805907e2) (w 0xd8c0b3887104d9 0x3c27c8b4f171a 0xc0f9855d0016 0x135c24b805907de))))))) (q (q (q (q (q (q (w 0x146c0e980148017 0x15745c688e309f2 0x135c24b800303e6 0x1d02007c17102d6) (w 0x1ed4022829b00f6 0x146c1f48b590812 0x74c121801b05c2 0xfc4001855d077a)) (q (w 0x16040b884d7092e 0x164005800f0f5a 0xbac1df821e8043 0x13e41938b4f0222) (w 0x3c1b78021002a 0x2e00680590016 0x24c4ca89ff0795 0x56a007c7e10f6a))) (q (q (w 0x9140dc85a70ad6 0x16040f0891f116e 0x13ec00681b102ee 0x774015833f006a) (w 0xdbc1df81450222 0x70400d89e10236 0x15741f886530982 0x1641f784d7092e)) (q (w 0x2c22d800303e6 0x7043d6801b00f2 0x15741f886530982 0x1641f784d7092e) (w 0x2c22d800303e6 0x1ec40498a068043 0x22dc0e68720808b 0x5340358045045e)))) (q (q (q (w 0x84205859f1446 0xbcc017802b001e 0xefc0a2811103ba 0xcfc01a81e10756) (w 0x278408d845b0036 0x1eb41c683850a06 0x194c26081c106de 0x135c24b855d07e2)) (q (w 0x2c00181f307de 0x87c054400f80b2 0xe2c0bb836f001e 0x130427d81b10382) (w 0xcfc329803513c2 0x125c26b800d0016 0xfc400181f30aba 0x2ba005c05907de))) (q (q (w 0x26aa007c65b0c22 0x215c4b64021848e 0x1c4a01ac459055a 0x210c0094045819a) (w 0x1dd202cc21900a7 0x1c7c3f6405380a6 0x2262dd801a8103 0x2563c383510f11)) (q (w 0x28d204bc3870005 0x26e30888f1113e 0x1cac26d82250b05 0x11c02b80550f26) (w 0x1e5c43740558016 0x22fc3de80ff00aa 0x106404d864f170e 0x2c0f080970fd2))))) (q (q (q (q (w 0x165202ac0030116 0xf3429c82f316a2 0x23c404584230176 0xc0f0865f0c9e) (w 0x1f841f887de8137 0x2c02a87530136 0x2c04b87f480ab 0x179202ac05507de)) (q (w 0x1e641b440978a26 0x23842cd8793117e 0x6c305860f0eb6 0x24c1ce8973015a) (w 0xfbc001800b0fd2 0x1b5c0df81d88137 0x9441238005119a 0x26b41cd840d0722))) (q (q (w 0x184c47086c11072 0x26c3de80ad0c16 0x1fa40498b590a06 0x2c001880b07de) (w 0x2963988aa28137 0xc054c39d0126 0xfbc3d840af8136 0x7bc1bf40bb815e)) (q (w 0xe8c2f284fd0b76 0x7bc04440c3892e 0x42c30081770536 0xefc06184a101fe) (w 0xdbc00181e10d66 0x125c26b80970ec2 0x19403540898016 0x62c0e680658e42)))) (q (q (q (w 0xea4280839d0dea 0xac278850308f2 0x77419384a1005e 0xc12a800b0222) (w 0xae5ac84d7092e 0x6e40e6814f00c9 0xe7437a832706c2 0x2c27883a3019e)) (q (w 0x2d6428184d7092e 0x224511817506de 0x7841b783ef0056 0x2ec12a80af08f2) (w 0x135c24b809b0006 0x2d43c3402b96b2 0x2ec057802b07de 0x2c4041818e8057))) (q (q (w 0x17641128bd8805f 0x8dc2f3891c80cb 0xc2ae80af0f0e 0x29c1f782b90136) (w 0x149c0fd402b8056 0x6c1d1832701fe 0x784112875b073e 0xc04983c30016)) (q (w 0xcc2035c4d7092e 0x23842cd88bf0f32 0x226001860b0c1e 0x1e2c32786110025) (w 0x22204bc00300d6 0x2c34181801309aa 0x3fc19383a30012 0x1e2c02b8097117e)))))) (q (q (q (q (q (w 0xc1e1800b0aba 0xfc403584d7092e 0xfc41f787e080d7 0x1f82035c06b0113) (w 0x1ed412a83ef01e6 0x2c3a9800300d6 0x362015c02b07e2 0x1dc4018800904fe)) (q (w 0x4d421c832706ce 0x2c00181f30032 0x154015873f01d2 0x8dc26b849707e6) (w 0x3ca00cc5e30aba 0xc00587f504aa 0xac00c87b30fbe 0xa641db401987e6))) (q (q (w 0x2c3fa80030063 0x29c3c440558056 0xc2f3801b0eb6 0x643f6800b0fea) (w 0x6601580550f66 0xae2c8889116ed 0x1d1407480650201 0x91412a82610f72)) (q (w 0x2c8202ac0190006 0x26143098219163a 0x2a9401587050106 0x58c3fd878f00aa) (w 0x78400284a909ce 0xb32032c0030016 0x59c4f084ab0712 0x24363816b03e2)))) (q (q (q (w 0x4400181f30016 0x641ec84d70ee2 0x62004c55d092e 0x106c3b7401180b6) (w 0x227c05880ad135a 0x46c10c865b0c22 0x1e3c3c38b590012 0x145b58c110022)) (q (w 0x4600c800303c2 0x1e1c035c0930241 0x1e2c24b84d707e6 0x6400181e10aba) (w 0x1ae0f0806a812f 0x2ddc016825f0c09 0x182c30488e110c6 0x21543148341015a))) (q (q (w 0x130c01b8a550ad2 0x86408d819f084e 0x142ae84a910ba 0x641ec800303c2) (w 0x6a016c49709b6 0xf643da875b0102 0x6e00182550032 0x6c1f981b50f61)) (q (w 0x6e001855d04aa 0x3fc19385010941 0x6c354896102f2 0x2c4056804b0106) (w 0x195432d88e10c22 0x142ae806b005a 0x64006800b03c2 0xc008809709b6))))) (q (q (q (q (w 0x23c015401b892e 0x139c3fd806500aa 0x25c00d800309c2 0x1ca008c00d0022) (w 0x18417283b501b6 0x18f446b85b70206 0x47442e883b000a 0x6e0f088410432)) (q (w 0x1fec1d683f30fc9 0xc0f088c30cc2 0xbc4212402b8032 0x17cc35580df06fa) (w 0x13cc04185e90bde 0x1fcc1c781030b26 0x93c3c88577106e 0x38c548802b0036))) (q (q (w 0x210437186c10cbe 0x183c30988e11096 0x1354058860b0c12 0x14254801100ae) (w 0x46001801903c2 0x46c10c86870cb1 0x78409d80570012 0x641ec81e90006)) (q (w 0x2c008875316b2 0xc02d87928007 0x2c00887530032 0x2611180008007) (w 0x2e3ba82ad09d9 0x8b4134812b0491 0x186410d81bf038a 0x261430982c1057a)))) (q (q (q (w 0x28441ae40118cda 0x1b9c44b88fb113e 0xe7429586df0dba 0x1e343c7875d0a0a) (w 0x6e13c80008033 0xbdc32785ed0b61 0x287c35f88e70252 0x2f4049824f04be)) (q (w 0x1e1c04f8095075a 0x1e2418581e10f1e 0xb611080008057 0xc2ad84690595) (w 0x41f8802a806f 0xfcc001878d0442 0xa5c28c82b680ab 0x3a4015800105b2))) (q (q (w 0x184c44b89c30e66 0xeb41f086a70d3e 0x1541f887890616 0x178c001878d0e9e) (w 0x27a015c3f30f0e 0xac02ac79307e2 0xfcc02a402b87e6 0x1e541f9837880ab)) (q (w 0xfc43c480550056 0x1561ce821c8057 0x201202dc0030f1a 0x15cc02d4061914a) (w 0x1e2a032c02b0f16 0x62035c02b00b6 0x13c424d821300fe 0x88413d80bf0b4a)))))))) (q (q (q (q (q (q (w 0x1b643c4855f0bbe 0xc3c6802b0f16 0x24c47583c88033 0x15c429c80190002) (w 0xe74032879300d6 0x1b643c483ef0f0e 0xc3c6802b0f16 0x169c2b8805a8033)) (q (w 0x102c20c87330502 0x1943c985df0032 0x1b643c483ef0f0e 0xc3c6802b0f16) (w 0x10645a285aa8033 0x13cc17c405b8816 0xc2c495883480cb 0x1e2c3c383ef0f12))) (q (q (w 0x1ae001878d0056 0xfbc3c4839d122d 0x1ae4015878b0f0e 0x2a1c3c9406b80d6) (w 0x1ac015878b009a 0xb5c122895c80e7 0x15c44bb89b30356 0x17642e586890aa2)) (q (w 0x9e407289c88103 0x29405883290cfa 0x111c23e86c10c26 0x2a0204ac4170e9e) (w 0x44c13b821300fe 0x254040828f1056 0x643ca839d0bb2 0xac3c584170e9e)))) (q (q (q (w 0x24c3e5408180d6 0x105c0408001012b 0x206015878b00d6 0x4399805b08fd) (w 0x9ec140844709f2 0x118416d8bdd048a 0x2043c9857d054a 0x156c27b806b0e9e)) (q (w 0x643ca80030bb2 0x1e24015878b073a 0x914021405b80e6 0x238405c8c3903f2) (w 0x1a5c422860b051e 0x643ca855b0bb2 0x40f0806b0126 0x1e4a00cc05b0442))) (q (q (w 0x88400080190152 0xac3c5806b00b6 0xae0228a888033 0xaa022c50507c9) (w 0x14e458b405b8a0a 0x4a4095803c80d7 0xf4619887c807b 0xe9c10b850703ce)) (q (w 0x261413981290576 0xc2c1d683e10d4e 0x1e343ae87870532 0x1e0c332800307e6) (w 0x28c00040738f1e 0x16cc53e863a8103 0x19b4309884b0dc6 0x26b436086b70d76))))) (q (q (q (q (w 0x1e0c20b839d099e 0x1e04001878d0f1e 0xfbc3c987870032 0x26e0f68000812f) (w 0x28e2a6876f1061 0x2962ba840f12b5 0x114c4d38313000d 0xc3c6878302ca)) (q (w 0x28a003c0190f02 0x1e3c3c1841b00ea 0x20c05280030f1a 0x1e0412a854d011e) (w 0x114c12a8b410032 0x1e2400380190f02 0x14ca003c793012e 0x279203ac50d1552))) (q (q (w 0x204bc69b0e0a 0x82c00040a38212 0x2a61078000814f 0x2057c20d0001) (w 0x84c00040b584d6 0x27604e80008177 0x205ec1eb0001 0x44c00040c3821e)) (q (w 0x33e1438000819b 0x2069c2850001 0x9c00040d784e2 0x3664a78000804f) (w 0x206dca590001 0x221c00040df94ba 0x3d655b800081e7 0x207cc2410001)))) (q (q (q (w 0x2fc00040fd8f0a 0x40641f8000817f 0x2081c1f316fd 0x1a44000410984ce) (w 0x43e18d80008217 0x2088c1a50001 0x39c0004113886a 0x45e37c800081cf)) (q (w 0xa2a064c1f30191 0x75c000411983e6 0x49e0f984068243 0x2096c2d90001) (w 0xa5c00041318932 0x636680008267 0x17ba09ac0030fc5 0x14a432083330612))) (q (q (w 0x164c2cb857712ae 0x3fc2b684a28277 0x2ddc0fb807f0aa6 0x3fe0f088390fbe) (w 0x1e2209ec53d0965 0x196c30882251592 0x30e402185c88293 0x1fdc460857d179a)) (q (w 0x26820a5c5df0eca 0xc3f781230292 0x5261128789005a 0x225c368813d0791) (w 0x14144d086550cb2 0x1f7c049814b09a2 0x48c016840b087e 0xc3f782250f12)))))) (q (w 0x1dec0c0413d8502 0x261438981f903f6 0x31c2c481e10fe2 0x14143b28865032e) (w 0x1fbc2ef82b9005a 0xa0443d87f70006 0x29b 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139545961225789492),(1,231),(2,67),(3,138549740183592),(4,12416524340),(5,69827377815605),(6,163),(7,20871020552),(8,1072094461991182051008687120446),(9,153937332576297),(10,14631420108),(11,238049972101161),(12,12953387048),(13,106115556941876),(14,2293765),(16,2398355985198288879636),(18,16913277052),(19,846777894210412596),(20,314474553006017673191443873838),(21,69826371133493),(22,12953526324),(23,1788082988123594773),(24,8389140533),(25,1044959372592316565),(26,8523620432),(27,140754602959067),(28,4685968444013859799102),(29,959372834509135924),(30,262474421304599456974683562005),(31,84628718488138369597014082),(33,1148557008167354556),(34,69825901371472),(36,138546787311701),(38,16979255381),(39,58491711151697928975909271040224993298),(41,69824693051433),(42,69827176489057),(44,382835108740407334),(45,69825901371445),(46,572025879065796649),(47,6913007703),(48,38388006922706997926920272),(49,477429394961768489),(50,812186593374775213263990423622),(52,515041091128496350622567727240),(53,4685968444013859799123),(54,563008234047840321),(55,6510272591),(56,15828567481419085553730),(57,124527661211813437006946344),(58,115465993148859566279753775),(59,35738289143858),(60,954868682642161717),(61,35738289086493),(62,53332488298516),(64,117108525670452),(66,963886877013360693),(67,9298194910891219886167),(68,14429192276),(74,53332488658997),(75,15938549880221713530900),(76,4612122911576070422557),(77,12013690932),(78,117107988783156),(79,1139528367697362984),(80,1139534415615606868),(81,95119098552372),(82,563003286044237884),(83,846777896962129972),(84,828760198978109492),(87,846777896961998900),(90,106115557187636),(91,15532635927911988576300),(92,140204712902846),(93,846777896022474804),(94,12550823988),(95,1153056760107900980),(96,227057674862689),(97,11342749748),(98,1589824000480542749),(100,139103723774005),(101,69825901232195),(102,11611185204),(103,139100905775156),(104,105559559422016),(105,139100905906228),(106,11437458741348236861444),(107,851275997957562420),(108,1139514621251829812),(109,1022420481855488052),(110,732948758678933967724783665156),(111,1022418281489924148),(112,572024230267854908),(113,11363757328498919055401),(115,140751716818996),(119,633901772789732092961577214100),(120,14906410433264178700341),(121,1148557007965921332),(122,869298640253255708),(123,6912622599),(124,869298094122106932),(125,162734633459748),(126,1139548159443738676),(127,762637563015962324727719493685),(128,1112492474402897972),(129,864795044049289269),(130,1315075283132653572),(131,1842030526073356337),(132,9335065917327406268468),(133,9408978994411810750516),(134,1720444883556876353),(135,9113736524086650372148),(136,9335097437576995340340),(137,1148557008771031092),(138,1589839394113216572),(139,1139527816062410804),(140,7084410015748688412725),(144,1044952223887433780),(147,229255355711541),(150,8301904132361724076084),(152,8560248620288304250932),(153,633902376256387097212742672436),(154,14227914836),(155,56631359160407),(156,126455515504777),(157,284379720736606627189100611160504753361254497950695428),(158,76472712515382310467772502),(159,53332488126481),(160,1585335794821365789),(161,140200685936764),(162,9798992004),(164,963876435545210900),(165,9335016377732779982934),(166,51679985944760687968183058916493148180),(168,4685968444013859700798),(170,6510272577),(174,124826276807624029391618052),(175,1153061699789250623),(176,762591013874160361819242381318),(183,1711436586065559629),(185,53332488126472),(187,102266259734690),(193,15385147558008279416877),(195,38387896273771601955635238),(199,218257487446025),(200,562997787881709597),(201,1148557008704381135),(202,8389140539),(205,517249969381982002508687944186045084901422),(206,2515281263158786781188151438753820),(208,14093884496541143916583),(209,1720444885033271343),(211,633901772789642016570379354272),(212,33551491928950896100589612),(214,35738154770440),(218,135255031292073),(219,193529012559952),(221,21103746043022036781409315179368759349),(244,138552828133500),(254,1387137825576951828),(255,21542740060),(257,121502545141825),(259,1139528367697559616),(260,1010196854899879905402200621122),(264,38387970056228901319295025),(266,2629673),(270,572024229798355024),(280,102762605791365006471888902),(281,32040334654437557770166290),(283,140753998717097),(287,13023838211936405069853),(313,468430991934406694),(314,188022797295635),(324,1139514621251829917),(326,1135012671898640540),(330,1824004582758588422),(335,38386863053418398359134228),(339,210015244501051),(349,1441220604597878829),(351,1477237857751433221),(355,292766964349304840),(356,1585336894333091920),(369,6247192628587761709022692478435334),(371,6308945927),(375,1720444885033271375),(380,99143871166979902219583558),(382,33249297426078881638850598),(384,116561924366468),(392,571992890361094164),(395,2576128492272046993798201285656620),(398,463918596079657001),(402,9408979006508989161634),(404,756690505009790997),(406,6979878929),(407,1072087508490764745174706987016),(414,15053020595190753755202),(418,1040471),(420,869298643609600052),(423,122106193731505510781788213),(424,391859901523525685),(425,9372080965826292457557),(426,945894393560854487196821340198),(434,9408979023552426246306),(440,108211847831768195333365839),(441,1445702215133593620),(442,99143871189497900087951409),(445,15385147558008749203492),(448,128452427041132916653998094),(449,13614165527149926465544),(451,8389042205),(455,4026966036),(456,23623114831),(461,193520556744781),(482,139101174472756),(493,4685968447862754435137),(501,563000536660975669),(508,1711436584253612092),(512,53332488675410),(534,2150175607069564678944540112306220),(562,8523669591),(577,572013784035156033),(582,6490680590218210865775342848057392),(584,4686035998008270037021),(585,18858000422),(586,53332153073705),(598,193522435891277),(602,9298113844446847803421),(603,4058747620308732420134),(606,26391030841364),(607,57179973926920),(612,140204712763580),(613,122602459504727),(614,436899745752399932),(623,13208364209916567281715),(628,69825901346903),(629,10367565622565296332870),(631,4686036001304858820656),(635,9445881518899636953303),(644,13577272069241694453807),(647,572024229797994543),(654,963856087936049173),(656,1148557009039925468),(666,6510272553),(671,51682885550100),(676,53332622835753),(677,140200686117036),(678,423386197755600916),(684,170431214952489),(688,12544348973407935283220),(690,7139717697535322645810782765695020),(717,3481929),(727,11364509447229077258244),(738,14610298723676486770732),(739,4685909894469320687636),(742,572013783364009992),(743,8523538517),(756,1787965337157812228),(757,139652204519508),(758,1751958533056086060),(759,1823994134176776196),(761,1842008532686258180),(763,15385147558008749203476),(764,21475369008),(766,1441220604597878837),(767,1445714860993806384),(774,3449113),(776,3514649),(777,3547417),(778,140204713033950),(782,138554371571901),(784,18790645767),(786,3252517),(791,1387177408666705940),(792,1387212592636117012),(794,572025879065534517),(795,77380661434359819607441570),(796,2150173130585465956269840052797468),(798,1783483730447679532),(799,14942340130748496445506),(800,1819512527466643500),(804,1711436586065240109),(805,3800466180031243804754),(808,3547445),(814,38388006954236043609112624),(815,1387177408264028189),(817,7464233776522854812820152871403564),(822,3547457),(824,3252549),(831,126458937524310),(833,139103657795686),(834,14610298737421724516418),(836,1148555358832697534),(837,3318109),(839,14020088505352482988085),(841,15384967400829044949012),(842,53331011903508),(844,1153061709319610556),(846,6510313513),(854,37782953658532082238308398),(855,532521),(862,954848891298914397),(865,945889557857544497984099115047),(869,3449191),(871,103908211408946),(872,3481959),(876,69825901371479),(877,4686022491058282676262),(881,3481969),(885,1860053722890649650),(891,51177427936563469212387987540404125700),(894,1715931938416295984),(895,20804280370),(900,32039855016569794759639046),(904,262470492037476332792856092678),(906,1540300898059345990),(908,1481734860644581396),(910,227055460081702),(916,4058752123909970722864),(919,762591013689665897835383816198),(925,6510272532),(934,68725651284013),(936,940927521757171778295085572116),(937,16912449632),(940,53332622516244),(942,15436415081),(943,5192923322692747408753945948192913),(945,123617277219031559224901678),(947,77380661434359820144066734),(949,6912925737),(950,1139528367697264668),(953,140204712624237),(957,210015244632123),(959,9335047913376740253780),(997,6510313492),(1001,262463237744544753136515039236),(1004,1477237858892283912),(1026,1720444885033345118),(1032,1657385142991847469),(1034,21475369020),(1035,1540287703718486098),(1036,47834460569653),(1042,414377899525832712),(1045,1148524020670759074),(1048,51682885550088),(1052,169330495422517),(1053,3383639),(1054,767600205018302563060527046697),(1056,3383607),(1058,4161183764),(1061,3416445),(1062,3121505),(1063,1720444884832018494),(1064,58337681405931764137042065),(1070,20804255797),(1071,4362567733),(1073,3383679),(1074,9445872497402972487837),(1075,8620331123931000072023342834090050),(1078,463918594737479709),(1080,140204713017564),(1082,141304223498304),(1085,1148557007965921468),(1086,463921344993206292),(1087,1153060609606656157),(1089,141295700901952),(1090,140204712886460),(1093,462804624196584106184806590227570263031828),(1094,4686022490508124471376),(1096,3121461),(1097,1157551556527964224),(1099,3416405),(1101,2515281262251981731506388558430236),(1103,3514721),(1105,1842008535035191302),(1106,1724931989905834064),(1107,3449173),(1109,1589875680345833559),(1113,1148557008301686972),(1116,1711436584052219964),(1117,1144006668691431464),(1119,169330495365156),(1120,16576921686),(1121,202317321011297),(1122,3023207),(1125,9482774930622474100821),(1126,262470492037476332793191841836),(1127,102770058275970783923052564),(1132,77380587498732848208527522),(1133,175934678769712),(1134,2150158270771006118245676664365100),(1135,105015844151461),(1136,3416373),(1138,2793781),(1139,235851083325460),(1140,23624130657),(1143,3579082728199984545812),(1144,3514709),(1145,140204712984760),(1147,1441291531621220412),(1149,3383655),(1156,22542538670097),(1157,116557896908809),(1158,38388006945228844958466096),(1160,1391681012522254396),(1166,1157541660923166784),(1176,2891817),(1177,175930383802416),(1178,3449161),(1179,3481897),(1180,468427693735067656),(1181,9445881522749001547998),(1182,1720444883154100286),(1184,468400752277372936),(1185,572010483352510493),(1194,13208422760010325221414),(1195,4612240021110173220910),(1198,4612235510914415722556),(1199,27716370470),(1201,1878069772278399036),(1202,196819494387791),(1205,32038932580268223836233732),(1206,193522570109008),(1208,1139538264241840292),(1209,8523522101),(1210,170428463489062),(1212,8377269068686499480203117646766150),(1215,2695479),(1216,13208364209916567248966),(1218,3547447),(1220,633893309312767021187264168093),(1222,2535563670948496279326199803977774),(1229,1387155418836803613),(1230,23623114846),(1231,4612172460519632535612),(1232,20804182054),(1233,2150158270771006118245676664365102),(1238,23623114844),(1242,35738154827796),(1243,4612235516959917588540),(1253,1720444884832018526),(1255,175933739245628),(1258,4161060872),(1259,93998668443485281087635494),(1267,1535784652907249672),(1274,180326417088553),(1276,3023201),(1277,4686035991410395021341),(1286,13577272056596035665965),(1288,1612349146718330887),(1295,391858252256002086),(1296,140753998643369),(1298,1531274456545263635),(1299,50583239802900),(1300,188023401275474),(1302,633893309312739995191453434013),(1303,35738289045524),(1304,20804280358),(1305,468418346409426952),(1307,9445881522749001547966),(1308,193522435891229),(1312,4058752123908024418352),(1314,18790916101),(1317,139652338819167),(1319,14020088513048594579485),(1321,1035944471051493460),(1327,77380661420849018577494191),(1332,4685968442362645954608),(1333,1134986279256465449),(1334,954842291477291049),(1338,572010485097603134),(1339,20804255763),(1340,1585336894333083733),(1342,18791178259),(1355,911201249575474210252008521808),(1359,2293801),(1360,35738289143828),(1363,1711436584052031547),(1367,15237506058024618049574),(1377,1477237857751449641),(1378,14094897809208564785231),(1385,1720444884026376251),(1388,16576921702),(1389,56631359103017),(1397,197366498344998),(1398,122408425186410819356295234),(1399,119688342092277903713206338),(1401,193520556818509),(1402,140204713017532),(1403,53332622835720),(1405,1720444884832075841),(1412,51509735027119074660946957828498800644),(1416,56629211299881),(1417,3579091739247865643028),(1431,14020088513050138124341),(1432,38388006945228844958449744),(1438,1720444883556900929),(1439,4058752123909836505136),(1443,135805256892580),(1451,1148557007496159389),(1456,140203303641272),(1461,68725987041367),(1462,68725986926652),(1463,1783483730447704105),(1464,116558701961237),(1465,3355779110),(1467,169328817643540),(1472,18790916125),(1474,119687567288493311217205314),(1479,1783483730917580844),(1493,170431215026217),(1494,1720444885033345086),(1495,56629009915912),(1518,981897982156013608),(1531,9371648620262064889941),(1540,1144000075715485717),(1541,1008892084881104917),(1561,2535563671855448907461402672087084),(1564,9445881522749001294014),(1565,5704785973),(1568,4058770142156972343376),(1572,1914090321752105008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596745 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fc04980ef0fbd 0xb409e89a1029a 0x1fbc11287890246 0x1f62077c5df0006) (w 0x1d7402b89a112fe 0x24c3ef83f30fda 0x8943c48123005a 0x4f617980030fde)) (q (w 0xfcc02b87d90fd9 0x12cc29e83cb0fbe 0xc3f784d10a0a 0x195444b82f30f12) (w 0x52c32c86d10b36 0x8943c4813d0246 0x238431880030fde 0xb40f0813d0caa))) (q (q (w 0x48c01681e10432 0xc3f782250f12 0x3bc28e8148827b 0x4f4016865511c2) (w 0x48c01681e10432 0xc3f782250f12 0x7844af864681df 0x8943c48123005a)) (q (w 0x3fa09ec0030fde 0x6f4179813b0816 0x3ec0a387d903ea 0x196442589370b36) (w 0x48c3e287f10caa 0x1fbc26881e101c6 0x20c04780570006 0x1fd409e81230432)))) (q (q (q (w 0x1fbc01681e101de 0x38e11287890006 0x38c007c00f0431 0x48c1f980570fda) (w 0x1e240f080030fde 0x162071c02d044a 0x38c3ef812303c2 0x8943c480030fde)) (q (w 0x7845b940e3805a 0xc3f780ef8246 0xfcc04288c081ff 0xc02d87ee810b) (w 0x2143f6413b9182 0x1dec18b40858276 0x18209dc505100a 0x93c2c6864115da))) (q (q (w 0x4ec38986510e5e 0x14cc295817f09e6 0x78436886e31422 0x143c282839d099e) (w 0x106c0b7413d8ae6 0x1c0c38786490276 0x1fdc2b9850f027a 0x1fb42ef85d90fea)) (q (w 0x3fc3c481b51442 0xc3f787c50fe2 0x222a042c08501c6 0x193c47d88f112ca) (w 0x169c12288390c8e 0x15c429b85390af2 0x67419a40e38126 0x2c2400f83cd0796))))) (q (q (q (q (w 0x29dc45f816105c6 0x26143288897126a 0x1c2c38681230256 0x38c42781870e26) (w 0x1cfc21d8865032e 0x1f7c049807b0622 0x1f143b287f107e6 0xa6c28284cf03c2)) (q (w 0x1fb43d986350fea 0x18d43fa87ed0bba 0x1343f7401f8f66 0x72458840e3826a) (w 0x4ee06f84a28257 0x1ea09ec24b0ec5 0x212c3a8407b8532 0x284459414791c2))) (q (q (w 0xd141e287eb0326 0x2863ef87e30192 0x293a024c04d0091 0x225c46740c984c2) (w 0x266c3ef414991c2 0x53e0de8508829b 0x566130841f0bed 0x1c7438a86c302b9)) (q (w 0x576431883b08a2 0x13cc2c785390801 0x114c579884d0836 0x640aa878082c3) (w 0x59622c82a682c7 0x5420b3c8a50219 0x58c3c44169873a 0x58e1f9878b07de)))) (q (q (q (w 0x1e220b5c55b06c9 0x1c3c583f109d2 0x1e3c008416d8b12 0x43438988bb0f06) (w 0x5b400c87810b5a 0x11c427c8bdc8023 0x5ac04f887108e6 0x1e540b1874f000e)) (q (w 0x18da0b6c011021b 0x27c2e9856308da 0x1e2a0b7c1630e9e 0x5d60b6817187e2) (w 0xf74039c83b00e5 0x5d43c483ad0616 0x5b43c5816f0f26 0x443ca80190f02))) (q (q (w 0x1e32008c1630f0e 0x14aa008c0110006 0x11640b8416d8726 0x460b8810d0022) (w 0x124185807307c1 0x1e343c38789075a 0x643c080738006 0x4404f80070f16)) (q (w 0x58c039401182c6 0x643c0407387e2 0x1c3c5407380e6 0x26b2003c0730b12) (w 0x13c4281852b13f2 0xc57a86150eba 0x33c5ee8473073a 0x4420584310882)))))) (q (q (q (q (q (w 0x1e243c980730f16 0x58c3c380070092 0x11c0768068813f 0xd7c26480b301a6) (w 0x1b04221861306d6 0xc2b189ad09ee 0x1e1c194813f0e2e 0x1e2c2e8840b02c6)) (q (w 0x1e4c03980110032 0x1e1c00380490f12 0x26b2034c09f02c6 0x1e040b18787047e) (w 0xa243b9409f8032 0x1d7428181b30a56 0x1b8c00180b90c2a 0x11cc1ce88e90d76))) (q (q (w 0x1ccc218844117ba 0x102c3a78069013e 0x1e4c039878b0022 0x1e1c00380490f12) (w 0x2cf43c0400782c6 0x218c00180190f1a 0x102c1ce82c90d6a 0x1c3ca80730f16)) (q (w 0x50c2f540078022 0x214026876b000e 0x461f883f30b12 0x4d402680030cfd) (w 0x42a008c3f30022 0x173451987eb00fe 0x242c18584cf0742 0x1c08480eb0e42)))) (q (q (q (w 0x443ef80a10ed6 0x2eba00cc3f307e2 0x1c034c2ad00ae 0xf142f080e70296) (w 0x13400880030fde 0x461f880190786 0x169a00cc50507b5 0x1ce2be87670206)) (q (w 0x210443181a112e9 0x218c1aa409f8556 0x10b2050c50511f6 0x1d2205cc5650722) (w 0x1fda069c6bd096a 0x289a026c7eb009a 0x137408940ed8a82 0x48c14d80070fee))) (q (q (w 0x21040768219042e 0x106404680ad0c12 0x33c3b683c5040e 0x40e3ef800301c6) (w 0x152084c0c3000d 0x21ec2d387f70ae2 0x42e2ef80030fde 0x1fb408580850789)) (q (w 0x292c1568038810b 0xf140a585050b5a 0xc3f7800701fe 0x44042840b0fda) (w 0x1ae0358b128073 0x2cc2578c490c1d 0x134402b8695097a 0x4ac3d940858392))))) (q (q (q (q (w 0xc3f780070072 0xe42c481428073 0x42c14c87b28217 0x4343678042821b) (w 0x26743f6404383c2 0x227c223804308de 0x10e086885d0cb6 0x10ec219814d0e7d)) (q (w 0x5ac20589ad0fda 0x196c470889f0086 0x4343b2885d0caa 0x10c08587b28087) (w 0x10c0048a208087 0x10e01c855b0ba2 0x402073c0e70071 0x10744d1410b8186))) (q (q (w 0x15ec2668a4108aa 0x38414d81690af2 0xf1406c87b3032e 0x14143e287f1048a) (w 0x1cfc02187f70eca 0xc3f784cf022e 0x2407383f30fda 0x42c51040d98072)) (q (w 0x36601c800901b2 0xe400480c30175 0x9c1ea830081cf 0x44406d89710946) (w 0x2407384dd0186 0x137425040278072 0x129a073c00901be 0x39c26e810307aa)))) (q (q (q (w 0x1fb401385a10186 0x9e01c80d90bba 0x1fbc021805b0fed 0x1fb401cc0270006) (w 0xe400f405b8022 0x10c3fb802700b6 0x1a00fc0030fde 0x23ec4b2402782b6)) (q (w 0x267c29b86b512ae 0x258a01cc95d090e 0xaf403b86670a76 0x16e2a880ae8087) (w 0x20ac0bb8a5f05ad 0x156c2ec823680ef 0x11943fc40af800e 0x32206cc0030187))) (q (q (w 0x176440040c98ae6 0x137400340e78bc6 0x42e0ac86b68207 0x2b4a086c157000d) (w 0x107c4ae41118456 0x13cc20d8b308227 0x4fe10a82c2822f 0x520a1c0030fdd)) (q (w 0x1dfa0a5c47108e6 0xfe4052414d887e 0x566001889282af 0x4b201bc5d7006d) (w 0x158c27b412d81d2 0x53e268814e82b7 0x51a014c50d0051 0x644024414784aa))))))) (q (q (q (q (q (q (w 0x5a6279837482c7 0x1a0b7c17f11b9 0x28c003417183aa 0x5d60e880068147) (w 0x1a0bcc1db000d 0x4bc003417f844a 0x260048006825f 0x17ba003c153000d)) (q (w 0x200a0a9c295144a 0x1d446641818006 0x15cc20d845508f6 0x5b6283816c80eb) (w 0x1a14339839305f1 0x144025818f0be6 0x7841fd86ea830b 0x12c40cf83770d5a))) (q (q (w 0x14145d689cb0966 0x162c127886311f6 0xc00587f88313 0x646081856e831b) (w 0x1040bb80a3004d 0x443d84041825e 0x28e07581328023 0x52020c041000d)) (q (w 0x41c19e40eb88de 0x4be0be8a0c820f 0x1a011c02312d5 0x259438441778236) (w 0x212c45c856082fb 0x520c9c417112e 0x15f4192815b10fe 0x520ccc00d0baa)))) (q (q (q (w 0x1754192815b0d32 0x5e44284015801a 0x5e61e2801482b7 0x3a416e81751311) (w 0x67e0d48662833b 0x18f20d0c4f90a41 0x35606a82a30552 0x2e2019c0db0065)) (q (w 0x91400a40b9895a 0x6961278aa6802b 0x1cf20d4cbf70fd5 0x138c57d41ab9286) (w 0xbbc46641af89ce 0x820d8c45902ca 0x1834038402183c6 0x52a038c6690cd6))) (q (q (w 0x5ac2e8857d10fe 0x32e06587cc8367 0x41a0dac107145d 0x6ec0a88a69072a) (w 0x6d20ddc021053e 0x24c0108415081a 0x8422a81ba8043 0xa6c0498415081a)) (q (w 0x1c4c56283708043 0x6ca0dac6c10daa 0x19b407841b3801a 0x226c21481b50d16) (w 0x5ac27c814a836b 0x343f581bb90e2 0x112c2bc888c8383 0x31020dac39d036a))))) (q (q (q (q (w 0x1f940da835b08b2 0x31c2c4839d0f82 0x102c0e08a53026a 0x31e1f78c3b0006) (w 0x4d2015ca530055 0x30ec06383ef099e 0x63c08382c6818f 0x6d634281e503c6)) (q (w 0x2a844da8293020d 0x1cc27f8118838f 0x5ac44285d10296 0x342af800310e2) (w 0x1ce43a2802080e7 0xae403981a90832 0x6ac0d440218816 0x8420582b900e6))) (q (q (w 0x2a82010c3ef018e 0x227c1c88685005e 0x17f4334866b0c1a 0x19c40b4402f84aa) (w 0x41c5c7830702da 0x24d437182c3038a 0x1b0435c86bb0cda 0x95401784850526)) (q (w 0x1232063c4cf073a 0xa4c08386ad0bfe 0x31c0178457053a 0x1fa2017c4cf073a) (w 0x8401883ef1876 0x31e19786c08043 0x22208cc6830ff1 0x1ab2010cc3b0042)))) (q (q (q (w 0x1414486865d0726 0x52e29c884e8113 0x1ef20b4c60b0159 0x1ec40d5c7b5082e) (w 0x74622c8758839b 0x15ec10841d38126 0x8740a88c410e52 0xaa0a8c4590a0a)) (q (w 0xae1f789730006 0x1f820eac17f0321 0x177c01581d500a6 0x157c01083ef00f2) (w 0x14e1f781cc8057 0x1f8a03cc18d0ea5 0x5420c6c807082e 0x1fa420a839d099e))) (q (q (w 0x1520a8c003031a 0x6340a880558ae6 0x97c46641518006 0x1d20e6cb770c5e) (w 0x218c371877b1022 0x228c0e686470c9a 0x78428284cf01ee 0xcf42b9850f08f6)) (q (w 0x1d622a844b0836 0xe040e780670665 0x23343228393060e 0x1c3c28280890bda) (w 0x133c402870d126a 0x19240fe86fc80cf 0x18bc033408989ea 0x201438986510112)))))) (q (q (q (q (q (w 0x19e26785730a0a 0xac1f7815100f1 0x1efc0d980728057 0x1e600681ba80e7) (w 0x3943af828f13a9 0x242400682810e5a 0x48c40440f780ae 0x102c03c81a901ee)) (q (w 0xfbc0e080930006 0x1624441840b00e6 0x75403940f78042 0x220c2af840b01ee) (w 0x1faa039c0210b12 0x111c2a440f786a6 0xc1c187871082a3 0x140c4c2883c8367))) (q (q (w 0x6cc4fa84b70d02 0x15c1ce800f02a2 0x1fa43f2841b081e 0x63409181e101ee) (w 0x6ee02b800e82a3 0x48c0f0805902a1 0x3dc2ec8005031a 0x64202cc00307de)) (q (w 0xfbc07b81518bb2 0x157c029805902fe 0x14e015802100e6 0x1fe40f081230375) (w 0x75402cc0930006 0x1ed407383ef0fc2 0x842af802b00a6 0xae1ce80348043)))) (q (q (q (w 0x18ba01ac2f7057d 0x14a4466819b1122 0x14e2b981bd0386 0x4d2010c3f10041) (w 0x8ca039c7eb0016 0x2dda073c3b1075e 0x97c31e40f79222 0xa842e341bb849e)) (q (w 0x24c03e41c38126 0x1f4c15489d4839b 0x60c36081a50172 0x2a7c30586131096) (w 0x15c041808f03c2 0x259418782308173 0x60e47d88a70962 0xd617b87190069))) (q (q (w 0x19041e682f702a5 0x191c327809f11e2 0x14f40c4409f8126 0x225c42583c90b1e) (w 0x25c2b9860b0c12 0xc8c25840978c26 0xf241e6853d0156 0x1bec38088fb114e)) (q (w 0x3406b40ab8a0a 0x626006834881af 0x28b20e7c00d11b1 0x340d341d7801a) (w 0x4ce0068132834f 0x1da0b5c00d02d5 0x340ce4077801a 0x1060068040833b))))) (q (q (q (q (w 0x54a006c00d0145 0x7140df86f711ca 0x52433380f10586 0x218c0a583c88147) (w 0x52e3058609112e 0x117c23387090d25 0x3c41a781050cce 0x12c02885ef0c4e)) (q (w 0x94404980b314fa 0x59e22c816682a7 0x6420ecc24f0d59 0x76e2af817f0bbe) (w 0x1aec22a844b10cd 0x1aa0eec06b05ea 0x77e282806b88b2 0x1ec404980030f6e))) (q (q (w 0x7520edc3ef03b6 0x157c0ed87b510ea 0x220c0ea41db87e2 0x16242af81db0f7e) (w 0x1f8c1ce816683ab 0x70c1f780030042 0x12c05141678042 0xa840a580b302a6)) (q (w 0xc3fc87fb0f92 0xfc41f787e10126 0xbdc02888248147 0xfbc3f080930146) (w 0x146010816707e2 0x14440080950fd5 0xfc41f7802103aa 0x1f8c02a87e880a3)))) (q (q (q (w 0xebc014806a80ab 0x225c42583c90b1e 0x26b44ae86b7049e 0x201c2b98093073a) (w 0x188404f40298006 0xa2035c0930b5e 0xe74065809303be 0x8400183ef00aa)) (q (w 0x14f40c1402980a2 0x3244fd86fb0e02 0x133c282809304c2 0xc3c0258a3280ab) (w 0x15cc05585928097 0x1f242678093012e 0x143c31281ba812b 0x13d4127857300d6))) (q (q (w 0x24c04b80351662 0x2543fd87c9099e 0xf2418f8980806b 0x1c3444b86cb079a) (w 0x56c1478bad0e16 0x91401a83a10e4a 0x5fc02a8741012a 0x141426783eb0f6a)) (q (w 0x1f843fc87ff0126 0xc01080290ff6 0xa602883f107de 0xebc1d8804b02f9) (w 0x225c47d83c90a7a 0x26b447786b70d6a 0xe742678093101e 0xa440488010fd6)))))))) (q (q (q (q (q (q (q (w 0xfc41f780030042 0x17a40b28b6e8053 0x24e435a830f10c6 0xe7402b89ad167e) (w 0x13540e8808f0106 0x294c3f287c10fc6 0x47c1c140358006 0xd2025c14f037a)) (q (w 0x23ba01ac3ef03a6 0x1461ce848703ba 0x44409783af033d 0x52443186e30792) (w 0x182c304860f112e 0x24c41280b305ea 0x279c1e6406b8a0a 0x15c025806a812b))) (q (q (w 0x1f8400187f90b12 0x12e1f887c907de 0x225c47d89810791 0x2cc18f860b0c12) (w 0x24c26a804b104a 0x14141f787e100ae 0xc1f880350ff2 0xf240738ac28097)) (q (w 0x182c30788970b36 0xbf2035c057012a 0xf34118831f024a 0x1ac00940958726) (w 0x4e04987fb0ff2 0xf2404a83af00a5 0xe4c1cc85050126 0x14c00b869a80a7)))) (q (q (q (w 0x1fe402587ff0026 0xd43e487fb0fc2 0xc26a83f107de 0xe7403580b28027) (w 0x203c3f5809300ae 0x135400988091002 0xfbc00180210052 0x843e5401387e2)) (q (w 0xa60bf8150802f 0xc0cc40358abe 0x140c1228a968097 0x11cc147893b057a) (w 0x53433686e31872 0x26b40e086c10d76 0x157c2e8804b0f62 0xc3f184cf0b5a))) (q (q (w 0x5bc161404b873a 0x25740ab853712ca 0x1ec412a868f16da 0x212c47d81a50052) (w 0x1b0435b86b50cda 0x1f0400187e3135a 0x1fa41ce80930fca 0x5c5b880930096)) (q (w 0x4c1f7855f0042 0x34461d87e0802f 0xfc41f783d9006a 0x1f8a00bc013002e) (w 0x540a4403581de 0x24c05980030c16 0xfbc0018057006a 0x2140e480c6802b))))) (q (q (q (q (w 0x15c3f187b1135a 0x18244208558806b 0x24c0b9404b8166 0xc26a8057006a) (w 0x19b446d8a36806b 0x121c59f86c10a06 0xfbc00a803480a7 0x48c05c800e802b)) (q (w 0x1f8c3f287e903c2 0x15c00283ef0006 0x1f82007c015039a 0x4c00b800f00b2) (w 0x3e01083ef07e2 0x17dc1bd80230579 0x121c36086b70cda 0x1ada009c2550e9a))) (q (q (w 0x4e401340158326 0x2244664017800e 0x66c38286510c5e 0x22c0da865e8043) (w 0xc3425f402384aa 0xcf404188a3031e 0xe740378b85071e 0x113c224841b131a)) (q (w 0xcf4451854c804f 0x217a01ac2e700de 0xd6c0114059848a 0x51c2fb845d08c6) (w 0x22c0b4854d11c2 0x13cc0a3402384aa 0x1ae12a8169038e 0x6b4305810506f5)))) (q (q (q (w 0x189c3a6818f0162 0x95431f86390d0a 0x1ac041808f0046 0xb0a011c45d08c6) (w 0x15dc4db40858bfe 0x7140df8b8f0c7a 0x22625f818f010a 0xb4c0ba82cf039d)) (q (w 0x11f408a864a812b 0xdec33c4097873a 0x28e1308112813f 0x2ae3a186d90e95) (w 0x2ce3fb84910e7d 0x1cea05cc4cf0031 0x18245c040c78116 0x32e06188008193))) (q (q (w 0x107c24880971011 0x3c05980ab04c2 0xe7405140978006 0x2cc22885730e7e) (w 0x21a051c7f70fea 0x28c0018451012e 0xe1c4094087801e 0x3c05180ab010e)) (q (w 0x31c00f40878006 0x3c00f80ab001e 0x292c09b40978006 0x2ae2758b808147) (w 0x3c00f80970195 0x1fb2043c0870006 0x3c043880101b2 0x1b040db8688810f)))))) (q (q (q (q (q (w 0x22c4228613051e 0x25e1ce857d1702 0x25c001807b0f6d 0x185428180aa812f) (w 0x25c26584cf0616 0x25e043800f003e 0x111c35a88e902d5 0x17442ad813712f2)) (q (w 0x2ce267830b0afa 0x3c00f80030e86 0x32204bc087012e 0x15f42e8855b12f2) (w 0x133c00187f90616 0x7c04b87f90e82 0x25e0438003001e 0x1fd41ce810b0281))) (q (q (w 0x201a063c00f0a3a 0x57c42240c9870e 0x176404580ab0a7e 0xc06484cf0616) (w 0xe1c43687bc8157 0x21c00180c90156 0x1cda055c097018e 0x4dc01380130052)) (q (w 0xe743a287390ab6 0xc2c13981290ed6 0x1cfc0018743099e 0x21c0558749001e) (w 0xe1c3a94013812e 0x4e0098741012e 0x9e3fb88c10051 0xfcc3ef842300aa)))) (q (q (q (w 0x1fd400187ef0fe2 0x21042ac800f003e 0x1fbc0458b770c8e 0x7c3fa82610006) (w 0x15600787b3001e 0x15402483f30021 0xe1c00984790ea6 0xfcc3b6405580f6)) (q (w 0x1b9c0b688cc80f7 0x1634127825f0252 0x287c47384210826 0xeb40f0887d06a2) (w 0x1ce4043c4cf0616 0x2dc400187430e8a 0x1ec3a483f30e7a 0x154009800f0e7e))) (q (q (w 0x7e00f87f48027 0x2544b688ab05ad 0x5fc40481a708a2 0xa0421f8b570bbe) (w 0x1fe440387b7073a 0x7a02ac01f0006 0x28c400407b88ca 0x1ee02a801f00f6)) (q (w 0x2bc3da80b30f79 0x7c009805500f6 0x17c3f04055801e 0xc02a87e901c6) (w 0x156007801f0092 0x7c00185350ff1 0x7a03dc055001e 0x1ec02a800f0ed6))))) (q (q (q (q (w 0x9d452285ee80ab 0x19b4309883b01e2 0xb9c24286c10d6a 0x221203dc39d08a2) (w 0x1ec404805980b2 0x10fc00188030f9a 0x1ee00187f9100e 0x55402a408b8172)) (q (w 0x200204ac00f003e 0x10fc045809500b2 0x3c00f801300aa 0x15402f807a8117) (w 0x1d4c009800f003e 0x1dac3fc407b8116 0x80c02c408b8006 0xc0718483009a))) (q (q (w 0x3c00f80490fd2 0x12403d87e100aa 0xfcc02ac00f003e 0x5ac0d080ea80b3) (w 0x133c00c804d006e 0x11e408c843b0022 0x15401280130006 0x3c00f804900b2)) (q (w 0x840ec80f68023 0x1414225845500ea 0x143c1ce84cf022e 0x103c03340218ae6) (w 0x133c08b802100c2 0x862b9850f073a 0x414032824f013d 0x189c33884f50d5a)))) (q (q (q (w 0x2bb457781b31662 0x45c225845500ea 0x15cc287839d099e 0x15cc010888d011e) (w 0x1fc43e28027073a 0xc3f787b30022 0x3c3f683c3001e 0x19240d181b08043)) (q (w 0x1adc35a884b10c6 0x15cc0b0896d16d6 0x200c3fc839d08a2 0x4401080030f9a) (w 0x2022012c02108ca 0xc3db8ad90052 0x4dc22980208053 0x8601080250052))) (q (q (w 0x843da80af1001 0x11340174021804a 0x1fbc3f887c50786 0x9540078b6d0006) (w 0xba012c0210022 0x1fbc5b68025014a 0xf0c00187c50fe2 0x3c010801104aa)) (q (w 0xd2014c453004b 0x9400187cd1006 0x95401480a516da 0xa409b80110042) (w 0x8c3f64025804a 0x843e487fb001e 0x8e01280110786 0x13cc044808300d5))))))) (q (q (q (q (q (q (w 0x8c19b83390732 0x1f24008802104aa 0x3c3f6830b0ff6 0xc01287f9099e) (w 0x20c2cd81848047 0xf8c2a688310d46 0x1f2400882550786 0x1fe4267830b0ff6)) (q (w 0x8c00787ed0006 0x1cba014c0250042 0x2cbc324851f09be 0x194442586d10586) (w 0x1a9c34f86a30cda 0x9542ba83b3102e 0x222017c2e7099e 0xe64279854d0106))) (q (q (w 0x1f2412a802f0052 0x8c267830b0ff6 0x4401080030ff2 0x86012800f0fda) (w 0x8429a800f01fd 0x8c04587ec8047 0x672010c021001e 0x2022011c5e302fe)) (q (w 0xfcc01040258ed6 0x8400783f48043 0xac40b881d68053 0x5fc01180730a96) (w 0x178c01080110026 0x1dac3f1402f8052 0x1f7c3d8802f0006 0x9a010c021001e)))) (q (q (q (w 0x3c3f787b30016 0x2062005c0110006 0xc3db8023051e 0x1a7c09380868047) (w 0xc2c1d683e1000a 0x4c01480230126 0x2e00880210016 0x15c001804b0fdd)) (q (w 0x84049800b001e 0xc4018062801f 0x8418e800a8027 0x84005800f0026) (w 0x41a005c0110062 0x3e295852d0726 0x432008c41b0411 0x12fc009c11b008e))) (q (q (w 0xe74267830b04e6 0x4243a98003100e 0x7c00581030012 0x2b6c00f402187de) (w 0xc403875307de 0x740ae40218042 0x121436086b50c26 0x4c200ec451073a)) (q (w 0x133c00c87b5078a 0x24081801d0ff2 0xfbc00f80030212 0x66005802107e6) (w 0xc00c85350185 0x661f983ef003e 0x8e1f7805f003d 0x1dac013c0090321))))) (q (q (q (q (w 0x8c400855b0ba2 0x7c010801907e6 0x9a011c00b07de 0xe7424a80278016) (w 0x202456c87f90ba2 0x841f980190046 0x661f78003003e 0x2c1e281010001)) (q (w 0x26c04e80a88003 0xab436d40218016 0x2c2ed800c8047 0x128417d861c801b) (w 0x642c4813b01be 0x6e400b40298016 0x1cfc017c28d0132 0x4c41ce80290102))) (q (q (w 0x162408480090206 0x1fb415c80030032 0x4ac00583ef07e6 0xc600183ef0fde) (w 0x2d40c481750081 0x4840a28131006b 0x2408180210f66 0xde005810907de)) (q (w 0x8e09184d10045 0x2f403b40418ae6 0x6c06680f900b6 0x176401680810076) (w 0x24c451c403b8016 0x1fdc460803b0e7e 0x1ecc1f987ed0082 0xc401b83ef0fde)))) (q (q (q (w 0x273a018c0030032 0xa3430880170cd6 0xa403f8081015a 0x91400180190b12) (w 0x40c15c81090262 0x21201bc00b0012 0x4623d8011027a 0x4201dc12b006d)) (q (w 0x250457b858d023a 0x1a741ce813f00de 0xfcc3fc84d500ae 0x6401d81810392) (w 0xdc0018031000a 0x9cc0098a328023 0xc418584cf073a 0x24098802900fe))) (q (q (w 0x4e00581090206 0x9c009801d02b1 0x4c401483d5168e 0x4408480090206) (w 0xc2009c00b0062 0x14d400940198ed6 0xd43da40138062 0x4c409083f3028a)) (q (w 0x42400481030042 0x4400980190016 0x441f987f88023 0x282008c0030026) (w 0x29e401f40138236 0x2b407684928033 0x8601980ba803b 0x3740bd862501a9)))))) (q (q (q (q (q (w 0x244420893701f6 0x744a086090c1e 0x134c0918057153e 0xe6c00c40298016) (w 0x19a4335860d113e 0x2c00880208033 0x1e420580528043 0x40c01040318ba2)) (q (w 0x8600581090012 0xce00580e50265 0x227c53b893d009d 0x19ac42088630c1a) (w 0x24cc53a86650cd2 0x7a01ac1c90536 0x4c003401f8092 0x290415e81b90cca))) (q (q (w 0x4e267829b14a6 0x10c33484f5016d 0x65c01bc299102a 0x1f94010824501ae) (w 0x243f588f30fd2 0xee00580110206 0x1fa401d802f0e79 0xe7400987eb11e6)) (q (w 0x4415c8003000a 0x91408180090212 0x62009c00b0042 0x199443181af127a) (w 0x66122829b057a 0x232c12280711029 0x11e401080cf0bca 0x424087856f0572)))) (q (q (q (w 0x2c08180090022 0x1f2a017c013000a 0xb0a01dc1a91812 0xa3400b81b903fe) (w 0xbc01d88f301a6 0x8412280130032 0x1408480090206 0x2c00882b90006)) (q (w 0x6440440138256 0x24081802111e6 0x1f8c0c0806d100e 0x5e00580030022) (w 0x72401a80311011 0x7c2af801709aa 0x1f8c1ce806d100e 0x1400880130302))) (q (q (w 0xbcc06240138006 0x1cf200bc4a7135a 0xe74122801b0226 0x1fac3f485730042) (w 0x42408180af0002 0x66005802d0022 0xc0bc80450fd5 0x4d43b587df073a)) (q (w 0x7e00580110032 0x1fac0198a6d1281 0xbc069869c805f 0x7c3f4805d123a) (w 0x6409184d100ae 0x4409a87b1005a 0x33c2f240198016 0x5a00fc00b0036))))) (q (q (q (q (w 0x1cdc2f284190b42 0x5e23c85ad003e 0x3d404684cf00a1 0x1bea017c00b0a0a) (w 0xbc2b985930182 0x7c00b800101a6 0x6423c85ad0a0a 0x43c0138021048a)) (q (w 0x2400881030212 0xe7401c40178016 0x91406b802f832e 0x52018c00b0042) (w 0x105c39b89ad011a 0x540178188802b 0x5c44184170062 0x9c01082450032))) (q (q (w 0x440818109021e 0x44a00ac00b0012 0xe7440387430ae6 0x5643db80010036) (w 0x43c1228027002a 0x42400481030042 0x1400980030022 0x231425940018016)) (q (w 0x1f200ac4e51186 0x5e39b808d0832 0xa420580790355 0x1ee43df876b0f66) (w 0xbe015801908f2 0x204c0198a6b1281 0x154424d80a68063 0x15c01880fd0b56)))) (q (q (q (w 0x12444188c1017e 0xb426a840b082e 0x52018c00b0036 0xbc018802909c6) (w 0x48c01584d50032 0x6a407980d2802b 0x5c34e800b0816 0xac00c8011002a)) (q (w 0x5e40c6869c802b 0x543db880907ea 0x11e400880010056 0x600580130006) (w 0xf12009c00b0059 0x2c06740158016 0x6600580da802f 0x4b2014c00b021d))) (q (q (w 0x2c00d402b8016 0x2600580088037 0x5e2016c00b0211 0x173c3f6400b8016) (w 0x6600c84a4805f 0x4a401e8c33144d 0x76211801c8063 0xaf4179853906e5)) (q (w 0x141460584a701c2 0x1fe412280170b42 0x8408180090ade 0x1f8414d80030abe) (w 0x5e01680010022 0x5c3da80150041 0x1a43fc40158002 0x43ff80150006))))))))) (q (q (q (q (q (w 0x46c55786fa802b 0x27ec00385930a7a 0x133c3a082d10846 0x91400f85e50a0a) (w 0x40c004856f0ff2 0xb4001855f0042 0x43f085890b5a 0x1e00a85730022)) (q (w 0x1c00180230ff1 0xbc00080150ae6 0x1e00080110fc2 0x275c5d5401587e2) (w 0x255200bc123055a 0x7e0c3853b15d6 0xa6c00f81b902ed 0x34428284cf09de))) (q (q (w 0x7a41a280090286 0x91401385dd0bc6 0x40c00480210052 0x1c0008011005a) (w 0x141400b4007802a 0x1c1a284d50286 0x16340074007802a 0xcdc19d85070dc2)) (q (w 0xf401880b701da 0x4a42a0803704b2 0x65414c8a310dfe 0x17e40c785c4801f) (w 0x199453e80b10576 0x3c32d88410c22 0x142678299032a 0x1ed400187f90ff6)))) (q (q (q (w 0x200447987ff015e 0x1f840048103000e 0x23da002c0110002 0x9c35385e30cda) (w 0x840148a29048a 0x1fdc3f58809075a 0x2400283f116c2 0x4401680030206)) (q (w 0x4ac3fc4005800e 0x2600080050006 0x72007c1cb1281 0x1c9401987411816) (w 0x4c3ff8057001e 0x243da800b0bb2 0x1c40080110fc2 0x43fc84d10246))) (q (q (w 0x261f880050006 0x43fc876b0fd9 0x600280090006 0xc00380250fed) (w 0x12003c0050012 0x34391400b8d5e 0x1dac3d9800f0026 0x3e26a812300ae)) (q (w 0x237c179818b0031 0xcb416f82af0a96 0x1c9c00d80e90056 0x4c0b1800d0e86) (w 0x3c0a187e30f6e 0xc2eb84d50022 0x2400080070016 0xa))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h27 h28 h36 h44 h56 h58 h59 h64 h91 h108 h114 h120 h122 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4140,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1316,(R u101 Z2311 101),Z3341⟩,⟨(R u12 Z460 12),Z1542,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3660⟩,⟨Z894,(R Z1760 u100 100),(R Z2803 u120 120),Z3876⟩,⟨(R u21 Z1081 21),Z1983,(R u121 Z3138 121),Z4019⟩⟩,⟨⟨(R u1 Z39 1),(R u124 Z1433 124),Z2346,Z3467⟩,⟨Z503,(R u15 Z1563 15),(R (R u114 Z2589 114) u122 122),Z3719⟩,⟨(R u27 Z944 27),(R u36 Z1821 36),(R u56 Z2865 56),Z3907⟩,⟨(R u21 Z1142 21),(R u56 (R u36 Z2030 36) 56),Z3199,Z4041⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1490 85),Z2375,Z3524⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2641,Z3764⟩,⟨(R Z1010 u28 28),(R u101 Z1890 101),(R u57 Z2928 57),Z3952⟩,⟨Z1193,Z2112,Z3252,Z4081⟩⟩,⟨⟨Z300,Z1519,Z2399,Z3602⟩,⟨(R (R u15 (R Z747 u11 11) 15) u16 16),Z1659,(R u37 (R u21 Z2710 21) 37),Z3828⟩,⟨(R u21 Z1046 21),(R u101 Z1934 101),(R u121 Z3036 121),Z3996⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3306,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4153,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1328,Z2325,Z3432⟩,⟨(R u12 Z470 12),Z1546,(R u108 Z2466 108),Z3668⟩,⟨Z920,(R u36 Z1772 36),(R u56 Z2813 56),Z3881⟩,⟨(R u85 Z1104 85),(R u101 Z1996 101),Z3158,Z4024⟩⟩,⟨⟨(R u65 Z64 65),Z1447,Z2354,Z3500⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),(R u27 (R u15 Z1570 15) 27),Z2594,Z3742⟩,⟨(R u27 Z954 27),(R u36 Z1831 36),(R u56 Z2875 56),Z3913⟩,⟨(R u85 Z1158 85),(R (R Z2058 u100 100) u120 120),(R Z3209 u122 122),Z4048⟩⟩,⟨⟨(R u12 Z149 12),Z1503,Z2383,Z3564⟩,⟨Z678,Z1637,Z2645,Z3774⟩,⟨(R Z1015 u28 28),(R u101 Z1895 101),(R u121 Z2937 121),Z3959⟩,⟨(R u56 Z1200 56),(R (R Z2140 u44 44) u58 58),Z3260,Z4085⟩⟩,⟨⟨Z401,Z1525,Z2411,Z3616⟩,⟨Z819,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z3832⟩,⟨(R u85 Z1061 85),(R u101 Z1939 101),(R u124 Z3096 124),Z4000⟩,⟨(R u57 (R u27 Z1251 27) 57),(R u108 Z2201 108),Z3321,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4161,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1339 u122 122),Z2333,Z3437⟩,⟨(R u12 Z474 12),(R u27 Z1554 27),Z2485,Z3707⟩,⟨(R u114 Z925 114),Z1782,Z2849,Z3885⟩,⟨(R u85 Z1109 85),(R u36 Z2016 36),(R (R Z3180 u58 58) u64 64),Z4029⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1456 21),Z2365,Z3510⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z1588,(R Z2615 u59 59),Z3749⟩,⟨Z969,(R (R u36 Z1842 36) u44 44),(R (R u56 Z2883 56) u64 64),Z3942⟩,⟨(R u85 Z1168 85),(R u57 Z2074 57),(R (R Z3232 u59 59) u64 64),Z4068⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),Z1511,Z2388,Z3570⟩,⟨Z719,Z1647,(R u56 Z2654 56),Z3789⟩,⟨Z1036,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121),Z3983⟩,⟨Z1213,(R u108 Z2145 108),(R u124 Z3291 124),Z4091⟩⟩,⟨⟨(R u1 Z411 1),Z1532,Z2420,Z3635⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),Z2753,Z3841⟩,⟨(R u85 Z1066 85),(R u37 Z1959 37),Z3105,Z4006⟩,⟨(R Z1282 u91 91),(R u124 (R u108 Z2255 108) 124),Z3326,Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2342,Z3458⟩,⟨Z484,(R u27 (R u15 Z1559 15) 27),(R u114 Z2574 114),Z3713⟩,⟨Z930,Z1811,(R Z2855 u120 120),Z3901⟩,⟨(R u21 Z1130 21),(R u56 (R u36 Z2023 36) 56),Z3186,Z4036⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1482 85),Z2370,Z3517⟩,⟨Z650,Z1606,(R Z2620 u59 59),Z3760⟩,⟨(R Z988 u91 91),(R u37 Z1875 37),(R u57 Z2924 57),Z3947⟩,⟨Z1182,(R u121 Z2096 121),(R Z3237 u59 59),Z4073⟩⟩,⟨⟨Z173,Z1515,(R u15 Z2392 15),Z3577⟩,⟨Z723,Z1655,(R u114 Z2677 114),Z3817⟩,⟨Z1040,(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122),Z3989⟩,⟨Z1222,Z2170,(R u124 Z3297 124),Z4100⟩⟩,⟨⟨(R u65 Z449 65),Z1538,Z2435,Z3653⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1737 u50 50),(R u114 Z2796 114),Z3868⟩,⟨Z1076,(R u37 Z1970 37),(R u57 Z3117 57),Z4014⟩,⟨(R (R Z1311 u28 28) u58 58),(R u37 Z2278 37),Z3333,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1319,(R u101 Z2317 101),Z3390⟩,⟨(R u12 Z462 12),Z1543,(R (R Z2459 u16 16) u64 64),Z3661⟩,⟨Z897,Z1765,Z2806,Z3877⟩,⟨(R u21 Z1083 21),(R u101 Z1985 101),(R u121 Z3143 121),Z4020⟩⟩,⟨⟨(R u1 Z43 1),(R u124 Z1435 124),Z2348,Z3488⟩,⟨Z504,(R u27 (R u15 Z1565 15) 27),(R (R u114 Z2591 114) u122 122),Z3721⟩,⟨(R u27 Z945 27),(R u36 Z1822 36),(R u56 Z2866 56),Z3908⟩,⟨(R u21 Z1144 21),(R u56 Z2031 56),(R Z3205 u122 122),Z4043⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1493 85),Z2377,Z3525⟩,⟨(R Z669 u69 69),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2642,Z3767⟩,⟨(R Z1011 u28 28),(R u101 Z1891 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3954⟩,⟨(R u56 Z1195 56),Z2117,Z3257,Z4082⟩⟩,⟨⟨(R Z323 u5 5),Z1520,(R u15 Z2400 15),Z3613⟩,⟨(R (R u15 (R Z749 u11 11) 15) u16 16),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3829⟩,⟨(R u21 Z1052 21),(R u101 Z1936 101),(R u121 Z3037 121),Z3997⟩,⟨(R u57 Z1242 57),(R (R (R Z2195 u11 11) u44 44) u59 59),(R u124 Z3309 124),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4158,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1336 u122 122),Z2329,Z3433⟩,⟨(R u12 Z471 12),Z1547,(R u108 Z2473 108),Z3670⟩,⟨(R u114 Z922 114),(R u36 Z1773 36),(R u56 Z2814 56),Z3882⟩,⟨(R u85 Z1106 85),(R u101 Z1998 101),Z3167,Z4025⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1449 21),Z2358,Z3501⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R u27 Z1571 27),Z2598,Z3745⟩,⟨(R u27 Z956 27),(R u36 Z1834 36),(R (R u56 Z2880 56) u64 64),Z3916⟩,⟨(R u85 Z1159 85),Z2064,(R Z3210 u122 122),Z4049⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),Z1504,Z2385,Z3566⟩,⟨(R Z694 u16 16),Z1641,Z2646,Z3784⟩,⟨Z1017,(R u101 Z1896 101),(R u121 Z2938 121),Z3960⟩,⟨(R u56 Z1201 56),(R (R Z2141 u44 44) u58 58),Z3261,Z4086⟩⟩,⟨⟨Z402,Z1527,Z2413,Z3618⟩,⟨Z823,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3833⟩,⟨(R u85 Z1062 85),(R u101 Z1940 101),(R u124 (R u108 Z3097 108) 124),Z4003⟩,⟨(R u121 Z1268 121),(R u108 Z2205 108),Z3322,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4167,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1340 u122 122),Z2335,Z3439⟩,⟨(R u12 Z475 12),(R u15 Z1556 15),Z2488,Z3708⟩,⟨(R u114 Z927 114),Z1785,Z2850,Z3886⟩,⟨(R u85 Z1111 85),(R u56 (R u36 Z2017 36) 56),(R (R Z3181 u58 58) u64 64),Z4032⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1475 85),Z2367,Z3512⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z1600 u79 79) u91 91),(R Z2616 u59 59),Z3756⟩,⟨Z972,(R (R u36 Z1843 36) u44 44),(R (R u56 Z2884 56) u64 64),Z3943⟩,⟨(R u85 Z1170 85),(R u57 Z2076 57),(R (R Z3233 u59 59) u64 64),Z4069⟩⟩,⟨⟨(R u12 Z158 12),Z1512,(R u15 Z2389 15),Z3572⟩,⟨Z720,Z1652,(R u36 Z2657 36),Z3791⟩,⟨Z1037,Z1905,(R u121 Z2942 121),Z3984⟩,⟨Z1216,(R u108 Z2154 108),Z3293,Z4092⟩⟩,⟨⟨(R Z429 u11 11),Z1533,Z2425,Z3641⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,(R u56 Z2767 56),Z3854⟩,⟨(R u85 Z1068 85),(R u37 Z1960 37),(R u57 Z3106 57),Z4007⟩,⟨Z1288,(R u124 (R u108 Z2261 108) 124),Z3327,Z4128⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2343,Z3460⟩,⟨Z491,(R u27 Z1560 27),(R u114 Z2580 114),Z3715⟩,⟨Z936,(R Z1813 u100 100),(R Z2856 u120 120),Z3903⟩,⟨(R u21 Z1131 21),(R u56 Z2025 56),Z3188,Z4037⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1484 85),Z2371,Z3519⟩,⟨Z651,(R (R Z1628 u28 28) u64 64),Z2630,Z3761⟩,⟨Z989,(R u37 Z1879 37),(R u57 Z2925 57),Z3948⟩,⟨Z1187,(R u121 Z2100 121),Z3239,Z4074⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1516,Z2394,Z3578⟩,⟨(R u15 Z740 15),Z1656,(R u124 Z2682 124),Z3823⟩,⟨Z1041,(R u37 Z1913 37),(R u124 (R u121 Z3026 121) 124),Z3991⟩,⟨Z1225,Z2181,Z3300,Z4101⟩⟩,⟨⟨(R u65 Z450 65),Z1539,Z2437,Z3654⟩,⟨(R u85 (R u65 Z873 65) 85),(R u114 Z1755 114),(R u114 Z2797 114),Z3873⟩,⟨(R u21 Z1077 21),(R u37 Z1971 37),(R u57 Z3118 57),Z4015⟩,⟨(R (R Z1312 u28 28) u58 58),(R u37 Z2287 37),Z3335,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4149,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1322,(R u101 Z2320 101),Z3401⟩,⟨(R u12 Z463 12),Z1544,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3665⟩,⟨(R Z906 u50 50),(R u36 Z1770 36),(R u56 Z2811 56),Z3879⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),(R u121 Z3144 121),Z4021⟩⟩,⟨⟨(R u1 Z45 1),(R u124 Z1438 124),Z2351,Z3491⟩,⟨Z505,(R u27 Z1566 27),(R (R u114 Z2592 114) u122 122),Z3722⟩,⟨Z946,(R u36 Z1825 36),(R u56 Z2869 56),Z3909⟩,⟨(R u85 Z1156 85),Z2046,(R Z3206 u122 122),Z4044⟩⟩,⟨⟨(R u65 Z130 65),Z1500,Z2379,Z3545⟩,⟨(R (R Z670 u69 69) u79 79),Z1633,Z2643,Z3769⟩,⟨(R Z1013 u28 28),(R u101 Z1892 101),(R u121 Z2935 121),Z3955⟩,⟨(R u56 Z1197 56),Z2135,Z3258,Z4083⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1521,(R u15 Z2401 15),Z3614⟩,⟨Z817,(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z3830⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1937 101),(R u121 Z3039 121),Z3998⟩,⟨(R u57 Z1245 57),(R (R Z2196 u11 11) u59 59),(R Z3314 u120 120),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4159,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1337 u122 122),Z2330,Z3434⟩,⟨(R u12 Z472 12),Z1550,(R u108 Z2474 108),Z3680⟩,⟨Z923,(R u36 Z1774 36),(R u56 Z2815 56),Z3883⟩,⟨(R u85 Z1107 85),(R u101 Z2000 101),Z3178,Z4027⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1452 21),Z2359,Z3505⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R u27 (R u15 Z1572 15) 27),Z2604,Z3746⟩,⟨Z959,(R (R u36 Z1839 36) u44 44),(R (R u56 Z2881 56) u64 64),Z3917⟩,⟨(R u85 Z1166 85),(R u57 Z2067 57),Z3211,Z4065⟩⟩,⟨⟨(R u36 Z151 36),Z1506,(R u15 Z2386 15),Z3568⟩,⟨Z701,Z1643,Z2647,Z3786⟩,⟨Z1020,(R u101 Z1898 101),(R u121 Z2939 121),Z3981⟩,⟨(R u56 Z1202 56),(R (R Z2143 u44 44) u58 58),Z3262,Z4089⟩⟩,⟨⟨Z404,Z1529,Z2414,Z3619⟩,⟨(R (R Z826 u76 76) u79 79),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3835⟩,⟨(R u85 Z1064 85),(R u101 Z1941 101),(R u124 (R u108 Z3098 108) 124),Z4004⟩,⟨(R u121 Z1271 121),Z2222,Z3323,Z4124⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2340,Z3449⟩,⟨Z478,Z1557,(R Z2511 u50 50),Z3710⟩,⟨(R u114 Z928 114),Z1791,Z2851,Z3899⟩,⟨(R u85 Z1112 85),(R u56 Z2019 56),(R Z3183 u58 58),Z4033⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1478 85),Z2368,Z3514⟩,⟨Z618,(R (R Z1602 u79 79) u91 91),(R Z2618 u59 59),Z3758⟩,⟨Z981,(R (R u36 Z1844 36) u44 44),(R (R u56 Z2885 56) u64 64),Z3944⟩,⟨(R u85 Z1171 85),(R u57 Z2080 57),(R (R Z3234 u59 59) u64 64),Z4070⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1513,Z2390,Z3574⟩,⟨Z721,Z1653,(R u56 (R u36 Z2666 36) 56),Z3792⟩,⟨Z1038,(R u37 Z1907 37),(R u121 Z2943 121),Z3987⟩,⟨Z1219,(R u108 Z2158 108),Z3294,Z4093⟩⟩,⟨⟨(R u65 Z437 65),Z1536,(R Z2430 u79 79),Z3651⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1723 36),(R u56 Z2768 56),Z3861⟩,⟨(R u85 Z1073 85),(R u37 Z1961 37),(R u57 Z3111 57),Z4008⟩,⟨Z1305,(R u108 (R (R Z2271 u76 76) u100 100) 108),Z3328,Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2344,Z3463⟩,⟨Z495,(R u15 Z1561 15),(R u114 Z2586 114),Z3716⟩,⟨(R u27 Z941 27),(R Z1814 u100 100),(R u56 Z2862 56),Z3904⟩,⟨(R u21 Z1133 21),(R u56 (R u36 Z2028 36) 56),Z3192,Z4039⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1487 85),Z2372,Z3521⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2636,Z3762⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),Z3950⟩,⟨(R u56 Z1189 56),(R u121 Z2102 121),Z3242,Z4077⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1517,(R u15 Z2395 15),Z3579⟩,⟨(R (R u15 (R Z745 u11 11) 15) u16 16),Z1657,(R u124 (R u114 Z2688 114) 124),Z3826⟩,⟨(R u21 Z1044 21),(R u101 Z1932 101),(R u124 (R u121 Z3027 121) 124),Z3992⟩,⟨(R Z1230 u120 120),(R (R Z2191 u44 44) u59 59),(R u124 Z3302 124),Z4102⟩⟩,⟨⟨Z455,Z1540,(R (R Z2456 u44 44) u64 64),Z3656⟩,⟨(R u85 (R u65 Z875 65) 85),(R u114 Z1757 114),(R u114 Z2798 114),Z3874⟩,⟨(R u21 Z1078 21),(R u37 Z1972 37),(R u121 Z3132 121),Z4016⟩,⟨(R (R Z1314 u28 28) u58 58),(R u101 Z2304 101),Z3337,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4152,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1325,(R u101 Z2322 101),Z3417⟩,⟨Z469,Z1545,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3666⟩,⟨(R Z908 u50 50),(R u36 Z1771 36),(R u56 Z2812 56),Z3880⟩,⟨(R u85 Z1103 85),(R u101 Z1995 101),Z3155,Z4023⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1441 u76 76) u91 91),Z2353,Z3495⟩,⟨(R Z509 u76 76),(R u15 Z1569 15),(R (R u114 Z2593 114) u122 122),Z3724⟩,⟨(R u27 Z953 27),(R u36 Z1828 36),(R u56 Z2872 56),Z3911⟩,⟨(R u85 Z1157 85),Z2052,(R Z3207 u122 122),Z4045⟩⟩,⟨⟨Z141,Z1501,Z2382,Z3563⟩,⟨Z671,Z1634,Z2644,Z3773⟩,⟨(R Z1014 u28 28),(R u101 Z1894 101),(R u121 Z2936 121),Z3956⟩,⟨Z1199,(R (R Z2138 u44 44) u58 58),Z3259,Z4084⟩⟩,⟨⟨Z359,Z1524,(R u15 Z2402 15),Z3615⟩,⟨Z818,(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3831⟩,⟨(R u85 Z1060 85),(R u101 Z1938 101),(R u124 (R u108 Z3095 108) 124),Z3999⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u108 Z2198 108),Z3319,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4160,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1338 u122 122),Z2332,Z3436⟩,⟨(R u12 Z473 12),Z1553,(R u108 Z2480 108),Z3684⟩,⟨(R u114 Z924 114),(R u36 Z1775 36),Z2824,Z3884⟩,⟨(R u85 Z1108 85),Z2011,(R (R Z3179 u58 58) u64 64),Z4028⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1455 21),Z2361,Z3508⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z1583,Z2613,Z3747⟩,⟨Z968,(R (R u36 Z1840 36) u44 44),(R u56 Z2882 56),Z3941⟩,⟨(R u85 Z1167 85),(R u57 Z2070 57),Z3227,Z4066⟩⟩,⟨⟨(R u12 Z155 12),Z1507,Z2387,Z3569⟩,⟨Z707,Z1646,(R u56 (R u36 Z2653 36) 56),Z3787⟩,⟨Z1029,(R u101 Z1901 101),(R u121 Z2940 121),Z3982⟩,⟨Z1203,(R u108 Z2144 108),Z3263,Z4090⟩⟩,⟨⟨Z405,Z1530,Z2416,Z3620⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z3840⟩,⟨(R u85 Z1065 85),Z1958,(R u124 (R Z3100 u122 122) 124),Z4005⟩,⟨(R u121 Z1280 121),(R u124 (R u108 Z2252 108) 124),Z3325,Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2341,Z3454⟩,⟨Z479,(R u27 Z1558 27),(R u121 (R u114 Z2516 114) 121),Z3712⟩,⟨(R u114 Z929 114),Z1808,Z2852,Z3900⟩,⟨Z1129,(R u36 Z2022 36),(R (R Z3184 u58 58) u64 64),Z4035⟩⟩,⟨⟨Z88,(R u85 Z1481 85),Z2369,Z3515⟩,⟨(R Z643 u5 5),(R (R Z1604 u79 79) u91 91),(R Z2619 u59 59),Z3759⟩,⟨(R Z983 u91 91),(R u37 Z1873 37),(R u57 Z2923 57),Z3946⟩,⟨Z1180,(R u121 Z2093 121),(R (R Z3236 u59 59) u64 64),Z4072⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1514,(R u15 Z2391 15),Z3575⟩,⟨Z722,Z1654,(R u124 (R u114 Z2675 114) 124),Z3816⟩,⟨Z1039,(R u37 Z1908 37),(R u121 Z2944 121),Z3988⟩,⟨Z1220,(R Z2168 u122 122),(R u124 Z3296 124),Z4099⟩⟩,⟨⟨(R u65 Z443 65),Z1537,(R Z2432 u79 79),Z3652⟩,⟨(R u85 (R u65 Z862 65) 85),(R u36 Z1727 36),(R Z2778 u50 50),Z3866⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u57 Z3112 57),Z4013⟩,⟨(R (R Z1310 u28 28) u58 58),Z2276,Z3331,Z4132⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1431,Z2345,Z3465⟩,⟨Z502,Z1562,(R (R u114 Z2588 114) u122 122),Z3718⟩,⟨Z943,(R u36 Z1819 36),(R u56 Z2863 56),Z3905⟩,⟨(R u21 Z1140 21),(R u36 Z2029 36),Z3198,Z4040⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1488 85),Z2374,Z3522⟩,⟨(R (R Z666 u69 69) u79 79),(R (R Z1630 u16 16) u64 64),Z2639,Z3763⟩,⟨Z993,(R u101 Z1889 101),(R u57 Z2927 57),Z3951⟩,⟨(R u56 Z1191 56),(R u121 Z2106 121),Z3246,Z4078⟩⟩,⟨⟨Z284,Z1518,(R u15 Z2398 15),Z3598⟩,⟨(R (R u15 (R Z746 u11 11) 15) u16 16),Z1658,Z2700,Z3827⟩,⟨(R u21 Z1045 21),(R u101 Z1933 101),(R u124 (R u121 Z3028 121) 124),Z3995⟩,⟨Z1235,(R (R (R Z2193 u11 11) u44 44) u59 59),(R u124 Z3303 124),Z4114⟩⟩,⟨⟨Z459,Z1541,(R (R Z2457 u16 16) u44 44),Z3658⟩,⟨Z883,(R u114 Z1758 114),Z2799,Z3875⟩,⟨(R u21 Z1080 21),(R u37 Z1974 37),(R u121 Z3137 121),Z4017⟩,⟨Z1315,(R u101 Z2307 101),Z3339,Z4139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
