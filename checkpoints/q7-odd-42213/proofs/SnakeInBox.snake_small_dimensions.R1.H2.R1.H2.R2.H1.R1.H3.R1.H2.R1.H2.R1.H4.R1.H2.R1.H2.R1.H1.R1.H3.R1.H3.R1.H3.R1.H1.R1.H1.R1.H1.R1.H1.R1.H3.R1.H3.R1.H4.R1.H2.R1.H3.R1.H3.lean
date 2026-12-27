import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s2715724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874339) (lf 57349) (lf 57349)) (lf 1925295) (lf 15906611405) (lf 7449976913)) (node (node (lf 756688309946753158) (lf 17046683715) (lf 756688309946753158) (lf 756688309946753158)) (lf 12148170899) (lf 51682885648454) (lf 68727664771132)) (node (lf 12147957909) (lf 16980123837) (lf 17114587355) (lf 3277079)) (node (lf 417827) (lf 125907840311429) (lf 9076843046387410583718) (lf 3277151))) (node (node (node (lf 873787397950718084) (lf 14228455508) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611185293) (lf 14966989007) (lf 2056439)) (node (node (lf 96216999387271) (lf 139652339056726) (lf 96216999387271) (lf 96216999387271)) (lf 99517749035156) (lf 16711885015) (lf 69827176546398)) (node (lf 13745439023113) (lf 17114341567) (lf 14967054545) (lf 3309861)) (node (lf 125906229469349) (lf 118211393151111) (lf 136904835915945) (lf 9663963152))) (node (node (node (lf 13221601413) (lf 12080472116) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 1728595) (lf 17114783959)) (node (node (lf 792713258540826760) (lf 17046683755) (lf 792713258540826760) (lf 792713258540826760)) (lf 3959840795) (lf 16846119067) (lf 17249067261)) (node (lf 1269907) (lf 35738289143856) (lf 15504023779) (lf 3227955)) (node (lf 15503532199) (lf 876621) (lf 8389501029) (lf 10200834072))) (node (node (node (lf 13356032135) (lf 14227767363) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 50583239802948) (lf 8523833403)) (node (lf 29138736029715) (lf 68723839311917) (lf 16980353237) (lf 3293443)) (node (lf 120958896734348) (lf 811075) (lf 1044961022799544484) (lf 3342661)) (node (lf 1044928033423917192) (lf 1679437) (lf 8523735143) (lf 1376291)))) (node (node (node (node (lf 286739) (lf 1335403) (lf 286739) (lf 286739)) (lf 3288703013) (lf 1695823) (lf 7315529777)) (node (node (lf 1207006482650996740) (lf 126458065109076) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1482805) (lf 122610110881991) (lf 139105067180221)) (node (lf 117110136316053) (lf 16980091053) (lf 1827031) (lf 3244315)) (node (lf 1466531) (lf 1026937276495052932) (lf 7047274597) (lf 3228003))) (node (node (node (lf 4630585349) (lf 1376363) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 16040714439) (lf 2056419)) (node (node (lf 11745222791) (lf 136354743648356) (lf 11745222791) (lf 11745222791)) (lf 16577454247) (lf 14564368537) (lf 141304358985919)) (node (lf 13745371906056) (lf 1564859) (lf 17248788697) (lf 3227943)) (node (lf 125905692565637) (lf 963883583311200390) (lf 136355080093864) (lf 105562780467216))) (node (node (node (lf 7231862348606289805445) (lf 139650057355316) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 6107619411) (lf 2023639)) (node (node (lf 936845489248256136) (lf 139654889193596) (lf 936845489248256136) (lf 936845489248256136)) (lf 16845873339) (lf 68725718556749) (lf 17249067201)) (node (lf 14698373275) (lf 106115691421873) (lf 55531981545509) (lf 3195197)) (node (lf 15503515783) (lf 876635) (lf 8389500973) (lf 105563317338136))) (node (node (node (lf 1677795335) (lf 15301640259) (lf 1677795335) (lf 1677795335)) (lf 97318390276241) (lf 117112149942421) (lf 16980598971)) (node (lf 46730922074117) (lf 11658900734477227950124) (lf 2072797) (lf 3211529)) (node (lf 14966841487) (lf 1859779) (lf 61029808365639) (lf 3162443)) (node (lf 483373) (lf 6241755205) (lf 8523735087) (lf 12885426211)))) (node (node (node (node (lf 1204357) (lf 16912449571) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 6375989319) (lf 59380607877168)) (node (node (lf 11611021453) (lf 138552693194836) (lf 11611021453) (lf 11611021453)) (lf 33538661720085) (lf 999917878962176198) (lf 1153060609606779068)) (node (lf 117110136283269) (lf 69823350956079) (lf 140202699612375) (lf 3211553)) (node (lf 55528894341157) (lf 6912925767) (lf 860263) (lf 3342701))) (node (node (node (lf 4630683653) (lf 17047027838) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 8781650092566125265038) (lf 1859763)) (node (node (lf 1187857) (lf 15772467302) (lf 1187857) (lf 1187857)) (lf 16510238886) (lf 6376104027) (lf 140204578824383)) (node (lf 10268868744) (lf 17114325167) (lf 122060556402896) (lf 3162411)) (node (lf 8412526040113556504708) (lf 5436399625) (lf 909419) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 117660629778496) (lf 4764803079) (lf 4764803079)) (lf 16040452239) (lf 14295916691) (lf 140754200477912)) (node (lf 1812111379) (lf 16845856923) (lf 1567320846287716428) (lf 17249018049)) (node (lf 12684845197) (lf 140750441922748) (lf 468429893160960036) (lf 3244351)) (node (lf 97318121824393) (lf 1794253) (lf 110016824868412175078228012) (lf 117657945423896))) (node (node (node (lf 84122371432583) (lf 876611) (lf 84122371432583) (lf 84122371432583)) (lf 797232803100295312) (lf 972894631594852500) (lf 9372081034554964132026)) (node (lf 10182981044251920580612) (lf 12685107381) (lf 16980353229) (lf 3244303)) (node (lf 122058542629006) (lf 6778691653) (lf 495453140528185382) (lf 3293515)) (node (lf 483363) (lf 3984911095072614285324) (lf 140203773452495) (lf 1335363)))) (node (node (node (node (lf 1335431) (lf 12080971828) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 6375989263) (lf 811091)) (node (node (lf 918828891648401540) (lf 14362173526) (lf 918828891648401540) (lf 918828891648401540)) (lf 32988905898004) (lf 1108007568553951430) (lf 69827243663455)) (node (lf 1252013892092182534) (lf 12953575611) (lf 14967038159) (lf 3326241)) (node (lf 99517413531813) (lf 47834057990151) (lf 8121032805) (lf 3162491))) (node (node (node (lf 11074084997) (lf 116560312827956) (lf 11074084997) (lf 11074084997)) (lf 4228243471) (lf 663569) (lf 16712130791)) (node (node (lf 2951695242168969035784) (lf 16643981419) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4094124083) (lf 8255168603) (lf 9445881521099197104318)) (node (lf 14496768136) (lf 35738356260913) (lf 140752254075088) (lf 3309867)) (node (lf 1324114368157466630) (lf 57179973926920) (lf 1958123) (lf 15771762704))) (node (node (node (lf 11208302727) (lf 15772155968) (lf 11208302727) (lf 11208302727)) (lf 3288719377) (lf 8043744303020015894674) (lf 8523849851)) (node (lf 12013707411) (lf 68723839311931) (lf 1810651) (lf 3195139)) (node (lf 103364428988556) (lf 1597507) (lf 130307766132901) (lf 3178821)) (node (lf 128104984289417) (lf 1925327) (lf 139104127393965) (lf 15771828248))) (node (node (node (lf 92918464454789) (lf 16643981379) (lf 92918464454789) (lf 92918464454789)) (lf 3959840787) (lf 52232641470535) (lf 68727731888189)) (node (lf 12147925139) (lf 12953559221) (lf 12913288357382577635406) (lf 3326229)) (node (lf 158333969637392) (lf 55531042021381) (lf 131407143297191) (lf 3277149)) (node (lf 1532077) (lf 14027432077) (lf 1144045712696983758) (lf 14362001443))))) (node (node (node (node (node (lf 155653) (lf 15436374118) (lf 155653) (lf 155653)) (lf 1925307) (lf 14832738445) (lf 7449976881)) (node (node (lf 756688309946753156) (lf 17047249022) (lf 756688309946753156) (lf 756688309946753156)) (lf 1532083) (lf 51682885648406) (lf 68726725247036)) (node (lf 14295441557) (lf 12685058221) (lf 1827035) (lf 3293463)) (node (lf 811043) (lf 125908377182341) (lf 9076870068535266164902) (lf 3318163))) (node (node (node (lf 1089541) (lf 14362673238) (lf 1089541) (lf 1089541)) (lf 15906218149) (lf 16040730831) (lf 2023651)) (node (node (lf 113809185431687) (lf 126459138850916) (lf 113809185431687) (lf 113809185431687)) (lf 846776247694688404) (lf 14564384921) (lf 69827176546366)) (node (lf 18143619768329) (lf 12953575599) (lf 17248805081) (lf 3326245)) (node (lf 125905424130181) (lf 127007486173319) (lf 136904835899561) (lf 10939924496))) (node (node (node (lf 11074183301) (lf 15772057652) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 5839167571) (lf 2089207)) (node (node (lf 936828446616682632) (lf 17047576702) (lf 936828446616682632) (lf 936828446616682632)) (lf 4501284810151336230938) (lf 9224371956933029675162) (lf 141304359002305)) (node (lf 1532059) (lf 35738289143840) (lf 1876069) (lf 3277107)) (node (lf 127004935774343) (lf 745551) (lf 7315693645) (lf 10939990040))) (node (node (node (lf 891803995215036551) (lf 14228676692) (lf 891803995215036551) (lf 891803995215036551)) (lf 97318524493969) (lf 50583239802900) (lf 114248139091603012690067514)) (node (lf 46730922074131) (lf 68723570810925) (lf 1810645) (lf 3318163)) (node (lf 12819062927) (lf 1614019) (lf 1062975421309026468) (lf 3211591)) (node (lf 1044931881915957384) (lf 5436448837) (lf 7449927759) (lf 1376419)))) (node (node (node (node (lf 548883) (lf 1925283) (lf 548883) (lf 548883)) (lf 4094042157) (lf 5436465223) (lf 60480388137040)) (node (node (lf 1207006484530044932) (lf 14227955796) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 33538661834789) (lf 135804250415303) (lf 141304224653501)) (node (lf 12147925125) (lf 9298023808194401697964) (lf 17114587343) (lf 3277083)) (node (lf 1859747) (lf 1630279) (lf 66527500755045) (lf 3309923))) (node (node (node (lf 1409392645) (lf 1925288) (lf 1409392645) (lf 1409392645)) (lf 8707709976289488437388) (lf 13893165199) (lf 2056403)) (node (node (lf 13892706439) (lf 138553766936676) (lf 13892706439) (lf 13892706439)) (lf 12752142502) (lf 16711884953) (lf 141304358887615)) (node (lf 17593863946248) (lf 17114325179) (lf 17248788689) (lf 3260711)) (node (lf 125906229436549) (lf 1035941177349128326) (lf 136355080077480) (lf 9664225296))) (node (node (node (lf 1105927) (lf 12885450816) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 5839151123) (lf 2039929)) (node (lf 936845489248239752) (lf 12819325083) (lf 12839492372788973043788) (lf 17249050873)) (node (lf 10403094669) (lf 141300197744817) (lf 59930162274341) (lf 3277117)) (node (lf 8486285992611741450374) (lf 12175328519692063703106) (lf 7315497005) (lf 10201096216))) (node (node (node (lf 1677795333) (lf 15302418532) (lf 1677795333) (lf 1677795333)) (lf 106114751766673) (lf 119311307415701) (lf 17114816731)) (node (lf 46732801155093) (lf 106115557187765) (lf 139103053717709) (lf 3178765)) (node (lf 12751945870) (lf 1613893) (lf 495453140528414790) (lf 3195211)) (node (lf 876589) (lf 7315497029) (lf 69826438291535) (lf 12886237248)))) (node (node (node (node (lf 1335429) (lf 16912769148) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 7449731143) (lf 1007715)) (node (node (lf 13758505101) (lf 139652204838996) (lf 13758505101) (lf 13758505101)) (lf 32988906012708) (lf 1108007568621101266) (lf 1139548160517701820)) (node (lf 7822230218758660702340) (lf 1432179870104240174) (lf 14967070935) (lf 3244321)) (node (lf 55528894275589) (lf 5839052807) (lf 8121032807) (lf 3285391))) (node (node (node (lf 4630814725) (lf 105565196386356) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 1712209) (lf 1728691)) (node (node (lf 1771031555610981269512) (lf 136354877866086) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 16510337190) (lf 6241869907) (lf 9445881521099734106334)) (node (lf 118757524668552) (lf 2089151) (lf 140752388325592) (lf 3195179)) (node (lf 1368103) (lf 5436383241) (lf 876643) (lf 125353990062096))) (node (node (node (lf 2617434119) (lf 125357211287616) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 14698602707) (lf 136905708339416)) (node (lf 3422724115) (lf 9224227824150620029082) (lf 1567320846287667276) (lf 1157564759124410560)) (node (lf 12684796045) (lf 1153027620231151792) (lf 486445941139210276) (lf 3277119)) (node (lf 128104984289447) (lf 1925325) (lf 139104127590605) (lf 125354526933016))) (node (node (node (lf 92918464454791) (lf 1925187) (lf 92918464454791) (lf 92918464454791)) (lf 1466419) (lf 990909030104334484) (lf 2072701)) (node (lf 10268876947) (lf 139100906021045) (lf 1826911) (lf 3178773)) (node (lf 14899724430) (lf 5704818693) (lf 131407277777095) (lf 3342667)) (node (lf 10994736881380318609442) (lf 14027432133) (lf 140203773452463) (lf 1597603)))) (node (node (node (node (lf 1597575) (lf 12886278208) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 7449731087) (lf 811059)) (node (node (lf 1171471) (lf 15772336214) (lf 1171471) (lf 1171471)) (lf 103915996881045) (lf 14564384981) (lf 69827243663423)) (node (lf 1252047976952643590) (lf 140200686117051) (lf 17114587351) (lf 3178789)) (node (lf 95119098552453) (lf 56630687883271) (lf 991337) (lf 3187075))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 14027448465) (lf 16712130775)) (node (node (lf 114908697059469) (lf 16644923512) (lf 114908697059469) (lf 114908697059469)) (lf 4094124059) (lf 6376087579) (lf 9445881518900173848766)) (node (lf 118757524668552) (lf 35738356260897) (lf 1859683) (lf 3326251)) (node (lf 11745435815) (lf 57179973910536) (lf 1925347) (lf 136349106503696))) (node (node (node (lf 13355786375) (lf 136352327729216) (lf 13355786375) (lf 13355786375)) (lf 4362477613) (lf 1744981) (lf 8389615707)) (node (lf 14161191059) (lf 68723570860085) (lf 14832853205) (lf 3227907)) (node (lf 120956615032972) (lf 565315) (lf 128108474179749) (lf 3195205)) (node (lf 792726454291169416) (lf 1794243) (lf 1067481769849749676) (lf 136349643374616))) (node (node (node (lf 92919001325701) (lf 16644595832) (lf 92919001325701) (lf 92919001325701)) (lf 11289668610479358230546) (lf 52232641470487) (lf 68726792364093)) (node (lf 14295408787) (lf 139101174472885) (lf 1576312102422495310) (lf 3162391)) (node (lf 1335331) (lf 97926681115943859833552900) (lf 9076870068535266394310) (lf 3293533)) (node (lf 1925293) (lf 14832738501) (lf 1144045712696983726) (lf 14362632278))))) (node (node (node (node (node (lf 286727) (lf 876579) (lf 286727) (lf 286727)) (lf 1053944579064430754) (lf 15906480269) (lf 7449747505)) (node (node (lf 1155085) (lf 117661971955796) (lf 1155085) (lf 1155085)) (lf 1466515) (lf 47834259308566) (lf 141304224768237)) (node (lf 99516071190661) (lf 139100905971885) (lf 14967038159) (lf 3326231)) (node (lf 1351843) (lf 954875284410613892) (lf 9076870067985174806694) (lf 3342687))) (node (node (node (lf 1409359877) (lf 15302197348) (lf 1409359877) (lf 1409359877)) (lf 12684992653) (lf 14027448463) (lf 2023635)) (node (node (lf 11745239183) (lf 15301697636) (lf 11745239183) (lf 11745239183)) (lf 103366241058964) (lf 136903762043033) (lf 69827176415294)) (node (lf 18143619751945) (lf 140200686117039) (lf 17248805073) (lf 3162407)) (node (lf 99517413499013) (lf 127008023044231) (lf 136355080093924) (lf 11275468816))) (node (node (node (lf 13221666949) (lf 136351522422836) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 6107603027) (lf 16577781975)) (node (node (lf 7674638247921714299016) (lf 138555109113976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819341499) (lf 1810525) (lf 17249067257)) (node (lf 1794203) (lf 35738289045536) (lf 59930162520133) (lf 3309875)) (node (lf 11745419399) (lf 876623) (lf 7315693613) (lf 11275534360))) (node (node (node (lf 1122313) (lf 14362001475) (lf 1122313) (lf 1122313)) (lf 106114751783057) (lf 46734747664404) (lf 17114833147)) (node (lf 46732801122323) (lf 11658630518499585720364) (lf 16980353229) (lf 3326211)) (node (lf 14966546575) (lf 1630403) (lf 1062977070777794724) (lf 3293511)) (node (lf 1044931881915941000) (lf 6241787981) (lf 7449927727) (lf 12080021539)))) (node (node (node (node (lf 9518817198302440767492) (lf 16643981347) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 6376005711) (lf 60480388137008)) (node (node (lf 9731940485) (lf 15772319828) (lf 9731940485) (lf 9731940485)) (lf 33538661834773) (lf 122609976631495) (lf 1153060609606910172)) (node (lf 14295408773) (lf 1564735) (lf 1827023) (lf 3293467)) (node (lf 1351717) (lf 5839118407) (lf 7047274597) (lf 3342691))) (node (node (node (lf 4630618117) (lf 16644374648) (lf 4630618117) (lf 4630618117)) (lf 1433647) (lf 16040845519) (lf 2056371)) (node (node (lf 13892968591) (lf 139653278580836) (lf 13892968591) (lf 13892968591)) (lf 135252682358950) (lf 1117012018962530456) (lf 141304358756543)) (node (lf 17593863929864) (lf 17114325179) (lf 17248755921) (lf 3309863)) (node (lf 6641602578041397330052) (lf 5436399685) (lf 1925227) (lf 13087408144))) (node (node (node (lf 1543577607) (lf 13087801408) (lf 1543577607) (lf 1543577607)) (lf 12819226767) (lf 14430150867) (lf 1153058410315186392)) (node (lf 1204243) (lf 16845889723) (lf 1567303803656110156) (lf 141304224751809)) (node (lf 12684845205) (lf 106115624304816) (lf 486445941139456068) (lf 3326269)) (node (lf 97318121824421) (lf 1695949) (lf 68726792429645) (lf 13087473688))) (node (node (node (lf 1677860873) (lf 15435874371) (lf 1677860873) (lf 1677860873)) (lf 106114751733905) (lf 990910679573217476) (lf 17114816699)) (node (lf 46732801122309) (lf 12953559227) (lf 14832804045) (lf 3195149)) (node (lf 14899429518) (lf 5704884293) (lf 495453140528414758) (lf 3244363)) (node (lf 483375) (lf 7315628109) (lf 69826438291503) (lf 548899)))) (node (node (node (node (lf 1597573) (lf 17046683683) (lf 1597573) (lf 1597573)) (lf 3984766962290204639244) (lf 5302181903) (lf 1007699)) (node (node (lf 11610988677) (lf 125358687682646) (lf 11610988677) (lf 11610988677)) (lf 32988906012692) (lf 1108004270019068102) (lf 1153060608667254972)) (node (lf 47830433718291) (lf 1432213954964701230) (lf 17114587355) (lf 3277089)) (node (lf 10773132750418740527108) (lf 6912794631) (lf 8121032805) (lf 3342703))) (node (node (node (lf 9463472261) (lf 12080144436) (lf 9463472261) (lf 9463472261)) (lf 4228243495) (lf 663631) (lf 1126035161941164210)) (node (node (lf 2951695233922430500872) (lf 138553901154406) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 135252682358950) (lf 8255152219) (lf 9445881521099734106302)) (node (lf 14496768148) (lf 17114325167) (lf 140752388325584) (lf 3244331)) (node (lf 56628003266567) (lf 57179973926980) (lf 1007723) (lf 126453501706256))) (node (node (node (lf 4764917767) (lf 126456722931776) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 14430134419) (lf 140754200363224)) (node (lf 3025491222364862709779) (lf 1548349) (lf 14832853205) (lf 3162371)) (node (lf 14832607381) (lf 140750441922736) (lf 130307497681061) (lf 3326271)) (node (lf 128104447402121) (lf 1695939) (lf 139104127590573) (lf 126454038577176))) (node (node (node (lf 92919001325703) (lf 1597547) (lf 92919001325703) (lf 92919001325703)) (lf 3959857203) (lf 990910679573102740) (lf 68727732019293)) (node (lf 99516071190675) (lf 16980091067) (lf 69825364451415) (lf 3227925)) (node (lf 35736342700049) (lf 6778560517) (lf 131407277777063) (lf 3178845)) (node (lf 1433773) (lf 14832771277) (lf 131407143362735) (lf 14227767331)))) (node (node (node (node (lf 1335443) (lf 1376323) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 4058707078566841466894) (lf 679987)) (node (node (lf 1216014781417381894) (lf 136353804124246) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 103366241173668) (lf 136903762043093) (lf 69827243532351)) (node (lf 1253401) (lf 12953575599) (lf 17114587343) (lf 3195173)) (node (lf 125905692598437) (lf 98531217821735768159698950) (lf 136904835916005) (lf 3219847))) (node (node (node (lf 10000375941) (lf 125356405981236) (lf 10000375941) (lf 10000375941)) (lf 4058562945784431820814) (lf 14027432081) (lf 2040055)) (node (node (lf 97316511015049) (lf 16912449643) (lf 97316511015049) (lf 97316511015049)) (lf 4228341811) (lf 4501428942933745877018) (lf 9408965512754617893054)) (node (lf 155037179535378) (lf 35738356162593) (lf 6913040483) (lf 3260721)) (node (lf 127005338443943) (lf 647245) (lf 2056427) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (lf 4362477585) (lf 51132995624981) (lf 8389615675)) (node (lf 945853788618653843) (lf 35738221977645) (lf 16980353243) (lf 3252619)) (node (lf 120958896783508) (lf 581699) (lf 1062977070778040516) (lf 3227973)) (node (lf 1044931881915957412) (lf 1925339) (lf 1135037413930401964) (lf 138548666662936))) (node (node (node (lf 92919001391241) (lf 16912449603) (lf 92919001391241) (lf 92919001391241)) (lf 1482931) (lf 47834326425623) (lf 68727664902236)) (node (lf 117110136283283) (lf 12953559213) (lf 1576329145188302926) (lf 3211543)) (node (lf 303139) (lf 125908377247941) (lf 9076870068535266394278) (lf 3342685)) (node (lf 1433763) (lf 15906480325) (lf 1076488969238724782) (lf 15301640227))))) (node (node (node (node (node (lf 548871) (lf 1925155) (lf 548871) (lf 548871)) (lf 1417261) (lf 8707854109071898083468) (lf 7315726385)) (node (node (lf 1206988890464952324) (lf 125358553464916) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 12550824083) (lf 51682885550102) (lf 139105067180253)) (node (lf 117108257235077) (lf 16980091061) (lf 17114587351) (lf 3195163)) (node (lf 1368227) (lf 1026932878448541828) (lf 1908841) (lf 3162467))) (node (node (node (lf 2483101701) (lf 15436415078) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 14966972615) (lf 2023603)) (node (node (lf 13892722831) (lf 15772450916) (lf 13892722831) (lf 13892722831)) (lf 12819259559) (lf 16711885013) (lf 69826371108926)) (node (lf 17593863946260) (lf 17114341567) (lf 14832836817) (lf 3211559)) (node (lf 125906229502117) (lf 1035945575865442498) (lf 128108541542568) (lf 98965710602256))) (node (node (node (lf 13221798021) (lf 138550545711156) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 5704933395) (lf 2023655)) (node (node (lf 936845489248256140) (lf 139654620758136) (lf 936845489248256140) (lf 936845489248256140)) (lf 12685107355) (lf 68725718605909) (lf 141304358969537)) (node (lf 14698111123) (lf 35738154827808) (lf 59930162520101) (lf 3178813)) (node (lf 15503581351) (lf 745539) (lf 8389501005) (lf 98966247473176))) (node (node (node (lf 1140924423) (lf 14362894422) (lf 1140924423) (lf 1140924423)) (lf 106114751766697) (lf 50583239688212) (lf 16980599003)) (node (lf 29138736029701) (lf 11658900736126696767532) (lf 1810637) (lf 3350935)) (node (lf 14966841499) (lf 1728707) (lf 1892455) (lf 3342663)) (node (lf 385069) (lf 7315529805) (lf 8523735119) (lf 12080930868)))) (node (node (node (node (lf 1106053) (lf 16644333688) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 7449747535) (lf 60480119504944)) (node (node (lf 95117487743109) (lf 136353669906516) (lf 95117487743109) (lf 95117487743109)) (lf 29140480991253) (lf 9076798002144061571270) (lf 1153060609606910140)) (node (lf 14295670933) (lf 69823350956091) (lf 2089183) (lf 3178785)) (node (lf 29140078338053) (lf 6912860231) (lf 8121032807) (lf 3309933))) (node (node (node (lf 2483200005) (lf 16912810108) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 16040714383) (lf 1859795)) (node (node (lf 927837190414786694) (lf 15435915366) (lf 927837190414786694) (lf 927837190414786694)) (lf 16510337202) (lf 1794139) (lf 140204578824415)) (node (lf 119307280490633) (lf 1564847) (lf 1153043565163249872) (lf 3326247)) (node (lf 8412490009117514285188) (lf 4765294601) (lf 893035) (lf 116557896908816))) (node (node (node (lf 2617319431) (lf 116561118134336) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 14698586323) (lf 140754200477928)) (node (lf 1543675923) (lf 12550824091) (lf 1567320846287716436) (lf 17249050817)) (node (lf 14832328853) (lf 1153027620231151792) (lf 486445941139456036) (lf 3211583)) (node (lf 128104447402149) (lf 1679555) (lf 68726792429613) (lf 116558433779736))) (node (node (node (lf 9739988966106397196292) (lf 15436636262) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 864788446912544936) (lf 990910679573217428) (lf 16846119099)) (node (lf 10182836929063844724740) (lf 139101174472891) (lf 16980353237) (lf 3293453)) (node (lf 14899724442) (lf 6778626117) (lf 468430992672604198) (lf 3260747)) (node (lf 876591) (lf 7315496973) (lf 110621361574202983892762670) (lf 1597475)))) (node (node (node (node (lf 1204359) (lf 17046986878) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 7449862223) (lf 1007667)) (node (node (lf 13758734477) (lf 126458199326806) (lf 13758734477) (lf 13758734477)) (lf 29140413874196) (lf 1108007568621101254) (lf 2089087)) (node (lf 47830433718279) (lf 12953575611) (lf 140202699579599) (lf 3293473)) (node (lf 10773348923200854310916) (lf 56630687948871) (lf 860261) (lf 3252619))) (node (node (node (lf 10000343173) (lf 13087703092) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 663629) (lf 17114800375)) (node (node (lf 2951695242168969052168) (lf 139653412798566) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 4228358203) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 118757524668552) (lf 1581121) (lf 140752388292816) (lf 3260715)) (node (lf 1324083581831888902) (lf 57179302821896) (lf 1941739) (lf 9664552976))) (node (node (node (lf 4765048839) (lf 12885778496) (lf 4765048839) (lf 4765048839)) (lf 4362477615) (lf 14698569875) (lf 2056315)) (node (lf 10403094675) (lf 35738222026805) (lf 16980353243) (lf 3187075)) (node (lf 14832607373) (lf 140750441906352) (lf 130307766132933) (lf 3350935)) (node (lf 128104984289445) (lf 1794255) (lf 130307497500845) (lf 10201423896))) (node (node (node (lf 84122371432581) (lf 1925315) (lf 84122371432581) (lf 84122371432581)) (lf 3557187603) (lf 1761367) (lf 68727732019261)) (node (lf 117108257235091) (lf 106115557138605) (lf 69825364418639) (lf 3293461)) (node (lf 158331889188880) (lf 55531042086981) (lf 128108608413863) (lf 3244381)) (node (lf 1417379) (lf 15906513101) (lf 140203773255855) (lf 14228414548)))) (node (node (node (node (lf 1597587) (lf 1597608) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 14027448519) (lf 67076786634802)) (node (node (lf 9731956871) (lf 138552827412566) (lf 9731956871) (lf 9731956871)) (lf 103366241173652) (lf 119311441764505) (lf 69826438225983)) (node (lf 18143619768341) (lf 1581247) (lf 14967087321) (lf 3227941)) (node (lf 99517145063557) (lf 127008023109831) (lf 128108608659625) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 126455917625396) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 114912791199888) (lf 17114783975)) (node (node (lf 114908697059465) (lf 16913358972) (lf 114908697059465) (lf 114908697059465)) (lf 4228341787) (lf 14967087323) (lf 141304359002361)) (node (lf 155037179789339) (lf 35738221944865) (lf 106993846205060452603936802) (lf 3195187)) (node (lf 11342766215) (lf 745549) (lf 1941613) (lf 139647641436176))) (node (node (node (lf 13355835527) (lf 139650862661696) (lf 13355835527) (lf 13355835527)) (lf 11215908654132681342992) (lf 51132995510293) (lf 8523833435)) (node (lf 1220629) (lf 68723839311925) (lf 14832804045) (lf 3260675)) (node (lf 120958896783500) (lf 680003) (lf 1062977070778040484) (lf 3293509)) (node (lf 8560081976655523119240) (lf 1053962173398220994) (lf 1957999) (lf 139648178307096))) (node (node (node (lf 756688309476966532) (lf 16913031292) (lf 756688309476966532) (lf 756688309476966532)) (lf 12550840499) (lf 52232641372183) (lf 68727664902204)) (node (lf 10268876933) (lf 139101174472877) (lf 14967070935) (lf 3227927)) (node (lf 319523) (lf 117111747289221) (lf 8781695141208057757862) (lf 3211615)) (node (lf 1532079) (lf 13758931085) (lf 1144045712696787118) (lf 15302156388))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1202331c5b50cc5 0x13bc34948cb8722 0xaac31382b2919b 0x69418182a48557) (w 0x9f415741a58216 0x42c0cf82a48567 0x234632c86a4919f 0x1182469c4430905)) (q (w 0x154a46ac67d0c2a 0x235e2e083710b2e 0xc6e18d83250409 0x5ca192c6150d49) (w 0x26246cc2410a1a 0x3ac14a48db87fe 0x237e17c829e91bb 0x23863208517091d))) (q (q (w 0x1b5436b871b032d 0x7441a648e3801a 0x239e12880ae91cb 0x23a631386310af9) (w 0x1aca475c5e10d45 0xf7a476c6250c56 0x120a477c50d0a06 0x18ac23748f18c3a)) (q (w 0x199434648f38d1a 0x23de221846291eb 0x56247cc6410925 0x125a47dc14101f2) (w 0x1caa248c4910c4a 0x1b4442e44978f26 0xc8c102472b8d96 0x14f42b543198632)))) (q (q (q (w 0x1994361869091fb 0x2406084846e91ff 0x1a42481c79d0ed5 0x110c24049058cca) (w 0x24262c7860e920f 0xaaa485c6190901 0xccc157490d8666 0x168c429490f8c86)) (q (w 0xaba488c81b10b6 0x196435049138c92 0x245e2848492922b 0x120448cc6150d41) (w 0x247622184649237 0x1a3a48fc6590d45 0x9f448749218cca 0x68445382049247))) (q (q (w 0x18a492c1850332 0x1b0448249278386 0x1c1e3ce87069253 0xa7a495c6fd0231) (w 0x99c102492d8c4e 0x24c62028692925f 0x24ce31b863b1141 0x1dc2371c6e30e05)) (q (w 0x7cc1e587390f06 0x24d631d86508e07 0x194249bc1bf0561 0xa0414f49398c7a) (w 0x246a49ec0fd1277 0xa9220ac4150836 0xc34157441b8332 0x7cc373873a927f))))) (q (q (q (q (w 0x2506226846e8e77 0xaaa4a1c643055d 0x251e18f8945837e 0x18a4a4c32702e5) (w 0x186c2a8494b837e 0x253e1838690929b 0x23e24a8c6690409 0x1e5c37f49538a36)) (q (w 0x40408188388dff 0x255e2f086a692ab 0xa7a4acc4ef08dd 0x1b9c382495b84fa) (w 0x257610b82048e0b 0x21ee407887b0041 0x3724afc5950fa5 0x3ec4b0c2850282))) (q (q (w 0x160e323858292c7 0x43c4b2c307053d 0x25a60dd82aa92cf 0x11ca4b5c32b0409) (w 0x25be151896d8c66 0x12524b8c31f055d 0x61c0f049738c66 0x18cc1584975830a)) (q (w 0x199c26149778c4a 0x25ee32182b092f3 0x11924bec2730561 0x1ce40f9497f8c3a) (w 0x260631b86508e73 0xf7a4c1c4e9129d 0x14e421384bf07f6 0x51c26149858a6e)))) (q (q (q (w 0x143c4a4414788ae 0x252632482b088af 0x25924c3c1870312 0xc041ab496584fa) (w 0x262e2e086829313 0x1a024c6c0650275 0x3cc010498f8cb2 0xb7c4c7499181fe)) (q (w 0x265607f813a9327 0x1aca4cbc36b0769 0x1e5c36d49998cca 0x267600687351337) (w 0x15742b082230bb9 0xbcc1828204933f 0x344cd876c9343 0xb7c33f499b8796))) (q (q (w 0x2696309854e9347 0xa824d3c2d50cfd 0xdc423049a984fa 0x51426e84c29357) (w 0x26be0a284c2935b 0xed24d8c5d30abd 0xc2410249b38b2e 0x11420349b585ea)) (q (w 0x1b9c37249b78bb2 0x1b9e14080dc8dcb 0x11844dcc6190a99 0xca410f82049377) (w 0x9f415982a1053e 0x26fe1418634937b 0x24ea4e0c4530cde 0x3e44b2493b81f2)))))) (q (q (q (q (q (w 0x271614182049387 0x19f24e3c10b12c9 0x199c31a49c98cb2 0x273631c864e9397) (w 0x214a4e7c2df0d01 0xd941d449d186e2 0x274e33682048753 0x19fa4eac2df068d)) (q (w 0xbf418c49d78b92 0xd424ecc35706aa 0x170433e49db85da 0x324efc65913bb) (w 0x118a36dc6dd0db6 0xd4a36ec2970c3a 0x5ba4f0c247047e 0xdc441e49e38286))) (q (q (w 0x279e1f5867c93cb 0xaba4f4c2550689 0x27ae0c381c7138a 0x8124f6c27d0539) (w 0x170441e41bd837a 0x27c618686a293df 0x119a4f9c14302bd 0x9b406549f581d6)) (q (w 0x26764ce81f293ef 0xeda4f7c9ef0cf9 0x69c4f649f98246 0x27f630b829493f7) (w 0x27fe4e782df01d6 0x7ca500c81b1032 0x184c2a647358e6a 0x1db63b683ca9407)))) (q (q (q (w 0x812502c2eb0409 0x2164503c30305e2 0x282e30a86809413 0x26ba4d9c3711365) (w 0x157a506c66b0a2a 0xe403f4a0f8bae 0x284e12e83449423 0xa5a50ac21f053d)) (q (w 0x50c1694a1781d6 0x286e03687a49433 0x119250ec5d50abd 0x185c3524a1f86d6) (w 0x1b5c36a800c9443 0x1b5e18f834c8dab 0x1ad2511c2d50699 0x3ac47b4a258642))) (q (q (w 0x274e2de89d2944f 0x28a60be8181142d 0xf7a515c1c11035 0x199435a4a2d828a) (w 0x28c61c18560945f 0x4b2519c3330d79 0x5040ae4a3581ce 0x28e612e89d4946f)) (q (w 0x31a51dc25d068d 0x185c3404a3d8122 0xb7c14a4a3f852a 0x290e13982ae9483) (w 0x30a4b1c45112c5 0x37c09a4a4580ee 0x292603283b8948f 0x18d2525c44d0925))))) (q (q (q (q (w 0x19fa167c2d1059e 0x1dfa168c5c905c6 0x2912481c3cb1206 0xb1c1854a45811a) (w 0x19b419586bc858f 0x29360a0816c8617 0x812502c2f71409 0x1aca527c2ed05fa)) (q (w 0x10ac5164a518a1e 0xd94477817302de 0x294e2848530945b 0x29562b083fd0abd) (w 0x11d252bc4430909 0x107c2984a5986d6 0x121430c856a94b7 0x24d6250893494bb))) (q (q (w 0x1a3c31682170539 0x10e41dc4a5f843a 0x298e05280c894c3 0x1942532c5e10d41) (w 0x29a63688a67894e 0x9c2535c09102c1 0xd541a882450432 0x29be368893494db)) (q (w 0x123a538c505091d 0x1252539c45309fe 0x1ada53ac64908aa 0x29de32483210a0e) (w 0x29e617d88bf1409 0x119253dc50f0d6d 0x14f42b64a7d93a2 0x1d6e3ce875a94ff)))) (q (q (q (w 0xa92540c0610561 0x10a42ff4a83831a 0x2a1e1108160950b 0x15f2544c6190add) (w 0x6cc2b64a8b8a82 0x2a3e02c8138951b 0x15b2548c5e114fd 0x184c2b54a938bc2)) (q (w 0x20dc42188ee952b 0x110c4f2846491df 0x13fc26c8532952f 0x2a6e2e0867e9533) (w 0x177c54ec38b0b09 0x2a862e08552953f 0x2a8e24a85770561 0x2a9609c80370269))) (q (q (w 0x26463f5884d1321 0x2a9e31c859d0ca5 0xd52554c1010549 0x9ac18c4aab847e) (w 0x94a556c35106ae 0x18b414f4aaf814a 0x2ace0e382ac9563 0x1a4255ac391090d)) (q (w 0xc841564ab789d2 0x126c5254ab98c86 0x2aee06f8a829497 0x57253bc6c914ed) (w 0xe442424abd8286 0x2576120895c957f 0x2572560c05b0b01 0xd5c14f82a504fe))))))) (q (q (q (q (q (q (w 0x2b1601d85609587 0xa72541ca830aa5 0x10e41dd4ac78c62 0x2b2e31882a09593) (w 0x1ad2566c6450b09 0x2b3e18d8355048a 0x32568c3f70a71 0x141c24846e58dca)) (q (w 0x2b5610e856295a7 0x2aae18e8aab0559 0xac256bc0590561 0xe442b84ad98392) (w 0x2b76052817295b7 0xa824b5c33112d5 0x92c1564adf8356 0xacc12382b095c3))) (q (q (w 0x1784307424784fa 0x191c1594ae38872 0x285650a82a095cb 0x6cc573c30d0555) (w 0x2bae2f0860c95d3 0xab2576c5df0d79 0x9240b94aef861a 0xaaa578c32f0556)) (q (w 0x10e43084af3847e 0x2bde4b582b295eb 0x26f257cc53d0add 0x190c57b49bd848e) (w 0x2bee1c883b695ef 0xd5257ec5e115b5 0xe4452b4aff8632 0x2c0e21c879e9603)))) (q (q (q (w 0x2c1617f82ef0409 0xd52583c5410af5 0x11c2579c31d15e6 0xc7c1554b098076) (w 0x2c3610e855e9617 0x1a3a587c6290ac5 0xa7c561862d0b6e 0x1aea561c2fb06a2)) (q (w 0x22aa35cc6b90c42 0x8840d746bb86e2 0x10bc4734b11807e 0x236e02088da91cf) (w 0x19c2588c1851621 0x16e42fc46718b7a 0x17f62dc85fc8bf3 0xe9a2fdc5b90bf5))) (q (q (w 0xd941d543a786ca 0x11661b384588757 0xe1a1c2c3630709 0xd8c1c4438786c6) (w 0x72e0c381ca8713 0x176a2ffc5b90bfd 0x16dc2ee45db8b6e 0x6be0c281ae8bbb)) (q (w 0x6c20d6c1850359 0x18f415941b1830a 0x2c5631e864e9627 0x2a124aec18512b9) (w 0x40446f4a858b72 0x17462d785d0962f 0x6da0dcc17f0371 0x60413d41b782fe))))) (q (q (q (q (w 0xdee1ad837a84f7 0x6521cec35d0739 0x16c42f7419582fa 0x14fe2d9853e8bdf) (w 0x28220cbc17d032d 0xc1452f4a098fd6 0x26161b1898494bf 0x2a424f5c64713d5)) (q (w 0x13dc20a4b198b12 0x236612188d8882b 0x2642571c59115c5 0x5f44714b1b801e) (w 0x1b86370800c91c7 0x3236cc6d90019 0x1cc40f9400d8dbe 0x1cc639981f28dbf))) (q (q (w 0x9ea0f9c73703e5 0x1d0c13d47338e82 0x1cfe39f827a8e6f 0xf2a13dc74504f5) (w 0x1dac1e547418ed2 0x1d163b783ca8e87 0xf2a3b4c7710795 0x1e2429f43cb8ee6)) (q (w 0x1dbe3c6853e8ed7 0x14fa3b8c78b0a7d 0x1e64331453f8f0e 0x1bee3cd86fa8cc7) (w 0x1b7a392c79b0e49 0x1e6c3a046df8f36 0x14fe3cd853e8e83 0x1bb2331c79b0cc5)))) (q (q (q (w 0x1e7438e46ed8f3a 0x1d263ce87488e3b 0x1cc236cc79d0db1 0x1e7439f47318f3a) (w 0x1d0e3ce87428e7f 0x1c7a37ac7970de9 0x1e5c394471f8f2e 0x1d763cb875c8e53)) (q (w 0x1daa399c7970e65 0x1e4c39e476b8f2e 0x363c9800c8e7b 0x1d120f9c79303e5) (w 0x1e0c37747458f26 0x1bde3c186f68ddf 0x1c5a386c7830e19 0x1e0c3af47178f06))) (q (q (w 0x1d963c187648ebf 0x1b823b9c7830ef5 0x1e0c3b446e18f06 0x1d563ab87548ed3) (w 0x1cba391c7570e45 0x1d5c37c472f8eae 0x1d363ab874c8df3 0x8238cc7570e31)) (q (w 0xf54010475790ee 0xd9e1b3802087ab 0x821b1c3630041 0x21d4010477b8fde) (w 0xd661ac80208f07 0x821b2c3650041 0xf3c010436986d2 0xf6e1ed8020879f)))))) (q (q (q (q (q (w 0x823c3c81f0041 0x218c010478990d6 0x1e3642680208f17 0x823c9c87f0041) (w 0x219c01047979106 0x1e6e43780208f33 0x823cec7cd0041 0x1eb401047cd906e)) (q (w 0x7e00f83de8043 0xf7a3d6c7f307bd 0x6c1ef4015802a 0xf7e40587ac8037) (w 0x1dea3abc80b0ead 0x20243c1477b82f6 0xd663f883588f07 0x1dba1b4c18b06d1))) (q (q (w 0x60c3b8476f8306 0x14fe0c1853e8ee3 0x1e1a3b5c1830ed5 0x1ffc3c447878fc6) (w 0x1e2e3fb878a8f13 0x1e4a3c6c7eb0f19 0x205c3cb47939026 0x1e663fd87988f2f)) (q (w 0x1e723cdc8030f35 0x1f9c3e6479d8f86 0x863d180208f5b 0xa5a3d1c9eb0555) (w 0x16fc2b147cd8c36 0x26723f9c6830fdf 0x21ea40fc27704ea 0x22ec00a801b003e)))) (q (q (q (w 0x21363238580906f 0x89c34848638382 0x18ac435c5db10cf 0x23cc237847507fa) (w 0x25ac4a1486f89c2 0x3dc083878690eb 0x9742e08af490ef 0x220e1c8883e90ff)) (q (w 0x121c22583930db5 0x178441f48f38906 0x2c761b888ac93d7 0x9f458fc19f0541) (w 0x2c8e2ca88ac9643 0x22aa592c599110d 0x6fc1b34b278b2a 0x21ac3464b2992ee))) (q (q (w 0x2bd62cd8af490d7 0xd52595c1c10af9 0x2c141328b2d863a 0xdac2394b2f955a) (w 0x16142ef86a29663 0xa72599c6290cae 0x2c440b04b358086 0x184c33e4b37854a)) (q (w 0x11144cd4b398a9e 0x25fc14a4b3b888e 0x1a4410e895092ff 0x127432849518d2a) (w 0x199435b4b3d8c76 0x10c11181ae967f 0x1a44316829d053e 0x9941024b418d2a))))) (q (q (q (q (w 0x170c1e54b4384d6 0x2d1e07c878a968b 0x18325a4c27f1431 0x26b25a5c5af0b62) (w 0x26b6333851308a6 0x504140845501b9 0x12c1b440dd81f2 0x46c0068700969b)) (q (w 0x1da43c785d0969f 0x2d4622284628f1f 0x187a4b8c27d12e1 0x190459f4b538a8a) (w 0x2d5e2a4861e96ab 0x2d6634784010bb5 0x1d2a5adc5df0c1d 0x5ca174c2e903e6))) (q (q (w 0x13cc3524b5d813e 0x2d86200869096bf 0x15aa5b1c11108dd 0x2d9e29e8b658bc2) (w 0x5400d801f0f19 0x2dae04680ca96d3 0x230c00a801b0f2d 0x2dbe3618b3e96db)) (q (w 0x182a5b8c4c508c5 0x2440604b738b7e 0x16c43054b75813e 0x153c3fe4b778b5e) (w 0x182a5bcc17d0306 0x17843054b7b882e 0x2dfe2e0854c96fb 0xd6c1b0886910fa)))) (q (q (q (w 0x16d433f88bc9703 0x196454d4b838b5e 0x2e1e4488887170b 0x11cc1ff8041070d) (w 0x19f25c4c10f02c2 0x14642484b8b8b6a 0x2e3e32e8680971b 0x2e4611882330d45)) (q (w 0x2e4e1af835b08c1 0x2e5611882330d4d 0x2cfa557c32f155d 0x16cc2a74b978666) (w 0x1cce39987349733 0x16bc5c54b9b857a 0x2e7610586829717 0x2e7e2e683771375))) (q (q (w 0x19f25c7c2d9171d 0x17341f18ba19406 0x2e9602a856e9747 0x8ce119822f14fd) (w 0x15aa5d3c53d0a9d 0x2e925d4c411082e 0x14f42a64ba580a6 0x2eb617d89ec9757)) (q (w 0x2ebe1f483ed0aa5 0x1a825d8c62d0d21 0x1a925d9c5b50b62 0x2e925dac30f0cc2) (w 0x11342394bb78a7a 0x2eee2df868c9773 0x19fa5ccc5af1731 0xd0a5dec5cf0416)))))))) (q (q (q (q (q (q (q (w 0x151c30f4bbf861e 0x280e501867e8a8f 0x2ef25e0c04706c5 0x1e225dec5cf134a) (w 0x6c3c44bc381fa 0x2e725e2c015003e 0x4443c94b9d841a 0xbec4098a78978f)) (q (w 0x2f26087847294f3 0x2f025e5c30d0d49 0x21645b44bc1830a 0x16bc2d9854c96d3) (w 0x2f3e33086a2979b 0x26725e8c5df13e1 0xb645df499d85c2 0x5400d8798977f))) (q (q (w 0xc525e9c89b003e 0x18a435e43158ea6 0x2f5e324849297ab 0x1a4a5ecc44508c1) (w 0x43c4ad4bdb8cd2 0xe1a5efc2f917bb 0x2f86237847107f6 0xe1a5f1c36b076d)) (q (w 0x7c5b64be5802a 0x12742374b6d9186 0x1afc4904be7889a 0x6240c2829c9243) (w 0x2fae1c5849897d3 0x2fb624c862f0b01 0xa7a5f7c2f917d1 0x93c2fe4b35966a)))) (q (q (q (w 0x2fce5aa899917e3 0x23aa490cb611241 0x11541b34b618cb2 0x2fde049816097eb) (w 0x2aca5fcc0a5018d 0x281c14f4bfb865e 0x18cc1514bfd821e 0x108c2ff4b119622)) (q (w 0x3006391819497ff 0xa8a601c0690255 0x8cc1a24c05821e 0xdbc2e6854c8467) (w 0x30265c98860980f 0x1af2605c71f0329 0xff41c34c0d8a36 0xd741ad83b4981f))) (q (q (w 0xed4034839c9823 0xddc46a4c138776 0x1940ef4c158b9a 0x103c205856a982f) (w 0x1cc03c878c9833 0x32401a80c69837 0x307632d8680806b 0x65260fc511091d)) (q (w 0x10a41d54c218422 0xb343384c238ae6 0x129432846a98d52 0x1c0408c44a58c76) (w 0x40414f4c25801a 0x30a62f08914984f 0x2602615c6cb0ca1 0x170430649818d8a))))) (q (q (q (q (w 0x30be3218a2e985b 0x30c6255863d1855 0x9c2619c4e108e9 0x30d61ab8695043a) (w 0x2b6261bc391104d 0x17045014ad98c8e 0x30ee1b883b69873 0x1254282805b0755)) (q (w 0x128c48b4c3d8926 0x30fe2df8564922f 0x2602560c0591581 0x543c34c418956) (w 0x311616f8c389887 0x20924c5c2df1315 0x7141554c478b2a 0x31263668650838b))) (q (q (w 0x312e04a80ff02c1 0x293a626c9770929 0x4e2567c2fd159e 0xe3c2b54c4f80e2) (w 0x164c4134c518bc6 0x239e47386bc98a7 0x6be1508a15035d 0x315612486470395)) (q (w 0x1c0a62bc5d50d25 0x1a9420985e90cc2 0x239a62cc4810d4e 0x2a2446548e78c5a) (w 0x3cc07f87869513 0x317622188ca98b7 0x317e2ce85410ab9 0x1e1a570c24f15c1)))) (q (q (q (w 0x2d0c4ec4c6181f2 0x13bc47f4c6385da 0x167432748ff8602 0xafc1894c658c72) (w 0x319e2f386a0857f 0x23cc08a81170dc9 0x1072634c76d0796 0x10562f3838d082a)) (q (w 0x2ab220ec71f0ed9 0x9145274aad98c6 0x276419383510d72 0x31ae1b8855098c7) (w 0x2502636c5c10c15 0x1b45644c6f8936 0x31ce11f81ca98e3 0x119263ac4e10d29))) (q (q (w 0x1b45304c7786e2 0x31ee18189fa98f3 0x153a63ec9b908c9 0x318263fc53d0b12) (w 0x2e741a34c618216 0x12dc2314b9d85c2 0x16545c044b78962 0x3ac2324c8190d2)) (q (w 0x2572641c35b06be 0x32161ab83510596 0x11ba643c5410c69 0x2652644c46d008a) (w 0x9440b9499580f6 0xed2646c6b91917 0x323e1ad835d0b36 0x1a42480c4a91201)))))) (q (q (q (q (q (w 0x16542a64c918602 0x323a649c36106b6 0x6ac1514c8f8866 0x325e0d082a4992b) (w 0x3266226849f12a5 0x296a64dc4330a61 0xd742424a5b8a0a 0x4ea64fc35f193b)) (q (w 0x191424a4ca18072 0x329618086949947 0x1ae2653c5f10b09 0x233443e4ca98a1e) (w 0x16fc32b82d50cee 0x32b638f81969957 0x29ea657c6651305 0x1b2c31b8665066a))) (q (q (w 0x32ce036812c9963 0x14da4c1c6cb1305 0x109c24a4cb58876 0x12ac09a4cb78926) (w 0x32ee24e84929973 0x124a55bc6cb156d 0x1f40984b5f96be 0x32fe31c864c997b)) (q (w 0x330623783fb08e1 0x2202661cb4306a5 0x177c2b54cc58d7a 0x12ac3688654998f) (w 0x332e36286549993 0x193a65fc59d197d 0x1242666c6c50c6e 0x16442b54ccf8742)))) (q (q (q (w 0x33461b0835d0bc2 0x32ee31d844d1975 0x334e250863b0ca5 0x120266ac3850ac1) (w 0x1ada66bc35f06ba 0x18dc5f8c6b317e2 0x336e06f829499b3 0x127c66ec10312b1)) (q (w 0x23640644cdf889a 0x1884315849291b3 0x338e568869499c3 0x14d2672c2f9192d) (w 0x11442374ce78a1e 0x33ae11485dc99d3 0x25e2676c5410ac1 0xd741db4cef89fe))) (q (q (w 0x108c35c4cf186b6 0x18ac3464cf38842 0x33d61f983f708da 0x57a67bc4e70a61) (w 0xb844eb4cf98126 0x97421c860e93af 0x33f611385dc99f7 0x130a67fc4530925)) (q (w 0xb7c14944c389b2 0x340e0c685649a03 0x341603a807b06b1 0xd841ad858b0a99) (w 0xaac141895c9a0f 0x7040f081e30562 0x21cc2c9886d103a 0x342e682881c9a13))))) (q (q (q (q (w 0x3414686c2850561 0x164c436881d0382 0x218407b8d0a9a0b 0xd6c09a80df08ca) (w 0x194a685c13906be 0x291c2324d0f8c7a 0x344e2cf881c9a23 0x345634985bf0c21)) (q (w 0x342a68bc4330a69 0x70440e4d198956 0x347606f81309a37 0x347e678806508ca) (w 0x3422690c35b06be 0x12a44308d211a0a 0x346443c86471a16 0x192415a4d059a26))) (q (q (w 0x344e2c98d209a13 0x2182690cbcb0555 0x28ca689cd130952 0x344c6854d238c86) (w 0x21e2682cd0510da 0x34166858d050956 0x2eea328c6bf0ca1 0x2e125ddc54d098a)) (q (w 0x166468f4d1385be 0xd6c1af84a910c2 0x34144348d1910f2 0x13842364d059a16) (w 0x138436088f49a17 0x347e0e082b09a33 0x192402c805b1899 0x349612a8340989b)))) (q (q (q (w 0xabc693c2730529 0x68407a82a09a53 0x34b628386b29a57 0x2d961b0835d16c9) (w 0x15ba697c2210359 0x6cc0e0886d0b26 0x3312698c36106ba 0x331627985df0d32)) (q (w 0xd74699c5930ad5 0x17c0b94d3586c2 0x160421483a91a6f 0x34d4436859f0afa) (w 0x18b4318861f198a 0xd841af82b504e6 0x2d92662cd3109e6 0x22044368d358b26))) (q (q (w 0x160269cc6430c8e 0x167c69dc57d150a 0x220469a886d0a82 0x34e46628333065e) (w 0xd7c240881d1a62 0x187a662c86506ba 0x18241a3828b1956 0xedc2a8854d0246)) (q (w 0xd7c1ae85991822 0x320c430836106b6 0xd7c2428d050f96 0x2194662886906ba) (w 0x1a6469188808247 0x32ae2ef84f30cae 0x2e6c1a182b90e65 0x1cce00588710fda))))))) (q (q (q (q (q (q (w 0x7a439b8497036d 0x8dc00580070e66 0x15bc655861f13f2 0xd6c1af835d0ad6) (w 0x164c68287cb06c2 0xd7c1ae84850902 0xac2003c12310ca 0x48c41a800b84fa)) (q (w 0x346c003886d0c8e 0x1e24d800710da 0x2074091c1a11351 0x9f418382a28e67) (w 0x49430483468e6f 0x21f433d8c1119e2 0x15442a6818d0e6e 0x3024641883506c2))) (q (q (w 0xd7c1ad846501be 0x1c4308d050f96 0x1ccc43447378b32 0x20d423280df0e6e) (w 0xd7c00388611906 0x1e68287cb06b6 0x212c40e8d311615 0x37c46f4007800e)) (q (w 0x7c3c5473384fa 0x1cde446801b002a 0x2fd2196c32d1691 0x19142488493074a) (w 0xe9404f892690e3 0x249e12285fe91bf 0x27e60d0827f0539 0xab2497c261125d)))) (q (q (q (w 0x18fc2bd4b498c8e 0x15fc32283a89737 0x12c41e54bf58afa 0x191c4df4c0987da) (w 0x3046253864c937f 0x6da655c0470359 0x33162b5856f046e 0xed268dc54110c5)) (q (w 0x171c21b867d07d2 0x34d608782a09a63 0x16446284d3984fa 0x8144da8bda98a3) (w 0x39407686e497b7 0x6c00f879c9a7b 0x1b9a69fc7d9002a 0x33ba373c45101fa))) (q (q (w 0x812677c4d708a6 0xcbc19489a118ae 0x18943608a7a98af 0x25ac6174d418c56) (w 0x350e1628204985f 0x3516348868d044e 0x307a40fc81f0529 0x11c260fc64108a6)) (q (w 0xb8c3404d4781ee 0x9dc0198c249a93 0x309622f82950532 0x1e40cd826903bd) (w 0x353625184909a97 0x346a6a7c5d70ac5 0x8443414d1b8b3e 0x94421785fc9aa3))))) (q (q (q (q (w 0xb8c6a882929aa7 0x35563168aaa9aa3 0x1b241a88a4f159e 0x3402567c6430642) (w 0x187a6abc17d0302 0x355c3f24d598886 0xfbe1f7808a9aaf 0x2b7a6adc0df1971)) (q (w 0x42c3bd4d5d820a 0x35861c8856e9abf 0x35826b1c17b140d 0x2a4a6b0c18302fe) (w 0x2de26b2c18302fe 0x20026b3c7fd0b82 0x13144c74a939526 0x1f842cf8a929ad3))) (q (q (w 0x5fe2c3818302fe 0x359a549c111163d 0x31aa58fc58702fe 0x20526b5c18302fa) (w 0x259a58fcb1f1246 0x2c7c408896784fa 0x684183829c9adb 0x35bc6b587fc9adf)) (q (w 0x2c7c408858704fa 0x2c7e3f08d6d0fea 0x357a5fdc64717f5 0x9f415881bf01f2) (w 0x35b62e08b389abf 0x358a6b7c31d12d1 0x9f414e8d63900e 0xaac12081dc9ae3)))) (q (q (q (w 0x2c7e58f8d710376 0x35c60dd832f0555 0xb4c0df80d70ef5 0x35c410283290556) (w 0x2c7c021829b0332 0x201c0bd8d5f0c42 0x35c46b14b1f84fa 0x2c7e58f827d053e)) (q (w 0x1f82545c1c71515 0x24642414b1f963e 0x357e62681389233 0x1dea6b1c6330541) (w 0x35ce00a801b003e 0x237a6bac2d50d25 0xfac1da48df80e6 0x35e61fe83849aef))) (q (q (w 0x29926bdc4a11301 0x6046ac4d7d89e6 0x35844004d598306 0x2a944384d7f8b42) (w 0x15fc20f8bf49b03 0xbae17589f88aff 0x360e2be84290751 0x1dea6c2c0750261)) (q (w 0x4c4158807b050a 0x361e32381c11b0a 0x20026c4c5931ac1 0x11ba6c3cd891b0e) (w 0x37c2538d8b89c6 0x187c220817d052e 0x6040c18b1f0fca 0x355e58f8d569b1b)))))) (q (q (q (q (q (w 0x201c27684db1ae5 0x32141a582aa9ae7 0x1940ae81e103c6 0x11cc1c5836b076e) (w 0x218a642c1c11a36 0x32146b34d8f9b06 0x3216406859b100e 0x15f26c8c59f1acd)) (q (w 0x359c2a08d1b0852 0x7046c88c851ae6 0x166c6b087e11002 0x1fa40c1861f0882) (w 0xa4c16a80df1aae 0x1fd46c6880d052e 0x2c7c3f2817d0302 0x35866c48800990b))) (q (q (w 0x36344068c850c8e 0x24bc1a64c858fea 0xc844a182830fc2 0x5ec0c0829305aa) (w 0x2c7c3f2817d100e 0x355c3f48659102a 0xa0c1564c85990a 0x196456788149acf)) (q (w 0x5ec6ab87e91ab2 0x1f92642cc85100e 0x35aa6abcb1f1452 0x46448c4d598b32) (w 0x198c3a085e709ee 0xfa426887750df6 0x142318465096a 0x20143f681f10012)))) (q (q (q (w 0x60c0c0861f1aae 0x176a002cc850886 0x360a004c4050452 0x191c68d85410b3e) (w 0x356440087fd0382 0x37c3f08d851b12 0x355c3e08477000a 0x60414b4005901a)) (q (w 0x7c658f87e502fa 0x35fa331c0eb08c5 0x356c3e047ed8b0e 0x5f40c08a29052e) (w 0x160028b1f0fca 0x11bc16a80df0531 0x304431086250d22 0x5f436584a709c2))) (q (q (w 0x143fa8b1f0fca 0x11ca402cc851022 0x37c52c4c118c56 0x1f843f688049ab3) (w 0x201628785328fdb 0x14e2531c26314c5 0x37c6c34d6b8842 0x1f043f6880d03e2)) (q (w 0x35fe32f861e9ae7 0x2c1a6b9cd730fc1 0x5fc4008a2d0c8e 0x1041ff83871b12) (w 0x1a84239830d0bbe 0x201c30a8441064a 0x1fd427787ed101a 0x5fe6428811000a))))) (q (q (q (q (w 0x346c400858f1ac9 0x101411485db0fc2 0x120432b838b119a 0x5840c1817f0c3e) (w 0x204400287f509de 0xa4c16a80df190a 0x1f940f8818102fa 0x5fe3f6880d163e)) (q (w 0x9741978add0f41 0x23341a28229040a 0x201c0bd86570d3a 0x13bc0ae814302c2) (w 0xa4c16a81f101be 0x6040be8b1f0fca 0xe8c68d469d89e6 0x362400d88010fc2))) (q (q (w 0x1041ff83870ef6 0x1a7430f844108e6 0x5040b08183100e 0x1fd4277815d028a) (w 0x37c6428811000a 0x6040be829305aa 0x203458f87e503e2 0x5ca0c1c17f0fda)) (q (w 0x814050869d865e 0x1e8404680910ef6 0x5fc279818302ea 0x5840ae81410286) (w 0x37c277829305aa 0x201c0bd818103e2 0x1fd4642881102fa 0x35cc58f87e5000a)))) (q (q (q (w 0x11cc66188da8143 0x50c3158229063e 0x5840ae86910d2a 0x5ec0f880df0602) (w 0x1fd427086cf100e 0x1fa46428811000a 0x191c54540a18142 0x1ff42ca8b7882ff)) (q (w 0x1dee1418a188307 0x167c2be85f3040a 0x25ac32185410382 0x17546b0880702f6) (w 0x23342df87e10306 0x2054332829305aa 0x1fd40be81810142 0x20346428811000a))) (q (q (w 0x1658f87e50fda 0x7c2050c4a10ca9 0x18b4157417b948e 0x606023838482fb) (w 0x5ec00284a30ff1 0x60e2728ce282f7 0x1e86226849b12b1 0x1fd23f0c4e31281)) (q (w 0x143fc8a290936 0x1f023f2cb1f0fca 0x143fc87e50946 0x355c3fa844d1b16) (w 0x7c406f80050ff2 0x1f2a002c17b0f82 0xd843b8417b9a0a 0x1dae1b0876a83e3))))))))) (q (q (q (q (q (q (q (q (w 0x14fa3b7c3610edd 0x1014675436186c2 0x1dc6641817a8a7f 0x2be2328c6370ca1) (w 0x162c53f47c18b16 0x1f962c58bb68f97 0x321a3f4c3f519e9 0x192449b47ed8c72)) (q (w 0x1fe62d78c088feb 0x21fa3fec58916cd 0x162c5d348018b2e 0x20362648c14900f) (w 0x1e3a408c6651241 0x19045f9478f8b5e 0x21fe3678b2e902b 0x2cca490c59516fd))) (q (q (w 0x191c55149378c42 0x291e1048bbc9453 0x1052545c6410931 0x3c041441589ee) (w 0xa0469540818102 0xa0635f88108107 0x2e8a408c4c9173d 0x10d420a4aa387ca)) (q (w 0x2be620285da882b 0x1a54583c00902c1 0x2cbe3b7861e963f 0x26aa599c193052d) (w 0x1b044cc4b678886 0x199c26e894e96f3 0x2dfe1fe8694929f 0x12125d1c4330771)))) (q (q (q (w 0xe445d3c44b022a 0x2ef62568532976f 0x1a825cbc643172d 0x64430b881f0bd2) (w 0x2fce0028299052a 0x14f4604c3910ad5 0xed42208b30982b 0x229c5e24b318902)) (q (w 0x320e0298570978b 0x7c41c985e1090a 0x10541e587690dca 0x6da642c0050c32) (w 0x454241404f809e 0x4541cb899a990f 0x266e00288d30902 0x330e3a1877f09f9))) (q (q (w 0x1532671c8811182 0x33ae30c836f0b86 0x33d632084530931 0x279e26489e708c1) (w 0x118434080311339 0x3ba4cec00508c6 0x341600286d50de6 0x4d2695c40d0771)) (q (w 0x12a409d4d5781ea 0x359608481309ac3 0x1af26b9c5c118fd 0x170457a4d878be6) (w 0x17044d28a9a9b13 0x5400f8020934b 0x14ca6c6c7b90036 0x1afc4cc4d6b9ad6))))) (q (q (q (q (w 0x364e27486929b23 0x365632085070931 0x8be11782370c1d 0x342a11bc61518cd) (w 0xc9c53d4c678936 0x183c106878e9b2f 0xb84340478f8c16 0x9341128d429b33)) (q (w 0x5bc0b6815b02ba 0x93602d8490844b 0x350e32f84f50d41 0x1c0a5b8cb710a61) (w 0x366e00284f509ee 0x23726cec5990769 0x10ec00a48dd84ea 0x1b045cb4d9f887a))) (q (q (w 0x1b5600286d4972f 0x1b62006c0050019 0x1459d46d9800a 0x1b9600286e49677) (w 0x1b8236dc0050db5 0x1439c46e1800a 0x1cee002873a8e73 0x1b7a39ac0050e69)) (q (w 0x1439846df800a 0x7ce00281f28e63 0x2d3a479c00511e5 0x143814b4f800a) (w 0xba600282e88e07 0x31a262cc00518b1 0x146124c69800a 0x207e002881e984b)))) (q (q (q (w 0x21ea002c0051a79 0xdbc2a64d3d81e6 0x1f5403e87b49b43 0x3cc07f887a9b47) (w 0x369e3a287789b4b 0x6da6d4c6e10e71 0x65a6d5c6e10e5a 0x16846874dad8e36)) (q (w 0x36c647482b09b5f 0x15040e0859f0af9 0xac40dd82049b67 0x36d6310862d0cd2) (w 0x36de39a8729036d 0x1a9a6c8c6371b21 0x12846154db989ee 0x36f62d18d0e9b77))) (q (q (w 0x2f5a6dfc6e50795 0xfec5bf4dc188aa 0x2dfe316868c87f7 0x370e114822702c1) (w 0x4ca0dec1870379 0x18941574dc5849a 0x1dd42664dc78c66 0xeac2484dc98e82)) (q (w 0xbc4714dcb90e2 0x182a6e6c293052a 0x373e2f386a1081a 0x166423282910aa5) (w 0x17b42b84dd186e2 0x143b58393036a 0x6d638183cb0eda 0x374e27b838d0901)))))) (q (q (q (q (q (w 0x207a495c6d91255 0xa6408b80270412 0xa4a6eac127025a 0xe942c04dd78322) (w 0x34126ecc6450386 0x6ec4e24ddb819e 0x18f415582af138b 0xaac4e288749bbb)) (q (w 0x10041fb853090eb 0x377e1b68dbe938b 0x20aa68fc6471a3d 0xd2c3278de18b42) (w 0x7042c24de38c72 0x379e136882a9bcb 0x37a62db85bd0d1d 0xf4c2ae81810abd))) (q (q (w 0x230a0c0c5bb0b6e 0x191c6d94deb8642 0x37be02d83a89bdb 0x16ec2dc86471655) (w 0x167c6c48bc49657 0x378c45d82551656 0xf741ec826d1b1a 0x13a434a4d8987a6)) (q (w 0xd242db8d89117e 0x15ea6c4c82b0696 0x16e46f1c57d00c2 0x2a042c24df18b76) (w 0x37ce2dd85b90392 0x4c26fac1d31055 0xea42c24df78202 0x4e403a882a9bf3)))) (q (q (q (w 0x37f66f488be9bf7 0x22c46ffc30d16c1 0xc9c4618d891c03 0xd241a58de89b13) (w 0xd246c488be8693 0x30b62f08c2c8693 0x4a26c4cde70f71 0x16e46544de781d6)) (q (w 0x38162e487029c07 0x32a2703c61b1811 0x1b247014e098d92 0x189c58b4e038692) (w 0x363412a8ae2962f 0xf4c1ee83d904da 0x380e4158e031186 0x22c2705c3910769))) (q (q (w 0x2826f0ce031bc2 0x15ec6f883a90da2 0x16ec1ec85b91bc2 0x28670188b10c72) (w 0x20ac036826d0f71 0x28445d859b0772 0x16ec323857a8143 0x37862dc8e031162)) (q (w 0xe2c05084391b11 0xf641ee8d3f1bc2 0x10e40504d8987a6 0xe2c415826d1b1a) (w 0x34fc6c48df50b0a 0x16e41e983d907ba 0x380c45886470b76 0x362646688be8143))))) (q (q (q (q (w 0x158c6f0c0450709 0x16ec2db83d3054a 0x16ec2db855c9c1b 0x80453c8de89c1f) (w 0x32ac2ae4e11917e 0x166c45d4cab8abe 0x157a709c0a11992 0xe2c2c18e15839a)) (q (w 0x383c1b58439076a 0x22c42dd85b70b72 0xf641368d8d1c06 0x22c21eec3d307ba) (w 0x7826c6ce030382 0x2fd402d800f0362 0x16e40fd8d8d0b06 0x380c45885bb07b2))) (q (q (w 0x20ac1448e1307ba 0x2fd607f813087bb 0xf7441581d30555 0x4143ab43dd8692) (w 0x2f46fb4d8d81ea 0xf641008173015e 0xd9205ec0a10692 0x2f42448aa51aae)) (q (w 0xf641d480a11016 0x2f41ee8842817b 0x241c2798d36817b 0xe9444d838b0692) (w 0xd2670188b1017a 0x2841ee8d651085 0xd2444680bd00b6 0x16146fa857a817b)))) (q (q (q (w 0x16e41ee8843162e 0x380c45880a10b76 0x13cc51940a1817a 0xd9205ec5b90b7a) (w 0xb7c6fe434981ae 0x138c29a43dd85aa 0x28ce1c589b2920f 0x2c5e2db85bd0d19)) (q (w 0x80445389250abd 0x34de2dd85b70406 0x359616f8d93117d 0x380e1a08dfd85aa) (w 0xea26b2cd651085 0x11346334e0f8942 0xed4446836b18cf 0x11346444e139366))) (q (q (w 0x25dc2494e1789c2 0xdc46fe897e9c33 0x210c44687d901d6 0x386413e849b0946) (w 0x21642db85bd1a3e 0x36cc45381c10142 0x37f641585b90c8e 0x9f41868e031085)) (q (w 0xea46f98e038556 0x191c0e085851bfa 0x16dc1ec85b90b7a 0x28442c82550b76) (w 0x1ab41ee4df39056 0x210c35288c30682 0x347c155827d061a 0x20ac050885904aa))))))) (q (q (q (q (q (q (w 0x120430a8df309e6 0x1846f9838b09e6 0x28a21eec3a51136 0x12340e08b2b1c06) (w 0x16f41ee83a90912 0x216412a85b707b2 0xf766f9882b0142 0x16ec2dc86471bc9)) (q (w 0xf74514c82b091b 0x37963098c0887bb 0x37f62f08df391d6 0x226c1ee88b10b1e) (w 0x386e57386491c07 0x362270ec2d5184d 0x16dc2de82d505be 0x386c32188c29b13))) (q (q (w 0x387e13982ac9c37 0xc342af818d0526 0x9542dd85b70682 0x602710c0a110b2) (w 0x216470d8e211b12 0x31443a04e218142 0x21cc2d684d10eea 0xfb41ee88b10a7a)) (q (w 0xa442328467088a 0x14f42c585510a9a 0x223416f83dd1162 0xdc405088591b12) (w 0x28442c8d89111a 0x30326c4ce21114e 0xeaa606c5b90b7a 0x2b9c1a04e21813e)))) (q (q (q (w 0x28442c82551b12 0x388e28786bc9b13 0x388a712c27d0559 0x386c0054e27861a) (w 0x153a6c4cd891086 0x153a70dc20f0426 0x24842e08375032a 0x16b439a871f05d2)) (q (w 0x170430685e51c36 0x146c5bc88bf05b2 0x28442c82550b72 0xf74458858b0a7a) (w 0x355c3ab49219186 0x19046964e1b80ea 0x572696c5b90b7a 0x1b145284e2982ce))) (q (q (w 0x38ae31b85b90b7a 0x229a716cd891176 0xf7445881810ffa 0x226c1c88e2d1186) (w 0x129c25083dd1162 0x30b2716cd891176 0x38b46874c2d8b12 0xa826c4cd891176)) (q (w 0xe445444e2d8202 0x38be07987569513 0x19f2718c71f0e69 0xd02719c65b098e) (w 0xa8416a86271c4e 0xe0c0228e0d1c4f 0x216412a85b90b7a 0x16ec2db85630142))))) (q (q (q (q (w 0x16f471382a49c1b 0x28442c82550b72 0x158c7068385021e 0xf4e2dd85b707a6) (w 0x143c706c6430d79 0x389e18685b90b7a 0xf4c42182df0682 0x9bc45f81d70b4a)) (q (w 0x8040fd86c50d82 0xf74050885904aa 0x13a434643d39b12 0x190c1998a7a9c6b) (w 0x16e41868ca89c6f 0xb7c4f688429953 0x32a412a834105aa 0x20ac0eb80a110b2))) (q (q (w 0x1a3a71cc3d31b12 0x16dc2de834105aa 0x28442c8ca904aa 0xf4e71c88bf07a6) (w 0x22fa71cc2730525 0x229c12a8c2d1b76 0x230c6c4882b0b46 0x18ec1ee88b107a6)) (q (w 0x14f42c38c089c77 0x20ac2f085a3114e 0x22c41e988c31b12 0x38ec44d4d8987ba) (w 0x189c14e4d899b12 0x16f413e8d649c77 0xb5405088590b6e 0x95457383410562)))) (q (q (q (w 0x380c32480a110b2 0xf4c4618d891176 0x7440e543d395ce 0x126c4a941d180b2) (w 0x74c70a4d65889a 0x2a2432180bc9b13 0x22c42c983d30366 0x16dc6c440bd87ba)) (q (w 0x1aca544c3d30b76 0x2f444d4d898c86 0x2a4445340bd9aca 0x164c1e981b31512) (w 0x230c548c3dd1162 0x1e5205ec82b017a 0x1841d547958e76 0x128c1c8889a9c07))) (q (q (w 0x2a46548882a9c2b 0x38f64538a891055 0xe4444d85071a99 0x6cc71e87c10716) (w 0x230c1ee88b107a6 0x248469b4e3d9522 0x74c1a082df1086 0x1b0418688bf04de)) (q (w 0x12b43208d2d181a 0x8041e9825503f6 0x2a4446180bd0c96 0x28605088591c7a) (w 0x380c1c88ad31135 0xf4c0d983d90f82 0x2a4446183dd1162 0x2f40c040a18142)))))) (q (q (q (q (q (w 0xf4c6fa80a1114e 0x2f669b882a8143 0x22ea490c5e50e05 0xf4c0e980a1162a) (w 0x27d64fa88429523 0x229c3628b191185 0xf744588a911512 0x28445d83d30366)) (q (w 0x18dc52840a19056 0x19fa1e9c5b90b7a 0xdc448e43dd8cb2 0x2c52544c0eb14a3) (w 0x1b2c58a4a918da2 0x34de5c288c295a7 0x37d666286e10e59 0x16e46f88e0f0af5))) (q (q (w 0x305271ec5bb07b2 0x38f44588e3f8bc2 0x230c250889b0b2e 0x2f605e8653199a) (w 0x2b4c45f82df1a6d 0x194a569ca9110b2 0x2b4c4538181094e 0x18f466680bd1086)) (q (w 0x6061808de8817b 0x1ff2569c18d0531 0xdc42a64d378722 0x302271ec53d0b82) (w 0x1942720c8cb0c32 0x16841ec8cd90a3e 0x16f42db868d017a 0xdc418389f48a3f)))) (q (q (q (w 0x2cf4252888d0fb2 0x147c4618e3f1136 0x16f46f4868d098a 0x168445885870b6e) (w 0x147e05e85a3114e 0x2d824fac0eb12fd 0x33660d98b3d95ce 0x230c2f08de994fe)) (q (w 0x161c28f88bf07a6 0x168445885a3114e 0xf4e41586cb017a 0x17841e98de9117d) (w 0x22c44538e2b1186 0x161c41585a10b46 0x40c09a40bd817a 0x17142e1870287a7))) (q (q (w 0x37a602f83aa8a3f 0x190c5124e2b82e6 0xd52512c5b90b7a 0x6342b14e43863e) (w 0x1544610854c9c8b 0x39260708dbe9c8f 0xdea725c2750525 0x25fa726c6e50ec2)) (q (w 0x14c2727c0eb06e2 0x138c728c5090936 0x395627a8dbe9ca7 0x395e1b884c717b1) (w 0xe4422484f50901 0x396e13b8b4e9cb3 0x14f43f2847f1989 0x397e1878bce9cbb))))) (q (q (q (q (w 0x398620582370901 0x16dc2de83071b25 0x3996264867c9cc7 0x12dc3a380eb05c9) (w 0x21cc2d687030dbe 0x1d1e25b870285cb 0x399e20685e70c1d 0x388a734ce631085)) (q (w 0x190c2dc85bd0666 0x196c258867c9c47 0x45408b86e49cd7 0x197416d867e9cdb) (w 0xed42a582929cdf 0x2d241c588a704e6 0x2cac0e0848d0b3e 0x184430785e11162))) (q (q (w 0xe2c2464e719056 0x2994739c4811162 0x39d6415865f0892 0x31a4073818f0531) (w 0x10dc43985ad0e06 0x398c4218e711cc2 0xc3c188830d0676 0x229a0c7c7d91cea)) (q (w 0x22c42e186471b66 0x84c2f085e70e06 0x16b42dc86110c1e 0x39a2738c82b10e6) (w 0x10dc3814e7785ba 0xd1c7388e611cee 0x21cc2d68e75031e 0x22c20c7c30f0622)))) (q (q (q (w 0x2cae2c3858f1656 0x20ac05e88bb031e 0x32a63608ca8831f 0x39ca0c7c18f1186) (w 0x20ac35383250bc2 0x39e671188c29cc3 0x2c5a0c7c18f1cc2 0x13143464b1789c2)) (q (w 0x223422180eb08c6 0x1b3c7088843162e 0x16f40c78e6190b2 0x63e45f87d90b6e) (w 0x36cc1c58e13114d 0x183c2f088b1091a 0x1e404680cb0866 0x1ee40a0809f0eae))) (q (q (w 0x16e40ba816f02e6 0x230c284882b0142 0x1ee63ec8649181a 0x1744246838b1c25) (w 0x39c42f083bf1162 0x22fc41586110c1e 0x384e2d6873b0f22 0x2bac3e583e70ba1)) (q (w 0x6cc0e088b10bc2 0x1cec3c88e1315ce 0x16b43dc83471cee 0xc3c18888bf1056) (w 0xc343248c0d1186 0x22ea3dcc0bd1176 0x2cae41580bd1656 0xc041a747b98f72)))))))) (q (q (q (q (q (q (q (w 0x1b3c738c0a1069f 0x22fc18687b910b2 0x39ee16a8d928f73 0x39f62db85bd0682) (w 0xa5426282d50d29 0x3ac1928a2108c6 0x2c5c4618843111a 0x21643678d2d1c22)) (q (w 0x63c44d87b91cfa 0x63e45f87d90b6e 0x184c08b8db70ad9 0x24662f08a651232) (w 0x120420a8ceb0e05 0x12346d9838b114e 0x39d448c88b10c8e 0x21cc2d685b9061e))) (q (q (w 0x39d659587d91056 0x39ca73ecca91186 0x16b45da83251232 0x39e43ec882b1656) (w 0x398412d82571cfa 0x22fc3ec85b70b7a 0x1345f98cac9233 0x49c09682990052)) (q (w 0x21cc2d680eb13ea 0x210c525888d0fb2 0xc3c39a85090566 0xce465488c30c92) (w 0x96c2d6830d067a 0x36844534bf384ae 0x180c45887031b66 0x184c32f85e10bce)))) (q (q (q (w 0x16e435286a7176a 0x96c41588730b5a 0x34b2654cb2b04ae 0x19146544cad8d82) (w 0x2fcc35385e11162 0x39c25f9ccad1186 0x1c0a654c6cf061a 0x179c1f48d2d8416)) (q (w 0x118c32f8661052a 0x1a9451086a708ca 0x3ac5ca8ca9064a 0x384458b8843111a) (w 0x230c5f988590d9e 0x63c48c889b195a 0x22fc3ec88730b5a 0xc444eb8e74831f))) (q (q (w 0x389c46149198cb2 0x39e248cc18f1232 0x63c48c8b9591a2 0x2fce0e082aa9233) (w 0x230c512c6c91449 0x20ac5f988b11852 0x2fce48c8859031e 0x23446f54da1861a)) (q (w 0x246442c818f17e6 0x70457349199b42 0x19644158a651162 0x19241868c0d1186) (w 0x24660c789191136 0x63e48c8b95031d 0x246645389250ac5 0x2e56307820d0c15))))) (q (q (q (q (w 0x13425f9c0eb1cd1 0x13dc3bcc7450ef2 0x30360c788730b5a 0x16e42de86c11b11) (w 0x23dc1f48c0c9b13 0x13d43ec8bf3123a 0x13cc45f8d891186 0xf943074c0d831e)) (q (w 0x21cc2d6833d1b92 0xf941f6860a9b43 0x36841a3825b1b36 0x16b434f8311061e) (w 0x63c27a84f710e6 0x37ae1c986da9b43 0x9dc08f80e7090a 0x84414982990c3a))) (q (q (w 0xf9c421876d0e06 0xcf4307860d1cc6 0xb543ec88730b5a 0x16f427085b70d26) (w 0x384658b86cf10b2 0x38436d81171805 0x21cc2d68dd501ce 0x13842db869305aa)) (q (w 0x96c39a8e690b7a 0xc441878e11068e 0x13dc3ec85ad0d3e 0x13cc6c488c309ea) (w 0x16dc34982d5031e 0x1b3c42c85bd09c2 0x4f41614c03962e 0x1c2c09ec66104ea)))) (q (q (q (w 0x21cc2d687450e06 0x10dc1c983b88e17 0x1c2409e87349c23 0x3843858e110db6) (w 0x21cc2d680e7024a 0xb540c784f509ee 0x16f427085b70d26 0x4f63ec8e631086)) (q (w 0x229c384c36f0769 0x191c2468db30716 0x1a8c38588b10c0a 0xa5430b827711d6) (w 0x95c7318843027a 0x300c1a1834104b6 0x1a4c36782d510b2 0x303444684e1162e))) (q (q (w 0x362446184f709ea 0x20ac2db85b90b7a 0x4f645f818f09e6 0x1ee419e8ca910b1) (w 0xcfc4fa470b917e 0xf941f683e90c22 0x96c12b8738962f 0x1d042f38e67179e)) (q (w 0x2c5c26887750ee6 0x63c25b88730b5a 0x1f64731884317e6 0xf8c3814b17917e) (w 0xb5c2f485e71c26 0xa543518e77067e 0x118c233861d0c2a 0x16b47318843162e)))))) (q (q (q (q (q (w 0x2fcc0c784b710e6 0x22fc65688c30e16 0x1b3c721470b8fb2 0x22fc050870b10b2) (w 0xa64019881e8e17 0xce412d884312fe 0xc343dc83110566 0x32b446188730b5a)) (q (w 0x19243ec88bf17e6 0x1ee473d83428f73 0x4b402685b70b7a 0x1f6445f8bf3024e) (w 0x216436781808f73 0x4f444d870b0f72 0x11345eb4181917e 0x604446870b8936))) (q (q (w 0x63c279813d1136 0x60612b8702827b 0x2f445d859b0279 0xe6c24688b0827b) (w 0x3a452b86e50716 0x1f64439811f01c6 0x13145de448d9056 0x279c1e5848d11ee)) (q (w 0x1b4c32c84f709ea 0x16b419b8e231186 0x19cc0c784f310e6 0x110c22d80bd027a) (w 0xbe436b448d9136 0x28424687b990b2 0x17041b58918962f 0x8042588e6b17b2)))) (q (q (q (w 0x20ac2dd85b70406 0x154a2dbc13d031e 0xf2c22f8723032a 0x196427b89d70cfa) (w 0x3a40c788730b5a 0x39e409e85c10fb2 0x48c45388110b6e 0x4f4421882b01be)) (q (w 0x16ee42180a10f72 0x1db471184f71185 0x45408b80290db6 0x23dc093812d0992) (w 0x16dc58b85bb123a 0x226c0c788730b5a 0x16de421813d0fb2 0xb54453818d1349))) (q (q (w 0x9f44ad81230542 0x18422ddc13d1056 0x43c2dd47b987ca 0x246636483548b77) (w 0x28427a88c3064e 0x16ec446491d831e 0x37222dbc5b71086 0x16ee4c7867f0b8e)) (q (w 0x2c5e32c84f709ea 0x16b42468e231186 0xb7c44d818f10e6 0x65a246c5b7027a) (w 0x2a6c33f80330b92 0xd3416a8bf38532 0x13dc1e58723063e 0x28443985ad0cb2))))) (q (q (q (q (w 0x3ac4fa813d031e 0x19fc4c785c71b92 0x13dc18f834d05aa 0x247451288c30cb2) (w 0x28443985ad123b 0x4f43ec889b031e 0x123624688590b6e 0x171c33e83e50c15)) (q (w 0x4f46d0898e944b 0x300c70688c29807 0x95c6ea830d01d6 0x16f416f83470686) (w 0x13cc43985ad0b72 0x4f43ec889b031e 0x2162246c48d0b6e 0x21cc2d6848d123a))) (q (q (w 0x1f6444d818f0142 0x230a246c5b7027a 0x388c68f82b31c02 0x4f4415827d0c92) (w 0x10441da45b7891a 0x2ea420e45bd881a 0x36cc30d81971162 0xdcc14a82990c92)) (q (w 0x126c44680eb13ea 0x12c445385c70a66 0x263c54d867f098a 0xcdc16f89d70da6) (w 0x1f6443985ad0b72 0x19cc0c784f31056 0x1a5c2db8843091a 0x16b605e813d0cb2)))) (q (q (q (w 0xc341a682d51a51 0xb92461c6490142 0x204454d82e305b6 0x179c4588db3114e) (w 0x230c3518b610bd2 0x20ac3ec85b901d6 0x19642db8843031e 0x19242d68859027a)) (q (w 0xb54693413d891a 0x16b60c688d685cb 0x22340c784f30e15 0x4f673c848d027a) (w 0x63e188830f0e71 0x2f445d859b0279 0x123654a88ea827b 0x12022dbce63117d))) (q (q (w 0x15bc2b886190d3e 0x191c0d988b10722 0x16e618682b30556 0x8040e580591bed) (w 0x48c45347d9827a 0x6cc0df87c11b1a 0x1f0609e80bd1176 0x223466287e514ad)) (q (w 0x13143fc89010e5e 0x24944c7867f0a7a 0x1f044bb8e2d1c3a 0x20ac68f88b10722) (w 0x9f443982030402 0x16e446884f70cb2 0x2f445d85b7027a 0x2a9470d87d8817b))))))) (q (q (q (q (q (q (w 0xac42848d810272 0x2f444d84a30c92 0x2f609e880b04fa 0x23aa100c44313cd) (w 0x15c430981b315ce 0x178470a82039812 0x28a445845b7827a 0x11dc1ec83a90b6e)) (q (w 0x2a94717813487b3 0x76a1ecc13d07b2 0x37c42cf80750362 0x22c441586470392) (w 0x4f405081fb0b6e 0xf646fd800f017a 0x198447540a1827a 0x1d5c06d8916817b))) (q (q (w 0x4e45528135189a 0x226c09e86490946 0x104c1e540a18142 0x1b3c2748ca4827b) (w 0xf660d9857083f7 0x28473c45b78556 0x1b0427488048143 0x28659580a08b73)) (q (w 0x29943abc6130ad9 0x1ec5fa47c18bc2 0x8d411d856c8fb3 0x20ae01d83849017) (w 0x77a421c2130c21 0x3b436d48598362 0x105c206860e90e7 0x226e0ba8a12911b)))) (q (q (q (w 0xb4a453c0551bb5 0x7c0a0866f0652 0x29c3c38a07040a 0x1f8c13e809f014a) (w 0x143c5cb48b18142 0x22fe20884849177 0x1212461c6c1167d 0x235e73686e50736)) (q (w 0x5cc02e82490395 0x12f2480c97b0666 0x12d430f42c18582 0x24062878900923b) (w 0x1342514c4131229 0x120473684b70efa 0x11941f4835b090a 0x1342573c44308c6))) (q (q (w 0x17043bc43c38786 0x178457583971a86 0x131c5c74b2b8ffa 0x30725cbc76d0e6a) (w 0x2e5c4174bf5898e 0x2cda0f6c1e903da 0x5825cbc30709d2 0x1e1c046801509ce)) (q (w 0x5bc0538141028a 0x2cc28787a502e6 0x63c0e482391062 0xb8415a87390116) (w 0xd1c18682d5056e 0x2843238829068a 0x2ce72b83ca8117 0x20742218481071a))))) (q (q (q (q (w 0x207405942399052 0x8e423f8d2b1052 0x39b45cb882f1022 0x207406f85430242) (w 0x2ca11cca5101d2 0x20bc40883930dca 0x234c2428411172e 0x37c2a184430472)) (q (w 0x20a440e80e301d2 0xb0413d40b394a2 0x22ec42f42398c2e 0x204615e827a8583) (w 0x21744b8c64712e1 0x139c5b44b97916a 0x10443a04c0389b2 0x12dc2688ae70eea))) (q (q (w 0x110c231846507d2 0xbec3678b4095cf 0x30362748bbc9683 0x197433f4c4d8d9e) (w 0x32b612a83529953 0xe44268876f1239 0x39b4370877d04f6 0x34a608b811507d2)) (q (w 0x24c10288b10d39 0x5740b081a70286 0xdcc694469d8546 0x22c640e82890886) (w 0x104c11d89d70e05 0x1964263891511a2 0x20740598bb51162 0x118c23283e91052)))) (q (q (q (w 0x22c646984430902 0x31845038c950f0d 0x5bc0e481c70282 0xccc4bd850f1202) (w 0x20943f188b11062 0x22c6050827d0166 0x10f40a281411885 0x24043d2816f0392)) (q (w 0x2dc4036833312f6 0x13dc25683b91062 0x39b41e58409081a 0x47423b845b0c96) (w 0x11941f48829103a 0x12dc279844308c6 0x28413e88b108fe 0x9f43f1869c9163))) (q (q (w 0xdcc458469d8142 0x4a2458c44308ca 0x22c45b8c485075e 0x5aa458c44308ca) (w 0x8fc02e82050286 0x1b5c1558c7b18c2 0xbe43f1895b063e 0x2dc42324c438142)) (q (w 0x310c40d4b718886 0x22c605988251162 0x197c41788bb1061 0xf2c11c861f0cb6) (w 0xe441b6838d0ede 0x1b84414828908be 0x8e62218481103a 0x20c435288110c3d)))))) (q (q (q (q (q (w 0x14c41e5850f096a 0x12b43b7843307ca 0x13141c8838d0776 0x192c240823908c2) (w 0xa24221847708b6 0x8e640e86e11052 0x6ac0d3869d0131 0x13a418382a302c2)) (q (w 0xfac27e89c9105e 0x9f41de83bf07c2 0x95c045469d89e6 0x20c45c7899d1202) (w 0x13a425c84f5105e 0x10cc20685310796 0x117c34e83b9095a 0x110c23b845b0c96))) (q (q (w 0x1b8406f88251052 0x1b54375827d0f0a 0x11fc1db84f3103a 0x310c736881b0472) (w 0x47408b811f0242 0x3a40598825103a 0x7b2045c8b101c6 0x187c418827b1176)) (q (w 0x7c41e584b909ea 0xe4c37086e50db6 0x20a440e84430722 0xdb440d82890822) (w 0x7b6221848511a6 0x7b211cc25d0c21 0x22c407180e90166 0xe4c37241ed8116)))) (q (q (q (w 0x20a440e869d8796 0x204625884850822 0x2a400d843b0861 0x182c3c382050bbe) (w 0x5140a081430132 0x6ac0d3815d02c2 0xfb44178307054a 0x20441f084c907ca)) (q (w 0x1f8c0f68461098a 0x3a406f80b3104a 0x234c27988b101c6 0x110c04584850716) (w 0x6ac3c3408b8142 0x22c39988b08167 0x7b633d82988117 0xac43238643116d))) (q (q (w 0x211c45d88488e67 0xb9c0f9874a9023 0x22c61c683ca8e97 0x2406420835d098e) (w 0x234415b823b0625 0x9ea621c98f122a 0x8041e5427b8dc2 0x325627a84f70cb2)) (q (w 0x22c61ae8e6d1161 0x34a616e81910531 0x1a9435384b50279 0x9cc520413d831e) (w 0x290645d890f105e 0x1e8a695c6e10279 0x1a941038827061a 0x1b8425a813d0722))))) (q (q (q (q (w 0x20a440e8e6d1162 0x28408b811507d2 0xa6419d8a20827b 0x4b409e8033142e) (w 0x206c5208831075e 0x2064075846308ca 0x22c46984430902 0x35ac0c1843e827b)) (q (w 0xc0405886cf0a72 0x1c440bc882f095a 0x116c45886d9098e 0x20a440e811d08ee) (w 0x45c08a83e9098a 0x278415a40b1866e 0x1a441a9862112a2 0x2c24f0c0a10d9e))) (q (q (w 0x4f41d7812d06e6 0x118c23288d30902 0x22c221881901d6 0xb7c26840b18c96) (w 0x39b43ba80330532 0x20c427b83cb0e82 0x207440d8b711482 0x118c23283e91052)) (q (w 0x3ac05884b70886 0xad209ec08b1032 0x504323878700ba 0x9cc30d8cc5104e) (w 0x39b40118033142e 0x290608b881d0e5e 0x13dc41886c91779 0x5bc0b98a410796)))) (q (q (q (w 0x4f45b8847f063e 0x116c05884f3096e 0x1314414881d08ee 0x3ac231846507d2) (w 0x47404584431032 0x1d54189408b8c96 0x32ba058c23b0796 0xc0c59b413d8d82)) (q (w 0x2906391876e8eab 0x259259bc5011a7d 0xb646544caf8202 0xdcc1c68dbe9b13) (w 0xbec36783569b1b 0x34ae3728d2a9b43 0x2ba63e08ae912ad 0x8126eac1c90b01))) (q (q (w 0xac418b831d030e 0x187a6f8c0a1055e 0x182a6fdc5b50b66 0xf2a700c40b0826) (w 0x1a9c35284130cbe 0x197c20987789c1b 0x2782708c6a50d4e 0x17a435349e19762)) (q (w 0x384e04f80629763 0x385633082b70d49 0x1d0270dc8bb1159 0xfa42688775071a) (w 0xe443b481f09c3b 0x19e4711c61f071a 0xad2713c3e91c3a 0x1fac4b54e2d8c86)))))))))) (q (q (q (q (q (w 0x1db2717c0a10642 0x38b2721c4c9098e 0x2b3c4294e2f9c5e 0x392a730c0a10ffe) (w 0xef41e14e4b85b6 0x339e3648ce68787 0x11842408031114d 0x229e0bd844311a6)) (q (w 0x1a4c14b86291c89 0x309408c82d504ee 0x39161b584c502f6 0x3914731c04d0771) (w 0xe4c6c64e4588fe 0xfb43dc4d8d86da 0xfc69747b98ef2 0x223425887b8807f))) (q (q (w 0x190c1908b6e8f73 0x6240c382ac96df 0x398673088ac9a5f 0x399e36086cf10bd) (w 0x13426bacd750529 0x1ada734cbaf0962 0x1212738c6430642 0xf2c38084110232)) (q (w 0x5ec2218005001a 0x3152006c0e501da 0x17cc5bc470180ba 0x28418d4c558c7e) (w 0x81605082048637 0xc624c2c0a11309 0x2843d143198142 0x26f605089bc8f47)))) (q (q (q (w 0x26d24ecc0a113b1 0x28450349b58142 0x267e050899e940f 0x293a502c0a11409) (w 0x2845164a4f8142 0x2576050895c945b 0x2bfa4b5c0a112d5 0x2845824aff8142)) (q (w 0x268605089a0960b 0x5257bc0a115ed 0x2844a840158142 0x2d0e0508b4292a3) (w 0x7a00dc0a10035 0x2845f2401f8142 0x2ff60508bfc97cb 0x318a556c0a11559))) (q (q (w 0x28443f4c638142 0x2b3e0508ace90ff 0x351262bc0a118ad 0x2846174d458142) (w 0x24be050892e985f 0x367a5edc0a117b5 0x2841124d9f8142 0x37760508ddc844b)) (q (w 0x21d20dec0a10379 0x2846da48758142 0x34160bd8d048143 0x36d60bd80cf1255) (w 0x1be455f80cf01dd 0x39ce018817b0796 0x1f24098806515f5 0x2926524813095f7))))) (q (q (q (w 0x318a73ac2550699 0x543d64e778d92 0xabc38081729cf3 0x1c0613e831f0556) (w 0x2e3c6cc82010e05 0x19d633a8b529cf7 0x1a4c2028dc30bb5 0x22ec3ef4b5382c2)) (q (w 0x39fe0c3897a9cfb 0x2d4e183866516a5 0x5400f801b0f35 0x3a0e04587c49d03) (w 0x1a0a742c3331691 0x61c55c4e878522 0x20cc33187c89d13 0x212433187de9d17))) (q (w 0x18b47448a4e9d1b 0xd541a886b704c2 0x3a3e32183210d92 0x2dea748c0df11ed) (w 0xbdc18d4b7b881a 0x749c35506ae 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(3,14563614787),(4,15906668685),(5,16510263462),(6,17614197995917986568899581444951810054),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(26,936845489248256133),(31,98967322140813),(39,161631296610313),(64,92369178460297),(65,1031423831812808851),(69,6198651001501764984857),(80,1139548705978130594),(88,2251609936497372893390938487382074),(89,8449424029661579591814),(94,69825901084731),(110,14429888659),(145,125906229469332),(158,17114833077),(163,1126021967399051411),(189,548888),(190,16846340286),(191,1071984270167023791),(192,2150158270771006118245676664365100),(193,1153060607324954812),(199,14905541226988472623148),(202,1315079681447600132),(203,1315106069726666756),(210,12148121733),(214,810742502202318980),(215,8412530547011919970436),(216,1026919682631049348),(218,778587062877608577486785420080947178257873043168740868117),(219,161631296610310),(220,161635054706694),(222,1040433780048076967),(226,12752117895),(229,1035923583082487942),(232,1035925232752582793),(246,4612176961917619044372),(248,222108194734179),(249,1806001728584532012),(253,16980476097),(256,563017029469773901),(257,4685968447862754435142),(258,102266259734690),(274,999920074428203156),(279,57179973738535),(281,31435871794158843363450912),(283,69825297277007),(284,486445939729899537),(291,16510263471),(294,999917878961578119),(317,19949416080169151068422148),(320,1148557009912176828),(341,1556646),(345,16510337205),(351,1432179870104141851),(352,139101106847808),(355,9298023808193998979227),(359,1108009767241474203),(360,68727664451629),(370,103915861745684),(372,37480611392548597437677612),(373,1031430430090764457),(389,1148553160883421371),(394,1801509124409081902),(396,106115691282594),(397,1148524020670759074),(402,69825297276990),(406,1148555356550946997),(420,7342533809698187034756),(423,1153060605781328048),(428,80273342496835),(432,213861857525859),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(445,11953940565911115702276),(450,116561924366468),(451,125358017388676),(452,125358554259588),(462,12027736550504854511622),(467,126458200178887),(468,117661570228358),(469,126457663250566),(481,191323345494095),(485,15053020595190753755202),(487,923326993851793540),(489,14497259673),(490,932334193106534532),(492,752161617890566214),(493,986377388634980484),(494,69827377856572),(495,119860593524899),(503,1207024626471903236),(509,1153060606586691772),(522,8523538511),(525,846776247359185044),(526,10810269458237556883522),(555,17114341518),(556,981902380739747986),(582,4685968447862754295870),(584,122060287959238),(587,3285287),(594,140754200223897),(603,52232909922324),(609,1126021967331868826),(655,269902968825080357342314709038),(671,16913375373),(675,4501496501875354517541),(703,71939646596776409890603142),(705,1071984270166769830),(726,90718098726997),(731,855744409320087622),(732,17114833112),(733,2576175541549732102269993134604348),(734,57180980633668),(744,13429788191944442740780),(749,130307430383788),(750,138554371571884),(759,13503584176538181550126),(764,139654017630414),(765,139654017630382),(766,131407076245678),(767,139654017433774),(808,140204713124056),(817,414377900465627161),(824,1144052860663316666),(826,37782953708079925550424114),(846,2150158273491163044394182490865668),(852,1157563659545428159),(860,1153061708313116862),(861,1135032458745126981),(874,1751936540138848260),(875,12953551024),(876,1769950938648330244),(877,1787965337157812228),(878,414377898519330836),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,117110136324243),(886,3219725),(887,3318029),(890,3252501),(891,3318037),(892,3350805),(893,3186967),(895,3252503),(896,122058744176808),(897,262470492037476332793191841836),(898,3350807),(899,3219739),(900,468429891953074246),(901,14899929301),(902,3318043),(907,3318049),(908,3350817),(910,3219749),(911,3252517),(913,3350821),(914,3186983),(916,3252519),(917,141303955292224),(919,3350823),(920,1769972931565568044),(921,97867675975782),(922,1783483730447679532),(923,981901280825409620),(924,1819512527466643500),(925,1842030525603495980),(926,3285297),(927,1769946542883889170),(928,14352044320389790793794),(929,14499618272979467206722),(930,14794766178158820032578),(931,17614197983535865760865219207527497748),(932,3219773),(933,37480611406061045989883948),(934,3350845),(938,8412706189046990569620),(939,554003234286264358),(941,3219781),(942,3252549),(943,3318085),(946,3318087),(948,14942340130748496445506),(949,218259904036963),(950,14610298737421724516418),(951,224307217989731),(952,5704802357),(953,3318109),(956,37480611536681379444654146),(957,137451705696443),(961,80273342496875),(963,92368775725188),(964,1026900988382969956),(965,954843394345042004),(966,864771401797632064),(967,2515291169097210980392989583048770),(969,1134987379439861884),(970,1652879341253935148),(971,1143994578694602878),(972,963850593599782998),(973,1035908187637710950),(974,684627416702812184),(976,139102651064468),(977,15503704236),(982,810728206269186100),(988,37480611586223725131350064),(992,572014334193680422),(997,544996034964398118),(998,54429382639636),(1004,11342651525),(1008,118761685950612),(1010,544992186538844167),(1012,9445872495206566863053),(1014,9224493560170953719986),(1015,1031448572636463213),(1017,69219341984054532276715580),(1018,118209446748295),(1020,15053034108739421585474),(1022,69825901404230),(1024,68726255263761),(1026,140754602918104),(1027,544994935452770340),(1029,468430992672546863),(1030,68726255427661),(1032,98964503232564),(1034,77380661434351023514378446),(1039,2150098844208105591415719610859524),(1045,116561924366473),(1051,1117012568181407864),(1057,468418345805676589),(1062,1044962122311188646),(1068,4706083583113257583045430704406660),(1073,1044962122311188649),(1075,9445872513899875238061),(1077,9445872513899271258316),(1079,9445872501803837989012),(1080,8523395679932774629508),(1081,119989023840511190087385094),(1082,1148522370128224418),(1083,959359089875525766),(1085,1116972980930379896),(1087,139101174251665),(1089,1035926876180766772),(1094,57180980633648),(1101,35738288857105),(1107,28413151353713248478363669),(1112,262470492369517728866528059396),(1117,2089213),(1119,427889798859579414),(1121,1148557009710989502),(1125,56631157776466),(1126,1139548160517644476),(1127,103366241099909),(1128,69827377741886),(1129,51682885672982),(1130,563009333223923780),(1131,1012666085185398941849200246788),(1132,7674777876003038544008),(1133,108313439240333),(1134,382838957635182617),(1135,1040449722765156487),(1136,9408812373322977894598),(1137,30225580658762184805892100),(1138,7121298999746523095177),(1139,631423777164660390964994629766),(1140,1071984270166614182),(1141,69827176489022),(1142,1153061708313116883),(1143,122609238179892),(1144,51682885394454),(1145,14647138180723541983236),(1146,1153061709319864540),(1147,50583374045204),(1148,1148539965267435730),(1149,103366240919692),(1150,495453140528439366),(1151,140204712829121),(1152,8275668814486387619084215821852724),(1153,12950091770787864870978),(1154,1153061709319733436),(1155,140752388268240),(1156,544996034964226096),(1157,54432134520902),(1158,2089126),(1159,2089138),(1160,1049444274347475008),(1161,14429962418),(1162,69827377872990),(1163,135254360342681),(1164,140200686108848),(1165,572017632124526662),(1166,441403896880578610),(1167,69827377872958),(1168,2251609940426824538008949281472556),(1169,2089141),(1170,6863004042621361627236),(1171,139654017433777),(1172,140204712886460),(1173,2435078316766309433348),(1174,135802303979668),(1175,869296994543542434),(1176,9335178522163913654413),(1177,136905774579798),(1178,17181909207),(1179,9261305965378909757502),(1180,17181909208),(1181,12617949331),(1182,117110606307475),(1183,16510238783),(1184,990910679707459732),(1185,17114316978),(1186,12752068743),(1187,12953395335),(1188,14429864102),(1189,891805644482478215),(1190,468429891147554852),(1191,140754468692149),(1192,77380587498732848208527522),(1193,140202229817554),(1194,84122639433780),(1195,69825901346878),(1196,1139529467276443796),(1197,12617949332),(1198,105015844151461),(1199,1026904286045216792),(1200,14094074003),(1201,1745043),(1202,16980025492),(1203,16980287669),(1204,12752117929),(1205,140200551743650),(1206,990909029164671124),(1207,66498779274588898083504276),(1208,15503728821),(1209,1108004270018969779),(1210,127554691555464),(1211,1728678),(1212,9335052421375286984858),(1213,17114218662),(1214,16510140467),(1215,382843355748802580),(1216,17114800344),(1217,139105000169653),(1218,1153040265822920901),(1219,1761443),(1220,140754468479152),(1221,563005484933062709),(1222,118757524668425),(1223,69827377725500),(1224,864775251094978624),(1225,572025878327337013),(1226,118758598451333),(1227,108308875313222),(1228,9445881522749001547998),(1229,1182079707477549035912689670677829907248103428),(1230,1393962650317358500624415881583126218140696582),(1231,9298203974172413624516),(1232,1139514621721690274),(1233,563017030878896181),(1234,563007134804443172),(1235,103912238432364),(1236,12148048020),(1237,55531511914578),(1238,16980336855),(1239,1126021967399051474),(1240,9335097462319832735908),(1241,55531042111558),(1242,139100905914530),(1243,626464158473250091408106291333),(1244,486445941139333188),(1245,3984965149814021595204),(1246,135252078248084),(1247,1126026915603955899),(1248,1108009767845683387),(1249,16980025491),(1250,130307027828941),(1251,16980025477),(1252,69827377856604),(1253,9335160511064878760114),(1254,140754200363239),(1255,563017029805154357),(1256,1026926273861558336),(1257,1148555905367113890),(1258,562985691106377760),(1259,68727664549933),(1260,140750441808034),(1261,140750441922747),(1262,68727664844892),(1263,69827377799260),(1264,77380587498735597860126882),(1265,14899724475),(1266,1026919676791791668),(1267,563017029335531597),(1268,97311141642272),(1269,1035926878865449012),(1270,12617949348),(1271,8412526014272146997300),(1272,105011884277870),(1273,120958897053836),(1274,382843355748802585),(1275,7674714822309720457352),(1276,1031427681311695017),(1277,125906699329709),(1278,67623992074260),(1279,4612100396326712680473),(1280,58035080926042198874169369),(1281,4612172464368527114300),(1282,869298644079460514),(1283,103915996954786),(1284,864795044452089920),(1285,68725651431484),(1286,140202498285778),(1287,8560320698774472466596),(1288,756695457309204614),(1289,35738288914449),(1290,99517749108884),(1291,382835108740366361),(1292,1126004373065261234),(1293,92368640614409),(1294,9335097462319832473764),(1295,108307600261140),(1296,69825297104947),(1297,106115624206397),(1298,563017031013433421),(1299,414379000178581529),(1300,572025878461669447),(1301,127006479278144),(1302,13691838654),(1303,9445881522749001547966),(1304,8560320698775009263749),(1305,109408185655376),(1306,238708374114467845),(1307,120958896734355),(1308,562985691106246673),(1309,35738154696721),(1310,936845491127328910),(1311,563000534983155732),(1312,161085299392611),(1313,16510337075),(1314,936832844864536709),(1315,563007134804353069),(1316,689132113828118598),(1317,135254830145749),(1318,14899372174),(1319,106115557081250),(1320,55531176370196),(1321,120960776331472),(1322,1044961022799618212),(1323,47834460635158),(1324,990910679572709445),(1325,990910679707410631),(1326,4058752127208035762198),(1327,1153060604975915181),(1328,57179302404104),(1329,936844941103079560),(1330,69827176489054),(1331,140754200477909),(1332,136905708183745),(1333,990895283725566097),(1334,9445809432165856116880),(1335,16711868609),(1336,9076770979996205965510),(1337,1108005919353659590),(1338,118761685827731),(1339,140204511518913),(1340,869298644079460476),(1341,1153061709118619838),(1342,8412580035474758303764),(1343,495453140528439334),(1344,135253286338695),(1345,56826191909834379527757892),(1346,139654017376430),(1347,990895283725705364),(1348,454911396824915993),(1349,1148539965200285894),(1350,752161617890566242),(1351,118758464233607),(1352,16712007873),(1353,959366238378991749),(1354,554003234286264390),(1355,8412525993378942713876),(1356,140752186966231),(1357,68727664844860),(1358,9076870067985174544455),(1359,9076838540034976899143),(1360,563007134804508708),(1361,563007134804615245),(1362,14496768133),(1363,136904701681880),(1364,103366241058969),(1365,1153056757490532527),(1366,140750441693329),(1367,1071953480082833553),(1368,138001327235220),(1369,1108012514678292655),(1370,56631157776406),(1371,139105000169660),(1372,140200686010534),(1373,103366240018453),(1374,120958897053844),(1375,56630687973398),(1376,9076843046387410083975),(1377,9445872482560035274900),(1378,8560320698771720708229),(1379,124807187701924),(1380,57179168186376),(1381,124806717800596),(1382,8781690634858913120422),(1383,17114341538),(1384,1153051811500458189),(1385,90713736257556),(1386,8449626707038779580580),(1387,135251876716679),(1388,15503605895),(1389,495453140528324646),(1390,122058542801041),(1391,1031423832416747653),(1392,135255970693295),(1393,69825900970001),(1394,15503704245),(1395,2515281262856333965346260023148548),(1396,69825968529502),(1397,572016533284118576),(1398,9408965512753543889007),(1399,135251876954175),(1400,1818799),(1401,17181450415),(1402,66527701630993),(1403,140199880655010),(1404,130307430121613),(1405,475413709178298452767253463064),(1406,572014334193623078),(1407,1153027619291496610),(1408,56630687997974),(1409,83572548050968),(1410,1139516821281816738),(1411,1067478470777864340),(1412,7969952822021810364549),(1413,1581222),(1414,8560320698772593418404),(1415,1130533264211607716),(1416,68916557090809215412502669),(1417,16711663797),(1418,17181909224),(1419,314474552821487180411505754172),(1420,69825901404198),(1421,864775251094970432),(1422,1144039658134085701),(1423,9445872501804106219668),(1424,99517144924293),(1425,1144039658134380649),(1426,1026937271394050132),(1427,1135032458745421929),(1428,950352440980553860),(1429,21103644626026188297288234859384815664),(1430,140750441808047),(1431,15053092659383337893938),(1432,544757998046166471821327204422),(1433,454892702778163205),(1434,103366241173637),(1435,9408843893572164059160),(1436,4612172464368527310884),(1437,262468981064678267941168398340),(1438,91267988955239),(1439,9445881522749001416894),(1440,9335079442971306139816),(1441,869296994543485073),(1442,123314455468337336381194306),(1443,7822234720708013883476),(1444,127006345150630),(1445,7181500464),(1446,124804368728071),(1447,3173137230899041058820),(1448,50583642480660),(1449,9408979013656687059092),(1450,9445881522747390746814),(1451,4501460462632102674469),(1452,77380587633862830215102636),(1453,131398619496496),(1454,122058542555271),(1455,74356907868128913900126270),(1456,69827377815614),(1457,8117540287063797440645),(1458,69825968529475),(1459,55531511930965),(1460,981897982156210240),(1461,936845489248206981),(1462,1144034165945630846),(1463,140204712902849),(1464,391859898503315476),(1465,130299510718544),(1466,792728651904909447),(1467,7181500496),(1468,1148557009711120606),(1469,59380608000079),(1470,572016533284118608),(1471,1153060608667254963),(1472,138553766772803),(1473,16912310332),(1474,69827377799228),(1475,9298185950421410545724),(1476,8412706206641659805877),(1477,8389484636),(1478,118761685901510),(1479,68725651284027),(1480,69827176046639),(1481,6174711875),(1482,60480119504941),(1483,1135006620222013504),(1484,58830852235300),(1485,9408911461862038323398),(1486,563000535318634528),(1487,4612154448320146350157),(1488,4612172464368527310916),(1489,114905944997896),(1490,468430992672219143),(1491,47833453633555),(1492,468430992672809039),(1493,486445941273698372),(1494,139101174407332),(1495,468429892825489444),(1496,69825297104943),(1497,8523702366),(1498,69825297129531),(1499,56630687506451),(1500,990910129817288852),(1501,633901773896045792791588741188),(1502,77380403040316905037136024),(1503,572025876515348512),(1504,108312969494662),(1505,68916630846242718391238756),(1506,1026940575633997924),(1507,76170185763930494244798588),(1508,990909030104334517),(1509,105011884277854),(1510,58830852235332),(1511,69826370846779),(1512,131404458352762),(1513,981902380337037398),(1514,9408947493957323702462),(1515,122060287959250),(1516,50583642480708),(1517,9335115471767049961634),(1518,14295728309),(1519,14295769269),(1520,8412688192243149996164),(1521,108308875231240),(1522,1026940575633998021),(1523,1121517267924459668),(1524,12617949347),(1525,1108007568553951303),(1526,74357498236003469619675302),(1527,12953493667),(1528,77380661420849021262217422),(1529,88256197067363448858779668),(1530,68725584339004),(1531,990904630581035153),(1532,936845491261546636),(1533,15503605935),(1534,959366238379032738),(1535,139654017458350),(1536,1842000837849948164),(1537,121509860868160),(1538,959370086871089316),(1539,563007134804754509),(1540,495453140528414807),(1541,1787957642321502212),(1542,77380587624852331955912856),(1543,130307430326404),(1544,1130524467044843668),(1545,807168341448901064183173906457),(1546,495453140528439383),(1547,8560081976655523119113),(1548,468430992672694351),(1549,7084310912915574169664),(1550,68725651497020),(1551,1148538315999994054),(1552,1315111018065862660),(1553,131407277514886),(1554,1886474563802689492889026456379398),(1555,103366241173657),(1556,69827377815646),(1557,139104933036248),(1558,572025879065829424),(1559,9445881522748464136354),(1560,16980582553),(1561,1139529467276329108),(1562,633901772789642016569708314768),(1563,126455112196167),(1564,563007134804508732),(1565,468429892288561160),(1566,9076834030941080535177),(1567,1044961020786016365),(1568,17114800281),(1569,11732701256757736603712),(1570,4612154448318535573557),(1571,125355600846953),(1572,1139547611432943809),(1573,990895283725607045),(1574,76473708675602634486849688),(1575,118757524643975),(1576,6913015887),(1577,126455112474729),(1578,1148557008704356527),(1579,76473782494107423842148514),(1580,21103644601263457986108502108830941228),(1581,92369245610118),(1582,56631157776469),(1583,1121526065091354820),(1584,99517077823622),(1585,1153061707239137442),(1586,140754200355045),(1587,139102651064516),(1588,2150168177918503742550628370685956),(1589,468429893161099300),(1590,563010433540989008),(1591,120960709206164),(1592,57179168251921),(1593,1035925232349929606),(1594,1153060608667197628),(1595,55531042127892),(1596,57179302469649),(1597,15369412781),(1598,3984965149813551693844),(1599,59380540940324),(1600,138553766912067),(1601,4058752127206894526471),(1602,172881056776399106286575917414674170265604),(1603,423386199231766547),(1604,990910679573217413),(1605,131406539243695),(1606,1153061707239112879),(1607,14026743875),(1608,1153060609606779073),(1609,66527702065219),(1610,1010197460063806521014512951362),(1611,1031427680908943508),(1612,140202162692249),(1613,122060556402769),(1614,47834259283990),(1615,5839020054),(1616,972868239490187397),(1617,1040450275608510662),(1618,1153060608667254977),(1619,77078097838972647616594086),(1620,68726724984891),(1621,71335183677961894102401192),(1622,1153027620231151665),(1623,16980025497),(1624,140204713124015),(1625,17593863929873),(1626,1153043564894740625),(1627,1108004270019068111),(1628,16711360660),(1629,136904097587413),(1630,92919001415825),(1631,1153058409308528856),(1632,972894631594926228),(1633,38085074455495893286748226),(1634,10847153946333888954374),(1635,1076417492459208774),(1636,136904768495769),(1637,140204444549336),(1638,17114800360),(1639,999917878962151559),(1640,8523669571),(1641,16712007895),(1642,70126147164364328817426564),(1643,6308945987),(1644,69827377815591),(1645,81917643235378),(1646,1139529467276443801),(1647,139102651064473),(1648,138003609223383),(1649,9371513495230343659596),(1650,1031430429688012948),(1651,140202498195649),(1652,990910679572709523),(1653,57181383319629),(1654,1044962122512498852),(1655,139102919516314),(1656,6979870728),(1657,1153061706366836926),(1658,1148539965468762310),(1659,122060287901901),(1660,990904630581084305),(1661,60480119382033),(1662,138554371571901),(1663,1108007568822436055),(1664,562985691106394148),(1665,1062977070777794597),(1666,1918569481602930360324),(1667,544994935452770371),(1668,118210252128422),(1669,1139529467276443844),(1670,16510140563),(1671,16712007896),(1672,972861637856477252),(1673,572025878931316789),(1674,76473782453557429170470960),(1675,140752388325457),(1676,140204713017557),(1677,127008962560169),(1678,10268770325),(1679,15503605929),(1680,91267988930654),(1681,140204511707358),(1682,97311141642300),(1683,98410317651988),(1684,454899300049461268),(1685,1416241615450584450150274533054819426436694020),(1686,2150158270771006118243477641109550),(1687,16510337187),(1688,563017030610559046),(1689,544996034964373574),(1690,117110136520868),(1691,69825901404247),(1692,14295670948),(1693,76775866388575340004229286),(1694,9150274193225535225976),(1695,981897982155882520),(1696,140204712812734),(1697,69826371084375),(1698,77380587633858430155210914),(1699,7969952822025031721107),(1700,563017029805056045),(1701,8560068465856640852101),(1702,122060220711065),(1703,8449626711987856973988),(1704,563000534513369133),(1705,16040902799),(1706,1153059509826494639),(1707,118759403757715),(1708,990910679572062229),(1709,16711360533),(1710,1031423832416788613),(1711,118761685459079),(1712,117108257226888),(1713,116010624778388),(1714,17114521813),(1715,135252682432678),(1716,121504558719036),(1717,140752254075087),(1718,563007134804705316),(1719,12953444521),(1720,1433769),(1721,68726389776420),(1722,76473782525632611971645460),(1723,490949539357368390),(1724,130306356584580),(1725,17114800343),(1726,122604070322279),(1727,572011034853392434),(1728,8523395679932774629529),(1729,609136625549358436973200851078),(1730,92919001415815),(1731,77078245480481981489201327),(1732,68726725025851),(1733,118761551708308),(1734,262470492369558261266127536146),(1735,609136625549358436971187585158),(1736,1148557009912447198),(1737,139105000063164),(1738,140202162667718),(1739,1153061709118619841),(1740,563017029805154349),(1741,2576128491667288936085707345477676),(1742,544991085618315332),(1743,119860794368133),(1744,139101174407344),(1745,8486263457566811160592),(1746,1116976830227726456),(1747,12876304794493026664514),(1748,262463237744553761983627837444),(1749,2435177404754204606468),(1750,1747451633954234372),(1751,136904701575337),(1752,1108016365787996326),(1753,1108016365720871081),(1754,108099036849946628),(1755,3910970977696532979718),(1756,572017631654699070),(1757,139104933036247),(1758,136904567357609),(1759,262470492037476332790507159556),(1760,122060287959187),(1761,130306893258900),(1762,8191327264454321799303),(1763,1728702),(1764,32039965719555534293139522),(1765,67103352950438942177542276),(1766,247607957346947703477347958790),(1767,572024230133956687),(1768,36573990994972750910038069),(1769,69824827506767),(1770,9076843046387410583687),(1771,454896551270432813),(1772,8560329705974398263431),(1773,19949194593124084025966596),(1774,1121500772364001442),(1775,2150158272886700103058918511525892),(1776,116561924366485),(1777,9076870068535266394247),(1778,554003234286264407),(1779,382835107062530056),(1780,126457663250575),(1781,14647106646730057334788),(1782,130857387729065),(1783,117661570228361),(1784,135252883685548),(1785,4685968447862754435134),(1786,257522661627091300586346299396),(1787,12147957896),(1788,609138438938087858917432672390),(1789,7181320242),(1790,572014334193623102),(1791,105011884302439),(1792,59380607868999),(1793,126457663250599),(1794,2535571103424878000936832075251758),(1795,495453140528324659),(1796,140203706032318),(1797,468430991934488644),(1798,1010197459362776192571587182654),(1799,1121515618052923526),(1800,2576173060833507544699557974130750),(1801,891803995416363143),(1802,69825297096763),(1803,1139529467410686085),(1804,1108007568621101222),(1805,139103522766948),(1806,307041169708493865358073569346),(1807,135252682260531),(1808,1035941177348726927),(1809,20272877118753166036968185995280793650),(1810,135252682383526),(1811,144296340810912168600721011455683478396978),(1812,1004423676002009236),(1813,1035949973911953598),(1814,140200484683942),(1815,1148515773058433088),(1816,1319612968828518444),(1817,68726725238869),(1818,140754468946156),(1819,17181958394),(1820,98410317652004),(1821,135802303979684),(1822,563007134938996821),(1823,572014334193737815),(1824,495453140528382039),(1825,119688268305299409180672066),(1826,1704324380078664433864195234603558746749696467623162863636),(1827,88255422209552704338296836),(1828,17614096554156082120614521895129235460),(1829,68723436593188),(1830,247613398103503846055725809668),(1831,454910295635566617),(1832,120960709206224),(1833,14430150864),(1834,21103644603738431038246131261432184836),(1835,68726255476821),(1836,69825901322327),(1837,25994340330651076257693700),(1838,727945316943233637798139060247),(1839,69826370871355),(1840,125352782102592),(1841,468418346409451527),(1842,563017030879060045),(1843,141304223744064),(1844,105181121567432911128076324),(1845,68726725271643),(1846,15089828501747556081668),(1847,68726724976693),(1848,1153061709118423233),(1849,144296839210555929981677800876960987152405),(1850,106115624304689),(1851,140202632290466),(1852,65894058146388948185825332),(1853,170161456337568177857095719329379058720814),(1854,139098422493208),(1855,17114218659),(1856,1035947774888738918),(1857,6198790622437203173461),(1858,140203236147366),(1859,4612172457768235868181),(1860,140200686010531),(1861,58035080853966462424596544),(1862,76773431058011906800001106),(1863,140202632290473),(1864,81919790997589),(1865,9445881489759290130594)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2715724,get4 s2715724 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2715724 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99c502831b06a1 0x2ce2749ce9304c2 0x2fbc7494b399d0e 0x22b2743ce830d92) (w 0x2d9c74380df19ca 0x1ce2672c8f71d06 0x6c73c4e8784b2 0xc6a749c01f1cf3)) (q (w 0x3a561a8835704ce 0x3a3474184f31d1d 0xee2672c44319ca 0x2b3c4184e9780ce) (w 0x6141504e998fc6 0x13cc73b4e9b8312 0x3a7619383509cef 0x39dc744c1891d11))) (q (q (w 0x35466a887029cef 0x325c56582d50fe5 0x14a41a847f38342 0x139c04c89950632) (w 0x24bc0a1815d02b2 0x205c36b826d04ce 0x103473184849597 0x330c6c686db1d3f)) (q (w 0x12e432e85c90e6a 0x293c3408683045a 0x21240728acb05aa 0xdac018836d0fe6) (w 0x2324456881708c2 0x2d9c22180df1cee 0x339474c811d02f6 0x37c09147f391ee)))) (q (q (q (w 0x214c2218e8b1036 0x2b2e47b8b670fe6 0x1ada43ac33310e9 0x190c199890f0c5a) (w 0x32f4473817299cb 0x190c6c28333121e 0x206c06f84f311cf 0x1fce56587f310be)) (q (w 0x2b2e1de83bf09f9 0x2b0a3f9c7f311ed 0x116c6264ac397de 0x3136497834c97df) (w 0xc7c1a84e778632 0x5400f87869d17 0xc6c49783549d43 0x1b0c1808e9c9d47))) (q (q (w 0x24ba752c7f30d87 0x26241a8815d0596 0x205c06f830109d2 0x19a45ac49899cce) (w 0x297c497895105d6 0xbae17d8da104c2 0xd5c1a88317125d 0x2c144978b2c85f7)) (q (w 0x118a177c2fb05de 0x110c75288311312 0xfdc34643178fe6 0x35046798a0d16d2) (w 0x24144da8665066a 0x1fac27984e90a6a 0xc5c3f98e6710be 0x20fc07188d6862f))))) (q (q (q (q (w 0x33123f9c4430f8e 0x2340244989974a 0x297e16f86828093 0x1f1a596c6170525) (w 0x1aea4e7c7dd139e 0x2d6622184610a86 0x103424281210771 0x167c6764da18822)) (q (w 0xb5c16e873899db 0x36866d08cc29d4b 0x22b2753c9231061 0x3a9c0918b671246) (w 0x31b25b3c8f701be 0xddc661840d082e 0x31b622184611726 0x15ac2b2859f0fa9))) (q (q (w 0xa4c2088417031a 0x297c16f8cc30b7e 0x1f1c3e986170c26 0x11841b58b93139e) (w 0x3a0c5b38443062e 0x110c5c98da118da 0x1e145654da191ee 0xe2c68d87f31597)) (q (w 0x12147368aca8fe7 0x297c3e3883d0fe6 0x2e4c6368da107d6 0x23dc22184610062) (w 0x1fce7418b67062e 0x110c230854313c9 0x1fcc25c89cf01d6 0x31b65b3831711ee)))) (q (q (q (w 0x346c6d0cabf107d 0x20f4221838b08fe 0xd1411a85709d4f 0x187c12b860103e2) (w 0x1b8413d899d0772 0x121408f8121022e 0x38c0758c6d1d4e 0x1fcc25c8e6b139e)) (q (w 0xc45c78b931d06 0xc5c47b844308c2 0x2cb434047f396ce 0x330c2088e9e939f) (w 0xb7c1f58bf5001a 0x2e4c40c8c6d94be 0x11845b387f3023a 0x3a7e18b88f70886))) (q (q (w 0x2d9c27988e71091 0x1fcc74f88f701be 0x2e4c3f9811d18da 0xc5c22188f708c2) (w 0x48a3f9cb59062f 0x20bc3f988ab1d22 0x239c3ee47f3862e 0x211c23180df01d6)) (q (w 0xc5c41788c90fe6 0x1f5218bc4f30886 0x37c4b247f3957e 0x2d6618b844308c6) (w 0x5ca5b3c53d0aa1 0xcd46464b939aa6 0x21ac1fb853498db 0x3ac3e94c8d8d1a)))))) (q (q (q (q (q (w 0x24c2ed4e91907a 0x3a7e0b086930122 0x361e31f83351b0d 0x2412753c07d0275) (w 0x22ec18b4905936a 0x1ec0a087969d53 0x13a46c28131044a 0x205c746846301be)) (q (w 0xc5c5ac8ea91062 0x33b218bc4f30886 0x31ec3aa4b598342 0x106a3aac10115ee) (w 0x106e198896b140e 0x3a6c08086430566 0x13246614ced8202 0x9743dc4e8d8962))) (q (q (w 0xbb417e8ea29d53 0xbf636482ed9d2a 0x241274ac0a50181 0x12c466149058d82) (w 0x2daa755c3171d47 0x27c3d680791b3e 0x5bc0b98141028a 0x95412e83330f4e)) (q (w 0xbf44198eab111a 0x1f9c40c883509e6 0x3ab649183170992 0x3abe1c58d1b1105) (w 0x27940ce8ad503b5 0xaac158896b0c62 0x1eb41b581bf00ea 0x37c07980ff08ca)))) (q (q (q (w 0x204256ac6430fce 0x1ee2756c9231d5a 0x3ac60968299067e 0x812759c8e7105d) (w 0x5740488eb58286 0x1e4a75bc9b502c2 0x3acc4a2828501fe 0x3ace4178333121e)) (q (w 0xfa43c2800508c9 0x3ae62588cc309fa 0x3aee3e182fd0f91 0x3af63218d2f05f9) (w 0x3afe14a8273121d 0x105c206860b0cf6 0x3af2760c4b11986 0x3ac7604ebd8642))) (q (q (w 0x13247418ead1d76 0x367c0654ec1862e 0x1e7469f809700f2 0x51404f80a5040a) (w 0x9543cf81430282 0x223412e817302de 0x102427987c30666 0x152c1088dac9d87)) (q (w 0x185c019867f0daa 0x4544fa82950532 0x3b0c6d6c0eb022e 0x104476082df14ae) (w 0x3a0c75684b11986 0x3ab43b883170992 0x2d410582e694af 0x1d3438c817904ea))))) (q (q (q (q (w 0x1df409682970532 0xf0c0148033005a 0x3ae4232840d0832 0x110c0758ae70002) (w 0x1f72016cead062e 0x6e411e40b59cfa 0xcec16e87250dbe 0x1dd413a856b067e)) (q (w 0xa642088419082e 0x134409682970f9a 0xa401980010ef2 0x11940168ae707d2) (w 0x295c05a80eb0ee2 0x3ab418b84b10886 0x1066747885c805b 0x106620c8b6f0581))) (q (q (w 0x1c663f18acf1035 0xccc47389451321 0x2152392c7191d7a 0x27441c8874d9a36) (w 0x13cc39247cd8716 0x117c2de4725805a 0x11947318c2491cf 0x1044206848511ce)) (q (w 0x12c422188e79986 0x1324016811d02f6 0x1c9475682df062e 0xed40288eb88e4b) (w 0x3aca4c8c5bd0776 0xb427987251176 0x1c9645d882e805b 0x81252bc1a113d9)))) (q (q (q (w 0x31ec731c32f0652 0x23f40d988ad0556 0x105c68f88b70ae2 0x3a3e13e88170822) (w 0x338a662c53d1989 0x20c425888491d1e 0x3ab601683170992 0x6cc0e08571116d)) (q (w 0x104420b831f0556 0x20c444083171d1a 0x346c45b4e8d805a 0x3aac6d688be9d67) (w 0xc5c26488810886 0xb4746885f05be 0x217c16f88e71d5a 0x12c42218ead1d1a))) (q (q (w 0xb418b84c91102 0x239e73382ee917f 0x232440b883110be 0x1192746c02d117e) (w 0x3a3c06f877907d2 0xc5c258844312ca 0x22fc46488811062 0xcc7584e8f805a)) (q (w 0x220445f8ae70052 0x3ac232802d062e 0x3a3474788490886 0x3132573c02d0fbe) (w 0xfa44c84c4d8286 0x22042588ce307ca 0xb474788490886 0x2dcc7224e8d862e))))))) (q (q (q (q (q (q (w 0x264437d8b1d08be 0x47444083c30eea 0x10442428417081a 0x2b9c74788491d1a) (w 0xc5c01688bf1192 0x68474f402d8886 0xc1c14f82a50c5a 0x1a4c2028098862f)) (q (w 0xa9431681991d3e 0x233c6138c9702c2 0x22fe26283070202 0x118a4c8c0ed1b69) (w 0x6644f648a7914e 0x309e6e1869295cf 0x1204722c0551321 0x3a3e10f86949d1b))) (q (q (w 0x39fa755c1410449 0x4546c64e7f8312 0x3e4085879c9d5b 0x24340e088829d63) (w 0xb422189230902 0x4744534eb99d06 0x39fc3aa48a78886 0x1d5645384c519da)) (q (w 0x1ec68f82850f59 0x2b546c281311106 0x1eb2453c8190886 0x89403d80750282) (w 0x229a112c7e70262 0x3ae422184810eaa 0x220c2404755805a 0x2b5616f8dac914f)))) (q (q (q (w 0xa5423282771b19 0x375a676cbf50886 0x3ac75d4dad85ba 0xa5c33c8b569baf) (w 0xd7414a8e27052a 0x131c7568eba8cf3 0x234c232846306ba 0x3a0c6eb8443005a)) (q (w 0x143c20c4b578eaa 0x110c2408e8316ae 0x26446764419805a 0x1543b882df15aa) (w 0x154075899095ab 0xb446984430902 0xb544944b578eaa 0x1aec68d88b49baf))) (q (q (w 0x11941c583911c4f 0x2b5474188bb0886 0x2d5c46984430902 0x106601687550832) (w 0x346c42a8803159d 0x1b6c72189ab1cc2 0xe2c1c8838d0726 0x120408e817b0886)) (q (w 0x39401684430e32 0x2b5620c875501da 0x2bc0b084e70035 0xd4c1028b430436) (w 0x10bc5278143028a 0x115c636816f0d72 0x206c364850f064e 0xa1468f44578fc6))))) (q (q (q (q (w 0x1b0c40982fc98db 0x13a462a89048d87 0x2154756c50f1cc3 0xe4436187eb10ba) (w 0x37c56a84570902 0x120222bc02d0886 0x3af422184650f9a 0x115e22b802d0e32)) (q (w 0xe346c68e4308c1 0x39407686db0886 0x5ec16f8bf519da 0x3912361c055023a) (w 0x1c662218481023a 0x1c9256ac01b1d41 0x234c22184810d86 0x1d5420c8457005a))) (q (q (w 0x5ec6eb8c2497eb 0x4741c88e27098a 0x119423180550716 0x12043618bf50886) (w 0x2d5c20c802d11a6 0x10663aa84570886 0x115e01982dd11c5 0x1b5a3aac391116d)) (q (w 0x6ec502829d039a 0x205c424827d1616 0x7342b048e39062 0xd34456862303a6) (w 0x9cc5278379055e 0x220426386791336 0xc7c2408117102e 0x3ac23283e906d6)))) (q (q (q (w 0x22dc0dd84430cc6 0x238c4698b0b0382 0x1064418802d0fbe 0x399c5828e8a83a7) (w 0x2c2c0dd81d31192 0x106442f88171062 0x1e5c0418b1c83a7 0x1ec03a84390776)) (q (w 0x32f409887bf00ca 0x20c40e988490202 0x374450141d38832 0x346c4568b1d0b82) (w 0x110c1c58391116e 0x74c22184811062 0x2c120e9c419005a 0x239c464467995e6))) (q (q (w 0x205c418885f03a6 0x347c3aa41d38832 0x1204418884904fa 0x1d5620c802d0886) (w 0xe2c1c88eb31639 0x1d5407588e388ca 0xb422187df0902 0x347a3aac4191062)) (q (w 0x200445648e784fa 0x1ec03a87970106 0x74c65e87bf0262 0x37c20c88310eaa) (w 0xdac5ac8b1c8107 0x20c41c888b708c2 0x106401684430902 0x23244188755117e)))))) (q (q (q (q (q (w 0x22da041c4190106 0xdac1c88b1d16b2 0xb422184650902 0x20e04184191062) (w 0x8120e9cb730ab9 0x1d5245fc9b5157a 0x20c42488d30e32 0x1204471802d0832)) (q (w 0x110c01684191062 0x20e2798700805b 0x12041c88971104d 0x110c40d88190106) (w 0x10664b2885c8107 0x66404c862d1261 0xa940b0829f062e 0x117c5414317919e))) (q (q (w 0x170454d89dd05aa 0x1c0606f81230fa6 0x1a7238cc1c11691 0x80427b84f506ba) (w 0x196438080e901c6 0x32523aac02d0106 0x48c64048cf9cda 0x3a43aa8485119e)) (q (w 0x19cc04184430e02 0x1c0606f802d0cb2 0x6344ee845f1541 0x37c64b82a50fa6) (w 0x1b5a3aac65905f2 0x61417c8143125e 0x20c17c82a502ba 0x238e2218463098a)))) (q (q (q (w 0x95459587190f35 0x251c18f86d70f12 0x3e40858a5704fa 0x8041ad808305f2) (w 0x118c471802d0cb2 0x238e380844308ca 0x812498c1431ced 0x5740cc8143048e)) (q (w 0x25c63f582a5125a 0x366c42a827911ad 0x8b45fd86750b9e 0x25c416a8a090cfe) (w 0x110c091885306f2 0x9f4262835b0cb2 0x173e0cc8e3a84f3 0xcbc1948a09040a))) (q (q (w 0x1e340df82b10556 0x9f413c80f90216 0x325447187eb0f92 0x1c04232846306b6) (w 0x196410080830886 0x24c40ae4279805a 0x235e6b78a4e8e03 0x24c40b748e38fce)) (q (w 0x238c4b8c34d04ce 0x9e43f38833063e 0x26213cc4f30106 0x5641a6840304da) (w 0x67c49883190e02 0x1c0615281850332 0x24c606f88e385f2 0xc5e18384e9062d))))) (q (q (q (q (w 0x24c606f893110ba 0x29e2175c6cf05d5 0x1c06380899b9ade 0xbac53ccc771155) (w 0x204a541ca570886 0x2a0a55ec185175a 0x9e44988abd1336 0x35c44d049318106)) (q (w 0x2a0e3f5895b1337 0x25143c680d702dd 0x27b459a81991cc6 0x2a0c183827d0fd6) (w 0x13cc041893110ba 0x2fbc423493184f2 0x192c23b89311066 0x310a13cc27909e6))) (q (q (w 0x3a436d87511c86 0x1541ae80cf0eaa 0x1964350841311a6 0x1d56221802d0902) (w 0x9e43aa80df0e01 0x15a40f847018106 0x32a415e86750c3e 0xaf632c86a11c2a)) (q (w 0x1a84209835b0161 0x1da415e84430902 0x1204350835b0826 0x23dc26484c708ca) (w 0xb4221865911a2 0x2c2c0d987c08163 0xb455e82eb172e 0x9e438080b10106)))) (q (q (q (w 0x6ec504892c85d7 0x234418682ab0566 0x81220cc0df0832 0x1e340dd80d705a6) (w 0x398c05089450556 0x1fac4f68b350332 0x25a2050ca8304fa 0x15a64d082d39cc6)) (q (w 0x21743f5899b0141 0xb417584190162 0x310a050c2790106 0x1b6c24087511202) (w 0x234c08b8e6d0402 0xbae41a84430cb2 0x211c20cc6cf05dd 0x38c07482eb0ceb))) (q (q (w 0xbae3e388330fce 0xbac380c0b10ce9 0x9e405087e71066 0x238a050c083005a) (w 0x9e605080830202 0x40409189d115f5 0x9e408e88e710aa 0x74213cc0a10106)) (q (w 0xd3409881bb0382 0x8920e8c31f0556 0x74416a898f098a 0x284041883309e6) (w 0x1eb20e8c279005a 0x74407f80f3128e 0x1f9c4198419108e 0x746050808304f2)))))))) (q (q (q (q (q (q (q (w 0xd3447281d90b05 0x234448a830d0bbe 0x2b220ecc7e70cea 0xb4058898f08be) (w 0x76416a867503a2 0x1f41c588830f4e 0x110c098848100ca 0x2840e888330fce)) (q (w 0x28613c802d0106 0x20cc05080df0e01 0x20c0e882790fce 0x24b43f189bc8107) (w 0x209c32382468143 0x1b4c29a40b1957e 0x4c403283b90866 0x131450380b108fe))) (q (q (w 0x19cc05082d5131e 0xcdc34b864b0886 0x3a0c01684f30fc6 0x2844b2882e8143) (w 0x3aaa050ce830202 0xdcc6ef40b189d2 0x7661f2877883a3 0x30da050c0a10105)) (q (w 0x4043f189bd0c8e 0x110c74180a10902 0x38c07486e48143 0x15340178c2084f3) (w 0x1f4c3ea853d0aa2 0x228c13c8c7685d7 0x239c55f83930faa 0xd7464a80a10246)))) (q (q (q (w 0x19d60168443090a 0x1f744ad8a150ad1 0x22d22b4c27d0f86 0x1d46473870192ca) (w 0xd1a3aac9651155 0x49410788e58412 0xf945d783bb032a 0x1b5423083cb0e36)) (q (w 0xe4c6c6875504f2 0x13d422180e301d2 0x15a4091835d09ee 0x2dc404180a1005a) (w 0x110c24286750ad2 0x74423246758142 0xdc439182ea9203 0xb40bd87d3192a))) (q (q (w 0x3a467888ce85d7 0x48c01682eb0242 0xbae050867511ce 0x1f4c3ea87e51989) (w 0xa940a189248fcb 0x3a6c5788a0702ba 0x1f944678379124b 0x13141ad8c950e5e)) (q (w 0x110c17588f708ca 0x48c23f802d09e6 0xbae050867511ce 0x187c1a182b90e7d) (w 0x14f4393869f0d32 0x1d543808e5d11fa 0x45423f8443023e 0xde61ad81d08573))))) (q (q (q (q (w 0x45408b82b908ca 0x48c47382eb0ad2 0x28404184430cea 0xae601684f709ea) (w 0x173a175c3e50769 0x2bc473182b1140e 0x3ac413e8945037e 0x45c0e845698f86)) (q (w 0x13cc2b48b71022a 0x11941ad84f709ea 0xae4016844301be 0x17a435142b98142) (w 0x366473d818f0ad3 0x1964100876908be 0x19d6590879a8b9f 0x7041568bd10b09))) (q (q (w 0x187c29d86750c8e 0x19d613e80cd01a6 0x239c4018eab0f35 0x361433a80ef0046) (w 0x13cc242838b157e 0x3ba33ac11d0cb2 0x19d406781190002 0x110c2e78461098a)) (q (w 0x1be427b84f50142 0x4740bd8c950e0a 0x173e01680830572 0x119426283711249) (w 0x13cc22185cf11ee 0x19409845cf8142 0x1de433ac3e50776 0xeda37cc11d02f6)))) (q (q (q (w 0x1c061c98485009a 0x13dc27a845f0df1 0x1c162e782b9005a 0x187c1d686990f1d) (w 0x3bc06780d3090a 0x1d0473981f10de6 0x13d41b683710ed2 0xae408e817b09ee)) (q (w 0x1c1423080310b9e 0x256a077c443005a 0x48c35d8af11342 0x173c07784651d36) (w 0x3be05084f30886 0x173e4f681991cc5 0x1a664d0824103b5 0x1c160e1859f03c1))) (q (q (w 0x3ba2e7c9a10b9d 0x2672077c2b90202 0x46418886ff1c86 0xd745da865911a2) (w 0x234c221848100aa 0x18042a942b9805a 0x12d46a1861f03e2 0x118437c83bb0e7e)) (q (w 0x9401786fd0dc6 0x2ed4495811906e6 0x12041c8805506ba 0x374c46980cf0572) (w 0x3bc08e802d0886 0x131c71141f18106 0x12d61ae84430cb2 0x361403d81230f11)))))) (q (q (q (q (q (w 0x47449580cd0262 0xdcc1b8805506ba 0x110c24081f108ca 0x40405080ef11a6) (w 0xf2c0748e6c83e3 0x196410082b9098e 0x33c230848106ba 0xb4469844308ca)) (q (w 0x119406f87508573 0x239c3ea46f98886 0xe4415c86f88dfb 0xb42218dd30902) (w 0x9ec3b78d7e8df3 0xdcc1b88d8d1cda 0xe4437e86f9022a 0x1541ae8bb50142))) (q (q (w 0x3bc46984430902 0x2860f8802d0106 0x120448a84130571 0x2062077c02d0886) (w 0x65473441f1844a 0x1ee468d825b107a 0x1c6c1da838b1106 0x1b543be8c950866)) (q (w 0x38c07482790a62 0x1c040f887c7095a 0x20d4325847708b6 0x37c05084f31032) (w 0x20c23084c508ca 0x29820f8c443005a 0x1ec3d680cd1b1a 0x4c46c287a700ca)))) (q (q (q (w 0x13d441a80df197a 0x7c40508819005a 0x67438289ea819b 0x25141868e630d46) (w 0x3fc07987ad00ea 0x13143f38659044a 0x346c5428db2844b 0x8943bc42b98c8e)) (q (w 0x27941b680cd11ee 0x13d42798819106a 0x7c4050802d09ee 0x3abc7368484819b) (w 0xdcc1b689e50796 0x3343e388350886 0x206427a84f703e2 0x1a92066c0a1005a))) (q (q (w 0xaac2a8830d0c26 0x376c0e0883d005e 0x206441a88831d5e 0x119424080550142) (w 0xb406688d30886 0x14ec2c241f1823a 0x197c6a1861f0bbe 0xf9432381c118d2)) (q (w 0xe2c41a83bb1106 0x9ec3be83c30902 0x1f1c074812104f2 0x118407780cf03e2) (w 0x28440c883508ca 0x110c2408055176a 0xb404180cd11a6 0x20c75789e48107))))) (q (q (q (q (w 0x206422180cd0902 0x19d400640838142 0x110c380846501be 0x47401684f50106) (w 0x33640184188143 0x1f22077c855116a 0xeec03786cf1d52 0xf9437485330fba)) (q (w 0x3b400686d90992 0x1c0423280eb01ca 0x13cc04184430ee2 0x12b4262802d09ea) (w 0x28422d864b08ee 0xa4a037c44308c2 0x180c1a040a18422 0xb440c781f18d46))) (q (q (w 0x89632c82df0cfe 0xa6433f8211032d 0x278c102427b85be 0x293c4b846759cc6) (w 0x1be65278c4c8dd3 0xc7c585816f030e 0xc344a246fd95e2 0x3cc42a878d16c2)) (q (w 0x2ffc5248ded1636 0x1b4c3e685350866 0x196413d86fd14fa 0x1a5c32584430ce6) (w 0x117c2628083005a 0x1de41b8837315e2 0x13d41f483cb0e46 0x1bc1ad802d09ee)))) (q (q (q (w 0xc342db46fd89e6 0x1c165c883408dff 0x368a0dac5450369 0x10e45d287b30572) (w 0x19424283b9190a 0x34740028cbd1b1a 0x110c47b80df01ca 0xd6c041802d0d2e)) (q (w 0xdb41b98af1023a 0x13cc1b683cb06e2 0x13dc03786fd06b6 0x1de2002c02d09ea) (w 0xd6c27b84f507d2 0x9dc25a4545805a 0x12d61b8835b1b1a 0xa3416d81b50c3d))) (q (q (w 0x263c47b89c91a92 0xc7c57886e8836b 0x121446787c30f92 0xdcc1b884b504f6) (w 0x196410084f509e6 0xd6c64a87230886 0xb7c5f9427b88be 0x1ba62f4860c851b)) (q (w 0x20c037800504f5 0x13dc27a81b5005a 0x1964100806f06b6 0x9ee2218083005a) (w 0x1bf613d854500dd 0x1214298804d1745 0x11dc22d8d8d095a 0x341ad864b0886))))))) (q (q (q (q (q (q (w 0x13a4072806f09ea 0x110c33188f70fba 0xb400286fd04f6 0x1f52006c08309e6) (w 0x182c2ef85e11bda 0xddc1f183eb1d22 0x1bc14488f7001a 0x20c37e8663005a)) (q (w 0x309a002c0050886 0xad41978e63136a 0x322a006c6290c62 0x218c2be8a85065e) (w 0xdde5c886e884f7 0x5043c38c4b0409 0x5cc0b7805d0286 0x2bc418f8a4f0556))) (q (q (w 0x131422f828d1036 0x325439181b50fc6 0x20c22186590402 0xd6c27b84f509e6) (w 0x140168e8300de 0x1bf65828350836b 0x23405289b502c1 0x10cc21c87a5148a)) (q (w 0x12143c3804d0772 0x2c40e88d8d0096 0x118c06f80e509d2 0x3a0c0da882f0a8a) (w 0x1bc1ad80050fc6 0x110c27984f509ee 0x390a002c083005a 0x118407280ed0db6)))) (q (q (q (w 0xa34189406f88ca 0x1da438f874f057a 0x117c2638e430e86 0x1bc11d86590402) (w 0x120402a89150826 0x36a2058c4430ee2 0x352470a80e501da 0x8ec058898f08c6)) (q (w 0x234c240891500aa 0x110c32c88d10ee2 0x2c60028083005a 0x61c42a84191169) (w 0x347c40141b58382 0x154495428d8312 0x120407580e501da 0x110c3b888d308ca))) (q (q (w 0x2cba15ec0050106 0x24ac16e82770e76 0x3874188865f184a 0xfa41ad84431c22) (w 0xdc41b98bb500aa 0x197c69044138722 0x6d61ad8e1d036a 0xcf414c82110c21)) (q (w 0x4540968d2b0676 0xeb41d78e110826 0x117c1ad802d06e6 0x110c240805507d2) (w 0xebe041800511a6 0x110c24083910369 0x1cc43a78312836b 0xb41d781b48827))))) (q (q (q (q (w 0x2c615e80b1000a 0x198c0028e8d11a5 0x20c058844308c6 0xebc4c884648163) (w 0x3a0c04580830d86 0x234c221848100aa 0x12d20dac0050162 0x1964100806f098e)) (q (w 0x30d2037c4431ba6 0x1b3c5798201960a 0x206c037882f10fe 0x2074041802d036a) (w 0x110c24080550fc6 0x131400280b111a6 0xb44c88462805b 0x120402a808b0106))) (q (q (w 0x1405888d30886 0xb61868e74800b 0x1a8c457830d0e31 0x16cc2d885b51812) (w 0x7042b688ae80df 0x20e2d985b10366 0x6340d08b991149 0x1bc60487328117)) (q (w 0x187c04182730b62 0x20a42d984430b6a 0x9845274005800a 0x256a037c2fb13b2) (w 0x12ac42280b1940e 0x1f9a0dacaf1026a 0x6d415ec1851352 0x24b473182b2836b)))) (q (q (q (w 0x2bc450382a50332 0x4840e883b6875f 0xe4425acda1022e 0x20d427b84f50886) (w 0x347c2a2c83f01c6 0x13cc1d781b50f8e 0x198e00280df057a 0x15f2361cd830b01)) (q (w 0x168469d4723950a 0x1cbc44184b48e5f 0x1a5c279844315e2 0x38c41a84f709ea) (w 0x12d600288450c7a 0x18c425a81c10a89 0xaf41d787c70cc6 0x1406f84f3036a))) (q (q (w 0x20fc4418570836b 0x333415685a10366 0x1adc35c862d0bbe 0x212431e86c50666) (w 0x12d615e83af108a 0x106c15681bb0161 0x2c613e88c70c86 0x18f414f8247140d)) (q (w 0x2c6002827d0162 0x160220dc88311f9 0x168c66645459502 0x12d600284b48cc7) (w 0x6d606f81b509e6 0x91c1598a071c51 0x28541698a068e5f 0x20dc273872f125a)))))) (q (q (q (q (q (w 0xaf41d7850d0a06 0x1406f82d384fa 0x1cbe46588b2875f 0x26f239fc32f0559) (w 0xaf41d787518c7a 0x45c37043af81be 0x81c0e087391b42 0xc441878ddd0556)) (q (w 0x3a44688835061a 0x110c65c87c701c6 0x21140da80df057a 0x229a3aac005075e) (w 0x211c3658b150b42 0x21140da84430eaa 0x2a120dac005075e 0x37c05843af849e))) (q (q (w 0x37c28784b48163 0xaf40da80b11092 0x238c42d40b181be 0x37c15e875101be) (w 0x12d6368806e836b 0xaf40da88451066 0x2c600280b101be 0x2b9a0dac00505a5)) (q (w 0xb4e1978e63140e 0x42c43d81bf0556 0x1440781b501f2 0xa6e14d8698836b) (w 0x2c4c158818705a5 0x6d60da863d04fa 0x5c2169c31912d1 0x37bc0f146999aa6)))) (q (q (q (w 0x23a41d788628ea3 0xac431882ab0b42 0x2cf441f43af8c7a 0x6d44228697075e) (w 0xcbc6a24755800a 0x1dbe3f386cb09d2 0x18b43b78755108d 0x6d4422863d0562)) (q (w 0x21223aac2ab000a 0x1d560da8755121a 0x6cc44189eb0ae1 0x1d540da81c1107e) (w 0x21143318a968eab 0x2c43aa8849000a 0x16844e640b1836a 0x198e0ce8a1c836b))) (q (q (w 0x20da3aac06d0f75 0x1314341476f89b2 0x10ec21e88368f1f 0x8144e9832c8f9b) (w 0x1f962868836865b 0x1994360850f1919 0x233e06f8c76914f 0x3614098807b10f5)) (q (w 0x23de0398b7491c7 0x2aa2492c5e11529 0x1754102492b860e 0x2b1c50e82049263) (w 0x79411f89a113f2 0x1d409c41e583c2 0x25c627988ca92cb 0x1e5a196ca070659))))) (q (q (q (q (w 0x1d43c9499b80ea 0x12ac615499d80f6 0x21ac568868c939b 0x6844ba81e493c7) (w 0x260c1838ab083cb 0x157c0228d7893f3 0x17846044a098ac2 0x189c50482a0948b)) (q (w 0x96c6cd4a498c46 0x2a5611682049507 0xa9413f81990409 0x9a447b4a97853e) (w 0x2aa60a8817091ef 0x276a558c5c71c09 0x276e133892f0632 0x2af626c84e7003d))) (q (q (w 0x20f2563c5df16e5 0x2eec2304ad18ffa 0x2bee0a2883695cf 0x2c6e308840f0c19) (w 0x267a595c5f70d79 0x93c4da4b2f870a 0x18dc3328a7a96af 0x2dd627485328c6f)) (q (w 0x168c0d08a490c9d 0x17c431f8b789493 0x1dbe273876e972f 0x2e8e26c8abd1cf1) (w 0x3a4a5d2c06d0771 0x15425d6c4d709ca 0x2eee30f8465051e 0x280a382c3110e09)))) (q (q (q (w 0xb7c5e8c5c106e2 0x268a5f9c0b117df 0x308616f8bf593fa 0x144628bf31151) (w 0x1ba612b86e8984b 0x366c38183990901 0xa5413a86e9103e 0x45c03481288733)) (q (w 0x32e4079899c984f 0xeba61ac4ab0272 0x110c53c4c378382 0x2fcc61a87dd01d6) (w 0x3a42621c0b1184a 0x312e14480df1972 0x4e4626c0750f11 0x12ac4ca813501e6))) (q (q (w 0x2afc61b88a2932b 0x321622186c51903 0xa1436d80230f11 0x13dc15789451c86) (w 0x19644348a651bfe 0x30dc45180b113fe 0x1f4c6428115022e 0x1b14456863d132a)) (q (w 0x30966128c431156 0x310e4078eab11c5 0x27d44d1836b187d 0x7444fa4c3f85be) (w 0x5d43dd41d189ee 0xcdc34b86d2990b 0x32562f883a8991b 0x325e0b98d530d79))))))))) (q (q (q (q (q (q (q (q (w 0x243c31683330a1e 0x1aac1554cc58c86 0x231c66281c11bda 0x32360028c25191a) (w 0x2c360ce8b0d03bd 0x238c29485231d55 0x1f6c471c80f026a 0x25fa676c0df01d6)) (q (w 0x30dc3f94d218066 0x9dc6908dbe8fe7 0xa5414c838d0726 0x27fc26484c7090a) (w 0xb7c22187f301d6 0x1fce2218c9d0162 0x17841c88c831321 0x2c40758c370faa))) (q (q (w 0x81c0c786a29323 0x13dc3b48af10cea 0x30dc3ea85e114ca 0x30fa641c6590f86) (w 0x398c6ee4c9d8cb2 0x32740c2819d1a57 0x131c64180b10b46 0xb7c4c88a3f0992)) (q (w 0xd6c4fa49918162 0x2c416f899102f6 0x27f461f435b8fe6 0x3ac5788675033a) (w 0x12ac1ad88170fbe 0x168c3628d0f0a46 0x29921adc0b105be 0x131c32c82df03a2)))) (q (q (q (w 0xd6c61241d193fe 0x13d4480435b991a 0x37942218a6509ee 0x17845808115022e) (w 0x3ac43e8c37116a 0x2c44648c350fba 0xd6e64686c506b6 0x347c15586ab11d1)) (q (w 0xb7c72747f38382 0x27f654083649323 0x238a3f9c5a10fe5 0x216c3ec89471a7a) (w 0x3cc3c648e3800a 0x4e409a8aa500ea 0x238c3688a818956 0x131c38148e386b6))) (q (q (w 0x168c3294c258992 0x22cc6be816e986b 0x2c2c4b481c10df2 0x1432c880f063e) (w 0x1be600286c9118e 0x216a2a4c54908c9 0x240237cc0050df2 0x13dc27a8115022e)) (q (w 0x30dc42a8a65157e 0x2c4075884b0886 0x1b44362885f0cb2 0xd6c37c86d10f92) (w 0x1cac46246f991c6 0xd6e1ad80050df2 0x359a37cc28510f5 0x22ca1a5c92f0696))))) (q (q (q (q (w 0xc3419782b911d6 0x4c4079887b128a 0x22ca471c7d90d2e 0xa1412e8d1f15c6) (w 0x1d403e887b0f76 0x344c45488e3187f 0x1446286590fb2 0x143c67248e38162)) (q (w 0x238c463835b1907 0x238e002885b0fb6 0x1eec51dc1751475 0x35ac2818837087a) (w 0x323625685390a66 0x1cfc15c4c9d823a 0x131464e4ce58382 0xd6c23b845b13fe))) (q (q (w 0x216c47188c505be 0x2762471c0b1000a 0x238c40789db101e 0x2c52471c00506b6) (w 0x26543e949db8b46 0x2a043e4499597e6 0x168432a4995932a 0x238c4ed89949503)) (q (w 0x1aec688499586b6 0x1f7425586550b46 0x238c1ad8443132a 0x30dc0e888a2932b) (w 0x22b46408115022e 0x3ac2218a5110d2 0x6d42fe41d18162 0x14d43168ae10846)))) (q (q (q (w 0xccc2878a7b0d72 0x18f40e889ff098a 0x26541ad88e313b6 0x110c4ed8a7d0162) (w 0x265407588e306b6 0x2a2405841d18162 0x110c4ed8a7897e7 0x265407581d114f3)) (q (w 0x746471835b0162 0x1ba4cac5a30c9d 0xd6c71e81b51006 0x12d2640c8e303a2) (w 0x74464089db0ffe 0x195225ac35b11c6 0x31044564c818b46 0x38fc4554d118fa6))) (q (q (w 0x33242d085a3116a 0x12d447181d10fba 0x238c1ad8a789a7b 0x2c469e80eb096a) (w 0x232440982ec91c7 0x12d41ad81d111c6 0xbb6542886283a3 0xdc42218ced08c9)) (q (w 0x1be468f435b800a 0xd6c05844b58fb2 0x17841c8820286b7 0x238e15c88b30df3) (w 0x1b04463852315e2 0x2a9461f4a79800a 0x1b044638a790272 0x29e600286cf10b6)))))) (q (q (q (q (q (w 0x37b415c824f0555 0x30fe46588b30382 0x22a40028a790fb5 0xd6e00281d106b6) (w 0x1194231836d0ef1 0xa5c16e819694f3 0x98c1024ced852a 0x1b840c74d3d84d2)) (q (w 0xa5422b8a169a93 0x110c480445781d6 0x191c6724d67822a 0x13dc27a8a7899cb) (w 0x19cc22186c1118e 0x140e880eb10f2 0x359a53cc0b106b6 0x96c1a34d67822e))) (q (q (w 0x110c22b84649adf 0x216c5f980b101d6 0x45443c81d10d9e 0x115e002835b022e) (w 0x185c6728a651165 0x22a4469845704e6 0x74436088c717e6 0xd6e002835b14f2)) (q (w 0x37c27484f31885 0x294400287db03a2 0x361425a872e88af 0x1f6c06f84570886) (w 0x28ba22bca51000a 0x12d631f85f3066a 0x22a2397c4e91209 0x2bc400288c711c6)))) (q (q (q (w 0xd6c22b8c8309e6 0x110c45d8c3e91a7 0xb540b048e3800a 0x22a446988e2920b) (w 0x115e00281d108ae 0x12b429c48d397e6 0x28be0a4820491c7 0x327253cc11d1819)) (q (w 0x20dc2e9869505aa 0x116c53c850d0a06 0x22a422b835b08ee 0x140e884e911a6) (w 0x203c20c81d086b7 0x115e002835b10b6 0x115a469c45b1779 0x14da53cc1d10d96))) (q (q (w 0x30c422b4bf38956 0x9745714c3f83a2 0x1f4c71f87d49887 0x115c61f89db036a) (w 0x30fe05880eb14f2 0x320e61881b50fa9 0xcfc3084c9d8df2 0x6d454488a29af3)) (q (w 0x2c453c845713b6 0x115c53c8c9d1513 0x1dc44804d7f83a2 0x35fc5808115022e) (w 0x110c27b84f5193a 0x29e422b81d10162 0x2a246414901987e 0x74422189011196))))) (q (q (q (q (w 0x2b9a480ca7908ae 0xdc429e8bbb0cae 0x276c6254a898886 0x3442573cc831512) (w 0x110c5738c7713b6 0x2eee658872e95cf 0x110c63b89db1c35 0x29e44808ae701d6)) (q (w 0x74605881d108ae 0x188432a85a313c5 0x240627489cd0956 0xbbc54489db0ffd) (w 0x24424e6ca790162 0x192c4e68b151512 0x3ba4e6ca790162 0x29e44e681b50ce6))) (q (q (w 0x2736120895081df 0x2cfa53cc05f0751 0x2a2633286b5085a 0xc7c5798d2f0df9) (w 0x3bc40d863d0d9a 0x1bf663b88a481df 0x3122573c24b0bf9 0x26544144af38956)) (q (w 0x1b342218c77114a 0x265657987d701d6 0x20a2561c0df1585 0x2b0c63b88a51492) (w 0x2b0e366844308b6 0x215c56189951081 0x2152077c63d01de 0x286410249958b22)))) (q (q (q (w 0x161c365864e9587 0xbbc4134af381de 0x164436686391006 0x6b259fcaf301de) (w 0x2cfc4ca4c3f843e 0x3be0778af30c72 0x3bc00284571059 0x203c177882c932b)) (q (w 0x2cfe36780ef15e7 0x78a624cb0506a5 0x15f2497c975125e 0x166c4ca49758be6) (w 0x166c0024995967e 0x3bc4ca88b9167f 0x312e2c98004932b 0x30a641c24502fd))) (q (q (w 0x71c5614c9d814e 0x34ba561c647056a 0xae44014cb1863e 0x35fe2c788a29a23) (w 0x70464185f50ea1 0x1d4643182b91bda 0x2da26c1c5911165 0x25d26c6c4d709ca)) (q (w 0x25d631f8205037a 0x3bc4ca8b3f10b5 0x265626e869081df 0x36c2561ce631585) (w 0x1dec1024da18c8e 0x199c26e86928ef7 0x24a6274892889bb 0x9ba6d1c5f3185d))))))) (q (q (q (q (q (q (w 0x90e06580c30486 0x8142ff80911939 0x398c3d14c9d97fe 0x36c63708ea49b53) (w 0x1dea498c6691261 0x1dee34985d51cc6 0x36ce2e984f10d19 0x1a526dfc3f710d5)) (q (w 0x24c64da86911262 0x2eea544ca89166d 0x1a3259bc8310fc6 0x176434a4bbb9b7e) (w 0xea26dfc9b5040a 0x37462be857b0392 0x3a3c50e4dd38bfe 0x1a7c3074a1d8baa))) (q (q (w 0x376e25d813e9baf 0x37765288c651049 0x2c026efca511049 0x13d461887c51ace) (w 0x377441388cb09ee 0x2cdc40e88290886 0x3ac61887c49603 0x95c7524b019602)) (q (w 0x2c063658b00966f 0x20626b3c4e91261 0x17cc0bf4b019602 0x24862f189209bbb) (w 0x2e4e1998b931a45 0x191c7318ab317b5 0x3796580882c9567 0x2b405482511bf1)))) (q (q (q (w 0x33d62888cf48153 0x36ea549c27d1525 0x9f46ae4dbb8c76 0x37e624d8e169abb) (w 0x365a675c59719d5 0xd7c59d4d978d92 0x2bae2c78aea86bf 0x386259dc64517d9)) (q (w 0x2fa454b4bed8c92 0x37fe74d89bc952f 0x2ac26c0c5091b01 0x16bc28f4ab18b5e) (w 0x38163ff84188a3f 0x2a2490c5b11241 0xd7470640a98492 0x1ee65a587b886bb))) (q (q (w 0xe1a006c6230019 0xff432a85571912 0x1a34253862508da 0x1b2c533862109c2) (w 0x30562c68c149c1b 0xd726c0c4a31b01 0x26d43bd435d9766 0x360c5800c8ef7)) (q (w 0x13a44f685590d29 0x1b2c3278ddf060e 0x10ec56a45598c7a 0x15662ac8b009bbf) (w 0x18a433486630409 0x1bf40e84e118ef6 0x1b2c58a89db0b0e 0x32ca2acc5590886))))) (q (q (q (q (w 0x18844c146fd82ea 0x9ea4c1c6cb0c9e 0xad213dc1c10c8e 0x1f9270bc6210c5a) (w 0x2b457d47e58a06 0x174c3f2817302de 0x6ec1978e171b26 0x203c16a84e91c22)) (q (w 0x2bec69382b495f7 0x7042a086631cc6 0xd6c2c3880f0c8e 0x156445488b901de) (w 0xd6c4228a511b06 0x156445c80ef1bca 0x150433188749a4f 0x16442cb88b31152))) (q (q (w 0x20b243ac587101e 0xa2445c85970162 0x3846109860c9bcb 0x2b767318add0ce9) (w 0x2d640f289b11055 0x161c2c888b30a82 0x22a4416835b0342 0x349c45c845b1bca)) (q (w 0x17ba077c55901de 0xcd459541e58f2a 0x37c4fc435b8a3a 0x17be21d85348ab3) (w 0x1566580855901dd 0x20b23cac7e50a69 0x198416145598ab2 0x20ae2c38b148587)))) (q (q (q (w 0x156407588410162 0x7424d8c0ef0d96 0x1b2c4d887d71056 0x16440e8482b8ab2) (w 0x20ac36589009363 0x24064c1882b8ab2 0x16c44578c151149 0x6d4480858703a2)) (q (w 0x20ac22d86cb1492 0x95c39d482b8ab2 0x268454b490184b6 0xae42fa83a89307) (w 0x21d46c28d1b1bda 0x164445985971152 0x22e422b80eb0fb6 0x11dc07780df0ab2))) (q (q (w 0xc5a22bc82b108a 0x115c2ac80ef01be 0xc5e46d816081df 0x14ca22bc3f30709) (w 0x3ba2acc4d70a06 0x162c45b40ef967e 0x164c41f482b915a 0x236e2cc8d7e90eb)) (q (w 0x1a424fcc5990ffd 0xa0c4ba4b018c52 0x93c15c49758c62 0x7a416b8dcc9657) (w 0x349e077882083d3 0x1ce26bfc277052d 0xb746f2c18f1762 0x64c40f4e1985ae)))))) (q (q (q (q (q (w 0x120a70ecd290532 0x156456a4e23822e 0x138429c8d6b0fd2 0x2084713c4a70d96) (w 0x14c2714c0ef105a 0x11444ac4e3b8876 0x13bc6524e3f81f6 0x39160218474994b)) (q (w 0x219e332886711e9 0x23d60c481870561 0xa5418c81c71c3d 0x191c16a82ff160a) (w 0x2c160e3820485ff 0x63c1a18b370689 0x2cdc03586e0966f 0x1c9410388311c3f))) (q (q (w 0x2074414881b1b52 0x45c08a8673025a 0x49c40c864711ea 0x16ac56080c09cbb) (w 0x18c4349877b043a 0x23d46d44e678c5a 0x4340b04e698c8e 0x399c1584e73811a)) (q (w 0x4343c381c9013e 0x7d4184809102c2 0x191c3258da912c6 0x5d43d284e10fc6) (w 0x38a407788211036 0x29c0b94e299cba 0x71c70b4e5d8a1a 0x25461a9869112a2)))) (q (q (q (w 0x1a444a881871c2d 0x254469782fe92a3 0x184217fc31f0c8e 0x20624a8c2110412) (w 0x349c36784e105fe 0x27341ab42ff9c52 0xbfc3e249cd86a2 0x7043f983ae85ff)) (q (w 0xc560f98314875f 0x8123f9c92703bd 0x95c70e4d278482 0x399e36581b49c53) (w 0x15f44318bfb1509 0x191c3488b010c5a 0x107c2c24e778382 0x176441b879517fe))) (q (q (w 0x199c70b8bfb1cc6 0x1a4458086950c5a 0x1e5645d880f0c8e 0x363a73cc3091b51) (w 0x1e526c7c1c10c8e 0x1e56077888f09c2 0x26d273dc4370c15 0x7043ca8e839ae2)) (q (w 0x363a3cace67101e 0x704007810d001a 0x1b840358a349d17 0x386643c88b91c32) (w 0x2b0c47b86fd0f75 0x2b0e40786290c62 0x2a1449381f510b1 0x15f44318ac10746))))) (q (q (q (q (w 0x258c745887b1586 0x13840e0864715f6 0x298c6e948599cce 0xad472e85250c62) (w 0x23dc0398e6315ba 0x191c4b18e8b10f6 0x1b04270880f0382 0x28ec3dd888f08ee)) (q (w 0x21640778e670a4b 0x399c360888f08ee 0x2ffc2be485981de 0x216416a85249587) (w 0x14960778e6710b6 0x3a940a180951529 0x434370815d02c2 0x23dc56e48598046))) (q (q (w 0x13cc37e87bb15f7 0x23dc6d44bff901e 0x374e0ba87bb1b53 0x216443d8bff1c32) (w 0x21e445c8115022e 0x1b0446384e1101e 0x3bc733888f12c6 0x2547318e1690b3)) (q (w 0x43458381610d26 0x21ec6e9812697ff 0x7044b1885917fe 0x167c44784e1101e) (w 0x21ea42cc0ef1cce 0x7044b18bff1b52 0x167c2708e67101e 0x223c42c8a3b0f76)))) (q (q (q (w 0x304242cc0ef1cce 0x2c1c0b086930082 0x3a0a6d4c4e1021a 0x399c42d8859101e) (w 0x1e5473388450a4a 0x1b340da452585fe 0x6d44078418836b 0x305a0dac2ff0a4a)) (q (w 0x14961a3812d04aa 0x14923cac25b031d 0x387c449452595a6 0x9ea42cc8611116) (w 0x57c34981670c52 0x6c4110822315a7 0x36a41a2825503be 0x191c15a8ce5061a))) (q (q (w 0x10a43f941b18382 0x23a414b8863031a 0x1fce0e082730c62 0x1fcc27481b110b1) (w 0x149416a82dd00ca 0x49c0968115022e 0x366a0d8c1c101de 0x15a42a8854f07d6)) (q (w 0x185c30d828b1442 0x36e46a18b4487d7 0x1b6c39a85e90dd2 0xb5c1f58b331cda) (w 0x149608b81151a52 0x45c2928e290681 0x5841a4815e8a4b 0x2446a588f70b06)))))))) (q (q (q (q (q (q (w 0x4a40328e63193a 0xca44438b250a4a 0xad45fd8ce5061a 0x191c0e0888b10c2) (w 0xd92194c7f71126 0x1fcc4318ac100f2 0x1fdc1948631050a 0x1e5a194c6470f5e)) (q (w 0x2ffc731896311ee 0x1eca1a4c8170f7e 0x23dc2df859b0a9e 0x9ec31483691b26) (w 0x186c1458a2109e6 0x2c962ca852490b3 0x2d163d987b70f56 0x1a4c06586291585))) (q (q (w 0x191c0ef82230442 0xda2561c2690382 0x2b0c0398d8f12c6 0x2b0e0e084771a96) (w 0x27e460bc5250ffd 0x2b0c73187f11012 0xd241868bfb168a 0x3bc19482b519ca)) (q (w 0x2b4a561c1c10c8e 0xa5a10dc21d0436 0x77c0c6829910b2 0xc344b18da90436) (w 0x15f210dc1c10692 0x86c731818b05da 0x3394561812900ca 0x13a419482b517f6)))) (q (q (q (w 0x86e07786470382 0x1fcc176cac11b1d 0x205a194c6470c62 0x1fc440489f9182e) (w 0x77c0328129136a 0xa641a0818d04aa 0x339410d830d05aa 0x191c0e082b517f6)) (q (w 0x218a10dc4770652 0x37b23f9c36906ca 0x5d410d48599656 0x11ca0d8c8bb0362) (w 0x28b40b583fd029a 0x23a45bf886304a2 0x398c5fd86310c66 0x13840e08309136a))) (q (q (w 0x13843f38e770437 0x23dc3d348639176 0x398c6d4889b0f5a 0x191c15a8ce5061a) (w 0x258c45d87e70382 0x23bc1fe8d0a9587 0x18cc349827b0a46 0x1384561862d0c62)) (q (w 0x5344ac4ac39176 0x9ec128852302d6 0x2acc318863311d2 0x1a2c18489b51cc6) (w 0x13843f381c11586 0x6c441c88631176 0x1c8c49b41b181de 0xa5c13a83ea8e47))))) (q (q (q (q (w 0x18a439143eb8532 0x177c21c860a8e47 0x36a43c6805b0b06 0x1c440e0817912c6) (w 0x4a408a81170db2 0x8740ef8065025a 0x212c0e086930b7e 0x218e077884f09c2)) (q (w 0x15a40948117103d 0xa540ef861700ca 0x1c8c43182d50432 0x81c1f5818d0326) (w 0x214c1868e630b2a 0x191c67282b517f6 0xca442b884b0382 0xb0423b88bb0fd6))) (q (q (w 0x1cbc4338da28e47 0x218e270872f8d82 0x6d40d887231065 0x59406141b185fe) (w 0x57c0a28d9f0a62 0x3a7c0898079011a 0x18b4142829505aa 0x1bf43d78d1f04e6)) (q (w 0x596274859f095a 0x3872391cb450f7d 0x17a411e48e99d4a 0x6e404e88e904ae) (w 0x1b8436d872d0de2 0x14b40638722813b 0x19468581630252 0x8a40ed838702be)))) (q (q (q (w 0xc34731821d0bb2 0x70415586331176 0x1a446d486fd0b3e 0xa5c16a818d0d26) (w 0x347c139862d052a 0x16120dcc4e90b3e 0xe2c1d8833f16b6 0x112c13b8485052a)) (q (w 0x4a40c98069013a 0xc3459283eb024e 0xad437e84151a52 0x1fc440488170ffe) (w 0x159c0dc81890316 0x161c2cf81c10c8e 0x24dc68a41b99176 0xa541c583b1067e))) (q (q (w 0x2742258277090a 0x3872114c4150ace 0x1bc6188823d8676 0x192c23b81b902c9) (w 0x59607781b505fe 0x23dc685852315b9 0x1a443d68c0f036b 0x13843f38da91b26)) (q (w 0x18b43198e8312c6 0x6e63f3859f1a3e 0x1c8e1a18795068d 0x20e437e81b90f4d) (w 0x6c417f80ef02ca 0x35415d82e682cb 0xa5414b844b041e 0x1c4413987490db2)))))) (q (q (q (q (q (w 0x1a403681791a3e 0x19cc093812900d6 0x6d43c641b99096 0x36a46c98691181e) (w 0x18b4319829505aa 0x1fac2cf8d1f04e6 0x12f20dac96309c2 0x197c6a1823b057e)) (q (w 0xf2c3a7835d09a6 0x1b6423f847d0efa 0xdbc1ba83b91cda 0x1ea40368ac90872) (w 0x6e408a8117036a 0x215c42585870ce6 0x218c42f859f10a6 0x1054077884f0fd6))) (q (q (w 0x213c3f5886310be 0x10dc1f841b581de 0x39ea0dcc5c306de 0xaee6a183cb0b86) (w 0x64c59983751299 0x207c2f482ba857f 0xa6413b81910dca 0x33ac3b642e7852a)) (q (w 0xdd624188f30892 0x20ca1f8c3f3070d 0xbfc0d88165036a 0x594658841882cb) (w 0x36c20b2c2ff0c8e 0xcec30b82770ad2 0x15420d8c299052e 0x79c75241b58052)))) (q (q (q (w 0x1b840f3cb370e46 0x366c1ae8d9c88fb 0x17a42e1854b0e76 0x166c67d843915ea) (w 0xb5c19f822906bb 0x1bc40d882e705aa 0x10542cd8d29057e 0xae41948bfa8453)) (q (w 0x1c540bb43298b3e 0x13d467584bd8e8a 0xe4c0338487090a 0x19e20a817b0452) (w 0x120c25d8707027d 0x5dc22580d50e22 0xb5c19f835d013a 0x1bc40d882e70516))) (q (q (w 0xafc694841502f6 0x10e425e409d8b36 0x12141dc84f519d6 0x19c04e8393090e) (w 0x1a5c20a83290fa6 0x1f5c0bd856708ee 0x3bc3e784e10382 0x120a033ce7d0b36)) (q (w 0x112c13b80d51bb6 0x105417386e105ae 0x2762cd82bf0e1a 0x121427a8ceb0ed1) (w 0x1f4c04e8393090e 0x11dc20a81e70652 0x19c34b87d702f6 0x2d417f81650f8e))))) (w 0x19e0b287c90ce6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,14563614787),(4,15906668685),(5,16510263462),(6,1139535515059798164),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(22,106115489062961),(26,936845489248256133),(31,98967322140813),(36,7231862348606625349765),(39,161631296610313),(51,5132021616057103316928063447678996),(55,140750441750690),(64,92369178460297),(65,92919940604008),(69,815244452360446056),(78,4516073786251570644655446506733303296736526342),(80,490925348289396781),(84,9076838540038198648975),(88,6235476935654773530676),(89,8449424029661579591814),(94,69825901084731),(102,1139537162515325030),(110,14429888659),(119,16979255381),(145,125906229469332),(158,17114833077),(163,1126021967399051411),(178,76473081297118850762088468),(189,548888),(190,16846340286),(191,1071984270167023791),(192,2150158270771006118245676664365100),(193,1153060607324954812),(199,14905541226988472623148),(202,1315079681447600132),(203,1315106069726666756),(210,12148121733),(214,810742502202318980),(215,8412530547011919970436),(218,3837377684772436910085),(219,161631296610310),(220,55531511848972),(222,1040433780048076967),(226,12752117895),(229,1035923583082487942),(232,761166618121920597),(233,70126147164355526415679568),(236,37480611536681379645997122),(242,311994441502579288907440308268),(243,14905541226988472541216),(244,247607957531442167461877792774),(246,4612176961917619044372),(248,4686022493804511608892),(249,1806001728584532012),(253,16980476097),(256,633901772789642008872724218000),(257,4685968447862754435142),(258,102266259734690),(269,633901773232535024869479620770),(274,14905541237436584566837),(279,57179973738535),(281,31435871794158843363450912),(283,69825297277007),(284,486445939729899537),(286,17614319630947836689455665590504161286),(289,62871226944396526168932488),(291,16510263471),(294,999917878961578119),(316,15089819494548301324294),(317,9371990951566763606185),(320,1148557009912176828),(326,11342733414),(333,5131922579947303091869184766943368),(341,1556646),(345,16510337205),(348,1144041314314469545),(349,8275537588309231237136124054454338),(350,10939957300),(351,468429890140667909),(352,139101106847808),(353,4685752250888431747098),(355,9298023808193998979227),(359,1108009767241474203),(360,68727664451629),(361,869290946894045346),(370,103915861745684),(371,1416241617112281731395045071988148428433571844),(372,37480611392548597437677612),(373,468425493705179204),(374,74357498236005668575584393),(375,1153060605781156002),(381,1153027620096778402),(382,140200685936802),(383,76473081297127651217694740),(389,1148553160883421371),(394,4649056922773817245740),(395,8117454704924431646864),(396,106115691282594),(397,1148524020670759074),(402,69825297276990),(404,76775312972732980160536596),(406,1148517422460141730),(420,345768926251974324475483005514697197731856),(421,77682560577616235778588834),(423,1153060605781328048),(428,80273342496835),(429,1148555360443424943),(430,11602018585695059858599567592220459127327076687889),(431,32039670540121858879045636),(432,213861857525859),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(442,262473817173825629575635451908),(443,572024230133956655),(444,32039855016569794759639046),(445,11953940565911115702276),(450,116561924366468),(451,125358017388676),(452,125358554259588),(460,778588559638017498237469815589420960975137847291685273604),(462,12027736550504854511622),(467,126458200178887),(468,117661570228358),(469,126457663250566),(471,141303956168873),(481,191323345494095),(485,15053020595190753755202),(487,923326993851793540),(489,14497259673),(490,932334193106534532),(492,752161617890566214),(493,986377388634980484),(494,69827377856572),(495,119860593524899),(501,172881056776401578538991473013161841688596),(503,1207024626471903236),(504,125358352932996),(509,1153060606586691772),(521,3910998008641085620268),(522,8523538511),(524,139101174309026),(525,569506823791909711975434346548),(526,10810269458237556883522),(555,116562259910788),(556,981902380739747986),(574,2576128482901764983538916796710916),(582,4685968447862754295870),(584,122060287959238),(587,3285287),(594,140754200223897),(602,1153061709319823535),(603,52232909922324),(609,1126021967331868826),(622,139104060399804),(655,32946955232168386186657838),(658,1416241617112281731391418257644823593080774676),(671,16913375373),(674,74357498236005666159640711),(675,4501496501875354517541),(676,3726688205987186515988),(684,140754468692184),(692,69827176153135),(703,71939646596776409890603142),(705,1071984270166769830),(726,90718098726997),(731,855744409320087622),(732,17114833112),(733,2576175541549732102269993134604348),(734,57180980633668),(743,9334912788343341523106),(744,13429788191944442740780),(749,130307430383788),(750,138554371571884),(759,1153043565163176081),(764,139654017630414),(765,139654017630382),(766,131407076245678),(767,139654017433774),(795,1153061709319971006),(808,140204713124056),(817,9335097462319832473769),(824,1144052860663316666),(826,122057469034658),(828,1153060605781319842),(844,1076486769678467226),(846,2150158273491163044394182490865668),(852,1157563659545428159),(860,1153061708313116862),(861,1135032458745126981),(865,74357498236005668575559814),(874,1751936540138848260),(875,12953551024),(876,1769950938648330244),(877,1787965337157812228),(878,414377898519330836),(879,1751958533056086060),(880,1823994134176776196),(881,3318039),(882,1842008532686258180),(883,117110136324243),(884,572016533283807279),(886,3219725),(887,3318029),(890,3252501),(891,3318037),(892,69825968529495),(893,3186967),(894,35735805788177),(895,495453140528185407),(896,468422195505823751),(897,262470492037476332793191841836),(898,572024227247915055),(900,468429891953074246),(901,14899929301),(902,3318043),(907,3318049),(908,127006345150633),(910,3219749),(911,3252517),(914,17114136700),(916,3252519),(917,141303955292224),(919,1148557008704340130),(920,1769972931565568044),(921,97867675975782),(922,1783483730447679532),(923,981901280825409620),(924,1819512527466643500),(925,1842030525603495980),(926,3285297),(927,135251877028006),(928,14352044320389790793794),(929,14499618272979467206722),(931,17614197983535865760865219207527497748),(933,37480611406061045989883948),(934,8449500604049652498496),(936,76775349875236576998113449),(938,1116971880478351369),(939,554003234286264358),(941,3219781),(942,3252549),(943,3318085),(946,3318087),(948,14942340130748496445506),(949,218259904036963),(950,14610298737421724516418),(951,136354274590840),(952,5704802357),(953,3318109),(956,37480611536681379444654146),(957,9335178527112722497698),(961,80273342496875),(963,92368775725188),(964,1026900988382969956),(965,954843394345042004),(966,864771401797632064),(967,121504424362044),(969,1134987379439861884),(971,1143994578694602878),(972,963850593599782998),(973,1035908187637710950),(974,684627416702812184),(976,139102651064468),(977,15503704236),(982,810728206269186100),(988,4575260956874259316784),(992,572014334193680422),(997,544996034964398118),(998,1117012568382251128),(1004,11342651525),(1008,118761685950612),(1010,136354408792184),(1012,9445872495206566863053),(1014,9224493560170953719986),(1015,1031448572636463213),(1017,70126220694607953212260484),(1018,118209446748295),(1020,15053034108739421585474),(1022,69825901404230),(1024,68726255263761),(1026,140754602918104),(1027,544994935452770340),(1029,468430992672546863),(1030,68726255427661),(1032,98964503232564),(1034,77380661434351023514378446),(1039,2150098844208105591415719610859524),(1045,9371981942711529709673),(1051,1117012568181407864),(1057,468418345805676589),(1062,1044962122311188646),(1068,1144041314314608809),(1073,1148557008704282786),(1075,1153061709319733421),(1077,9445872513899271258316),(1079,9445872501803837989012),(1080,8523395679932774629508),(1081,119989023840511190087385094),(1082,1035926878462746676),(1083,959359089875525766),(1085,1116972980930379896),(1087,139101174251665),(1089,1035926876180766772),(1094,57180980633648),(1101,35738288857105),(1107,140204712952028),(1112,262470492369517728866528059396),(1117,2089213),(1119,9335043388884110295188),(1121,1148557009710989502),(1125,56631157776466),(1126,1139548160517644476),(1127,81920394960978),(1128,69827377741886),(1129,77380403040316905036644437),(1130,563009333223923780),(1131,106115557040290),(1132,7674777876003038544008),(1133,126459139006569),(1134,382838957635182617),(1135,1040449722765156487),(1136,9408812373322977894598),(1137,77380403031306407113261208),(1138,292766964148117536),(1139,15503630505),(1140,8194355953691415560143200380420102),(1141,69827176489022),(1142,1153061708313116883),(1143,122609238179892),(1144,51682885394454),(1145,14647138180723541983236),(1146,2015395),(1147,95119098388615),(1148,1148539965267435730),(1149,103366240919692),(1150,495453140528439366),(1151,140204712829121),(1152,1842030526073356337),(1153,12950091770787864870978),(1154,120956212314173),(1155,140752388268240),(1156,544996034964226096),(1157,54432134520902),(1158,2089126),(1159,2089138),(1160,1049444274347475008),(1161,14429962418),(1162,69827377872990),(1163,135254360342681),(1164,140200686108848),(1165,572017632124526662),(1166,441403896880578610),(1167,69827377872958),(1168,33551491928950896100589612),(1169,2089141),(1170,572024779621326918),(1171,139654017433777),(1172,17114833084),(1173,139100368961689),(1174,135802303979668),(1175,8560158547195238596744),(1176,9445872502353861918882),(1177,136905774579798),(1178,17181909207),(1179,9261305965378909757502),(1180,17181909208),(1181,12617949331),(1182,117110606307475),(1183,16510238783),(1184,990910679707459732),(1185,17114316978),(1186,12752068743),(1187,12953395335),(1188,14429864102),(1189,891805644482478215),(1191,140754468692149),(1192,57179973722149),(1193,140202229817554),(1194,84122639433780),(1195,69825901346878),(1196,1139529467276443796),(1197,12617949332),(1198,105015844151461),(1199,1026904286045216792),(1200,14094074003),(1201,1745043),(1202,118758598451335),(1203,16980287669),(1204,12752117929),(1205,140200551743650),(1206,990909029164671124),(1207,66498779274588898083504276),(1208,122602459422802),(1209,1108004270018969779),(1210,77077581330112742876848290),(1211,1728678),(1212,9335052421375286984858),(1213,17114218662),(1214,16510140467),(1215,382843355748802580),(1216,17114800344),(1217,9334867748498441519252),(1218,1153040265822920901),(1219,1761443),(1220,10847153946333888954391),(1221,563005484933062709),(1222,118757524668425),(1223,69827377725500),(1224,4612140928723359014937),(1225,572025878327337013),(1226,1153060609606770876),(1227,108308875313222),(1228,9445881522749001547998),(1229,76773025234156882953797758),(1230,9297920205609078169724),(1231,9298203974172413624516),(1232,1139514621721690274),(1233,563017030878896181),(1234,563007134804443172),(1235,103912238432364),(1236,12148048020),(1237,55531511914578),(1238,16980336855),(1239,1126021967399051474),(1240,761166618054811733),(1241,55531042111558),(1242,139100905914530),(1243,626464158473250091408106291333),(1244,486445941139333188),(1245,3984965149814021595204),(1246,135252078248084),(1247,1126026915603955899),(1248,1108009767845683387),(1249,16980025491),(1250,130307027828941),(1251,16980025477),(1252,69827377856604),(1253,9335160511064878760114),(1254,9445872497404247769250),(1255,563000534983155748),(1256,1026926273861558336),(1257,1148555905367113890),(1258,562985691106377760),(1259,68727664549933),(1260,140750441808034),(1261,140754200338601),(1262,68727664844892),(1263,69827377799260),(1264,77380587498735597860126882),(1265,9445872513899271258328),(1266,1026919676791791668),(1267,563017029335531597),(1268,97311141642272),(1269,1035926878865449012),(1270,12617949348),(1271,8412526014272146997300),(1272,105011884277870),(1273,120958897053836),(1274,382843355748802585),(1275,7674714822309720457352),(1276,125355265302633),(1277,125906699329709),(1278,9076694398458353827972),(1279,4612100396326712680473),(1280,58035080926042198874169369),(1281,4612172464368527114300),(1282,869298644079460514),(1283,103915996954786),(1284,8560320698774942154901),(1285,68725651431484),(1286,140202498285778),(1287,8560320698774472466596),(1288,756695457309204614),(1289,35738288914449),(1290,99517749108884),(1291,382835108740366361),(1292,1126004373065261234),(1293,92368640614409),(1294,77380587552798587014054061),(1295,108307600261140),(1296,69825297104947),(1297,106115624206397),(1298,563017031013433421),(1299,414379000178581529),(1300,572025878461669447),(1301,127006479278144),(1302,13691838654),(1303,986383987449807003),(1304,8560320698775009263749),(1305,109408185655376),(1306,238708374114467845),(1307,120958896734355),(1308,562985691106246673),(1309,35738154639377),(1310,936845491127328910),(1311,563000534983155732),(1312,161085299392611),(1313,16510337075),(1314,572014334193713239),(1315,563007134804353069),(1316,9445854487954815623337),(1317,135254830145749),(1318,14899372174),(1319,106115557081250),(1320,55531176370196),(1321,120960776331472),(1322,1044961022799618212),(1323,125906699329705),(1324,990910679572709445),(1325,990910679707410631),(1326,4058752127208035762198),(1327,563009333223759925),(1328,57179302404104),(1329,936844941103079560),(1330,69827176489054),(1331,140754200477909),(1332,136905708183745),(1333,990895283725566097),(1334,9445809432165856116880),(1335,16711868609),(1336,9076770979996205965510),(1337,1108005919353659590),(1338,118761685827731),(1339,140204511518913),(1340,117661570228367),(1341,1153061709118619838),(1342,8412580035474758303764),(1343,495453140528439334),(1344,1153058409308422313),(1345,21103644603738430964414118423249166382),(1346,139654017376430),(1347,990895283725705364),(1348,5192928284428498065595135123718168),(1349,1148539965200285894),(1350,752161617890566242),(1351,118758464233607),(1352,16712007873),(1353,117110136447109),(1354,102266125434927),(1355,846776247426293908),(1356,140752186966231),(1357,68727664844860),(1358,9076870067985174544455),(1359,9076838540034976899143),(1360,563007134804508708),(1361,563007134804615245),(1362,14496768133),(1363,136904701681880),(1364,999903583565627533),(1365,1153056757490532527),(1366,140750441693329),(1367,1071953480082833553),(1368,37782953658532082238308398),(1369,76473265994280558356955298),(1370,56631157776406),(1371,139105000169660),(1372,140200686010534),(1373,103366240018453),(1374,14832746643),(1375,56630687973398),(1376,9076843046387410083975),(1378,8560320698771720708229),(1379,131407545172048),(1380,57179168186376),(1381,224308828561485),(1382,8781690634858913120422),(1383,17114341538),(1384,8412526015370383376436),(1386,119860593524904),(1387,135251876716679),(1388,15503605895),(1389,495453140528324646),(1390,122057334734993),(1391,1031423832416747653),(1392,135255970693295),(1393,69825900970001),(1394,15503704245),(1395,131407076245671),(1396,69825968529502),(1397,572023680378134576),(1398,9408965512753543889007),(1399,135251876954175),(1400,1818799),(1401,1153060609472340088),(1402,66527701630993),(1403,140199880655010),(1404,130307430121613),(1405,999892036881621127),(1406,572014334193623078),(1407,1153027619291496610),(1408,1153060608063275196),(1409,83572548050968),(1410,1040433780048060578),(1411,1067478470777864340),(1412,7969952822021810364549),(1413,1581222),(1414,70126147164342885991891080),(1415,1130533264211607716),(1416,68916557090809215412502669),(1417,16711663797),(1418,17181909224),(1419,314474552821487180411505754172),(1420,69825901404198),(1421,59380607868976),(1422,1144039658134085701),(1423,9445872501804106219668),(1424,99517144924293),(1425,1144039658134380649),(1427,1135032458745421929),(1428,950352440980553860),(1430,67623992074276),(1431,76170886956420412948971652),(1432,544757998046166471821327204422),(1434,103366241173637),(1436,37782916828106975730901013),(1437,8560329703775375245478),(1438,91267988955239),(1439,8120885333),(1440,9335079442971306139816),(1441,869296994543485073),(1443,7822234720708013883476),(1444,127006345150630),(1445,7181500464),(1446,124804368728071),(1447,3173137230899041058820),(1448,50583642480660),(1449,9408979013656687059092),(1450,9445881522747390746814),(1451,1139542110183596194),(1452,1040457421158785193),(1454,122058542555271),(1455,74356907868128913900126270),(1456,69827377815614),(1457,8117540287063797440645),(1458,69825968529475),(1459,468430992873914404),(1460,981897982156210240),(1461,936845489248206981),(1462,1144034165945630846),(1463,140204712902849),(1464,391859898503315476),(1465,130299510718544),(1466,140754468716760),(1467,7181500496),(1468,1148557009711120606),(1469,59380608000079),(1470,572016533284118608),(1471,1153060608667254963),(1472,138553766772803),(1473,16912310332),(1474,69827377799228),(1475,9298185950421410545724),(1476,8412706206641659805877),(1477,8389484636),(1478,118761685901510),(1479,68725651284027),(1480,69827176046639),(1481,140204511641822),(1482,60480119504941),(1483,1148557008704356559),(1484,58830852235300),(1485,9408911461862038323398),(1486,563000535318634528),(1487,4612154448320146350157),(1488,4612172464368527310916),(1489,995408781038223412),(1490,468418346409467921),(1491,47833453633555),(1492,468430992672809039),(1493,486445941273698372),(1494,1139532215585505332),(1495,468429892825489444),(1496,69825297104943),(1497,8523702366),(1498,69825297129531),(1499,56630687506451),(1500,990910129817288852),(1501,9445872513899271258321),(1502,77380403040316905037136024),(1503,572025876515348512),(1504,108312969494662),(1505,68916630846242718391238756),(1506,1026940575633997924),(1507,76170185763930494244798588),(1508,990909030104334517),(1509,105011884277854),(1510,58830852235332),(1511,69826370846779),(1512,563007134804647996),(1513,981902380337037398),(1514,9408947493957323702462),(1515,122060287959250),(1516,50583642480708),(1517,9335115471767049961634),(1518,14295728309),(1519,14295769269),(1520,8412688192243149996164),(1521,108308875231240),(1522,1026940575633998021),(1523,1121517267924459668),(1524,12617949347),(1525,1108007568553951303),(1526,122060287959206),(1527,4612154448319676424245),(1528,77380661420849021262217422),(1529,1153058408704376985),(1530,4612172442925298786324),(1531,990904630581035153),(1532,936845491261546636),(1533,15503605935),(1534,959366238379032738),(1535,626466576767647215479982145669),(1536,1842000837849948164),(1537,121509860868160),(1538,959370086871089316),(1539,563007134804754509),(1540,495453140528414807),(1541,1787957642321502212),(1542,77380587624852331955912856),(1544,1130524467044843668),(1545,807168341448901064183173906457),(1546,60480052568151),(1548,468430992672694351),(1549,7084310912915574169664),(1550,68725651497020),(1551,1148538315999994054),(1552,563009331411722260),(1553,131407277514886),(1554,2535563671855448907461402672087084),(1555,47830433693703),(1556,69827377815646),(1557,139104933036248),(1558,572025879065829424),(1559,9445881522748464136354),(1560,16980582553),(1561,1139529467276329108),(1562,1121531562515169449),(1563,139654688727209),(1564,563007134804508732),(1565,468429892288561160),(1566,9076834030941080535177),(1567,851279296895164548),(1568,17114800281),(1569,69825901109265),(1570,4612154448318535573557),(1571,125355600846953),(1572,77380587377136757714043042),(1573,66527366406229),(1574,68915007406661793318207588),(1575,118757524643975),(1576,6913015887),(1577,126455112474729),(1578,1148557008704356527),(1579,76473782494107423842148514),(1580,21103644601263457986108502108830941228),(1581,92369245610118),(1582,56631157776469),(1583,1121526065091354820),(1584,99517077823622),(1585,1153061707239137442),(1586,140754200355045),(1587,139102651064516),(1588,2150168177918503742550628370685956),(1589,468429893161099300),(1590,15503532179),(1591,120960709206164),(1592,57179168251921),(1593,1035925232349929606),(1594,1153060608667197628),(1595,55531042127892),(1596,57179302469649),(1597,15369412781),(1598,3984965149813551693844),(1599,59380540940324),(1600,1153058409174204585),(1601,1044962122512343215),(1602,9150233644881338966041),(1603,423386199231766547),(1604,990910679573217413),(1605,131406539243695),(1606,42540326447457316186207768835021832217),(1607,14026743875),(1608,1153060609606779073),(1609,66527702065219),(1610,9408915964910768808070),(1611,9408965512754081022142),(1612,140202162692249),(1613,122060556402769),(1615,5839020054),(1616,972868239490187397),(1617,1040450275608510662),(1618,1153060608667197633),(1619,77078097838972647616594086),(1620,68726724984891),(1621,71335183677961894102401192),(1622,1153027620231151665),(1623,16980025497),(1624,16510361763),(1625,17593863929873),(1626,1153043564894740625),(1627,1108004270019068111),(1628,16711360660),(1629,136904097587413),(1630,92919001415825),(1631,1153058409308528856),(1632,972894631594926228),(1633,38085074455495893286748226),(1634,2089190),(1635,1076417492459208774),(1636,136904768495769),(1637,140204444549336),(1638,17114800360),(1639,999917878962151559),(1640,8523669571),(1641,16712007895),(1642,70126147164364328817426564),(1643,6308945987),(1644,69827377815591),(1645,81917643235378),(1646,1139529467276443801),(1647,139102651064473),(1648,138003609223383),(1649,9371513495230343659596),(1650,1144041314314502313),(1651,140202498195649),(1652,990910679572709523),(1653,6778675277),(1654,88255274473445787856699396),(1655,139102919516314),(1656,6979870728),(1657,1153061706366836926),(1658,140202431144134),(1659,122060287901901),(1660,990904630581084305),(1661,60480119382033),(1662,138554371571901),(1663,1108007568822436055),(1664,562985691106394148),(1665,1062977070777794597),(1666,1918569481602930360324),(1667,544994935452770371),(1668,118210252128422),(1669,1139529467276443844),(1670,16510140563),(1671,16712007896),(1672,9371977409427974414438),(1673,572025878931316789),(1674,76473782453557429170470960),(1675,140752388325457),(1676,140204713017557),(1677,127008962560169),(1678,10268770325),(1679,15503605929),(1680,3136216737647807332357),(1681,140204511707358),(1682,97311141642300),(1683,860289795288826018),(1684,454899300049461268),(1685,136900741767330),(1686,2150158270771006118243477641109550),(1687,16510337187),(1688,563017030610559046),(1689,544996034964373574),(1690,117110136520868),(1691,69825901404247),(1692,14295670948),(1693,76775866388575340004229286),(1694,837766848812695697),(1695,981897982155882520),(1696,140204712812734),(1697,69826371084375),(1698,77380587633858430155210914),(1699,7969952822025031721107),(1700,2576128482901765028581510140182532),(1702,122060220711065),(1703,8449626711987856973988),(1704,170158797597617918186886011465999340421166),(1705,16040902799),(1706,1153059509826494639),(1707,118759403757715),(1708,990910679572062229),(1709,16711360533),(1710,125906229338245),(1711,118761685459079),(1712,117108257226888),(1713,116010624778388),(1714,17114521813),(1715,1153060608197116066),(1716,121504558719036),(1717,140752254075087),(1718,563007134804705316),(1719,35738154803232),(1720,1433769),(1721,68726389776420),(1722,76473782525632611971645460),(1723,490949539357368390),(1724,3984965138267337367585),(1725,17114800343),(1726,122604070322279),(1727,29139474219027),(1728,127008022741145),(1729,136354877866089),(1730,92919001415815),(1731,1148555359436914863),(1732,68726725025851),(1733,118761551708308),(1734,1139532215585603648),(1736,1148557009912447198),(1737,139105000063164),(1738,140202162667718),(1739,140204511772865),(1740,563017029805154349),(1741,2576128491667288936085707345477676),(1743,119860794368133),(1744,130857454854310),(1746,1116976830227726456),(1747,12876304794493026664514),(1748,1139536064346030213),(1749,2435177404754204606468),(1750,454899300049502253),(1751,136904701575337),(1753,1153060609606852813),(1754,108099036849946628),(1755,3910970977696532979718),(1757,16980582615),(1758,136904567357609),(1759,77380587498742194661343394),(1760,122060287959187),(1761,130306893258900),(1762,8191327264454321799303),(1763,1728702),(1764,32039965719555534293139522),(1765,67103352950438942177542276),(1766,247607957346947703477347958790),(1767,572024230133956687),(1768,74357719601440902302318798),(1770,9076843046387410583687),(1771,4685941421315644186672),(1772,8560329705974398263431),(1774,1148545463832322223),(1775,981899631423455377),(1776,116561924366485),(1777,9076870068535266394247),(1778,122106193731505510781763628),(1779,382835107062530056),(1780,126457663250575),(1781,14647106646730057334788),(1782,130857387729065),(1783,117661570228361),(1784,135252883685548),(1785,4685968447862754435134),(1786,257522661627091300586346299396),(1787,12147957896),(1788,139102651064453),(1789,7181320242),(1790,572014334193623102),(1791,16510263444),(1792,59380607868999),(1793,126457663250599),(1794,1139536063003697252),(1795,495453140528324659),(1796,140203706032318),(1797,468430991934488644),(1798,16980582613),(1799,1121515618052923526),(1800,495453137709432877),(1801,891803995416363143),(1802,69825297096763),(1803,16845881510),(1805,139103522766948),(1806,2150185501824687082370019671310342),(1808,1035941177348726927),(1809,423386199231766535),(1810,135252682383526),(1811,139104932765864),(1813,1035949973911953598),(1814,140200484683942),(1815,1148515773058433088),(1816,1319612968828518444),(1817,68726725238869),(1818,140754468946156),(1819,17181958394),(1820,98410317652004),(1821,999920078052515985),(1822,563007134938996821),(1823,139102718173331),(1824,495453140528382039),(1825,119688268305299409180672066),(1826,8117540287062857785477),(1827,88255422209552704338296836),(1828,17614096554156082120614521895129235460),(1829,68723436593188),(1830,247613398103503846055725809668),(1831,454910295635566617),(1832,120960709206224),(1833,14430150864),(1834,21103644603738431038246131261432184836),(1835,68726255476821),(1836,69825901322327),(1837,25994340330651076257693700),(1838,13893091473),(1839,69826370871355),(1840,1148557008704356514),(1841,12819202210),(1842,563017030879060045),(1843,139104932913321),(1844,1892524),(1845,68726725271643),(1846,15089828501747556081668),(1847,68726724976693),(1848,1153061709118423233),(1849,990909028627521669),(1850,106115624304689),(1852,139103724609698),(1855,2089123),(1856,1035947774888738918),(1858,140203236147366),(1859,14905446625006944878609),(1860,17114341539),(1865,981897982156111924),(1866,792729751416569992),(1867,468418346409402375),(1868,12953387134),(1869,12148039828),(1870,140754602696892),(1871,76473782489603824013181073),(1873,38085074455497542554189890),(1874,14905446628856040955950),(1875,972870438513442961),(1878,140204712976546),(1879,8449419526606472929332),(1880,815235105438089240),(1882,95669055668379),(1883,9335043388883439091857),(1886,17114341545),(1887,140191759507476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2715724 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23dc1418a950e61 0x5dc3ce8d1f0e22 0xd744b18bff0f3e 0xb5c19d833f07d6) (w 0x1f5c3e1817b05aa 0x166c07787cf0382 0x1a5c19487d31a52 0x13d41cc40b588ee)) (q (w 0x1c04240836f0a96 0xa64173861d00aa 0x166c15f8415052a 0x1f4c05a81b19a52) (w 0x1f5c0bd84770652 0x3bc3e784e10d2e 0x1da421b8708816b 0x384a114c47f09ea))) (q (q (w 0x1a6c2a3428b80e6 0x33ec12e8a130c22 0xe2c145879f1606 0x9dc14b82290902) (w 0x1e7402581190896 0x6c416a896317fe 0x5ec23b83290fa6 0x1f3c27081c10f86)) (q (w 0x10542cd869701de 0x2d43eb81e70dc6 0x2d60b287c705fe 0x19c05a88630fbd) (w 0x1f2407787cf0f86 0xcfc68a406782ca 0x9d414a40b585aa 0xca63e184188363)))) (q (q (q (w 0xc942ef8a9d0901 0xca4033435d8d4e 0x1f6a033c2ff02ca 0xbfc0b280671cce) (w 0x59607d87ac80cf 0x2f6c0a18cf90bb5 0xbfe1348263040a 0x1cda194c0fb146d)) (q (w 0x239414c43998876 0x367c1c343eb85ba 0x12ee1f9841f087e 0x6f45f284230b09) (w 0x14d418483f30976 0x18ac3338473163e 0x2c7c5dd82f50c52 0x191c25dc4e10a6a))) (q (q (w 0x134e00d83a8897b 0x6f41be8581083e 0x18ac334866708e6 0x151e2cf85410c42) (w 0x86e407859f0435 0x9ee2cf854104f5 0x78a2a8c59b0c15 0x9542c1857f00b6)) (q (w 0x166c2a886110bbe 0x16fc17a81bd0436 0x10cc2a386910d1a 0x13842a08a1d0a6a) (w 0x10a4269421b8b3e 0x6f41be85810afa 0x18ac334866708e6 0x134e2cf85410c42))))) (q (q (q (q (w 0x37c23b821b0979 0x2d2210dc4f300ce 0x151e32b8bcb0c5a 0x189431981670569) (w 0xff4202847302b6 0x6f42a3868d10d6 0x12f458f830905ea 0x246a0dec0df09c2)) (q (w 0x346c6f6838b0bbe 0x6f603381bd05eb 0x6f225ec4e109a5 0x377c04c41bd8436) (w 0x31d42ea853502c2 0x2fec6b3409989c2 0x39a210dc62d0fc6 0x138458f84d38612))) (q (q (w 0x134c348457f81be 0xd8a10dc4e10436 0xdf41ef801b003e 0x86c2bf44d38706) (w 0x2fea0dec1bd00ce 0x26d447183f716fe 0x151c39b8db3163e 0x3034279850d0a06)) (q (w 0x70407787f708ee 0x3bc0de84e91042 0x11f20dec06701be 0x3840738117023e) (w 0xee41b7869c8437 0x1a4370457f8776 0x304234dc1e70256 0x25c6c9869d870e)))) (q (q (q (w 0x22fc6d48b0702c2 0xecc2a846f1936a 0x16bc2d888a5179a 0x154603486e103ce) (w 0x37ec452828f1731 0x1544095847b0436 0x327a147c0e101ce 0xa3c23dccf10242)) (q (w 0x340548172851f 0x4ac64f85508e03 0x484678821a8aa3 0x154607080e70aa2) (w 0x18cc0b9852312b1 0x1bc2054cbfb0152 0x2164378470795e2 0x39a4155828d03ea))) (q (q (w 0x13a434b80df0ace 0x1a423e428d8382 0xa34033447d824a 0x2ac0e48062851b) (w 0x134c1b180810746 0xca423980950122 0x22fc315866702c2 0x1c1c578877b136a)) (q (w 0x134c5fd86f080c7 0x140c4ac84750c66 0x20603185230a1a 0x19c27480df0fc6) (w 0x15fa0dec28d037a 0x10cc443828f024a 0x13cc27a853104f6 0x218407080e70d2e)))))) (q (q (q (q (q (w 0xa3620a859b1116 0xa3417a8375110d 0x39c23b84ad082a 0x222c430888f0436) (w 0x208403380ef09d2 0x6f607781bd109e 0xa363238cb105dd 0x264213842d0af5)) (q (w 0x2c7c26983830aae 0x18ac333847307f6 0x13bc65286911602 0x37c323828d0602) (w 0xbea04cc1bd00ce 0x26418088210fee 0x6f436781bd01de 0x6f63ac837a8133))) (q (q (w 0x58404681410f15 0x9ec25d428d82ba 0x18cc5fd428f8c8e 0x1bc434683fd08e6) (w 0x13cc47782f50a8e 0x1f9c34b81c1051e 0x2064077883909c2 0xbee04c806701be)) (q (w 0x9ec378832f0e01 0x1f9c0e084e10c8e 0x7d455944bb81be 0x256437883fd0c66) (w 0x148c47782f51866 0x37c23b84bb09e6 0x20e427087e70d2e 0x37c270808101de)))) (q (q (q (w 0x1f9c077883900ce 0x26ba040c2fb0132 0x2662778667089e 0xbd618086cf1399) (w 0xbee2d083af1629 0x21ba1d7ce670101 0x12ee36584a7197e 0x2084040806701be)) (q (w 0x1cda040c3af01de 0x22ec40b43af932a 0x3a7c049869c8a8f 0x155e27781611ce6) (w 0x1a762778e79163d 0x167c33184bd1b65 0x14342818b6d0d3a 0x13bc0e0828f001a))) (q (q (w 0xcbc054428f902e 0xae437840a98c8e 0x704147800d0152 0x22ec27788171062) (w 0x20403380df08ee 0x224c25685b88153 0x20407784770152 0x12f60a3801e851f)) (q (w 0x14762f8851d1b21 0x14744da8281075d 0x1afc33287f7096a 0x20407780a91126) (w 0x147c3064081851e 0xc44187833d0d3e 0x1f0c20c87c48153 0x10e474b42818f92))))) (q (q (q (q (w 0x1c4c1c98177051f 0x3c437986f50daa 0x138403143af82f6 0x94c16a8d2480c7) (w 0x176c05685f51b26 0xb0a056c1f51a7e 0xf843b48d9b1d4a 0x8b41978937015a)) (q (w 0x1f4c37880a91b5a 0x26403181c104f6 0x121427984f50716 0x9dc06880cf0906) (w 0x5ec03380df0896 0x1f3c27087d70f86 0x1f7c20a859b01de 0x2b604087c70fb6))) (q (q (w 0x13d422481190905 0x1c4438787430df6 0xeec564843702ee 0xebc0008031004a) (w 0x5ec03380ef015a 0x1f7c20a859b0fae 0x1f22056c0810fb6 0x13843e180ad05ea)) (q (w 0x2b604080ef0f9e 0x36b4308825d010d 0x1f4c21b81b90b86 0x18c13d8769099e) (w 0x33c24184f309ea 0x37c078844b04ee 0x10542cd87c302f6 0x79c3b986f70dde)))) (q (q (q (w 0x19cc05687df0fae 0x1f1c07787cf0fb6 0x120a031c08100ce 0x1da4043c4f50892) (w 0x9408c83bb086e 0x18c00180010062 0x10542cd817b00ce 0x2b43eb81e70dc6)) (q (w 0x2043e387db0fbe 0x1f3a000c0810502 0x406f80ef0976 0x218a000c08100ce) (w 0x3bc04087cf0f86 0x197c62c40018002 0xcec21b86a5064a 0x2012c59b016a))) (q (q (w 0x12a409a40638206 0x20612e87a480cf 0x18e03180670001 0x27a2056c09f0185) (w 0x27411481db004a 0x1ba414b88e9031a 0x361403a85bf01be 0x1e2c18686930096)) (q (w 0x1f6415582730c5a 0x222c08e817b1a3e 0x70407782dd05aa 0x221c20a859b18da) (w 0x224c0e082ab10b2 0x223c274882101de 0x1ec3c5402581de 0xa5406f8d850262))))))) (q (q (q (q (q (q (w 0x20846368d1f04e6 0x40318839004a 0x1fdc20c402581de 0x94427882101de) (w 0x2082012c0ef00c6 0x18c01284ab1b5e 0x11b2012c00101de 0x66414e409d889e)) (q (w 0x3c6227863481a3 0x46633283351a89 0x32420dcccb30f49 0x30543ea422989de) (w 0xa061b38d0a84f7 0xb0e254844f19b9 0x229a19ac4a91ad5 0x199c11443af89c2))) (q (q (w 0xcd429c87e9106e 0xd9a114c4e10952 0x164441344b587be 0x133e2858b968977) (w 0x232a28ec1b31c2d 0x2d222dcca650c2a 0x2fa43f3469d8392 0x1bbe11d83148dc7)) (q (w 0x1bce5c48b1102c1 0x1bd62778b071199 0xe5e2f1839711f9 0x183237bcbb31181) (w 0x1b6c389470195da 0x1c2636a87588e0f 0xe4430c8989090d 0xe341ba47159196)))) (q (q (q (w 0x1d164b388488e47 0xee41da802906f5 0x21604281608e93 0x1d3e07380e10dc9) (w 0x64e51a81930369 0x15340c6836b12dd 0x14f434985bf100e 0x1d6600087d4836b)) (q (w 0x1df61fb83f30ab9 0x260a3cac58f0fa9 0x2a4c0dd81bf1786 0x201e27985b88f3b) (w 0x80a392c6730e49 0xe4439288310bc2 0x39b43b042038b36 0x80e10188268e4b))) (q (q (w 0x138433286c113c5 0x1b0408c8d4090c7 0x229e2278a0c90d7 0x9ea45fcd3710bd) (w 0x205c20c48e38bc2 0x106469b881691cb 0x23a61018e0511fe 0x23a442983af117d)) (q (w 0x9ee2ef827a91d3 0x4e4477c0f71335 0x246e2548135154a 0x218e10184a910c6) (w 0x1b04433827b185d 0x218c3e987c30fbe 0x3dc626427b89c2 0x34dc09a8aa50272))))) (q (q (q (q (w 0x238c3e948638952 0x9ee101827b10c6 0x218e4b480fd1305 0xa522e7c32f0b9d) (w 0x1cc436c82dd01ce 0x1c5408b861d0e4e 0x1c565db8ab51196 0x29fc47e839b1b55)) (q (w 0x45c1cd848690cf 0x112e2258c8691c7 0x64e0c980e70479 0x13bc183810f0369) (w 0xe445db8df4836b 0x33ac671423d8a7a 0xe6c47184850892 0x64c11e4937822e))) (q (q (w 0xe5c1d788c1126e 0x23a446d853d1016 0x16fc68c419384f6 0x204211ec8811a0e) (w 0x6d63328673036a 0x2a4c4a288630f2d 0x151c0c981b51092 0x236c101823d061a)) (q (w 0x2abc2ef88668327 0x6ec13180e101ce 0x6d616a89b51c3a 0x27c47b8af90181) (w 0x233417f879700e6 0x205c2708da90652 0x26d411681b485ff 0x8f449b82ff036b)))) (q (q (q (w 0x1efc1cb88171182 0xd2470b42ff9136 0x36a41948797037e 0xbfc49b81b509c2) (w 0x205c1cb889b0f7e 0x80c11e83af1182 0x64c474827b11b6 0x64c1d787448327)) (q (w 0x36dc56d41939c36 0x236c452834704b6 0x6d6188830f0bc2 0x17e4063842d1551) (w 0x98c55780a50866 0x5d419e87b30c1e 0xb544da81bb036a 0x178446d87ff0d2e))) (q (q (w 0x9c40f41b5861a 0xcf412d8299025a 0x37c2df8aeb0672 0x385c18886f5119a) (w 0x36a41948789037e 0x13844528b65036a 0x9ec46d81931a6e 0x6d6186820311d2)) (q (w 0x8f608b839b14b9 0x178411e81b51be5 0x6d613d88db0326 0x20f43ce85cf0555) (w 0x64c69b87ff036a 0x239442f41938406 0xb0c2698c32836b 0x138436084a9066a)))))) (q (q (q (q (q (w 0x134c1ef828084f7 0xb0c07b81070036 0x1b04254827b066a 0x9ee68c85d309c2) (w 0x9ec3218a890d6d 0x199468c86c10ba6 0xb0e48d87de8503 0x17543e1896b0501)) (q (w 0x64c1618d1904f6 0x6cc585427b8406 0x17842db42818ae2 0x37f413d830d0722) (w 0x172c575427b84f6 0x36dc393825b0e86 0x29742b88053036e 0x17846a18391082a))) (q (q (w 0x9ea029c311061e 0x16cc029427b8b26 0x14e6fe85e11812 0x6d60da88ff0581) (w 0x1b6421b806b0771 0x8d40db87270e86 0x15c430985b30d46 0x105411e8d431812)) (q (w 0x2edc0da8b650bc2 0x166c101827b0722 0x18644b88adc836b 0x205c67d8c090f7e) (w 0x7a613a81e88583 0x9a404883090455 0xb043df819d0baa 0x125c02742c199f6)))) (q (q (q (w 0x13f421b87810772 0x1864224856f1986 0x13e1c88ab5157e 0x9740368439016d) (w 0x5cc3df809b02ea 0x26e40b8e6315ba 0x1b6c2b1806b17c5 0x17543bd87350c52)) (q (w 0x26c0fa8207033a 0x45c0f4871509e6 0xb042f285e3009e 0x22ec44088c1102e) (w 0x150c2708391176e 0x64c101827b036a 0x26e5b28052809f 0x96c16e80a115d5))) (q (q (w 0x6d404d804e8143 0x19cc4b38810809f 0x166c0da804f0136 0x3dc03a879a809f) (w 0x80c09a8139154a 0x26e02787d50952 0x2de02780cd0405 0x33602783af116d)) (q (w 0x10dc12d8bcf1b35 0x2a42bf83410c0a 0xdd4092822d09ea 0x38407385510de2) (w 0x1054270880301be 0x2dc42a886d115e 0x26c02788a3019a 0x4a403482e68153))))) (q (q (q (q (w 0x22bc20a80a9057e 0x13c45180cd10da 0x5d43da40a98136 0x22bc06f85510aae) (w 0x26c05b8855019a 0x13cc56e4193809e 0xafc3da837511ee 0xca43cd81930dfa)) (q (w 0x200c05482d51b52 0x21b4457841509c2 0x33410180b710aa 0x2a604d804f1146) (w 0x149469482bf1a91 0x2a408b81150436 0x2154066886d115e 0x13c04d88a3016e))) (q (q (w 0x1bd43158b888153 0x20fc2708307021e 0x3a02054c04f0152 0x283435c85350846) (w 0x200c435850f0232 0x2a468c85d30d82 0x13c45b804f09c2 0x39c070869a819b)) (q (w 0x64e72e85f88233 0x98c0dd832f04a6 0x5d43da8eb7014a 0x22bc43680df0232) (w 0x46634b84e11006 0x298c129843b0bf1 0x6ec19780a504c6 0x81447b879a836b)))) (q (q (q (w 0x19a419481e99ce6 0x1940da877b136a 0x46437e81290f6a 0x46634b84e11006) (w 0x1dec4da866903d1 0x258c37e87b51ae2 0x22bc43681190436 0x2a410184e11006)) (q (w 0x26c05b8855019a 0x259c41f409b809e 0x3a02027c04f0136 0x166c027409b8a06) (w 0x2a6136834c809f 0x13a05bc723090d 0x191c712404f80c6 0x158a066c1c100c7))) (q (q (w 0x259c02741198706 0x4660d58118809f 0x17f20dace0d1059 0x126412585790852) (w 0x1adc35c862b1c2e 0xb545c141e98c86 0x141c3648b6f06a6 0x166c5a582550642)) (q (w 0x772101c8991182 0x25ac5aa408b8116 0x268c45e86c10cc6 0x15042cf808b1082) (w 0x141c2da88090b5e 0x239c414408b8382 0x35ec46041dd915e 0x95404542539132)))))))) (q (q (q (q (q (q (q (w 0x20a410188571696 0x94c45c88a50b36 0x22e44c88c1115e 0x22f463383711115) (w 0xdac2da85af1346 0x80c45c427b979a 0x9ec42b420384a6 0x80e04588990406)) (q (w 0x22c12985991171 0x80c0ee88408117 0x31ec57b408b8116 0x2a3415541dd9012) (w 0x268c42b83210b26 0x16c42da85af117a 0x26d434742038b66 0x25ac19886ad0baa))) (q (q (w 0x6cc4bb82ab0932 0x163c2b5856d0716 0x77442082030cca 0x19242d985b11012) (w 0x20c48641dd9182 0x774452858b1052 0x20e44c88c10116 0x22640418d7b1171)) (q (w 0x126c24740839182 0x268c42b408b889a 0x70441441dd9082 0x10ac0b942038556) (w 0x12641018e0304a7 0xabc31982ab09e6 0x27c434b86f70c92 0x1242101c5b10b6a)))) (q (q (q (w 0x80c041427b873e 0x110424c40839132 0x16cc2d88d328407 0xb06558867e857f) (w 0x14c2161c5bf1345 0x38ea173c50309aa 0x103448542ff8a1a 0x75468743359832)) (q (w 0x1d43c582850562 0x75631e813900f6 0x20521a4c50f18c5 0x16345d543538d82) (w 0xe6e26b853286eb 0xebe427804f10a1 0x2ef224bcbeb0771 0x26426b864b135a))) (q (q (w 0x1340358e5a89fb 0x1496093812d052a 0x35141138a2f02dd 0x1a443fb86670d1a) (w 0x13f42548af10cce 0x5ba27ec39b09ae 0x2bc40a286671a8a 0xe6c26b84a30ff6)) (q (w 0xe6a2a3c4fd01de 0x151c325845b095a 0x31f441e454789fa 0x26b42a3455193ca) (w 0x155e19782ae8a8f 0x3122030c0610569 0x5cc21f80a51686 0xf441eb8149063e))))) (q (q (q (q (w 0x135c367853519de 0x151c407414989fe 0x13fc1cd84a10292 0x3bc41d41498d9e) (w 0x13c41045479072 0x1e2a2c5c0ef0af3 0x208a2d9c04f01de 0x16de36787fb05de)) (q (w 0xbbc41041498292 0x30ac2538cb10b97 0x173e3678af30c7a 0x223a2fcc14901de) (w 0x8a636787db0452 0x13c3fb82ef0b15 0x1b3c0a480ef0bf2 0x162e36785ca8293))) (q (q (w 0x162e2c5804f0b9d 0x1fdc0278e0d101d 0x138417a458b8b16 0x35ac1ef42f59042) (w 0x319c270830107f6 0x1b3c3fd87f70936 0x5242c582f50b97 0x5242e5841885eb)) (q (w 0x106217ac2f50b16 0xdc45d5458b8ff6 0x162c4c384188b97 0x208a2c5c2f501de) (w 0x162c17a85cf81de 0x181636789348bf3 0x181434dc58b1059 0x16fc4dc46058bf2)))) (q (q (q (w 0x27d416a869508ca 0x206441283710d5b 0xbd436787c5188e 0x162c2748b410c0a) (w 0xbd406f8b1e85eb 0xbd636784e90602 0x5241ef831913c1 0xc040fd85d50ba6)) (q (w 0x107c24c41498d9e 0x18ac0a485050a6a 0x192436783010d22 0x61c58241498bf2) (w 0xbd22c5c5410b0a 0x1fea0a4c4e90292 0x173c41042f5930e 0x1fec07787f68b9f))) (q (q (w 0x10fc33c81828bf3 0x21fc3678d6b0a72 0x227457a87b08c0b 0x1884555467981de) (w 0x19e42df8b7f0d1a 0xc741aa82551042 0x21fc30284a30402 0x52461886cf05de)) (q (w 0x8044c385f88403 0x181402782f48403 0x80422d84a90452 0x13a40a48c31023a) (w 0x8063208b788293 0x8a620f801b0755 0x17e626b84e515a9 0x1b3c29b82290921)))))) (q (q (q (q (q (w 0x181625184e509ae 0x181630285050bf1 0x18142fc850504f5 0x60c56a427b8946) (w 0x13fc3678d6b0602 0x9ec36784a30a66 0x17e621e8ad484f7 0x7c1ef836318cd)) (q (w 0x10f46cf87370036 0x19e62828cb48c0b 0x60a1cdc4ff0735 0x60e36784a30602) (w 0xe6c0c183df05dd 0x60e251827b0d9e 0x14dc13dc41f0921 0x1b3c25181830a0a))) (q (q (w 0xbbe26d88a68307 0x2e6a180c5911c15 0x37321cdc5f1073e 0x366a346c5c90b82) (w 0x1cd2348c2e105b2 0x230a378cb9d171e 0x77a37ac6410a0e 0x77e0d185610076)) (q (w 0x11b237bc31f1225 0x2d7a38ac4d309be 0x1c8e310862b0cae 0x13f23a2c10f18dd) (w 0x1e442e844fd8a06 0x16742b045d18e76 0x1e8c1278da08f23 0x20823cec1f5038e)))) (q (q (q (w 0x196c55841d583aa 0x12ac0ea465d8cba 0xccc0be8a7a83ab 0xd420bec6c50c7a) (w 0x34dc4444815949e 0x5f44498887186e 0xb0c2b248639042 0xa6414a818d0c2e)) (q (w 0x281454b42c385be 0x61c0c5858090cf 0x145c2888e9290d7 0x20ec027854690ff) (w 0x230e2d08818914f 0x2b32466c4d907bd 0x33ea46dc18b030e 0x168c3c348e58b2e))) (q (q (w 0x23fe31e88f491d3 0x1f40f0490b901e 0x33ec0108187030a 0x64009801d0b36) (w 0x6400e80130f0e 0x1e64322857d0bbe 0x62c0c388130b66 0x244e00e80190026)) (q (w 0x2bba48dc43d19ed 0x24de0c386450312 0x1ffa466c4e71199 0x115c4d985dd0aca) (w 0x23342988433087a 0x6140fb85070946 0x2a141cf838b0ce6 0x33ec010858103fa))))) (q (q (q (q (w 0x19142be85df0fee 0x4c00e81870316 0xe1a4a6c59b0032 0x32643cb496f89a6) (w 0x24dc4a6891f12e3 0x61c322857d0bbe 0x7400c80130316 0x1b0a489c8031226)) (q (w 0x1b0e0c581870032 0x1b0a4a6c4e30a61 0x200c3c689130c8e 0x244e00e80190026) (w 0x4c00e859f0f0d 0x138c23649838032 0x18944c18387132b 0xe1e25483cd0026))) (q (q (w 0xe1c2c2841f1299 0x61c46884f30952 0x161c002878b0316 0x4c00e85b31026) (w 0x255415143878032 0x62416a82df0fce 0x195c691499b830a 0x1e5c2d988130d02)) (q (w 0x26e60098019003a 0x273622484b10901 0x602175c3e905d5 0x1f8c2cf8789148e) (w 0x161c00c8013003a 0x1d220c0c8090fe2 0x32a44f0c5c10c12 0x144cd83410302)))) (q (q (q (w 0x1fc4175876d0eba 0x18fc2c2838b139a 0x61c0c588030f2e 0x642d988130b0e) (w 0x278e4048013003a 0x26e44f1830d02e5 0x18fc2c284270856 0x200c0c581870f2e)) (q (w 0x642d988131336 0x161c0028013003a 0xc345a449b98812 0x61c0c489b9070e) (w 0x743c689131006 0x16121c3c0190026 0xe1c1d489b98c8e 0x200c0c581870ff6))) (q (q (w 0xfb46e443878032 0x2344279849293c7 0x4c3c5849f089a 0x204a4f4c019003a) (w 0x4c3c589e919be 0x1e2c4b88019003a 0x2bbc00c801d0026 0x200a4b8c1870312)) (q (w 0x1ffa49bc387126e 0x10cc22b89b30ac6 0x271446689e98a62 0x6142518cff07be) (w 0x146c22d838b0316 0x236c1cf89710f2e 0x4c1c388030c8a 0x27a2466c01d0032))))))) (q (q (q (q (q (q (w 0x33fc1ef84e5138a 0x4c40984a30a12 0xe2c322818b030a 0x26124f4c45b073e) (w 0x4c2b186d308ae 0x13ea4c2c18b030a 0x1e2472b89039206 0xf7c4f389c5130a)) (q (w 0x128c48b8cff0882 0x20243f88019003a 0x4c22d839f0c8a 0x105c279867308ee) (w 0x27a432c891f11a2 0x25c432588cd0d2e 0xe1c401864511b6 0x141c1004387926e))) (q (q (w 0x17042cf87fe8403 0x35321efc60b0fc6 0x244c61188cd8a12 0xf7a46dc019070e) (w 0x196c0c043df8b0e 0x170454d860d1952 0x10dc21a89830f12 0x64009801d07be)) (q (w 0x204c4cd85df0b0e 0x236c3fd85b3000a 0x1e344898587070e 0x200c00c8013003a) (w 0xe1e3c784748303 0xf7e0c581850abd 0x642d985c11025 0x26223c7c013003a)))) (q (q (q (w 0x105c396c7690e5a 0x185432d8abf0902 0x3054603878f0cfe 0xe4440487f10a7a) (w 0x204c2c980051336 0x4c00e80190b66 0x15841be85dc8f1f 0x7dc3c787ff07be)) (q (w 0x143c5818b030a 0x7400c85b30b26 0x105c66143df8026 0x196c1758c090902) (w 0x1a0c30986150cb2 0xe4440487f10cfe 0x642d988130b26 0x14c23c7c013003a))) (q (q (w 0x120426284f30952 0x15ac30986190d02 0x158c1b583b50866 0x6144cd878f0b7e) (w 0x143c587ff0316 0x642d988130b26 0x18041c88013003a 0x16fc2b1836b076a)) (q (w 0x62c0c287ff0f1e 0x164c002899b0722 0x242c0c085b31026 0x64009801d0f1a) (w 0x150c2d2478f8f86 0x743c683df0f1e 0x159c32580190026 0x60648587c30302))))) (q (q (q (q (w 0xe1e1b5854b070d 0xbd21efc5d30ac5 0x39443941818302 0x394223846285eb) (w 0x169671e87888a97 0x118a3c7c41f0755 0x61452a47c39416 0x157c2ee88738316)) (q (w 0x6140c48d3491b7 0x6140fb88da8313 0x171c46a41f78316 0x191c65848db86da) (w 0x244e27184749217 0x7de2c381f713f1 0x1e6a49bc4d50a65 0x117c3414971967a))) (q (q (w 0x196473f88169307 0x115c29a49858cfe 0x158c73f86d30a12 0x1f0c26289850b7e) (w 0xcdc339818b030a 0x2f443ff801311fe 0x37c74d418b8fee 0xbe4371418b8316)) (q (w 0x62e144818b0fd6 0x115e39d878509f5 0x62e0c582d517d1 0x1b8a3c2c43d0195) (w 0xa240c58813060e 0x23fc2cd887a8317 0x1b8e00c801d0026 0x62c3a2c4e30e89)))) (q (q (q (w 0x6243c5418b8dc6 0x1fec2d981f7000a 0x4c47f887b0316 0x388a0c5c019003a) (w 0x1334370844909ea 0x1dcc07380eb01c2 0x1f8c0298d108dc7 0x2a6c3ff81fd03ee)) (q (w 0x1fc473f88170cb2 0x16cc409878d05be 0x23fc43d818b0f5a 0x14e00c801d0026) (w 0x4c47f81f710f5 0x1e1a0fbc019003a 0x7400981fd0572 0x2a6c3ff89710032))) (q (q (w 0x204c40b8659030e 0x4c47f887b0b66 0x14a0c3c019003a 0x2b6a0fec8031216) (w 0x30a45128d9b046a 0x7f43c6c5e116c2 0x7dc0c382e305b6 0x20243f888170cb2)) (q (w 0x16cc409818b0f5a 0x7400988ff10f6 0x14e0298e890032 0x4c02989870f31) (w 0x123a029c019003a 0x12620c3c63b0942 0x1924029836706ca 0x23a44cf418b8a12)))))) (q (q (q (q (q (w 0x7f62e3867c83ef 0x236a247c5a10fe5 0x10d448147c38992 0x3a437047f1886e) (w 0x92c2ff480981c6 0x11c2125c5810af6 0x14240c34471893a 0x61e029836706ca)) (q (w 0x11b224ec7ef1789 0x64459647ef8936 0x2f2246dc2d105c6 0x2d643c348e9898a) (w 0x16442cb879b178a 0xf3c1ea836307b6 0x14c24748ff80a6 0x1e240d98b18891f))) (q (q (w 0x1aa43cb85a3055a 0x129c53389811a1e 0x18f413e86351c1a 0x2c43c5848f0f36) (w 0x2f4c1b3878306d2 0xf6c1e783d50316 0x123e47f828900a6 0x16fc2e08c5f1789)) (q (w 0x123e24787868d53 0x370c2b1821f150d 0x242e255893891ff 0x3bc1b1836903ed) (w 0xf3c1ea818b17a6 0x16442d2805307b6 0x62c5e980ef0f26 0x14c1ed83cf07aa)))) (q (q (q (w 0x154c1488a0283ef 0x165c148c37118ee 0x1aa4221848f0f5a 0x3bc3c981f70f36) (w 0xf541e7818b17a6 0x123e02983db06c6 0x123c5e2859d133d 0xd8c1b481f70f36)) (q (w 0xf540c58bd301de 0x7de02983db079e 0x1e2c247c4a71329 0x14c1b1836703ee) (w 0x169617e878683ef 0x63454d849d1345 0xb7c14a82990c2e 0x19fc0c6849c8d53))) (q (q (w 0xd3224ec2991536 0x16141a585ff063a 0x1e6c03781c10c8e 0x16943c3836506d2) (w 0xb6c3c6805307aa 0x1964168849d05aa 0x1aa45b485a50f2e 0xda4271847301be)) (q (w 0xd9c1b183590f06 0x1e4c2cd80050f16 0xf540c58bd30b66 0x21ec02983db079e) (w 0x33642b8435983ee 0x166c1b4c3910bc2 0x21ec2d98793093b 0xf540c58bd303ee))))) (q (q (q (q (w 0x169602983db079e 0x2d643c488e913b9 0xd8c32c85a50f36 0x166c002878b06ce) (w 0x62c5e985b30f26 0x14c1ed83cf07aa 0x1e5a0fbc1f710f6 0x1eb40fb827d121e)) (q (w 0x16aa0fbc78706b2 0xd662c2857b0382 0xf562248e6b0901 0x12121edc4a91225) (w 0x9f456f45a58c2a 0x1b9c22882ce8b67 0x3c633580f0859f 0x1aa644685e71229))) (q (q (w 0xa4c14a80ed032d 0x1e623c1c2d704ea 0x1e623c6c0f5020a 0x1b623c9c07500f6) (w 0x202c11946d981c2 0x1b1440242338a7a 0x10ec21e8b6c900b 0x170470688c891d3)) (q (w 0x22b42c3853d0a9e 0x2f82489cdaf116e 0x43c48986530c4a 0x129c0d0819f031a) (w 0x20c446388491126 0x25c60238e449227 0x109606584250181 0x4d24c2c1071941)))) (q (q (q (w 0x23be4c2813911de 0x2a24c2c63d14cd 0x1b4442f40a9949e 0x2a6a4cac8c7130a) (w 0x1134238499b8c2e 0xa4c0df897c88e3 0x23244b182df0f2e 0x279e0c6863d0d96)) (q (w 0x205c4f3819b1a55 0x244c4188995130a 0x8120cdc893118e 0x20c2489cdf10506) (w 0x1fd441849858342 0xa5c13980430f2e 0x3ec0c680df1092 0x224a4c2c893130a))) (q (q (w 0x224c24d89850fc2 0x136c2128014930b 0x136c00a499589da 0xe7c53849e789da) (w 0x87c0b049e98c8a 0x11c2268be093f3 0x22dc4158b66943b 0x287624d8a1c945f)) (q (w 0x21c2517ca2f1159 0x63440b8a2f0a12 0x2874235804706d6 0x11e449819b130a) (w 0x232250ecd6d1191 0x13bc50e4a2f9ae6 0x11340c6846d098a 0x261445680471646))))))))) (q (q (q (q (q (q (q (q (w 0x224c24d88930336 0x84c1068346808f 0x24f40df879689df 0x28762a0884c930b) (w 0x70449782830e31 0x138c18b84728e33 0x9b40e6834b0c4a 0x88418c806f069a)) (q (w 0x28bc45641cd82c2 0xaac3998319033a 0xa5c3cb8273037e 0x73406f804301f6) (w 0x13c424881709c6 0x293a0e6c18d1142 0x205c0e6821f05a6 0x28144c241cd9062))) (q (q (w 0x67c18c89690556 0x205c0e688310332 0x736023819b1126 0x1214258838d19c5) (w 0x232208fc11f11e2 0x2284449804f0b82 0x47a10fc19b008e 0x8c418a411f8c3a)) (q (w 0x47c27783470686 0x9d414c89cf07da 0x20c40d0884905be 0x634460821f115a) (w 0x2284449804f1192 0x66c0e6885f008e 0xb545ee8848823f 0x185c08f867f1346)))) (q (q (q (w 0x2284449804f1192 0x66c0e6885f008e 0x205c6b88bfc823f 0x3404424883104fa) (w 0x13c464818d023e 0x11c45081cd10be 0x23ba023c8930336 0xb1c0b0411f8952)) (q (w 0x47c418419b82b6 0x11e02387df1126 0x76208fc3e306f5 0x13fc67f41cd886a) (w 0x8862a08790843f 0x122163c4db08dd 0x40c1ed40498706 0x82c104829885a7))) (q (q (w 0xf6e2848dca862f 0x4d407b899d105d 0xf8e70684ab0272 0x12fc21083f51d25) (w 0x9544d383568843 0xd5e32c85c1185a 0x2104242c0b11031 0x20ec25586550b0e)) (q (w 0x19644f74791894a 0x205e2d188188f2f 0x31041f188490f2e 0x12ac32a87911072) (w 0x10f421d8e928f23 0x12941f1854691df 0x205c68748f1908e 0x2062497c4ab102f))))) (q (q (q (q (w 0x332a4c2c4ab1b5e 0x63463f49a78956 0x6cc40c807b03c2 0x27ac2e0858914fe) (w 0x24bc41e89a71092 0x32224d3c985107e 0x189431d854709c2 0x269c42386cb0c9a)) (q (w 0x1b2c478464d8956 0x172c41c48f1908e 0xe2c41d863b0116 0x17042c387fd1a6e) (w 0x20fc478892f107a 0x3104424864d0b42 0x212432c8d7d1032 0x20642d0883f1882))) (q (q (w 0x1ad2326c8f10c9a 0x12ac1e948f194da 0x2c4284883a934f 0x20e440c85971082) (w 0x28be497883d134e 0x21245be88c3107d 0x161c5f984331882 0x170451784ab0caa)) (q (w 0x1956497883d108e 0x129632a84a50a8d 0x131429783f108d9 0x129453386250f22) (w 0x28bc326892f0956 0xe2c3fe883e894b 0x19563f3849110e2 0x20fc4f585890835)))) (q (q (q (w 0x193451786551076 0x2124255892f107a 0x106e4c284a50d8a 0xad2252c0f31971) (w 0x15ac0d9838b12e6 0x36ec423464d8ada 0x195470685468cab 0x14242994547908e)) (q (w 0x14e427f88ee8cab 0x139c74947918a66 0x1e463c884d90cf2 0x20f2461ca811031) (w 0x20fc40c85a306ae 0x24be54886d10a8e 0x31fa4b9cd690a69 0x8262e28aeb0412))) (q (q (w 0x3a721bac5c106e9 0x20624c2c8450d8e 0x261452789d904c2 0x1b1e42286c70fce) (w 0x230a4c2c591107d 0x212449786d10942 0x1212461c8450d8e 0x319441c883d0b2e)) (q (w 0x18e4368884114ce 0x21143638849125e 0x562242c8c31076 0x1c5474941598286) (w 0x1c5643f88f88d8f 0x1b6a461c6490931 0x20e247cc06b00d2 0x128c254883b000a)))))) (q (q (q (q (q (w 0x28be4f48ba2925f 0x28bc229827b1d25 0x28be1fa84210a4e 0x20ec00284e31071) (w 0x28be2cd8a2f146b 0x238234cc6990d79 0x32b441948e191da 0xb5467d860f061a)) (q (w 0x21244c789eb16c2 0x8a421187a711c2 0x14ac26c8e9311de 0xfd421084c50866) (w 0x211c517883f0b36 0x166c51a852709d2 0x20fc65f89ee8843 0x23bc3d3825d15c6))) (q (q (w 0x1964293852b098a 0x21142a384851066 0x33ca210c4d90842 0xfd426c8e930666) (w 0xfd621088490a56 0x107e211841f11c1 0x95c39a875d0e91 0x20d45c789211212)) (q (w 0x172425784331082 0x10862e085910b8e 0x272293c4ff1975 0xfd421984a7132e) (w 0x1084422452b8b22 0x247a210c8390a56 0x307c42485e1031e 0xe3c41d87690936)))) (q (q (q (w 0x171c210838b1106 0x12bc42088350b92 0x20ea210c5671072 0x14ae1c58883183e) (w 0x13412b8db70add 0x184417086130b4a 0x1a0c5c7867d0772 0x20ea470c58f1082)) (q (w 0x113c29588e10e2a 0x2df442485671072 0xf442c784210866 0x20ec44188e08e2b) (w 0x20e421987150936 0xed2210c4210ace 0x10cc293883b1106 0x129c04e836b0ace))) (q (q (w 0x2114293c59107ea 0x3002210c8390842 0x184401983cb04b6 0x31fc5d58c0718a2) (w 0x20f438ac53d0b82 0x12bc2198841106a 0x1b4c3c848e18b1e 0xc0441d849b0a56)) (q (w 0xcdc219836b076a 0xf441eb843f0ce6 0x159c29388450b1e 0x1a4384452b9072) (w 0xbac1dc87490052 0x20ec4418bb70602 0x11b4497849b0f8e 0x20d447085430a56))))) (q (q (q (q (w 0x159c22783f50866 0x108429388450b1e 0x178424640299072 0x5345b986928603) (w 0x178424d8cef12b2 0x113c1fa84331092 0x2114453858f0cce 0x108443f83528843)) (q (w 0x211c2a38845114e 0xf5c41c85670052 0xb54739402987a2 0x12363f38d808843) (w 0x149e28985191d25 0x1262295c4411185 0x15c6db47918c66 0xd4e283835290ff))) (q (q (w 0x1242470c5e90e71 0x1c405648ed8a4e 0xeec028839c9213 0x1e45b5439d876a) (w 0x15042cf8dd892b3 0x14dc1fa8532932f 0x3a41af846087eb 0x27be1d28ca28a6f)) (q (w 0x2c22517c6491a19 0x351c3d64107820e 0xe2c1db810706d6 0x113429388ed049a) (w 0x166c2768065093e 0x13b44aa894089db 0x25ba276c49f08b6 0x2f9c2388cc1097e)))) (q (q (q (w 0x32dc02d87ad01ee 0x18ec65d8107092a 0x127c22684ed108a 0x116c4aa813681ef) (w 0x59207bc49f01ee 0xfcc7294107821a 0x12c4481413798ce 0x20d461489dd18a2)) (q (w 0x14f41f084771082 0x196441e89ef107e 0xf343638137108e 0x1f8408383d1089a) (w 0x3a4c26d89ae826f 0x149c2488ce10742 0x4dc3f0844d020e 0xed41c58490820f))) (q (q (w 0x70412983aa826f 0x596585831f128e 0x27ca129c09f018d 0x9961328b43149e) (w 0x2fc2083c49b020d 0xe0c5dc43ab8cd6 0x3514127899888e3 0x1b0425fc6650d6e)) (q (w 0x41c6b2884889b7 0x149e47c876c89db 0xfe61fc84030a61 0x1af2165c2cb1a4d) (w 0x17fa201c4890916 0x167c3314489849e 0xffc1c246638a82 0x170463e40418082))))))) (q (q (q (q (q (q (w 0x39c36c46c786e2 0xcd620583348db3 0x102e16282191a4d 0x37223f0ca1b0251) (w 0x23b64e483d587aa 0x18cc1c583d90569 0x26221ecc4930922 0x250624384810c32)) (q (w 0x251e43e804f10c1 0x5fc4b7c24f0569 0xa7a4c4c647038e 0x36c572827d058a) (w 0x18d41668ae49333 0x9f42a086471332 0xa8c07e8a089333 0x8140d3855f044e))) (q (q (w 0x7413e8541038e 0x2e323800b1332 0x69c2af82270545 0x6ac5048ade803b) (w 0x69c504801c9333 0x15124d7c27d0a82 0x9f42a086470392 0x15143f987868a8b)) (q (w 0x9f42a089990016 0x28c41b1454580a6 0xd940d589998ac2 0x15042be857b0392) (w 0x191c2a286c30016 0x26640d581f693e7 0x7423485609333 0x1ac44b58635034e)))) (q (q (q (w 0x21344c482b5150a 0x9f42a089990392 0x191c2a286c30016 0x2c4cc401d93e6) (w 0x3752234c0530a82 0x17722a2c647074a 0xe04151855f05e6 0x15041b180451782)) (q (w 0xbcc059856085e7 0x21ac0e389af040a 0x9f432385811a36 0x742a284690016) (w 0x1a242ee40b38a82 0xa8c00a84530c6a 0x15842af8a090702 0x191c4d783650356))) (q (q (w 0x1514234800b04fa 0x74059839f0a82 0x6144398cd48017 0x1514234800b0026) (w 0x272a005c541003a 0xe041ef401388a6 0x62a00ec1ab002a 0x4c00e80b3945e)) (q (w 0x15dc13e85410c8e 0x6161cf83a50016 0x18e005857700c5 0x18c02985d71cc5) (w 0x6ac1c0856280c7 0x150403180b305e7 0x18e1d2800b0aee 0x2cd40228cfd0ac5))))) (q (q (q (q (w 0x28bc4fe81ab15be 0x14c13e85410c8e 0x614031800b0aee 0x2c2cf882080c7) (w 0xd8e0028822830b 0xd8c2cf859d1059 0x18c005859f0b0e 0x140c0b64063830a)) (q (w 0x398c15a4185828a 0x1cfa1b1c27d034e 0x2c2bb864704fa 0x30121efc053140e) (w 0x14c2bb827d06c6 0xf7c03186470016 0x13ac28d867080c7 0x1304226837d08e6))) (q (q (w 0xd8c28c801e86c7 0x1b9c16784990982 0x9f4226863500c6 0x33f21b1c6470a82) (w 0x46415186870802 0x122208cc4710356 0x1614684842d0d5e 0xf7e32381c90932)) (q (w 0xd8a08cc1110231 0xf7c08c818b01fa 0x1504323844d0c6a 0x25ba08cc06304fa) (w 0x62e102858b038e 0x18c029827d0c8e 0x9f41678a1506c7 0x3f62a0864701fa)))) (q (q (q (w 0x17fa0c5c2c90315 0xa7a164c67107ae 0x191c31a8a150316 0x18c029827d0a82) (w 0xb3e0d38d4e8317 0xf7e2ff896b0d39 0x9f432381c90b0a 0x7fc1e6806300a6)) (q (w 0x15041be82cf06c6 0x6ac17882a28803 0x62c1b1840106ce 0xb3c07e805304fa) (w 0xf7a0c5c54106fa 0xd8c029827d03fe 0x4441e781c90b0a 0x18c02986470316))) (q (q (w 0xdf416783cd01fa 0x28144fd418b8a82 0x3c424442f18632 0x247c41740f18036) (w 0x13c41143cf9062 0x3c42f8882d079e 0x62c2cf827d061a 0x191c0e485850bbe)) (q (w 0x167408c80630a82 0x3c613e869d0016 0x3c40fb81110b65 0x91c17840f181fa) (w 0x3f6029864715ca 0x9f46ae8ad903ed 0x14c32389bc8233 0x15d4283830a8317)))))) (q (q (q (q (q (w 0x191c1b1896b1a12 0xc2e005805304fa 0x287a07ac0f50231 0x2b5431a82cf0882) (w 0x33d418585f10d62 0x177c186891f1062 0x31840e48585056a 0x208441780051046)) (q (w 0x161c13e85410c8e 0x2c2cf80f100c6 0x7da08cc18b01be 0x37fa0c5c0f90216) (w 0x46441640f581ea 0x466005859f0b3a 0xc2e3e780ef0fa1 0xb3a07ac64701e9))) (q (q (w 0xd8c00f830507f6 0x126433485230a0a 0x4c22a8a750c6a 0x167c03180f10b9e) (w 0x150413e81190016 0x122415a42cf8c8e 0x740fb81c90b0a 0x18c07885cf0026)) (q (w 0x9f408c800b0b3e 0x4e16786470a82 0x7634785290d25 0x268400e85d51cc5) (w 0x9f42ba85f5056a 0x191c24c862b00a6 0x173c00985050922 0x167c03180f10232)))) (q (q (q (w 0x1bf43d243638016 0xdc212881b0f8a 0xa8c13780df007a 0x7dc00e81ab0baa) (w 0x16140e381c91342 0x1264248862b06c6 0x3d42e780530a0a 0x167c03180f101fa)) (q (w 0x150413e81190016 0x4f400982cf0c8e 0x134c2ae400b8232 0x7dc0e4890c8027) (w 0x3c62cd882c80c7 0x3d641180051041 0x1ad207ec92f1089 0x20ea08cc6bd0a46))) (q (q (w 0x4f641c8845000a 0xa8e44780ef1139 0x329a167c0011045 0xd8e0e486470746) (w 0x268a1e7c3711375 0x7c616f865903e2 0xf7e26a84df15a9 0x31da1fdc28312b9)) (q (w 0x1c8436a8809088e 0x1006034806b0e36 0x9e41c582eb0795 0x11941ac85bd0962) (w 0x186429d86a108c2 0x20f42008e470c26 0x1a440c8ded13ca 0x192441a884100d6))))) (q (q (q (q (w 0x136a13cc45b027a 0x14dc233435989d2 0x21244818a6488d3 0x12cc41a88411b2a) (w 0x1423286150882 0x166c325845b027a 0xeb421b838f0716 0x38c07486da88e3)) (q (w 0xeb423484711c86 0x1f1c41a8841086e 0x1af2071c38f072a 0x11a632b8613198e) (w 0x11c661e84550f59 0x1da210fc21f1b3d 0x35da260c5b1082a 0x13ae17589c907ce))) (q (q (w 0x245424084490981 0x2452260c7391b36 0x1c2a29bc8d10476 0xbdc06845758a12) (w 0xbde28b841e81a3 0x3f2178c31d05e1 0x13c46df40fd8836 0x106e2cc8c3a863b)) (q (w 0x174220fc43b0c09 0x43402444f18b5e 0x162e2c88a448093 0x37f22d9c31f02dd) (w 0x335c47945d18b22 0x17d60708d7e8be3 0x1bc2302c10f0de5 0x181c4f046879716)))) (q (q (q (w 0x1936324864c8c0f 0xaea05bccd7016d 0x3ac35642bb8b2e 0x1ab62c988b48d13) (w 0x1abe3ee80eb108d 0x297c4e785bf1a05 0x117e16f836b08be 0xfe01f89f90335)) (q (w 0x66e29f8dc30335 0x14d20eec5af03b9 0x25aa358c4d90a06 0x540fb46c380a6) (w 0x1bc60a281410dcf 0x1bce32d84b10d01 0x1cfe274830702c1 0x216c4278b3f10a1))) (q (q (w 0x138c2538804909b 0xd3e367834e900b 0xc64527809102bd 0x3ec674486b8646) (w 0x4e402d83da91e7 0xf6e46684a3154a 0x14e4497c43d1d01 0x19e62508a990cf2)) (q (w 0x225c0778e0d1111 0x19e627486cb0cf2 0x25be077804f1111 0x13a429c8a99083d) (w 0x13a420f8e509333 0x26b44b788971112 0x225a4d7c96f112e 0x24ba4ddc0ef135a)))))))) (q (q (q (q (q (q (w 0x174c203492f8876 0x26ac23088a306d6 0xc9432f85e70ef2 0x22bc43686a50d4e) (w 0x294a4d5c3e10ce6 0x225c27489bb125e 0x142444b49bb81de 0x1143cd49bd81de)) (q (w 0x3adc20380d7013e 0x7d42ec816f02e6 0x200c4d5830d15ba 0x13c430549ab8126) (w 0xdc412b825b1cbe 0x16f421a888d0bce 0x3ac39f883e911b 0x12dc48149cb81be))) (q (q (w 0x26f44d5888d139f 0x21b42cd8353116e 0xf342748673115e 0x22cc04989cb07c2) (w 0x26ec25187d50942 0x14d21a9c0ef112e 0xd4c42a86cf0a12 0xd4e077889709d2)) (q (w 0x5cc218824f0bf5 0x23439f45fb8742 0x223606e81f70316 0xdc0b0840b02e5) (w 0x26ae04680350186 0x17ec4d58a4d0f35 0x141429a86c1014e 0x200c49783531d02)))) (q (q (q (w 0x26b4077889709d2 0x14c21a9c0ef112e 0x22ca3cdc43b0a0a 0x126c4cc86cb135e) (w 0x22ca497c3531112 0x24bc44b804f0cf2 0x14ca1a9c3531112 0x129c2748d6b0136)) (q (w 0x22244b788b30d96 0x1b2c3f4889701de 0x22244b788b3094e 0x1b2c29c889701de) (w 0x25bc45984a709d2 0x26e44b80ef1112 0x26a32ac4e90ca9 0x142404d46799b76))) (q (q (w 0x3a02497cb750fd3 0x13a44d6853104f6 0x13fc740427b8136 0x9ee04d827b0a0a) (w 0x3714670814d1b25 0x23343c7805f02da 0x1fa404d8cf7138a 0x272c096499984f6)) (q (w 0x26643ea817500da 0xfe41f98c671112 0x215413d87e919ee 0xd4c3da892f0d9e) (w 0xb5451d427b8136 0x1ed427483f70d2a 0x128c3ea852d06a6 0xba21fcc09b04f6))))) (q (q (q (q (w 0xc441a3812d01d6 0xd14174c4ef061e 0x80412e88b715ea 0x5d41fc8e810846) (w 0x19e44598673115e 0x1f54036849b1112 0x1ed404d827b0946 0x24c445143f986a6)) (q (w 0xd3c638832306e2 0x16fc2cd8af504aa 0x14b41fc885503f6 0xd4c3da84e91006) (w 0x126c44486791166 0x26b413d84a30faa 0xba457a43238136 0x215412e889b02ea))) (q (q (w 0x22bc36086cf116e 0x14d2174c06d0ce6 0x1f5417484e90646 0x26c24d88890946) (w 0x1ed433c88b304f6 0x26e04d850906a6 0x7f213dc4111451 0x103448a41fd87d2)) (q (w 0x7fc13742e9881e 0x15e441741ff83f2 0x8d411d857084df 0xee408f83b68647) (w 0x15bc28e8d22823f 0xe24203434f8bbe 0xe26281893686a7 0x22d425389b11121)))) (q (q (q (w 0x20bc45e82fb1a1e 0x34dc46443f9913e 0x20bc45e81d0881f 0x129c4c0840e83a3) (w 0x22d445581d11122 0xfe42c385a10b46 0x15d40e8c89f105e 0x18ec1c5849487f3)) (q (w 0x2c84357440f8942 0x1fd40c38c7701be 0x103c53a86330882 0x224447e838b023a) (w 0x35ec46485e107f2 0x194c2c385a31156 0x18ec2508daf116a 0x33ea0c3c82f03a2))) (q (q (w 0x1f409c43f98bc2 0x61c3ee83f90f7a 0x23243958587116a 0x35ec49a86531b5e) (w 0x20bc0e8863b0942 0x7461d4824a830f 0x23121fcc1450985 0x1c62207c187167e)) (q (w 0x51434c44c390b2 0x355413844ef8cd6 0xd541a8821911e2 0x42409a42718642) (w 0x267228ec4a90213 0x227c251813b1aae 0x4ee28e8891081e 0xde228ec1871189)))))) (q (q (q (q (q (w 0x4ea2bcc445088e 0x15e4231413b8202 0x9f44a4457988ce 0x128c22a89528b43) (w 0x4ee09d882e8cf3 0x119c63b83ed06bd 0x11143bc469986e2 0xeb424043e587ca)) (q (w 0x17362e68e648d5f 0x1b3e1b78aa30775 0x2b421bfc37f08e9 0x36bc2d1883f1106) (w 0x1c6625388191a1e 0x129c38c89811091 0x2c417d89848e33 0x210438c88391032))) (q (q (w 0x13d4558860c8163 0xc4418784150b72 0x128428483f48e33 0x205a1fac0b11076) (w 0x1fa6058883b0942 0x10cc4778a3314e5 0x131441e85090a62 0x20f440087a70f2e)) (q (w 0x192c24288330fd2 0x20e42a384a10c76 0xfd43628849020e 0x2502058c0b11076) (w 0xbb426143f58e4e 0xbb632385410b3e 0xb54037834b0dad 0x1f9c176883d1536)))) (q (q (q (w 0x212432c84770c8e 0x13ac47642ed8382 0x39cc3d6828b0716 0x131416a87a712c6) (w 0x277c54d85c11002 0x2cfc41c88351082 0x2c442284150b36 0x397c381428b8cb2)) (q (w 0x177c11684eb1a86 0x20f46f682b91d5e 0xbb441989d70516 0x196441a88410382) (w 0x442384150b36 0x2c44228849023a 0x83c605434b9032 0x2a840748dcf1c86))) (q (q (w 0x1b1c2e089df1536 0xdc441a88410cb2 0xa140ef87ac81d3 0x167c4cb8ce5048a) (w 0x7042a08ded0572 0x10cc03280c8841f 0x26cc20d892704a2 0x21141c5839f150a)) (q (w 0x212408388390162 0x121606f8eb6848b 0x118463b8bfb098a 0x1424461852b0c66) (w 0x31c43d387e7048a 0xd2c41d81071072 0x2c4422859b1092 0x161431788c2848b))))) (q (q (w 0x12142a844618c8e 0x19413c8a630c02 0x26cc20d8bad0866 0x1424230838b073e) (w 0x3a442381c10fce 0x279463887a7107a 0x21142cd81071072 0x3a442382450162)) (w 0x166c107883d13ca 0xd2c41d81071072 0x206405888451092 0x1d3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139537711398584407),(2,66527433515093),(3,14563614787),(4,15906668685),(5,15504023733),(6,1139535515059798164),(9,71335183677961896652873934),(10,119860593524869),(13,119860593524871),(14,1139548160517677244),(15,119860593524883),(16,657604719426961424),(18,1144053409076641879),(20,66196400173628321320935476),(22,106115489062961),(26,936845489248256133),(31,76170444067904165986476180),(32,14228693133),(35,139649050722388),(36,8449568142649289932933),(39,139102516093015),(41,163),(48,1107994922492248199),(49,140203235885188),(51,14295441556),(55,140750441750690),(64,92368640942129),(65,876630),(66,120958896734221),(67,69825095983126),(69,1108007568553976006),(76,139103120875733),(77,16980426854),(78,990912329042010308),(80,38387859348736813312655405),(84,7121298992049941659793),(86,936828446482432135),(88,16711581748),(89,118208641155204),(90,626473225859164144200652922913),(91,3911164658871674519556),(94,69825901084731),(102,127006345175209),(104,869294245831614633),(110,14429888659),(113,3651210100212639870854570286047284),(116,1144041311025135641),(119,16979255381),(120,16644374633),(122,963886879765110888),(123,968391029953863732),(126,977380085454405684),(131,968391029953650740),(132,118761551470745),(140,9408965512754617852094),(143,97926828761958441661038596),(145,125906229469332),(155,8191327264451032907844),(157,138550613057660),(158,9150548947440507879476),(163,1126021967399051411),(164,2072769),(172,103366643581068),(178,122059146928297),(189,548888),(190,2089209),(191,1071984270167023791),(192,12886237208),(193,139102650900633),(194,1794190),(195,16913473660),(196,14295670947),(197,12147925126),(199,14905541226988472623148),(201,1144045712428220561),(202,1315079681447600132),(203,1315106069726666756),(205,9298226487220466253972),(210,12148121733),(214,810742502202318980),(215,8412530547011919970436),(216,32989308690452),(218,139102516478072),(219,161631296610310),(220,756683904383131668),(222,14315123807345938309124),(226,12752117895),(229,1035923583082487942),(230,4575269962973801226306),(232,628947897455209185317330993286),(233,70126147164355526415679568),(234,136903425990740),(236,37480611536681379645997122),(238,864790092891242603),(239,70126147164344535259332741),(242,311994441502579288907440308268),(243,14905541226988472541216),(244,1153061707239317694),(246,4612176961917619044372),(248,572025876515373109),(249,1806001728584532012),(251,9798992004),(253,16980476097),(254,68727664648261),(255,105565667074216),(256,140204713033943),(257,1108007568553853011),(258,102266259734690),(260,572023680042573869),(269,2576128489248662484058608253460501),(271,9076770979996138348677),(272,1121523316177797284),(274,14905541237436584566837),(276,1035947775090065607),(279,57179973738535),(281,3837386693622905561120),(283,69825297277007),(284,486445939729899537),(286,4058752127208035393543),(289,62871226944396526168932488),(291,16510263471),(293,76775866388575340004491462),(294,999917878961578119),(297,936845489248239751),(306,8117436684477937098892),(311,756672915240050772),(312,9445881518897153507472),(317,69827377619015),(320,869255208202199110),(325,3651252202565686684850738709405748),(326,66498742345049960996716628),(327,57179302404103),(328,37782916828106975261376565),(333,5131922579947303091869184766943368),(337,1139547059529613432),(341,1556646),(345,16510337205),(348,1144041314314469545),(349,1010197459510404202101761228866),(350,10939957300),(351,66527634972742),(352,309521885379608565241174507566),(353,70126147029208501911461908),(355,986407079945846932),(356,9372081034555299414190),(357,860284847150874779),(359,9335092950470780846232),(360,68727664451629),(361,14295793817),(370,103915861745684),(371,120411020501200),(372,69827377635407),(373,57180846399558),(374,628943362544309877785529868340),(375,17114554581),(376,1031430430359199906),(377,8707894651364148945029),(378,14647097636781151133702),(379,9445881502405955821775),(381,16711999657),(382,140200685936802),(383,120960776265873),(384,572014334193483838),(389,1139528367697231896),(394,4649056922773817245740),(395,29140346839060),(396,106115691282594),(397,1148524020670759074),(398,9445872489157440684194),(401,468430990793498671),(402,69825297276990),(404,120960574783635),(406,1148517422460141730),(410,468430991934496847),(420,140754602696866),(423,631416522428795256867534946374),(425,584376615431939793531517894788),(427,9445602230294750748773),(428,1148557009710989474),(429,1148555360443424943),(430,609136323133165828765366542398),(431,32039670540121858879045636),(432,213861857525859),(433,1148544913740783751),(434,896305396087570564),(435,950348591616016516),(436,572025879132954711),(442,68726389776452),(443,572024230133956655),(444,32039855016569794759639046),(445,11953940565911115702276),(447,8117540287063461625989),(450,116561924366468),(451,534854477731978009061391564837),(452,140752186966229),(459,468430992874070095),(460,8043735294171023548500),(461,9408884439714182652111),(462,98531291680774055686422596),(467,126458200178887),(468,117661570228358),(469,77380661402825826122817742),(471,9335016377178527531072),(481,191323345494095),(485,15053020595190753755202),(487,486445941139406933),(489,14497259673),(490,20771378196847903958446244107160961090),(492,609133602681357525392963731559),(493,118211325739161),(494,69827377856572),(495,121510330745000),(497,136903493099644),(498,307041169708471345161584623682),(501,292763115857379348),(503,1207024626471903236),(504,125358352932996),(506,14462715784780692774982),(508,137453853434066),(509,105015374389413),(512,10810246937489835237385),(513,77078245444445487419154622),(517,105016045478050),(519,138546787311701),(521,3910998008641085620268),(522,8523538511),(524,139101174309026),(525,544991085953859592),(526,10810269458237556883522),(527,9335034404227326812244),(528,990909025741742141),(530,932341889620869256),(549,51682885181459),(555,262472003637517751442032934956),(556,981902380739747986),(559,574473393843658247406673633301),(564,631423777164660360175984369734),(568,4990042280206309369082406421692468),(573,468422194498838549),(574,21103644531931258745119282851337019396),(580,139654017433791),(582,1040449723503419444),(583,136903493566660),(584,122060287959238),(587,74357129229057796870897672),(590,572025880273805399),(594,16711360659),(602,65894242622850078675615876),(603,52232909922324),(605,15436415081),(606,9224371956932157210771),(607,77380661434359819607441570),(608,21104029996755581210448554417069604908),(615,140204712976591),(617,1031444175731146949),(621,9408979023552426246306),(622,139104060399804),(629,572025879132741702),(630,118211795648564),(631,9408947489558941622462),(632,37480722248663321169739820),(638,1153060607525593172),(654,16912449656),(655,32946955232168386186657838),(658,25994340362177373765050388),(659,262470492037476332790977019913),(667,69827377741871),(671,16913375373),(674,1044962122311327879),(676,3726688205987186515988),(677,50583239565331),(683,16510238895),(684,140754468692184),(692,69827176153135),(698,1761493),(700,3911124121526621863942),(703,144297005587169337887797071298041693143044),(705,1071984270166769830),(709,69825901379671),(720,14429888678),(722,67625804152854),(726,90718098726997),(729,14899749018),(731,139102583791702),(732,69825901346903),(733,2576175541549732102269993134604348),(734,57180980633668),(741,486445941273698389),(742,563017030409297997),(743,139102583947432),(744,69825901289534),(749,130307430383788),(750,138554371571884),(759,1153043565163176081),(760,1787980734951243780),(762,29139474259987),(764,981899631557673105),(765,628943061382923777836328272007),(766,131407076245678),(767,139654017433774),(770,8412706206640183353512),(771,97927603565741934511702065),(795,1153061709319971006),(806,65289927214886079861416034),(808,140204713124056),(810,140754468667607),(814,4612240021110173220910),(817,1139537714687090857),(824,1144052860663316666),(826,122057469034658),(828,140202162200723),(835,14610384306913283522592),(836,5192923322689463487431827654090777),(838,309517955485170030217508569094),(840,21104029996757999467943174895263260718),(844,269902968825057839341090422788),(845,139104865493112),(846,127006345150599),(852,572025879132758064),(854,1135033558257049705),(855,423386199232225349),(856,17181663440),(860,1153061708313116862),(861,1135032458745126981),(865,17114325164),(867,563007134804647956),(871,563007134804582408),(874,1751936540138848260),(876,14499438108649850052614),(877,1787965337157812228),(878,414377898519330836),(879,1751958533056086060),(880,1823994134176776196),(881,8214690354359640390107274043138069),(882,1842008532686258180),(883,981897982155833478),(884,572016533283807279),(886,3219725),(887,4649079464411789738028),(888,113263389139078),(889,68725852823612),(890,140204712845502),(891,14429986994),(892,69825968529495),(893,3186967),(894,35735805788177),(895,495453140528185407),(896,631424986976067842365201383472),(897,262470492037476332793191841836),(898,572024227247915055),(899,1301576577401798660),(900,1463706163987136516),(901,14899929301),(902,3318043),(906,20771337627079959329048768446470823988),(907,3318049),(908,21104030006664240455665699964706086960),(910,3219749),(911,3252517),(913,1130522268155240510),(914,11990775497364351410180),(916,3252519),(917,141303955292224),(918,17614380569794185185833684931642408983),(919,1148557008704340130),(920,1769972931565568044),(921,97867675975782),(922,1783483730447679532),(923,981901280825409620),(924,1819512527466643500),(925,1842030525603495980),(926,3285297),(927,139100368830604),(928,14352044320389790793794),(929,14499618272979467206722),(930,14430150837),(931,17614197983535865760865219207527497748),(932,97926828761958442332684358),(933,37480611406061045989883948),(934,8449500604049652498496),(935,15089733919008555704326),(936,76775349875236576998113449),(938,1116971880478351369),(939,554003234286264358),(940,9334863232799689334808),(941,3219781),(942,3252549),(943,3318085),(946,3318087),(948,14942340130748496445506),(949,218259904036963),(950,14610298737421724516418),(951,136354274590840),(952,5704802357),(953,3318109),(956,37480611536681379444654146),(957,9335178527112722497698),(958,1044961022799651021),(961,88255274563524378078126124),(962,923334690366128264),(963,92368775725188),(964,1026900988382969956),(965,954843394345042004),(966,7896021699202881994838),(967,126457864577158),(968,1108007568553853107),(969,7895967656007152246870),(970,1035911485299957784),(972,963850593599782998),(973,990910679707410577),(974,15571148975),(976,139102651064468),(977,15503704236),(982,810728206269186100),(988,4575260956874259316784),(992,572014334193680422),(993,8389304397),(997,544996034964398118),(998,1117012568382251128),(1004,11342651525),(1008,756683903913345044),(1010,136354408792184),(1014,9224493560170953719986),(1015,990910129817403588),(1016,3911137635074820415554),(1017,70126220694607953212260484),(1018,118209446748295),(1020,15053034108739421585474),(1022,69825901404230),(1024,68726255263761),(1026,17114800341),(1027,122604070166615),(1028,14942245541958624911366),(1029,468430992672546863),(1030,68726255427661),(1032,98964503232564),(1034,1153027620231037090),(1039,2150098844208105591415719610859524),(1045,9371981942711529709673),(1051,1117012568181407864),(1057,468418345805676589),(1062,1117010369560707136),(1068,1144041314314608809),(1073,1121521665768611924),(1075,7121258459653295325332),(1077,8117436692174518567057),(1079,9445872501803837989012),(1080,8523395679932774629508),(1081,127558718431395),(1082,1035926878462746676),(1083,959359089875525766),(1085,1116972980930379896),(1087,3911029531088892821543),(1089,1035926876180766772),(1094,1139528915372613766),(1107,1139528365549494324),(1112,262470492369517728866528059396),(1117,2089213),(1119,9371810737204534894656),(1121,122060220809414),(1125,56631157776466),(1126,14430027929),(1127,81920394960978),(1128,69827377741886),(1129,77380403040316905036644437),(1130,563009333223923780),(1131,106115557040290),(1132,7674777876003038544008),(1133,68726255165485),(1134,382838957635182617),(1135,1040449722765156487),(1136,14905541229740003115052),(1137,463922444504342535),(1138,60479918055441),(1139,15503630505),(1140,1144034166146474110),(1141,69827176489022),(1143,981899629812654132),(1145,120960776315027),(1146,2015395),(1147,95119098388615),(1148,1787965337627672585),(1149,103366240919692),(1151,8449626720234194182292),(1152,1842030526073356337),(1153,32040039506532928642973762),(1154,120956212314173),(1155,140752388268240),(1156,936832844864520327),(1157,17181909145),(1158,2089126),(1159,2089138),(1160,1049444274347475008),(1161,1107991622883573922),(1162,69827377872990),(1163,135254360342681),(1164,140200686108848),(1165,122060287877265),(1166,441403896880578610),(1167,69827377872958),(1168,33551491928950896100589612),(1169,2089141),(1170,572024779621326918),(1171,139654017433777),(1172,17114833084),(1173,139100368961689),(1174,135802303979668),(1177,136905774579798),(1180,17181909208),(1181,12617949331),(1182,117110606307475),(1183,16510238783),(1185,17114316978),(1186,12752068743),(1187,558512880086581315),(1189,891805644482478215),(1190,122060287942864),(1191,140754468692149),(1192,57179973722149),(1193,140202229817554),(1194,84122639433780),(1195,69825901346878),(1196,936845490858893445),(1197,12617949332),(1198,105015844151461),(1199,1026904286045216792),(1200,14094074003),(1201,1745043),(1202,118758598451335),(1203,16980287669),(1204,12752117929),(1205,140200551743650),(1206,990909029164671124),(1207,1139537157682937943),(1208,990910679572848773),(1209,9445732879214299815996),(1210,77077581330112742876848290),(1211,1728678),(1212,9335052421375286984858),(1213,17114218662),(1214,16510140467),(1215,382843355748802580),(1216,17114800344),(1217,4612172453921019101205),(1219,1761443),(1220,1044962122512351407),(1221,563005484933062709),(1222,118757524668425),(1223,69827377725500),(1224,4612140928723359014937),(1225,572025878327337013),(1226,66801010639396920578080901),(1227,1040457422433755271),(1229,68726255222835),(1231,9298203974172413624516),(1232,1139514621721690274),(1233,563017030878896181),(1234,563007134804443172),(1235,16711852185),(1236,12148048020),(1238,16980336855),(1241,55531042111558),(1242,139100905914530),(1243,626464158473250091408106291333),(1244,1071983720075411622),(1247,1126026915603955899),(1248,1108009767845683387),(1249,16980025491),(1251,16980025477),(1252,69827377856604),(1254,51133398310982),(1255,262472003489939295253937274900),(1256,1026926273861558336),(1257,1148555905367113890),(1258,562985691106377760),(1259,68727664549933),(1260,140750441808034),(1261,140754200338601),(1262,68727664844892),(1263,69827377799260),(1265,32947139713126520442175554),(1267,121510330744965),(1268,1040450275608510671),(1269,1035926878865449012),(1270,12617949348),(1271,1040450275608510599),(1272,105011884277870),(1274,382843355748802585),(1275,7674714822309720457352),(1278,9076694398458353827972),(1279,4612100396326712680473),(1280,58035080926042198874169369),(1281,4612172464368527114300),(1282,869298644079460514),(1283,103915996954786),(1284,8560320698774942154901),(1285,68725651431484),(1286,140202498285778),(1287,8560320698774472466596),(1288,756695457309204614),(1289,35738288914449),(1290,99517749108884),(1291,382835108740366361),(1292,1126004373065261234),(1293,92368640614409),(1294,1044962122512515238),(1296,69825297104947),(1297,106115624206397),(1298,563017031013433421),(1299,414379000178581529),(1301,127006479278144),(1302,13691838654),(1303,14429765779),(1304,8560320698775009263749),(1308,562985691106246673),(1309,35738154639377),(1310,936845491127328910),(1311,563000534983155732),(1312,161085299392611),(1313,16510337075),(1316,9445854487954815623337),(1317,135254830145749),(1318,14899372174),(1319,106115557081250),(1320,55531176370196),(1323,125906699329705),(1324,990910679572709445),(1325,990910679707410631),(1326,4058752127208035762198),(1327,563009333223759925),(1328,57179302404104),(1330,69827176489054),(1331,140754200477909),(1332,136905708183745),(1333,990895283725566097),(1335,16711868609),(1337,1108005919353659590),(1339,140204511518913),(1340,117661570228367),(1341,1153061709118619838),(1342,8412580035474758303764),(1343,495453140528439334),(1345,21103644603738430964414118423249166382),(1346,139654017376430),(1349,1148539965200285894),(1351,118758464233607),(1357,68727664844860),(1359,9076838540034976899143),(1360,563007134804508708),(1362,14496768133),(1363,136904701681880),(1366,140750441693329),(1367,1071953480082833553),(1368,37782953658532082238308398),(1370,56631157776406),(1371,139105000169660),(1372,140200686010534),(1373,103366240018453),(1374,14832746643),(1375,56630687973398),(1376,9076843046387410083975),(1378,8560320698771720708229),(1379,131407545172048),(1380,57179168186376),(1381,224308828561485),(1383,17114341538),(1386,119860593524904),(1387,135251876716679),(1388,15503605895),(1389,495453140528324646),(1390,122057334734993),(1391,1031423832416747653),(1392,135255970693295),(1393,69825900970001),(1394,15503704245),(1395,131407076245671),(1396,69825968529502),(1397,572023680378134576),(1400,1818799),(1402,66527701630993),(1405,999892036881621127),(1406,572014334193623078),(1407,1153027619291496610),(1409,83572548050968),(1413,1581222),(1414,70126147164342885991891080),(1415,1130533264211607716),(1417,16711663797),(1418,17181909224),(1419,314474552821487180411505754172),(1420,69825901404198),(1421,59380607868976),(1422,1144039658134085701),(1424,99517144924293),(1427,1135032458745421929),(1428,950352440980553860),(1431,76170886956420412948971652),(1432,544757998046166471821327204422),(1434,103366241173637),(1436,37782916828106975730901013),(1437,8560329703775375245478),(1438,91267988955239),(1439,8120885333),(1443,7822234720708013883476),(1444,127006345150630),(1445,7181500464),(1446,124804368728071),(1447,3173137230899041058820),(1448,50583642480660),(1449,9408979013656687059092),(1451,1139542110183596194),(1454,122058542555271),(1456,69827377815614),(1457,8117540287063797440645),(1458,69825968529475),(1464,391859898503315476),(1465,130299510718544),(1467,7181500496),(1469,59380608000079),(1472,138553766772803),(1473,16912310332),(1474,69827377799228),(1475,9298185950421410545724),(1476,8412706206641659805877),(1477,8389484636),(1478,118761685901510),(1479,68725651284027),(1480,69827176046639),(1481,140204511641822),(1482,60480119504941),(1484,58830852235300),(1486,563000535318634528),(1487,4612154448320146350157),(1488,4612172464368527310916),(1490,468418346409467921),(1491,47833453633555),(1492,468430992672809039),(1495,468429892825489444),(1496,69825297104943),(1498,69825297129531),(1499,56630687506451),(1503,572025876515348512),(1504,108312969494662),(1506,1026940575633997924),(1507,76170185763930494244798588),(1509,105011884277854),(1511,69826370846779),(1512,563007134804647996),(1513,981902380337037398),(1514,9408947493957323702462),(1515,122060287959250),(1516,50583642480708),(1519,14295769269),(1526,122060287959206),(1527,4612154448319676424245),(1528,77380661420849021262217422),(1530,4612172442925298786324),(1531,990904630581035153),(1532,936845491261546636),(1534,959366238379032738),(1537,121509860868160),(1539,563007134804754509),(1540,495453140528414807),(1545,807168341448901064183173906457),(1546,60480052568151),(1549,7084310912915574169664),(1550,68725651497020),(1552,563009331411722260),(1554,2535563671855448907461402672087084),(1555,47830433693703),(1556,69827377815646),(1557,139104933036248),(1558,572025879065829424),(1562,1121531562515169449),(1564,563007134804508732),(1567,851279296895164548),(1568,17114800281),(1569,69825901109265),(1570,4612154448318535573557),(1571,125355600846953),(1573,66527366406229),(1575,118757524643975),(1576,6913015887),(1577,126455112474729),(1578,1148557008704356527),(1579,76473782494107423842148514),(1581,92369245610118),(1582,56631157776469),(1583,1121526065091354820),(1584,99517077823622),(1587,139102651064516),(1588,2150168177918503742550628370685956),(1589,468429893161099300),(1592,57179168251921),(1593,1035925232349929606),(1595,55531042127892),(1596,57179302469649),(1597,15369412781),(1600,1153058409174204585),(1601,1044962122512343215),(1602,9150233644881338966041),(1604,990910679573217413),(1605,131406539243695),(1606,42540326447457316186207768835021832217),(1607,14026743875),(1609,66527702065219),(1610,9408915964910768808070),(1611,9408965512754081022142),(1613,122060556402769),(1615,5839020054),(1620,68726724984891),(1621,71335183677961894102401192),(1623,16980025497),(1625,17593863929873),(1628,16711360660),(1629,136904097587413),(1630,92919001415825),(1633,38085074455495893286748226),(1634,2089190),(1636,136904768495769),(1638,17114800360),(1639,999917878962151559),(1640,8523669571),(1641,16712007895),(1643,6308945987),(1645,81917643235378),(1648,138003609223383),(1649,9371513495230343659596),(1651,140202498195649),(1653,6778675277),(1654,88255274473445787856699396),(1657,1153061706366836926),(1660,990904630581084305),(1661,60480119382033),(1662,138554371571901),(1663,1108007568822436055),(1665,1062977070777794597),(1666,1918569481602930360324),(1668,118210252128422),(1671,16712007896),(1673,572025878931316789),(1675,140752388325457),(1678,10268770325),(1680,3136216737647807332357),(1686,2150158270771006118243477641109550),(1687,16510337187),(1688,563017030610559046),(1691,69825901404247),(1692,14295670948),(1693,76775866388575340004229286),(1694,837766848812695697),(1697,69826371084375),(1702,122060220711065),(1704,170158797597617918186886011465999340421166),(1705,16040902799),(1708,990910679572062229),(1709,16711360533),(1711,118761685459079),(1712,117108257226888),(1713,116010624778388),(1714,17114521813),(1717,140752254075087),(1719,35738154803232),(1720,1433769),(1721,68726389776420),(1722,76473782525632611971645460),(1724,3984965138267337367585),(1725,17114800343),(1726,122604070322279),(1728,127008022741145),(1729,136354877866089),(1730,92919001415815),(1731,1148555359436914863),(1732,68726725025851),(1733,118761551708308),(1734,1139532215585603648),(1738,140202162667718),(1739,140204511772865),(1740,563017029805154349),(1741,2576128491667288936085707345477676),(1743,119860794368133),(1746,1116976830227726456),(1747,12876304794493026664514),(1753,1153060609606852813),(1754,108099036849946628),(1755,3910970977696532979718),(1757,16980582615),(1758,136904567357609),(1760,122060287959187),(1761,130306893258900),(1763,1728702),(1764,32039965719555534293139522),(1766,247607957346947703477347958790),(1767,572024230133956687),(1768,74357719601440902302318798),(1771,4685941421315644186672),(1774,1148545463832322223),(1776,116561924366485),(1777,9076870068535266394247),(1778,122106193731505510781763628),(1779,382835107062530056),(1780,126457663250575),(1781,14647106646730057334788),(1782,130857387729065),(1783,117661570228361),(1784,135252883685548),(1787,12147957896),(1788,139102651064453),(1791,16510263444),(1792,59380607868999),(1795,495453140528324659),(1796,140203706032318),(1798,16980582613),(1799,1121515618052923526),(1800,495453137709432877),(1801,891803995416363143),(1802,69825297096763),(1803,16845881510),(1806,2150185501824687082370019671310342),(1808,1035941177348726927),(1811,139104932765864),(1813,1035949973911953598),(1814,140200484683942),(1815,1148515773058433088),(1816,1319612968828518444),(1817,68726725238869),(1818,140754468946156),(1819,17181958394),(1820,98410317652004),(1822,563007134938996821),(1823,139102718173331),(1824,495453140528382039),(1825,119688268305299409180672066),(1827,88255422209552704338296836),(1828,17614096554156082120614521895129235460),(1829,68723436593188),(1830,247613398103503846055725809668),(1831,454910295635566617),(1832,120960709206224),(1833,14430150864),(1834,21103644603738431038246131261432184836),(1836,69825901322327),(1838,13893091473),(1839,69826370871355),(1840,1148557008704356514),(1841,12819202210),(1844,1892524),(1845,68726725271643),(1846,15089828501747556081668),(1847,68726724976693),(1848,1153061709118423233),(1849,990909028627521669),(1850,106115624304689),(1858,140203236147366),(1859,14905446625006944878609),(1866,792729751416569992),(1868,12953387134),(1871,76473782489603824013181073),(1873,38085074455497542554189890),(1874,14905446628856040955950),(1875,972870438513442961),(1878,140204712976546),(1880,815235105438089240),(1882,95669055668379),(1883,9335043388883439091857),(1886,17114341545),(1887,140191759507476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2715724 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a6074848d0f8d 0xbb441e828b1065 0x20640e082ab10b2 0x3a445388471076) (w 0x243442480b1108a 0x274c4df40e98382 0x10d43a0420f840a 0x2062122ce330c16)) (q (w 0xc341ec40e981d2 0x21244f582798602 0x2334315838b1726 0x163c25189170a12) (w 0x3a441f80b1108a 0x33ec3d3428b8c92 0x163c145813c85db 0x3a441f80b1108a))) (q (q (w 0x18ac461428b88b6 0x38ac1e68a2c8697 0x5cc72e8e2087b3 0x11861c58301061a) (w 0x3adc13489590225 0x114c2ab88ef15ba 0x1184461863308aa 0x13a44f58cfb0f4e)) (q (w 0x211c40c88110a12 0x1924145883f0fce 0x21140748875027a 0x2d82145c0b108b6) (w 0x192441f8485927e 0x21140748875027a 0x18cc14580b108b6 0xccc28d8c96891b)))) (q (q (q (w 0x1924315848d1092 0x3a443a845b027a 0x1262246c0b1108a 0x1924199851b07b2) (w 0x126423082ec87b3 0x21244f58c2909e6 0x1924145848d07b2 0x20fc22d8875027a)) (q (w 0xa2e058884501d2 0xa44778c430f4d 0x35f441c84e30a6a 0x1b4c4238659107e) (w 0x211441c8107114e 0xa2c19b86970162 0x1c243a4402981d2 0xee438a806b00d2))) (q (q (w 0x21142c988351082 0x2edc75183350162 0x12c401488351082 0xe4417588a7108e) (w 0xa2c41c84ed1076 0x20fc05888450b26 0x16f46e442ed81d2 0xbb43e382d306d6)) (q (w 0xbac25888351082 0x20e4276883b0722 0x2c442285930516 0x2062176c0e9107e) (w 0x1a0421087ad15f6 0x258c41d839108d2 0x5d43d385750666 0x190c14588390fce))))) (q (q (q (q (w 0x20fc2c980291092 0xcd6058884501d2 0x10cc1da836b05a5 0x12a441d85310722) (w 0x20e419a87c701ee 0x20fc2c984f30516 0x2c442282ed01d2 0x3de145883909c6)) (q (w 0x197219ac4e109b5 0x1a0c12b861318a2 0x2b2a1ecc3470d02 0x108612b87030e76) (w 0x184430684371241 0x196c33b8c510842 0x210418a44218c26 0x220c2ba883a862b))) (q (q (w 0x2e745c783150646 0x13cc19a884701ee 0x20e401488490c86 0x20fc2c987e70516) (w 0xbb4058884501d2 0x220c045883a862b 0x1d7434344618716 0xc541a282570c0e)) (q (w 0xf64210867d0b8e 0x2e745c788351082 0x1f9c19a884701ee 0x2c4422883f0b26) (w 0x190c279846105da 0xa2c41c80291092 0x15d441c40f781d2 0xd3c604428b8516)))) (q (q (q (w 0xe4446586190666 0x2114074883f0b26 0x3dc01488490162 0x2124287828b1076) (w 0x5940e540298052 0xaac578849900ba 0xc7c0b986491b8e 0x15c40d98ab881ef)) (q (w 0x39c423085df0c5a 0x21d432183210d72 0xa441980e9107e 0xa02145c0b1108a) (w 0x41c4f5883b1106 0x20cc074883f10ea 0x41e05888450052 0x212428786c90515))) (q (q (w 0x41e0148833020e 0x357c09c8aa508e1 0x41c09e864901fa 0x2c442280e910ea) (w 0x21241908e0881fb 0xa441985df13d6 0x2ab4138428181d2 0x2122138c6c905fa)) (q (w 0x15c40d98271167a 0x20cc0a488470fce 0x21d409e86490052 0x2114074883f020e) (w 0x240a09ec2810162 0x21244c78c29098e 0xd541a686c905aa 0x1f0c00288351082)))))) (q (q (q (q (q (w 0x38c3078255071e 0x20cc0a48847027a 0x41c41c80fd0052 0x3a443a8281107e) (w 0x2122058c0b1108a 0x2c41868321123e 0xa44198149108e 0xe2c10140298502)) (q (w 0xeea058c9b318ee 0x35e433f40e380d6 0xeaa074c4370b8e 0x29c55e40fd87ae) (w 0x4f61af8464820f 0x2f4a101c42b1bd1 0x293a138c4d709ca 0x142c5e942818ff6))) (q (q (w 0x24f45e3428b8a02 0xbb64098a0510ce 0x9f406883190555 0xbb2068c04f1026) (w 0x13c06881bb037e 0x18fc33586b681a3 0x13c59f888685db 0xc563128dfe85fb)) (q (w 0x28ec05c82d50109 0x5d4036812d01be 0x99474a408584ba 0x14345e24321949e) (w 0x10ec46c43358a06 0xd7e0498334869f 0x51c14381571431 0x2f1410287890cde)))) (q (q (q (w 0x1ffc05380a5013e 0xd7c04680930122 0x244731835f02e6 0xb341fc41478ffe) (w 0x5a405287ff040a 0x105c2b4870282af 0x229446e88d10d46 0x214c4ff84c910d2)) (q (w 0x22b4455865705aa 0x25e425e815f10d6 0x55c1038abd141a 0x51c3ff8bc5095e) (w 0x5a4053830d0282 0x1f4c07d888701b6 0x36e07c802901e6 0xb14102822706a5))) (q (q (w 0x36c55e843d02be 0x5040a387ff01f6 0x56a06dc0a5014e 0x51c05380db157a) (w 0xcd40b640db8282 0x10f419a415789ce 0x55c0af840b018e 0x51c3ff80db02da)) (q (w 0x41c0b540db8282 0x18f415741078282 0x142444a8b3f1152 0x56c07d80d9110e) (w 0x5040a3816f020e 0xac1f740d981b6 0x1c43c402b8426 0xed454f860e800f))))) (q (q (q (q (w 0x1fcc14282b481b7 0x41e2cf8647132e 0x29920a3c9ef03ed 0x103c4484157924a) (w 0x144407e4227913e 0x43407d81f681fb 0xb1628183f8850f 0xb360e58c731d29)) (q (w 0x224a19ac0eb0db9 0x340a1a9c8a1167e 0xaaa1afc5bf06d6 0x2cfc44443ab80b2) (w 0x39bc38143d9912e 0xfe65ef802887df 0xb8c1ee82110531 0x89c068882e8843))) (q (q (w 0x4ec3ee40d1913e 0x11864b788968277 0x392217ec2fd1129 0x7543e7447181ce) (w 0xa540708dcc83ab 0x130e2ee8caa891b 0x6b41e6800f03a1 0x317c110899f0446)) (q (w 0x6b62ce85410c72 0x5ca0e8c4a1154d 0x19c431a8221854e 0x130c00881f908b2) (w 0xf5c2158427070a 0x129c70781ad079a 0x15f40e4857b0016 0x2a9c2a086390b3a)))) (q (q (q (w 0x116411087ec854f 0x2cbc0fc80110592 0xf5c216842f0986 0x160412581c7079a) (w 0x2c2ce85410c72 0xff426141f9894e 0x7e454281f51956 0x2c2ce8541035a)) (q (w 0x16746668aa7054e 0x12ac16741ad83a2 0x2c0e88aa7035a 0xca40fb41ad85f6) (w 0x309c70e41d19ce6 0x88621e853883f3 0x42617d81090f89 0x92e53386d11035))) (q (q (w 0x1f146208b851061 0x424014824b05be 0x3602084c2fb0c72 0x2944411424b80a6) (w 0x1f146ad82fb0496 0x42608481d505f6 0x20920eac5ad1351 0x42617d81ad0212)) (q (w 0xbec08484ab0f89 0x92e40288308213 0x264441082df170a 0x87e10f8530854f) (w 0x1b1a153c2a71049 0x6b417d88250b2e 0x2082164c10901d6 0xa9c164881b14d2))))))) (q (q (q (q (q (q (w 0x42417d81ad0c72 0x43c4b881ae8213 0x9f42538d3909c6 0x75456c818a854f) (w 0xa9c410882504fa 0xbec0d681090052 0xbec6dd85ce8213 0x61c7138109030e)) (q (w 0x2212084c2fb0212 0x281c0b041ad90c6 0xa9e0858b4683ab 0x1efa164c0eb16e1) (w 0x13a429c42cf9476 0xf5e2e08ba085f7 0xdfe00a89e706fd 0x1f421f7c2d107dd))) (q (q (w 0x117414844279992 0x165c2e083d70d8e 0xf5e16a8b848523 0x2692163c44f058d) (w 0xe1e2e08a03070e 0x31a215c3711041 0x94649385ff04a2 0x358a00ac0150969)) (q (w 0x10b65b1811112e2 0x1364217c01b0dcd 0x10ba22cc4e7157a 0x10f4298401f803e) (w 0x56c046843e885f 0x240a22ec00f0de2 0x3bc42844b58cbe 0xb5455d44db909e)))) (q (q (q (w 0xdc45e886c71542 0xa2276c0290b2e 0x259c0144501940e 0x5600d80148a57) (w 0x1cba2a3c5e71561 0x12fa138c4cf04e2 0x1d040de44bf8a36 0x146e52c8c70837b)) (q (w 0x154650189830529 0x240a161c36b0585 0x1b441ab45578822 0x27626a809c86af) (w 0x154226ac4e311e5 0xa522a8c5c11336 0x37c0fb8a8f12fa 0x18f409a84a5154a))) (q (q (w 0x242c368881b05be 0x129607781870956 0x129401481010269 0x18f46ff44a58956) (w 0x161617f84d28ae3 0xb1c32984750b4e 0xb1e08484a709c6 0x13cc28485b91045)) (q (w 0x61405d815a8b3b 0x14c448d8ad5028a 0x2a0c38c40bb85fe 0x16e43518e5f0622) (w 0x132405d84a11046 0x20a440e8a01098a 0x61c32c86d11036 0x167425d85e10d96))))) (q (q (q (q (w 0x42441386c51062 0xb1c41087c50ae2 0x316a05dccb90c7a 0x72a163c4ab189e) (w 0xa1415782b1065e 0x161424745ad8f0e 0x194c08985a709c6 0x614242863304fa)) (q (w 0x209c2d68017013e 0x1b1441886cb030e 0xb1e163863d0212 0xf401b82cd1679) (w 0x1b2c0c382c7001e 0x4243628831104e 0x95438c8b60807b 0x128429680cb1046))) (q (q (w 0x23440e803d006e 0x42441385e10b22 0xf605d86d11036 0x20c401e86cb105d) (w 0x18bc162403d8d8a 0x33f441285630c52 0x1f1440d840f1322 0xc8401488210b9e)) (q (w 0x3fc0228043006e 0x11740af810b021a 0x10f46cf84590de2 0x23400787e30876) (w 0xbe401440439046 0x9545718830808b 0x2ab44ec83490f4a 0x1b4408488270fc6)))) (q (q (q (w 0xb36269846c858f 0x2e4430742f987be 0x121659a80288693 0x161603580e70251) (w 0x209a31acdc913bd 0x285a31cce9916c2 0x3ac30d86190a92 0x30402d878e8a93)) (q (w 0x19761018091147a 0xca673983290f0d 0x19be41381091059 0x19c62a98c450329) (w 0x127e43b849f0269 0xa233bc1030f89 0x43c014467f8e8a 0x1b5e40d82df0d0f))) (q (q (w 0x28fa36ec1010051 0x144467f46e785be 0x1c264c788308a23 0x358c329855b035d) (w 0x18cc3128475085a 0x3020d7c02908de 0x1bc2060c1710816 0x5bc0b9891b013e)) (q (w 0x293c194442d9cba 0x994063809f014a 0x2cfc410804f0da6 0x752132c7e3105a) (w 0x102c0b5410f821e 0x15044dc414d829a 0x209c08485830b56 0x143c41882510b3a)))))) (q (q (q (q (q (w 0x16402d81731cba 0x10c20eac09f015a 0x101c1328ad50d56 0x394c253846b1046) (w 0x14c4056818500b6 0x8740a781670a6a 0x31c3f181d50596 0x18cc14e414f813e)) (q (w 0x18ac34942659b2a 0x12b413286d31186 0x53c4f6811284cb 0x5c0a181d512ba) (w 0x27c0638909001e 0x139c2868ad4829f 0x6140a7815f02da 0x864121414f813e))) (q (q (w 0x5543f183210196 0x316c03f41d582a6 0x5340634219813e 0x75410c81530fc6) (w 0x2b5405f8184829b 0x209205fc43b087a 0x33f44108b0f1322 0x30fc07d84bd105e)) (q (w 0x1e1c4da87c50052 0x27c0528c5b18c2 0x2fc19080c11036 0x10f421d8ad50a06) (w 0x1f8c0aa8153029a 0x2dc27a8634817f 0x7f41c98e4d082a 0x196421c8c710772)))) (q (q (q (w 0x18d408f40b78b36 0x17c41c984f509d6 0x1c44389875b0db2 0x10542cd80b702f2) (w 0x207409480e701c2 0x20b459f8e991052 0x238205bc81b058e 0xb4454d82bb05b6)) (q (w 0x28941e540fb8cb2 0x1ce429b85e909ea 0x1c8407d81971c96 0x45c08a8e6d0dc2) (w 0x5e207dc65905a2 0x183c3a184390e22 0x17a45c884f5144a 0x53632c84150a6e))) (q (q (w 0x234423f84eb1b35 0x5560f987530626 0xb6c65482750d19 0x1ac096814d02aa) (w 0x10542cd82d101f6 0x53608b81150cb2 0x2b940d98afd104d 0x20b42cd8e990556)) (q (w 0x39c0a64155858e 0xc7c0aa802901f6 0x166c19b8829103a 0xb1c4168e99082a) (w 0x121c5d38e5481f7 0x17a41a4414d89d6 0x9d45c2848c83ab 0x7ce32c82d105b6))))) (q (q (q (q (w 0x9dc070813f01a9 0x1b6c38684f508f2 0x7cc39a87390be2 0xb440a683b103aa) (w 0x105464f80690cb2 0x375c1a240d58b36 0x22f4027888a827f 0x8661088aea829b)) (q (w 0xcec14b80270259 0xaee36d848d01ce 0x9ac51e816310d5 0x102c063426b8632) (w 0x59c00f809302be 0xbfc298850302d2 0x942e8888882cf 0x26b4189c88502d3))) (q (q (w 0xbfc0b3843d0e6e 0x13a4449830d0fee 0x2214144816882cf 0x255425641699126) (w 0x5a4014830702ba 0x26b435886c10d96 0x5a6274830d028a 0x257416585d904c9)) (q (w 0x50c05680c700b6 0x57c0c5895502c6 0x9ac01483070e7e 0x1b2c04987f709d2) (w 0xdc08942658a46 0x31c06182411d6e 0x10c2120c14102c6 0x3adc39b83a1049e)))) (q (q (q (w 0x2340a5809303ee 0x1fdc0b181410482 0x1fdc0488adc82c7 0x26d42058bf88483) (w 0x12b40b1824102be 0x148c29684e90fee 0xc4a0b1c6cb0512 0xa2418681630946)) (q (w 0xd3a0b1c6c11126 0x40475b828d00e2 0x29c18384e90fee 0x2c2d58b3a80e3) (w 0xe842fd88df0392 0x29c03884ad111a 0x58c01482650e6e 0x1b04365852d0a46))) (q (q (w 0x14d404f817300e3 0x14244d6841f111a 0x148c0b9410189d2 0x90621e839882c7) (w 0x24c08489090959 0x14342dc801f1112 0x93e120888509e6 0x93c29a807102c5)) (q (w 0x24a444984e90482 0x27c0148101060e 0x5c429681688203 0x4042818145129e) (w 0xa32080c029013e 0xc1c08082658316 0x224a080c4e90052 0x14d4287824f849e)))))))) (q (q (q (q (q (q (q (w 0x27c27481630d62 0x58c284817282c7 0x14241274163813e 0x5a403885350a1e) (w 0x9020b1c4e902c6 0x58e04f8163030a 0x26d401b80a50181 0x7dc55b808d08ba)) (q (w 0x199c27e84bd111e 0x10ec29082410de2 0x13a43fb843d0a5a 0x5a40b740c182c6) (w 0x7a0b4c0c1028a 0x29405389b519f2 0x26dc00f424f82e2 0x2940538eb7040a))) (q (q (w 0x5040fb8173011a 0x5a4038824f0286 0x13a429a81630fee 0x16e444440718182) (w 0x14244498885004a 0xa2403884f30a1e 0x2c2d540718202 0x1cc6f780590b06)) (q (w 0x941838265015a 0x1b2c12885b91112 0x7c44282fb0126 0x140c28488930482) (w 0x1c417f84f30a1e 0x315c0b840c189d2 0x57c26e809f0012 0x1fdc014830704ca)))) (q (q (q (w 0x14c412081450cce 0x40606084e900e2 0x40414481670859 0x1c406085330d82) (w 0x10dc1dd407189d2 0xc0c01440c183fa 0x58e0cc80288203 0xa20b3c29d0051)) (q (w 0x69401441698542 0x666159802882e3 0xa20d2c29f0051 0x23ec01441fd854a) (w 0x44e1448112849f 0xa2085c10b0051 0x41401440f981f2 0x4460888028820b))) (q (q (w 0xa20cfc19f0051 0x9fc014425184fa 0x6860d0802884cb 0xa20d3c1a70051) (w 0xc1401441ab8356 0x9f64f6802884d7 0xa213fc2891401 0x271c014428d9bfe)) (q (w 0xa7e50a8028853b 0xa2150c9a10051 0x2b7c0144247848e 0x37606e8028854b) (w 0xa2159cb210051 0x256c01442cb9712 0xbfe5fe802885f7 0xa2181cb130051))))) (q (q (q (q (w 0x318401443059246 0xc4e63d8028860f 0xa2091c1230051 0x32bc0144329925a) (w 0xd265728028868b 0xa21a7ceb10051 0xa6c014439991ce 0xcb619680288537)) (q (w 0xa2205c93b0051 0x2d4c014441f94ae 0x11ae49580288863 0x32aa23cca490051) (w 0x270c014447f8512 0x961448024890f 0x1d62066c0cd0051 0x1814014448d8512))) (q (q (w 0x6260c48028897b 0xa2000c2890001 0x24f401444dd9bee 0xbc6178802889fb) (w 0x77201fc289007d 0xbcc01441dd8512 0x62e0c5802885e7 0x66a005c00b0051)) (q (w 0x1684014419b8512 0x156e6b180288a43 0xa209dc13b0051 0x34401445838f1a) (w 0xc5618a802881a3 0x130a153c2a70051 0x15c401442898512 0x43e08780288987)))) (q (q (q (w 0x285a014c1550051 0x22220aac4650c3a 0x14422b8c88f0212 0x1f44fb459d8946) (w 0x38cc1bb83ee8b43 0x203432c85c11b9e 0x89c44288651132 0x17662cc83530b6e)) (q (w 0x3b60768d210531 0x1d422f8cebd1045 0x30a2302c59f0a82 0x208c3028897139e) (w 0x22543e188651132 0x89c2cd80eb0d8e 0x1a3634b88850b6e 0x1a41868a23103d))) (q (q (w 0xee448f825506e6 0x179c35483b503aa 0x108434682e904f6 0x89c43288990cb2) (w 0x2214075859b0b6e 0x1a342f883528d1b 0x38cc6e783ee8be3 0x11420f43ef8cb2)) (q (w 0x89c44284ed112a 0xd32346c8230b6e 0x180c48f830d11ae 0x226412a8b9107de) (w 0x1b6632c88650ff6 0x1f41a681530261 0x10e43d885a104da 0x2d84307830d0866)))))) (q (q (q (q (q (w 0x181444b86d90bc2 0x3af41a985d9112a 0x208c34685f10fa2 0x89c442859b0f86) (w 0x167c41141538b6e 0x225444b85410026 0xf745c28c290b7e 0x1a3c2df85ca8b43)) (q (w 0x373c73586348bb3 0x34b22f8c6590b82 0x183473582b71722 0x245448f83dd1b9e) (w 0x2a2a302c659144a 0xe7c28b839b0c5e 0x1f4c4af8c388737 0x15c407788968a2f))) (q (q (w 0x30945cf87028ae3 0xcb2346c5c11c66 0x17f2196c50114d6 0x924064468f95c2) (w 0xb3211fc501047e 0x35ca166c49b089a 0x1bcc4f146d98322 0xeba378c98f07ba)) (q (w 0x227a386c4770292 0xeba389c8910aea 0x1c4c0a4884f0aea 0x10e405487bc875f) (w 0x217413788130c1e 0x2c9a054c3af0e1a 0x2a441786ad0572 0x2a634b83af0e1a)))) (q (q (q (w 0x1e4215cc0ef081d 0x142432486f702ca 0x116c113885d105e 0xebe054814902cb) (w 0x103e139862d1ae9 0x28ac42a89cf0f81 0x1f24075840f1a12 0x39746c685310946)) (q (w 0x10d41f384390f52 0x183430785bf0866 0x142442582b90b36 0x59426d86490332) (w 0x8ec05483af08b6 0x7bc1888231046a 0x292a054c30d045a 0x166c42d41658c8a))) (q (q (w 0x14240b242318212 0x249c0ef810682cb 0x15042cf8ded10b2 0x18044f841078382) (w 0x16fc20780b1056a 0x153442e8615098a 0x15241488a7d08ce 0x216c2cd864501d6)) (q (w 0x77e4e888530212 0x206c0e081070732 0x213c34b85090fd6 0xa6c242410782ca) (w 0x7040668c1b0566 0x14d2066c2510fd6 0x217436989df098a 0x33440d423b8d2e))))) (q (q (q (q (w 0x15141b340cd8022 0x12642d5862f08aa 0x10ec11d80cd0732 0x214c4e88c710f52) (w 0x142432287eb0016 0x216c0b2884f0b36 0x336083839f0212 0x206c515874d03bd)) (q (w 0x159c083839f019a 0x3362848165109e 0xd940ce8ac51619 0x41e2a0828512ea) (w 0x111c0efc4350a4d 0x11941db83b5098e 0x2dcc2b2423b88ce 0x300c11d836b1a2e))) (q (q (w 0x198c0ce885d0f86 0x41c15a8e2f0d56 0x212c3f58ded0bbe 0x42442d859b10ae) (w 0x41e1c5839901d6 0x111c2228ceb03bd 0x214c53e80b10836 0x2cec1c583a5020e)) (q (w 0x191442b884b0736 0x213c1cc80eb0a12 0x41e084885b02ca 0x217424c85730401) (w 0x214c53e86c70882 0xe6407581070b3e 0x217c2cd881b1456 0x5944278645019a)))) (q (q (q (w 0x336284810910b6 0x5a2083c31517ad 0x1dfc27c41658c4e 0x148c24c41698e86) (w 0x20043d841df892a 0x164471e429b9d4e 0xa6c06f8bf48567 0xa6e25582df0b82)) (q (w 0x18842e585bf1c69 0xf8c3658c2b110a 0x208c2c6829b113e 0x42444b88950956) (w 0x23943d8429b913a 0x225c2f084ab1d4e 0xe6662088a10212 0x12ac1cc89650b05))) (q (q (w 0x227414d8823112a 0xd5c20c889e8537 0x42444b87fb1046 0x227414d8851112a) (w 0x42471e88968733 0x227c08e84270b0e 0x299c44284ab0ca2 0x1b441cc88a11266)) (q (w 0x227444a829b10a2 0xa6c6de88228537 0x9f214dc89d0956 0x1b241a843998542) (w 0xa0645083270502 0xc9c14082611231 0x52140c8231142 0x2f5200ac451089e))))))) (q (q (q (q (q (q (w 0xc6c35a43278c46 0x155467e81fc8637 0x4342a088fe86a3 0x19d40fb81cb0706) (w 0xaac0b9824900ba 0x138c28783330fc6 0xdac4b6438392c6 0x4340878c451286)) (q (w 0x17433a81f7012a 0xccc15581730492 0x1f8c4128c4712c6 0x143c34b8e991036) (w 0x20b445d882f09c6 0xbc4014405d8706 0x2cfc6e440298fc6 0xf741f6881d1052))) (q (q (w 0x24542f586590d02 0x43e15c826e812b 0x8b4348873107e9 0x138c0ae8143040a) (w 0x20a41c8859309d6 0xb8416c881d0fc6 0xb5436b81fd034e 0x209408782df066e)) (q (w 0x20744148c150de2 0x2cfc410891509ee 0x314c2b7415d821e 0x112404a82e11b6e) (w 0xe4447184810c32 0xc44187815d0d3e 0x25608785671052 0x314c37884eb0d21)))) (q (q (q (w 0xe4427b85ed167e 0x159c04a88d1123e 0x256087881d1052 0x142424f824d0271) (w 0xdac09b415d8936 0x3944219844d08da 0x166c28483df0936 0x113424d8d8a826f)) (q (w 0xc3451684908493 0x93628283cd0c72 0x1bf43d2843b1299 0x5743e2824d1036) (w 0x1414226849b13d2 0x93612480df026e 0xdac638879b0f49 0x9344178c6709c2))) (q (q (w 0x5743e2859b026e 0x14344a641378936 0x1946b0415d8876 0x40c169836b1592) (w 0x31c46ac8128849b 0x9343e28a1b01f6 0x1e9409b8823021e 0x146a137c4e302ba)) (q (w 0x43c3e28a3b0dae 0x263456442f19036 0xbc408182d306d6 0x5743d284e304de) (w 0x5762cd81371046 0x11d41f9801508dd 0xb4e1ef810304df 0x541c48a0d0da5))))) (q (q (q (q (w 0x1bf43d2843d003e 0xb4c3e2826f01be 0xf7c027864b1036 0xb4e09b882302ba) (w 0x444236802907e1 0x3ec094806b01aa 0x3a640ae83df1052 0x4dc411810f05a6)) (q (w 0x57400a867701be 0x1e942cd824c8053 0x1f82088c029087a 0x10f408887c501f6) (w 0x208c08780df0052 0xf7c13782d3026e 0x24141c3402982ba 0x5426983ff104a))) (q (q (w 0xf7c23a846f089e 0x208c087859b02ba 0x3ec3e24015826e 0x17c422484830206) (w 0x116c40e88290c6a 0x43c2cd8e99082a 0x44600a81371046 0x1f1427980fb0905)) (q (w 0xbe422081030a62 0xf841e88111104a 0x208c087815d07be 0x5600a8029026e) (w 0x57400a82e7003d 0x143c36940158052 0x13c325894d0a72 0x4dc411815d07be)))) (q (q (q (w 0x12f200ac0150052 0x206c16a82df0016 0x290c15d4029904e 0x130439a830d0726) (w 0x2ed446886470016 0x1bc441283ed0896 0x1c145c2898f07ba 0x2544eb88270052)) (q (w 0x20a44188659082a 0x206c271845b103a 0x208c25487c5021e 0x172014c015026e) (w 0x4aa014c0290c96 0xcdc41480d5016e 0x3ec08785851d32 0x4dc411810f07f2))) (q (q (w 0xa400a84a90f8a 0x5465d882c802b 0x138c0d740298a12 0x13dc18882c080bb) (w 0x299472f86a31cb2 0x208c163881b103a 0x209c2f086590052 0xa600a882d0212)) (q (w 0xa436b82df00b9 0x20b425382c71036 0x6d2014c24b002a 0xa4417405d802a) (w 0x5600a882d00ba 0x34246db80a104a1 0x8d430b830d00ae 0x299435381570366)))))) (q (q (q (q (q (w 0x20a42c787c1176a 0x128432640298bc2 0x29943098029105a 0x208c2f086a7061a) (w 0xa4c108860c8053 0xa202bc2dd04b6 0x206c00a88210572 0x12ec614882f0292)) (q (w 0x190425f405d8ace 0x543f185cf0d82 0xbdc6708bf0812b 0x141c32084a10a5e) (w 0x16a43be85348143 0x141c3208bf10c52 0x2de2b383cd0142 0x10cc21d80850f49))) (q (q (w 0x14ca06ac5070a6a 0x141c06a87c50946 0x159c05b80fd15aa 0x2b5205bc6411036) (w 0x190425185110f36 0x1df4317895281ab 0x141c25185310b52 0x14c4219808481f7)) (q (w 0x2e207ec42f0f4a 0x286c21c8af50056 0x206a015c7a50372 0x21205cc7c501fa) (w 0x309460e40858872 0x2d743c340fd8e06 0x101c1a08381061a 0x23742df860901ba)))) (q (q (q (w 0x24c00a88211952 0x1af41c5834a821f 0x17f41a0830d0646 0x19042b3822d04ae) (w 0x20a408780fc8223 0x5441083e1103a 0x25ac32b8700821f 0x81c4eb85c904b6)) (q (w 0xf34088810e826f 0x19042b38c53026e 0x53c0c5410f8fc6 0x53e16a82df02c2) (w 0x24c2838435021e 0x20bc40d80850f4a 0x3a6404a86c5105a 0x206a087c05d1062))) (q (q (w 0x18ac24b414f829e 0x32c6a980650d7a 0xd0c12a830d018e 0x32a2063c641068e) (w 0xe3c20380fd0b7e 0xf841dd83b906d6 0x294183832c82af 0x49406180ad103e)) (q (w 0x55c032806b00d2 0x53c06381370222 0x2143d28093021e 0x3ec3e280b90a5a) (w 0x20743f18829079a 0x20bc28386411036 0x20b462980151042 0x3a6404a80b70d8a))))) (q (q (q (q (w 0x2e62b3805d1062 0xd042af830d064d 0x354c12a8217043a 0x206c06180cb0486) (w 0x15940cd8350818f 0x284401d80370ac2 0x18bc0ef403780fe 0xdc007805b165e)) (q (w 0x7fc4ae8402806f 0x80c2b580c90bbe 0x14ec0ef85670716 0x267c2b286290c5e) (w 0x31c01dc0410a7e 0x190429885a9006e 0x28ec3d2811d0a0e 0x20b462980151036))) (q (q (w 0x159c04a80b70d8a 0x10ec2888ad48083 0x1e94020807f8a5a 0x2dc320881b1476) (w 0x1fe320807e8083 0x5462986410075 0x159c2d4807f105a 0x37842b2403b8d8a)) (q (w 0x90c0b08217043a 0x16a401b803b0196 0x141c320807f0a62 0x159c05b86c5002a) (w 0x25402082d5023a 0x1bac2f286de806f 0x204414802b19f6 0xdc015c7a502ea)))) (q (q (q (w 0x206c02082e105b2 0x1b144168c53105e 0xde2b38095016e 0x167421f82291719) (w 0x1f1425180d50a62 0x3a642b380b9006e 0x17441885070c82 0x10607586fc8077)) (q (w 0xb7c07582c313e9 0x2cfc252882c80bb 0x208a03fc0151042 0x54410803b18ba) (w 0x19ac22982c48077 0xb7c0758ebe816f 0x3a64417881b0016 0x20843e28697012a))) (q (q (w 0x237407e40b9802a 0x19ec5a88546818f 0x179c1f780c71c2a 0x24543e184210bd2) (w 0x23e409640c781d6 0x187c35282770676 0x35607584450cbe 0x1c0c268823708c5)) (q (w 0x3ac39a876b01aa 0x2ed416e8de50ee6 0x3ee1888bb081ab 0xef41b684371825) (w 0xb746f2876501aa 0x35607d8bb5000a 0xa54139893f1441 0x20bc0a4881b01aa))))))))) (q (q (q (q (q (q (q (q (w 0x20a400580eb018e 0x19143e28543103a 0x20b400a882101ea 0x2e441888270212) (w 0xec413810901e2 0x3d43f18d80818f 0x31c00a8109105a 0xec413810901e2)) (q (w 0x18142f483ee8077 0x270456a40c789d6 0x1f8c2ea85d3040a 0x182a06ac6450a82) (w 0x2dec0b440f5886a 0x20bc71987c3018e 0x3c4005817f01aa 0x11dc01d881d1052))) (q (q (w 0xe2c00a88210212 0x19142a0857b073e 0x3ac0aa410f8b7e 0x2c6e084a30f8a) (w 0x157c1b5818d1782 0xec279810f0aba 0x15046f180151042 0x7b419a410f8c8a)) (q (w 0xd7c11d411181d6 0x2e441880c70222 0x207441480f10f86 0x20843e280eb0212) (w 0xfc2af40c7802a 0x128c43880ff0336 0x1f8c4188e990172 0x19cc2a0803b09e6)))) (q (q (q (w 0x17fc0fa8288807f 0x128c29884230efa 0x31c3e1855681ff 0x3ac25b881d1052) (w 0x54410803b0f8a 0x19cc01f869701fe 0x150423b803b09e6 0x6340aa403f821e)) (q (w 0x3ac2ae855f06d6 0x16fc3f8860a818f 0x20a407584b7018e 0x3fe00a8821103a) (w 0x7d430585bf08fd 0x1e6c29885ff0866 0x60c40d8cfb0f4a 0x3c407f87c50946))) (q (q (w 0x13cc01f882f012a 0x4242a084770076 0xfe005810f0bbe 0x21c45398d9f0a61) (w 0x13cc3f180b90946 0x4ca078c6450076 0x128c438810500ee 0x1de01d84f30fc6)) (q (w 0x10fa07fc0b91061 0x21c4298839f05e6 0x18442df84a3119a 0x1dc3d280810872) (w 0xec27987e301fe 0x206c01f85870a82 0x36043e240779d32 0x5441087e30082))))) (q (q (q (q (w 0x4d207fce991036 0x128c1d2810598b6 0x3fc3d280b901e2 0x20ba03bc83100ee) (w 0x7c41a08723016a 0x4fc3e2869f0946 0x204020843919f6 0x2e600a88210f4a)) (q (w 0x1914251821f10e1 0x12442bb8bec81e3 0x1b7c11680d481ff 0xb7416b871b003a) (w 0xa54676882f05aa 0x9cc316802303e2 0xaac1588787061a 0xe941cf8577145e))) (q (q (w 0x2c32285431052 0x7c43bd882e803b 0x25dc15781c7061a 0x7424c862b0c66) (w 0x1f14075864501fe 0x13cc03b80b901e2 0x161c01d800b0fc6 0x206c00a8821007e)) (q (w 0x158c2df8dce803b 0x119425b836b1206 0x1f1422081a901d6 0x353424c83670cea) (w 0x20a42bb81c9038e 0x11dc279881d0fc6 0x5441086450a82 0x504155800b0b0e)))) (q (q (q (w 0x1f0c279831f0b66 0x20840a4882f0cb2 0xfc01d801d002a 0x1d8c1ce401d80ee) (w 0x182c1068730807f 0x13ec21b877f0c1e 0x128c29840779206 0x207441480768173)) (q (w 0x1de2f0859108ee 0x15ac29d88ff15b9 0x1f8c21c83ad0f4a 0x12dc06f859109e6) (w 0xec2588bd906d6 0x209c2f080151042 0xd3440d40d5803a 0x13c407e82d50672))) (q (q (w 0x183c3058255041a 0x12e4351830d01aa 0x20744148077077e 0x150c01d85e10b22) (w 0x54410801d104e 0xdac29d81d280ef 0x1dc2de8ba9086a 0x17842c8803b0b52)) (q (w 0x9e203bc01d104e 0x164427984110bc2 0x3c631d84a1104e 0x12bc298879b0bf1) (w 0x1dfc23b84f309f6 0x182c3d2820d0e62 0x12844148cfb0c1e 0x3c464d82c71036)))))) (q (q (q (q (q (w 0xec27980770942 0x7441385e10b22 0x2f605e882680ef 0x2f418780f71035) (w 0x8bc3ab40bd89e6 0x240a078c5e103aa 0x3c4206843701aa 0x164423b881d1052)) (q (w 0x7405e8077104e 0x16a42ae40778076 0x254417867d0b7e 0x7432580771062) (w 0x10342d481d2817b 0x105c2b5853b0c96 0xec2de836b0822 0x35600e88270b26))) (q (q (w 0x20c400e86c50141 0x2fdc01b40a180ee 0x36645c785930056 0x1bcc16a80df0972) (w 0x1f0c0b484b1096e 0x2074414847701aa 0x20bc74c881b0076 0x20b403b8831012a)) (q (w 0x208400e88270142 0x19e45a6402b802a 0x34c01587c51a0a 0x159429d81ab0c3e) (w 0xdac1b985bf017a 0x12dc5ec8e3308be 0x5a422284b10972 0x20b406a85a90f86)))) (q (q (q (w 0x206c04a882f0142 0x7403b88311d32 0x208440e882908ee 0x208a00ec03b002a) (w 0x54410801d167e 0xac0be882c8057 0x208c2528820806f 0x5400e802b105a)) (q (w 0x1e940408ae280ef 0x2b7408983128103 0xf42d680bb002e 0xb1c40d80810fc6) (w 0x20c403b8109104e 0xac4168015006e 0x56a01ec03b09e6 0x514048815f017e))) (q (q (w 0x10ec1c28ad515ba 0xf429a8043087a 0x42441387e30102 0xdc41882c71036) (w 0x5400e802b105a 0x20b431e803b09e6 0x333c082401d8056 0x136456a85050057)) (q (w 0x208c251801d09ce 0x9fc005403780fe 0x1314274882f0f8a 0x7400a8821066e) (w 0xb541ad87088077 0x18b413281fd040a 0xa940d581710c4e 0x17dc359403d8f0e))))) (q (q (q (q (w 0x263c34088310cae 0x10e3f182d50a02 0x1de0d386c303d1 0x37c183804b0af1) (w 0x1fe00a88211052 0x1ce4040c5ed123d 0x115424c4095831e 0x20242bc40a18c92)) (q (w 0x25405087870096 0x1dc41886591b32 0x192402181fd0356 0x208c282881d1052) (w 0x209c03f8b8f167e 0xcdc13f882d0076 0x136456a84090f8a 0x2084274882f09ce))) (q (q (w 0x7429484c5002a 0x6ac06e87868077 0x122c1d0804303fa 0x208c28285290076) (w 0x9fc416807f167e 0x102401b87c5066e 0x20bc27384d915aa 0x131400a882109d2)) (q (w 0x37401e403b803a 0x13143e2827f0fc6 0x544108337003a 0x141403f803b199e) (w 0x10244168b3f1046 0x9fc27384d915aa 0x7426284e9105e 0x208419b80370f8a)))) (q (q (q (w 0xc4c731403b802a 0x20bc13f87e30606 0x1f1400e84c509d2 0xec00a8821066e) (w 0x1fc17d4037806e 0x107201dc01d098a 0xcc0cb844506da 0x3ac19a846308ce)) (q (w 0x150c40e88290076 0x1964340821305aa 0x3a6400e84c51392 0xee40d80151042) (w 0xec3e284a30055 0x20b459f88230a0a 0x102401b881b058e 0x139c26c882f15aa))) (q (q (w 0x7400a882109d2 0x13a44ef882e803b 0xae00e8825098a 0x119405883c307c9) (w 0x379406f877308ce 0x2b740fa82071d6e 0x1f8c4148bb50a12 0x10ac63887a5103a)) (q (w 0x165c00a88210056 0x1914339801d104a 0x373c3464037904e 0x19644eb8d890dd2) (w 0xbc63b403b8b82 0x154c30c8549032a 0xa401b403d8a9a 0x11dc5ec84b10053))))))) (q (q (q (q (q (q (w 0x165c01d882f0856 0x54410801d104a 0x3ea01bc829103a 0x10e2e1851f1206) (w 0x10c3748e310079 0xe2c20d40438b2e 0xf429d84010af6 0x1d0c01f403d8a9a)) (q (w 0x191401e85c30c02 0xc3c47585df104e 0x20a402186611cbe 0x544108477103a) (w 0xfe00e88250b2e 0x96c1e781cd0c21 0xa2021c5970b8a 0xdc021803f0b7a))) (q (q (w 0x192c2d5842b08ee 0x20942cb803b105e 0x207400a8821003a 0xbd41a240299052) (w 0x8dc028873518ee 0x397c1dd83b501f6 0x10ac2f384350b7a 0x20942cb803b105e)) (q (w 0x207400a8821003a 0x12c435040379052 0x95c28f865f17b2 0xfe72f860b0c1e) (w 0x1a6472380e50dc9 0x14ec635854d004e 0x1d8c3b3857b0e3a 0x1784413839d0c8a)))) (q (q (q (w 0x1441c5803f0bbe 0x207441483bb076a 0x165c23b80151042 0x2e2013c01d104a) (w 0x9c219802b0a12 0x192c2d5842b006e 0x1f1400e8825002a 0x64423540278052)) (q (w 0x9c2e28553031a 0xec41780290f8a 0x2084215881d1052 0x744128597002a) (w 0x63402281fc804f 0x60c3e2402981be 0xa414880eb105e 0x15342a9861918ee))) (q (q (w 0x165c00a88210856 0x9c40d801d104a 0x17040fd882e8053 0x9c40d80290b7e) (w 0x1a52013c01d104a 0x1b0410086f516ae 0x1704417802989d2 0x7441287e30b7e)) (q (w 0x3982015c0271062 0x1f8c148882f0a0e 0x172c41380271062 0x54410842b0056) (w 0xde00e88250b2e 0x91201fc4a3020d 0x19c401e871b0bbe 0x10c441787c313ae))))) (q (q (q (q (w 0x20a4283803f0f8a 0x190432585ab103a 0x9c74c881b1062 0x131430985cb104e) (w 0x31dc01780df079e 0xac2a9854d0c32 0x165c00a88210856 0x9e01b801d104a)) (q (w 0x7408485a719a5 0x19ba013c027105a 0x744128c470b1a 0x13dc2e6872c8057) (w 0x5f4418865909ea 0xac1c88481157e 0x110c15c881d1052 0x20b408488270a7a))) (q (q (w 0x208c00a8821167e 0x5600e8825004e 0x7a00ec5bd046d 0x139426b85790812) (w 0x98400a4027898a 0xbe28685ee8057 0x5201bcc810029 0x176a01ec7f70832)) (q (w 0x7a01fc0090f0a 0x16342ec40438ba6 0x1de084864b0ae2 0x11ca03fc0710f5d) (w 0x121443d40958ab6 0x203c6b885010816 0x257a058c94504a2 0x366a05cc7950016)))) (q (q (q (w 0x30a45128e5f0622 0x19644eb85e116c2 0xb5434382fa8177 0x1f5400587d3170a) (w 0x2e400287cf0176 0x1f243ef87d702f6 0x2ee09180148173 0xc2a05cc0b90fb9)) (q (w 0x2e623b80b9009e 0x1f1205ec19d0029 0x2fe4af879510b2 0x1f4c01d867f0f9d) (w 0x1f5405c800b0fa2 0x2fc48f85e103e2 0xc343eb817b0d2e 0x21fa005c31f0f92))) (q (q (w 0xee2b6856b04ae 0x1f7a05fc41f0029 0x52005c00b0666 0x32542c040d38382) (w 0x1f400a40d58afa 0x1ebc07787b081cb 0xccc35f863681f7 0xa8431e824681ff)) (q (w 0x11e42c888950bb2 0x225c3fd852b110a 0x2282082c0150212 0x42444b80ff11d6) (w 0x3fe0828657061a 0xab40dd81cf0731 0x3fc58a863d04a2 0x3fe36587fb002a)))))) (q (q (q (q (q (w 0x383444a8e4f1109 0xa6c3e886cb13b6 0xb5407f80150c96 0x543fd806e820b) (w 0x2264013406f8d9a 0x2214075812d00d2 0x3fc3658939094e 0x1a24325829b0fa2)) (q (w 0x129c44283710b22 0x1b2c4ed88951272 0xa6c3e880ff002a 0x9e08488970c96) (w 0x2418e83f717f1 0x13a40178695003e 0x9c0ba87b11a7a 0x221403b86670cd2))) (q (q (w 0x276c49c8895094e 0x41403788510d96 0x192c14d87d1002a 0x88400f40098ff6) (w 0x12b43d88d6b0ab2 0x9e004811d02ea 0x852037c4390471 0x1b7c07681910112)) (q (w 0x2ed43768ea5112a 0x1c3c38b85d30bd2 0x5dc00f88a10e22 0x226401786b10a1e) (w 0x14d427987b10b7e 0x18343088433086e 0x16fc2cd806f004e 0x1de004845b113a)))) (q (q (q (w 0x336c2a18dc3007d 0x1c7439882750f06 0x5403e81770e22 0x95412d8257067e) (w 0x9c185889900ee 0x166c03787b108b6 0x9e004889d0b7e 0x153430c88cf1d3d)) (q (w 0x5201fc89506e2 0x3ac1858077997a 0x1ec422d807d81be 0x22742df859b00de) (w 0x2c6c0ec40898012 0x119419f80b5088a 0x19cc044897f08ce 0x1a142df88651132))) (q (q (w 0x2444e80270b36 0x197c25b86a48113 0xb5c16e8b1b0e06 0x2d6374833f0676) (w 0x177c2308ded0029 0x22742cd860d15d6 0x1d1c51040ed8012 0x373c076833d04b6)) (q (w 0x2d414a861704ea 0x219444c88a10dd2 0xdb4004889d0b36 0x1bc3d8803f0d82) (w 0x1a14004889d0b36 0x2242df80270d16 0x166c03787b100fa 0x2444e845b0b7e))))) (q (q (q (q (w 0xfe0cf8014804f 0x5203ec1630029 0x168c00a407580ea 0x2d60e180148113) (w 0x52076c1a10029 0x30d400a40ff83b6 0x19e0818066820b 0x2f3a083c1e10029)) (q (w 0x2a42b4410f856e 0x48e08488968223 0x4de2c8859b1165 0x34bc15681bb0a01) (w 0x2cfc3d7413f84a2 0x520a7c7b10f76 0x1e2a0aac09f1296 0x1e4c3ec8b3f1b0a))) (q (q (w 0x128c25484dd002a 0x1b7418a8961026a 0xeac14f8e6282af 0x5940cc415d84a2) (w 0x21ec0b880391cc6 0xc544b0815702ba 0x4740c08cb909ba 0x5201cc6dd066e)) (q (w 0x2f020abc2510fea 0x11cc0b2832f038a 0x1a1c0c482ff12c6 0x576312825109c6) (w 0x398c0b1c9690029 0xca414f82bd0a02 0x2cfc3cc416584a2 0x2e43e84169854e)))) (q (q (q (w 0x52c21e80ac8173 0x16472e816b0036 0x189431082c50552 0x23dc00a401b813e) (w 0x6c155814b9cc6 0x2e400c8175029e 0x59408580f902d2 0xc1419b864902ba)) (q (w 0x2b200cc64b0072 0x244127878b15ae 0x40612881710202 0x4040aece630331) (w 0x5c40ae41018fee 0x164056415d8ff6 0x1404048840b0f32 0x66415882471cc6))) (q (q (w 0x40459f87fb02ba 0x27c0c2405984a2 0xa7403880ef0f32 0x140c29986d3090e) (w 0x10f400f8459095a 0x192c0a780590876 0xe405c81750032 0x5202cc337060a)) (q (w 0xbfc0d2832f027e 0x94402c86870312 0x2ca400a40598032 0x398c0b889fd1186) (w 0x142406e88f50332 0x66128801900b2 0x10ec21e845908b9 0xd6052810b006a)))))))) (q (q (q (q (q (w 0x8402cc1bf0029 0x130c158810b01f2 0x9440ba87bb0c7a 0x1641a740218032) (w 0x1f6c31e84c30562 0x6401c82510042 0xe602c81f68043 0x130c15880f90216)) (q (w 0x2b205cc2510c7a 0x102c43d40ef8126 0xcbc731850102e2 0xd443d40f9901e) (w 0x18940e58c7312c2 0x6641a482ab0162 0xca201ac18b01f2 0xaac1d5801b047e))) (q (q (w 0x6143e6814b0332 0x2e44078035013e 0x9f200cc0190042 0x1424461401b80fa) (w 0xd615c89468043 0xa9a058c2b90299 0x141c14540b98d0e 0x276253809c81f3)) (q (w 0x15c2080c519199d 0x16241cb410b88c2 0x52e2da81dc827f 0x362086c10d06fd) (w 0x23d448940118022 0x5362d881e481b3 0x26520a7c599079d 0x18fc06a415d811a)))) (q (q (q (w 0x59628a84ee81ab 0x181a0b4c6590e09 0x1664367416b8b8e 0x2ae05585fa82ef) (w 0x520bec2670029 0x9b400a417f84d2 0x60e2cf80148303 0x520c4c2630029)) (q (w 0x1ec00a419183ae 0x1e603c801480f7 0x52039c0730029 0x68c00a41958376) (w 0x560f180148333 0x16020cec0ed0ac1 0xaaa0cfc64701a6 0x65452741a181a6))) (q (q (w 0xc7c4c382ab069a 0x4600887b28347 0x68a059c07b0165 0x1e406541a78302) (w 0x2432047c08f02fe 0x23c05741a981a6 0x14b41d2836502e6 0x83c24988c30852)) (q (w 0xa146c38a7b0d7a 0x38b470b86310c66 0x34c19986471026 0x5ce0698ab8815f) (w 0x1fba0d5c5091109 0xc643d141af889a 0x15742eb8873036b 0x6e61be85870a82))))) (q (q (q (q (w 0x18c2448e3900c1 0x67c6e883a9002e 0x6e411882df0c8e 0x6340cc80ed118a) (w 0x15042ae85610ba6 0xdf40d78587079a 0x360c253859b09be 0xc6a030c4a70b36)) (q (w 0x162c60488c70bbe 0x188c44e81b9901e 0x231a0ddc53b0c52 0x14ec45986c90b16) (w 0x1eec3aa8a60837f 0x2f40df81b88383 0x159431186290a76 0x1841e883cd0026))) (q (q (w 0xdf40d7889d1166 0x6e6253840509be 0x6bc03080970375 0x25e25384df06fa) (w 0x158c0c880bd15fd 0xdf4459880f012e 0x25e0dc84a7080a 0xc641a6815102dd)) (q (w 0x203c2b18191017a 0xdf420285230372 0x162a0a8c4a7012e 0x1b2446381510a76) (w 0x6bc44e88b3012e 0x25e25384df06fa 0xc64463880702dd 0x11cc06b880f19ce)))) (q (q (q (w 0x1cc2eb81f708a2 0x10f4065840700f2 0xdf40d7889d0302 0x101a06bc4a709be) (w 0x25e1be84df012e 0x25c0a8c7cd0381 0x12a43ed806107a2 0x6bc44e88b30722)) (q (w 0x25e25384df06fa 0x35c45983910381 0x18404b85d30a7e 0x137c1be81af113a) (w 0x129c45984a90fb6 0x35e3b0811e812f 0xe443ed80930381 0x227445984a900c2))) (q (q (w 0x129c26f837d035e 0x22cc1c88151080e 0x6bc44e84a90fb6 0x129c03084df06fa) (w 0x178c07a415187a2 0x3b4343809481eb 0x1d2204ac65b1346 0x1b943b68761086a)) (q (w 0x646035806911f2 0x297c16a868702c1 0x116c07a8dc90d06 0x216c04a88791172) (w 0x4ac4a7118a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139537709519003701),(2,66527433515093),(3,16644776003),(4,139104932773974),(5,860271100101074968),(6,1139535515059798164),(8,125354191388688),(9,71335183677961896652873934),(10,127555161342088),(12,4362502177),(13,12617883700),(14,572014332851380292),(15,14631420108),(16,14430126278),(18,1144053409075879989),(19,5132036479801309560133410617729057),(20,1148557009039843490),(21,12953460911),(22,106115489062961),(23,140752254001297),(26,68177841807427),(27,140754200338648),(28,11208376452),(29,2231327531125884027900520468717612),(30,139102449573972),(31,11074052148),(32,382841706011369489),(33,1139541013222342862),(34,12953559092),(35,139649050722388),(36,8449568142649289932933),(39,139102516093015),(41,163),(43,4058752106315032969261),(44,1368199),(46,70126146709430938135601177),(48,1031443625975324777),(49,140203235885188),(51,1745049),(55,59380607754257),(56,139102449180756),(57,9731907719),(58,10268778631),(59,10268868753),(60,9731907717),(61,10268778629),(62,11611185204),(63,139102448680976),(64,572025879065509935),(65,876630),(66,120950641336337),(67,69825095983126),(68,16712016101),(69,1108007568553976006),(71,114360820310149),(74,23021204522771495238507831752656485806139436228684),(75,69521684214025167406899320),(76,139103120875733),(77,16980426854),(78,136903896244420),(80,122060220711059),(84,572025330517663791),(85,76775276047720187724161159),(86,936828446482432135),(87,9408974511706461626492),(88,68177841971287),(89,968365189618540678),(90,15503515783),(91,17114554583),(92,81922609545268),(93,15369142324),(94,15369347237),(95,15369470004),(96,563017030610558984),(99,71335183677961887726084121),(102,1040449724307996697),(104,9298122889581065871412),(105,1892519),(106,77077581330138584218648710),(107,123314270973865654329868292),(108,135252883652780),(109,609136323133165816120043143216),(110,14429610036),(113,468418346275250181),(114,10268844169),(116,4612235514761699663905),(118,15369281588),(119,936861432166809735),(120,572014334193565743),(123,126458737123521),(124,140202699489366),(125,1139528367697166352),(126,20771337580030681127386425495774412844),(127,96768164659336),(128,118761685901447),(130,136905708314840),(131,127554490237064),(132,2040039),(133,1139537163924963430),(134,981903480318443653),(135,69826370838587),(136,572025330585247791),(137,7822104116319625445429),(140,9408965512754617852094),(143,97926828761958441661038596),(145,136903559790678),(155,16644882537),(157,138546787024920),(158,262468980880201815603684622340),(159,56631627538511),(163,8523368657784918917252),(164,2072769),(165,105561505751093),(166,38085258954455229361668140),(167,544994935318478933),(168,71335109890980653676732536),(169,963886881442832470),(170,108861383049351),(171,14429511732),(172,103366643581068),(174,8154420244067006873733),(177,1556655),(178,1148553160346525886),(179,103366039732276),(180,572025876515356719),(181,11954053169646232191025),(184,11610923060),(185,140203236270258),(187,563016480653418504),(189,548888),(190,12953460909),(191,11879686289),(192,12953460881),(193,15638257893),(194,1794190),(195,16913473660),(196,11879702673),(197,10000318516),(199,14905541226988472623148),(200,144297005566886927377303426181736335294473),(201,1144045712428220561),(202,1433767),(203,1315106069726666756),(204,15369281669),(205,9298226487220465991733),(206,1044961022799544372),(207,127558852821190),(208,1892542),(209,14429986992),(210,103366039601204),(211,14429986961),(212,2089191),(213,122609774280788),(214,1121521665903853652),(215,120960709206212),(216,32989308690452),(218,127006546428066),(219,161631296610310),(222,2150183033198864486649485104529412),(230,4575269962973801226306),(232,990909028627521670),(234,572024229865324591),(243,14905541226988472541216),(248,572025876515373109),(249,38388006756052918241271814),(251,9798992004),(252,17614319682941620644715046134954008596),(254,103365100077108),(256,140204713033943),(257,15436669071),(258,102266259734690),(260,572023680042573869),(263,77077544414123639885365410),(268,4686017986905208365093),(269,2576128489248662484058608253460501),(274,14905541237436584566837),(275,138552828133500),(281,3837386693622905561120),(286,4058752127208035393543),(288,981901281026252884),(292,14430150804),(296,1466420),(297,936845489248239751),(309,139100905906228),(312,9408979015305551691862),(317,69827377619015),(318,12617809972),(320,117660697215062),(323,14295408774),(326,16509993012),(327,57179302404103),(328,563005484463325237),(333,117658012811350),(337,1139547059529613432),(341,1556646),(345,68726389776469),(348,8322211925),(351,66527634972742),(354,16779010258),(356,391859900382388246),(357,8412706206641659805748),(358,8449599697538193727694),(359,9371594577064388689945),(360,68727664451629),(370,103915861745684),(371,120411020501200),(372,69827377635407),(373,57180846399558),(374,9445881510652762874046),(375,17114554581),(382,1139536064412590180),(383,959364588843057204),(384,572014334193483838),(386,2089012),(395,29140346839060),(396,106115691282594),(398,9445872489157440684194),(400,66498041373286456242569352),(401,468430990793498671),(402,69825297276990),(425,1144031967324389497),(427,9187347813262817026149),(428,1148557009710989474),(430,609136323133165828765366542398),(432,213861857525859),(433,1148544913740783751),(436,572025879132954711),(442,68726389776452),(443,572024230133956655),(444,32039855016569794759639046),(445,11953940565911115702276),(451,65289853238766847010840636),(461,1148545463832207567),(467,126458200178887),(468,117661570228358),(485,15053020595190753755202),(489,14497259673),(490,20771378196847903958446244107160961090),(491,103912372674661),(492,1035945576267456614),(493,118211325739161),(494,69827377856572),(501,292763115857379348),(504,125358352932996),(509,105015374389413),(521,3910998008641085620268),(522,8523538511),(528,572025875709927444),(530,932341889620869256),(534,122060287754385),(555,262472003637517751442032934956),(560,1139537163924217958),(564,631423777164660360175984369734),(568,2150158270771006118239077379776518),(573,468422194498838549),(574,21103644531931258745119282851337019396),(578,103366039478324),(582,9334737104521325355032),(583,136903493566660),(584,122060287959238),(590,572025880273805399),(602,314473948358577372546760015938),(603,52232909922324),(608,21104029996755581210448554417069604908),(615,140204712976591),(618,14497259667),(629,572025879132741702),(630,68726255427636),(638,117110606028852),(640,103915527094324),(651,68914380091248749100630040),(654,16912449656),(656,14429765684),(658,25994340362177373765050388),(667,69827377741871),(671,16913375373),(674,1044962122311327879),(677,50583239565331),(680,4612154448319676383285),(698,1761493),(703,144297005587169337887797071298041693143044),(706,29138736037893),(709,69825901379671),(720,4422095196315778820241407955615804),(722,67625804152854),(729,14899749018),(731,139102583791702),(732,69825901346903),(733,2576175541549732102269993134604348),(734,57180980633668),(744,69825901289534),(750,138554371571884),(762,29139474259987),(770,38388006954238243437871170),(794,2576175536713844356370739340345410),(810,140754468667607),(814,1035937327514755217),(826,122057469034658),(828,140202162200723),(835,14295408692),(838,20771337627079354275789099880530952236),(839,1108016915409387698),(840,21104029996757999467943174895263260718),(845,139104865493112),(846,127006345150599),(852,572025879132758064),(855,423386199232225349),(860,1153061708313116862),(861,1135032458745126981),(874,1751936540138848260),(876,563006585048571949),(877,1787965337157812228),(880,1823994134176776196),(881,8214690354359640390107274043138069),(883,563000535318700052),(887,4649079464411789738028),(889,68725852823612),(890,140204712845502),(892,69825968529495),(893,3186967),(894,35735805788177),(895,495453140528185407),(899,1301576577401798660),(901,14899929301),(905,138546787303508),(910,3219749),(911,3252517),(914,11990775497364351410180),(916,3252519),(917,141303955292224),(921,97867675975782),(922,1783483730447679532),(924,1819512527466643500),(925,1842030525603495980),(926,3285297),(933,37480611406061045989883948),(935,15089733919008555704326),(943,3318085),(948,14942340130748496445506),(949,218259904036963),(950,14610298737421724516418),(951,136354274590840),(952,5704802357),(953,3318109),(956,37480611536681379444654146),(958,1044961022799651021),(967,126457864577158),(972,963850593599782998),(974,15571148975),(976,139102651064468),(988,4575260956874259316784),(997,544996034964398118),(998,1117012568382251128),(1010,136354408792184),(1020,15053034108739421585474),(1022,69825901404230),(1024,68726255263761),(1026,17114800341),(1029,468430992672546863),(1034,1153027620231037090),(1045,9371981942711529709673),(1051,1117012568181407864),(1057,468418345805676589),(1062,1117010369560707136),(1079,9445872501803837989012),(1085,1116972980930379896),(1087,3911029531088892821543),(1112,262470492369517728866528059396),(1117,2089213),(1119,9371810737204534894656),(1121,122060220809414),(1125,56631157776466),(1126,14430027929),(1128,69827377741886),(1129,77380403040316905036644437),(1130,563009333223923780),(1133,68726255165485),(1140,1144034166146474110),(1141,69827176489022),(1148,1787965337627672585),(1152,1842030526073356337),(1153,32040039506532928642973762),(1155,140752388268240),(1158,2089126),(1159,2089138),(1160,1049444274347475008),(1162,69827377872990),(1166,441403896880578610),(1168,33551491928950896100589612),(1171,139654017433777),(1185,17114316978),(1190,122060287942864),(1192,57179973722149),(1195,69825901346878),(1200,14094074003),(1201,1745043),(1205,140200551743650),(1209,9445732879214299815996),(1211,1728678),(1213,17114218662),(1216,17114800344),(1220,1044962122512351407),(1221,563005484933062709),(1223,69827377725500),(1224,4612140928723359014937),(1225,572025878327337013),(1233,563017030878896181),(1235,16711852185),(1238,16980336855),(1242,139100905914530),(1252,69827377856604),(1254,51133398310982),(1258,562985691106377760),(1259,68727664549933),(1260,140750441808034),(1262,68727664844892),(1263,69827377799260),(1274,382843355748802585),(1279,4612100396326712680473),(1284,8560320698774942154901),(1285,68725651431484),(1286,140202498285778),(1287,8560320698774472466596),(1289,35738288914449),(1294,1044962122512515238),(1298,563017031013433421),(1299,414379000178581529),(1303,14429765779),(1304,8560320698775009263749),(1308,562985691106246673),(1309,35738154639377),(1311,563000534983155732),(1312,161085299392611),(1318,14899372174),(1319,106115557081250),(1325,990910679707410631),(1326,4058752127208035762198),(1327,563009333223759925),(1330,69827176489054),(1331,140754200477909),(1335,16711868609),(1339,140204511518913),(1340,117661570228367),(1343,495453140528439334),(1357,68727664844860),(1360,563007134804508708),(1367,1071953480082833553),(1368,37782953658532082238308398),(1370,56631157776406),(1375,56630687973398),(1376,9076843046387410083975),(1379,131407545172048),(1383,17114341538),(1389,495453140528324646),(1390,122057334734993),(1395,131407076245671),(1396,69825968529502),(1400,1818799),(1402,66527701630993),(1409,83572548050968),(1413,1581222),(1418,17181909224),(1419,314474552821487180411505754172),(1420,69825901404198),(1422,1144039658134085701),(1432,544757998046166471821327204422),(1436,37782916828106975730901013),(1439,8120885333),(1444,127006345150630),(1445,7181500464),(1447,3173137230899041058820),(1454,122058542555271),(1456,69827377815614),(1458,69825968529475),(1467,7181500496),(1472,138553766772803),(1473,16912310332),(1474,69827377799228),(1475,9298185950421410545724),(1477,8389484636),(1482,60480119504941),(1484,58830852235300),(1490,468418346409467921),(1495,468429892825489444),(1499,56630687506451),(1503,572025876515348512),(1509,105011884277854),(1526,122060287959206),(1527,4612154448319676424245),(1532,936845491261546636),(1539,563007134804754509),(1546,60480052568151),(1552,563009331411722260),(1556,69827377815646),(1557,139104933036248),(1558,572025879065829424),(1569,69825901109265),(1570,4612154448318535573557),(1573,66527366406229),(1576,6913015887),(1578,1148557008704356527),(1587,139102651064516),(1588,2150168177918503742550628370685956),(1592,57179168251921),(1595,55531042127892),(1596,57179302469649),(1601,1044962122512343215),(1602,9150233644881338966041),(1604,990910679573217413),(1605,131406539243695),(1606,42540326447457316186207768835021832217),(1607,14026743875),(1609,66527702065219),(1625,17593863929873),(1629,136904097587413),(1633,38085074455495893286748226),(1634,2089190),(1638,17114800360),(1640,8523669571),(1643,6308945987),(1649,9371513495230343659596),(1653,6778675277),(1654,88255274473445787856699396),(1657,1153061706366836926),(1661,60480119382033),(1668,118210252128422),(1671,16712007896),(1673,572025878931316789),(1678,10268770325),(1688,563017030610559046),(1691,69825901404247),(1693,76775866388575340004229286),(1697,69826371084375),(1704,170158797597617918186886011465999340421166),(1714,17114521813),(1719,35738154803232),(1725,17114800343),(1732,68726725025851),(1739,140204511772865),(1746,1116976830227726456),(1747,12876304794493026664514),(1753,1153060609606852813),(1754,108099036849946628),(1755,3910970977696532979718),(1757,16980582615),(1761,130306893258900),(1764,32039965719555534293139522),(1767,572024230133956687),(1768,74357719601440902302318798),(1774,1148545463832322223),(1779,382835107062530056),(1781,14647106646730057334788),(1784,135252883685548),(1788,139102651064453),(1792,59380607868999),(1795,495453140528324659),(1798,16980582613),(1800,495453137709432877),(1801,891803995416363143),(1819,17181958394),(1823,139102718173331),(1824,495453140528382039),(1825,119688268305299409180672066),(1833,14430150864),(1836,69825901322327),(1839,69826370871355),(1841,12819202210),(1844,1892524),(1847,68726724976693),(1848,1153061709118423233),(1849,990909028627521669),(1850,106115624304689),(1858,140203236147366),(1859,14905446625006944878609),(1866,792729751416569992),(1878,140204712976546),(1882,95669055668379),(1883,9335043388883439091857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2715724 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25207ac18917f1 0x5442df85d30a7e 0x129c459806107c2 0x18604b84df06fa) (w 0x1eea04ac0590555 0x16c02f80c51472 0x15041e6819f0752 0x25dc10740978306)) (q (w 0x37446418927018b 0x231432380d3012e 0x6742e9853f0bae 0xf340c180130efa) (w 0x137c0d78541101e 0xdf4253806107a2 0x4c2eb81b4812f 0xf3404b885b0306))) (q (q (w 0x15041e884a7101e 0x30c642409780c2 0xea402d805f10b6 0x14fc2eb819f036a) (w 0x60c009877d0ba6 0x15041e8880f079a 0x6bc3ed8061012e 0x129c25484df06fa)) (q (w 0x15040c1855e80b7 0x1f3a030c18d00bf 0x42a04bc7dd009e 0x42e23b8001009e) (w 0xac4186863106b9 0x54632380d30556 0x14602880550251 0x60c2a081991461)))) (q (q (q (w 0x5860448d0e80ab 0x52059c0d30165 0x5615582b107f6 0xe20cec1950409) (w 0xe6487890d050a 0x67e2f086ff0601 0x6c20d7c0d31615 0x60c50e41b185b6)) (q (w 0x5408341b981a6 0x2061888080802b 0x213a0ddc14910a5 0x2f4507403d807a) (w 0x19b400f85f3040a 0x14c35b82ed0d72 0x18b46cb41bf8a82 0x8aa0e0c63f02e6))) (q (q (w 0x70e05e809102fe 0x7162ea80bd0abd 0x1d603a807b03ed 0xf2a00dc26b0035) (w 0x82c421407b9202 0x23403c80c2838f 0x7262c984608187 0x4e20e5c4b31239)) (q (w 0x73e33c80750946 0x1b041ac8db301f1 0xd6207cc0530cca 0x7a0e9c5070c82) (w 0x94c06480930146 0x10f421d801e8147 0x7da051c0a30193 0x14c56741d780f2))))) (q (q (q (q (w 0x70e2ea81c283b3 0x20520edcb3f02a5 0x7320eec3550056 0x77e63b8467088a) (w 0x151406980b30029 0x312059c1830a82 0x60c6ee8541038a 0x2b0400a40c581a6)) (q (w 0x18fc2a0818301aa 0x14b4047401581a6 0xa14107849303ee 0x34c31f82b50c66) (w 0x60c2a28ddd0a0e 0x6fc67d879f0a82 0x141c3ee800b0b36 0x177c1cd80c50166))) (q (q (w 0x150406981830afa 0x17405740b38c7e 0x14c06280b30306 0x182a059c507198a) (w 0x16fc257814f039a 0x177c18e8029003e 0x8042678c550656 0x1f4c3ee86c10dea)) (q (w 0x141c59f8083039e 0x73c3e940298ee2 0xa601482df0aa2 0xa2062c4a317d9) (w 0x9cc4bd40298b36 0x22ec05782df052a 0x2cc029802901d6 0xa666280d30a0e)))) (q (q (q (w 0xa4057c0cd0f91 0x33140698507018a 0x2ce00a8cc48053 0x22545f78ead044d) (w 0xa4426859b0166 0x3314029864b167e 0x2ce1b882908053 0x53e0b9862d14ed)) (q (w 0xa6662802903b6 0x2d240fb817112d5 0x9440698a2f02ae 0x16fc1b588d482e7) (w 0x1504076855f0ac2 0x2440bf80ca837f 0x6fe0c181be839b 0x384a0e7c0d31d09))) (q (q (w 0x2d61d280b500e6 0x14c662802902e5 0x3314029827082e7 0x28246e141db967e) (w 0xff42ee81bf098a 0x60c076855f0ac2 0x89c0148cc50a82 0xa427640ed83b6)) (q (w 0x76c11380ed112a 0xa3a014cb3f02e6 0x141c06240ed8726 0x1ebc06f8076818b) (w 0x221c2e088011842 0x31445d8891002a 0x34c01481c1109e 0x9040474077998a)))))) (q (q (q (q (q (w 0x2b7405b828503ee 0x1ebc1998d09016a 0x53c06682df1476 0x331406980530a0e) (w 0x22ec44880770f9e 0x12b421640c58052 0xb7c51d87af0c96 0x224406283330a1e)) (q (w 0xa403b87cf1176 0x1dc567884e80ef 0xa6182802900a6 0x19f203bc4f318d1) (w 0x75a062ce011b92 0x359401440cd80e6 0x1260cc8048829f 0x3fa0b9cdc91aa1))) (q (q (w 0x1974461419980ca 0x4f61d9813c837f 0x33e36d80cf19d9 0x3660be802b01b1) (w 0x69e42f81a70f7d 0x6720ebc10f0e95 0xabc15582070506 0x1ce0398154833b)) (q (w 0x63a0aac0890c9d 0x63e029830d033a 0x14c424880590f1d 0x72c268419d97da) (w 0x70e18481c28397 0x114c28981bf15b9 0x4240ce41bf80a6 0x67626284a10a12)))) (q (q (q (w 0x51a0edcdbb030d 0x51e2268df91c7e 0x7860ce8575111d 0x73432e80a10199) (w 0x2860298add02fe 0x30e0618a4d03ed 0x812055c0a70156 0x5040a18113011e)) (q (w 0x3d44da8eb702be 0x1f34055801f0126 0x7da055c053135a 0x33421280a3011a) (w 0x32c049801e8147 0x28e06687cd0146 0x1043dd85090155 0x78434b87db08b6))) (q (q (w 0x30a065c19d098a 0x73410240c38a12 0x57c0a08143019a 0x29c4da801f0126) (w 0x2d43e680c3014a 0x1eea052c053135a 0x29605280418082 0x1f6c0f084c50196)) (q (w 0x60c50440a7833a 0x2f4314815b037e 0xb140a2817f0122 0x1eec3e68add08a6) (w 0x14d44c88a3b1152 0x78422d84c50a12 0x1b4c46282df0fb6 0x1a5c19b819d014e))))) (q (q (q (q (w 0x14c0e9409180a6 0x1eec3e680a0814f 0x231416f87db1476 0x2d628380b7014e) (w 0x2b74142808f00c5 0x1f3402980d312f6 0xb7c05a8a3b0f76 0x141c05b80a7118a)) (q (w 0x67404888c70fb6 0x233452d83da811f 0x23c048c0530946 0x262469d408f898a) (w 0x2de31d8104816b 0x1ad2061c1891d29 0x250c155862d15ce 0xe3c1ca84708197))) (q (q (w 0xce019837a81eb 0x39cc04680790641 0x1414166407980a6 0x80c24c411389fe) (w 0xb140a2862102da 0x5f475a414388a6 0x216c0d185b315e2 0x5162848053011e)) (q (w 0xc62071c37301c5 0x56e02989d902fa 0x19520afca6f0289 0x51425081870e56) (w 0x128405b416d811e 0x6740598852833b 0x5b42848cbb109e 0x23e0a2808f02be)))) (q (q (q (w 0x36632480d90345 0x1c2a021c39f0085 0x36442d41458226 0x5b6029820482bf) (w 0x14020cec0531369 0x14c52741a380a6 0x74e02982fe837f 0x19d20f0c0531cc5)) (q (w 0x14c56e41e380a6 0x7a60298eb683cb 0x7720dac0530369 0x514447405380a6) (w 0x14240f241dd89d2 0x294055804083db 0x116c27487db0a12 0x3e2020c15f0d2e))) (q (q (w 0x231a052c4770c82 0x2960ee80a50082 0x37e463383f11ca5 0x2ac020888e8157) (w 0x29c4634041814a 0x27fc44740418082 0x29e2718144814b 0x294053898b1151)) (q (w 0x57c0478041118a 0x3cc03a40418fb6 0x3692052c139026a 0x2443b781330202) (w 0x1d2053c0410946 0x23340538203149a 0x5b2053c0410a12 0x2ae061819d02b2))))))) (q (q (q (q (q (q (w 0x244466839f0edd 0x1284020c0a70082 0x16442cb88a28123 0x24431d8c2a814f) (w 0x277c42f40f38082 0x262c45640f990a6 0x2dc53780f91326 0x2440798d7b030e)) (q (w 0x14a020c041011e 0x1df43f2405382b6 0x6d2047c5390a66 0x191c0698d3b03ea) (w 0xda2048c5410306 0x227404888b3026e 0x231c34d88c50082 0x34dc0d788b2816f))) (q (q (w 0x227446380b71152 0x78a05bc04110b6 0xc7c0df834d02fa 0x13dc6d384ca81e7) (w 0xe442dc82eb0962 0x227415c88b910f2 0x231400088b3026e 0x3e64638041113a)) (q (w 0x13cc25888d31b91 0x4dc1c885b905d6 0x131445c88791166 0x268a080c041113a) (w 0x20da099c65907da 0x21ec04783a300b6 0x150402a8183143a 0x2e14454405b81a6)))) (q (q (q (w 0x19cc369805b011f 0x12bc4638963066e 0x21e444781331b92 0x40416f84c51172) (w 0x3e419b86730da6 0x323202dc8c7016e 0x1b4c262805b08b6 0x10416f83370ce6)) (q (w 0x16e05b80f90fb6 0x16c2f384f71229 0x10444e88c701f2 0x231434d885a80b7) (w 0x22a40e181e4816f 0x310c3dd85b909e6 0x231400088b3016e 0x3054020889d118e))) (q (q (w 0x231400088b30bc2 0x64638041113a 0x3e632c805b0d01 0x22a4459809110b5) (w 0x231c32c805b13ba 0x14dc20941018002 0x3ca099c4f511a2 0x4d62dc84f3045a)) (q (w 0x4de32c841311d5 0x4dc02081351139 0x22e44c782db05c6 0x402d810110b6) (w 0xb7c07c405b918e 0x602d88c70002 0x202dc85b03b2 0x28c3dd40f99176))))) (q (q (q (q (w 0xbbc4ea825504ba 0x5fc0f2410192c6 0x258c17787bb0146 0x143c02d87db02ea) (w 0x231400081010002 0x15f2051c05b01f2 0x3e62a080d30306 0xccc34e83a90371)) (q (w 0x227415c89911152 0xccc0b241018082 0x283431286330202 0x14c43dd87cd0876) (w 0x131416f84ad1476 0x1f6c4ff80010a1e 0x28c44782b900b6 0x58a000c041113a))) (q (q (w 0x19642dd405b865e 0x4060be816c8147 0x223a09ac5d11165 0x3ca09bc00100ce) (w 0x22cc0ca85b909e6 0x7640d082ab118e 0x3ce020889d063e 0x2f408381830269)) (q (w 0xaac18681e1011e 0xb7c0988da500b2 0x4020889d0572 0x310c06988b2811f) (w 0x4bc4b087bb12ee 0x294047807501ca 0xe2c0dc40018002 0x600088c6811f)))) (q (q (q (w 0x405ec1a91989 0x609b80f310b6 0x3ce31e81051159 0x2442082c59106d1) (w 0x129c3298981117e 0x408488550c7a 0x4be14d87d0820f 0x554098ce0d0359)) (q (w 0x22da09ac6cb0c7a 0x5844c088a3170a 0x4e60728138826f 0x5163fe80670fa5) (w 0x170409c806f0f7d 0x26040a287df115a 0x16441c884a702c2 0x26004889e80df))) (q (q (w 0x61a09cc5911749 0x400482b9026a 0x16458541358082 0x5720a2c96303ee) (w 0x5140c08079019a 0x1b44029407992c6 0x4020885100a7 0x123c64483f082b3)) (q (w 0x1b4429c8a670c4a 0x1b4401b84e3094e 0x41c4284037894e 0xde00080370082) (w 0x2c64188830f10fd 0x228436c87fd16c2 0x225c0b08981112a 0x408480411132)))))) (q (q (q (q (q (w 0x129c0848136820f 0x2c5c2dc413785be 0x56c0b088a482b7 0x5761c887fd19a2) (w 0xb3a0afc98101e5 0x15341b5809d11d2 0x1efc21c8138813b 0xe9c08681f700e6)) (q (w 0x42402082e70a1a 0x253400084a709aa 0x14f42c88391013a 0x4dc0ae815f0b82) (w 0x116c01b82df020e 0x201409a8001094e 0x1bc3ea409d8002 0xdc04e812f134e))) (q (q (w 0x4d400081090082 0x1be2c48bee806f 0xdc42780530001 0x4240298854813b) (w 0x18b4679868e821b 0x38dc19985350d72 0x18f408486c50a1e 0x4bc082885e825f)) (q (w 0x43451384c500a6 0x409a809d02b2 0x43625580a4813b 0x27400080530f92) (w 0x2760e681e480a7 0x10d41c783b900ca 0x240c61441378b22 0x27fc26384c9026e)))) (q (q (q (w 0x3334291852d1142 0x224083863d02aa 0x264451d88950f62 0x2264432813505be) (w 0x14c0008109112e 0xdc442829b0fa2 0x41444941078082 0x22240d68089199a)) (q (w 0xdc00081090082 0xd0201bc107026a 0x187c13a807b031e 0x13dc72187690ed6) (w 0x131c264844305be 0x10632c899113fe 0x3340a08bcb02dd 0x196402081e5039a))) (q (q (w 0x2c5445b85230a5a 0x22431e8161025e 0x264451d88a30f6a 0xb7c084886d115e) (w 0xa52020c9ff098a 0x3ac16f85911c0e 0x16bc61040898bc2 0x4e621a83b8826f)) (q (w 0x27d20a0c3910b22 0x734032814106f2 0xb2408a811703ca 0x1efc0aa85230a5a) (w 0x27fc26380f3115a 0xb7c51d806f0c7a 0x2244ff84c5025e 0xdc07581370082))))) (q (q (q (q (w 0x41c09a80530002 0x42408687d48083 0x41c020810500a7 0x1f7a037c001026a) (w 0x4343e94089821a 0x22436281550566 0x10401b80530c7a 0x60378001026a)) (q (w 0x225201bc20b1c21 0x10642888970122 0x14603480510771 0xa5c0c681990259) (w 0x215403c87b480a7 0x22623088b480df 0xe001811b0b09 0x7da079c70702f1))) (q (q (w 0x10cc729410580e6 0xe2c284808a820f 0x1c4c633836b076a 0x116c000859b0c92) (w 0x254414c408b820e 0x2bc42a4107838e 0x10d421b813c815f 0x18740c08052821b)) (q (w 0x1aec65984650f7a 0x2244069809101d6 0x22c0578149116a 0x1c404287ae80a7) (w 0x1dcc0e5407189d2 0x65c38d872106c2 0x152c2328c7707d2 0x2d3c13b85f5088e)))) (q (q (q (w 0x42cd80e300a2 0x1ac086405181d6 0x4b41f5805100d2 0x2242071c0eb024e) (w 0x22c02980e300e2 0x5240d788b480a7 0x1ee4192410d815e 0x1194233833b067e)) (q (w 0x31a08ac0eb13ea 0x15040c181b90086 0x79406481cc8087 0x26b402187b30237) (w 0x26c1b8812f8a12 0x11041c58020826b 0x19409a8465076a 0x166c08380511bce))) (q (q (w 0x8607581750002 0x10c3d980110199 0x26c0ba89ad025e 0x441b881de8023) (w 0x5d403f80eb0042 0x7940fa8d3a8023 0x1aec2a0818301a6 0x1ef408a86450a12)) (q (w 0x4446488b51122 0x4340ba80010b36 0x2182008c08b00a6 0x1c3b8887d028e) (w 0x4325801110da 0x324077801e8023 0x1cc0c283a30043 0x149416a81d1013e)))))))) (q (q (q (q (q (q (q (w 0x12c04687988087 0x3840f486e10186 0x33402180df01ce 0x79c04287b112c6) (w 0x13842db885110ca 0x3e4563855c8087 0x14632385410306 0x258c06680990235)) (q (w 0x2ac056828680a7 0x7c0648093039a 0x334029850d0a06 0x10c0ba87b112c6) (w 0x227c2db8851112e 0x15040c180c6803f 0x454013837105fa 0x7c44284e901c6))) (q (q (w 0x225c44f85b710a2 0x166c00888a110ca 0x16dc42840118002 0x460418010803f) (w 0x2bd2013c4f31299 0x17043d882d51cea 0x10403c831f170a 0x106450800110a2)) (q (w 0x1cec13d87f91229 0x263c3af816b0c06 0x268c4ea8bbf02d2 0x196416882df044a) (w 0x219422d80410087 0x1682039c5751142 0x131425786f3005e 0x263c3d88773099a)))) (q (q (q (w 0x5d411280e90da6 0x1cc020833705be 0x116c2ba88a10cb2 0x19cc000859b0c96) (w 0x65c520861e8083 0x2d3c13b85f5088e 0x49c096806900d6 0x196416880eb0166)) (q (w 0x22e06c80ae80e7 0x10a046c77110c1 0x104046808b00e6 0x24405740738022) (w 0x2cc456818300ba 0x10403988b71126 0x9044b940738022 0x28c0d587af095e))) (q (q (w 0xcf418786a901fa 0x7c407486d302d2 0x22c19b82df02ea 0x166c325865905a2) (w 0x44020808d0ce6 0x217a039c0730002 0x22b40c1805d0122 0x1cc45b88930166)) (q (w 0x172039c0110082 0x2cc42888950306 0x1cc44b888502a6 0x10600880010082) (w 0x13ec3c0873d04bd 0x2d2c4d189150872 0xf242d888c116ee 0x16d41e281eb03de))))) (q (q (q (q (w 0x166c00880410b5e 0x29fc06740118002 0x1ca447c81b704ee 0x43c39a874b0e3e) (w 0x49c292806900d6 0x1784000859b025a 0x1763d087128083 0x116c020806b81be)) (q (w 0xdc035852480e7 0x1784000859b00e6 0x12d44ab406b88b6 0x2a40888435086e) (w 0xf2039c59b01e2 0x102038c89100e2 0x1c40758525006e 0x42cd807300d6))) (q (q (w 0x86414c406b8bc2 0x2532038c001062e 0x1e8445584e30226 0xdc219807101be) (w 0x42cd8b950412 0x2aba045c49b0bc2 0x62419781950326 0x159c02080df03d2)) (q (w 0x42cd8b6500e6 0xdc6b7404189d2 0x214467d87b10082 0x2d94035889f0b6e) (w 0x442f080010b36 0xf601e88908083 0x185c13a84130d45 0x1ae2f081d7052a)))) (q (q (q (w 0x2362b5887f0ad9 0x184c14a833b11d5 0x397c049c08d0c36 0x1cc2f0859b00d6) (w 0x17401e406b8002 0x1c4c3d0807e80bb 0x37c075805d02ea 0x1fc448405d80d6)) (q (w 0x22c21c807101d6 0x166c02e8b95006e 0x24a02ec5e10002 0x17840008e5f0b36) (w 0xe543fe811e80d7 0x39c07081250dc2 0x1ce43af806b01d6 0x17840008e5f0b36))) (q (q (w 0x2214279805280d7 0x1c430b80eb14ca 0x1ec4035803700ae 0x227c2db885102ea) (w 0x166c5b2807300ba 0x10400885e10002 0x14e0ca82ac8083 0x1c200fc01f113d)) (q (w 0x23a40504037806e 0x32cc3df8057935a 0x17645085090ace 0x37c07587a11125) (w 0x15a02ec8a100ba 0x5d43df85670a12 0x174464814910be 0x4402088a11192)))))) (q (q (q (q (q (w 0x3c41d883228083 0x4b429282df0826 0xb445b0859b0362 0xee202bc0010cb2) (w 0x240c07a82e90322 0x170432c8a251852 0x42cd85e10c0a 0x4aa02ec0e101d6)) (q (w 0xc8c1ca83b1169e 0x1bcc16d841301e2 0x39c070804300ba 0x2d842cd805701d6) (w 0x432c82d11852 0x1bec001819680af 0xa5c388870f0e3a 0x10e430d839502f2))) (q (q (w 0x104c078880b0646 0x170432c82d116c2 0x166c02b85e10c0a 0x1aa001c0010362) (w 0x15c32c82d10102 0x10e41ca80f280d7 0xb6c20980f10646 0x39c070805d0de6)) (q (w 0xb4402b806b0006 0x2d945b08c290cb2 0x69a001c0010b36 0x2284659852505be) (w 0x92444940579102 0x228402b80df01d6 0x3dc42f40578006 0x32202ec5090ace)))) (q (q (q (w 0x5d43df80a10286 0x15c2b3850900ba 0x4402080031142 0x462f080368007) (w 0x272001c0830005 0xde0648963019a 0x76442880850f62 0xbbc28784e3029e)) (q (w 0xe00180010052 0x22ac2a081830169 0x9cc30b811103f2 0x191c01a80b1052a) (w 0x23240d7885d01a6 0x61401040418002 0xb54010c1d1013e 0x258c01780cd0082))) (q (q (w 0x1b4c37e87bd09c6 0x22432581af10ba 0xc0858477044e 0x13c46440418002) (w 0x36da02bc47706a6 0x184c14a8111021e 0x4456d823d0c36 0x10402b85e10b16)) (q (w 0x4001859b0162 0x166c00280a28083 0x22c202ec001082a 0x31e401181290182) (w 0x4cc037814500da 0x22dc42a86590842 0x8e00081b10b36 0x7540608ab10189))))) (q (q (q (q (w 0x166c21c806d18f2 0x402035c6590002 0xab41a682830056 0xbc010402b863e) (w 0x1b4c2718963019a 0x191c069802b0f52 0x4cc02e82d500d6 0x1432584150842)) (q (w 0x40d886730b36 0xac17282ac8043 0x217c32380d3063e 0x2e04048884a80bb) (w 0x166c011805d0042 0x2e1a010c0010ce6 0x34c048802b05aa 0xf641a9884f0c8e))) (q (q (w 0x166c00284770042 0xaa010c0010ce6 0x191c069802385aa 0x84457814b1706) (w 0x18041dd40218ce6 0x13341e38d4311f2 0x1d7c3b987350066 0x166c002822502d2)) (q (w 0x419b814b05be 0xce2e385c10b92 0x22dc02ec05f1159 0x170413b818d0066) (w 0x1b9c14a82990b7e 0x6c401082df1842 0xf242668b8a8043 0xc8c20940338782)))) (q (q (q (w 0x1ae0d88b610842 0xd4c42f80790f7d 0x31e415f847700d6 0x84000859b0722) (w 0x162c67188ca80d7 0x273430d861d18a2 0x308437382950b8e 0x84035839105be)) (q (w 0x15fa010c0030082 0x54421c806d09ea 0x24403c88ab0f7a 0x2c407080e70b36) (w 0x40448415006a 0x10642e8477044e 0x6e40098a790309 0x1ae11385410306))) (q (q (w 0x10cc21b8077120d 0x384073847c80df 0x1be037857e80e3 0x21c037806b1155) (w 0x1ef401780710436 0xcdc04286d30336 0x22411384e30082 0x166c23b864b0216)) (q (w 0x8407080e701be 0x15c20a80350162 0x35a020c0010006 0x8f452e874f0242) (w 0x1041c885e11a6e 0xc002803500ae 0x8407380010b36 0x1db46f583b6806b))))))) (q (q (q (q (q (q (w 0x45c0f94041837a 0x196416880870266 0x14060804080af 0xdda020c0010b36) (w 0x7cc3b687350b8e 0xb442cd806911f2 0x102034c0010cb2 0x15c03480c10c6a)) (q (w 0x105432c859b000a 0x15e07080e70002 0x10c07486e3131d 0x1402b82df044a) (w 0x1964000859b08f6 0x74402586d48087 0x131416a87750f6e 0x2e2c5c180330872))) (q (q (w 0x140218b771116 0x11ec33980e101ce 0x2a6a019c0010b36 0x4e2011c65b0046) (w 0x140bb8dc9071a 0x6043df40438b36 0x10c032806d01fe 0x22b42e08b390046)) (q (w 0x11ec32380d30122 0x166c00280471182 0xd401988b70002 0x1dda011c0210006) (w 0x196c266804311f2 0x170454d836f14be 0x42cd8005188a 0x66c02e804385be)))) (q (q (q (w 0x22dc271802310be 0xcc4608353008e 0x38406f800508ee 0x8423d80350ce6) (w 0x8e000859b0006 0x396427581910081 0x1432c84151a6e 0x41c882bf0b36)) (q (w 0x1241d381048067 0x258c36980cd005e 0x192c45684e300f2 0x11dc1a985670ce6) (w 0xe4463c80330f7e 0x2ce2017c0010b36 0x170409f8c0707aa 0xafc2cd80050a7a))) (q (q (w 0x47a019c0010722 0xcc01740418e4a 0x38401a847b0046 0x166c001802101ce) (w 0x143c01b40218002 0xbe3de802385de 0x8e00080230051 0xd61c88c790f7a)) (q (w 0x284c16e82d70ddd 0x166c0ba8a3b19f6 0x217401780378002 0x2c402786970382) (w 0x423b80890052 0x166c01a80210006 0xc0108029009e 0x764010402f8002))))) (q (q (q (q (w 0x1ed437e8854806b 0x31c41b58050808f 0x1263d488530872 0xa642df80610f65) (w 0x12416f8c210dfa 0x532025c0010b36 0x2bd4305838d04b2 0x30843d4843918f2)) (q (w 0x11c02585c111b6 0x11e00081b10b36 0x60c06a801700c5 0x5e069854100aa) (w 0x143c1998b5d03a1 0x11a025c2d509c6 0x1a5c00180350046 0x2152023c02f0042))) (q (q (w 0x2bd2028c7b5006e 0x236c3708e6f1d0e 0x1ea402480ed0b82 0x126000814b0b36) (w 0x60c0fb83630025 0xbbc4b1854100aa 0xdc02187b30336 0x13c27180510092)) (q (w 0x40ec814b0052 0x38423d80230d2e 0x166c02380df01ce 0xbc00080030042) (w 0x37240c881388027 0x2a6c6988681139a 0xb7c287833308d2 0x143d587a90c86)))) (q (q (q (w 0xe4463c82bf176e 0x3722011c0010b36 0x34c46e4403798a2 0x16943798a0b0bc6) (w 0x1455a8abf14ba 0x41c882bf0b36 0x10609080408087 0x186c4e682eb006d)) (q (w 0x166c0028295147e 0x12c0008391057e 0x34c416d8172806f 0x187422485e30bca) (w 0x2afc52e85a50086 0xe4415f859b000a 0xcc02040438002 0x14021803701ce))) (q (q (w 0xce1c880010b36 0x1c647802719ad 0x192c01a80230066 0x401080290006) (w 0x322001c013005e 0x1e28480a1135a 0x1f4a009c1490fb9 0x34c048802b07ae)) (q (w 0x7043ef40218c8e 0x1f5434b80208047 0x1f5401180030026 0x7b43cf40218006) (w 0x3e40e285df19f6 0x19142cd85410306 0x1f243ee80238002 0x9e00187d50042)))))) (q (q (q (q (q (w 0x1114233801d0ef1 0x1f4c63b837119d6 0x1f5c2cd817b004e 0x1f3c000814f0fbe) (w 0x1f2200ec0030aea 0xc3ea80210046 0x7a40fa81ec8047 0x97406d402789d2)) (q (w 0x340138b030f3e 0x1f4c1b884e90c8a 0x1f3c00e80df0046 0x166c3ee80d30aea) (w 0x1f4401087c90faa 0x34ea006c0010006 0x60c07c85091916 0xc343e980d30a82))) (q (q (w 0x3416f81f1170a 0x1f440a786450fbe 0xc01087c90faa 0x23c260400d8002) (w 0xc3c4eb87d30b8e 0x19645c283dd02d2 0x1f543eb817b03e2 0x3424687dd05be)) (q (w 0x7600180210f92 0x17040c6805f0fa5 0xb7c61082990b7e 0x183421a807a8047) (w 0x177c08c40278c16 0x362432b865b004e 0x170454d838706de 0x37c00b87d30a2e)))) (q (q (q (w 0x1f7c31f800b0046 0x1f743e782df003a 0x3423b848d167e 0x5ec3ea80210f92) (w 0xc3eb80010b36 0x1f742b38006801b 0x4c3e48cfb0f3e 0x1f440a787df0bc2)) (q (w 0xc000859b001a 0x25cc064879e800f 0x1b4c0a18cfb05be 0x30a427980d90f92) (w 0x159c32580070ce6 0x53c3ef85e10b36 0x3400180010fa2 0x312c24e8096800f))) (q (q (w 0x1c0008003001a 0x18b42858e708027 0x1f2436489430196 0x312c04b800b0ace) (w 0x190c0038001001a 0x5e00180130fbe 0x6c414a89211c0d 0xc40268db4803b)) (q (w 0x178c2de83b914ba 0xe440bd8cc3086a 0x39043008b308043 0x273400e80df0042) (w 0x268c6988681098a 0xb7c287846905a2 0x5ec0058643002e 0x1f3c1c8859b0fae))))) (q (q (q (q (w 0x40068c4b012e 0xc00987df000e 0x19241428df08007 0x164c002815a800f) (w 0xaa005c2df0002 0xf2006c0d30c8e 0x4e00f8b3f009e 0x214200bc0291125)) (q (w 0x37c610401d82a6 0x8616f85c1070e 0x2011c0670005 0x19c00e40278b36) (w 0x432c85c11346 0x87407f402b8006 0xa1434980750446 0x39a415883090c5a))) (q (q (w 0x13a406986470006 0xae44a802b113e 0x8600184a90041 0x227c360810310dd) (w 0xa425488950042 0xc000802b1142 0x8414088508043 0x8601388970056)) (q (w 0xc013c4a30149 0x34ea010c0210057 0x60c32380d30f3a 0x225c34b802f8a82) (w 0x5445040318042 0x8601088970062 0x8425180a50005 0x9411340218006)))) (q (q (q (w 0x8434b84771a26 0x940d7884c804b 0x11dc3258023110e 0x960008021167e) (w 0x459f8067002d 0x8401280318006 0x5600a802e804b 0x92017c3d30005)) (q (w 0x560108477002a 0x541ec84a9005d 0xc000802108ee 0x2a010c567002b) (w 0x222c001811d02f6 0x192c00a8b3f109a 0x2e01880230002 0x22401885930df1))) (q (q (w 0x2e000800b0042 0x400a849d0061 0x5415c803c802b 0x2e011800b066e) (w 0x5ec481827b033d 0x131c2648899023a 0x221416f85930d02 0x8c66288a10cb2)) (q (w 0x8400588970006 0x228444b8c290002 0x740058021198a 0x5600080230016) (w 0x104425b801108ad 0x1cc0cf8ae91a3a 0x2264442811d02f6 0x400185e11cbe))))))))) (q (q (q (q (q (q (w 0x89c67d80fb01ca 0x225c00180150bc2 0x8c662800b1142 0x89c01081c90042) (w 0x7400080150046 0xac01180010016 0xe15c80088003 0x5c2005c00102cd)) (q (w 0x40d240118002 0x8600081fc802b 0x942011c0010d0d 0x413e40258002) (w 0xbe000828c8057 0x372018c0010345 0x416540338002 0xde0008044806b))) (q (q (w 0x1212020c00103a5 0x427e40438002 0x11e0008520808b 0x342024c0010275) (w 0x405c404b8002 0x146000818a809b 0xfa02ac00109d9 0x400c403f8002)) (q (w 0x15e000807c8033 0x2ea02ec001017d 0x400d405f8002 0x600081568037) (w 0x2272030c0370029 0x5c44740638246 0x1441978094802f 0x17602e805f0062)))) (q (q (q (w 0x674022804303ed 0x784155819500b2 0x78200dc0250036 0xcc15781f70022) (w 0x43248011804a 0xfc00381f68067 0x182003c00100ae 0x400840438046)) (q (w 0x16414340118c76 0x2172017c02f0562 0x2312022c85b009e 0xbf4455404b8096) (w 0xba027c05d1152 0x16c020402f804a 0x8c00a4059804a 0x4c0258044802b))) (q (q (w 0x4e59f8477007a 0x11dc28e801b0545 0x10c31980348037 0x8e02e803709c6) (w 0x23201ac63d005d 0x14f411982091cbe 0x34c15840378bc2 0x165401b88970c8e)) (q (w 0x226444a8009113a 0x17400c80250066 0x1a3400a88848013 0x17a416a82d905c2) (w 0x165430283dd1b9e 0x1964012889910ca 0xcc44a80090b82 0xb8401d403d80ba))))) (q (q (q (q (w 0xc341a18c2d05b2 0x14f453f81b3055a 0x18c31e85e10b12 0x2254004803d113a) (w 0x6401280331132 0x9c3e4400980ba 0xee0248149004f 0xf602e81bb1155)) (q (w 0x22d2021c5e10f95 0x34c02180af0292 0xf405b80470366 0x2400f803b023a) (w 0x7e004801f03b6 0x17400480d910a5 0x2bc08e80268077 0x8402a804c804f))) (q (q (w 0xb540008027000e 0x18142f085c107ba 0xec2e085951926 0x6041801f0012) (w 0x2406c801110b5 0x8c00e40018002 0x1e000800910a2 0x18c44a8357003d)) (q (w 0x244288007113a 0xda000c05d0002 0x13c2ca80b10032 0x4c00084770c96) (w 0x782003c64b0002 0xd0c16a800b00ae 0x4c5a48019061a 0x224012864b01a6)))) (q (q (q (w 0x1e0008477000e 0x459f8059110d 0x1abc308400980ba 0x186434888d10672) (w 0x2a845cc854f175e 0x1c2e0865906ee 0xaa005c5950002 0xf7416a800b031a)) (q (w 0x242e089c91926 0xb4351400b800e 0x19642d888571696 0x9400a4011800e) (w 0x213400683d88027 0x4430285e10026 0x165464983dd05aa 0x192c23b80090b82))) (q (q (w 0x1e00580070002 0x223a004cd370001 0x1c00d400b80aa 0x24454400d8002) (w 0xba004c05d000e 0x1c00488b30c8e 0x3400388a90016 0x4c428e400980ba)) (q (w 0x1c00084770572 0x22003c05d0012 0x29c1b4400b806a 0x400480070212) (w 0x154451400d80ba 0x6b40038109001a 0x4004800b08ee 0xcc4029400180ba)))))) (q (q (q (w 0x2282003c643004a 0xa441580050066 0x42b38059002e 0x94020400580ba) (w 0xc40104009800e 0xe4463400b80a2 0x2a006c001000a 0x1c006800f007e)) (q (w 0x160008005118e 0x445b80090051 0x1c0698732800f 0x1e0008025000a) (w 0x1c46381cf1165 0x160008005004a 0xe00281db0005 0x1431e802f1125))) (q (w 0xc003c0bd0002 0x22dc4568b1d06ea 0x400380050212 0xbd00ba) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  intro h20 h28 h36 h44 h56 h58 h59 h64 h75 h78 h79 h91 h92 h100 h112 h120 h122 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u112 (R u79 (R u78 Z807 78) 79) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2715724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4003,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1068 85),(R u101 Z1939 101),(R u56 Z2862 56)⟩,⟨⟨(R Z192 u100 100),Z4101,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z497 78),(R u78 Z1542 78),(R u112 Z2411 112),Z3427⟩,⟨(R u21 (R u1 Z847 1) 21),Z1757,Z2644,Z3754⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4023 u20 20),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1108 85),(R u101 Z1986 101),(R u121 Z2935 121)⟩,⟨⟨Z332,Z4132,Z332,Z332⟩,(R (R Z1338 u92 92) u122 122),(R u112 Z2255 112),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z567,(R u91 Z1586 91),(R u112 Z2466 112),Z3495⟩,⟨Z924,Z1809,Z2682,Z3898⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4044,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),Z2064,(R u121 Z3037 121)⟩,⟨⟨(R Z400 u80 80),Z4160,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1464 21),(R u101 Z2322 101),(R u112 Z3293 112)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2516 121),Z3557⟩,⟨(R u91 Z971 91),(R u37 Z1876 37),(R u56 Z2764 56),Z3920⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨Z462,Z1515,(R u112 Z2367 112),Z3325⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3641⟩,⟨(R Z1039 u92 92),Z1905,(R u56 Z2811 56),(R Z3981 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4007,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1077 21),Z1958,(R u56 Z2875 56)⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z4117,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1288,Z2201,Z3193⟩,⟨Z501,(R u78 Z1546 78),(R u112 (R u79 Z2415 79) 112),Z3445⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1762 u100 100),(R u56 Z2648 56),Z3769⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4028 u20 20),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨(R u79 Z343 79),Z4145,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u91 Z1385 91),(R u112 Z2262 112),Z3241⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u91 (R u79 Z1591 79) 91),(R u112 Z2473 112),Z3501⟩,⟨Z928,(R Z1813 u100 100),(R (R Z2698 u100 100) u120 120),Z3903⟩⟩,⟨⟨⟨Z87,Z4049,Z87,Z87⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z404 u80 80),Z4167,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u85 Z1482 85),Z2346,(R u112 Z3300 112)⟩,⟨(R u79 Z660 79),Z1634,Z2551,Z3599⟩,⟨(R u91 Z982 91),(R u37 Z1885 37),(R u56 Z2768 56),Z3925⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4087,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1220,Z2152,(R u121 Z3138 121)⟩,⟨Z474,(R Z1525 u14 14),(R u112 (R u78 Z2371 78) 112),Z3352⟩,⟨(R u79 Z770 79),(R u101 (R u65 Z1704 65) 101),Z2606,Z3661⟩,⟨(R u21 Z1046 21),(R u37 Z1910 37),(R u56 Z2815 56),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4013,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u78 Z287 78),Z4122,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1305,(R Z2218 u75 75),(R Z3207 u122 122)⟩,⟨Z505,Z1562,Z2420,Z3470⟩,⟨Z901,(R u36 Z1773 36),(R u56 (R u36 Z2653 36) 56),Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4033 u20 20),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),Z2009,(R u121 Z2943 121)⟩,⟨⟨Z353,Z4149,Z353,Z353⟩,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R u37 Z2278 37),Z3252⟩,⟨(R (R (R Z612 u75 75) u80 80) u92 92),(R u91 Z1597 91),(R u112 (R Z2483 u80 80) 112),Z3517⟩,⟨Z934,(R u36 Z1825 36),(R u37 (R u21 Z2716 21) 37),Z3908⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4069,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1171 85),(R u121 Z2100 121),(R (R Z3101 u92 92) u122 122)⟩,⟨(R u1 Z411 1),(R u85 Z1493 85),(R (R Z2353 u14 14) u48 48),(R u112 Z3309 112)⟩,⟨(R u78 Z705 78),(R (R Z1655 u80 80) u92 92),(R (R Z2565 u58 58) u178 178),Z3609⟩,⟨Z1021,(R u101 Z1891 101),Z2778,Z3930⟩⟩,⟨⟨⟨Z172,Z4091,Z172,Z172⟩,(R Z1231 u120 120),(R Z2167 u122 122),Z3155⟩,⟨(R Z481 u14 14),(R u78 Z1532 78),(R u78 Z2375 78),Z3385⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z1726 36),(R (R Z2619 u59 59) u179 179),Z3668⟩,⟨(R u21 Z1053 21),(R Z1931 u166 166),Z2849,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4017 u20 20),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),(R u37 Z1973 37),(R u57 Z2926 57)⟩,⟨⟨(R Z296 u69 69),Z4127,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2222 u75 75),Z3225⟩,⟨(R (R Z533 u15 15) u27 27),(R u79 Z1582 79),(R u79 Z2426 79),Z3475⟩,⟨Z920,Z1783,(R u36 Z2661 36),Z3865⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4039,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1143 21),(R u56 (R u36 Z2030 36) 56),(R u121 Z3027 121)⟩,⟨⟨(R Z379 u136 136),Z4156,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u21 Z1452 21),(R u37 Z2290 37),Z3261⟩,⟨(R (R (R Z616 u75 75) u80 80) u92 92),Z1608,(R u112 (R Z2487 u80 80) 112),Z3524⟩,⟨(R (R Z960 u20 20) u27 27),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u101 (R u85 Z2742 85) 101),Z3913⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 Z1192 56),Z2112,(R u57 Z3106 57)⟩,⟨(R u65 Z440 65),Z1504,(R u112 (R u78 Z2359 78) 112),Z3319⟩,⟨(R (R u78 Z718 78) u80 80),Z1659,Z2580,Z3632⟩,⟨Z1034,(R u101 Z1896 101),Z2799,Z3935⟩⟩,⟨⟨⟨Z179,Z4097,Z179,Z179⟩,(R u57 Z1254 57),Z2181,Z3168⟩,⟨(R u78 Z491 78),(R u78 Z1538 78),(R Z2403 u48 48),Z3420⟩,⟨(R (R (R Z801 u14 14) u15 15) u48 48),Z1732,Z2639,Z3746⟩,⟨(R u85 Z1062 85),(R u101 Z1935 101),(R Z2853 u120 120),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4004,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1073 85),(R u101 Z1940 101),(R u56 Z2863 56)⟩,⟨⟨(R Z193 u100 100),Z4102,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u121 (R u91 Z1274 91) 121),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z498 78),(R u78 Z1543 78),(R u112 (R u79 Z2412 79) 112),Z3428⟩,⟨(R u21 (R u1 Z849 1) 21),Z1758,Z2645,Z3756⟩⟩,⟨⟨⟨Z35,(R Z4024 u20 20),Z35,Z35⟩,(R u85 Z1109 85),(R u101 Z1987 101),(R u121 Z2936 121)⟩,⟨⟨Z333,Z4141,Z333,Z333⟩,(R Z1339 u122 122),(R u112 Z2256 112),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z570,(R u79 Z1587 79),(R u112 Z2467 112),Z3496⟩,⟨Z925,Z1810,Z2688,Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4045,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z401 u80 80),Z4161,(R Z401 u80 80),(R Z401 u80 80)⟩,(R Z1470 u157 157),Z2325,Z3294⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2541,Z3559⟩,⟨Z972,(R u37 Z1879 37),(R u56 Z2765 56),Z3921⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4082,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1214,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3129⟩,⟨Z463,Z1518,(R u112 (R u78 Z2368 78) 112),Z3326⟩,⟨(R u79 Z764 79),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3644⟩,⟨(R Z1040 u92 92),(R u37 Z1906 37),(R u56 Z2812 56),(R Z3982 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4008,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1078 21),(R u37 Z1959 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4118,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1293,Z2204,Z3199⟩,⟨(R u78 Z502 78),Z1548,(R u112 Z2416 112),Z3446⟩,⟨(R u85 (R u65 Z875 65) 85),Z1765,Z2649,Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4029 u20 20),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1128,(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z344 79),Z4146,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R u112 Z2268 112),Z3246⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u91 Z1592 91),(R u112 Z2475 112),Z3503⟩,⟨Z929,(R Z1814 u100 100),(R (R Z2699 u100 100) u120 120),Z3904⟩⟩,⟨⟨⟨Z88,Z4065,Z88,Z88⟩,(R u85 Z1168 85),(R u57 Z2080 57),Z3052⟩,⟨(R Z405 u80 80),(R u85 Z1487 85),(R Z2350 u48 48),(R u112 Z3302 112)⟩,⟨(R u78 Z702 78),Z1641,Z2560,Z3602⟩,⟨Z985,(R u37 (R Z1888 u5 5) 37),(R u56 Z2769 56),Z3926⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4088,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1222,Z2158,(R u121 Z3143 121)⟩,⟨Z475,Z1527,Z2372,Z3372⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1712,(R (R Z2615 u59 59) u179 179),Z3663⟩,⟨(R u21 Z1048 21),(R u37 Z1911 37),Z2823,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4014,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨⟨(R u78 Z288 78),Z4123,(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2219 u75 75),(R Z3209 u122 122)⟩,⟨Z509,(R (R Z1574 u15 15) u27 27),(R u79 Z2421 79),Z3471⟩,⟨Z903,(R u36 Z1774 36),(R u36 Z2655 36),Z3823⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4035,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),Z2011,(R u121 Z2944 121)⟩,⟨⟨(R Z374 u136 136),Z4151,(R Z374 u136 136),(R Z374 u136 136)⟩,(R (R u91 (R Z1392 u75 75) 91) u92 92),(R u37 Z2281 37),Z3258⟩,⟨(R (R Z613 u75 75) u80 80),(R u91 (R u79 Z1598 79) 91),(R u112 (R Z2484 u80 80) 112),Z3519⟩,⟨Z936,(R u36 Z1831 36),(R u37 (R u21 Z2719 21) 37),Z3910⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,(R u121 Z2102 121),(R (R Z3102 u92 92) u122 122)⟩,⟨(R u1 Z414 1),Z1496,(R (R Z2355 u14 14) u48 48),(R Z3312 u120 120)⟩,⟨(R u78 Z714 78),(R Z1656 u80 80),(R (R Z2567 u58 58) u178 178),Z3610⟩,⟨Z1022,(R u101 Z1892 101),Z2796,Z3932⟩⟩,⟨⟨⟨Z173,Z4092,Z173,Z173⟩,Z1235,(R Z2168 u122 122),Z3158⟩,⟨(R u78 Z486 78),Z1533,Z2382,Z3412⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R u36 Z1727 36),Z2626,Z3670⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),Z2850,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4019 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),(R u37 Z1974 37),(R u57 Z2927 57)⟩,⟨⟨Z300,Z4128,Z300,Z300⟩,Z1331,(R u112 Z2250 112),Z3226⟩,⟨(R (R Z538 u15 15) u27 27),Z1583,(R u79 Z2427 79),Z3488⟩,⟨Z921,Z1785,(R u56 (R u36 Z2664 36) 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),(R u112 Z2046 112),(R u121 Z3028 121)⟩,⟨⟨Z383,Z4157,Z383,Z383⟩,(R u21 Z1455 21),(R u37 Z2291 37),Z3262⟩,⟨(R (R Z617 u80 80) u92 92),Z1609,Z2488,Z3525⟩,⟨(R u91 Z967 91),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u101 (R u85 Z2745 85) 101),Z3915⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1197 56),Z2117,(R u57 Z3111 57)⟩,⟨(R u65 Z441 65),Z1507,(R u78 Z2362 78),Z3321⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 (R u1 Z1666 1) 37),Z2583,Z3633⟩,⟨(R Z1036 u92 92),(R u101 Z1898 101),(R Z2802 u120 120),Z3937⟩⟩,⟨⟨⟨Z181,Z4098,Z181,Z181⟩,(R Z1256 u27 27),Z2183,Z3178⟩,⟨(R u78 Z492 78),Z1539,(R (R Z2404 u15 15) u48 48),Z3422⟩,⟨Z830,Z1737,Z2641,Z3747⟩,⟨(R u85 Z1064 85),(R u101 Z1936 101),(R Z2854 u120 120),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4005,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1941 101),(R u56 Z2869 56)⟩,⟨⟨Z247,Z4114,Z247,Z247⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3186⟩,⟨Z499,Z1544,(R u112 Z2413 112),Z3430⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1760 u100 100),Z2646,Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4026 u20 20),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1110 85),(R u101 Z1988 101),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z334 79),Z4142,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1340 u92 92) u122 122),Z2259,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z576,Z1588,(R u112 Z2469 112),Z3498⟩,⟨Z926,Z1811,(R (R Z2694 u100 100) u120 120),(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4047,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u121 Z3039 121)⟩,⟨⟨Z402,Z4165,Z402,Z402⟩,(R u85 Z1475 85),Z2329,(R u112 Z3296 112)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2547,Z3560⟩,⟨(R u91 Z979 91),(R u37 Z1880 37),(R u56 Z2766 56),(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z141,Z4083,Z141,Z141⟩,Z1216,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨Z469,(R Z1521 u14 14),(R u112 Z2369 112),Z3327⟩,⟨(R u79 Z765 79),(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3649⟩,⟨(R Z1041 u92 92),(R u37 Z1907 37),(R u56 Z2813 56),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4011,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R u37 Z1960 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u78 Z284 78),Z4119,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1294,Z2207,(R Z3205 u122 122)⟩,⟨(R u78 Z503 78),Z1553,(R u112 (R u79 Z2417 79) 112),Z3447⟩,⟨Z883,(R u36 Z1770 36),(R u36 Z2650 36),Z3774⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4031 u20 20),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1129,(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨⟨(R u79 Z346 79),Z4147,(R u79 Z346 79),(R u79 Z346 79)⟩,(R (R u91 Z1389 91) u92 92),(R Z2273 u100 100),Z3247⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u79 Z1595 79),(R u112 Z2478 112),Z3505⟩,⟨Z930,(R u36 Z1819 36),Z2700,Z3905⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4066,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1169 85),(R u121 Z2093 121),(R Z3099 u122 122)⟩,⟨Z406,(R u85 Z1488 85),(R (R Z2351 u14 14) u48 48),Z3303⟩,⟨(R u78 Z703 78),(R (R Z1653 u80 80) u92 92),(R (R Z2562 u58 58) u178 178),Z3604⟩,⟨Z1016,(R u101 Z1889 101),Z2770,Z3927⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4089,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1225,(R Z2164 u122 122),(R u121 Z3144 121)⟩,⟨Z479,(R u78 Z1529 78),(R u78 Z2373 78),Z3373⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R u36 Z1723 36),(R (R Z2616 u59 59) u179 179),Z3665⟩,⟨(R u21 Z1050 21),(R u37 Z1913 37),Z2824,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4015,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1102 u150 150),(R u37 Z1971 37),(R u57 Z2924 57)⟩,⟨⟨(R u78 Z290 78),Z4125,(R u78 Z290 78),(R u78 Z290 78)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2220 u75 75),(R Z3210 u122 122)⟩,⟨Z516,(R (R Z1579 u15 15) u27 27),(R u79 Z2424 79),Z3472⟩,⟨(R Z904 u20 20),(R u36 Z1775 36),(R u56 Z2658 56),Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4036,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1140 21),(R u56 (R u36 Z2017 36) 56),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z376 u136 136),Z4152,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u91 (R Z1393 u75 75) 91),(R u37 Z2284 37),Z3259⟩,⟨(R (R (R Z614 u75 75) u80 80) u92 92),(R u79 Z1599 79),(R u112 (R Z2485 u80 80) 112),Z3521⟩,⟨Z955,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u37 (R u21 Z2720 21) 37),Z3911⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4072,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u121 Z2106 121),(R (R Z3104 u92 92) u122 122)⟩,⟨(R Z429 u137 137),Z1500,(R u112 Z2356 112),Z3317⟩,⟨(R u78 Z716 78),(R (R Z1657 u80 80) u92 92),Z2574,Z3612⟩,⟨Z1025,(R u101 Z1894 101),Z2797,Z3933⟩⟩,⟨⟨⟨Z175,Z4093,Z175,Z175⟩,(R u57 Z1242 57),(R Z2169 u122 122),Z3166⟩,⟨Z488,(R u78 Z1536 78),Z2394,Z3415⟩,⟨Z794,(R u36 Z1728 36),Z2627,Z3742⟩,⟨(R u85 Z1060 85),(R u101 Z1933 101),Z2851,Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4020 u20 20),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R Z1983 u167 167),(R u57 Z2928 57)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4130,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R (R Z1336 u92 92) u122 122),Z2252,Z3227⟩,⟨Z565,(R u91 Z1584 91),(R u79 Z2428 79),Z3489⟩,⟨Z922,Z1791,Z2675,Z3868⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1154 u151 151),(R u112 Z2052 112),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z385,Z4158,Z385,Z385⟩,(R u21 Z1458 21),(R Z2299 u173 173),Z3263⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1614,(R u57 Z2490 57),Z3548⟩,⟨Z969,(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101),Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4077,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1202 56),Z2124,(R u57 Z3112 57)⟩,⟨(R Z455 u75 75),Z1511,(R u78 Z2365 78),Z3322⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3635⟩,⟨(R Z1037 u92 92),(R u101 Z1901 101),(R Z2803 u120 120),Z3938⟩⟩,⟨⟨⟨Z184,Z4099,Z184,Z184⟩,(R u121 (R u91 Z1265 91) 121),Z2185,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z495,(R u78 Z1540 78),(R (R Z2406 u15 15) u48 48),Z3424⟩,⟨(R u21 (R u1 Z836 1) 21),Z1755,Z2642,Z3749⟩,⟨(R u85 Z1065 85),(R u101 Z1937 101),(R Z2855 u120 120),Z4001⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4006,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,Z1957,(R u56 Z2872 56)⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4116,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u121 Z1280 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3192⟩,⟨Z500,(R u78 Z1545 78),(R u112 Z2414 112),Z3443⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1761 u100 100),Z2647,Z3765⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4027 u20 20),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z335 79),Z4143,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u91 Z1378 91),(R u112 Z2261 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u79 Z1589 79),(R u112 Z2472 112),Z3500⟩,⟨Z927,(R Z1812 u100 100),(R (R Z2696 u100 100) u120 120),Z3901⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z403 u80 80),Z4166,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u85 Z1481 85),Z2335,Z3297⟩,⟨(R u78 Z651 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2548,Z3598⟩,⟨(R u91 Z980 91),(R u37 Z1882 37),(R u56 Z2767 56),Z3923⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4084,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1219,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3137 121)⟩,⟨Z473,(R Z1524 u14 14),(R u112 (R u78 Z2370 78) 112),Z3328⟩,⟨(R u79 Z766 79),(R u101 (R u65 Z1703 65) 101),Z2594,Z3651⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),(R u56 Z2814 56),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u37 Z1961 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨Z285,Z4121,Z285,Z285⟩,Z1296,Z2217,(R Z3206 u122 122)⟩,⟨(R u78 Z504 78),Z1557,(R u112 (R u79 Z2418 79) 112),Z3469⟩,⟨Z900,(R u36 Z1771 36),(R u56 Z2652 56),Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4032 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨⟨(R Z349 u69 69),Z4148,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R u91 (R Z1390 u75 75) 91) u92 92),Z2276,Z3251⟩,⟨Z606,(R u91 (R u79 Z1596 79) 91),(R u112 Z2482 112),Z3506⟩,⟨Z932,(R u36 Z1822 36),(R u37 (R u21 Z2710 21) 37),Z3907⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4068,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),(R u121 Z2096 121),(R (R Z3100 u92 92) u122 122)⟩,⟨(R u1 Z408 1),(R u85 Z1490 85),(R (R Z2352 u14 14) u48 48),(R u112 Z3306 112)⟩,⟨(R u78 Z704 78),(R Z1654 u92 92),(R (R Z2563 u58 58) u178 178),Z3608⟩,⟨Z1019,(R u101 Z1890 101),Z2771,Z3929⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4090,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1230 u120 120),(R Z2166 u122 122),(R u121 Z3150 121)⟩,⟨(R Z480 u14 14),Z1530,(R u78 Z2374 78),Z3378⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),(R u36 Z1724 36),(R (R Z2618 u59 59) u179 179),Z3666⟩,⟨(R u21 Z1052 21),(R u37 Z1915 37),Z2832,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨⟨(R u78 Z293 78),Z4126,(R u78 Z293 78),(R u78 Z293 78)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2221 u75 75),Z3211⟩,⟨Z521,(R u91 Z1580 91),Z2425,Z3473⟩,⟨(R Z906 u20 20),Z1782,(R u56 (R u36 Z2659 36) 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4037,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),(R u56 (R u36 Z2023 36) 56),(R u121 Z3026 121)⟩,⟨⟨(R Z378 u136 136),Z4153,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1449 21),(R u37 Z2287 37),Z3260⟩,⟨(R (R Z615 u75 75) u92 92),Z1606,(R u112 (R Z2486 u80 80) 112),Z3522⟩,⟨(R (R Z957 u20 20) u27 27),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u101 (R u85 Z2736 85) 101),Z3912⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4073,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1191 56),(R u121 Z2109 121),Z3105⟩,⟨(R u65 Z437 65),Z1501,(R u112 Z2358 112),Z3318⟩,⟨(R u78 Z717 78),(R (R Z1658 u80 80) u92 92),Z2579,Z3613⟩,⟨Z1028,(R u101 Z1895 101),Z2798,Z3934⟩⟩,⟨⟨⟨Z178,Z4094,Z178,Z178⟩,(R u57 Z1245 57),Z2170,Z3167⟩,⟨Z489,Z1537,Z2399,Z3418⟩,⟨(R (R (R Z799 u14 14) u15 15) u48 48),Z1729,Z2630,Z3745⟩,⟨(R u85 Z1061 85),(R u101 Z1934 101),Z2852,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4021 u20 20),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u79 Z331 79),Z4131,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1337 u92 92) u122 122),Z2253,Z3231⟩,⟨Z566,(R u91 (R u79 Z1585 79) 91),(R u112 Z2462 112),Z3491⟩,⟨Z923,Z1808,Z2677,Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R (R Z2060 u100 100) u120 120),(R u121 Z3036 121)⟩,⟨⟨Z386,Z4159,Z386,Z386⟩,(R u21 Z1461 21),(R u101 Z2304 101),Z3291⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1620,Z2511,Z3555⟩,⟨(R u91 Z970 91),(R u37 Z1875 37),Z2753,Z3917⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1203 u20 20),Z2135,(R u57 Z3117 57)⟩,⟨Z459,Z1513,(R u112 Z2366 112),Z3323⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3639⟩,⟨Z1038,(R u101 (R Z1904 u69 69) 101),Z2806,Z3939⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4100,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u121 Z1268 121),Z2188,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z496 78),Z1541,(R u112 Z2409 112),Z3425⟩,⟨(R u21 (R u1 Z842 1) 21),Z1756,Z2643,Z3752⟩,⟨(R u85 Z1066 85),(R u101 Z1938 101),(R Z2856 u120 120),Z4002⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
