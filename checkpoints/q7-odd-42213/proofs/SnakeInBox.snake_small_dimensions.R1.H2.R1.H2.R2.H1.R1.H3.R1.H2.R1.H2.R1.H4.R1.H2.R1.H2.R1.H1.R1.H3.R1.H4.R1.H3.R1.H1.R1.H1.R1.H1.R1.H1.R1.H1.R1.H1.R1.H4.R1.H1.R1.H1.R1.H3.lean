import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2692196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657408552976) (lf 57349) (lf 57349)) (lf 8412526040113757855906) (lf 1044949476249747592) (lf 1076488969238724782)) (node (node (lf 110510650499207) (lf 1335363) (lf 110510650499207) (lf 110510650499207)) (lf 15906250925) (lf 123709085524113) (lf 1007727)) (node (node (lf 117108257235091) (lf 116561655005256) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 12839352759550854397980) (lf 3309867)) (node (lf 120407060603027) (lf 55530236715013) (lf 1062977070778040516) (lf 3318163))) (node (node (node (lf 1409359877) (lf 109961363914776) (lf 1409359877) (lf 1409359877)) (lf 127005338427527) (lf 6241787981) (lf 1666398938913718322)) (node (node (lf 86321394720901) (lf 16643981347) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 1744981) (lf 3350935)) (node (node (lf 1237015) (lf 16913170516) (lf 1237015) (lf 1237015)) (lf 4094124083) (lf 139103053717661) (lf 3277117)) (node (lf 88521223397525) (lf 8412670172895966150788) (lf 9076870068535266394310) (lf 3359079))) (node (node (node (lf 1105927) (lf 13087506460) (lf 1105927) (lf 1105927)) (lf 128105521160357) (lf 8707854109071898083468) (lf 3080313)) (node (node (lf 7674638256168252850312) (lf 16912810024) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288670225) (lf 120960574849172) (lf 3293463)) (node (node (lf 118207768879251) (lf 15772450916) (lf 118207768879251) (lf 118207768879251)) (lf 103915996946589) (lf 647199) (lf 3293511)) (node (lf 123705863905425) (lf 118210990497927) (lf 1049465172316979368) (lf 3359091))) (node (node (node (lf 1122313) (lf 1597470) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 5436465225) (lf 16980599003)) (node (node (lf 46731190509587) (lf 14228676692) (lf 46731190509587) (lf 46731190509587)) (lf 33538661834789) (lf 1007707) (lf 3309861)) (node (lf 101715094462601) (lf 21475328048) (lf 106993846205060452603936802) (lf 3391829)) (node (lf 55528088969221) (lf 12101424440460528091144) (lf 139104127590605) (lf 3408255)))) (node (node (node (node (lf 9518817198302440767492) (lf 9664552976) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368103) (lf 745539) (lf 202317522370640)) (node (node (lf 84122371432581) (lf 14227767331) (lf 84122371432581) (lf 84122371432581)) (lf 15906349229) (lf 1728595) (lf 17249042656)) (node (node (lf 86321931657349) (lf 126457259802696) (lf 86321931657349) (lf 86321931657349)) (lf 20804157462) (lf 123709890977949) (lf 3391797)) (node (lf 119857237680274) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 3440993))) (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 7315497029) (lf 2023603)) (node (node (lf 112710479093893) (lf 98967321215016) (lf 112710479093893) (lf 112710479093893)) (lf 3288719401) (lf 1531274456545771540) (lf 3514795)) (node (node (lf 17044108140551) (lf 14362173526) (lf 17044108140551) (lf 17044108140551)) (lf 12550824091) (lf 794715) (lf 3408193)) (node (lf 121508719763613) (lf 56630687899719) (lf 9076870068535266164902) (lf 3506535))) (node (node (node (lf 2617434119) (lf 123155772080156) (lf 2617434119) (lf 2617434119)) (lf 6789194545579406164104) (lf 7449747535) (lf 3080313)) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (lf 97318457409704) (lf 1540278906820018198) (lf 3424537)) (node (node (lf 117657945956486) (lf 15772467302) (lf 117657945956486) (lf 117657945956486)) (lf 851282596235411612) (lf 193520556802128) (lf 3424585)) (node (lf 319523) (lf 127007486173319) (lf 909419) (lf 3375481))) (node (node (node (lf 22541666164741) (lf 15033171998) (lf 22541666164741) (lf 22541666164741)) (lf 1925295) (lf 44535388905489) (lf 141304224768237)) (node (node (lf 46731190542357) (lf 15033983072) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674136125460) (lf 14698569883) (lf 3309863)) (node (lf 6789122479188201341064) (lf 680003) (lf 59930162520133) (lf 3359063)) (node (lf 88253503491431971867082756) (lf 114912455614661) (lf 1067481769849749676) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (lf 6912548903) (lf 1794253) (lf 202317522141232)) (node (node (lf 110511187370117) (lf 15033172003) (lf 110511187370117) (lf 110511187370117)) (lf 3288719375) (lf 102157552558725185994768402) (lf 3187075)) (node (node (lf 117108257235077) (lf 16913072200) (lf 117108257235077) (lf 117108257235077)) (lf 136901614280873) (lf 123709890928845) (lf 3522869)) (node (lf 1286173) (lf 117111478853765) (lf 1612349146651181126) (lf 3539297))) (node (node (node (lf 11074084997) (lf 136349643374616) (lf 11074084997) (lf 11074084997)) (lf 1333091880732508196) (lf 15906513101) (lf 1859795)) (node (node (lf 113809185431687) (lf 116559507521576) (lf 113809185431687) (lf 113809185431687)) (lf 401455) (lf 121510330785989) (lf 3326217)) (node (node (lf 47830433718279) (lf 125359358771296) (lf 47830433718279) (lf 47830433718279)) (lf 4094124061) (lf 6510272543) (lf 3522881)) (node (lf 8117414157133615939732) (lf 56630687883271) (lf 128108608659625) (lf 3285391))) (node (node (node (lf 11208302727) (lf 15771861020) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 14027448519) (lf 140754200477928)) (node (node (lf 12013756563) (lf 126455917625396) (lf 12013756563) (lf 12013756563)) (lf 3557187603) (lf 135254360342678) (lf 3277083)) (node (node (lf 153933305790484) (lf 16644923512) (lf 153933305790484) (lf 153933305790484)) (lf 12819316910) (lf 141302345375905) (lf 3162443)) (node (lf 1368227) (lf 8486466157489704943750) (lf 1958123) (lf 3473785))) (node (node (node (lf 40133852274697) (lf 1925150) (lf 40133852274697) (lf 40133852274697)) (lf 3288703013) (lf 5436416017) (lf 141304224653501)) (node (node (lf 29139004465157) (lf 15436636262) (lf 29139004465157) (lf 29139004465157)) (lf 101716973740181) (lf 53332555817045) (lf 3424553)) (node (lf 828750302635278472) (lf 1728707) (lf 1603340847750594596) (lf 3539287)) (node (lf 125905692598437) (lf 128106595147913) (lf 7449927727) (lf 9663963152)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 1794243) (lf 1007667)) (node (node (lf 110512261177481) (lf 15435874339) (lf 110512261177481) (lf 110512261177481)) (lf 11142328842871013425166) (lf 14698602707) (lf 3260675)) (node (node (lf 117110136348821) (lf 126458065109076) (lf 117110136348821) (lf 117110136348821)) (lf 136351858458792) (lf 123709890863261) (lf 3473719)) (node (lf 51131384569869) (lf 125908377182341) (lf 13208364209366475784230) (lf 3391845))) (node (node (node (lf 11074183301) (lf 10940022812) (lf 11074183301) (lf 11074183301)) (lf 101716168335525) (lf 13758931085) (lf 16712130791)) (node (node (lf 114910844690577) (lf 126455112319016) (lf 114910844690577) (lf 114910844690577)) (lf 3288702993) (lf 120960574963908) (lf 3522833)) (node (node (lf 2080563207) (lf 136354475212896) (lf 2080563207) (lf 2080563207)) (lf 11658617006051033448476) (lf 745559) (lf 3260741)) (node (lf 1288046537603203086) (lf 118211393167559) (lf 136904835899593) (lf 3457393))) (node (node (node (lf 11208417415) (lf 1335326) (lf 11208417415) (lf 11208417415)) (lf 483375) (lf 16040714383) (lf 140754200363192)) (node (node (lf 15944596496403) (lf 16912908340) (lf 15944596496403) (lf 15944596496403)) (lf 12148170899) (lf 1794139) (lf 3522847)) (node (lf 88520954929301) (lf 21475328048) (lf 140752589553824) (lf 3293515)) (node (lf 29140078370853) (lf 44535120453641) (lf 7315693645) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 11275624488) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020201997) (lf 123709085573265) (lf 1153060609606910140)) (node (node (lf 83417800140907063963435012) (lf 16643981379) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 103915996881045) (lf 53332555702301) (lf 3162411)) (node (lf 50029859676187) (lf 55530505183301) (lf 130307766132933) (lf 3211615)) (node (lf 125906229502117) (lf 1044949476249747652) (lf 131407143362735) (lf 9664225296))))) (node (node (node (node (node (lf 155653) (lf 123154966773776) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 1044949476249731208) (lf 7449976913)) (node (node (lf 92919001325703) (lf 1597603) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 1008921229322191048) (lf 25636585582)) (node (node (lf 99516339626131) (lf 117661166649416) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 12839366271999003951132) (lf 3326251)) (node (lf 120409073885339) (lf 55531042086981) (lf 1062977070778040484) (lf 3342687))) (node (node (node (lf 2483101701) (lf 116558433779736) (lf 2483101701) (lf 2483101701)) (lf 783718705347707014) (lf 7315529805) (lf 2056439)) (node (node (lf 112709673787525) (lf 16644333688) (lf 112709673787525) (lf 112709673787525)) (lf 16040452263) (lf 51132995624981) (lf 3416479)) (node (node (lf 17044108140563) (lf 123159664394326) (lf 17044108140563) (lf 17044108140563)) (lf 8254890043) (lf 139103053652125) (lf 3326269)) (node (lf 103914654638235) (lf 1630279) (lf 9076870068535266394278) (lf 3408231))) (node (node (node (lf 1543577607) (lf 109961632350236) (lf 1543577607) (lf 1543577607)) (lf 128104447385737) (lf 1695823) (lf 3080313)) (node (node (lf 7674638256168252833928) (lf 12080144436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 401425) (lf 1761367) (lf 3326231)) (node (node (lf 118207768879239) (lf 136354743648356) (lf 118207768879239) (lf 118207768879239)) (lf 139100905971885) (lf 12913153246644708950046) (lf 3342663)) (node (lf 88521156264080) (lf 127007083520135) (lf 1117020816129196200) (lf 3391859))) (node (node (node (lf 22541666164743) (lf 13422362654) (lf 22541666164743) (lf 22541666164743)) (lf 1925293) (lf 6510223439) (lf 16980598971)) (node (node (lf 46732801122323) (lf 14362001475) (lf 46732801122323) (lf 46732801122323)) (lf 29140480991253) (lf 745499) (lf 3326245)) (node (lf 88520954912905) (lf 1597507) (lf 15504023779) (lf 3473749)) (node (lf 55528894341157) (lf 1477220814650114056) (lf 139104127590573) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 3154452519) (lf 12175328519692063703106) (lf 202317522370608)) (node (node (lf 92918464454789) (lf 14228414548) (lf 92918464454789) (lf 92918464454789)) (lf 15906218125) (lf 5839167571) (lf 17249009888)) (node (node (lf 99516339658901) (lf 13422649416) (lf 99516339658901) (lf 99516339658901)) (lf 170427658059798) (lf 139103053766869) (lf 3424565)) (node (lf 119859250954395) (lf 117111747322053) (lf 1892455) (lf 3473761))) (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 7315628109) (lf 2056419)) (node (node (lf 918828891648401540) (lf 11274838056) (lf 918828891648401540) (lf 918828891648401540)) (lf 26941189333009) (lf 1531270608053633044) (lf 3547567)) (node (node (lf 2080579607) (lf 15772336214) (lf 2080579607) (lf 2080579607)) (lf 9224227824150620029082) (lf 6510305311) (lf 3440961)) (node (lf 121506572181645) (lf 47833655336967) (lf 9076870067985174806694) (lf 3539303))) (node (node (node (lf 4764917767) (lf 125354795368476) (lf 4764917767) (lf 4764917767)) (lf 8560118009301034123428) (lf 647239) (lf 141303956300009)) (node (node (lf 10403094675) (lf 117659824472116) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 118211661586583) (lf 3473689)) (node (node (lf 117657878806662) (lf 136354877866086) (lf 117657878806662) (lf 117657878806662)) (lf 1135011022429913244) (lf 141302345474257) (lf 3457353)) (node (lf 417827) (lf 127008023044231) (lf 876643) (lf 3408249))) (node (node (node (lf 40133852209157) (lf 15301640222) (lf 40133852209157) (lf 40133852209157)) (lf 1532067) (lf 6510223437) (lf 141304224768221)) (node (node (lf 29138736029701) (lf 15301640259) (lf 29138736029701) (lf 29138736029701)) (lf 1387137825643986964) (lf 16846119067) (lf 3326247)) (node (lf 720660063086346376) (lf 811075) (lf 55531981545509) (lf 3408215)) (node (lf 88255274378863047984037892) (lf 110514274869385) (lf 1135037413930401964) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 10200793112) (lf 1204359) (lf 1204359)) (lf 56627600613383) (lf 1925325) (lf 202317387923504)) (node (node (lf 110512261111941) (lf 15033720928) (lf 110512261111941) (lf 110512261111941)) (lf 7449485359) (lf 14430150867) (lf 3195139)) (node (node (lf 117110136316053) (lf 117661971955796) (lf 117110136316053) (lf 117110136316053)) (lf 136901614280857) (lf 139103322218709) (lf 3359031)) (node (lf 33537050976269) (lf 125907571875973) (lf 1612349146651181094) (lf 3309923))) (node (node (node (lf 13221568645) (lf 16912678936) (lf 13221568645) (lf 13221568645)) (lf 1333088032240467976) (lf 14027432077) (lf 1859763)) (node (node (lf 113261375774854) (lf 117659019165736) (lf 113261375774854) (lf 113261375774854)) (lf 3288703017) (lf 121510330785941) (lf 3211535)) (node (node (lf 5838675991) (lf 126458870415456) (lf 5838675991) (lf 5838675991)) (lf 4094074925) (lf 794703) (lf 3547567)) (node (lf 8117414157133615939724) (lf 98530627489893313900199942) (lf 136904835915977) (lf 3375473))) (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034107016) (lf 16040730831) (lf 1153058410315186360)) (node (node (lf 14161240211) (lf 12080472116) (lf 14161240211) (lf 14161240211)) (lf 483379) (lf 1108003719927611542) (lf 3293467)) (node (node (lf 1261021641035644936) (lf 2064491) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1564858) (lf 140752589652176) (lf 3195211)) (node (lf 1466531) (lf 1646665) (lf 1925347) (lf 3506553))) (node (node (node (lf 40134926016521) (lf 16643981342) (lf 40134926016521) (lf 40134926016521)) (lf 4094042157) (lf 6510223377) (lf 141304224522429)) (node (node (lf 46731190509573) (lf 876611) (lf 46731190509573) (lf 46731190509573)) (lf 103916265447589) (lf 51133398294557) (lf 3457321)) (node (lf 828750302635262088) (lf 1859779) (lf 13134568224772871192612) (lf 3178845)) (node (lf 99517145063557) (lf 128107132035269) (lf 909391) (lf 10939924496)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 1053962173398220994) (lf 811091)) (node (node (lf 110512261243017) (lf 15436374118) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 14430134419) (lf 3293443)) (node (node (lf 117110136283269) (lf 14227955796) (lf 117110136283269) (lf 117110136283269)) (lf 136351858458776) (lf 139103322218653) (lf 3506487)) (node (lf 10478020865789331144716) (lf 8412670172896167502018) (lf 131407277777095) (lf 3457381))) (node (node (node (lf 13221666949) (lf 92369446043676) (lf 13221666949) (lf 13221666949)) (lf 101716705222823) (lf 15906611405) (lf 16712130775)) (node (node (lf 6493974569610265067656) (lf 11275165736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 401453) (lf 120960574963860) (lf 3178773)) (node (node (lf 5838725143) (lf 16913268832) (lf 5838725143) (lf 5838725143)) (lf 103916399665309) (lf 745503) (lf 3211591)) (node (lf 88521223381137) (lf 127007486189767) (lf 136904835899561) (lf 3482023))) (node (node (node (lf 13355901063) (lf 11274616862) (lf 13355901063) (lf 13355901063)) (lf 10994736881380318609442) (lf 1071971074416623758) (lf 2056315)) (node (node (lf 29138736029715) (lf 13422362691) (lf 29138736029715) (lf 29138736029715)) (lf 12550824083) (lf 761947) (lf 3178789)) (node (lf 101715094462613) (lf 2621500) (lf 1153045214430625952) (lf 3342667)) (node (lf 55528357437477) (lf 44535120437257) (lf 7315693613) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 12080021539) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315234853) (lf 123709085556937) (lf 1153060609606779068)) (node (node (lf 83418980732527781374738436) (lf 16644595832) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 846777897163571364) (lf 51132995575837) (lf 3195179)) (node (lf 32437539397651) (lf 42336097181701) (lf 130307766132901) (lf 3244383)) (node (lf 125905692565637) (lf 936859236700815496) (lf 131407344877774) (lf 13087408144))))) (node (node (node (node (node (lf 548871) (lf 125353990062096) (lf 548871) (lf 548871)) (lf 8412526037914533249156) (lf 745549) (lf 7449976881)) (node (node (lf 110511187370119) (lf 13422362659) (lf 110511187370119) (lf 110511187370119)) (lf 11611185293) (lf 941365585509941392) (lf 141304224751841)) (node (node (lf 117108525670547) (lf 123158724870216) (lf 117108525670547) (lf 117108525670547)) (lf 3422871575) (lf 123709890978005) (lf 3457327)) (node (lf 120409073868947) (lf 46734412128261) (lf 1044961022799544484) (lf 3375457))) (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 1035923583015338118) (lf 5436448781) (lf 2023651)) (node (node (lf 95118293082253) (lf 2064419) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 51132995510293) (lf 3449251)) (node (node (lf 1677910035) (lf 125358687682646) (lf 1677910035) (lf 1677910035)) (lf 11585104750433446281242) (lf 9298167940976811278492) (lf 3350935)) (node (lf 86322065875085) (lf 47834058006599) (lf 8781695141208057757862) (lf 3424615))) (node (node (node (lf 2617319431) (lf 116558702215196) (lf 2617319431) (lf 2617319431)) (lf 128105521225897) (lf 5436465223) (lf 3080313)) (node (node (lf 1204243) (lf 13087703092) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 5839151175) (lf 3375385)) (node (node (lf 83573018345606) (lf 16913301604) (lf 83573018345606) (lf 83573018345606)) (lf 139100905971869) (lf 1843297) (lf 3375433)) (node (lf 123156108116112) (lf 127008023109831) (lf 1117020815994978472) (lf 3539315))) (node (node (node (lf 40133852209159) (lf 14227767326) (lf 40133852209159) (lf 40133852209159)) (lf 1433763) (lf 53331750395977) (lf 16846119099)) (node (node (lf 15944596496389) (lf 14362894422) (lf 15944596496389) (lf 15944596496389)) (lf 33538661720085) (lf 16846135515) (lf 3211559)) (node (lf 101715631349909) (lf 565315) (lf 8634112179769926238370) (lf 3490133)) (node (lf 55528357404677) (lf 1477224663142154248) (lf 130307497500845) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 136349106503696) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 1695949) (lf 1657385143260282928)) (node (node (lf 110510650499205) (lf 14362001443) (lf 110510650499205) (lf 110510650499205)) (lf 1433647) (lf 6107603027) (lf 141304157634784)) (node (node (lf 117108525703317) (lf 15772221512) (lf 117108525703317) (lf 117108525703317)) (lf 20804059158) (lf 121510733455517) (lf 3473717)) (node (lf 981886983818403986) (lf 125907840344261) (lf 56631493189671) (lf 3490145))) (node (node (node (lf 9463472261) (lf 10201423896) (lf 9463472261) (lf 9463472261)) (lf 26940786663433) (lf 14027432133) (lf 2056403)) (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719401) (lf 12544200348022960848916) (lf 3383707)) (node (node (lf 47830836387863) (lf 136353804124246) (lf 47830836387863) (lf 47830836387863)) (lf 1548349) (lf 6510272591) (lf 3473729)) (node (lf 6936696433977169445004) (lf 56629748359175) (lf 136904835916005) (lf 3309933))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 8560081976655523119240) (lf 7449731143) (lf 141303956299961)) (node (node (lf 10403111059) (lf 123157382692916) (lf 10403111059) (lf 10403111059)) (lf 434227) (lf 135254360342726) (lf 3490073)) (node (node (lf 1253401) (lf 16913317990) (lf 1253401) (lf 1253401)) (lf 1135011022429847708) (lf 123709890896033) (lf 3490121)) (node (lf 811043) (lf 7896134315035445444742) (lf 1007723) (lf 3424633))) (node (node (node (lf 40134925950981) (lf 15435874334) (lf 40134925950981) (lf 40134925950981)) (lf 1925307) (lf 6510223433) (lf 141304224768189)) (node (node (lf 46730922074117) (lf 15302418532) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136010772) (lf 1126020867820241050) (lf 3375401)) (node (lf 828750302635278484) (lf 1614019) (lf 59930162274341) (lf 3473751)) (node (lf 88255274414894044026257412) (lf 128107132035271) (lf 1957999) (lf 85771570872336)))) (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (lf 6912598055) (lf 1695939) (lf 1007715)) (node (node (lf 92919001391241) (lf 15301640227) (lf 92919001391241) (lf 92919001391241)) (lf 3154436111) (lf 14698586323) (lf 3227907)) (node (node (lf 99516339626117) (lf 123159530176596) (lf 99516339626117) (lf 99516339626117)) (lf 136901614182553) (lf 123709890928797) (lf 3408183)) (node (lf 51129237020685) (lf 125908377247941) (lf 1612345298024710182) (lf 3342691))) (node (node (node (lf 11074117765) (lf 10469228572) (lf 11074117765) (lf 11074117765)) (lf 1333091880732508168) (lf 14832738501) (lf 1728691)) (node (node (lf 26939175854089) (lf 123156577386536) (lf 26939175854089) (lf 26939175854089)) (lf 26941055115281) (lf 117112149942421) (lf 3244303)) (node (node (lf 2080563219) (lf 15033262176) (lf 2080563219) (lf 2080563219)) (lf 4094074909) (lf 6510207007) (lf 3178821)) (node (lf 8117414155484147122316) (lf 98531217785703672605851654) (lf 136904835915945) (lf 3408241))) (node (node (node (lf 10134610055) (lf 16912711708) (lf 10134610055) (lf 10134610055)) (lf 385069) (lf 16040714439) (lf 140754200477880)) (node (node (lf 7748434236364146507923) (lf 15772057652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 417811) (lf 135254360244374) (lf 3391773)) (node (node (lf 153933305790472) (lf 2064619) (lf 153933305790472) (lf 153933305790472)) (lf 1564846) (lf 123709823778976) (lf 3244363)) (node (lf 1859747) (lf 44535120453701) (lf 2056427) (lf 3539321))) (node (node (node (lf 40134926082057) (lf 2064414) (lf 40134926082057) (lf 40134926082057)) (lf 7315267629) (lf 123709085573321) (lf 139104127525053)) (node (node (lf 46732801187861) (lf 1925187) (lf 46732801187861) (lf 46732801187861)) (lf 103916265447573) (lf 53332555767885) (lf 3506473)) (node (lf 1269787) (lf 1613893) (lf 1603336999258325028) (lf 3277149)) (node (lf 125906229469349) (lf 128106595131529) (lf 909359) (lf 92368640737296)))) (node (node (node (node (lf 873787397950718084) (lf 10201096216) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 1679437) (lf 811059)) (node (node (lf 7379454313395251101828) (lf 1335403) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702671) (lf 14698569875) (lf 3318163)) (node (node (lf 6641530511650192507012) (lf 15772319828) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 136351858360472) (lf 139103053717709) (lf 3522871)) (node (lf 10478164980977407000588) (lf 7822338331541218279556) (lf 128108608413863) (lf 3506533))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 101716168335497) (lf 14832738445) (lf 16577781975)) (node (node (lf 7674566190327676371080) (lf 15771959336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288670225) (lf 117112082825364) (lf 3211543)) (node (node (lf 5838659591) (lf 126459138850916) (lf 5838659591) (lf 5838659591)) (lf 139100906021045) (lf 712783) (lf 3227975)) (node (lf 123705863938201) (lf 113812943986823) (lf 128108474212521) (lf 3506545))) (node (node (node (lf 13356032135) (lf 12080021534) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 1712209) (lf 1007707)) (node (node (lf 46730922074131) (lf 13423370312) (lf 46730922074131) (lf 46730922074131)) (lf 837768498751226002) (lf 8255152219) (lf 3195173)) (node (lf 88520954929289) (lf 21475328048) (lf 1859683) (lf 3227987)) (node (lf 29139809902597) (lf 1477224663142154308) (lf 7315497005) (lf 3359103))) (node (node (node (lf 84122371432583) (lf 12080930868) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 114912724066449) (lf 1139548160517701820)) (node (node (lf 86321931657363) (lf 2064451) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163571348) (lf 12839366271999406669852) (lf 3244331)) (node (lf 10404369013426366930962) (lf 55531042054213) (lf 128108474179749) (lf 3277151)) (node (lf 125906229436549) (lf 8560226109437932765320) (lf 131407344877742) (lf 109960827043856))))) (node (node (node (node (node (lf 548883) (lf 126453501706256) (lf 548883) (lf 548883)) (lf 8412526040113556504708) (lf 647235) (lf 7449747505)) (node (node (lf 110512261111943) (lf 13423108168) (lf 110512261111943) (lf 110512261111943)) (lf 15906218149) (lf 1008921229322190992) (lf 17249042680)) (node (node (lf 117110136283283) (lf 125357748158536) (lf 117110136283283) (lf 117110136283283)) (lf 20804157478) (lf 139103322218715) (lf 3375413)) (node (lf 102265051635858) (lf 55531042021381) (lf 1062975421309026468) (lf 3408225))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 6241755205) (lf 2023635)) (node (node (lf 112710479126669) (lf 2064547) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 1531274456545771588) (lf 3482023)) (node (node (lf 47830433718291) (lf 126458199326806) (lf 47830433718291) (lf 47830433718291)) (lf 12685107355) (lf 6510305367) (lf 3375425)) (node (lf 103914654638229) (lf 56630151028807) (lf 9076843046387410583718) (lf 3457383))) (node (node (node (lf 4764803079) (lf 117658213859356) (lf 4764803079) (lf 4764803079)) (lf 128105521160329) (lf 663631) (lf 3080313)) (node (node (lf 1543675923) (lf 109963242962996) (lf 1543675923) (lf 1543675923)) (lf 97318390276241) (lf 5839052823) (lf 3408153)) (node (node (lf 117657945956498) (lf 15435915366) (lf 117657945956498) (lf 117657945956498)) (lf 139100905906333) (lf 6510321745) (lf 3408201)) (node (lf 303139) (lf 118211393151111) (lf 893035) (lf 3252619))) (node (node (node (lf 40134925950983) (lf 14362001438) (lf 40134925950983) (lf 40134925950983)) (lf 1532079) (lf 5436448841) (lf 1135045110511911098)) (node (node (lf 29139004497941) (lf 15033172035) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136125476) (lf 14832853147) (lf 3227943)) (node (lf 101715631349897) (lf 581699) (lf 1876069) (lf 3539285)) (node (lf 55528894275589) (lf 1477224663142137864) (lf 139104127393965) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 16912613392) (lf 1335429) (lf 1335429)) (lf 2751782919) (lf 1679555) (lf 1657385143260282928)) (node (node (lf 92919001325701) (lf 14362632278) (lf 92919001325701) (lf 92919001325701)) (lf 3288719399) (lf 5704933395) (lf 3162371)) (node (node (lf 99516071190661) (lf 136352864600136) (lf 99516071190661) (lf 99516071190661)) (lf 101716973658265) (lf 139103053766813) (lf 3506485)) (node (lf 119859250946194) (lf 125908377215173) (lf 61029808136231) (lf 3514795))) (node (node (node (lf 10000343173) (lf 15771828248) (lf 10000343173) (lf 10000343173)) (lf 26940786647049) (lf 14832771277) (lf 2056371)) (node (node (lf 9961593105863934074886) (lf 109962437656616) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288719377) (lf 1531274456545656852) (lf 3178761)) (node (node (lf 1677910023) (lf 16913186902) (lf 1677910023) (lf 1677910023)) (lf 4094124085) (lf 794711) (lf 3506497)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 128108608659657) (lf 3342701))) (node (node (node (lf 10134560903) (lf 10469859356) (lf 10134560903) (lf 10134560903)) (lf 8560118005452542083208) (lf 909391) (lf 141303956185273)) (node (node (lf 12013723795) (lf 125356405981236) (lf 12013723795) (lf 12013723795)) (lf 3959857203) (lf 118211594469526) (lf 3522841)) (node (node (lf 1261021641035644936) (lf 16643981419) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1135011022027194524) (lf 141302345474209) (lf 3539273)) (node (lf 1351843) (lf 8486430125394151096454) (lf 1941739) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 876574) (lf 22541666230281) (lf 22541666230281)) (lf 1053944579064430754) (lf 53331750363153) (lf 141304224653533)) (node (node (lf 46732801155093) (lf 15435874371) (lf 46732801155093) (lf 46732801155093)) (lf 101716973740197) (lf 1810525) (lf 3408169)) (node (lf 828746454143238280) (lf 1630403) (lf 1603340847750594628) (lf 3490135)) (node (lf 99517413531813) (lf 114912455614601) (lf 909415) (lf 9663922192)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (lf 6912532487) (lf 1794255) (lf 1007699)) (node (node (lf 110511187435657) (lf 15302156388) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 14295916691) (lf 3252619)) (node (node (lf 117108525670533) (lf 125358553464916) (lf 117108525670533) (lf 117108525670533)) (lf 101716906541208) (lf 139103322218701) (lf 3424567)) (node (lf 51131384569877) (lf 125907840311429) (lf 1612349146650951718) (lf 3375461))) (node (node (node (lf 13221601413) (lf 10469269532) (lf 13221601413) (lf 13221601413)) (lf 1333091880732491784) (lf 15906480325) (lf 1126035161941164210)) (node (node (lf 10035389090457605734408) (lf 125355600674856) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3288703017) (lf 121510330671253) (lf 3457297)) (node (node (lf 5838659603) (lf 15772418144) (lf 5838659603) (lf 5838659603)) (lf 4094009373) (lf 794655) (lf 3227973)) (node (lf 8117414157133615890572) (lf 98531217821735768159698950) (lf 128108608430249) (lf 3441009))) (node (node (node (lf 13355835527) (lf 286750) (lf 13355835527) (lf 13355835527)) (lf 483373) (lf 13893165199) (lf 136905708339384)) (node (node (lf 1220629) (lf 136351522422836) (lf 1220629) (lf 1220629)) (lf 12550840499) (lf 1108003719927611542) (lf 3522845)) (node (node (lf 153933305774088) (lf 16913465464) (lf 153933305774088) (lf 153933305774088)) (lf 21475328048) (lf 140752589652128) (lf 3260747)) (node (lf 1351717) (lf 40136939708425) (lf 1941613) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 11274616867) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094009381) (lf 114912858284177) (lf 1153060609606910172)) (node (node (lf 46732801122309) (lf 1925315) (lf 46732801122309) (lf 46732801122309)) (lf 101716973625493) (lf 53332555767837) (lf 3522857)) (node (lf 32437673631771) (lf 46734412161093) (lf 1603340847750348836) (lf 3293533)) (node (lf 125905424130181) (lf 128107132035209) (lf 7449927727) (lf 98965710602256)))) (node (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 5436448837) (lf 679987)) (node (node (lf 1155085) (lf 1925283) (lf 1155085) (lf 1155085)) (lf 16040468655) (lf 8043744303020015894674) (lf 3326211)) (node (node (lf 7822122132367603810436) (lf 136353669906516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1531963) (lf 121510330736797) (lf 3391803)) (node (lf 10478164998020038606868) (lf 8412634141899923931268) (lf 127008828350631) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 10469531676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716168319113) (lf 15906480269) (lf 2039929)) (node (node (lf 7674638247921714299016) (lf 136350717116456) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 401449) (lf 990909030104334484) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 15301697636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 139100906021021) (lf 712735) (lf 3260743)) (node (lf 123705863938193) (lf 127008023060679) (lf 136904835670185) (lf 3539313))) (node (node (node (lf 7305658333200028598407) (lf 548894) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417379) (lf 53331750412361) (lf 1007675)) (node (node (lf 29139004465171) (lf 14227767363) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 745555) (lf 3227941)) (node (lf 101715631349911) (lf 2621488) (lf 6913040483) (lf 3375445)) (node (lf 55528894308389) (lf 12101424440460528091144) (lf 13429720636300764741676) (lf 3383707))) (node (node (node (lf 92918464454791) (lf 548899) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 123709085556881) (lf 1153060608667254972)) (node (node (lf 99516071190675) (lf 2064579) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 12839366271999406604316) (lf 3260715)) (node (lf 10404369013426501148690) (lf 46734143692805) (lf 130307497435301) (lf 3293535)) (node (lf 6641602578041397330052) (lf 1044945627757707400) (lf 131407344681134) (lf 116557896908816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcd433e852110a5 0x1f3c3c44959865a 0x7cc181495b8d92 0x1f6c3cc495d822a) (w 0xba24b0c7b512bf 0x1da24b1c2cd01de 0x259e3a289658fbe 0x1b144b4c7df0e25)) (q (w 0xb340a8830912d7 0x224b7c0ef12db 0xc1a4b8c06300d2 0x1bf40f5825b0416) (w 0x1a5434886970db6 0x168a4b9c0090d1e 0x5424bac6290c66 0x17bc34149778266))) (q (q (w 0x2b405880be92f3 0x32c0c340b18836 0xc9c0c741a18342 0x6be0d781b712f7) (w 0x22fa4bec9650d89 0x1f4041880d057a 0xec082801c92ff 0x12ea4c0c4b90976)) (q (w 0xc224c1c6770c5a 0x261e09d8985859a 0xf3a4c4c48b0951 0x262e26784d10c7a) (w 0x13524c6c7df0fb9 0xee4267c4cf0c4e 0x263e074814e89ab 0x264608d83910979)))) (q (q (q (w 0x19da4c9c3110cad 0x157c2c849958c46 0x26663ed86d4932f 0x19143ee87df0f91) (w 0x267608984ba9337 0xc544cfc5bf0cb1 0x1da43ef875e9343 0x26963ed87289347)) (q (w 0x1f643a946d58daa 0x1ab43e08620934f 0xc3c18988be8f83 0x1c2e3e7870a9353) (w 0x26ae3d387bb0ed9 0x15d24d6c9690e0d 0x1f6c3b049af8c36 0x16024d9c7871363))) (q (q (w 0xefc2d349b58b7a 0x26e63c7878c936f 0x269438449bb8e5e 0xbaa4dfc357137b) (w 0x134a4e0c6a30e12 0xe2c25c49c3877e 0x22a418a88d6938b 0xf0426749a99352)) (q (w 0x27263ef8726938f 0xc1c4e5c9690e4d 0x1c2c17649cd86be 0x20ea385c3570e56) (w 0xbf24e7c853062a 0xa5418349d18c52 0x274e1c584c0852b 0xbaa4eac713060d))))) (q (q (q (q (w 0x1f7c3d949d7859a 0x1b024edc7a113b3 0x272c1af469d8d3a 0x248408988d88d83) (w 0x277e3ed87b493bb 0x1e3432286a90fa5 0x1c043c087588f1b 0x19524f0c25b0816)) (q (w 0x243c48189e38c76 0x279e16c82fc93cb 0x41c00e49e9820e 0x27b62df865693d7) (w 0x1c0a4f7c32d0cf5 0x195a381c25b0d42 0x1f6c3e549f18c76 0x275c32289f38e12))) (q (q (w 0x27de24984ba93eb 0x19ea4fcc61d0ae9 0x148425d49fb868a 0x143428f841a93fb) (w 0xffc216840093ff 0x1b0e35086c29403 0x72501c7db0e11 0x243a47dc8a311f6)) (q (w 0x1c3a502c8af062a 0x28263b28a078f1e 0x28362558a0b85d6 0x1eec3b14a0f859a) (w 0x15d42558a118f36 0x26ce4d985489427 0xd7c4e4c9c90fb9 0x26ce4d984ae942b)))) (q (q (q (w 0x194a3b2c78f0ec9 0x6f44344a178622 0x73c0e8824e9433 0x28762eb867e9437) (w 0x1cac50fc7cf0f99 0xd7c511c6431443 0x289e4d887ca944b 0x5aa514c6450956)) (q (w 0x1f7c3d04a2b837a 0x13b2517c797145b 0x143c20d4a318cc2 0x28d630f84aa9467) (w 0x1f72380c70104b5 0x28de34189d993b2 0x28e62db821f04a1 0x13b251dc51b13f5))) (q (q (w 0x190251ec49d0302 0x218400e4a27944e 0x50c0a0886190b2 0x240a520c867147f) (w 0xd6a521c3c50776 0x1c4c1854a459396 0x27fc4c04a478d5a 0x275635689d49303)) (q (w 0x1c2a4f5c11b13d5 0x27fe0ef870b857e 0x1c24351872906b5 0xb34525c2e91493) (w 0x39c527c335149b 0x100c018830094a3 0x130428e842f069a 0x125c20d801d0716)))))) (q (q (q (q (q (w 0x18da529c635092a 0x7420d82d909ca 0x12f425d83910716 0x274a529c9eb14a6) (w 0x125420d89d38a3e 0x26f64de82e894ab 0x273252bc2bf06c1 0x5ca52cc2cd057e)) (q (w 0x1842014a5b80c2 0x124c2684a5d88ba 0x208c18988c894bf 0xb74335863694c3) (w 0x297c0ad81410976 0x4844c54a638926 0x1c9c3568713061a 0x1c9c1ad4a6586be))) (q (q (w 0x2916522830694cf 0x5ca534c2c306c1 0x1f3c3954a6b8212 0x19ac25d4a6d8de2) (w 0x26f41b04a6f8c6e 0x29ce1c7858494e3 0x2952332c6650c6d 0x99c52989810232)) (q (w 0x29124c0c22304ba 0xc444c04a53866a 0x1d224c0c65703a2 0x29d63c48a558f9e) (w 0x1f8c38bc7cf0e2d 0x29e603987ea94ef 0x1bf453dc7c70d29 0xa1c2f54a7d8012)))) (q (q (q (w 0x94a53fc5810b0a 0x2a062f58281050e 0x1bc2541c34304dd 0xcf45414a858f9e) (w 0x2453d87549507 0xb341734a7b8816 0x2a263e38754950f 0x2a2e3b087db0e8d)) (q (w 0x204a546c9d50e89 0x17842c04a8f8a6e 0x2a4e196835c9523 0x1a9454ac72b06bd) (w 0x160a54cc749152f 0x198c31b4a9b8bc2 0x7c400e826f05b6 0x17842c08583072e))) (q (q (w 0x2a7e19682fc953b 0xc1a550c61d060d 0xd1c1374aa3859a 0x148c519433f867e) (w 0x2a960ef85749467 0x35234fc6a10d3d 0x35c4d946a185b2 0x2aa630d856e954f)) (q (w 0x1a8c3b08799094e 0x2aae3c7876e8f33 0xbbc18b4aad8e36 0x279e08189e6955f) (w 0x8c2558c95d003a 0xafc5324ab383be 0x2ad630d84aa94cb 0x9ba55bc6610c6d))))) (q (q (q (q (w 0x1984331841b0bce 0x28cc19f867f0cf6 0x2ae631c86508bcf 0x26ec1ad4abb8b3a) (w 0x2afe38d830c957b 0xd7a560c46d0a91 0x8ec1114ac3857e 0xafc11a4ac58536)) (q (w 0xf943a686a90dea 0x2b2603a8ac788da 0x1d3a556caad0615 0x1e3c3a64acb8d56) (w 0x1b3a566c6f50e9b 0x1ca41af46cf8d56 0x2b461be84a6959f 0x22569c0e91079))) (q (q (w 0x2b5e34b8ad58d2a 0x2b6635186c702ad 0x217256dcac9116d 0x2b0c4574add8a6e) (w 0x14bc56188b295bf 0x2b8e29b886695c3 0x12643324ae58a5e 0x2b9e01e81fe8ccb)) (q (w 0x233a574c07507c5 0x1614575c8c706fa 0xa9c1af4aed86ea 0x1bde35586f695df) (w 0x9ba578c6ab0e39 0x15143444af3843a 0x2bde23683e495eb 0x3bc4eb4af980ea)))) (q (q (q (w 0x1c46355871095f7 0x2bf61c3837f120d 0x152253eca7d04b5 0x11b41ee4aff94ea) (w 0x2c0e23689b29603 0xc1a582c6fd04b5 0x1d542054b078c32 0xd0419d826e9613)) (q (w 0xd063dd87b88677 0x152430987b98f16 0x1bc654b86f09617 0x29d41ee4a97846a) (w 0x29d6236837d0a92 0xdf41ee4b0d916e 0x2c463178300961f 0x2a32589c46d161d))) (q (q (w 0x4ac43a4a8d859a 0x2c5e3448650962b 0x13dc4d94b198c72 0x2c7627b8b029637) (w 0x2c7e38487db0d8d 0x1d1a557c239155d 0x802590c57712be 0x2aca100c2f30506)) (q (w 0x29944574b23857e 0x29961b783a31592 0x2994592c53710b5 0xefc11c83c500ba) (w 0x22ba532ca8f0412 0x3a44214b0d961a 0x24343b08a330952 0xafc11886ef0fb6))))))) (q (q (q (q (q (q (w 0xe8c1b78b0d1592 0x1604100867d09de 0x18b424d801d007a 0x7441b78a650912) (w 0xf142cf859d00ba 0x2a3c1df81d70472 0x2c845874a338412 0x299656d846d06fa)) (q (w 0x1cc430986ab0f7d 0xafc56dc4730d57 0x299445787fd15be 0x88c150829b017e) (w 0xc401a85e10862 0x126c24c801d0836 0x173c2eb86690c6e 0xdbc11c8aaf1466))) (q (q (w 0x8240e886390746 0xf141df859f00ba 0x28ce55d81d7151e 0x195a532c28305f9) (w 0x28ce2ce86391466 0x25ba557c0ef05d5 0xcb45224b0d8256 0x2c9e3dd874a9643)) (q (w 0x16144254b298d96 0x15241ef84f706ea 0x1a943c4846d161e 0x1b2c353874b0d92) (w 0xf7c55188c687bf 0xf7e36286ad0e26 0x55a353c0ef15a5 0xb721efc6a707be)))) (q (q (q (w 0x2a34587474b81a2 0xca41374a8d88da 0x19a42f184ed0c6e 0x2a742c1841b0cde) (w 0x1a943a48b0e953b 0xb3439588c7119e 0x55a352c9cd06be 0x167432b4ad39652)) (q (w 0x2b2c5874b2b8c72 0x231c467871d08da 0x2a7238ec96f061a 0x48438e85830b9e) (w 0x262e1d1836f1316 0x1b6c03d8b1303d5 0x2434786910d5e 0x2abc25581c706ca))) (q (q (w 0x1c1c3a2875f02ae 0xaec16186ad0d8a 0x2734092812f0e26 0x3bc166896f1546) (w 0x1c74095885c953b 0x1c7610483a30b0a 0x1c7421680b3017d 0x1740e8801d0146)) (q (w 0x2a6c35240a386de 0x11b405187f70586 0x2a7446a88c70836 0x7400f82090746) (w 0x28e1b7805d03a2 0x28a352ca8b0955 0x262c244849b0932 0x167402e820903a2))))) (q (q (q (q (w 0x89c1e283bf0b3e 0x8ec11e8311043a 0x2a3c31c8a331656 0xb3452988428147) (w 0x74448688c70bce 0x213c53e423b8412 0xaec1978335106e 0x291409283690562)) (q (w 0xb344b78a9d139a 0x2bb458d883c8e3b 0x194035871c9317 0x11b4353898b07be) (w 0x19e41668b2087bf 0x179c2e785d511aa 0x28c50b823b07be 0xe8c1b78227043a))) (q (q (w 0x167410481d10c72 0x2a3c1e283bf0b3e 0x2840db40a39466 0xe8c5648b248477) (w 0x1a8c3b084ae87bf 0x8241ef45e786ea 0x1fd21efc0a3151e 0x2bda38ec07500e2)) (q (w 0x160a4c5c07515a6 0x4ac1864a338bc6 0x1c9c356871314a7 0xafc431835f1517) (w 0xefc10483df115e 0x55a051c0a3151e 0xf7e0778aa312d6 0x129a54ec9b10d8d)))) (q (q (q (w 0x1a3c0044acb89ea 0xc44558468f8d22 0xcbc1588a7c9563 0x19403581250666) (w 0xf7c4b78a45139a 0x230418888d9059a 0xe8c3448ac90ca6 0x167410485450c72)) (q (w 0x22944a983bf1222 0x28e54780a311fa 0x2bb635187610951 0x1a8c57bc72906c1) (w 0x13dc2544b218ec2 0x2afa596c8551657 0x4cc264876f0d52 0x2a3c24582090746))) (q (q (w 0x1bca354c0a3125e 0x2cbe3658abf8f76 0x4cc4bb897d0991 0xe8c599c48b1663) (w 0x2ab42644b3581de 0x12a454e8150955b 0x71c0e58aae966f 0x55c09289709673)) (q (w 0x4bc0aa497182a2 0x1a5c0118ad49677 0x96c38386fd15f6 0xcbc19982b10d5a) (w 0x27343898125025e 0xc1c1ef896f148a 0x1f3c36443df859a 0x54437ec72b0d93)))))) (q (q (q (q (q (w 0xf7a59ec35f15ab 0x2cd4471888d1252 0x14bc46543df8412 0x2cfe06b8150966b) (w 0x1e1c1af86070a91 0x1a0c3b086a30e52 0x82418386190952 0x1c4c54780e909ee)) (q (w 0x187c18346a38fba 0x1a8e38982090d46 0x1abc34a897100f5 0x1d443aa86910d2e) (w 0x14a423584730816 0x10c01283db0a66 0x5440ab84af0a92 0x1ab4362875f0f0a))) (q (q (w 0x2a3c27b80e90d46 0x14bc494888d11c6 0x294c43346918146 0x2b8439386ad0e26) (w 0x1a4442383451562 0xdbc1ef8b350a5e 0x1aa402e820903a2 0x219a051ca8f0146)) (q (w 0x1a4609983df8256 0x1d8234ac1d11589 0x2c7c1754697934a 0x1ac0ab46a382ae) (w 0x1ab629b88648d53 0x9b420d40a38146 0x33c285875585ba 0x12f453784bb086a)))) (q (q (q (w 0x142c3aa86368fbb 0xec25c866b0a3a 0x13443ee80c9003a 0x18e41b783c50926) (w 0x2b942cf805d03a2 0x22cc56489028eab 0x2aec3aa80a28fbb 0xdbc1dd89808eab)) (q (w 0x167c2ce805d0c72 0x10d4285841a92e3 0xf3424984bd0976 0x744111498186de) (w 0xf1429787dc934b 0xe8c3eec9711302 0x74402e89eb0412 0x2a3c051875506de))) (q (q (w 0x9a41114971844e 0x1740e8822712e2 0xe8c45e87dc92e3 0x74402e89eb0412) (w 0x1d544b8899306de 0x2a3c2ce86390146 0x1d5602e89a48147 0x13223eec3990b09)) (q (w 0x167458c49718c3e 0x552051c5450146 0x264e1b089818dfa 0x55a4f5c12b10c9) (w 0x77c1194a6f81d6 0x1b3450382e89563 0x14c443a4a0782a2 0x2b1659481549577))))) (q (q (q (q (w 0x22ca564c3990981 0x2af42a44ae18a5e 0x298c4654abd88da 0x236411182670a5e) (w 0x195c3288313062a 0x167402e863903a2 0x120a58cc0a30b3e 0x6ec05d80c1014e)) (q (w 0x26ee4dd85488907 0x20f427b8b2986be 0x18403987f70906 0xf14463846d158e) (w 0xafc29788cb077e 0x298434a82230542 0x82418983151352 0x1741d1863f03a2))) (q (q (w 0x2c64051814d0a8a 0xa862ce86390cae 0x178454d8ae70b01 0x7fc1ce85848907) (w 0x198431b82dd001a 0x106a34ac4830836 0x120e24186950932 0x1bcc3dd87191545)) (q (w 0x1b0241ecb230d2b 0x82452c4a61857e 0x2b9e3ef86ec958f 0x2cd65918b198e26) (w 0x22c45028a8d116d 0x9a45318483158e 0xc54111825d04ce 0x8241e286570ca2)))) (q (q (q (w 0xe8c31c863f03a2 0x167c2ce805d06de 0x88e15082df0146 0xb0c40080950181) (w 0x2002134c35f054e 0xcd416188470376 0x1c9c1348a4506be 0xb3455187130fbe)) (q (w 0xf3422b84510a5e 0x28c104805d06de 0x2b82134c2230542 0xa84104826914b2) (w 0x2b1c15042238446 0x18e432b831515c2 0x28c11183bf0b3a 0x88e15e880e8147))) (q (q (w 0x26f2051c0a315e9 0x1942134c36101ea 0x28e2ce86390146 0xb9a150c3150cb1) (w 0x1c5455144839492 0x269c3bc459d8fb6 0xaf41b0459f8816 0x269e18986568e27)) (q (w 0xd2e1a58261069d 0xd7a1a7c9d90c15 0xc3234bc4ab0d2e 0x5424dec35f1396) (w 0x1674384496b92d6 0x1c2656c87608b3b 0x1bcc3dd86cb02ad 0x10dc2c14a05846a)))))))) (q (q (q (q (q (q (q (w 0x296622885549493 0x552531c0e91665 0x1bce37987bb0d96 0x12f2546cad506c1) (w 0x1f7c3cb4ac78926 0x2b5630e85708fbf 0x1d45024ad985d6 0x2bd603a8234940b)) (q (w 0x2d06264861b0b21 0x144c32a86270971 0x19e42bd82fa9687 0x196432a86230c52) (w 0x18bc13f82fa968b 0x27825a3c2810cf2 0x1f8a0bcc17702f2 0x158c2d34b498f9e))) (q (q (w 0x13325a5c6390b5a 0x26bc2554b4d8932 0x1bc3fe4b4f86fa 0xdd42c34b5180ea) (w 0x2d562dc865696a7 0xc0a5abc7db0f45 0x11542ff4b5983ae 0x2d7630d859496b7)) (q (w 0x195a5afc96707c5 0x1f3c3db4b618b66 0x2d963d2860b16c7 0x1e943e787e30d05) (w 0x2da63d9861096cf 0x13225b2cb650b25 0x122c1d489891346 0x5cc01882fe9313)))) (q (q (q (w 0x25843054b6b821e 0x1e3c3d4859496db 0x16423b7c76f0c3a 0x1dbc5564b6f8c2a) (w 0x11ec2ad476f8992 0xf643084b718a2e 0x2dce508856e87b3 0x1e925bac5d70cf1)) (q (w 0xbe42c34b499692 0x1e9e3dd87a696ef 0x155a5abcb570ec1 0x2b9c3d04b798a12) (w 0x2b9e1d185aa8f43 0x15da5bdc2090bda 0x14fc43a4b7d87b6 0x1e6a5c0c92f16ff))) (q (q (w 0xbc0b6479b8f76 0x16b432b4b8382e2 0x42c1814b858c72 0x1d265b18748970f) (w 0x1cc23883e70c26 0x2e2e31782fc9713 0x12ac27780d70cf6 0x2dd42bb4b8d894e)) (q (w 0xc0c17e81d70c5e 0x2d765ae84c896eb 0xc0a5c7c9650f91 0x2d625c8c02f0062) (w 0x17bc48c4b5981ae 0x15d43ef87689727 0x157c1d4837d0992 0x1f7e02985a68ed3))))) (q (q (q (q (w 0xbea5cac1130979 0x11c41f34b978c66 0x2e6e31982fe9733 0x2e525cec63d0b55) (w 0x10c42ad4b9f8926 0x1a7e34f80089743 0x161a5d1c5631739 0x1cc1f34ba58502)) (q (w 0x2ea61d4876e974f 0xf925d5c1fd05fd 0x11c42f786110e92 0x2ebe2af8592975b) (w 0x12a430589df0ec1 0x277e1e184008ec3 0x1f32532ca6505fd 0x2c0a547cd96c6))) (q (q (w 0x1a941f14b63801a 0x2ec62f7860a8d4b 0x1cc25d9c54f02e5 0x2ed61ae87318e66) (w 0xd40db4bb78fd2 0xea42af85949773 0x2ef632d867c9777 0x51e0a48013028d)) (q (w 0x1faa0a4c7cf0f49 0x144c25d47a588e2 0x2efe22884028f9f 0x1cda36cc7330db1) (w 0x1cde1c4840b1512 0x161a544c73106bd 0xdf44a24bc18c56 0xa141014bc39222)))) (q (q (q (w 0xb725e2c1cf006a 0x175433342dd83a6 0x18062e886008ccf 0xf422fdc5d10bf5) (w 0x17442fe43d186de 0xf3e1b783ce8bfb 0xf322b2c3730ac9 0xdb41cd43cd86de)) (q (w 0x127e1b8849e8737 0xe721d0c36d0741 0xdb41cf439d86da 0x8960e88224873f) (w 0x17a22ffc5d10bfd 0x173c2f545e98b9e 0x80e0e782028bd7 0x8120ffc1cf03fd))) (q (q (w 0x73c1034205839e 0x8060e78200840f 0x1d2a5e3c63b0ca1 0x17445ad474b8652) (w 0x177e2e385de96b7 0x124210cc1c90431 0xd941c4449186d2 0xece1b383b28713)) (q (w 0xed21dbc367076d 0x71c0f443b586ce 0x15862e5856083d3 0x7b20f5c1c703d5) (w 0x21c51c41ed838e 0x2f2631c8b609473 0x2d0a5e5c13b0619 0xd0c5a34b438d0a)))))) (q (q (q (q (q (w 0x2a062e78a80968f 0x2c25c4c2c11711 0x71c4b940b1802e 0x1a6e34d800892e7) (w 0x22349c6930011 0x1be412d40098d32 0x1be637d825a8d33 0xa6212dc6ff04b5)) (q (w 0x1c7c19242998e0a 0x1bee3a8840a864b 0x102a37fc7530815 0x1d6420547058eae) (w 0x102e3ad840a8e3f 0x1582248c75d0921 0x1e4c2b047518f2a 0x1d4e3e186208ac3))) (q (q (w 0xc92310c7c50c41 0x1f6c3a943258fb6 0x1ade3dd86b68ea7 0x1b3214cc7bb0531) (w 0x1ccc36b46cd8f1e 0x1ae639986b88daf 0x1bea34cc7d70d31 0x1f6436e46fb8fae)) (q (w 0x1a4e3ec86928dbb 0x1bfa37cc7d90df1 0x1f1c36f46ff8fb2 0x1b9e3e386e68dbf) (w 0x1242399c7c70e79 0x1ec439c44918f8e 0x1cf63d8873e8e73 0x96a004c7b10011)))) (q (q (q (w 0x1ec4382425b8f62 0x1b4e3c086d28e0b 0x1dda39fc7810e81 0x1e043bf47418f02) (w 0x1a6e3c0869a8eaf 0x1b8a38fc7810e3d 0x1c9437546e38e4a 0x1ac639286b08dd7)) (q (w 0x72391c7250e45 0x105400e472591ee 0xdc61b8801c882b 0x721b6c36d0039) (w 0xdbc00e436386c6 0xdce1b9801c86df 0x72207c40f0039 0x22b400e44198832))) (q (q (w 0x1d6e476801c8eb3 0x723aec8dd0039 0x23fc00e477791c2 0x1e06472801c8eff) (w 0x723c7c8f10039 0x23a400e4793903e 0x1ec6462801c8f2b 0x723ddc7fb0039)) (q (w 0x6c20d401d9082 0x1f0e441841a8037 0x106a008c0110835 0x227c3e14017802e) (w 0x1c9644f87248837 0x1d2a2b2c1d50ac9 0x22041b1474b83a6 0xdce0ea837286c7))))) (q (q (q (q (w 0x15823a8c1cd0ea1 0x21e43ac4561839a 0x1d6e44b875a8eb3 0x1dda3aec8870eb9) (w 0x229c3bf47779116 0x1e0644787808eff 0x1e4a3c7c89b0f1d 0x224c3ca4793902e)) (q (w 0x1ec643e87b08f2b 0x723ddc7f30f75 0x2c058401d9072 0x1f0e0ef8ad88163) (w 0xd5a3e2ca2306c1 0xb9a3e3c9871396 0xdc23ebc1df13f2 0x12ec26084970722))) (q (q (w 0xcd442a47d98a26 0xb441678a7c8fb7 0x299401882028fe7 0x257c3eb47fb85fe) (w 0x6c47d47d79406 0x207e4a88011002e 0xc22420c13b0611 0xa2433d488395e2)) (q (w 0x10dc316889f8bd2 0x260c25d84c1115b 0x9fc10348c58a26 0x87c2db8a39049e) (w 0x23864f982e891bb 0xd6a472c2cd0c86 0x23b632288e99442 0x1d62478c3350f89)))) (q (q (q (w 0x23b247bc1010222 0xea446848ff866a 0x17bc46849f9918e 0x28e61618a249443) (w 0x19da56cc1f305fd 0x125c1b6489f913e 0x12e421b889e979b 0x1f1e19a87c6979f)) (q (w 0xd6a5e8c7cd0c25 0x2f563f68bd3866a 0x1a0a5ebca6d0461 0x18ac32d85ab0bda) (w 0xefc57c890e97b3 0xe417d4af98746 0x123c2468a7a97b7 0x2f7e07484ae97bb))) (q (q (w 0x26ca5f0c46d07cd 0x12ba5f1c4f701d2 0x2f960ab8a9d953a 0x2c2a57fcaff07cd) (w 0x2a525f3c5d908d6 0x2fae0ab8be98d92 0x186c18181d70ae9 0x2fb625784a701ae)) (q (w 0x2fb25f7c2870bd1 0x2f725f6c9b112be 0x10ec5f74bf180c6 0x18a433c867b05f6) (w 0x28d41744bf38c46 0x29f25faca031362 0x2b5a53ec20d0426 0x8442c94bf7824a))))))) (q (q (q (q (q (q (w 0x2b0a5fcc55f0bde 0x19243ea8bfb8e62 0x102a5ffc91f17fb 0x102a600c46308d6) (w 0x300430985330bb2 0x18bc33e4c038a52 0x301e2ec8608980b 0x2eba604c0e502ad)) (q (w 0xcb452b4c0b8422 0x171c2e4860a981b 0x7240e38230981f 0x304e36787be9823) (w 0x55c254806917e1 0x29ea5f8c4f701d2 0x177a53dc1e10bb2 0x1a7a3d6c71f0f5a))) (q (q (w 0x55407680dd025e 0x3740a84c1582ae 0x18c34f4c17824a 0x305c60a8c1980d2) (w 0x13d4299840a982b 0x305e60a8c010a92 0x102a60dcb110cf9 0x184c30885d90be6)) (q (w 0x305c600878b0682 0x4941844c1d982a 0x82c381869f05a6 0x8d40f081db041e) (w 0xb541844c1f846e 0x307a611c1251843 0x1f4260ccc231832 0x22846088649157e)))) (q (q (q (w 0x303c3e68648983f 0x13c425347cd929e 0x309e2778a1c984b 0x542614c5490c26) (w 0xc22091c0dd0246 0x25a42548c2b8c3e 0x54436386c51362 0x2d642ba4c2d8256)) (q (w 0xd941b588eb0956 0x14a46004b5986d2 0x53418e8b59182a 0xd043458c29044e) (w 0x1b3c4d8895f1372 0x1f543e587d30fa2 0x15143248c1f0f9a 0x1b2460e47cd97fe))) (q (q (w 0xd7c5acc5290e56 0x250c47c894f1142 0x307629b8872982b 0x1c8619c825b0e41) (w 0x30525f3c4f517cd 0x300a3e6cbff0f9a 0xf41cf4bff9832 0x305608c84ba9807)) (q (w 0x2a243ea4c1f8a42 0x30be10885949853 0x30c6083811b06c5 0x113c26d8c190815) (w 0x152430986110856 0xfea619cc0f1822 0x1bdc60c4c35877a 0xefc2664c1995e2))))) (q (q (q (q (w 0x2fe44a58c378c7a 0x243c4508c190f56 0x253c2948c0108da 0x133261cc49311f2) (w 0x30643a78af995f2 0x253c45085290816 0x184c2ec849311f2 0x252c31e85f31286)) (q (w 0x2be260cc6110bde 0x29545fc894b0c7a 0x30643d987b7145a 0x2be624989431872) (w 0x12ea60cc51d1389 0x2be44964c3b8236 0x1a6a3e6c7cd144a 0x17bc2c84af981b2))) (q (q (w 0x252c61fc55f187b 0x1522620c3a3077e 0x13dc5f8846388c6 0x15b43094be797ce) (w 0x11b41f38bf1846e 0x2ed43ea4c4380ea 0x311e19687c4988b 0x30e46194c498f9a)) (q (w 0x22845f3891f11f2 0x26e44a188f9129e 0x26c43648a850682 0x1cac396872f12d2) (w 0x214c1b087270e52 0xcb41a28c49125a 0xdf41f347cd8f9a 0x175c3044be780ea)))) (q (q (q (w 0x30e623585489867 0x4a6031812902a9 0x31262e385c90c11 0x71c0e685711129) (w 0x2fde0978bf69897 0x1f32626c12b0611 0x35c25d47cd857e 0x31461698752989f)) (q (w 0x3052629c31d0605 0x2ff44ab4c158926 0xa4c34147cd8f9a 0xda41b284a698ab) (w 0x17342e4868298af 0xa3c5838c5498b3 0xd9c1b28ae898b7 0x317e2e5857098bb))) (q (q (w 0x7442e882a31505 0x318e30e859498c3 0x1652632c28f0619 0xa3c5d7404b8096) (w 0x3b40ab4c678526 0x1e6c3e84c6980d2 0x12bc1c18bdc98d7 0x1642636cc570952)) (q (w 0x31c62258c6f889e 0x1f52025c0490095 0x191c0aa8c738d9e 0x31de2af856e98eb) (w 0x31e6180862f0cf5 0x192263dc42b0add 0xefc2d04c7398e6 0x31fe196835a98fb)))))) (q (q (q (q (q (w 0x317a640c5d70ced 0xf41b64c5f8b8e 0xa4614881b89907 0x8da59dc0631675) (w 0x270a642c1e100d2 0x1b340a84c878926 0x1b2c55f82349913 0x55c59782369917)) (q (w 0x32363a687d2965f 0x133a641c1cf1905 0x108c3cc4c8f8242 0xe8c2674c91883e) (w 0x171c2e5856e9927 0x325e32f8682992b 0x1f4264cc12b0615 0xdba64dc6470f4e))) (q (q (w 0x256c0aa4c9d8036 0x4400b8780993f 0xd6a650c92b0036 0x12342534ca38e62) (w 0x1b24395835a994b 0x676212819c994f 0x19f2212c6fd02ad 0x1e8411a4ca98cc6)) (q (w 0x1b2c59383e69957 0x32be1c083e2995b 0x157c605844d0b29 0x124c61b4cb18422) (w 0x32d60908c929967 0xe7a65bc3bf0801 0x32e625d84bd086a 0x51465dc00d020e)))) (q (q (q (w 0x124c26884cd00b6 0x14dc43a4cbd8c76 0x133402d8144997f 0x31a456b4cc189a2) (w 0xf8a094c1290246 0x76c2bb4cc386ea 0x331e008839e998b 0x1eaa65ec14d1979)) (q (w 0x14a438f4cc995e2 0x14a45844ccb8a66 0x14dc4314ccd8a66 0x33464d884aa999f) (w 0x1bb2612c48d1849 0x2c9c57449d593aa 0x325266ac76319a7 0x32ac2ca4cd792be))) (q (q (w 0x2a5a66cc55f0422 0x32f44804cdb8412 0x2d6456f4cdd80ea 0x236c4858885044e) (w 0x1d44838cdd057e 0xd7c095898095bf 0x2b7c15f88631303 0x29541a08c4296b3)) (q (w 0xd7c395872d150a 0x337615f89171887 0x2b02621c2bf1885 0x26e40ab83e7094a) (w 0x1cac39786c914aa 0xafc66e835f08da 0x2d6456f87cd197a 0x3a46164adf8f9a))))) (q (q (q (q (w 0x74c0e782fa96b3 0x337639d83b6997b 0x337e26b86310b4d 0x15ba670c1191069) (w 0xf0464e4ce392be 0x124c2664c9d8772 0x305c1df886519cb 0x26e45fc852910da)) (q (w 0x1cac3978a2d0d92 0x18ec15f835f0e4e 0x215c437885f10d6 0x1f363e68adf0a6e) (w 0x2b7e39389690611 0x264260bc10706dd 0x8444de4ce78926 0x33ae1df84ce99d3))) (q (q (w 0xffa676c0810801 0x106a500ca010742 0xdcc1b781d3156e 0x168415189a499df) (w 0x174c2b24cf18b4e 0x100401983f88acb 0x33d61d083f899e7 0x2a5a67bc1070979)) (q (w 0x2f6c17e4cf98422 0x33ee0748aec97b7 0xdc267ec04f07f5 0xd045ff4cff8936) (w 0x1cac3968969150a 0x223415f835f0e4e 0x1f34492892911c6 0x340622985fe97ff)))) (q (q (q (w 0xf72681c743076d 0xd7a22fc45f0896 0x1e342a44d05855e 0x319e633835e8f1b) (w 0x237a637c3a718dd 0x1b9c10c4d0798ae 0x10dc1cf4d09960a 0xf7403283b69a17)) (q (w 0x1341d94d0d87ce 0x1e743b284a69a1f 0x344e10a83069a23 0x2fdc68ac2170615) (w 0x345e3808b050d36 0x112622484450b21 0x218a68cc3a307b9 0xf7446d4d1b86fa))) (q (q (w 0x7a268ec36706ca 0x289c62b4d1f84f6 0xe1c07684ae98af 0x166c22a83ce9a43) (w 0x348e4dc87d28b37 0xbf2692c38f0405 0x11d42ac4d278216 0x34ae3a987e09a53)) (q (w 0xd52696c6850ca9 0x5ca1a9c35304ce 0x13021aac091021e 0x15e444f4d2f8a26) (w 0x34ce1a086089a63 0x2eb269ac3410c21 0xdf41f14bad8752 0x1f7e02887de9a6f))))))))) (q (q (q (q (q (q (q (q (w 0x5ca69cc5d70add 0x34f60848d3b8112 0x134269fc08506e1 0x350e31d8d418936) (w 0x1ee630887b90a91 0x351601e857d0405 0x351e0b6804f02e5 0xe22692c3911a49)) (q (w 0x80a6a4c68f0e6a 0x194a6a5c2ff14ca 0x28c2d14d4d8c72 0x1f243204d4f8b42) (w 0x16b42b185809aa3 0x355624984d29aa7 0x1d62692cd250981 0x2f7a6abc11b020e))) (q (q (w 0x158c6a74bdf86fa 0x16426acc6390b5a 0x26ac2ca4d5b9356 0x35764ec86089357) (w 0x35126afc4930971 0xdf45094d6194ca 0xe3c25c4d638abe 0x359e0388bac9acb)) (q (w 0x2d026b4c0711731 0x18425a0c965145a 0x144c33f4d6b88ba 0x2dce5b984aa9adb) (w 0x12ba554caa90955 0x157c2b84d6f86fa 0x11d467e84d49ae3 0x141425b8511002e)))) (q (q (q (w 0x137c2544cfd8782 0x72c1834d7389b6 0x4cc2644d758392 0x1c04369817c9aef) (w 0xd7c05a82b90372 0x21fc0df81550ff2 0x2e3c32240b5907e 0xd9c15ccd7702fb)) (q (w 0x31ac3204b8f86d2 0xda40778a289af3 0x25a43e44d7b86ca 0xc246bfc6451afb) (w 0x18da6c1c2cd1b03 0x8b41af4d858ac6 0x2bc43a6830d07c6 0x2a943cf879d0e62))) (q (q (w 0x22ac1e78d8511d6 0x23e431d8315099a 0xdac1b283671b06 0x1e9c6174d8791b6) (w 0xc2418a87191156 0x4841b58367028a 0x362e16682e89b13 0x23bc26880cd1b11)) (q (w 0x13a431d84cd077e 0x5142684d89859a 0x363e31d84e91b1b 0x18ec26881211b0d) (w 0x13ac20b8d8f1b12 0x33416f874b09d2 0x361e31d84e909a2 0x13a46c4c0cd09a1))))) (q (q (q (q (w 0xec25d4d918c76 0x36446c74d938972 0x361e6c388c30626 0x542669ccd30d95) (w 0x34b447e4a9d953a 0x36464d884a69b1f 0x217c6c7853711cd 0x29aa6c3cd870c76)) (q (w 0x1b3c0a84a6b811e 0xbf416c8c829b1f 0x1d44554d958606 0x12ba6cbc31102aa) (w 0xd8a6ccc0e909ee 0xd9c5804d9b8196 0x4ec42f4b0186ca 0x36761b483670992))) (q (q (w 0x155a6cfc68511f9 0xaf43e34da182ca 0xda41b38d769b47 0x369e29f885e9b4b) (w 0x361e6c38da991c6 0x366a6d5ca0905d1 0x1f046a84d9b8222 0x32c01d811c9b5b)) (q (w 0x139c27484bb0972 0x36c65c788e29b5f 0x36ce08b83910981 0x35ec62682d30e41) (w 0x2840db81bb103a 0xac4161832d0ff2 0xd8c1af835b04e6 0x35c41f818110be)))) (q (q (q (w 0x26c468384ab09ee 0x1f543e5873115e2 0x21fc1b488df0c8a 0x36d6273836511e6) (w 0x366c1b181171b5d 0x36d425d80cb1862 0x20fa6d7c4e709d2 0x1cc45e94db5866a)) (q (w 0x190c635856e9b6f 0x20726dcc36b06ca 0x6e4180812b021e 0xcd40fb80af1186) (w 0x20fc42f83630d66 0xca40c181850df2 0x23cc43f8407063e 0xc020c2c175000a))) (q (q (w 0x230c06580d103ea 0xc7e0c88335030e 0x3472203cc7f0cf9 0x20fa359c45d0902) (w 0x1acc2aa81bf063e 0xb0c45581850ff2 0xd6c13982bf0562 0x36e44758c7f144a)) (q (w 0x1b643a684070bae 0x19143ea87d30e62 0x36bc47384e709d6 0x366c25d418591fa) (w 0x361c0c288f8863f 0x1f244b28d9c830b 0x13ae47184078c8a 0x361e18781f50605)))))) (q (q (q (q (q (w 0x239c6cdc53710bd 0xda41918c509b5f 0x124c18f432386d6 0x1f245168c3c863f) (w 0x314631e88ef0c8a 0x6ba6ddc36b06ce 0x62400880a98152 0xf8a6dec8f506c6)) (q (w 0x36f4066816b00c2 0xd941b384cd14b2 0x19143e9874d11b6 0x36240c44dbf9b76) (w 0x36266dd8dbf037a 0x1fe26dfc1bd0311 0x6bc0508dc19472 0x32343224dc38312))) (q (q (w 0xdc46df8dc2991b 0x36264408d890936 0x36246e1c0d71451 0xc7c46f836506d2) (w 0x362623a8554863f 0xd8c0c481091b79 0xaf45124dbd9b12 0x25c45587f91b8b)) (q (w 0x32c066816b0136 0x370218fc31f1b7a 0xc7e18f8dbd8382 0x371e1b483670991) (w 0x238a6e4c19706b5 0x6146d7831f1b3a 0x315c46f417d82fa 0x6c0088362863f)))) (q (q (q (w 0x19146c887ca9b3b 0x315e2778c569b23 0x144c47e4dcb91be 0x36bc0be8c5711be) (w 0x315e07a82e882fb 0x31ae3238c6b0ae9 0x2a926e6c63d09a5 0x7fa6e7c36b06ca)) (q (w 0x26c0b74dd1850e 0x270e31e89c29ba7 0x30be1b58367185d 0x12f26eac57f097d) (w 0xefc1ff4dd7871e 0x376e290867c9bb3 0x33d215cc2b911c5 0x45c1b14cf599e6))) (q (q (w 0x313442f4ddd8196 0x37863ea8af11bbf 0x31aa6f1c95f0ae9 0x7d4475836b06ca) (w 0xbf4180831d03ae 0x32c31f834518d7 0xc9c6354de581a2 0x344065863f0316)) (q (w 0x23f40be81851bca 0xb346f0864481a3 0x5f440e80d11186 0x62e2498db081a3) (w 0x31ae1b185131b26 0xbf418081f30639 0x36c416b818e9b63 0x35c074883f068a))))) (q (q (q (q (w 0x230c3e589b10956 0xd941b48d7b0c8a 0x31ac40e88df0c7e 0x23f40be881d030a) (w 0x1c82635c0d106c6 0x316c6f0c32304e6 0x36645128de586b6 0x1cc457889b1131a)) (q (w 0x19143ea87cb0f92 0xd94479887f1af6 0x30c46d84de7903a 0xcd407388e09b63) (w 0x36c446182cd0c8a 0x6440c68329064e 0x237c40e863f030a 0xd8c63588e71bce))) (q (q (w 0x12ea068c17d01a2 0x3774290818b8316 0x379c46f80d1107e 0x207447e8c6b11ce) (w 0x164410c40d182fa 0x3bc57d8be50456 0x1be435f86e5027e 0x316c29b868104b6)) (q (w 0x2a8c184865f0666 0x26343e0835b06be 0x1cc45788711145a 0x14bc25387670ebe) (w 0x23cc43f836906ce 0xdac1b28007000a 0xc544f6417d859a 0x96e1898bda831b)))) (q (q (q (w 0xdac1b4865b0f81 0x93432782488653 0x82411582a71156 0xca433d8aa306be) (w 0x55c4b18061065a 0x1cc457886cf0e22 0x283c3b3875f03ae 0xd941b480ef0956)) (q (w 0x198c0c748e1859a 0x25ec342851b0cf6 0x6146cd88e70312 0x28ea0c2c0d111f2) (w 0x11e42ac4bdb8d0a 0x36c631384bc98d7 0x13426eec63b09a1 0x379e31d80cd01a6))) (q (q (w 0x36a26f4c31305f9 0x1c1c1744de79bce 0x14744fb4deb8f82 0x37be1668c4c9bdb) (w 0x2ae26f8cad111d5 0x26c46cc4df38b66 0x298c41f4df58e52 0x1c444b188c3068a)) (q (w 0xcb41b38da50ee2 0x23e46f381849bef 0x10d425e40d181a2 0x1e6c2ba41858976) (w 0x1e1c5604de78e1a 0x2b7c1ad4df99362 0x37f615e835e9bf7 0x23f26ffc2111545))))))) (q (q (q (q (q (q (w 0x2d242c840d181a2 0xdac1b385ef12f2 0x3806398879e9693 0x4cc2f78d5b1b8d) (w 0x278c31c88e311de 0x356e1b583670caa 0x22aa6e3c5ad1571 0x14544fb4e039586)) (q (w 0x3bc07388df107e 0x1d46554e0581ae 0x133402d84d09c0f 0x382e21b85e89c13) (w 0x373c06b83011185 0x1d1c367895f02a6 0x207403a83e30e9e 0xd941b381210286))) (q (q (w 0x63c13082029c1b 0x382426786351c1a 0x23ac455800b0026 0xf2c31d801312f6) (w 0x16d42d988db01a2 0x13a4704497b8b5a 0x25ee31d80d112f6 0x622706c3c7099d)) (q (w 0x3472707c0130a36 0x1264707855308ba 0x2c0447386851c12 0x2fee5fd87aa9c23) (w 0x38564558e13985e 0x30fc3d4874d1c21 0x16ec2df88eb11b6 0x23f44bd88ef1c2a)))) (q (q (q (w 0x25ee31d80d106ce 0x36be5e386851b5d 0x207447084ef02f9 0x239c31d8657062a) (w 0x38220becbc70d0a 0x23f2470c63b0926 0x133a4bdc97b1b5e 0x38462d38daf80b2)) (q (w 0x161270bc63b0796 0x134a70cca9b073a 0x25843044e1b80b2 0x17940ff4e1d8ade) (w 0x387e68084008bcb 0x1d41f189671aed 0x38862d9865092cf 0x189c33d82f50f9d))) (q (q (w 0x144c32886590c46 0x189c2bc86509c47 0x552712c9831a5e 0x146c47e4e2780e2) (w 0x38ae57883069c53 0x25ec6d44e2d8f56 0x2c066468b0092f7 0xb34646c33505d1)) (q (w 0xd6c6328de09c5f 0x1cc4479887f06be 0x124c60c4de195e2 0x360630c8d809c63) (w 0x124c719c10d13f9 0xda41668dac9c6b 0x139c25d4dad86d6 0x9041804e3789d2))))) (q (q (q (q (w 0xf0c1ff424185fa 0x62600981889c73 0x18643d58af11899 0x23bc2f78b490b22) (w 0xd9c42f8e090c7a 0x20740c484e906d6 0x21fc6f2835e8313 0x1cc4578898d11e6)) (q (w 0x19143ea87cb0f92 0x38226f2cd7b1693 0x379446f849318a2 0x644471836b06ce) (w 0x188c3168e0898a3 0x38ee0d1867a9bcb 0x238c0c48c511039 0x3444bd88f91b4e))) (q (q (w 0x2e865d0867e8313 0xb0c2c889db0c21 0x117423f87f90bde 0x36fc70780170aaa) (w 0x4c1b588f506ce 0x133c1e588ef078e 0xcd447243c78286 0x13a46dd8e0898a3)) (q (w 0x369c4718189078e 0x239c4bd88f901a2 0x35fc4c340d19b36 0xf1e28a84ba8313) (w 0x1552068c0d111f9 0x1454683497b88f6 0xe3c2604d9b89de 0x2d26dfc1131b77)))) (q (q (q (w 0x4ac1ad8d050646 0x20fc0df885f0ff2 0x1b644d884ab01d2 0x1f543e587310d9e) (w 0xd9400388f306d2 0x4ac6c740078812 0x2d6323885f0faa 0x23bc4558c9b185d)) (q (w 0xb6424d80d48647 0x12ea06ac14101fe 0x5c6ce4409892e 0x50c7064d0591ea) (w 0x36760a189c69b1f 0xc8e2d785bd0645 0x17aa706cd9d09d5 0xc8c2c44e0f8516))) (q (q (w 0xc8c2014e0f9c1e 0x13b271fc4751c7b 0x1614707862b0a0e 0xd8c08781fd007e) (w 0x341406880d50932 0x36a41918e0d1c7e 0x383c23d8e3c9c1f 0x38f615f87c49c1f)) (q (w 0x3561b180d509d5 0x38340688e0f0726 0x38fe24b8dd69c1f 0x3834707809101a9) (w 0xcb40d840d581a2 0x12ac074883f06b6 0x1f2c00387311362 0xd941b486450faa)))))) (q (q (q (q (q (w 0x372e2508dcb01a2 0x2072706c5630b09 0xda46e180d51b96 0x33f425c4dcb86ca) (w 0x2cc44714cfd8926 0xd9c06b8c3119fa 0x29fa67ec36911ea 0x34bc28886310646)) (q (w 0xe3c67e84c11bae 0x35440e8dcb11be 0x124c6d440d591ea 0x23d43e788fc91eb) (w 0x32cc61f88ee91eb 0x238c3e48a2d19fb 0x44c40e8b8f0c86 0x354475836711ea))) (q (q (w 0xd941b48a2891eb 0x35c47a88df1b53 0x5cc1878e029b97 0xb6462383009c07) (w 0x22ac3fc83630582 0x26c04b80850122 0x257c2ba81d71c06 0x190c3ea87cb0e62)) (q (w 0x23ac6de836b06ca 0x6c206acdcb01aa 0x1c41f851b068a 0x191c07488fd000f) (w 0x372c06a881d1b52 0x35606888f511be 0x36a432380e9000d 0x124c15c400781a2)))) (q (q (q (w 0xd9c00388df0f9e 0x1552003c8fd06d2 0x11c43fc82b98382 0x341c68e84ef08ba) (w 0x1f2c3e989b10e9a 0x207406a88db0c82 0x124c2754007800e 0x1e00388fd0f9e)) (q (w 0x35c08980b51039 0x2d451488de816b 0xd941b4800701ae 0xd941b48dc2800f) (w 0x36ac25540b591be 0xd8e53487f881ab 0xcb41b186b30aa9 0x20fc0de83638362))) (q (q (w 0x341c25584ef01ea 0x207439889b10e9a 0x35ec3ea87cb0fa6 0x3441b283690c8a) (w 0x1c05a88df1186 0x3440868362816b 0x1d343ea87310a2a 0x2d605a86450fa6)) (q (w 0xb3405a8ddf1039 0x230c32287d515e2 0x6fc6e040b5800e 0x2f4c41f40b5816a) (w 0x19143ea8731016a 0x19f2003c0071186 0x23943e4832d0652 0x19da05ac2cd0c86))))) (q (q (q (q (w 0x10b421884b90c5a 0x341424a8a308653 0x2441fd43638652 0x367c28b85528d67) (w 0x23d647e800711f2 0x21fc15d82bf1a11 0x12ba002c00511e6 0x4846cb487f86ca)) (q (w 0x1d9c36783c5099e 0x3a46d288e310fe 0x141c2898d0511be 0x25942a984ef11fa) (w 0x30bc47785b311b6 0x21fe189881d145a 0x154c43f8e29107d 0x23ce0de831690ff))) (q (q (w 0x36d44798d9b0ab5 0x1e74388876505ce 0xb3455281df0f3e 0x16b4475887f1186) (w 0xd941138c2f11de 0x23d400388f906d6 0x30fc475487f945a 0x22ac2da85bb11de)) (q (w 0x23e41b3865510fe 0x23ba43fca2d000e 0xd9c43f8639187a 0x28b400388f906d6) (w 0x23ce099898490ff 0xc54188881d1186 0x17bc2cc82111156 0x18ec31c88e311de)))) (q (q (q (w 0x1964328836b06ce 0x23e44b48a2d10fe 0x2ae447c4599800e 0xd9c2c8487f800e) (w 0x23d643f88ef06d6 0xc5440e81330611 0x1eac5788e151453 0x238c32c82cd11ea)) (q (w 0x1c47c86510c76 0x23d643f88ef0bde 0x30f646183111c29 0x1c47c865911ea) (w 0x36d243fc87f11de 0x154c47e82e90a36 0x28a440e88e31c0a 0x23e42cc8707062a))) (q (q (w 0x16443d58af1000e 0xb341b583670bde 0x1c47c8c3d1c2a 0xb0c238861091eb) (w 0x15640e087f91453 0x267c46d8d5b103a 0x17bc47a8e131156 0x16643d9800711f2)) (q (w 0xc4c62e881c91eb 0x22ac55288c30caa 0x16b42da88db11d6 0x23d447786390b66) (w 0x16643a2879710fe 0x1c47c836b06ca 0x21fe14485ea8b33 0x1c47c8d9f0b31)))))))) (q (q (q (q (q (q (q (w 0x23bc5a58df08b33 0x28b411a8c2f0412 0x1d1c3a286f71362 0xb0403983e10e9e) (w 0x11e422888db0ff2 0x141c46f8d0508ea 0xda41b384ef0a26 0x227a47ac45d06ca)) (q (w 0x23bc5a585ab0c56 0x28b411a8c2f0412 0xf843a787450dee 0x236c3fc82c100e6) (w 0x11d423c845308a2 0x11741b283671a0a 0x7042424aa58d0a 0x37dc2dc881d187b))) (q (q (w 0x237c14488e30bd2 0xd8c33d86770932 0x2a9420b866109da 0x34432888f50aae) (w 0x23e447e86850b32 0x276c3064363800e 0x1fe416085ef185e 0x13b42eb8d0508f2)) (q (w 0x1a1422e80d10cee 0x32aa306c00711f2 0x1fe41608c2f00e6 0x341423a847911b6) (w 0x23bc108860d0a0e 0xd8c31186270c72 0x166400388f911fa 0x23f4283889e86c7)))) (q (q (q (w 0x183433088fc8c1b 0x1c47c86510b76 0x195a306c3631156 0x367c30648f58b6a) (w 0x30fa306c00711f2 0x1c41f08745145a 0xd941b38315103a 0x16d447785bb11d6)) (q (w 0x367c3288655154b 0x11d423c88db0ff2 0x1c47c860d1a0a 0xd8c455859908ba) (w 0x1ea43a68d1c86c7 0xd9c1e9860d8b22 0x18e447785ef06d6 0x13b428388fc985f))) (q (q (w 0x30bc46d84751a0a 0x188c2cc845d01a2 0x1c47c83630c4e 0xf8452a872a86c7) (w 0x22ac15f807306c2 0xcb46968651154a 0xd9c33b867f0c46 0x1c47c88fd06ca)) (q (w 0x236c218842f08ba 0xd8c23f87f908f6 0x1c47c8d9f0b32 0xd8e18a89e2800f) (w 0x33c22ccc2bf0c21 0x1f342b18b4b1b5e 0x1c47383111156 0x16cc47183bf0c76))))) (q (q (q (q (w 0x5f465988de8f9b 0x5343e688c3062e 0x238c31d8b610b66 0x270a3e6c8fd1b4e) (w 0x384467847f98936 0x2a962d983bf0c76 0x2a94617c6310999 0xefc3e6881d031a)) (q (w 0x1f366d388e30c76 0x230c0be8ce511bd 0x16fc31d86570622 0x1f344778e131156) (w 0x311e6d388e311fa 0x3414330850b09d9 0x38c42498c470772 0xc44461817d11be))) (q (q (w 0x384c45585bf0cae 0x18ec06887cd11de 0x5f647e8da711c6 0xdac1b385ef0c19) (w 0xac400283068c1b 0x1a0c64b86110c32 0x1f3618889f0800b 0xdac1b286050add)) (q (w 0x17b46ac88eb1512 0x26343a687bd000a 0x257c3a78af10e8a 0x18344778d1d0e8e) (w 0x1c47388db08da 0x484184400582fa 0x2a2611f83fe82fb 0x1f32623c5631549)))) (q (q (q (w 0x26c3fd47cd8b7e 0x191419688e898bb 0x55c52e854891d3 0x297625c80d709de) (w 0x366442f812b1bc1 0x1f541b288df1af6 0x239c32287cb1362 0x217e00288f9000e)) (q (w 0xe3c2498a5d0979 0x1f4c36789b910be 0x191419188e30faa 0x239c58088db171e) (w 0x217e00288f9000e 0x30c41e08c8f02a1 0x12ac05a88df1186 0x2c0446d836901ae))) (q (q (w 0x2e3c4718db90bae 0x26c43ea86cf11fa 0x1c47386450f96 0x23e442f88eb06ca) (w 0x62c47c40b5800a 0x306a0c5c0b5000a 0x3664461883f068a 0x2d40c588df1af6)) (q (w 0x26c447e8db90bae 0x1f2c4af857503ae 0xdac00388e70c8a 0x23e442f88eb06ca) (w 0x33f468340b5800a 0x26c451680b509de 0x191447187cb0f92 0x236c42f88eb171e)))))) (q (q (q (q (q (w 0x1c47383671602 0x133205ac00511f2 0x28b461f88ef0c7a 0xee41b386450f92) (w 0x1c4738b0111b6 0xffa0c5c00511f2 0x40420a80850646 0x23ac1c78dd70222)) (q (w 0x2c0446d83b90316 0x23e400388e71102 0x124c05a881d000a 0xc8e1c783f88317) (w 0x1474285818b1a09 0x62e00288f909d6 0x23f2275c143099d 0x364446f418b8316))) (q (q (w 0xd941b484ef0316 0x93a0c5c00511f2 0xb941ad485f843e 0x20fc71a88df0956) (w 0x26c44af85751b6e 0x190c3ea87cb0e62 0x20741b5836506d2 0x369c47188fd016a)) (q (w 0x2d2252ec00511f2 0x1447c8a5d0322 0x128427b831e9693 0x1447c800711ce) (w 0x2e3e08989f6863f 0x341c0028a2711f1 0x237c5a4883f09ee 0x23ac52e88c3171e)))) (q (q (q (w 0x2d440e800711ce 0x23ae6d388e30316 0x23e2513c38f1abd 0x19ea52ec00511d2) (w 0x36b432d8a5d0d16 0x23f400288f9000e 0x6ec6e04a5d8316 0x20fc1a2810b0362)) (q (w 0x34452e88c3063e 0x2d440e8a2711be 0x1c4738b0111b6 0x23ac47e800511f2) (w 0x160c58da711c6 0x1602003c49909a1 0x2d631885851ba2 0x5c2068c1011c7d))) (q (q (w 0xafc5da418b810a 0x70406b8168863f 0x15bc2778c80903b 0x237e28984b8907f) (w 0x5ba475c11305fd 0x311252ec0330076 0xbfa580c6490586 0x5ba5a4c1f501fe)) (q (w 0xa140ff4bb598ba 0x30c61a283009837 0x25da622c08d07f5 0x6c3bb4c5d81de) (w 0x320648e80170022 0x32ae07f810f0eed 0x133c26883cb19fd 0xa7c2ff4cfd8c7a))))) (q (q (q (q (w 0x7d416b82fa99ff 0x10ac26d840a9a0b 0x321e31e8c869a0f 0xa0c684c03d03fd) (w 0x32a268ec5830b02 0x1a7a654c26f067e 0x1e4a6adc0e301ee 0x20bc00880170036)) (q (w 0x125c08386a09af7 0x141c24c8a308d43 0x11d423d80169b23 0x18b45bb867c9b2f) (w 0x2bc43b34b778c62 0x1fce3f982e89b37 0x13224e2c5111389 0x2bc44b2830b009a))) (q (q (w 0x367e09e87d50f92 0x1bb44b48a5310ad 0x20540e482bf1822 0x72c0e48e2a9b4b) (w 0x36a63608bca9b4f 0x229434285371121 0xd7c5368c109b57 0x36be43b8dad857e)) (q (w 0x5426d5cdab10ad 0x122c3b44c7398e6 0x304615f8c108ed3 0x1652653cca702a1) (w 0x36d60e681c90752 0x31ca6dbc5ef0b25 0xdf42ba4db98242 0x37060e681c71b7b)))) (q (q (q (w 0x55a6e1cc1110ed 0x35fc1834dcb80de 0x377e0e581c91ba3 0x22846f0c68513c5) (w 0x377c4504df19bbe 0x37c4701c3131bef 0x38166e888a09be3 0x164a707c513171d)) (q (w 0xc1c2f787190f4e 0x7340e48db69c23 0x34b431c88991c5a 0xbfa6dbc1cb0392) (w 0x4ec42b4e138c6a 0x191c6be830a90af 0x215e0e581c910ae 0x36dc4508df1111a))) (q (q (w 0x215c4504db79c06 0x7243428e0490af 0x27541194df18396 0x21dc0e381cb0392) (w 0x22846f886590622 0x298c41b49d59bbe 0x18ec1d18bdb111a 0x194420088890c46)) (q (w 0x22143f884811c46 0x2754030807500de 0x205432c831110ee 0x377c4508df11b6e) (w 0x27566db8da48fe3 0x2d0a531c1330615 0x122c2ba888906ea 0x1ea44af8aab1aee))))))) (q (q (q (q (q (q (w 0x22345dd83a90f46 0x278c44288951132 0xc442df85bb0b6a 0x22843f889d510ee) (w 0x36dc40a8df11bbe 0x1fc60e681c70392 0xc724eac5bb0cb1 0x124c6eb4b43844e)) (q (w 0x36de3188a729b4b 0x192445083111b85 0x1c644b48abf0f92 0x31f62b18c7c9143) (w 0x72c0e488a1060d 0x72c0e48e109143 0x1c646ba4dc3839a 0x21dc2da89f09aeb))) (q (q (w 0x22142368611057e 0xd04297888d16c2 0x18e43f888911aea 0x72c0e489cc96c3) (w 0x17b46ac8c4b0c0a 0x1fc63f8889116c2 0x37dc3f88da70f3d 0x1fc64508dc31132)) (q (w 0x1a0a450c31313c5 0x10dc1ce4a7794ee 0x35d6189865496c3 0x298e0e581c914c5) (w 0xf323f8c7f11149 0x37026d3c5a308aa 0x26b45314a2f945e 0x1fc443d81c715f6)))) (q (q (q (w 0x298e1968a1c935b 0x370621f828b0bd1 0x21ec4b481c91545 0x13d461c4dc38fe2) (w 0x21dc34a8c109873 0x37dc0e483150d2b 0x1fc443d89ad102a 0x22145178db4935b)) (q (w 0x16ec2df8899112a 0x36b443b86590b6a 0x37dc6d58df7135a 0x26b628d867a90ef) (w 0xcb406b859d05d9 0x188c313867b0976 0x72434285130ca2 0x22243f8887b038e))) (q (q (w 0x12fa2cec8a510ee 0x20dc2908ddb0c5a 0x16742978890945f 0xc1c4e087148b3b) (w 0x21ec0e381cb0392 0xdd451748918fe2 0x35c073832d0bae 0xbac1738c4b0aea)) (q (w 0x1eac3d1871112be 0x221444a88991776 0x7242df85bb0b6a 0x21ec0e681c70396) (w 0x229443b88890fe2 0x36c432a49c18b3a 0x15d406b8dab06ea 0x1e8c388895f05d6))))) (q (q (q (q (w 0x20545dd83150f56 0x270444288951132 0x7242df85bb0b6a 0x21ec0e681c70396) (w 0x21dc444859d0fe2 0x26c0b541c79b5e 0x71e0e38856839b 0x12a22cec4210a01)) (q (w 0x35c44848579412 0xcd441b852113ee 0x72c0e488a5148a 0x71c44687f110f6) (w 0x2afc38682e68397 0x21de6e18706906f 0x2ce440a83630d29 0x22343f8887b0392))) (q (q (w 0x21dc0e58889038e 0x5043fc41c79b56 0x72e6bf8aa28393 0x1f3a34ac5171741) (w 0x71c6fb47f18926 0x15861b58560838f 0x37721b5c36b0ea1 0x44c65547518926)) (q (w 0x205631c8d4e8ff3 0x3612194c42f0651 0x171c68348778c72 0x22161878b4890f7) (w 0x1eb2444c00b11b9 0x188c5ec47ad8b8e 0x169431285a8911b 0x16a616c88848b4b)))) (q (q (q (w 0x2222442c4971975 0x10846484889810e 0xffc01d8a009123 0x22fc04c880c912b) (w 0x22fc04388fa9133 0x13c427a840a914b 0x71c0728af891bb 0x31e43168dd49383)) (q (w 0xd14290867b0cfe 0x382c25f4a2f8232 0x31e433f862d050e 0x148408c834513f6) (w 0x2d4453c882095f3 0x2ce66e081b694f3 0x2bc45514b498cfe 0x18142b84b518422))) (q (q (w 0x8c46058b510f3e 0xbaa5d0c55f0422 0x71c6a44bd983ce 0x12a450482ec9823) (w 0x19dc33c84ef065a 0x6d4006818e9897 0x27ea648cbc50406 0x19fa4fdc6610a1e)) (q (w 0x35844754cab886e 0x19543138629172a 0x35da65dc3130226 0xea40a9897d92fa) (w 0xbaa683c13300ea 0x16ec1254d499bce 0x262609989889a9f 0x164a6b0c321060d)))))) (q (q (q (q (q (w 0xa4e1498aa19542 0x35fe01e857d073d 0x157c6d5c3a90b21 0x36be09981529b5b) (w 0x1322693c30f1a4d 0x17642b74db18752 0x370630d83791b6b 0x12ec60bc11b182d)) (q (w 0x4dc16a830a9b87 0x1a3c35d80f89bbb 0x9c40f640f9838e 0x34ee0878d3a83db) (w 0x377e0a080ff02d9 0x4cc09b813d01f1 0x37c628d867c9bcf 0x37de14782970c21))) (q (q (w 0x1eb2701c95f0f85 0x3816304861104ea 0x2b7e1668adf06b1 0xc241838049027d) (w 0x16402e84ce9c23 0x13c02984ce9c2b 0x10a42ed89e09c47 0x38a60e385750ae2)) (q (w 0x38ae31e83bf1699 0x1a0a622c3911889 0x1d0c1da4e419b02 0x39161c284aa9c87) (w 0x71c29c853d13c1 0x11fc23c80109c8f 0x227c2f186769c93 0x393631884be9c97)))) (q (q (q (w 0x1f2a727c12d02a9 0x71c0bc4e518f32 0x29f60e38a7c82f3 0x1a3a53dc1c714f5) (w 0x71c004468f838e 0x1a4e0e386928013 0x1a7a5eec1c717b9 0x71c56b469f838e)) (q (w 0x1a6e0e3869a95af 0x1c0a380c1c70e01 0x71c5824703838e 0x1a660e38698960b) (w 0x31b237cc1c70df1 0x71c4f04c6d838e 0x1c860e3872093c3 0x2fda094c1c70251))) (q (q (w 0x71c68b4bf7838e 0x1fce0e387f29a2f 0x1d620e3c1c71ab5 0x16ec49e4d5b820a) (w 0x42447d4e538b6a 0x1ba410c4e5581fa 0x1c143ba4e578d36 0x31f22cec59d1cb3)) (q (w 0x1a6c3804c7d8b5e 0x39760778a4a9cb7 0x397e2df809b04a5 0x922730c0950491) (w 0x11bc4074e638412 0x328c3f44e659222 0x39a634786ae9ccf 0x2f640ef807b80f6))))) (q (q (q (q (w 0x1a6c3704e6b85d6 0x8bc0118e6d83d6 0x8be0778aaf1cd6 0x1e52735c46d0c21) (w 0x24dc00d8011002e 0x39c634f840a9cdf 0xbaa21ac4351955 0x18bc33b4cab83be)) (q (w 0x1e963d288209ce7 0x39d607780e71089 0x39de1458289036d 0x5aa579c1d115e5) (w 0x133a73cc1431c46 0x39b273dccfd079e 0x39f617382e9004e 0xea41d581c706d5))) (q (q (w 0x87c1e585a69cff 0x31c07c4e818c7a 0x14b42938b089d07 0x10ec21885549d0b) (w 0x315e19a8c569d0f 0x1302744c3771ce1 0xfea745c3910222 0x3a361c884c1005e)) (q (w 0x2b9a747c11b097d 0x175433c4ae78412 0x35c4eb4e918b9e 0x2a8c090822b02d2) (w 0x5a603082cd0612 0x2552749c1df046d 0x3240b94e959d22 0x2c6411a4e9782e2)))) (q (q (q (w 0x3a6e239878c9d33 0x3a5c0b881430e49 0x3a7631d8b548e4b 0x36aa74fc5b90cb1) (w 0x84411a4ea18c3a 0x3a961d18c3e9d47 0x1bb4753c9691bfd 0x8da754c2310ddb)) (q (w 0x20de0ef82cd106e 0x390a755c3a30b49 0x376c4284e438d3e 0x187c6bb4ead92aa) (w 0x160c4a04eaf8616 0x173c11b81d703be 0x34242c04eb18ba6 0x4844414d098b06))) (q (q (w 0xec065836e9d67 0x3ade1be8ae89d6b 0x39c274ac32d1d29 0x13ec5844eb9888e) (w 0x3aee56b80f909e6 0x2bc40998c2b1aed 0x30ae3e489650faa 0x237a75ecdf110a1)) (q (w 0x124c6c94ebf8926 0xcd47564ec18a26 0x3ab62e785d5065a 0x15c2761c2e5095d) (w 0x25e2762c27704fa 0xccc3814ec78c32 0x4ac4384ec9865e 0xbfc085834c9d97)))))))))) (q (q (q (q (q (w 0x77c754434d85f6 0x25c2004ea98422 0x84463183069d9b 0x1f2451687d515e2) (w 0xecc34f874298c7 0x77c4a04ecf889a 0x39a403c4ed185ce 0xec409e8b5c80f3)) (q (w 0x39a636f8b0496bb 0x36b2769c5130ab5 0x2b4276acb0f0c06 0x3b5e289891d0916) (w 0xbea76ccc630c85 0x1d411b4edb8c52 0x386e02e8e1a9dbb 0x2a3276fc05d079d))) (q (q (w 0x14dc4384a8d8266 0x2acc3d08bae9dc3 0x252440a89368f43 0x23541a48dff0a36) (w 0x98c18a8313117a 0x20562e9826d0ba2 0x14bc771cbc71255 0x3a44bb8ee29dcb)) (q (w 0x144c28d891d10a2 0x20544178ee5126e 0x1c9c39589690d92 0x19dc748832d06b6) (w 0x19644aa85d50b9e 0x3b8e08982fc902b 0x24da772c2bb13c1 0x2054773c6851dc2)))) (q (q (q (w 0x3b5c49b481592aa 0x36b43d189b10a5e 0x24aa76bc5ef09de 0x175433b8ed713c6) (w 0x25042da89490b9e 0x20542df890d0b76 0x3ba60778bf49daf 0x36aa76bced712a9)) (q (w 0x25440549db93b6 0x12f408685249dd7 0x3b9c76b4eed8972 0x2fe276bc955117a) (w 0x17644f04ee7945a 0x393a778c5db1ddf 0x19da37ec35f0dfa 0x393e2e785d50a36))) (q (q (w 0x3b8449b8d2d12a9 0x2fcc3988a929de7 0x2fe446a87ab12aa 0x18e432589491d52) (w 0x250476b82bf102a 0x2a4c7484ef59de6 0x165c3d589550e62 0x18ec49582110752)) (q (w 0x24342f78ef30c96 0x3bd42d685b91292 0x3b5e76b82bf102a 0x3b42779c1df05cd) (w 0x280c6ff89490b5a 0xd64393872912d2 0x3a5615f8e95059a 0x247439489b117bd))))) (w 0x13bc289885106c2 0x3a4433b8e4f065a 0x3b5c32785cf0baa 0xe4f902a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,135254628819094),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(37,1612345298024325127),(60,178283313818643190094904737796),(61,178283314408939000453610389508),(81,1121523314164293729),(84,544759511306622050728527675525),(88,38884340957047103400135936313234882695),(90,70126147096801536703266948),(104,1031441426146336915),(106,25692699239116721896177684),(124,163423802254450952530827460612),(145,1261054626988498963),(148,119996218156275477900419097),(163,14362542231),(164,3449191),(180,767615918434168576065600299017),(188,2150128559605231334346751075393563),(190,20804984882),(194,117112082899092),(196,66526292385823),(197,7416419867933875028103),(198,1121531560635736217),(206,85837127758382136922685460),(208,102265387180181),(215,66498963579883003948712076),(227,15089819494550180372486),(228,1040449724912705683),(229,8120606758),(230,7416352313939464470676),(244,10773132750418941878276),(245,10773348923201055662084),(246,10773348927599706152964),(255,810742502202318980),(256,1026924631305814181),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(268,10847144907794660253702),(273,138548129177641),(274,126455515504774),(279,28134854398303107606191469139650165886612687364102),(285,66497856775238581375606917),(288,8597029514596345782420),(301,9187325324955051303045),(308,3136216737648679976989),(328,10551758312384208519190),(329,13209264929288661360678),(330,170427658133519),(332,15680227885003563122702),(336,1153058409375146137),(348,1013430876397314193),(366,102266662445202),(399,29058629673),(401,8560320691627848442054),(402,15385134029617613914138),(404,1153060607123661005),(413,8633927506343123763357),(415,9335106447525364908189),(416,3481969),(421,138551150149788),(422,623978001639660807331530440857),(423,210563859578928),(425,191),(426,7416419879479216906373),(433,1153058408234295449),(437,224307217989731),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(452,11953940561512800755716),(461,1026937276964864197),(462,954875284611965060),(463,1026932878649892996),(464,1026937276964839556),(473,12027664488512367419398),(474,12027736546106405347334),(475,12027736550504854511622),(483,1013427028240867476),(486,963883583378350214),(487,1035941177416278150),(488,1035945575865442438),(492,13577299074346180280329),(495,117653515739159),(515,8120885315),(516,120960574455955),(517,15053020595190753755202),(519,923326993851793540),(522,932334193106534532),(524,986377388634980484),(525,119860593524899),(530,176473294143496),(538,1153060606586691772),(548,1612345298024800335),(559,1477234009393668164),(561,193520556802127),(577,32988906012708),(584,14647120165776485146642),(591,981902380739747986),(615,14430027926),(618,118211393167510),(629,118210788794503),(688,222108194734179),(690,15436906723),(716,202317522141225),(717,1076488417469587590),(718,2150165702038314504837535380291612),(719,12950091770787864870978),(722,1071984270166769830),(724,1031423831812808851),(751,1639370194458083372),(754,71637304344289428509073540),(755,1878109352683544596),(756,130307430383788),(757,138554371571884),(765,16040902862),(766,16040902830),(767,16040706222),(768,131407076245678),(774,109958075646019),(784,1945622115810689074),(818,9076816018191838306482),(819,138555311210682),(839,1751936540138848260),(840,14361501719),(841,1769950938648330244),(842,9445872500153832145056),(843,382851052867026964),(844,1751958533056086060),(845,1823994134176776196),(846,3318039),(847,1842008532686258180),(848,959366236768223379),(849,1955580071587468181512),(850,25692699261640218597556232),(851,810733700538114069),(852,1261048029516038149),(853,176478864670768),(854,14227873876),(856,3350793),(857,7674750867053080682629),(859,3481873),(860,3547409),(864,2547760),(865,3350807),(868,3449113),(870,3514649),(871,3547417),(873,3318043),(874,2629917),(875,3547421),(876,3547423),(878,3219749),(879,3252517),(881,3350821),(883,3252519),(885,3350823),(886,163284389371945),(888,2433072),(889,163279154626568),(891,3547433),(892,1769972931565568044),(893,14352044320389790793794),(894,391839557940879368),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(898,14794766178158820032578),(900,187468410421256),(901,270245117452124180),(904,3547445),(905,175925887311889),(907,3449143),(910,756683907134595081),(911,14942340130748496445506),(912,32038784983802034472189980),(913,3350845),(914,71032324831061461756346500),(920,3547457),(921,3252551),(923,2150183033198643116711202311913476),(924,3285317),(926,3285319),(927,3318087),(928,3318109),(932,3023177),(933,12081062043),(934,3514697),(936,136903627808918),(937,1878068121400131634),(938,109413085282471),(939,3318111),(940,756685010740740136),(941,1026900988382969956),(942,900800198816596040),(944,33249444950500124033155092),(946,3514709),(948,31133566489239492302766102),(951,3800421137436423536662),(955,954843394345042004),(959,138548264091780),(960,963850593599782998),(966,66526963794000),(967,1035908187637710950),(969,684627416702812184),(970,1008886589873487968),(972,15385071001765033975876),(973,3481957),(976,33249260523574189116170278),(978,900803498022150168),(979,3481959),(982,32946918338680239438708780),(984,810728206269186100),(988,495449291499372592),(989,657604719426961424),(992,1860053722890649650),(993,107605761626495690282967060),(994,8120664112),(995,391842307860848669),(998,1121514518205604009),(999,1139534415078768788),(1003,15385039458423552778281),(1004,76472860084835697019748486),(1005,138548934582325),(1006,8560320698775009263749),(1007,9076843046387410083975),(1016,1139534415213011092),(1017,51177427936563469212387987540404125700),(1020,815235655193903188),(1021,68915560935102388437680265),(1034,16712032488),(1038,68008866444275232283885589),(1039,1117012568181407864),(1051,3726512548007251353608),(1054,55528894308390),(1055,881490688558824548731148017732),(1056,170430141186079),(1067,1391662868097286164),(1071,70126220762165797121491079),(1072,80273342496798),(1083,9224493560170953719986),(1085,1837528577592639554),(1087,138554371571901),(1089,29058547734),(1090,1026937826452086931),(1092,69823878703367138647023751),(1094,1720513061868585126),(1096,1878056575655616589),(1098,70126110207819738898407560),(1100,9150490359409638965264),(1103,9445872513899271258316),(1104,1153058408234393753),(1106,74960817064825511073480744),(1110,77380587575316034992365765),(1122,9445872501804441968788),(1134,123314344747336099095494722),(1135,1139534415078768836),(1136,136903627808903),(1138,66524480446484),(1140,1548409),(1141,7859141737249454194841),(1142,991292),(1144,66524010643485),(1145,170430141210649),(1146,1121531562649125033),(1147,7859069664260307075112),(1149,1116972980930379896),(1151,8120606749),(1196,626473226892776360600414953525),(1197,2892057),(1198,6936804533563372576901),(1199,3416421),(1200,3023205),(1201,1387155418501259289),(1202,3383639),(1203,26297162171447533185081369),(1204,3383607),(1205,170975736021012),(1206,29138736037908),(1207,46732801155094),(1208,1540278906014556182),(1209,421967749281312230811522458248172875595780),(1210,1071984270166614182),(1211,153937466564628),(1212,25636585575),(1213,1013430876196380832),(1214,1265559329550417945),(1215,9150274186628532469809),(1216,26390359646216),(1217,9445872506202152935572),(1218,20804182038),(1219,170430141210655),(1220,31133234447846165530746900),(1221,3578997151558109700116),(1222,3383679),(1223,10330559503190271901704),(1224,959382182841196677),(1225,270242367599198216),(1226,1153060609405583580),(1227,1612349146651205702),(1228,3416349),(1229,3137657),(1230,990909030104211609),(1231,1153058407294894249),(1232,1153058407294771353),(1233,2810197),(1234,95668787273862),(1235,1121531562716209305),(1236,833250051756556328),(1237,1544791303614152742),(1238,9445872513899069669533),(1239,1603336998251692068),(1240,3416405),(1241,3579082728199984545812),(1242,8707894651363880632489),(1243,74357498236005668642955430),(1244,3514721),(1245,176478126571600),(1246,3221536790),(1247,20737130544),(1248,14942159953224739758086),(1249,1040449725517078678),(1250,1013427028241260745),(1251,118210990096519),(1252,3137857),(1253,2629943),(1254,3355836454),(1255,6825997952935096811548),(1256,1112492474403037332),(1257,959379434061930644),(1258,1153058409173942441),(1259,169328347742228),(1260,3137905),(1261,13614192578988086059081),(1262,1134991228736798772),(1263,8560329696077853819015),(1264,262470492037476332793191841836),(1265,140754200223928),(1266,9445633786827888050248),(1267,846777897163399315),(1268,959370087072440467),(1269,116553869893655),(1270,1121531560635859113),(1271,1153060609606778941),(1272,136904768676024),(1273,3088693),(1274,66524010545172),(1275,120960709206164),(1276,8486403092793753395252),(1277,1153060607526084765),(1278,1139527817807241364),(1279,454896551270359060),(1280,70126110207819738898301060),(1281,3416373),(1282,2693440830086247030804),(1283,2213848007114865426452),(1284,2793781),(1285,1535756613347213332),(1286,25692699239112873404039188),(1287,3136315825087020564500),(1288,2924885),(1289,30528992889958886600376340),(1290,3137584),(1291,9445854497302006636713),(1292,725165861937872926),(1293,1044936279962443912),(1294,1153060607593250925),(1295,3449209),(1296,126455917699124),(1297,2629753),(1298,991280),(1299,1031445275377049801),(1300,202317522083857),(1301,8301741982433502462088),(1302,3383655),(1303,9445872502353392214173),(1304,1139531666702352538),(1305,9335097462319832473764),(1306,1531270607113969684),(1307,24764170350),(1308,991249),(1309,9445872513899069612189),(1310,1126020867819806867),(1311,968358042658701342),(1312,689133764974657566),(1313,1040445326731427912),(1314,4026941478),(1315,227052506890262),(1316,8560320698774472663204),(1317,32988906012692),(1318,4026966036),(1319,3557007380),(1320,3557007385),(1321,170426852696089),(1322,3449161),(1323,21475328041),(1324,1013430876330582176),(1325,828750302635261961),(1326,887310291930628229),(1327,135254360367254),(1328,2547753),(1329,1153060607592603709),(1330,828761849185280148),(1331,3375164),(1332,21475328017),(1333,6789163015433608175749),(1334,2629929),(1335,1261037034399662085),(1336,270245118056202260),(1337,8560320698775009566884),(1338,3726679202636424093766),(1339,20871856238),(1340,900803498021822473),(1341,18112881628078557489956789907578044422),(1342,2150190453584585897409895756611588),(1343,76170960756909156876255428),(1344,76171071437359852419358856),(1345,9335106447525834768546),(1346,3449129),(1347,169328817643556),(1348,70125114020586614148112549),(1349,176474166648857),(1350,391846156151496724),(1351,10201341976),(1352,9335097462319832735940),(1353,21476384816),(1354,3440688),(1355,26391030841352),(1356,2695216),(1357,9335097462319832735908),(1358,3394583752915957235732),(1359,828761849185075261),(1360,1612459098283761702),(1361,20804182054),(1362,9187519004480523280552),(1363,5497566633712541106244),(1364,107606942218116409841975316),(1365,3514711),(1366,3210102802481169088534),(1367,11363577184513824161817),(1368,10920927384338228887560),(1369,10920927384338698674214),(1370,1531278304836354068),(1371,9335160511064878760114),(1372,140754200363239),(1373,16912228439),(1374,53332488560700),(1375,3481897),(1376,193520556802121),(1377,2621481),(1378,180871340670984),(1379,118211795779732),(1380,1031445275242299525),(1381,12544222866021097775172),(1382,2695465),(1383,3407920),(1384,12544240884268099321929),(1385,180871340654600),(1386,1603340847750209572),(1387,1787965337157812228),(1388,6789217068525546537093),(1389,1445714860523782161),(1390,12080390196),(1391,32988905996310),(1392,117659019255848),(1393,14362091606),(1394,1753185),(1395,9076870067985173766183),(1396,12101392913613734617113),(1397,8412616116498780954676),(1398,1878051627853299732),(1399,2621617),(1400,3547447),(1401,8634116660276118233255),(1402,10920801280799883444249),(1403,27917778992),(1404,9445872501803636400285),(1405,1387155418031357977),(1406,1026930671908069381),(1407,3579082725450735714312),(1408,8120664081),(1409,3579082728199514783764),(1410,1783483730447679532),(1411,20804755494),(1412,14610298737421724516418),(1413,486442092244631600),(1414,46732801204249),(1415,12101519022650443767878),(1416,1130506872711053460),(1417,12101519029247849078854),(1418,16911638551),(1419,1135044011805704416),(1420,2548009),(1421,3579051200253008257044),(1422,3579051196404717559828),(1423,2531609),(1424,22884614192),(1425,1333121018595975206),(1426,11275083816),(1427,3481929),(1428,53332488618032),(1429,12544222866021097381908),(1430,102767992528871503352709140),(1431,1771072098453726330888),(1432,391858252255797268),(1433,391859901523238932),(1434,1400675013006532646),(1435,3394583760612538630164),(1436,71637267518359673010102420),(1437,153934379556871),(1438,26389956968468),(1439,153941627314198),(1440,15237506057473788264470),(1441,136351858229289),(1442,77380587629359778128920757),(1443,9445872477612233072813),(1444,633901773084911518938060529812),(1445,1121523316177813670),(1446,135254628819142),(1447,107606942186582415551791124),(1448,238051180060713),(1449,1062975421308764229),(1450,1121531562515046584),(1451,2941269),(1452,414377897042878489),(1453,16040648878),(1454,13209409044479287279623),(1455,1544774809060671496),(1456,1067469673342738564),(1457,14362534021),(1458,4058770141607283261478),(1459,24093081710),(1460,226506777952304),(1461,6789217068524942598277),(1462,196270208417840),(1463,1612356293946564678),(1464,9445872500153832251552),(1465,32644723813297375276466196),(1466,7221171720671603680784827072421956),(1467,626468994951359375908892221589),(1468,1153045214363123869),(1469,9076838540031285583911),(1470,107598382897330015296585737),(1471,2064471),(1472,2064598),(1473,828750302635278469),(1474,136904701681848),(1475,6936804533563037032601),(1476,486428896494166033),(1477,1130506872912519316),(1478,6896653167013176954001666823831620),(1479,990910129817165977),(1480,846777897163235461),(1481,126458065182804),(1482,959382182505652377),(1483,1022420481855627428),(1484,1477220814515478536),(1485,1022418282630906004),(1486,8781690634858913120422),(1487,968391031027835033),(1488,108209781791927237704228900),(1489,8781690636508180562086),(1490,8449626707038779580580),(1491,12101424440460393652241),(1492,3800421137436624863254),(1493,8449437547608159715461),(1494,3800421132487144644616),(1495,1612349146651205670),(1496,202317388111920),(1497,77681785940469776760602760),(1498,564561413225786108994502443156),(1499,25703186480),(1500,66497856797758229383905413),(1501,13208332683068834390054),(1502,1139540462862303355),(1503,8560221605838372503688),(1504,1130533264211607716),(1505,1135032463845400645),(1506,125355601207437),(1507,140754200363223),(1508,136904701452472),(1509,170430141087775),(1510,7859263343234412232836),(1511,633901773896644841369205645522),(1512,207265190248496),(1513,21475270685),(1514,1441237652329635856),(1515,1445681871416770596),(1516,11363649242107861958661),(1517,9335178538108174377117),(1518,262468981064678267941168398340),(1519,102762421323924269040902169),(1520,1477234008990973960),(1521,3579051200253008257049),(1522,3394583752915957219336),(1523,99135643833552435346219033),(1524,2302000),(1525,26389956952072),(1526,1032498819066746063026261762116),(1527,130307430383781),(1528,911213333151293993680575471624),(1529,77380587620352029118365877),(1530,15384967400829514850324),(1531,1787965337627713540),(1532,196819494412329),(1533,2940969),(1534,991273),(1535,8412530502476195242009),(1536,15053020599039849799746),(1537,1026932878649893029),(1538,1139540462862303411),(1539,1657385142790520909),(1540,1261023840260128773),(1541,1612349146651205673),(1542,21476384809),(1543,24696938544),(1544,247610980104290664207699984388),(1545,3023129),(1546,990910129817165981),(1547,7859209291242790887558),(1548,1139527817807634633),(1549,810740302977540228),(1550,16643981409),(1551,1139527817807437981),(1552,20803928083),(1553,20803952659),(1554,1531277205727518788),(1555,1153060605445120093),(1556,3088432),(1557,207263780880409),(1558,414377897042845716),(1559,135255165690054),(1560,9334867750697129189524),(1561,202326045212752),(1562,7674777890300112208007),(1563,127008023134409),(1564,193520556744781),(1565,990909030104211589),(1566,68009789020199388517245081),(1567,196819494412358),(1568,108208011408954305232699493),(1569,454916893577650201),(1570,7859249834636969386117),(1571,9187519006129790722216),(1572,24696938576),(1573,5192923331761277002917761473871892),(1574,170427658002457),(1575,120960574963733),(1576,66524010487828),(1577,74960337607122626161082516),(1578,210014908588079),(1579,1387155418031472669),(1580,3129451),(1581,210027525054511),(1582,1261055730124234777),(1583,195720251220004),(1584,1139542110049312935),(1585,207264854622249),(1586,170427591024662),(1587,1612464595372122159),(1588,1261054627659587589),(1589,1153045213557817489),(1590,6896281739058667973788143892611076),(1591,1612345298024783945),(1592,196819494387791),(1593,66522131382292),(1594,66522131382280),(1595,1603340847884836932),(1596,77380587498732848476881044),(1597,13134536697925876686916),(1598,9076870067985376272585),(1599,2621629),(1600,981901280825409620),(1601,108312969494662),(1602,10920927381589449711621),(1603,1040449725718405270),(1604,235846922059796),(1605,1265537886321950728),(1606,1387137825643929620),(1607,14430027799),(1608,37887460549781589250162963966414004372),(1609,14429634631),(1610,195720251220036),(1611,25636487227),(1612,1396143374825938969),(1613,2941049),(1614,579421832775745762476176982148),(1615,194065480204296),(1616,981902380337037398),(1617,3547196),(1618,1531274456948449348),(1619,32987026735124),(1620,626468995135826796303411855517),(1621,11363649242107862130708),(1622,1265555480655724552),(1623,12101519016052702380037),(1624,1612345298226110505),(1625,127008023158985),(1626,14428987415),(1627,8560329699926614810760),(1628,8412674679794329354372),(1629,77380439983340797851664537),(1630,103366442524835),(1631,2064481),(1632,1108003719927234706),(1633,1477288984572379144),(1634,13134568224770857738281),(1635,70730573144651400432124101),(1636,2941239),(1637,1824016129711505474),(1638,1783483733065171010),(1639,13422567496),(1640,1878047779361161236),(1641,10367398970685036765209),(1642,12581008259530182959129),(1643,229255355867204),(1644,3800484181232660586504),(1645,91812442480648),(1646,14462706768234515324934),(1647,74357498235999620187865238),(1648,959366236431695900),(1649,1878060425020194884),(1650,135254360367302),(1651,968391031363379333),(1652,56628070391830),(1653,127008023060630),(1654,8560226109437932347527),(1655,5132058759699407531524040141357188),(1656,74357498236005667501834374),(1657,1044949476249747589),(1658,70126110207823587592184006),(1659,959382182505652371),(1660,56628070391816),(1661,15384998935374231478297),(1662,1040449722295435396),(1663,16040706225),(1664,16040730798),(1665,15053002578593220976646),(1666,8449455565305607004329),(1667,31133049957880831081127956),(1668,71335183677961894102401192),(1669,1067478469435760772),(1670,6653437517734143567478510691319833),(1671,12027664488512367419431),(1672,1607835650211070020),(1673,170431214927919),(1674,1396172512689307655),(1675,421967749342159459622477478531062644752388),(1676,1477290084553793604),(1677,900775456516120606),(1678,71335183677961894706446504),(1679,10773389459995748507652),(1680,12544240884268098854917),(1681,3088737),(1682,66498779297098099254927508),(1683,6936791021115223023769),(1684,1153045213558153376),(1685,1724945734069534770),(1686,1139547611433017528),(1687,1139534415078654100),(1688,633901773896644844117984641221),(1689,233653603762256),(1690,233653603532848),(1691,12101519022649973981192),(1692,1603411766250586180),(1693,6789217058628868120709),(1694,6789122481387425898629),(1695,63778253305456582278062212),(1696,135254359851155),(1697,136903627292819),(1698,1049447026616762533),(1699,828750302635262087),(1700,30528992813381748808515604),(1701,68915560935102388437680260),(1702,1153058409375654072),(1703,75264081708555524902273188),(1704,3375225),(1705,1121526065091354820),(1706,1108003720128938134),(1707,7859128219301800099880),(1708,1121527164602982497),(1709,64381498707634834069553192),(1710,210563859578960),(1711,120960709206212),(1712,170428396429350),(1713,31133566480230643780583444),(1714,1031445275242807497),(1715,3800421132487144710161),(1716,1477220814515544081),(1717,202324166164528),(1718,9445872506202488479932),(1719,12544240884268099248148),(1720,1603340847884836900),(1721,186923084324884),(1722,1153058410314768537),(1723,1540278906820018201),(1724,2924665),(1725,981897982155882520),(1726,3088695),(1727,1049450876786745509),(1728,8255381526),(1729,8120606742),(1730,9224480049372071608498),(1731,8449455562006065258644),(1732,1013430876330598560),(1733,169328817643540),(1734,9076766473643906711686),(1735,118211392774279),(1736,1139534415481462938),(1737,120960574963845),(1738,7268863942938726662278),(1739,8634089656273023344775),(1740,12544222866020157857817),(1741,2793783),(1742,118210990121095),(1743,1697904893777821703),(1744,9445746396614144237717),(1745,3209972182147781599249),(1746,1031442526463664276),(1747,4990047236500344315685013342699654),(1748,47831977345055),(1749,13208364209366475923529),(1750,13208364209366677250121),(1751,1261055726097432584),(1752,12618036865013211799574),(1753,990909029500035205),(1754,1603336999258398788),(1755,8560320691628049768612),(1756,83021248274452),(1757,1031445275242733716),(1758,13134536697925339783204),(1759,8449599694788474871961),(1760,1603336998251765833),(1761,66498779337645340180627590),(1762,8120508433),(1763,140754200355045),(1764,175928101806101),(1765,1261030437329993745),(1766,1040449725517054102),(1767,1603336997177827369),(1768,8120582182),(1769,7416419872881677353108),(1770,71637304411861567680061588),(1771,1031441426750709908),(1772,8560329699926145007752),(1773,9335178530960543547549),(1774,170430141087763),(1775,7932928713543084351635),(1776,1139547610023649464),(1777,1878056576527925284),(1778,16846086279),(1779,26296571781038489540403204),(1780,9187325324955051303060),(1781,36875853429412795251048468),(1782,1139528917520588948),(1783,170427859329049),(1784,9335178530961348853917),(1785,140754200355017),(1786,11843246591219194896409),(1787,202315508604967),(1788,187473242849353),(1789,4026941462),(1790,21475172369),(1791,170431214952489),(1792,2924865),(1793,126041880375618785197236244),(1794,911157118063833467322133741634),(1795,13245091034087286947865),(1796,135254360342663),(1797,130307430326444),(1798,1044962122512498852),(1799,9335065929424987136153),(1800,93702007797175801308446738),(1801,950360688592978068),(1802,14429773959),(1803,9187523510829668032647),(1804,626467786025566783427505848452),(1805,1108003719927357575),(1806,4058770140507771895876),(1807,8818588612860923199624),(1808,1153058410315178185),(1809,14429528199),(1810,5192923331458787924176897119510676),(1811,1261048029516054545),(1812,59152795997940253360276976861945643044),(1813,127008291610825),(1814,24092491814),(1815,169328347684884),(1816,1139528917520589001),(1817,1139527817807241369),(1818,1139528917520195737),(1819,120410818699412),(1820,8560329692229227577479),(1821,77380587633858428141805723),(1822,8120664105),(1823,1031441426146295955),(1824,210014841978902),(1825,252563344724350999821138575364),(1826,12544168821175965876229),(1827,32039744295566358048260140),(1828,8634089656273022886021),(1829,9445872513898734256301),(1830,1022438075987951764),(1831,626472924181656509854966480921),(1832,13909331475868269846596),(1833,1121524411662123108),(1834,9150292209824074612856),(1835,252559716987521837668862312452),(1836,12876304794493026664514),(1837,262463237744553761983627837444),(1838,382838957232504857),(1839,75263048690887397167366297),(1840,55617081717386495296479377),(1841,6789194545579271716903),(1842,1135017066924613713),(1843,3137596),(1844,1319612968828518444),(1845,1657385142522028080),(1846,247607956756593339174915981316),(1847,1008926177124515936),(1848,262470492037476332790507159556),(1849,1153060608667254963),(1850,954848886466486293),(1851,8744747577974843482260),(1852,968361891083747463),(1853,64987363763653682459099268),(1854,51177306242105847302383458256748167174),(1855,2028486098790218399601680219283477),(1856,8560329705974398263431),(1857,163423802254450953630540414980),(1858,14610298741270619193410),(1859,130307229065376),(1860,17614096571487847391846150224063021060),(1861,990909029500002437),(1862,8117526773515532419205),(1863,8117526774614708363397),(1864,140754468823228),(1865,10920927384338698674184),(1866,9445854491254758744105),(1867,828750302635253896),(1868,1400645875143065608),(1869,66526963793937),(1870,1121522215726686392),(1871,1153058409174081720),(1872,13208364209365737611315),(1873,1333122117772058632),(1874,196825936879717),(1875,227056063782953),(1876,463926290513526825),(1877,1071984270166507591),(1878,129206910951477),(1879,103374594950228147397926934),(1880,89469181666061456247169032),(1881,29059375154),(1882,7342691439533838475398),(1883,99135643833548586854195225),(1884,262470492148156797232764469252),(1885,144295177574126863061208438789530416365572),(1886,76473782525640869852708892),(1887,1139534415213011140),(1888,1139534415213011077),(1889,102762089250996398223433765),(1890,1603336999258267693),(1891,25636429875),(1892,1842030525804879918),(1893,15770787863),(1894,8560226109437932413073),(1895,274848683283127074027672223748),(1897,9445872500154369179808),(1898,7261914759720098289922675789340742),(1899,16712032440),(1900,66527366266921),(1901,1112492474403037348),(1902,10920801280799883427865),(1903,1035941177416278183),(1904,1925217),(1905,7859159753297432559769),(1906,262470492037476332793191866414),(1907,227056064176169),(1908,15384967400829514850329),(1909,1058438831433392144),(1910,623989487689469876103349305497),(1911,2211045120615058287348242096439340),(1912,269902968825080357342314709038),(1913,11363649245956354228265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692196,get4 s2692196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29b61b08a6d046d 0xb342908e5d1239 0x98c18888d50692 0x173c33b882f04da) (w 0x193c748832d0baa 0x2522136c8151dae 0x24342d98ed197f2 0x1cbc51689b91582)) (q (w 0x3a4419683610e4e 0x17542e7867709de 0xafc40a8ed70c9e 0x3b4277ac26d117a) (w 0x243439385b3145a 0x3bd449b8e4f06c2 0x193c748832d105e 0x22f415f88151dae))) (q (q (w 0x1d467c4e4f84da 0x16b42dc8949121a 0x22f415f8e4f1282 0x2554417881504da) (w 0x22f474a88d484db 0x193c13683150626 0x12aa136c8151dae 0x2fdc582481586fa)) (q (w 0x25060928150921b 0x347e2ba8d1f0add 0x2fd2727c2d3060d 0x8da748c0ef06fa) (w 0x15d274ac1db0566 0x37c2768c1e1070e 0x3b5e2e785d5068a 0xf9a77ac5f30c21)))) (q (q (q (w 0x12042aa4ef780ea 0x214476b88d49df3 0x3b5e1078ad690a3 0xafc3094efb960a) (w 0x49c098869e9dfb 0x3c062fa8b049dff 0x2142781c32d0cfd 0x1c02428c0ef01d2)) (q (w 0xcd475e4f058562 0x214476581509d7b 0x254432087d50d9e 0x24dc4aa882f04da) (w 0x2146474867c905f 0x1754417891d0a26 0x255413689510b9e 0x13d42a4482f926e))) (q (q (w 0x174c2e78586923b 0x20be770882e9d97 0x4cc02380451d5d 0x3c1e37c86e49d5f) (w 0x862784c4210c25 0x2dbc4bc4f079e0e 0x21c2786c5ef1e17 0x34ec3924f0f8a7e)) (q (w 0x22f40e08095061e 0x254451c82bf1016 0x1cc41af882f04da 0x3c3c49586430faa) (w 0x3af2392c26d12a2 0xcc0b94ebd865a 0x70451c880a9e1f 0x202e1368951105e))))) (q (q (q (q (w 0x5aa788c65f12f1 0xd6406b82c31dd6 0x484398882f11ca 0x190c3ea8af10612) (w 0x3bae166826d12a2 0x1f54578898710e1 0x235413689510c86 0x3baa438c9370e4a)) (q (w 0x23542e785d51d7a 0x17122e7c80b0e4a 0xefc756839d1d96 0x7fc758863d0b56) (w 0x2e0c0b4894906b2 0x22f418c8dff057e 0x1744131880b0b9e 0x1bdc39885d30826))) (q (q (w 0x2a8c104882f0e22 0x1f5457883090242 0xb3413689510c86 0x21c4495872511aa) (w 0x2b220b4c93712aa 0x8241864263822e 0x104e15e88f084db 0x2d722e7c6150b25)) (q (w 0x2435f45d1842e 0x83c34d40099c22 0x17561be8bec8ba7 0x5a235fc37d135d) (w 0xb0c1af41699dc2 0x202e103824c8e4b 0x1c02417c0f715ad 0x111c308487183b6)))) (q (q (q (w 0x136c65248bd889e 0xe0c63d84a691ab 0x1c143ba84fe9257 0x4c40318154926f) (w 0x2526037823680c7 0x8ca4a8c13318e5 0x7b61088ea303da 0x112c01283d70e6d)) (q (w 0x109c6b984c902a6 0xf5e24584a90956 0x217239bc2c30c25 0x78c176495581de) (w 0x2143bf49af8666 0xdfc1d28e709593 0x13cc27d8e7096bb 0x9c11b4d7381e6))) (q (q (w 0x172c3e04ea38042 0x7043f74ead8b9a 0x3af61bb840a9d63 0xbb2155c2ab1609) (w 0x25ca765c1d90666 0x3b860ef82cd03b2 0x1bec39c83a50711 0x109c27f87730eea)) (q (w 0x15862b087c08e73 0xab615b82ad1609 0xaaa15bc42b0bbd 0x146c42142ab856a) (w 0x1e411942b5920a 0x2b5c58282ab051e 0x1453e8231000a 0x12ac2138c108557)))))) (q (q (q (q (q (w 0x146c41a47738952 0x3af4253477590ea 0x24d428d884e9823 0xddc1d58b5c9d7b) (w 0x10a6214861296bb 0x3bae49b842b1e11 0x161c01ac0351835 0x22f426d8eea9837)) (q (w 0x3004214840a9dd7 0xb8617087c08853 0x2a8a784c51b0aad 0x14fc4374f138416) (w 0x1a042f785609e2b 0x3c5e0708d728ac3 0x8ca610c1371841 0x377434f802b004a))) (q (q (w 0xa45ae8e428467 0x3c6e2f181fe9e33 0x2c2137c16904dd 0x5a419f40b182d2) (w 0xcee0b4833a867f 0x2a0a53fc16914fd 0x5a40084a8382d2 0x5e0b480168023)) (q (w 0x331a00dc1690035 0x5a464e4cc782d2 0x365e0b48d96993b 0x3922654c1691951) (w 0x5a45794e4982d2 0x2bce00887b082d3 0x204a78ecf170955 0x17bc2cc4f1f8a7e)))) (q (q (q (w 0x3c8e00d877e9e43 0x11ec23a8d970022 0x21c634d88709e4b 0x4400d80170f1d) (w 0x367e1668d9e9e4f 0x3ca6225844707b9 0x36c2795cd9f038d 0x5c57949a39346)) (q (w 0x73c17f4af38036 0xd043054f2d83a6 0x4400d87589e5f 0x25564aa88129e63) (w 0xfa795c48b1e55 0x11c2644f338142 0x38362d88e0c9e6b 0x3c8e00880171e45))) (q (q (w 0xb9c73e827106b1 0x3ce626383089e6f 0x3cee19783330e01 0x3cf641380ef1199) (w 0x15d279fc3ab0991 0x3d440d4f418abe 0x17a2353c6a71022 0x6dc33e80a5014e)) (q (w 0x3d0e0de8f08814b 0x3d160e08a390fed 0x20d279fc13d1e7d 0x6ec3f74a199432) (w 0x2540b94f47906a 0x175c69987d09e93 0x3d2e51c8eb09a67 0x2b92706c1f51c19))))) (q (q (q (q (w 0x10fc0554f4d8986 0x18bc0f780a50cfa 0x349c6c381b70606 0xc3c1a2810b12ba) (w 0x6c00b801c814b 0x2d7478e4f4f8022 0x3c76279848b074a 0xb9a7a8c02b0ee5)) (q (w 0x1c027a9c33303c6 0x1fb27aace7d065e 0x3cc27abc1bd0382 0xccc7364f31802e) (w 0xe1c7384e6d8056 0x3d6e1588a249eb3 0x3042478c2c311e1 0x3cc0708f170d3e))) (q (q (w 0x30462eb857681c3 0x3d7610d80830491 0x129c78e82bb1dd5 0x1be439f8385076a) (w 0x1b9437486ff0d26 0xa5c169804d0432 0x3904184830d0b1e 0xf8a1c2c48b0992)) (q (w 0xed61bf84ab0042 0x216a744c37f1d11 0x3d7e5fe8f1d8a7e 0x1a7a7b0c53f10d1) (w 0xe127b1c0dd01da 0x25943e589b117fa 0x1f441a087c9131a 0x101c29e85390a5e)))) (q (q (q (w 0x19043ea8af11842 0xe140998f1e870b 0x3d9e2fa86829ecb 0x36ae6d5861512f1) (w 0x1d343e589b10769 0x3846f343b58fa6 0x122c74483b50956 0x2bc461087cb1362)) (q (w 0xed609e86410faa 0x218c04d8f4b02e1 0x48426383b510d2 0x3d941878005070a) (w 0x14bc29f85390a7a 0x157c49543859ebe 0x21721dac95f1362 0xe161c2892b8a7e))) (q (q (w 0x66a6f3c27b05cd 0xb3c0f5817f04f2 0x1b5c62b82ed05a2 0xcd432087d50e22) (w 0x129429f838517fa 0x102c37187050da2 0xd9429e8539084e 0xd620cdc37d06fe)) (q (w 0x26bc723827998aa 0x1b5e2fa860a8da3 0xb3c01586d10711 0x263462b82ed0c32) (w 0x1f543e487310e22 0xe140cd83350c82 0x109c37d8735094a 0x24dc1b285390a7a))))))) (q (q (q (q (q (q (w 0x14f429c852f084e 0x3dc72d419b86ca 0x9dc0f5438981c6 0xf72368c2eb05d2) (w 0x316c51246fb8842 0x3cdc1998f548e0b 0x1c1410c83b50e6b 0x24dc349869b0dca)) (q (w 0x1cc400284ab01ee 0x1f244c687cb1362 0x1c4462b8af11546 0x66c16686430faa) (w 0x132409b853d0a72 0x367c3ea8af11e72 0x1f244b28bfd059a 0x14bc24583850c86))) (q (q (w 0xb3438287348337 0x14f42058383000a 0x1c443988bfd0a72 0x1f5457887c9131a) (w 0x3dc34d8f2b094e 0x12a407180051b3e 0x1f2c4d8848b0336 0x1a0a0cdc3850c86)) (q (w 0x3c540cd4385931a 0x16d46d385a68337 0x1c165ad85a2876b 0x3a441847358b4e) (w 0x14c44394d9f90a6 0x25145e185749b4f 0x204c07488349e57 0x212407488269e73)))) (q (q (q (w 0x3d5629f88729e97 0x12aa7afc427126d 0x1a144d64f659d12 0x3da62da8d4c935b) (w 0x207a7b5c1f11465 0x11fc40f4f6d8a12 0x26ac6bb4f6f88f2 0x3dc610a89e09357)) (q (w 0x12aa7b9c383126d 0x14f44d88f3f01c2 0x122c393872912ca 0x17d47774f7586ba) (w 0x184c19b83310a72 0x14f41a0835d1452 0x11c43b387630e62 0x3bbe161848b15a2))) (q (q (w 0x23ea6fccdf915a1 0x268c5684f778106 0x66c7aa49a38916 0x1b3455583d69ef3) (w 0xf5e38a871b1362 0x2e1a070c53901c1 0x178c1374b87868a 0x2e5c519826e9ef7)) (q (w 0x94c14d8a831a0a 0x26c2de8a33849e 0x4dc7444d0583ea 0x3cfc29e8f169efb) (w 0x26c45558ad10956 0xea461f87a30f52 0x23c041877e9e2f 0x3e06297893a9eff))))) (q (q (q (q (w 0xcec13782d71a4d 0x37e627b8df89f07 0x8927c2c3a10805 0xbfc14d889500ba) (w 0x26c2df8e5f049e 0x22560c686390c52 0x280420684511f09 0x24cc1be8f169cbf)) (q (w 0x14bc24589051092 0x180c2b74f17800a 0x3c5a7c2cdad07ba 0x18a46968b870b6a) (w 0x20c1da4f8785fe 0x3c5c7c4c21d049e 0x2a0c3148d2d1f0e 0x3cb41818b9b05fe))) (q (q (w 0x154a7c3cb870986 0x227c33b8f8b8862 0x3e3e1d48c3e9f1b 0x28b429f886d10c6) (w 0x3e3427784a90ebe 0x1a1469686230c72 0x16d44d34f918916 0x3c5a7c9cb871e2e)) (q (w 0x3e445c38f930c72 0x3df278bcf8701ae 0x14b46d883dd0a4e 0x3df62458f3f0752) (w 0x3df47298f891279 0x1e143c4896514aa 0x24c427b846d0a92 0xbfc54186291a5a)))) (q (q (q (w 0x241c26183031736 0x3e1e5c3884b112e 0xd747c4c7310f7d 0xa9c16288051452) (w 0x2a0c72985ef1eba 0x34b45f98659065a 0x24f21aec8970d0a 0x3df242fce5310be)) (q (w 0x1e143c4896514aa 0x24c427b846d0a92 0x217c5c3884b06ba 0x3fc087875b0106) (w 0x1478b89071f0e 0xa7c041825086bb 0x18cc2d183b510bf 0xd147c18d27043a))) (q (q (w 0x2dd45088b8c9a4f 0x2dd629789329423 0x2b4479480211d75 0x1e743a6876507c6) (w 0x1da42ba8137027a 0x122c2af83a91ac6 0x145ba8e5386fa 0x15d275dc1d7029a)) (q (w 0x14bc4824d119a22 0x34b475d8d2d1e2f 0x3aee7bc8b7f06ba 0x16d40f781cf1a4d) (w 0x14f479f8d729a4f 0x284c2ba879712ca 0xed43ca855d018a 0x35ce1be848b0986)))))) (q (q (q (q (q (w 0x20c12882a71ee9 0xdf42da84f31ae6 0x3d762f685a29ae7 0x15744c68f758d06) (w 0x2b44688875f0c2a 0xcb419e81691ae6 0x7cc0f781d70916 0x130c693884906fa)) (q (w 0x25d2688cd2d0b6a 0x9bc0b4879510be 0x344417e82d705b2 0x34b40f981ef039e) (w 0x3aec78b852f0b6a 0x2dfc1ae80051a5a 0x3bbc403485f9ef2 0x90c27781730382))) (q (q (w 0x2dd434286591f1a 0x5340028e53109a 0x3de431c862303ae 0x34465bf89d1068a) (w 0x3444693c53f10c5 0x3de45bf835d10be 0x1e5410f8f7490bf 0x26345ba85b50a5e)) (q (w 0x12ac30a855d0ebe 0x122c1be8d631426 0x2dd2688cf911e2e 0x3c5c31c848b1ac6) (w 0x35c07f8f911a22 0xd740f981d710be 0x24c242fcf7916fe 0x358e6968d118a5e)))) (q (q (q (w 0x2d0440287b31451 0x5bc0b981210382 0x1a1432c82430bde 0x18e449e8d110752) (w 0x34443428bf29683 0x241c6b18b4105f2 0x2dfc7bc835d10be 0x7d450d8a3285f3)) (q (w 0x20c1b98e1886bb 0x7d42d4835d011e 0x3de425082f90b76 0x35ac20142f996fe) (w 0x284c51683750f66 0x24cc2af8c3f0bde 0x3444342848b0a5e 0x9445da82a701ae))) (q (q (w 0xe8c1e8805d00b6 0x75c0f98a011cbe 0xd7432c88950d0a 0x63404d8bc90c52) (w 0x12845bf82f90b7e 0x20ca17ccf790986 0x30fc3d48aab1aee 0x217c1d4891090bf)) (q (w 0x251417c848b129a 0x20cc0998dfa90bf 0xc0c17f832d0596 0x184104824e912b) (w 0x20cc0998153061a 0x12ac3b38af10d9e 0x16d417c848b06fa 0x225406b89111ef2))))) (q (q (q (q (w 0x217e4a2885f05f2 0x257c59387a71f09 0x86244ac76b0eda 0x2bc43da830d1bee) (w 0x119c2bb879f12be 0x14e4374840b0bb2 0x35dc7b1869b074a 0x1da41be848b1e7e)) (q (w 0xe9607680dd0266 0x257c184861d1e55 0x28ce3b8876b15e2 0x284c3b3861d1105) (w 0x4cc51983a50956 0x89c245837d1066 0x217c0eb82f9000a 0x217e38a8308874b))) (q (q (w 0x2442441c1331911 0x17d472b43a5874a 0x3cfc341806b1467 0x1b3c4b2898d02a6) (w 0x2d0609987670ebe 0x3b521d2c3a51289 0x1d7c3b18a2d164e 0x2132644cb730956)) (q (w 0x35c0748a11068a 0xc3430c8b409423 0x2bc40998c230612 0x284425582270ece) (w 0x3da41be848b1056 0x18a46964a118d0a 0x75c64480d705fe 0x157c1be848b1ca6)))) (q (q (q (w 0x3de417c8a110752 0x39cc17f4b41800a 0x12ac2b780d70bae 0x75c27789b112be) (w 0x35dc3b489a30ed6 0x157c1d48b410266 0x1424586851422 0x1da61be82f91ef2)) (q (w 0x209a47ac63911e9 0x22546bb49a38a5e 0x2dd42af83a91346 0x122c1be876911ea) (w 0x1da61d282f91ef2 0x22565ed83451715 0x284606b80e91086 0x102c4b48c210d3d))) (q (q (w 0x136c29e86c50762 0x122c4bb8b33166e 0x325c7b84b338266 0xebc2f785390b26) (w 0x2594516898d1aee 0x2dcc3af827b0bb2 0x1424584ab1426 0x24225a0ca110abe)) (q (w 0x28443428f691666 0x24245a08383070e 0x2cce00286851ed2 0x3c5a5a0c2710c15) (w 0x3de43b488211666 0x212a3b4c3a505f2 0x225606b80e9112a 0x14f470283db02a5)))))))) (q (q (q (q (q (q (q (w 0x1dc436785ef0a72 0x24f46d8876d0682 0x109c09986851ed2 0x1dac4d889890956) (w 0x1a147b4893d1b62 0x344444a848b0266 0xe943b489071052 0xbe617c8f79000a)) (q (w 0x16142c1803b16c1 0x189431482ff0077 0xf6e0fa8657074b 0x3de425082f90b76) (w 0xec410b876e85f3 0x1dbe6958c968ed3 0x1a0a44ac65f05a6 0x2cce18489898c32))) (q (q (w 0x2e2e5788b61931a 0x2dfa644ccc9175d 0x3de417c899f0d0a 0xb5c0f7826e85f3) (w 0xcec0f7c2fd0606 0x34ae2978f608677 0x3abc0aa42f985f2 0x160c1c6887e9ac7)) (q (w 0x17c410a85929ad7 0x3866342899e9ae7 0xd7a729c1c10fed 0xbe446c4e5f9f12) (w 0x13bc5ab84a69ce7 0x3e344678aeb187e 0x34b432c86230b76 0x3da44fc88d10916)))) (q (q (q (w 0x39cc4fcce190d0a 0x2d5e0cd82f911ae 0x2d5c739c52f1199 0x20fc2534b5785f2) (w 0x2d5c1888f54907f 0x2fa40aa4b578336 0x3b5603882c31d77 0x3bbe12382450181)) (q (w 0x2d7a795c2b106bd 0x5525afcf3f0756 0x2d5c4954cad995a 0x3dc61ce8a7e96af) (w 0x16ec0fa83a5142d 0x3db628c8f6c942f 0xc2250bc311142d 0x1db457887a71d42))) (q (q (w 0x2bca3b6cdb10ee2 0x15d23b8c5070a2e 0x257c3a984ab05c6 0x79c50742e39362) (w 0x79c13c87f29d43 0x1d9c38882ed135e 0x12ac5fa87290fc2 0x3df60cd895684f3)) (q (w 0x54a36bc2b10dad 0x11441e84f8380ca 0x1d7a7c2c3ff0806 0xb862558a1305c2) (w 0x207a77fceff0815 0x1c4479b4f8788f6 0x18942c24f918e62 0x3e565b38bae9f27))))) (q (q (q (q (w 0xeac5af80451559 0x89614d822496bf 0x12aa14dc5bb0cad 0x11cc2a4456b8ad6) (w 0x3e661a08a289f2f 0x2bb2212c42506b5 0x280c62b4aed89de 0xed631c83b49f37)) (q (w 0x3e7641489a1120d 0xebc73849d593aa 0x3cac72b43af8762 0x25945518c211e7e) (w 0x1d9c3af873115e2 0x122c50784ab03ce 0x8c1f14f2b86fa 0xcbc5788b2712e6))) (q (q (w 0x3543b387630666 0x25ce1668a0f0956 0x4dc4b985391d11 0x17bc29e876d027a) (w 0x1c52507c48b0752 0x11cc3084f9b9f36 0x1dcc01584aa9f3f 0x1dce50189b105d6)) (q (w 0xd627d0c6c10611 0x119c20546ab8d56 0x18227d2c1c71f47 0x1d4c15b84210d02) (w 0x1ebc20584a70666 0x71c78c8f371cfe 0x2aac3938f3f0992 0x1c6438d89690682)))) (q (q (q (w 0xb34113848b0612 0x26c450185390a7a 0x182215bcb5701c6 0x1a043a4c3dd0e92) (w 0x129c3a9842b0842 0x71c744836b0816 0x122c15b813d098e 0x26c429c853d059a)) (q (w 0x1d2215bcb5701c6 0x102c253842b0842 0x1db409e81c71d12 0x38c15b83a90bde) (w 0x14e429e8b570916 0xddc49b42b79362 0x26c415b84ab0952 0xade29c853d0916))) (q (q (w 0x3a241ee8fa512e5 0xc246108f3f098e 0xadc38a87470ed6 0xb34245853d0a72) (w 0x3dcc25442b796ae 0x280c4d88c570956 0x1d261c18f588d03 0x12a4264802b0e71)) (q (w 0x2aac62b82eb0956 0x1c5438d8a031362 0x1326166848b0612 0x9ba39cc3871d41) (w 0x9e23a9c2c7058a 0x1d2430e861905c2 0x176436b427985a2 0x1a7c56b840b160a)))))) (q (q (q (q (q (w 0xccc197871117b2 0x1d2425580d50ece 0x1dac79a815281ab 0x12a2170c1310d8e) (w 0x2aba3a4c4ab1ebe 0x1dae07782e91cda 0xf8c233806b1dfd 0x12ac3b18b2707ba)) (q (w 0x49e093848b1d12 0x9e434087b501a9 0x9e61618ade81ab 0x14f429c868110bd) (w 0x37ea42fc2cd0916 0xec45564aab866a 0x14e426443b1842e 0x2fd47a882ec8993))) (q (q (w 0xd843948a031362 0xb0c03b83e69cdb 0x1abc5688eeb0842 0x26c459383410816) (w 0x1c5438c81c70d1e 0x89c245898516be 0x38c16685390a7a 0x3d415b837d01ee)) (q (w 0x217c2644b5f96ae 0x3d8242fc1330993 0x3d345bf8f790d0a 0x3a8657889849cff) (w 0x3d9277fcb5b1ab1 0x119c49b4f19800a 0x1d141ee84a71e6b 0x1ef436b4f518ebe)))) (q (q (q (w 0x3e3c1ee8e570e9a 0x28b423385d91546 0x71c7a8840b12d2 0xadc09e84c706fa) (w 0x38c113848b16be 0x3bc00280f701ea 0x14e429e852f16ae 0x241415a8556856f)) (q (w 0xadc40989a11432 0x3de45bf852f0a7e 0x2d5c07a80ef1cfe 0xf742348076856f) (w 0x1d1c357840b07c6 0x1ce4340868f0d3e 0xb340028e8912e6 0x132409e8137098e))) (q (q (w 0x89c245853d0a72 0x1a0600282b716ae 0x1a02357ca891f25 0x1415b8b5710be) (w 0x3c3441546818a5e 0xc542dd86510c72 0x27547ce87a30fc2 0x4dc26380d50ee6)) (q (w 0x14e42648133027a 0x39fc7bc848b0a7a 0x145ab82cd056e 0x20fa06ac52f0d02) (w 0x26c44af82e30cb6 0x2c3c3018996856f 0x2dcc15b87470f46 0x204a15bc37d0abe))))) (q (q (q (q (w 0x28b45d042e3862a 0x1bb417587070d03 0x3b82376c2cd03be 0x4f41d8473983ba) (w 0x77c1be8a0c8763 0x217e50584a8907f 0x143b987151bfd 0x2e9a3b9c6ed059a)) (q (w 0x1bdc340497388de 0x77c2b8879f0f2e 0x25a472746818abe 0x12a4773875e9343) (w 0x2fcc46788a911a2 0x188c33d84ef0c72 0x282e1a08e6a93ab 0x20fc544c61d1425))) (q (q (w 0x280c0ef8afa907f 0x4cc479871507ae 0x131c09343d781de 0x77c1be883e824f) (w 0x2d7e1b28e88907f 0x1d8c388879b0f85 0x298c3e14e7f8ece 0x16e43284a6385da)) (q (w 0x2c465e28b109dc3 0x24fc5b9c37d16e5 0xa0e14181fe978b 0x2a2407b885717b1) (w 0x161242bc0f7070e 0x23ea773c5811e36 0x7f42c24f1b810a 0x1642d34f598726)))) (q (q (q (w 0x286e04d8a1a9ecb 0x1c6455f87a71741 0x25a46ee4f7383be 0xec417487730e0e) (w 0x1dce2458211059a 0x257c2548c270f85 0x1d723e1ca031362 0x309e00d8011002e)) (q (w 0x35321c6c38d1521 0x14fc4354a91862e 0x3c6e0488f1a9a9b 0x21327b9cf731bfd) (w 0x35c27cec933135a 0x312c38685d70f36 0x1d9a625c1df05da 0x2d4624584a916a2))) (q (q (w 0x19f27d2c00b03fd 0x216a7d3c6610a1e 0x37cc4824fa98a62 0xc7a7d6c52f1f57) (w 0x3dcc499431f865a 0x3eb47d7cd110a5e 0x3ec63da860a9f5b 0x2bda7d9c53710d5)) (q (w 0xcd44ff47d78fae 0x37cc7b9884c93ff 0x155a7dac8431096 0x3ee64108fb7837a) (w 0x388448588db07ae 0xf5a46dc51b0c72 0x3ec21ebc94711de 0x1f0e33f87c30bae))))))) (q (q (q (q (q (q (w 0x30fc29c8c5f075d 0x37ac516879b05a2 0xbb432d87070e1a 0xe0c3e1832d1896) (w 0x17bc5098365070e 0xafc0ef848b0abe 0x1f0e7db882a875f 0x353428d83af07ae)) (q (w 0x210a1ebcfad11b6 0x18e4710890713fe 0xcd453e884c91b7 0x176c59182ed1b9e) (w 0x1bdc388879b0b8e 0x1d8c73f82d1059e 0x12a442f88570ece 0x27fc42642d183be))) (q (q (w 0x122c16884ef075e 0x212c19a877285a3 0xf5c46d82d1127a 0x18e47108fb885a3) (w 0x1f0a1d7c51b01de 0x2db46b843d78a36 0x196c167876e8ee7 0x175c2ed867714fa)) (q (w 0x17bc3d087730b8e 0x140ef82bf0abe 0x146c1d783d71a9a 0x3bc07180f70916) (w 0x3d47da8fad05a2 0xb22168cf1d05a2 0x2f606180bd053a 0x3cea14ec6f71645)))) (q (q (q (w 0x82c41e42c98d36 0x3cec1c187d6875f 0x3dc0e3869b0816 0x26120e3c00501c6) (w 0x71c09e820f166a 0x34aa0e3c2bf075e 0xb4616883d78d0a 0x1ca23b7cfa91169)) (q (w 0x39b41b0836517ea 0x20f63318f7a8f87 0x215e2f085230ced 0x2d4242fc5ef1e5d) (w 0xcd433d8f9d09de 0x1f0a46dc623065a 0x2b7c09e8137057e 0x194455c88db057e))) (q (q (w 0x14bc2b3848b0b72 0x1f0e78e82d11a4e 0x37fc75e8b190555 0xcbc7ce867b0762) (w 0xb3419682e50666 0x325c39c82e68557 0x263475685611406 0x1c9c394869b12d2)) (q (w 0xaac56f8359027a 0x2ae431182bf059a 0x159c24585b90ca2 0x1407180f701ea) (w 0xaae78e852f01de 0x208442182b51f6d 0x3d429782ab120a 0xaae16887c301de))))) (q (q (q (q (w 0x182c15ac4230f59 0xf5c15542d18b32 0x3b4443882308557 0x108e61085d11ae6) (w 0x28b4727895f150a 0x1ca4395896912ca 0x157c15f83590e4e 0xaac49545618422)) (q (w 0x1746218889e8557 0x156a39cc98710d1 0x20f433f47c3837a 0x3d4241ec33f0cf6) (w 0x174433b48db9d12 0x27fe2eb8efc8ba3 0xb424f7c65b13dd 0x1d8c38883411d96))) (q (q (w 0x25e2168c2bf0ece 0x20fc6a64a7d976e 0xe747734b198916 0x2c642d68a90966b) (w 0x2a46695851b1f6e 0xcd415f82cd04d1 0x3459a42699096 0x2a446e382689633)) (q (w 0x1d22134c48b107e 0x17bc29e853905a2 0x303c4ed894685a3 0x54a4edc5c90b96) (w 0x26c436782e1024e 0x49e24587490ece 0x49c1b383650d49 0x122c03a853d0a72)))) (q (q (q (w 0xafc4ed81910a8a 0x14168882a824f 0x20fc15f89db024e 0x3edc2a281910916) (w 0xb3462b41278a36 0x26fa170c84d05a3 0xb8642682e1066a 0x1415f89db141e)) (q (w 0x20fc6958269024e 0xec446d41278916 0xec629f895484d3 0x14e40e3483f824e) (w 0x3d0c427884b0a7a 0x49c07a883f1b8e 0x14e413441c79a56 0xea41668ea70a7a))) (q (q (w 0xafc4ed8f43109a 0x34ac2a281c70762 0x49c07a80e3000a 0x3cac45b41278916) (w 0x49c455858b1b8e 0xea415b8a0e838f 0x22ec24581c71172 0x1dba0e3c1271156)) (q (w 0x20ec07788191e86 0x49e09381c701ea 0x49a0e3c46707b9 0xac479d412787ae) (w 0xade5668be084d3 0x49e15581271255 0x5aa11dc1090475 0x1f1c43942ab9caa)))))) (q (q (q (q (q (w 0x34c274849e8763 0x127e1a08efc81a7 0x169a274c2cd14e1 0x18f463e483f8792) (w 0x25560e08ef891b7 0x3e21b4c36917b9 0x18f466f40f9800a 0x1e60028078941f)) (q (w 0x390a538c0051d05 0x6f40524a9186ce 0x2b361878d04814b 0x7ba19dcf2d0675) (w 0xd9c5ae41ef997a 0x1abe2de86ae86cf 0x3bc25a8c3651ebd 0x4f43b44b5d8b8e))) (q (q (w 0xa4e10a82928ed3 0x2e8253dc5c714f5 0xd942144b6d83be 0x2e866078eea8853) (w 0x279a5dbcc5f1c51 0xa1c70549e7868a 0x19f431a84bf0afe 0xc0c29082fd0c5e)) (q (w 0x19625eec3450232 0x189c25c84371a62 0x195431185130cee 0x28bc57c4c4b8d0a) (w 0x29628d80a4945f 0x37ca214cc0f0851 0xc4c5e44af98d0a 0x2a361968a8c98bf)))) (q (q (q (w 0x274263ec0751b5d 0x108a66fc3450216 0x259451689a10f36 0x1d7c3b18af10dee) (w 0x108e2af82110ece 0x3cba682c68510d1 0x35362c1872d0bae 0x14bc29f8af910d1)) (q (w 0xc34441871a9b9f 0x14fc099886d0422 0x268a441cd271b9e 0x19626e7caf918be) (w 0x275432a4deb8626 0x24c24eac2df0626 0xcb429789350ac2 0x122c4d18b7513aa))) (q (q (w 0x1bdc119887a8ac3 0x2d9425484ab15e2 0x1da4119c4230f56 0xafc5fc85ef0a7a) (w 0x20b441482110abe 0x12a2211c48b1056 0x3e3427782bf1642 0x2754696832d0c46)) (q (w 0x108c189848b0ac2 0x2fe42f782328847 0x14f43b48935057e 0x844245855f0a5e) (w 0x108c3428b751a22 0x175c27787608467 0xd62211c6790cf6 0x108c19682f31a9a))))) (q (q (q (q (w 0x194432c86230c4a 0x37ac41582bf0bde 0x373c11985b90916 0xf5c09380051106) (w 0x251a119cf1d1a4e 0xe8c1b3893f1696 0x30846bb82090956 0x25a44b28815061a)) (q (w 0x1b1c36285391362 0x122c0998c7d1a0e 0xf5e5ae8b7286cf 0x1a94233806d1ce1) (w 0x1d8c593837d161e 0x33443944423902a 0x4dc5af86968ac3 0x8443b48ba90a72))) (q (q (w 0x284c10588708d2f 0x185432f83071da2 0xb4c1eb46a58c32 0x108c26383090c3a) (w 0x1a9434185f50a72 0x26343cd8c211e7e 0x1d7c3b18af112ca 0x14f41be88150ece)) (q (w 0x14245882d1052 0x18e42e0865887af 0xf4c1eb83131a5a 0xf5e695868506ce) (w 0x18e42d689a71e3d 0x1a5a211c3d706ce 0x20b441582bf0a7a 0x276c78c46978916)))) (q (q (q (w 0x25944d88c211e7e 0xd64393872912d2 0xafc29c853d0916 0x1a5c1898b45065a) (w 0x34ac34283d70846 0x11e4798436786ce 0x8cc1b38f1c87af 0x242c06a4233824e)) (q (w 0x108e586886886cf 0xd9a34bc8d316ad 0x2c3443143678b7e 0x1d8641680d48d4b) (w 0x2bc42e685cb0c41 0x122c16688f30992 0x2174099852f000a 0x14fc17144c98a7e))) (q (q (w 0xb8c682865885c7 0x13241b3853f0a5e 0x24d45ab42e38466 0xc4429786590d0a) (w 0x8cc1b382e305be 0x171c2e58bc485c7 0x325406a45cb81aa 0xdf440a87630f36)) (q (w 0x24fc06a47698916 0x220e038815690e3 0x172e24585bb0b95 0x3544eac52f1269) (w 0xa843b049db8466 0x172c26489db0d0a 0xf6a264c23305c6 0x1da443843db8622))))))))) (q (q (q (q (q (q (q (q (w 0x172c25083d307b6 0x8ce11982e30992 0x2db2171c33509d1 0x209a1edca2d157e) (w 0x3de2264c8211c32 0x17bc54842338466 0x11d400845cb8be6 0x33242ca476988f6)) (q (w 0x2dc35b872c90e3 0x2a4652386c493b7 0x160a0cfc6d5033d 0xa9c73146d58cde) (w 0x2d1632e89e09643 0x2ab25abc1331d75 0x26ae09989ab0c3a 0x2db61e182211695))) (q (q (w 0x3cea5b9c2bf19f1 0x174e1d78b230ba6 0x2c8e40b80e91071 0x2f161af8f2f0e59) (w 0x1c9215bc2b7046d 0x5aa5fcc4731376 0xa1c6484cd18112 0x27ec33f8c790cc6)) (q (w 0x1a1428d8bdb068a 0x5bc5b1820293f7 0x18a43fd82ff14ca 0x20ea648c3131a5a) (w 0x3ce2682c81901d2 0x130c6488d078a7e 0x34ac11980d713f6 0x188c32849fb824e)))) (q (q (q (w 0x19fc2bd868517b6 0x1a1428d834518f2 0x2ea61088ba89923 0x386002848b01c1) (w 0x8cc06b8c911a0d 0x32464fd81271a56 0xafc1088bd706bd 0x2eb25ebc8af1212)) (q (w 0x184758886d057e 0x48409d816f02da 0x26c479f80e0975b 0xd7c393872912ca) (w 0x213479382bf0886 0x122c5d68ba9128e 0x145c5eb8f1d01ae 0x75c2bd86770a0e))) (q (q (w 0x188c3148cdf05fe 0x34b432c8e9f170a 0x35c4fd8c910626 0x49c69586850466) (w 0x49e07a884c81c3 0x122e46780f51095 0x2ce40db8b111be1 0x5ba4fdc3450a36)) (q (w 0x3847aa47fb8ff6 0x2c461a0871881c3 0x358a5d4c5cf12f1 0x1cac4b489650d92) (w 0x1d840704bad8e4e 0x1d8407786968ec3 0x3e3234bc0e10466 0x188c07a80d51d7a))))) (q (q (q (q (w 0xa8469689f90b76 0x8cc69585450d0a 0x1a5e0708697062a 0xc4416f89d505f1) (w 0x132217cc0e10d2e 0x8cc1b38a110542 0x1a5c188899f0a8a 0x8ce07082f90d0a)) (q (w 0x36b41be8cd70f45 0x3542e48947127e 0x267c50b8f690466 0xc4425082f90d0a) (w 0x1c0a06ac0e10d2e 0x7ba070c2bb0562 0x3547bc41ef9506 0xfa4216839c81ab))) (q (q (w 0x3560cd80d48467 0x39f217cc3c306dd 0x21a212bc257065e 0x4844c243679082) (w 0x1d40ef86a28993 0x280c4af8a628d2f 0x79c3f946a383be 0x380a3b0c9af05da)) (q (w 0x1a1432849af9406 0x19bc01c8d2493ab 0x19442c08ee7050e 0x330a4fcc38f14e6) (w 0x125c4fe4a118746 0xe42604a63820a 0x32461cc87dd17af 0xd7a661c0d510c9)))) (q (q (q (w 0x29ca134c35b04d2 0x81a66bc5630b5e 0x147440f4207850e 0x119c3044cdf8a16) (w 0x202e12e880a9a0f 0x34462b181f70fb9 0x3536289851b1089 0x358e31587051119)) (q (w 0xd7a3b0cf3b0ec1 0x35de19883371e0a 0x36b619883370e01 0x14e420585d91a0d) (w 0x373e0998d829a0f 0x19142f68eab1855 0x9b4099898d1c82 0x100a136c13312d2))) (q (q (w 0x18e44ea4deb8902 0x388623c8c809c07 0x25dc36289691309 0x27547394e298266) (w 0x38a446b86390b6a 0xafc59e4e4392a2 0x390c71488a90266 0x390e20e89e09c53)) (q (w 0x1f5457888411025 0x20c4727c645059a 0xccc15d84e89cc7 0x38a4731881a9cdb) (w 0x39f62da83169cc7 0x3544118c4b13aa 0x398c73fc9a30c72 0x196c7ba4e299c52)))))) (q (q (q (q (q (w 0xf32731c6230c56 0x169c2d18455002e 0x198425f8169072a 0x158c311862d0cc6) (w 0x22b44c14e838b62 0x22b629089fd0982 0x106c00b801b06d9 0x21921cac399072a)) (q (w 0x22243ec4e898a7e 0x1ae43c848899b76 0x373c7aa46b9816e 0xa401385729b9f) (w 0xb4c72b88cf16ba 0x3d9c29c85b10c3a 0xeac184830d1842 0x257c4c6826d0a7a))) (q (q (w 0x1f2c3e48c2b15e2 0x142c586410faa 0xeae11381331b02 0x14bc46685131111) (w 0x232406b83ab118e 0x22a21d5c87d01aa 0x235c1d5857397fa 0xeae714831b1b9e)) (q (w 0x22263428dc71189 0x38a406b83ab1ec2 0x35474443ab8a5e 0x19472b43ab8756) (w 0x28f651e801a9b03 0x2bc41668c4d10d1 0x38a663f867a9b9f 0x348e3208d231581)))) (q (q (q (w 0x4f415f82b11cad 0x1cc44c283591546 0xe8c446413d95e2 0x316c11482189d3f) (w 0x3ec19a8a2505ce 0x1a3c34986bb0dca 0x1f244c68711000a 0x1f545788aa3059a)) (q (w 0x1aec07d42298c8a 0x206a07dc0050d1e 0x177478041898312 0xab423386130c22) (w 0xeac0c442ad9612 0x6261d588311026 0x6260c483ab1cfd 0x177615f82c30fe9))) (q (q (w 0x17a35dc0670d35 0x17e1e485ab08b2 0x20d222cce2f0039 0x1f54388853f1c5e) (w 0x4347aa8e2f8c8a 0x3aae0c48e7f81ae 0x2862756c98710c1 0x2f52478ceb111e2)) (q (w 0x5ac0e081bd1472 0x10dc4284bd5811e 0x87c041805f002e 0x1cc45788bd51d5a) (w 0x34bc28986450faa 0x125c318862d0c4e 0x17e0c487cf092a 0x21cc4e782c30f8d))))) (q (q (q (q (w 0x2f560e081bd101a 0x2f540b5808f1eed 0x3aac3e7849700be 0x17e0c48319044e) (w 0x10407880df0451 0x2bc44c38861106a 0x3543228e2f0faa 0xec206fc14d0b16)) (q (w 0x37c47d885312fe 0x5bc24b8a5d037a 0x39fc3e78d2f02da 0x17e495818900be) (w 0x23ec32289f308b1 0x8a61668aaa81bf 0x35c0868e2f10a6 0x130c0a543b18242))) (q (q (w 0x6241d887cf092e 0x10b422980168297 0x15544c388f088b3 0x3d5432287d515e2) (w 0x16c02c85ab08b2 0x189c31884950296 0x144c1d887cf1a5e 0x17e495805f0312)) (q (w 0x4346c583351091 0x3c409e414b81ae 0x4dc38883351b16 0x4f2078caf1130a) (w 0xb346c582e7004e 0x2bc44c281370e22 0x398c2bc84be826f 0x19ec33f8b490c5a)))) (q (q (q (w 0x28642908137065a 0x8240a580f11092 0x142c58aa30d16 0x263457889870e22) (w 0x24e432287d50f92 0x17e0c4805f119a 0x18b4078c39f11bd 0x16b42ad8f8d0652)) (q (w 0x1a1457c811102ca 0x222462589d50a26 0x1640b541378c72 0xf240558b4b00fa) (w 0x1e547378e771672 0x18b401b84391bb6 0x38cc53184c11c6e 0x43429081b1036e))) (q (q (w 0xde19683351092 0x1ce202cc31511e9 0xafc1af872712d2 0x4dc4668059116a) (w 0x3a2402cc18900be 0x175c5a9405f81aa 0xcd46a685568157 0x52e4df8ef2827b)) (q (w 0x19620d8c2cd1de5 0x125425c43b19976 0x281a478c50b097f 0x25fe166813301ce) (w 0x12e24dfc09904a1 0x189c33b8d931a16 0x2b141f249f38c46 0xc2c30d8870940f))))))) (q (q (q (q (q (q (w 0xc4c1d84871955a 0x26ac30f88708763 0x26ae31684b890e3 0x15d252ec2111775) (w 0xd9a2bac1e10702 0xb3432387d515e2 0x142c28e8e6e86cf 0x144c6c980f09557)) (q (w 0x2ab61698e5a81e3 0x844438c13310e1 0x8441d48870958b 0x8841e485aa90e3) (w 0x11d42a94b538bf2 0x2f56064811c9777 0x168265dc871121d 0x11ec2a94d8b88a6))) (q (q (w 0x2be35a80ae9c5f 0x237a078c62d01e1 0x19ec68586b58c5a 0xbd408d8e339ada) (w 0x2bde15e8af69c6f 0x3c2731c5131c6d 0x39de28985d10652 0x1f3a73fc62313a9)) (q (w 0x1ad2712c5131c4a 0x144c6b6867b0af2 0x3aae20d83709d13 0x144c33d8e891cfd) (w 0x3a2660c889e9cff 0x3ab628986230c4e 0x156c44f83f30d69 0x36c21f9c51316e2)))) (q (q (q (w 0x1ad609d88410c3e 0x15225b8cdad06b5 0x3ac62328db189f2 0x2dc4154c2a906bd) (w 0x26ae4d5867a9d7b 0x21f2765cb53002d 0x2ff445a4cbd997a 0x3bae1de83fe9dcf)) (q (w 0x14026d8c46b1b61 0x2ce46ed45019cb2 0x1a46044e598a42 0x33162ed8cc49813) (w 0xace19b82b306c1 0x1302778c5af0805 0x158c2e14ef3821a 0x175c0eb85870b12))) (q (q (w 0x2e9c309823706ea 0x3c061e982c100e6 0x11f623e84771e61 0x1c7c6bbcd7706b5) (w 0x26c2de84029e0b 0x39843dd4f19871e 0x3c00a81cf03a2 0x18c41c64e618032)) (q (w 0x3cbe6d88f049e57 0x11b462445278a4e 0xd762de835c9e73 0x131630d84c50b21) (w 0x29ca79fcc330b01 0xac2b74f518b7a 0xe3c17c83fe9ebf 0x73c688809b01a2))))) (q (q (q (q (w 0x3cac60c42f999ae 0xffc22883d1002e 0xe3c04d8f1911e2 0x3da600883709e57) (w 0x335c17c81f50311 0x20ac52e88289eeb 0x36b27bbc8211032 0x44c4624f798d36)) (q (w 0x3e7613e83609ef7 0x2d26d5c5ef1b55 0x14fc4364fa98222 0x3ec64e08dac9f5b) (w 0x1a0c30a84c70b21 0x28b42f78e411f6b 0x3ede32487c9131a 0x2ec23c9c11b0f25))) (q (q (w 0x1ac6574fb98576 0x3eee4e08b70995f 0x6fc77c4fbd82a2 0x26142f78fb49f7f) (w 0x263451687d515e2 0x36aa7dac6430f92 0x19226d5ca2d131a 0xb3c12b4fc19856)) (q (w 0xccc6f38bb084af 0x35c4bb4de78576 0x18d447482fc9f87 0x3eb27e2c99d061e) (w 0xb044a44fb79f6e 0x3b9e7a68ee69293 0x23327e3c33111d9 0x2a7a1b3cf4d06ce)))) (q (q (q (w 0x2bc442088ed0596 0xc3c43486430faa 0x3ef254fcf4d0226 0x4cc0aa8f5b1d5e) (w 0x24d44738a9f104e 0x1b3c57887311dce 0x190c3e489650faa 0x28ba54fcf4d06ce)) (q (w 0xd9c54f88490d16 0x23121b3cf4d0c7e 0x2a7e28986a301ae 0x3abe7db8f4d00b1) (w 0xf4773c8e90601 0x3d364ce86350226 0x34bc7a68d0b10a1 0x144c4ce862d0226))) (q (q (w 0xc02428c3671d5e 0x2a0a5f7c67d17de 0x21e23ecc7d91d96 0x2fbc19687d91c7a) (w 0x18c424a88510716 0x34bc313862d0c6a 0x144c7db8113133a 0x2062428c3671d5e)) (q (w 0x19243ea87311586 0x3edc13688511c7b 0x18fc2e286490f92 0x2704354869a9d97) (w 0xe2c3ec8bee8d53 0x18b431a8631092a 0x144c3e78d2f0c4e 0x21e46068bee8fb3)))))) (q (q (q (q (q (w 0x1f6431686350716 0x3f0c28987cf1a5e 0x19243ea87310d9e 0x21447578fb71c7a) (w 0x39623ecc3671d96 0x144c7e248518c5a 0x1f6475783671026 0x44c40949c18a7e)) (q (w 0x2706757853f1382 0x1b941ac82bb0df1 0xa5c1208219065a 0x13416582d30b92) (w 0x3f0418683091c82 0x3edc2c5813304da 0x1cc43ec82271d5e 0x1f244c687d515e2))) (q (q (w 0x2542120c9c10c92 0x270412087d981ae 0x27063388d1c8483 0x19f207dc0c701f5) (w 0x347631786351baa 0x19f42bfc57f0601 0x314c68e82fc9bab 0x34761cc858698a7)) (q (w 0x2d4e1b68b531505 0xcb45a98a5710f1 0x19243ea87311baa 0x125c24a8399072a) (w 0x34bc313862d0c6a 0x144c2b18113133a 0xc744748c5296a7 0x3abc5a985130c7e)))) (q (q (q (w 0x314e7db824106ce 0x38f268ec1fd1a39 0x9047db8eaf16a6 0x1f6662987d906ce) (w 0xdc41ca821f107d 0x34bc3138497092a 0x16c468885630f9e 0x20fe18781131e5a)) (q (w 0x1f7c4ba829f0499 0x299a4bac16904de 0x16c41968f1f04da 0xb5c4ba836c96a7) (w 0x37524bac62905b2 0x144c2618e8316a6 0x38344ba8367107e 0x34447b58eaf03ea))) (q (q (w 0x9042b187d90b62 0x71c72349759f6e 0x1b9410c830d098e 0x23b419b83310df2) (w 0x2bc43a683410dae 0x19243ea87d30fa2 0x104113882d1022 0x38341ba858b12a2)) (q (w 0x4641b6800501ae 0x38346888975020e 0x158c0fa85830bae 0x1f64757883f0b62) (w 0x71e7db824106ce 0x205c324826d0f91 0x3abc41f85b1038e 0x3edc12083670fb2))))) (q (q (q (q (w 0xf0c1fc41c79a4e 0x23c408383711b2e 0xd9c2898d251aca 0x3dd42f18eaf03fa) (w 0xe3c2d781cf0b02 0x9042b181c719ae 0xcd424141c79f6e 0x1eaa136c1df0483)) (q (w 0xa7652e8211053a 0xd9e3b78faf1ce5 0x1f66398869b1d79 0x144c41fce770aa5) (w 0x250c14e88be92a3 0xd9c0e389510d0a 0x27cc2e089d4853b 0xa744a589758d0a))) (q (q (w 0xa761b38513038e 0x71c14e8975121d 0x235a14ec3670a26 0xd9c289829d12ea) (w 0xec440c429d838e 0x377434d4367917e 0x19c3988af11d7a 0x297466c87ab00da)) (q (w 0x23e41d482bf0422 0x214c45f8943129e 0x3dda4f9ca2f038e 0xec40e3836717f6) (w 0x33241844367853a 0x1dba262c61f098a 0xa744f98367158a 0x15b477e43678752)))) (q (q (q (w 0x1d343d9823107ba 0x1eac3d48a2d0dee 0xafc1d4821114ba 0x24e44a188bf08da) (w 0x19cc25d456d838e 0xc4c4d3862713a2 0x2b144d149f38226 0x17042b6876f13e6)) (q (w 0x2dd414e83a906ce 0x32ec41843679e2e 0x71c45f894b1ef6 0x23122b6c29d06ce) (w 0x15b4625876f9cc6 0x2ef214ec367053a 0x175c1ac8683065a 0x1cc43d987e50c16))) (q (q (w 0x3e3c3d58a2d0f4e 0x22fc4a582bf0bde 0xa74342890f1286 0xa760e383670a26) (w 0x71c49c81c71b4d 0xafc5f88be086cf 0xd045938abf08da 0x268e19a814a8adb)) (q (w 0x28bc0c4810d1159 0x27ce0368236915b 0x2d5a52ec2cd1345 0xafc7d5882700ea) (w 0x29744664ac5916a 0x22b44248ac50762 0x14bc45a82bf1262 0x300a456c29d06ce)))))))) (q (q (q (q (q (q (q (w 0x37a431a8b95030a 0x23aa52ec1130606 0x267426086351a8a 0x44c52e83430ce6) (w 0xa7431c865700b2 0x286202cc367115a 0x52c19a80370a7e 0x16418988cd059a)) (q (w 0x22d415f8931053a 0xafc5ab403786ce 0xdc41388b500ea 0x10dc5f74037920a) (w 0x130431686351bb6 0x148408c8345183e 0xf745bd8e6a80b3 0x1bbc3a387b51566))) (q (q (w 0x14bc01b434388da 0x398c09b8188806f 0xa743428c4b1112 0x10d42f44037806e) (w 0x71c01b8f54826f 0xd9e1bc89e0853b 0x22261df85b70b4d 0xdf46a4861f1425)) (q (w 0xdf464a48ad83be 0x297624484d69427 0x2362562c5b30b41 0x82c77d4b538626) (w 0x2614090875096af 0x21544978c571242 0x261c3948a03059a 0x1f6c1ac872712d2)))) (q (q (q (w 0x23045a982bf10ea 0x3ea425c4b53862a 0x3d45254b758982 0x75c2ae858296f7) (w 0x2afc3d382310b26 0x2fbe10a8f94977b 0x1d562d187550b41 0x61a5f8c62514fd)) (q (w 0x33606683270346 0x105c2424bfb8cf6 0x35942e84c038822 0x125428386611806) (w 0x183a60fc91f1807 0x17bc161835f1f12 0x3b8431d8801124e 0x175c22e8df30ba2))) (q (q (w 0x541374c538cee 0x18f476f83cf054a 0xa9620b8007099e 0x32ee3308411113d) (w 0x198433d832d1601 0x9ac0c34d258a0e 0xd24179816e9bab 0x392c19385850342)) (q (w 0xfb41f7867b0ba2 0x1344267862507d2 0x104424c8d9117f6 0x155c0de85530cc2) (w 0x4ac63942f38a0e 0x12040e1855687d3 0x34cc33f43ef8aa6 0x155c1f781a30c82))))) (q (q (q (q (w 0x120440385ef08ba 0x364471582f30aa6 0x154c2408d251002 0xf3a692c0d50a0e) (w 0x3340c384cf0026 0x31da066c67b064e 0x105c61e4d339af2 0x141c2ab85530822)) (q (w 0x38ec6c84c3d9a4a 0x35e628386610aae 0x209442380e907d1 0x1a6eec0d510ce) (w 0x336066863d17f6 0x12140df8ddd1b22 0x104420b8d25187a 0x141c2ab85530cc2))) (q (q (w 0x198420b80cc97f7 0x35e46c885070aae 0x182465187be819b 0x17a46e389270bde) (w 0x19dc19685d70512 0x1044066892d0cf6 0x141c2a9845d0cc2 0x314a2f4cbfb01aa)) (q (w 0x68c0e14c3d8902 0x30f44968d910cf6 0x155c33085e90902 0x2fec06a85070aa6) (w 0x30f4179892c8bd3 0x2fec06a85530cc2 0x70424285070bd2 0x155c20884170bd2)))) (q (q (q (w 0x682179c5070aa6 0x12543e784ed064e 0x244a0d0c5070cc2 0x6842f4c8650a7e) (w 0x155c33080cd0cf6 0x1cb2066c2f30a0e 0xd8445881a1893e 0x70c1a482c3159a)) (q (w 0x68c196888b0ffe 0x11742ab84ed064e 0x174417984811806 0x154c06684111c96) (w 0x141c33b85d70cf6 0x2c043ff41a38cc2 0x189c7708c1f065a 0x198433d85d10346))) (q (q (w 0x154c06684811806 0x233a066c2f30a0e 0x18da0d1caeb1552 0x3752179c1d303aa) (w 0x35446543498032 0x3543bb449f9192 0xee42664aa9838e 0x2c064af8c76959b)) (q (w 0x68a5fdc37d18ed 0x68e4d8895f0d46 0x1a8e38e8a79115d 0x223c53cc0d51115) (w 0x328406a8c809807 0x133431885aa983f 0x5c1e74c3d8c7a 0xdb475f4c5388a2)))))) (q (q (q (q (q (w 0x320400b801b0836 0x327a63bc47f1c92 0x942574c9f80ea 0x1e4436780ed02ae) (w 0x542692c7871362 0x15c26bcc1550042 0x35e434f41e583ca 0x1cac4b486c91846)) (q (w 0x10c6364dd58e4e 0x3486690815102ae 0x9326eec68b0cfd 0x7de0fb85850066) (w 0x18e42b185ad0b41 0x188c31684d09bd3 0x10c01283689c1b 0x5440ab84af0952))) (q (q (w 0x19146be8c649c77 0x11472d4d7d944a 0xc346bc815505a6 0x308c3678d7d0612) (w 0x38f632287d515e2 0x1332723c99b18b5 0x1332724c6290c6a 0x72725c36f06e2)) (q (w 0x1dfc34283351e86 0xafc1be87d69cb3 0x1ddc63b8ed28faf 0x1eec0e08c6b0fae) (w 0x33472c883700e6 0x1d6415f877f0d0a 0x3c023ebc75b062a 0x1ebc2ef483788e2)))) (q (q (q (w 0x11ac6034e598e06 0x301e2d6858488d7 0x29b615e807314d9 0x22a272dcbff1165) (w 0x232457588c71dee 0x22b430d88149cc7 0x232c0e3849e9ce7 0x312c6f08c029d07)) (q (w 0x1cec4d086f89807 0x17bc3c743b38766 0x7540e88b9c9343 0x74c12f834c973b) (w 0x26821a6c26b039e 0x3c00c8315154a 0x2682757c1d5002a 0x5400780191792))) (q (q (w 0x1fa45d449a19d5e 0x3abe38c8af10f4e 0x1e3c75ec2111bfe 0x75418987b1154a) (w 0x3c31d818d0eb2 0x32f2765c019002a 0x1eac3d087311526 0x1e3c6058211057e)) (q (w 0x3b2c74e8bc90eb6 0x3c00c818d0eb2 0x1e864d0863b002a 0x268615382c31cc1) (w 0x225c3c385e716ed 0x11b42448df90a92 0x7444982f309ee 0x19c433980d70ff2))))) (q (q (q (q (w 0xbfc5c38de10cda 0x6418988a105f6 0x73c00a800f03a6 0x282c38c45e78c76) (w 0x1e3c6ff82bf0bde 0x642dd8b850eb2 0x3a92336c015001e 0x29043d984cf145a)) (q (w 0x17044d085371cd6 0x1d74261858b0bde 0x5400780190eb6 0x2a4e2ec8cca9343) (w 0xdf41a1895f0aee 0xd0e41c8e351116 0xebc0a589a31e76 0x16d43ac82bf03be))) (q (q (w 0x19b43ad89a11136 0x7546f086571126 0xb3431d889d1102 0x543ae85e70f62) (w 0x224a336c019001e 0x226c19a8f3b0686 0xebc754814b0fae 0x22040ea856703be)) (q (w 0x1ec4166863b113a 0xc543ac82bf0bce 0xd0e00c8015001e 0x9940e88eff1695) (w 0x37fc58885988faf 0x11b43eb878f0bde 0x1f5e00a800f0032 0xd0411a83d90b2d)))) (q (q (q (w 0x37fc38c8abf0f4e 0x371c3c785ef0422 0x225c3eb88930d0a 0x179c3d882bf0686) (w 0x5400783150eb2 0x1d74453866d0032 0x5400780190f42 0xd3406a87f88687)) (q (w 0x540e9831305fe 0xd361a1888f039e 0xc54601852f1125 0x228c4538343111e) (w 0xf6475e875887b3 0x541a687b10bde 0x205c4518019001e 0xc542da8a1a869b))) (q (q (w 0x7540e88015076a 0x7442d9873487b3 0x179e31c826503aa 0x19b62d687051695) (w 0x3543bb85e7006e 0x226c31c83d9114e 0x228c1a1888f069a 0x205c13281d503a2)) (q (w 0xd0e00a800f0032 0x73c04a8aef0499 0x1eec3ea873103a2 0x643e883411452) (w 0x1d621a6c015001e 0x1f54398834d1586 0x190400a8019001e 0x1e0431e85a30bda))))))) (q (q (q (q (w 0x7540e888a71552 0x6400a800f0eba 0x109c37d434d9136 0x179e55488a687b3) (w 0x5400786fb911e 0x31443d847058032 0x14740c28b8f01ae 0x229c71a8cef003a)) (q (w 0x6400787770926 0x27fc3ac47a1802a 0x1f5e44b85b10b0e 0x11b430980ab07b9) (w 0x642d88759057e 0x7540e78015001e 0x2ac589875a8157 0x1d3400a800f0032))) (q (q (w 0x19143e883410fa6 0x167e2cf85428157 0x11741198b0f0fad 0x640de851b0aaa) (w 0x7540e78015001e 0x106a119c4a10746 0x3f1c72382731c86 0x61c51288ed1b22)) (q (w 0x150429d8233003a 0x9ac00a800f0032 0x2bc41e2889d1102 0xd043e9874d0faa) (w 0x2ac44986450fa2 0xf143d083a3114e 0x1c1444d863d173a 0x54007875d069a)))) (q (q (w 0x3902055c8590032 0x2162119c4cf0242 0x263411947058a6e 0xd342cd86490f92) (w 0x1bec00a80ab0bda 0x2ae00a800f0032 0x18f44448bfd0eb1 0x7444538aa90f02)) (w 0x54007801903aa 0x55c0ab1136 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,135254628819094),(4,6287759922767895750000867054501892),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(26,98967322140813),(27,76473745596111829108850775),(29,70126147164364328548991125),(37,1612345298024325127),(44,1139536064345972893),(47,1139537711398125655),(49,1261055727171215367),(60,21761550277852453192908804),(61,178283314408939000453610389508),(81,1121523314164293729),(82,9335065910730336477337),(84,544759511306622050728527675525),(85,89620466311270),(87,14610172612438741082118),(88,4422080338314117699579800034803847),(90,70126147096801536703266948),(94,62870489056614781230874760),(102,140754468741339),(104,1031441426146336915),(105,117661972979867),(106,16979255381),(111,74959156857857227945844756),(112,224857241894961),(120,76473819383094721889534152),(124,15717068780756244143063044),(125,25388475337674377253666820),(145,1261054626988498963),(147,8486204891529061244949),(148,119996218156275477900419097),(155,77380587575316033448673452),(158,77380587521235446940540981),(163,14362542231),(164,3449191),(165,3726512548007385628713),(180,1040433780048076967),(188,2150128559605231334346751075393563),(190,20804984882),(194,117112082899092),(196,1139537711398584407),(197,7416419867933875028103),(198,1121531560635736217),(205,8120885333),(206,85837127758382136922685460),(207,11843224059474545426452),(208,176478864670761),(209,4650053865078822266838451034747114999890911252),(215,66498963579883003948712076),(216,1387164214594281513),(227,139102516093015),(228,1040449724912705683),(229,8120606758),(230,7416352313939464470676),(242,13134568224772871004165),(244,10773132750418941878276),(245,10773348923201055662084),(246,732948758642256658406993625092),(247,76471347307691621823561876),(251,70126147164344535259332741),(255,810742502202318980),(256,1026924631305814181),(257,1026915284316102788),(258,1026919682362613892),(259,1067478468093321348),(268,10847144907794660253702),(273,138548129177641),(274,126455716831366),(276,3557007382),(279,28134854398303107606191469139650165886612687364102),(281,1720493268444061806),(285,66497856775238581711151237),(288,29140413874205),(299,762601289780520574314646487046),(301,9187325324955051303045),(305,1031445275242373253),(308,222122824515637),(310,454892702778335261),(311,102266259734690),(316,32988905783313),(321,851279296895164548),(328,10551758312384208519190),(329,1612459097813557295),(330,170427658133519),(332,15680227885003563122702),(333,1121531562514907305),(334,9335079439123485098071),(336,1153058409375146137),(338,39548975254679117129005868465618337934),(340,21475221545),(341,614066622311299973877240742008),(342,8032745358954830512807285652668457),(345,175924880678941),(346,32946918338681888840368172),(347,29319144656560684773179400),(348,1013430876397314193),(356,262463237855265752722788368388),(360,169330495365149),(366,102266662445202),(368,8486204891529061244976),(369,29140279599124),(377,137455463973027),(380,70126220964851972092272793),(399,29059686441),(401,8560320691627848442054),(402,15385134029617613914138),(404,1153060607123661005),(413,6789217066326523355284),(415,1139514621251829917),(416,3481969),(417,10939727896),(420,10940022939),(421,138551150149788),(423,210563859578928),(425,191),(426,7416419879479216906373),(430,76473007604735746594119816),(433,1153058408234295449),(435,17614319690372887953074616395503091756),(436,32039670540121858879045636),(437,224307217989731),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(441,124804368744580),(450,27716960366),(452,2150145887743171664255145149112326),(454,9335097462319832735945),(458,1031444175731146949),(461,1026937276964864197),(462,954875284611965060),(463,1026932878649892996),(464,1026937276964839556),(466,611612505554079163135789801636),(469,9335092931777203462169),(471,55528894357545),(472,9445854479156642119833),(473,68623545430763532482942797926604521478),(474,616563963369094323334083297414),(475,12027736550504854511622),(483,1013427028240867476),(486,963883583378350214),(487,1035941177416278150),(488,1035945575865442438),(491,68010121075103512023670824),(492,1477231810236194886),(493,15681592505930850148393),(495,117653515739159),(500,66522534060052),(503,9445746396615218004120),(505,633901773269415008816697254048),(515,8120885315),(516,120960574455955),(517,15053020595190753755202),(519,923326993851793540),(521,544964694721667089),(522,932334193106534532),(524,986377388634980484),(525,119860593524899),(529,1008859098793811993),(530,32987026718728),(532,123324010841229073163264048),(538,1153060606586691772),(548,1612345298024800335),(556,1076480171736342663),(559,1477234009393668164),(561,193520556802127),(565,1657385142790660173),(574,8043721778971679006760),(577,32988906012708),(581,8412526031313100775445),(584,14647120165776485146642),(591,1139528367697461300),(607,120960977641668),(610,495452589698736150),(612,20804984885),(615,14430027926),(618,118211393167510),(628,32988905996308),(629,118210788794503),(640,262471399174598936929398964252),(659,871606505633623524487230668829),(688,1445702215133593620),(690,15436906723),(693,102762421355449467036540948),(694,15680187379546696523784),(697,98967321780276),(698,13134536697924534214661),(703,71637304308265030409142420),(716,202317522141225),(717,1076488417469587590),(718,2150165702038314504837535380291612),(719,262472305868972655100534734878),(722,1071984270166769830),(724,1031423831812808851),(741,4095501482570561929220),(743,1612356293946564646),(744,9445872513899271258321),(745,6003855716497035136342498396487684),(746,1032498819066746063026261762121),(750,11275468849),(751,1639370194458083372),(754,71637304344289428509073540),(755,6014296167251048341591),(756,14363033684),(757,138554371571884),(765,16040902862),(766,16040902830),(767,16040706222),(768,131407076245678),(774,109958075646019),(784,1945622115810689074),(818,9076816018191838306482),(819,138555311210682),(822,75264709109552354396848294),(832,486445391383273513),(839,1751936540138848260),(840,14361501719),(841,1769950938648330244),(842,9445872500153832145056),(843,30528070408622419048865812),(844,1751958533056086060),(845,1823994134176776196),(846,3318039),(847,1842008532686258180),(848,959366236768223379),(849,7379454317793766481929),(850,900766659550552089),(851,810733705034899477),(852,1002816059322052934992117514246),(853,59378997100592),(854,14227873876),(855,74659618875321500420219049),(856,3350793),(857,7674750867053080682629),(858,12618969118932506058783),(859,3481873),(860,13023761630398553096200),(861,122406432757876082136391684),(863,13134536690778379984932),(864,2547760),(865,3350807),(868,3449113),(870,3514649),(871,3547417),(872,762659319474213650280250245124),(873,3318043),(874,77682819007702244307738788),(875,24696946735),(876,3547423),(878,3219749),(879,3252517),(881,3350821),(883,3252519),(885,3350823),(886,463926290513469460),(888,2433072),(889,163279154626568),(891,3547433),(892,1769972931565568044),(894,391839557940879368),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(898,1335393),(900,187468410421256),(901,270245117452124180),(904,3547445),(905,175925887311889),(907,3449143),(910,756683907134595081),(911,14942340130748496445506),(912,32038784983802034472189980),(913,3350845),(914,2621457),(920,3547457),(921,3252551),(922,9076843046387410387110),(923,202317387923473),(924,1396239036230328373),(926,3285319),(927,3318087),(928,3318109),(932,56494339993988603185526910993064755220),(933,12081062043),(934,3514697),(936,136903627808918),(937,837766848812695697),(938,74357719601440902301991080),(939,3318111),(940,756685010740740136),(941,1026900988382969956),(942,900800198816596040),(944,8194856082979735404881305390972934),(946,3514709),(948,1013429776953188485),(949,419244493120719170420333786172812253347846),(950,4058747614811979849750),(951,633901773084934050682777313461),(952,9335065932723052249140),(953,4058770141607484588068),(954,123709889429532),(955,954843394345042004),(959,138548264091780),(960,963850593599782998),(966,66526963794000),(967,1035908187637710950),(969,64381978300462753186365464),(970,1008886589873487968),(972,15385071001765033975876),(973,3481957),(978,900803498022150168),(979,3481959),(982,32946918338680239438708780),(984,810728206269186100),(988,495449291499372592),(989,657604719426961424),(992,1860053722890649650),(993,9445746396615687774361),(994,8120664112),(995,391842307860848669),(998,1121514518205604009),(999,1139534415078768788),(1004,1072088112990513986994280906756),(1005,138548934582325),(1006,8560320698775009263749),(1007,9076843046387410083975),(1016,1139534415213011092),(1017,51177427936563469212387987540404125700),(1020,815235655193903188),(1021,564556275180358766081812381844),(1029,4706083583113257596556229586518148),(1034,12544240880419607224340),(1038,68008866444275232283885589),(1039,1117012568181407864),(1047,119989023840511190087385094),(1051,7464738912279247193432719708463121),(1054,77380587539282836839481501),(1055,77380587534781989078606024),(1056,170430141186079),(1064,626466576509383791248390987924),(1067,9445872513899338244253),(1071,233653469503536),(1072,80273342496798),(1080,463918595274252313),(1083,9224493560170953719986),(1085,1837528577592639554),(1087,138554371571901),(1089,1261048029516038161),(1090,1026937826452086931),(1094,1720513061868585126),(1096,1878056575655616589),(1098,60479716868155),(1100,9150490359409638965264),(1103,9445872513899271258316),(1104,1153058408234393753),(1106,74960817064825511073480744),(1110,30528992889953937791459348),(1118,24696709168),(1122,9445872501804441968788),(1130,186923084324932),(1133,1071983720276877513),(1134,123314344747336099095494722),(1135,1139534415078768836),(1136,136903627808903),(1138,66524480446484),(1140,1548409),(1141,7859141737249454194841),(1142,991292),(1144,139102919499972),(1145,170430141210649),(1146,136904701313193),(1147,7859069664260307075112),(1149,1116972980930379896),(1151,8120606749),(1158,262463237744553761984097738756),(1166,1585320400853270605),(1173,12080308276),(1179,262472305979671133941301526556),(1184,153933305774099),(1188,1333088032106160145),(1192,9445872501804441968840),(1194,1013430875927552145),(1196,626473226892776360600414953525),(1197,2892057),(1198,6936804533563372576901),(1199,3416421),(1200,3023205),(1201,1387155418501259289),(1202,3383639),(1203,26297162171447533185081369),(1204,3383607),(1205,170975736021012),(1206,29138736037908),(1207,46732801155094),(1208,1540278906014556182),(1209,12101501001654058950673),(1210,5132066193385084093205220173611176),(1211,153937466564628),(1212,25636585575),(1213,1013430876196380832),(1214,1265559329550417945),(1215,391846156487073817),(1216,26390359646216),(1217,9445872506202152935572),(1218,20804182038),(1219,170430141210655),(1220,25636487219),(1221,3578997151558109700116),(1222,3383679),(1223,10330559503190271901704),(1224,959382182841196677),(1225,270242367599198216),(1226,1153060609405583580),(1227,1612349146651205702),(1228,3416349),(1229,3137657),(1230,990909030104211609),(1231,1153058407294894249),(1233,3726481021160592318493),(1234,95668787273862),(1235,1121531562716209305),(1236,833250051756556328),(1237,9445872497405590012092),(1238,9335178538108174434461),(1239,15385071001762416369684),(1240,3416405),(1241,3579082728199984545812),(1242,8707894651363880632489),(1243,74357498236005668642955430),(1244,3514721),(1245,176478126571600),(1246,3221536790),(1247,70125113957525223174881425),(1248,636377653311096785366848798888),(1249,1040449725517078678),(1250,1013427028241260745),(1251,118210990096519),(1252,3137857),(1253,2629943),(1254,3355836454),(1255,6825997952935096811548),(1256,1112492474403037332),(1257,959379434061930644),(1258,1139547611433074913),(1259,169328347742228),(1260,3137905),(1261,11843170009681141792776),(1262,1134991228736798772),(1263,8560329696077853819015),(1264,262470492037476332793191841836),(1265,140754200223928),(1266,9445633786827888050248),(1267,1139511872942481555),(1268,959370087072440467),(1269,116553869893655),(1270,1121531560635859113),(1271,1153060607592718397),(1272,136904768676024),(1273,10920801280799883427845),(1274,66524010545172),(1275,120960709206164),(1276,42041886295825899222089921275677278376),(1277,626466576951970530033482834068),(1278,1139527817807241364),(1280,70126110207819738898301060),(1281,3416373),(1282,2693440830086247030804),(1283,2951807853050911178760),(1284,2793781),(1285,1914090321282146352),(1286,25692699239112873404039188),(1287,8560329699925943435414),(1288,1477290092405530632),(1289,1603340297994674249),(1290,3137584),(1291,77380439965325850861543593),(1292,725163659088871452),(1294,1153060607593250925),(1295,3449209),(1296,126455917699124),(1297,2629753),(1298,991280),(1299,1031445275377049801),(1300,202317522083857),(1301,8301741982433502462088),(1302,3383655),(1303,1153060607123431581),(1304,1139531666702352538),(1305,274853518764904977228000968708),(1306,1531270607113969684),(1307,24764170350),(1308,991249),(1309,9445872513899069612189),(1310,9224362942036186472595),(1311,968358042658701342),(1312,689133764974657566),(1313,1040445326731427912),(1314,4026941478),(1315,227052506890262),(1316,8560320698774472663204),(1317,32988906012692),(1318,4026966036),(1319,3557007380),(1320,3557007385),(1321,170426852696089),(1322,3449161),(1323,21475328041),(1324,1013430876330582176),(1325,828750302635261961),(1326,1108003719121911891),(1327,135254360367254),(1328,2547753),(1329,139102516387987),(1330,828761849185280148),(1331,3375164),(1332,21475328017),(1333,6789163015433608175749),(1334,328795760898637841),(1335,1261037034399662085),(1336,15717068780757343856017412),(1337,8560320698775009566884),(1338,3726679202636424093766),(1339,20871856238),(1340,139102449328215),(1341,2211032737889676653690553012207622),(1342,67077121998896),(1343,9298203974172413624516),(1344,76171071437359852419358856),(1345,1139514621721690274),(1346,3449129),(1347,169328817643556),(1348,30528513261094473547677716),(1349,176474166648857),(1350,851228161550262292),(1351,10201341976),(1352,154484739457046),(1353,14942353650345015255106),(1354,3440688),(1355,26391030841352),(1356,2695216),(1357,9335097462319832735908),(1358,3394583752915957235732),(1359,8458398706495831500836679918723113),(1360,1612459098283761702),(1361,20804182054),(1362,9187519004480523280552),(1363,5497566633712541106244),(1364,9334710100518767632471),(1365,9335061429123894853728),(1366,262463237486299344951694114820),(1367,11363577184513824161817),(1368,10920927384338228887560),(1369,10920927384338698674214),(1370,1531278304836354068),(1371,9335160511064878760114),(1372,140754200363239),(1373,16912228439),(1374,53332488560700),(1375,3481897),(1376,193520556802121),(1377,2621481),(1378,75264709141078651300290758),(1379,118211795779732),(1380,9298064320797154025604),(1381,12544222866021097775172),(1382,1108003719927685321),(1383,3407920),(1384,12544240884268099321929),(1385,180871340654600),(1386,1603340847750209572),(1387,1787965337157812228),(1388,6789217068525546537093),(1389,1445714860523782161),(1390,12080390196),(1391,32988905996310),(1392,117659019255848),(1393,14362091606),(1394,1753185),(1395,9076870067985173766183),(1396,12101392913613734617113),(1397,8412616116498780954676),(1398,1878122546353291284),(1399,2621617),(1400,3547447),(1401,981897982156111924),(1402,10920801280799883444249),(1403,228702445445137),(1404,1139547610426384585),(1405,1387155418031357977),(1406,1026930671908069381),(1407,3579082725450735714312),(1408,1878060425154437188),(1409,3579082728199514783764),(1410,1783483730447679532),(1411,20804755494),(1412,14610298737421724516418),(1413,486442092244631600),(1414,46732801204249),(1415,12101519022650443767878),(1418,16911638551),(1419,1135044011805704416),(1420,42041541452770861791971978035911262355),(1421,3579051200253008257044),(1422,3579051196404717559828),(1423,2531609),(1424,6789163017631221293095),(1425,734172511369601045),(1426,11275083816),(1427,3481929),(1428,53332488618032),(1429,12544222866021097381908),(1430,102767992528871503352709140),(1431,1771072098453726330888),(1432,391858252255797268),(1433,210027525554198),(1434,42041541452770861791971978035911262340),(1435,3394583760612538630164),(1436,71637267518359673010102420),(1437,153934379556871),(1438,26389956968468),(1439,153941627314198),(1440,1657385143259996197),(1441,136351858229289),(1442,304565289076457720656460890156),(1443,9445872477612233072813),(1444,633901773084911518938060529812),(1445,1121523316177813670),(1446,135254628819142),(1447,107606942186582415551791124),(1448,32040076413534073967386652),(1449,1135044007711441049),(1450,1121531562515046584),(1451,262463237744544753136515039236),(1452,414377897042878489),(1453,16040648878),(1454,32946955232168386186657838),(1455,262470492295739760873408970758),(1456,227069955784726),(1457,14362534021),(1458,4058770141607283261478),(1459,24093081710),(1460,226506777952304),(1461,6789217068524942598277),(1462,9187519006128850985095),(1463,1612356293946564678),(1464,1819630178432040989),(1465,6912548872),(1466,574473397349116151990498689177),(1468,1153045214363123869),(1469,382838957232504861),(1470,107598382897330015296585737),(1471,2064471),(1472,2064598),(1473,828750302635278469),(1474,136904701681848),(1475,9334881263145278742681),(1476,486428896494166033),(1477,238071984275478),(1478,6896653167013176954001666823831620),(1479,990910129817165977),(1480,846777897163235461),(1481,126458065182804),(1482,959382182505652377),(1483,1022420481855627428),(1484,1477220814515478536),(1485,1022418282630906004),(1487,968391031027835033),(1488,13577236034946177826844),(1489,8781690636508180562086),(1490,8449626707038779580580),(1491,12101424440460393652241),(1492,1720571877619720230),(1493,8449437547608159715461),(1494,1445703310819639303),(1495,1612349146651205670),(1496,202317388111920),(1497,77681785940469776760602760),(1498,564561413225786108994502443156),(1499,7220787912409933663549492291813412),(1500,66497856797758229383905413),(1501,1153045214430617801),(1502,8620608459376649271554172371935270),(1503,8560221605838372503688),(1504,1130533264211607716),(1505,1135032463845400645),(1506,7382859824),(1507,140754200363223),(1508,136904701452472),(1509,170430141087775),(1510,7859263343234412232836),(1511,633901773896644841369205645522),(1512,207265190248496),(1513,21475270685),(1514,6641530511650326749316),(1515,990909029164556421),(1516,11363649242107861958661),(1517,9335178538108174377117),(1518,1139527816062607517),(1519,102762421323924269040902169),(1520,1477234008990973960),(1521,3579051200253008257049),(1522,3394583752915957219336),(1523,99135643833552435346219033),(1524,2302000),(1525,26389956952072),(1526,1032498819066746063026261762116),(1527,549499634591768623),(1528,9298271529816292950212),(1529,77380587620352029118365877),(1530,15384967400829514850324),(1531,1787965337627713540),(1532,6510313489),(1533,13134568225872584286281),(1534,991273),(1535,8412530502476195242009),(1536,15053020599039849799746),(1537,1139547610023395491),(1538,1139540462862303411),(1539,9187519006130528878756),(1540,1261030437598470149),(1541,1612349146651205673),(1542,21476384809),(1543,24696938544),(1544,1603411766250340388),(1545,3023129),(1546,990910129817165981),(1547,7859209291242790887558),(1548,1139527817807634633),(1549,71335072983970160288530573),(1550,16643981409),(1551,9335034403677772824780),(1552,20804460563),(1553,20803952659),(1554,1531277205727518788),(1555,981897982156275784),(1556,3088432),(1557,207263780880409),(1558,414377897042845716),(1559,135255165690054),(1560,9334867750697129189524),(1561,202326045212752),(1562,7674777890300112208007),(1563,127008023134409),(1564,193520556744781),(1565,990909030104211589),(1566,1071983719337214118),(1567,196819494412358),(1568,108208011408954305232699493),(1569,454916893577650201),(1570,7859249834636969386117),(1571,9187519006129790722216),(1572,24696938576),(1573,1139547610023633080),(1574,170427658002457),(1575,120960574963733),(1577,8486484173537817460935),(1578,210014908588079),(1579,1387155418031472669),(1580,3129451),(1581,210027525054511),(1582,1261055730124234777),(1583,1121523314298626201),(1584,1139542110049312935),(1585,207264854622249),(1586,170427591024662),(1587,1612464595372122159),(1588,1261054627659587589),(1589,1153045213557817489),(1590,6896281739058667973788143892611076),(1591,1612345298024783945),(1592,196819494387791),(1593,66522131382292),(1594,66522131382280),(1595,626465669999504546960073957460),(1596,77380587498732848476881044),(1597,13134536697925876686916),(1598,10330568534579856220180),(1599,2621629),(1600,981901280825409620),(1601,108312969494662),(1602,10920927381589449711621),(1603,1040449725718405270),(1604,1400679964164792358),(1605,1265537886321950728),(1606,1387137825643929620),(1607,14430027799),(1608,8560320698775479427205),(1609,14429634631),(1610,195720251220036),(1611,25636487227),(1612,1396143374825938969),(1613,2941049),(1614,65894390187793823386845316),(1615,1589810803387867158),(1616,981902380337037398),(1617,3547196),(1618,1531274456948449348),(1619,32987026735124),(1620,76473265944715673285705885),(1621,11363649242107862130708),(1622,2951807851951399550984),(1623,12101519016052702519301),(1624,1612345298226110505),(1625,127008023158985),(1626,14428987415),(1627,8560329699926614810760),(1628,8412674679794329354372),(1629,1153060608130384091),(1630,103366442377268),(1631,2064481),(1632,1108003719927234706),(1633,139102448705566),(1634,1603336997244870697),(1635,8412697195593711812805),(1636,2941239),(1637,1824016129711505474),(1638,1783483733065171010),(1639,13422567496),(1640,5903647236803349586053),(1641,10367398970685036765209),(1642,12581008259530182959129),(1643,1040457422299799716),(1644,3800484181232660586504),(1645,91812442480648),(1646,14462706768234515324934),(1647,9335169515514951745656),(1648,959366236431695900),(1649,1878060425020194884),(1650,135254360367302),(1651,968391031363379333),(1652,56628070391830),(1653,127008023060630),(1654,8560226109437932347527),(1655,5132058759699407531524040141357188),(1656,74357498236005667501834374),(1657,1044949476249747589),(1658,70126110207823587592184006),(1659,959382182505652371),(1660,56628070391816),(1661,15384998935374231478297),(1662,1040449722295435396),(1663,16040706225),(1664,16040730798),(1665,15053002578593220976646),(1666,6198808653876867432469),(1667,8276134275408166776910129364803650),(1668,71335183677961894102401192),(1669,1067478469435760772),(1670,6653437517734143567478510691319833),(1671,12027664488512367419431),(1672,8560329707623531487365),(1673,170431214927919),(1674,1396172512689307655),(1675,421967749342159459622477478531062644752388),(1676,1477290084553793604),(1677,900775456516120606),(1678,8707894651364685815941),(1679,881501563282706316697627066372),(1680,6896712543703828633564471602913300),(1681,66526963793993),(1682,1589821251701121029),(1683,13422485576),(1684,1153045213558153376),(1685,1835095),(1686,1139547611433017528),(1687,1139534415078654100),(1688,633901773896644844117984641221),(1689,544994935452770372),(1690,233653603532848),(1691,12101519022649973981192),(1692,1603411766250586180),(1693,6789217058628868120709),(1694,6789122481387425898629),(1695,63778253305456582278062212),(1696,135254359851155),(1697,136903627292819),(1698,1049447026616762533),(1699,828750302635262087),(1700,30528992813381748808515604),(1701,68915560935102388437680260),(1702,1139534415614607388),(1703,75264081708555524902273188),(1704,3375225),(1705,1121526065091354820),(1706,1108003720128938134),(1707,7859128219301800099880),(1708,1121527164602982497),(1709,64381498707634834069553192),(1710,210563859578960),(1711,120960709206212),(1712,170428396429350),(1713,115461677146735155564888230),(1714,1031445275242807497),(1715,3800421132487144710161),(1716,1477220814515544081),(1717,623991905946996016830192525476),(1718,9445872506202488479932),(1719,12544240884268099248148),(1720,1603340847884836900),(1721,196819494387759),(1722,1153058410314768537),(1723,222122824515613),(1724,153933305790469),(1725,981897982155882520),(1726,8120557590),(1727,1049450876786745509),(1728,16949137725580733259975432717446750212),(1729,8120606742),(1730,9224480049372071608498),(1731,8449455562006065258644),(1732,1013430876330598560),(1733,74357498236005668240351430),(1734,9076766473643906711686),(1735,118211392774279),(1736,1139534415481462938),(1737,120960574963845),(1738,7268863942938726662278),(1739,1013429776953188487),(1740,12544222866020157857817),(1741,2793783),(1742,118210990121095),(1743,9150287705672744869909),(1744,9445746396614144237717),(1745,3209972182147781599249),(1746,1031442526463664276),(1747,136347495702615),(1748,47831977345055),(1749,227056064061513),(1750,1819512527667970077),(1751,1261055726097432584),(1752,193520556679197),(1753,990909029500035205),(1754,1603336999258398788),(1755,8560320691628049768612),(1756,83021248274452),(1757,1031445275242733716),(1758,13134536697925339783204),(1759,8449599694788474871961),(1760,1603336998251765833),(1761,66498779337645340180627590),(1762,8120508433),(1763,140754200355045),(1764,175928101806101),(1765,1261030437329993745),(1766,1040449725517054102),(1767,1950181790396620825),(1768,8120582182),(1769,7416419872881677353108),(1770,15090882344060360769542),(1771,1031441426750709908),(1772,8560329699926145007752),(1773,9335178530960543547549),(1774,9335169523762027266236),(1775,7932928713543084351635),(1776,1139547610023649464),(1777,1878056576527925284),(1778,16846086279),(1779,13578190803563866112045),(1780,1121527164602982598),(1781,8560302670631463428232),(1782,1139528917520588948),(1783,170427859329049),(1784,9335178530961348853917),(1785,140754200355017),(1786,11843246591219194896409),(1787,202315508604967),(1788,3726679198787932069917),(1789,4026941462),(1790,21475172369),(1791,170431214952489),(1792,2924865),(1793,1139547610493542625),(1794,911157118063833467322133741634),(1795,13245091034087286947865),(1796,135254360342663),(1797,130307430326444),(1798,16846086294),(1799,9335065929424987136153),(1800,93702007797175801308446738),(1801,950360688592978068),(1802,14429773959),(1803,9187523510829668032647),(1804,9335174021312796885161),(1805,1108003719927357575),(1806,4058770140507771895876),(1807,8818588612860923199624),(1808,68010121088617062100770900),(1809,14429528199),(1810,77380587629359780612186260),(1811,1261048029516054545),(1812,1441292635227504860),(1813,127008291610825),(1814,24092491814),(1815,1153045214430601417),(1816,1139528917520589001),(1817,5192923325111779774725656975736964),(1818,1139528917520195737),(1819,42540427879315699914552581945036284053),(1820,8560329692229227577479),(1821,6896712543703496560642099014475796),(1822,4464589483685049475094),(1823,1031441426146295955),(1824,210014841978902),(1826,12544168821175965876229),(1827,170432422879279),(1828,14430027955),(1829,9076766447255224893572),(1830,1022438075987951764),(1831,684613669652701208),(1832,13909331475868269846596),(1833,8301845569623179034640),(1834,9150292209824074612856),(1835,252559716987521837668862312452),(1836,32947139744644019507281964),(1837,68916667739741308687400985),(1838,382838957232504857),(1839,3022896),(1841,6653194914736109980405179775090713),(1842,1135017066924613713),(1843,3137596),(1844,1319612968828518444),(1845,1657385142522028080),(1846,3557138452),(1847,1008926177124515936),(1848,262470492037476332790507159556),(1849,102762421292392473237463060),(1850,954848886466486293),(1851,77380587534781988608811208),(1852,968361891083747463),(1853,64987363763653682459099268),(1854,9187528014426543653016),(1855,77380587629359780612186300),(1856,8560329705974398263431),(1857,1139528365549494324),(1858,14610298741270619193410),(1859,130307229065376),(1860,633901773896604304574043013321),(1861,990909029500002437),(1862,8117526773515532419205),(1863,8117526774614708363397),(1864,126034243319974085320417305),(1865,10920927384338698674184),(1866,1333121018059104264),(1867,828750302635253896),(1868,1400645875143065608),(1869,66526963793937),(1870,1121522215726686392),(1871,1720513061868322887),(1872,29058572310),(1873,1333091880732368901),(1875,227056063782953),(1877,65894242622850078675615876),(1878,77380587620352031601631433),(1879,170981440938022),(1880,1585320400316342301),(1881,29059375154),(1882,7342691439533838475398),(1883,99135643833548586854195225),(1884,262470492148156797232764469252),(1885,26389956968456),(1887,1139534415213011140),(1888,1139534415213011077),(1889,102762089250996398223433765),(1890,1603336999258267693),(1891,25636429875),(1892,1842030525804879918),(1894,8560226109437932413073),(1895,274848683283127074027672223748),(1896,13134536697925339521029),(1898,40133852315665),(1899,14647012054643396198404),(1900,66527366266921),(1901,1112492474403037348),(1902,10920801280799883427865),(1904,1153058410315161801),(1905,7859159753297432559769),(1906,262470492037476332793191866414),(1907,815249400095998073),(1908,15384967400829514850329),(1909,8560221605838170685575),(1910,623989487689469876103349305497),(1911,70427603671345663134802062),(1912,8523427200731180466312),(1913,990909029164490905),(1914,202315508867120),(1916,1013430875927609489),(1918,202317387923497),(1921,1153060608667254845),(1922,96717976684280812919078941),(1923,262474118076930293647676858374),(1924,1153060607928565917),(1925,1720571877619720262),(1926,210030746722374),(1927,7268845915344198598789),(1928,25636429883),(1929,170427859460137),(1930,876631),(1932,8449568166842304110745),(1933,9150490368207477612664),(1934,11275001896),(1935,10201260056),(1936,202317052379177),(1937,138553096519884),(1938,1135030815786934473),(1939,1035947774888738918),(1940,180325209153604),(1941,5132024103423785234220576025157785),(1943,871606505633623526136498110493),(1944,981897982156013608),(1945,59243416400319521383055493),(1946,2150173130585465942759040969359388),(1947,53175367061162516977590561641689399302),(1948,202317320953929),(1949,1819512527668027438),(1950,8264952076524132671509),(1951,111229735725244657940938832),(1952,1603338098971279396),(1954,8301845569623179599924),(1955,725163654659670032),(1956,6789163015433339699345),(1957,8264843990133075779605),(1959,981897982155915292),(1960,8449626716386238996644),(1961,1387164214124494893),(1962,16643981399),(1963,1013398437112283152),(1964,8560320698774204096645),(1965,991279),(1966,9076843046387410321519),(1967,13134568224772870938629),(1968,15033172055),(1969,15089819494548301324294),(1970,74357498236005667501695111),(1971,25636585519),(1972,65894242622850079749456006),(1973,9335097462319832473769),(1974,9150598491985956544632),(1975,9150598490336890331256),(1976,623991905946996022877976330372),(1977,56631627259945),(1980,262463237855234218179547938820),(1982,138555108810837),(1983,1135000025098764425),(1984,16913268823),(1985,10330505457795518857223),(1986,70126184003803232857030790),(1987,74961702832839809687953528),(1988,3023169),(1989,1153051811836035277),(1990,9445872513899271299292),(1992,8782530966338520241272636886368262),(1993,1112516666678870180),(1995,193520556802065),(1996,233653603475473),(1997,1400666216913584157),(1998,175929175703597),(1999,1657385142521823249),(2000,3355836438),(2001,123314344715804304164331586),(2002,810742502202318983),(2003,1139540462795194525),(2006,15435874391),(2008,262463237855234218180017823750),(2009,15301640289),(2010,66527366406197),(2012,202317388111917),(2013,792313664112040562865685569542),(2014,6491064351629503745803994167164934),(2015,1013430875927584913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c00c85e70685 0xe9c1ee434d802a 0x2f4c00e44498892 0x3c3bb88a71c6a) (w 0x1f5439880150032 0x3c00c87810c86 0x1fe477345e7802a 0x73c0e985e710fa)) (q (w 0x74c77345e7802a 0x1bee43e8343039e 0x32f40ad8c931db1 0x3c3c080ab11d2) (w 0x32f20adc019002a 0x56c43c830f11d2 0xd0c1a686fb10fa 0x17842c3415b902e))) (q (q (w 0x1e8624c841a8df7 0x25ea3ebc2110395 0x3dc00448898a32 0x1eea004c2cd01c6) (w 0x1f540dd87310e4a 0x3c31f864501be 0x1eea06fc019002a 0x63c0d98725014e)) (q (w 0x229c41c852301be 0x9ac472832d066a 0x190c3ea87310822 0x37e00c8015001e) (w 0x3cec34d82171545 0x3dc651889d1102 0xb3468980df01c6 0x2ac32187d515e2)))) (q (q (q (w 0xd0c1a6815b0bce 0x73418c40df902e 0x16f418c41b382da 0xfec0d583a102e6) (w 0x2cc22b8d891d9a 0x120404b80c30182 0x25e1328015001e 0x1eea060c8ed0685)) (q (w 0xa9c16182a5012e 0xd0418486110242 0x190c3ea87d115e2 0x155422e86010bde) (w 0x97c20d83510166 0x162c31f826b04ca 0x6400a800f0156 0x360a04bc1bd0a36))) (q (q (w 0x296426780ab8242 0x128428d81bd012e 0x20ba04bc2cd05be 0x14dc43040b381c6) (w 0xcd441c80971126 0x179c0ad80c1114e 0x641a6878101be 0xd0c40b8015001e)) (q (w 0x3061d68ad6812f 0xf3a06fc48f0951 0x397c735415b88a2 0xf143d08cee8357) (w 0x5400780190b56 0x29e20e6c1d503a2 0x3bc7394037806e 0xa961a08e0484d7))))) (q (q (q (q (w 0x3bc5918c3110f9 0x5340e781d301ae 0x164c68785908687 0x257c56a8bd8869b) (w 0x1e021a8c1e71406 0x29cc44580d5178e 0x115e15f8b2e8743 0xf6e38383db0e19)) (q (w 0x5400780190741 0xe862dc81d5039e 0xb0c12680990f75 0x540078019054e) (w 0x21622f3c1d1039e 0x282457d4601961a 0x1302135c1df04d6 0x18e433647a18a2a))) (q (q (w 0x7540e887348cdb 0x2ba240bc63904ca 0xafc04b837d1532 0x10d40d3855a905f) (w 0x3afc3b78e77023a 0x145c41787771bda 0x229c6018685039a 0x25c0a683a30b36)) (q (w 0x1d642d9875d0c72 0x19b43ad88170b6a 0x75413287051126 0x54007801903a2) (w 0x13bc1a18b368b37 0x154c44581210912 0x340467284cf099a 0x16ac04b868504ca)))) (q (q (q (w 0x229c0e881d50c72 0x166e38288930b36 0x229c57c83b5006d 0x7540e880150cda) (w 0x223c382889304ca 0xbd473f40378b36 0x166e342876f1c4a 0x474336c1a70aad)) (q (w 0x25c0a68e251cfe 0x144c342800f0032 0x229c60183d30b36 0x38ca3b7c7051126) (w 0x39dc08e855b034e 0x1dbc40bc513118a 0x3c00c83d30b36 0x1a146018097029a))) (q (q (w 0x166e3828893114e 0x6fc37789490f75 0x1ec408e8a9f03be 0x1d6c4628097029a) (w 0x6400a800f0eb2 0xe8475689d507e6 0x229c342859b110e 0x26aa1f9c7051126)) (q (w 0x4de2898d6d026e 0xfcc2df85e709d1 0x4dc19682f50f62 0x221c1d088c501ae) (w 0x3c00c825f0b36 0x229c3428c03002a 0x25a09bc7051126 0x1ec409b888b0c02)))))) (q (q (q (q (q (w 0xe8600c800f002a 0x25e42eb85ef069d 0xd1428d865b0cfe 0xdc342878f1476) (w 0xe841888759057e 0x1c1444988a71806 0xd3e00a800f0032 0x1c9c4b48a5310b1)) (q (w 0x47c180832d06ae 0x1d6410882bf069e 0x300c09b83a10622 0x53401b878f114e) (w 0x3c0e98019012e 0x1c1444981cf002a 0x49434d8d76806f 0x1b3c0ab804300d6))) (q (q (w 0x191463987d50e62 0x22744408a270eba 0xdc47d8aa90f02 0x144c00a8019001e) (w 0x383209bc7051126 0x4dc705867d1b72 0x35c08f85131d7e 0x73c0e9825f0602)) (q (w 0x23ec0a68aa90f02 0x1c144498097006e 0x3c00c8015003a 0x5401b88fb11d2) (w 0x76453800f0032 0x47e24c866105e5 0x110c4bc84dd16a1 0x17842d8841b0f1e)))) (q (q (q (w 0x12a440a88970076 0x19f417984890956 0x1c1444e81d5039e 0x3c3ae88a71116) (w 0x30a09bc019002a 0x91c12280a708fe 0x226c2f68d63039a 0x74432d89790d06)) (q (w 0x1c1444981bf04ca 0x29c77c8136814f 0x229c28d8191023e 0x29e3828893037e) (w 0x185c27084470e91 0x175c2f789790c12 0x188c31e867d0f1e 0xc7451c87bb014e))) (q (q (w 0x5340c8889d1102 0x1f2c4d883430a36 0x1f441a087c9131a 0x1c1444988a70c8a) (w 0x6401b88fb1116 0x32f41808015001e 0x73c0e988a7068a 0x3052053c01d05be)) (q (w 0x224c05380c38a2a 0x29e00e80970e0a 0x66c3bb81191dcd 0x29c44781cf03a6) (w 0x3c00c803711f6 0x15ba00ec01d002a 0x186c27780a7943a 0x2bc46f78860823f))))) (q (q (q (q (w 0x743d886430faa 0x3c01b88fb012e 0x1332007c0150032 0x35e46c0401d8c76) (w 0x194556403782aa 0x5546bc8c230612 0x8ca09bc6c90e2e 0xdbc4cd81cd8bde)) (q (w 0x18ec40f41cf801e 0x392c31e878f039e 0x3c20c8415081e 0x374076869a839f) (w 0x168415185fe83a3 0x1ccc1a641d38b4e 0x33c2122cb0903ab 0x16e453f42478b66))) (q (q (w 0x91e31c824684bf 0x307c46f852f1cdd 0x32841b8836d0efe 0x103c20a8419039e) (w 0xc4447a4265801e 0x5542b686ca85e7 0x9fe13f8ba48687 0x10c40ff803107f9)) (q (w 0xd3e53f8581050e 0x1e021d0c1110979 0x28d21f9c0ff021e 0x26c45018c5701ea) (w 0x16cc1dd8cf487fb 0x6146bf84bc881f 0x231226ec303088f 0x34c4328459b9c4a)))) (q (q (q (w 0x260c313862d086e 0x129a2f3c4bb0982 0x18064d8895f0d7e 0x1b3c39787910a4d) (w 0x149e29681510d9a 0x14b609286a916e1 0x8da35fc6f3046d 0xf410246f18de2)) (q (w 0x3592382c4c11b76 0x8142dc838f016a 0x2f5a102c7050072 0xe3c05a403d807a) (w 0xafc11847059bae 0x1c5e15f81aa8463 0x11be23789bb0e25 0x4440188bb30079))) (q (q (w 0x85c54881548eb7 0x1154267475d80ca 0x19402481548edf 0x1eee2778d228eef) (w 0x2ac2417cf6519e1 0x1332379c0750de6 0x374a41cc63d078a 0x9d43e24859861e)) (q (w 0x4bc63a427d84fa 0x125c67b47c580ca 0x1a146a1881690c3 0x29a18dcec10636) (w 0x3ba4255832d0c36 0x3cd2053c9b112be 0x158c603487d88c2 0xe861c883a09103))))))) (q (q (q (q (q (q (w 0x16e46eb86310b09 0x4343d0488b871e 0x125c08384ba8f43 0x24477883d0912f) (w 0x153c787489d8016 0x2532451cd93097a 0x25144b48b851bfe 0x35c52648c58e4e)) (q (w 0x43425089dd0fb6 0x23141ac49499896 0x231616682bf0296 0x312c2dd89f11701) (w 0x260e6258b7e92f7 0x614451818d073d 0x278c2498ac70c76 0x312c4bd8983125e))) (q (q (w 0xcc5e6497b9292 0x1e846a381730976 0x23124c1c1bd0a2a 0x25ec4c188c10fb6) (w 0x231662588a71292 0x27dc4a4c53f125d 0x2ef4396499b90ea 0x352c10885ef06b2)) (q (w 0x228c4a6832d10fe 0x18e44e8864b030a 0x12844ee86270c52 0x231446c83b1057e) (w 0x616625897b1182 0xfd4067844711d5 0x5b46a3817306da 0xfd625d8b950a9e)))) (q (q (q (w 0x351c6a2854f0981 0x125c1b88a6511d6 0x228a1fac3f50c6a 0x195c1fa875b1c26) (w 0x27744bd83b1030a 0x229c25088c511b2 0x1a9c5f241859896 0xfd62368b288763)) (q (w 0x134a223cccb0e01 0x105c292464b8282 0x16e4191475b881a 0x32741dc80108647) (w 0x1034229840e9147 0x1fda207cac503a6 0x11e457948c59712 0x16ec150497b88fe))) (q (q (w 0x278c0c2849e9343 0x24ac46549bb91b2 0x15640ad84ce9257 0x196c53e49dd9b1e) (w 0x178433f8677065a 0x27fe46c877115e6 0x154c0af8451099d 0x1cc67c4a098aae)) (q (w 0x23444ee81c10fee 0x3a624eec2bf118e 0x31ac3fb830d00e6 0x27fc4ee812102be) (w 0xafc4dd892b019a 0x8442dc88c711b2 0x371c46889a11152 0x194431d892a9343))))) (q (q (q (q (w 0x844550492b9342 0x1a1446c49a18bde 0x2a2495c92b13bb 0x302a054c4110a32) (w 0x59401f451996ce 0x286e510851893ff 0x18ec24f85131b25 0x236434286510c4e)) (q (w 0x127c745829c943b 0x59c4ff4a3b9196 0x10dc21f84310ab6 0x59e33d86770402) (w 0x80646c86850aa5 0x29541048e9f07c1 0x1c9c3958a97131a 0xafc3fb8dfd00e6))) (q (q (w 0x80422e897b0b82 0x18fc4d488c715d6 0x59c50e8ec11192 0x28ec50480cd15e6) (w 0x24ac34289bb062a 0x286c468420191b2 0x18ac32d8201154a 0x3345048af302ce)) (q (w 0xc5449588cf1476 0x236434289bb1352 0x57c26a41678c7e 0x336446842019a52) (w 0xaf403983a3078a 0x7040af87f7099e 0x30f40398cda8c57 0x114c2e082bf0fee)))) (q (q (q (w 0x18ac2ac8c6b08a2 0x1dc424f8201118e 0xc544d481670a26 0x18fc46c86851376) (w 0x59e50e892b119e 0x1342315cf891bf9 0x18ec31689ff82be 0x24ac24f85d11376)) (q (w 0x174646c85530aae 0x17043d8849b1071 0x8041b18d8f0ca2 0x1dc424f89bb0c76) (w 0x59c49585d111b2 0x144c6d0859a82cf 0x59c0c2816711b2 0x50c0a087b082cf))) (q (q (w 0x59e4ee81668403 0xc5a0d0c5d70341 0xe8c5b743638b76 0x28b44c684cf12f2) (w 0x33322e8c35f0e4e 0x31c4122492b8e66 0x75458242459872 0x844583851883ab)) (q (w 0x146660587ab15e2 0x325c305820d16b9 0x28b44c68341175e 0x1c9c396853b0a82) (w 0x21744ddc2bf06be 0x234451085bf1152 0x3b846f98651119e 0x18ec56e88cd0d0a)))))) (q (q (q (q (q (w 0x236446184a1093e 0x2b7446649dd918e 0x287618b81671437 0x236450e8c4b1435) (w 0x286a4eec9dd1192 0x16fc46c863b13aa 0x232a4eec8c713ba 0x277642e89dd0a7e)) (q (w 0x1a0c30c87211bf5 0x1d43844a1d992e 0x4841d18a068e13 0x2c08e4a3b899a) (w 0x2bc40a48aa094cb 0x13bc28d83b08293 0x18ec2e086508763 0x1a141e984a1093e))) (q (q (w 0x89c2b3858b11b2 0x29e656e88cd13ba 0x29e446483171895 0x2b744668167044e) (w 0x4145ea4a7991b2 0x3b0418d859b102e 0xd6a18dcde10d0a 0x1cc409b835f04e6)) (q (w 0x25e45f787e90fc6 0x126c06786370cb6 0x159c2b288d31186 0x154a2b2c1210b16) (w 0x6fc3538c2d09de 0x206c02a885d1dde 0x1fdc4bd8565028a 0x159640d81211daa)))) (q (q (q (w 0x3a433d84ef1859 0x1a0c50e832d0cb6 0x4dc39587e306b6 0x4ac2e882bb0562) (w 0xc6c464856510ba 0x378406686511442 0xf4c46988c30c76 0x59c40d88d90d0a)) (q (w 0x159c2c58add119a 0x159653c88a913ba 0x159c2b28951093d 0x236434289dd07a6) (w 0x359a2b2cadd119a 0x154c4bd87f70586 0x232c24f8513019a 0x206c46c868513ba))) (q (q (w 0x127e56e88cd02ce 0x382400e815b0ab1 0xd8c32845d18c76 0x233c24f863b1bc2) (w 0x23340b386850aca 0x295a1b1c8d915ba 0x68c39785d71e06 0x68e0ab86c70d9a)) (q (w 0x2d242eb81bf1189 0x6fc2ad449f8cfe 0x398c6b4845d0fee 0xcb41b0872b14aa) (w 0x68c06b86a7093e 0x232457588cf0762 0x206c454807507a6 0xc6c2da88a9057e))))) (q (q (q (q (w 0x6244658dc71572 0x59c342836311a2 0x27741e98add119a 0x11c4656416791b2) (w 0xd8e1d683e28347 0x176c5d882711ae1 0x127e03583e68763 0xe8c1df8c3f11a1)) (q (w 0x205e1698b568acb 0x2cec097820f1521 0x5243f148c58c3e 0xd320a4c6830fd2) (w 0x324268492b9256 0x33f4067863692a3 0x124c4a884bb09ca 0x134a067c5630c7a))) (q (q (w 0x1ec408e83cb0402 0x19456b47b18c7a 0x18f467249dd80d6 0x29e631d8ce4943b) (w 0x375c1c7863104bd 0x29f60b388d684bf 0x2a7e516898d1e15 0x12c68a4aa18bde)) (q (w 0x2ab630b86828097 0x2ac62f688db1441 0x3a0a31bc74b0c6d 0x2ac60b388d71562) (w 0x1334562c3a30b21 0x169a579c4890c36 0xefc2b185af0546 0x17ee2fd85ff0c7a)))) (q (q (q (w 0x2342588c08507f5 0x8cc1d183bf1542 0x2ac432087c9131a 0x8ce0b388d71d06) (w 0x133c090896916c1 0x35440b388d71d06 0x1592558c16711ae 0x233c7418ab11936)) (q (w 0x8ce0b388d70466 0x3a0c1198ceb1441 0x15ca2b2c16711ae 0xc3410485a50b6e) (w 0x1f5457885650242 0x28841df85ed0c86 0x59c46b8e830466 0x159664183fe8467))) (q (q (w 0x9122b9c0911a7d 0xddc56542458a52 0xf9c02383b6919f 0x16c47404ab187ba) (w 0xda42534acb8ac6 0x325c4f04b1381da 0x2ca61e58dcc9647 0x2cbe463823311b1)) (q (w 0x1ed259bc7cf11b1 0x1eec4664b019602 0x124c46c8ec11b26 0x8065978a7d0402) (w 0x13423ddc10d1455 0x324c5504a2b8c7a 0x1ec44688d51165f 0x233476087cf0202)))))))) (q (q (q (q (q (q (q (w 0x124c46c8e3515ba 0xdba100ca7d0402 0x29e447087510192 0x286c2498b368f63) (w 0x29960098a64919b 0x29f625c8eb509d9 0x31cc100812b1035 0x80406b88d71036)) (q (w 0x806466816710ba 0x4843a68d19099d 0x23363248c730fa6 0x2b76476827306bd) (w 0x1f543988b379c7a 0x1ec44fb4b498c92 0x15525a8c4931b26 0x18545b24b61837e))) (q (q (w 0x182a5b2c5ef0292 0x2a2580c5ef1602 0x2d9e0de800d0212 0x2dbe2b185b11ed5) (w 0x2dde46083151065 0x8fc2d383eb1101 0x18e42b185b9047a 0xe161c28706847b)) (q (w 0xfae0e483bf0ac9 0x27d22b2c49b0289 0x169e53780eb0046 0x11024fac2091eb9) (w 0x1a8c0a944419836 0x2e265fe88c08d47 0x13f23e3c7c7125d 0xc02202c503080a)))) (q (q (q (w 0x7e60fc85830512 0xa262c287dd06d9 0x99227ec6cf167d 0x2ada144c28903fa) (w 0xe5c37d45038932 0x32b237dc1fd0022 0x147433e47dd80ea 0x285650a8682956f)) (q (w 0x40e081811504c9 0x2cfe41180d51049 0x2e7645880d51165 0x24b25d2c3950b01) (w 0x7125d7c91f01aa 0x10cc22040bf817e 0x10ce21e843f0872 0x12f425c850d14c9))) (q (q (w 0x17944404439892a 0x16b42b18395174a 0x2d6c1338666887b 0xdf47288648887f) (w 0x40408884148a1b 0x1e4e08387928bcb 0x2052532c6191ba1 0x1b8434781d1091e)) (q (w 0x1a3e032806b0db6 0x2aaa589cb13095d 0x16c46884aab8a26 0x2ece31d89a69763) (w 0x8ea3c9c1130f25 0x1444717423b8376 0x2f5e3428e24979b 0xbe25f7c6851cfd))))) (q (q (q (q (w 0x126470442f98b7a 0x166e342859a9807 0x31da325c49b0c95 0x171c72c4c0788f2) (w 0x2a600680a89817 0x180217cc2f91e55 0x10842ce460186fa 0x1a8e0a686a28b3b)) (q (w 0x1d720d1c0710345 0xd943b5475d825e 0x103e31c840e86cb 0x29a004c0050011) (w 0x89c41b40a781de 0x20cc07788d88ed7 0x30560088264906f 0x249460dc0d5122d))) (q (q (w 0x5540978f629863 0x119448e4c5182ae 0x1a7c7b18940923b 0x2506628806b00ca) (w 0x1944ee8541015d 0x31d409182910372 0x1b643678a251472 0x6da057c6410faa)) (q (w 0x1612091c51b068a 0x1e520dbc5af0726 0xc220dcc1410286 0x16bc4db42918642) (w 0x309a190c63d0ac6 0x244236cc47908fe 0x349c4f249b78d0a 0x231c31f8313136e)))) (q (q (q (w 0x31c67338682936f 0x2c22204c1050811 0x11fc79341298252 0x2de4635855b18eb) (w 0x31de28d8685037e 0x324e06a81c71231 0x146c2ad8b79180d 0x23344844c07837e)) (q (w 0x20ac2aa845d0902 0x12ec71a837501ae 0x249c48c84931d7e 0x233628d81bf1926) (w 0x2be477812b015d 0x42c05d87530631 0x15c73c8171034a 0x56e267815b00a6))) (q (q (w 0x106446883450475 0x56c09081431b06 0x252c48480af1056 0x60c43686850902) (w 0x6045bc855502ea 0x249c28d889b1b22 0x31d2057c1bf01aa 0x146c057855508f2)) (q (w 0x277458240af837e 0x60623c855482b7 0x301c34288cd1295 0x31dc4a54183815e) (w 0x24640c18927038e 0x3eb449340af815e 0x37941e7801c8307 0x10c423d86770c5a)))))) (q (q (q (q (q (w 0x106620686850a36 0x2336342851b0aa5 0xb0c63ac1211d75 0x20ac48484cf00e2) (w 0x3c9c5048bbb08a2 0x201c28d88cd0832 0x378434280cd015e 0x11ec1e740718306)) (q (w 0x10342a98de5099a 0x201a0c1c62d0c46 0x252c05784199472 0x327c560407180e2) (w 0x23040e388b0815f 0x9e619a8278919b 0x1f1a63bcd7502cd 0x11e4228822314f2))) (q (q (w 0x141428a8f2310aa 0x1f6c6fd47c7885e 0x203c6d1892e9937 0x57c0e088550ea2) (w 0x21d43e38557037a 0xc4c46c814d16ee 0x3dcc4a6415f830a 0x16fc2d989451182)) (q (w 0x1ca453447c78b72 0x203c3ed8c571406 0x32760de81c110aa 0x327e2ab842f0ab1) (w 0x32f60748c2d10e9 0x292a66ccb0d10e9 0x31dc16680f50fb6 0x215431d8cbd1066)))) (q (q (q (w 0xda44ee8362997b 0x123424784491612 0x32761668c9c86c7 0x1db266dccd91241) (w 0x1f9459944c5898a 0x1db63d587a715e2 0x7409083a3132e 0x124c2f7863b09a2)) (q (w 0x251447a894d0f4f 0x2e0431d86570b76 0x3bc40a4b339182 0x1a3c1b48d1f19cb) (w 0xf8c2ec846100ca 0x1d345fd8caf161e 0x1e8c3d489b112be 0x2d723d4c55f132e))) (q (q (w 0x1a0c5fd899789c2 0x28b44c6879b1ae6 0x225440a875f0ec6 0x1fa2657c55f0bde) (w 0x122434184d31d66 0x2c0267ac61f0c2e 0xa3438082bb0bb6 0x20dc0e888550676)) (q (w 0x225465780d701d2 0xe8c1d383ad19ea 0x2ccc4908bc30f52 0x244447e8953029a) (w 0x25142af85ef13da 0x253431d86570b76 0x7464608b8111ea 0x73c7248ad902cd))))) (q (q (q (q (w 0x5bc0b98143193a 0x614490864b1efe 0x230431d81d11066 0x7047a4433b9702) (w 0x30fc1d1833a874f 0x203c51487b3145a 0x25144f68911074e 0x17bc31d86570b76)) (q (w 0x23045c088f5129a 0x1a0a19dc1d11066 0x31bc64b8d73132e 0x1ecc5808a2d131a) (w 0x17bc47e8a290586 0x293c46c47a98abe 0x73c5358d3b10aa 0x2540b88e970286))) (q (q (w 0x35c3d4880f0382 0x6144908bc30676 0x25344a281d11066 0x195c47a89110b76) (w 0x23045c0863b13da 0x48428a8c9a83a3 0xb34453875116a2 0x23040e8831111b2)) (q (w 0x2ddc18888d919b6 0x54219dc8c103a2 0x11e47918495189e 0x14540df855508fe) (w 0x37ec62e87db1242 0x4cc18888d9059a 0x74419d892f16ee 0x1c9c392880f1182)))) (q (q (q (w 0x23cc38d86cd12d2 0xcec497831111b2 0x74646081d116ee 0x2e0219dc98710e9) (w 0x5942ad47a993c6 0x27fc2e8483793ee 0x14142888f231072 0x2f1c0af87c7106e)) (q (w 0x1ea418988d90926 0x32f20afcb810c76 0x57c4908b81037a 0x2bda2e8c55909de) (w 0x70462b880f1406 0x1f0c2ad88550fb6 0x236416681d10ba2 0x57c49087a90626))) (q (q (w 0x1f1e74989448ba3 0xc4c46c8c9d0aad 0x20de0af89210f52 0x48442a8f9b0611) (w 0x265e166800716f2 0x88c26781211f41 0x265c791847908a2 0x174441b842f0a9a)) (q (w 0x2e0431d815f1242 0x1ea418988d9059a 0x272c4c2415f83a2 0x203c26781211bfa) (w 0x203a111c47908a2 0x1f6c11d87271bfa 0x2b7c3bf8969065a 0x4840a18141130a))))))) (q (q (q (q (q (q (w 0x2a146a987c68a9b 0x37f467c872b129a 0x11fc216880f00e6 0x3c9479189111d0e) (w 0x152c15f854d000e 0x57c111863b0aa2 0x88e43a894903a2 0x3fc3bf8e231701)) (q (w 0xc4c0b8816d1706 0x50c5c0454b82ce 0x1ea61968dfa8ba3 0x2dac0b982cb1722) (w 0x24bc6ef877f021e 0xc4c2e8812116fe 0x88c0b3854b0ba3 0x59a111c15f0aa2))) (q (q (w 0x29b448845518ba2 0xbfc5e4832d03ae 0x2684165894d05fa 0x28b44b483130612) (w 0x203c0e88dfd0e4e 0x59c2a881c102b2 0x9e440741598242 0x4840de81c110aa)) (q (w 0x9840c7427982b2 0x22405080bd035a 0x1534084880f0a12 0x50c0a0877f1bfa) (w 0xcb43ed87271702 0x9e44c28adf12d2 0xafc113812102b2 0x1dfa05ec22303a2)))) (q (q (q (w 0x56631d80bd1a82 0x33e426783c51299 0xbc5a980a91e46 0x18471181591706) (w 0x1c64e81d1057e 0x2ca2054c63b017a 0x2ef20acce170c62 0x84415f8b650bae)) (q (w 0x1c644a2818f8bde 0x5644a68dff1ee6 0x193c07e81090efe 0x7440b8816b16a6) (w 0x2a40af8c9d017a 0x11c41f040a99702 0xe8c4888bc300e6 0x2ecc26785b3170a))) (q (q (w 0x29544d0892f129a 0x1cac4b48a2d0a7e 0xd7c43a880f0e4e 0x2f40e882bf0382) (w 0x152c05481670626 0x266a054c0bd0152 0x6145a9810d0a2a 0x2d5a054c0a91242)) (q (w 0x2f615f8c851d2a 0x5660548b151065 0x308c18482d30179 0x57e2f78518817b) (w 0x761df86310039 0x74411381ad954a 0xc1c0c787188447 0x5244a286190b72))))) (q (q (q (q (w 0x9e610885ef02be 0x9e44a682231701 0x56475d422383a2 0x88c4888075057e) (w 0x2a60e880a91066 0x5664d8895f169d 0x28320e8cedd0dde 0x14546d942239512)) (q (w 0xf8644488a284f3 0x146624a85051ac9 0x7042a5ca39101d 0x154608781730a9b) (w 0x18c431385ad19e1 0x1f1e0548f7c8ba3 0x20de08780ff0efd 0x33c4206800b1ee1))) (q (q (w 0x3cea444c56303a6 0xf346784949875e 0x1f1e3e38f80932f 0x266e06b810b1659) (w 0x5bc16c80911591 0xe3c1a749a1976a 0x3a121a7c56319ae 0x5043bf49ed95ae)) (q (w 0x28944ab49ff8286 0xc3c46082bf0626 0x1254282899c94d7 0x14445c78b8094db) (w 0x2a447689569513 0x2e7c6c78d95065a 0x3c8c5358b7f125e 0x44c49d8a6d1512)))) (q (q (q (w 0x27fc42c4a6b997e 0x2dfc497810b12ba 0x215429a8f2e92bb 0x23b4295832d12ba) (w 0x1f5439888fd12a6 0x244432287d31372 0x8624aecb8910ea 0x35840eb81391e82)) (q (w 0xce418182590522 0x215437587230216 0x2fb422f84f711ba 0x23f44a989451786) (w 0x257c3ea8af105be 0x19143e9874d0f96 0xf4c1138a6b1242 0x14d45af4259865a))) (q (q (w 0x123c27b8041095e 0x43c4cd88550efe 0x16a46c380d70216 0xd6c139832d04b2) (w 0x1cc44a9852b144a 0x19143e589b10faa 0x2e2443a8a6b1242 0x9cc390425992ba)) (q (w 0x1cc4578835b0522 0x19145128d7d0faa 0x48416f89530322 0xc2416a8b568673) (w 0xacc1988af1061a 0x190c51188ed0faa 0x117e47e89531182 0xc3c2a882591275)))))) (q (q (q (q (q (w 0x24419c885508be 0x24bc09089ff003e 0x153449d409196fe 0x3fc4e3877e8673) (w 0x43c5bf892f13fe 0xc0c0f989fe8a9b 0x2dfc497854d10b2 0x1f344ab88e9061e)) (q (w 0x9622a6cb7f125e 0xe9c2a54259861e 0x152e18782591276 0x255c05486891141) (w 0x152e5bf892f0a96 0x13dc2a8cbc31605 0x2a45d9893b0b76 0x29ac4908b7f125e))) (q (q (w 0x215406b854d1222 0x255a2a6c54b0216 0x255c19c854d04b2 0x43c4ff81710a9a) (w 0x152c07f8f7f061e 0x2d7a12ccb7f125e 0x12bc254848d091e 0x62e0a1818a8673)) (q (w 0xdf41bf81ed076d 0x1b7c3998ba707ca 0x318c4a641ed9612 0x24426783a3077e) (w 0x23043218b7f125e 0x11c4407409184b2 0x5ac030808907ca 0x318c4a68cfd021e)))) (q (q (q (w 0x24bc45384cf0746 0x1d3412c88c116fe 0x24448886430fa6 0x117c07c87488123) (w 0x187c16a820f0a76 0x21d400f844f197e 0x27fc7208309061a 0x23f44a980910242)) (q (w 0x2dfc497814d05be 0x1f2c4d887d515e2 0x230432187c9131a 0x246535892104b2) (w 0x36f207cc0310efd 0x388c41b445f83b6 0x255c189816d02e2 0x152e5bf892f0122))) (q (q (w 0x2954542853503d9 0x1cac27884f5041e 0xaf4389846f152e 0x39940308b91065a) (w 0x34ec0b98911101e 0x27fc43a883706aa 0xc4c49d854b0286 0x254c04889570152)) (q (w 0x2dfc49782df11fa 0x9644608a6b1242 0x126c07c8e128123 0x5740b184d11c46) (w 0x24bc189863b0122 0x24ea07cc95716fe 0x57648880a90aa2 0x12bc19883771815))))) (q (q (q (q (w 0x1cc44d88a570566 0x15242f887910f0e 0xafc2368b0b0f72 0x5742b38b85129a) (w 0x2a449d84f71222 0x5bc06b810b10aa 0x248418982591182 0x2f0c4b9415d94d6)) (q (w 0x1cac4a68a55170a 0xaf44de835f0422 0x255c054893b101e 0x19c3ec41639222) (w 0x7b62a48aff0f22 0x215427b82bf07e9 0x57409081630376 0x964460891101f2))) (q (q (w 0x2a449d83130122 0x246535892112ae 0x165476280470765 0xd8463382351962) (w 0x1cc437b895f145a 0x157c3c887870f0a 0x26f207cc211057e 0x42c4d0815d8242)) (q (w 0x3e42a484f710aa 0x2a449d89530422 0x25145e4894d07a6 0x24415f83131d3a) (w 0x29ac4908b7f125e 0x3e612c88c112ae 0x4d43cf8ed100f1 0x2a5c4de87310086)))) (q (q (q (w 0x21d415f821106be 0x25142af80f908e6 0xf4c5e48e9d129a 0x964460814d0122) (w 0x255c054893b0626 0x29ac4908b7f125e 0x10c12c8b888087 0x14a42998f2e8087)) (q (w 0x1f543e987311372 0x169c16440798c92 0x2c545a44091800a 0x1e207cc00512a6) (w 0x5c6774079800a 0x19844468a430036 0xf6433d86230c5a 0x3004345878d09de))) (q (q (w 0x1bfc39f841d076e 0x7c37286e90dd6 0x14cc1048e570432 0x151407c87211ac2) (w 0x1f4c3a6832d0c7e 0x1f244c685290a5e 0x2d24097809104e6 0x1cc41af8e47000a)) (q (w 0x1f543678af11846 0x162c03c88ed0c92 0x3e6095886c8123 0x24604880051692) (w 0xda20b1cc9703a9 0xdf425788150856 0x1114768836884b3 0x2f9c574861b118a))))))))) (q (q (q (q (q (q (q (q (w 0x26c44af8b27102a 0x2f9436386cb09f6 0xace03a837d02ae 0x21f215ecc4d10cd) (w 0xf7c0aa42c9891a 0x20021d9c0750d9e 0x248c4fd81bf1732 0x211c1d98bff0e9e)) (q (w 0x35c07780e91196 0x1d41be8567044e 0x1114234893687b3 0x20545f38ae9091a) (w 0x1b1c36589b1164e 0x1d41be815717ca 0xf6449488e30a8a 0xda21efc92f0322))) (q (q (w 0x12bc0f084450842 0x7445f38ae9102a 0xecc15f874f0ece 0x6fc4fd81030082) (w 0x9ac46583df1002 0xdf42b382271252 0x211a0e8c92f07b2 0x2ffc49181d10566)) (q (w 0x159c494892f07b2 0x340a0e8c26b1196 0xf0c676426b9ec6 0x17c410685928767) (w 0xf667008a56841b 0x2eb21efc2110291 0x25c418443f58266 0x2202210c96912ca)))) (q (q (q (w 0x8240eb8b4b1422 0x295454282351dba 0x11a654a844580ea 0x2b42237c4310b11) (w 0x133c24483a319aa 0x8146db454b89a2 0xc453942058972 0x18da2a6c631016a)) (q (w 0x11143db40d381a6 0x11b46ac85ed0b32 0x25042054445857e 0x184c13b8b7c8aa3) (w 0xd8615d85db06c2 0x1ac347861b1a3d 0x33422d4c157102a 0x16bc1a745f18212))) (q (q (w 0x18de30b88ce869f 0x2c3c40a83a314b9 0x1f4c3a687cb1362 0x318c65a830c8dcb) (w 0x1ba63ea8af10422 0x2d82375c12f1f05 0x1a3c0f447238a2a 0x23646478e828f6f)) (q (w 0x30f23e6c16711ae 0x17b4510830d0412 0x26343ea8af11c82 0x235c74186470f92) (w 0x263472047d982ce 0x236241bc6470f92 0x2cda3e6c7cd0fb2 0x1cc442e87d98256))))) (q (q (q (q (w 0x59c46b86470faa 0x155242cc8d31186 0x1dc422e84711ca6 0x216440d87cd078a) (w 0x235c7418233118e 0x217650d88d902ce 0x235c42c8f451035 0x160240dca1b02ce)) (q (w 0x1dac21888a90b62 0xd0437b87f7090a 0x2bac2b183750fa2 0x1d341d1885d07ba) (w 0x1f5440d85550fa6 0x231c10088c90c8e 0x3a0c1e287710466 0x23643e6816711ae))) (q (q (w 0x1d2c281476b9436 0x15543b5897b1b22 0xf7457585631036 0x191c3e9874d10ba) (w 0x18f41e288c90ee2 0x8cc74188c70402 0x59c46b8a1b11b2 0x1f22100c7cd0746)) (q (w 0x23445108649153e 0x235c3e683a30402 0x106c451416782ce 0x8ce2288ca08403) (w 0x112c2c8476b8862 0x141c28b8ca08ee3 0x84453281488f9b 0x206e57289228fef)))) (q (q (q (w 0x200242cc05d07fd 0x21760dd835f15b6 0xc2475180c70ba5 0x1cac4b489af150a) (w 0xb3415f87270e52 0x52c471835f0ba7 0x2a4c49482bf059a 0xb341d7814b1e76)) (q (w 0x223615f88e31252 0x2d5c34d8067152d 0x1c0457c89030aea 0xb4c3218f67125a) (w 0x24a430c861d05aa 0x176c0af892711c6 0x257c393898d125e 0xd7c3958a1f0e52))) (q (q (w 0xc4c6964067857e 0x15a41ee45758c72 0x27841db84df0c42 0x238c341844f0c06) (w 0x1c9c4c687310bb2 0x2c14399872b14aa 0x1f322b4c5db1252 0x197433b8b5d0886)) (q (w 0x175c47185690cb6 0x24b457c89030d0a 0x249c3958a1f0c86 0x27cc56b4569925e) (w 0x2c242cf813514f6 0x1cce2ec88e31252 0xcc433f851b108d 0x1ccc2718325065a)))))) (q (q (q (q (q (w 0x15a432f8c970be6 0x82c3428af91206 0x19c1838309041e 0x175c0af89270a8a) (w 0x26344b48729125e 0x190c4968a850e4e 0xafc1af872b143e 0x74448940679036)) (q (w 0x138e56b82ac83a3 0xc9632f82d30649 0x5ac0b680950631 0x1cce0e38c1a8ad3) (w 0x1f3c760810104c9 0x50c59448a78926 0x205e16a88169153 0x230e08b810504c9))) (q (q (w 0x3332376c0ef0dd9 0x316c14c48c797ee 0xa5614a85f7042a 0x7241df8b1104c9) (w 0x377c0c582648533 0x4bc75c435586aa 0x123c2468025083e 0x36640a8854902ae)) (q (w 0x1b3c27b80e91656 0x26e43e589b10faa 0x34822fbc6450fa6 0x365456348c988c6) (w 0x1b863708d1e9197 0x211222dc3b908b5 0x20ca467c8470336 0xbc20a48d18086)))) (q (q (q (w 0x235e649892691a7 0x2ca2399c7331249 0x342246cc3cb105e 0x178447ec5ff04ba) (w 0x25c624e887692bb 0x25ce46084451221 0x424bdc6850199 0x1a144914397872e)) (q (w 0x2a449d41898312 0x268606a89229337 0x9924d7cccb04d1 0x992204cdb30812) (w 0x50c0b083ff0722 0x16cc64383bf0392 0x27ce23f855a82c3 0x30ba4ffc51b0cfd))) (q (q (w 0x20ba508caa5077e 0xf1441c84cf0c62 0x288616f83169437 0x31ac2ad847f1af5) (w 0x3544234a23837e 0x14844fb4a43908a 0x16cc1df840e94bb 0x1d451d84d094cb)) (q (w 0x3d1a536c46d1477 0x2ffc0b34a7b80e6 0x2a4e2498a6c9513 0x2a56167832f0295) (w 0x88e456861b0445 0x88a456c6311385 0x2dfa111c37d03be 0x14470f4a9f81aa))))) (q (q (q (q (w 0x158c5a582470546 0xa8e671872880a3 0x68a0adc12502b5 0x1b40f641a38256) (w 0x13dc6fc8aff091e 0xc020f6c46d000a 0xc5a564c2d9020e 0x2b6674584c10236)) (q (w 0x2b6e0b382cd04d9 0x12ea575c69b04d1 0x264a57bc3131c26 0x2aea4c9c133065a) (w 0x2c0e0a682df0756 0x2c2e2d284590801 0xf0c043821f07fe 0x45c1324b0f8812))) (q (q (w 0x2a3a588ca5d14c6 0x1a144cd4b15862a 0xc5458a88270ca2 0x23d647a85b50c72) (w 0x219a004c0490011 0x185451b4b1581aa 0x9a251bce1d0c12 0x241834b2b8e4e)) (q (w 0x21da004c2cd0612 0x129a16dc66305b6 0xc82331c7e9155a 0x126c1ce82db02d2) (w 0x198a0b4cb6f001a 0x2a8c38a8af11362 0x4841048a0e8cc7 0x992507c9851546)))) (q (q (q (w 0x268448a4aad8286 0x371c71b83169343 0x2be4289859b1896 0x23d44198b2d8d0a) (w 0x1d545ad80509667 0x2d3e2d685630c72 0xc325abcf990e59 0x2d6e0028309102e)) (q (w 0xcdc2ed83d90add 0x1b041848b5b0c3a 0x35ec1e284cf0242 0xf6615f882d0a2e) (w 0x70c23f84791af5 0x37f25b0c5570aa6 0x1fac3d2867f0342 0x6865b08a23068a))) (q (q (w 0x68428d83d91021 0x278c18b897b1032 0x371c414837d11ea 0x2cfc57c88210d0a) (w 0x1bc20d0cb331046 0xafc0d0806d03c2 0x20846e388291032 0x20cc47a868515f2)) (q (w 0x17fc3aa406d904e 0xa7443241a184ba 0x35448a41e181aa 0x1ce40b343d9853a) (w 0xa72378c639134e 0x1bc239cc5b30b5a 0x35448a87390d82 0x1ce653088b48de3))))))) (q (q (q (q (q (q (w 0xc240b382cb04b5 0x1e9609081b9130a 0xebc655820f0711 0xb3419783331566) (w 0x59a1c4c2bf000a 0x280c542838904b6 0x24541af87290e56 0x33f426887510c6a)) (q (w 0xcb415f89350c72 0xcb43d285ad1262 0x32ac5018ace84b7 0x269c0b382cd057e) (w 0x4467e4a618c72 0x97468485e1000e 0x158c5a58735078a 0x24540598a611262))) (q (q (w 0x2c14104820f1c6a 0xccc5518f131092 0x269c0b38335065e 0x248c39c87a504b6) (w 0x1431c832d0de2 0x96e45a82bf126a 0xe5c73785e11aa5 0x1e941e2800719fa)) (q (w 0x19440b389c1141e 0x16b42b186391766 0x18e44d3805e8de3 0x1bc449147398b5a) (w 0xd6439389690e72 0x1bc645a825b057e 0x124c089867309b9 0x1ce64508313171e)))) (q (q (q (w 0x1e9667e810f0ff5 0x7c30e845f102d 0x4840dc830d0612 0x1e9222fc935000a) (w 0x245422f84d10c6a 0x269c1ec89230e72 0x59c1898c5f120a 0x257c37889310362)) (q (w 0x1c9c39489691406 0xafc31c825b06b2 0x25c47a899b116a 0x145c7c6425b80da) (w 0x13441e2862d0022 0x211222fccfd099e 0xb340a583350712 0x245c62b884a8713))) (q (q (w 0x22c462b883a8de3 0xd0460786f10712 0x1cac3968a03150a 0x17742cd835f0e52) (w 0xb340e081bd02ca 0x1ce61668b7a8713 0x39dc2ad47a5866a 0x3c244e747fb8a26)) (q (w 0x1a1431f88b10f4a 0x212c24582e2902f 0x37f42eb85d28917 0x31ac31687ed0cf2) (w 0x213c7a78a431072 0x122c0a5832d066a 0x155c28385170a36 0x122e15f82cd000a))))) (q (q (q (q (w 0x122c48b813d0295 0xe243fd8817057e 0x371c696857515f2 0x18e43428c77059a) (w 0x6c0e78c1e8713 0x145c2898011002e 0x122e5568cfc839f 0x96c47a83891335)) (q (w 0x5943fd406d80da 0x22a41b6425b8b36 0x27dc6af8d930202 0x232c0b343898926) (w 0x122c0a08cfc8aeb 0x174e0088b348917 0x324446c895106d9 0x18e42498d5f13ee))) (q (q (w 0x205e2d6856311ea 0x277a465ca491101 0x22b455248d98fbe 0x277e14e891692a3) (w 0x21aa507ca8f00d9 0x186418382091696 0x1ecc578898d0d06 0x14dc22a8e6b0f7e)) (q (w 0x218c2f6806d057e 0x23d4592806d0a6e 0x3544ef4a4980da 0x29246ac8fb293bf) (w 0x3ecc0364a4980da 0x19bc21d8eec94c3 0x205c1ca8ba50926 0x158c04b806d0a8a)))) (q (q (q (w 0x248240bcdc70b5a 0x2ecc40b8c8112ba 0x158c5248a0f11ea 0x1b45308d590b5a) (w 0x17a44d3843c902f 0x205c4cb800b002e 0x292450788f50c72 0x10f653085ad0ac6)) (q (w 0x158c31c89a711f9 0x1c5c48148178b5a 0x23d45c08b9d01aa 0x1b45308d590bda) (w 0x205a47ec43d0942 0x151447a86890bc2 0x283c6e3806d1ab2 0x25742e98f2292bb))) (q (q (w 0x10f425088fd1766 0x292453085630b5a 0x307a21eca0f11ea 0x1a222e9cf2313f2) (w 0x14422a85d3071a 0x158c6ac8c471b8e 0x1b42a288f50c72 0x14bc03645d38b66)) (q (w 0x23f40d6892491fb 0x10f42d989a70ba6 0x10f650788f50c72 0x10441c789f914fd) (w 0x19840698a308ba7 0x37cc20b88170cde 0x16b44d385d31702 0x283c31c843d0ac6)))))) (q (q (q (q (q (w 0x1b45308d5911ea 0x6d41208a4292bb 0x6dc01c81d7006a 0x19bc4ae849d06e2) (w 0x198440b89c101a6 0x59c16685d31702 0x37cc02889a70786 0x283c47a80970c72)) (q (w 0x16b42b1843d082e 0xd60368a611ab2 0x125413382dd10ed 0x105c3308b350bfe) (w 0x2e042d685630822 0x1b46ac8a0f134e 0xd44cb800b0026 0x105c53085630b5a))) (q (q (w 0xd631c88f5087a 0x99c1c48b1905b9 0x205c28185ff0cde 0x104420b80970c72) (w 0x1b46ac8563087a 0x16b45d988f5188e 0x298450780351b8e 0x15145308dc70d12)) (q (w 0x2aec497403580da 0x6d665f806c81a7 0x2720dbc53700d9 0x6ec01886351652) (w 0x2e1c0b6816f05fa 0x252204ec313068a 0xadc07180f70d76 0xb340ef82230296)))) (q (q (q (w 0x29ec0b94241800a 0x28fc0eb8031056e 0x1b4189809d170e 0x2760c881b511ea) (w 0x59a21ec523035d 0x2194431809d0482 0x1b40db885b10de 0x216a04ec03511ea)) (q (w 0x23d404e82bf036e 0x22bc1be88b0813b 0x6dc68d8864893b 0x7b204ec035013a) (w 0x1cc0b98f4710de 0xc0a0dbc37d00c2 0x15b40eb872d181a 0xdf429b81b7056e))) (q (q (w 0x5ec70841b7857e 0xcc419286c302ee 0x17645ae840b05a6 0x25a41a085291dfa) (w 0x17cc39387290e5a 0x211438b835f0bea 0x59c18981b71236 0x1b423684c3000a)) (q (w 0x9020bdc2bf006a 0x213c42281b786fa 0x5ec166826d0483 0xd404e806d057e) (w 0x1e4475984d282f7 0x152430f84890746 0x20ec27b8df914ea 0x18e4236817b1162))))) (q (q (q (q (w 0x1b404e803511ea 0x29e204ec06d199e 0x142c663817b878a 0x27456383891bda) (w 0x6d401a8567012e 0x268c1208842813b 0x122c0878167059a 0xd4036809d012e)) (q (w 0x4242454241857e 0x27404b824104db 0x2c6c136883a8483 0x22bc458849d08da) (w 0xd404b88f50482 0x906036809d01ae 0x44408088a904c9 0x27604e82410926))) (q (q (w 0x44c4598adb108d 0x9062b3829d021a 0x24a4489837d03d9 0x2745ce852f1206) (w 0x1b40da803511ea 0x240c111891283db 0x9b44c381e084db 0xb34655870712d2)) (q (w 0x7b4521810b02ce 0x2741208b9d01ae 0x6d401a856711ea 0x1b429881e08483) (w 0x23d40da80350ace 0xadc42e8a5a83c3 0xc4c5c381d700ce 0xafc036803502ce)))) (q (q (q (w 0x7b41be8a43036e 0x240c4948913057e 0x23d40368b9d03c2 0x90404e81b5006a) (w 0x7862908846836f 0xc4c26e86351dc5 0x1aac0b3832d134e 0x11b415f888d00ce)) (q (w 0x6dc14e88b31206 0x18e40da809d0482 0xd42b388f500da 0x32cc4124067941e) (w 0x276033806d0a5e 0x5840dbc88d1165 0x2744d3816711fa 0x195c01a806d11ea))) (q (q (w 0x27603386390b66 0x1b40d6852f036d 0xd603388f5006a 0x59c62f8a11167d) (w 0x19c04e81b5006a 0x284201ac63911ea 0x25c2033c63905e6 0x307c132866105b2)) (q (w 0x2d3c1c68b6d0bf2 0xbcc2b18d591eb2 0x1a1403389a10b66 0x14bc5ff406d9be6) (w 0x2e744d0806d013b 0xbcc01a868500ce 0x1446f440679be6 0x108439340518b66)))))))) (q (q (q (q (q (q (w 0x5863b48cf280db 0x19e0b380671701 0x19a0d6cbff1181 0x59c31c82f31422) (w 0x6d657c80a880cf 0x11ec23a8d971ed1 0x7b6069899a836f 0x91c1dd80110a3a)) (q (w 0x125431882f306e2 0x90600784970926 0x9b61e187df07fd 0x90215bc0111d55) (w 0x16cc31884b104da 0x3c60b42418c72 0x3c1b74389897a 0xd40a681468843))) (q (q (w 0x108400d84e70d42 0xefc1e183890716 0x51e12089910776 0x1ca21c4c50b1335) (w 0xafc0eb835f1bc6 0x37cc3ad86731592 0x4c123855d06ea 0x24c41c4801b028e)) (q (w 0xe2c17988b5071e 0x14844cd438b90c2 0x32cc459438b8716 0xd4298cbff0777) (w 0x14bc430838f05e6 0x144298438b8716 0x51c29782f3006a 0x26f2028c16700ce)))) (q (q (q (w 0x169449182090266 0x5c2298cb3057e 0x22d42d98035085e 0x174e7b089228a63) (w 0x14c4200804f12a2 0x1443ca83890b66 0x9044c881470716 0x6d4033816705e6)) (q (w 0x175c151835e80a3 0x74c33e82bf0aba 0x24c41e1899b0cc2 0xdd41c7836d05ea) (w 0x125425f89910976 0x195c4498897082e 0xbcc45a86390b66 0x357c0278b0a828f))) (q (q (w 0x18e424989511c36 0x51c17985d30b66 0x1e543188990828f 0x225c1798147048e) (w 0x9061c88ad8828f 0x225c3ca83c3028d 0x18e42d986570482 0x11642d0414785e6)) (q (w 0x12ec2608631092a 0xe2604e80348547 0x335c1c4852f0775 0x195c17982a305ee) (w 0x2b82151c5b30c72 0xbcc01a809d813a 0xc8c200804f12a2 0x51c2d982f30546))))) (q (q (q (q (w 0x51c1b98246828f 0x16cc32b8241112e 0x10820a3c2f30c72 0x225c12081470786) (w 0x195c03381b500a2 0x59c17986390b66 0x24144b3892280a3 0xe6404e8067916a)) (q (w 0x122424984c106ea 0xe8c1328c3b0236 0x51e44b82f3006a 0x193c2f3809d1335) (w 0x124c2e88e1319e2 0x30ec08d803d0c62 0x51c17980350c72 0x266a04ec89704ca))) (q (q (w 0x1f720a3c92307b2 0x15b20dac91108da 0x251448886cb00ea 0x9065ff813302a2) (w 0x35c26083750369 0x23045ff82410266 0x6d414e8e5a836b 0x16b40dac2f3006a)) (q (w 0x29e417985ad028e 0x130c0d6899a8483 0x6d41798146835b 0x19a4344414794f2) (w 0xbc417b88770b06 0x18e432b8ab90976 0x12d42bf42478ac6 0xbdc44042a38c6a)))) (q (q (q (w 0xa8c33e42f18982 0x7e41378689067a 0x18b431a82f1096a 0x158c5a58221048e) (w 0x90432b8ab9028e 0x5604e80150c72 0x51e5c2839505e1 0x51c1ba81b500cd)) (q (w 0x2741e583c9092a 0xbcc24480150746 0x25f463e4067806a 0x6d445a89051246) (w 0x51c03384c101ae 0xbcc01a8489092a 0x541e583c90746 0x334c63e4067813a))) (q (q (w 0x6d445a89051246 0xf2c1d182f3006a 0x12e41ba809d002a 0x5603384bb01ae) (w 0x19c00a85ad048d 0x534596899a802b 0x542a282f3006a 0x384a00ac16700a2)) (q (w 0x19e61d811b007a 0x151404ec5131335 0x6d600b8c14828f 0x1ec20fcce5b1245) (w 0x19cc0fc84dd0236 0xd40a38689053a 0x3c32a8b8505e6 0x2ba110c6390cae)))))) (q (q (q (q (w 0x7e2057cbff0266 0x1a24110829d0926 0x540a382f3006a 0x59c32a8b8500a2) (w 0x2bc4cd42218c72 0x2be46080351222 0x14740fc817b0369 0x2214057829d0a16)) (q (w 0xbcc01a814709de 0x20e45558688815f 0x75c36a417b8926 0x248c09986bf1336) (w 0x241403a82bf02f6 0x16b42b18035028e 0x36120a3c0af1b8e 0x354c2c184b105de))) (q (q (w 0x158c31c866b0cde 0x25cc01a417b8b5a 0x371c179814702f6 0x371c0bd88c1015e) (w 0x5411082f3015e 0x371a00ac16700a2 0x1ef45d040af8d12 0x51e15f80050e9a)) (q (w 0x140a3887d17cd 0x51c07482b2828f 0x22d4482893109b6 0x2c920a3c915126a) (w 0xbcc01a814717fe 0x1eda0bdc4c30b5a 0x257c300834106c2 0x349457f87311362)))) (w 0x11b43c887870f16 0x22bc458849d1582 0x221916a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,135254628819094),(4,93694924242949546480697365),(7,163),(8,119860593524869),(10,136904701550644),(11,119860593524871),(13,119860593524883),(14,1121523316043735241),(26,16711999512),(27,46525048839010822730986271454626234386),(29,70126147164364328548991125),(30,120960574595205),(33,16912916633),(37,13209264929291949719559),(40,136904701452340),(44,1139536064345972893),(47,1139537711398125655),(49,1261055727171215367),(51,990909028359381125),(54,176477455302678),(56,1139537164662710374),(60,66527567814685),(61,178283314408939000453610389508),(72,4464589503479815667737),(75,1335320),(78,1121520017106182240),(81,1121523314164293729),(82,9335065910730336477337),(83,8458398706495535794414775813185561),(84,16913473761),(85,10134429749),(87,1135044010799046880),(88,4422080338314117699579800034803847),(89,14647097636781151133702),(90,70126147096801536703266948),(94,51513588692381987110068786394057326600),(95,554660008236449403129098764424),(96,119989687954832939647385604),(97,1013428127954018461),(102,140754468741339),(103,571997517233660919837176782980),(104,1031441426146336915),(105,16913186913),(106,16979255381),(111,1531274456545263635),(112,224857241894961),(120,76473819383094721889534152),(124,126450682503191),(125,25388475337674377253666820),(129,99516339626118),(143,881490688558545325553915420740),(145,76472859940697968619978892),(147,8486204891529061244949),(148,46525130010744942251767831227258888217),(155,1042377552306031876766913732630),(158,77380587521235446940540981),(163,564568365582352124131528122393),(164,67077592113190),(165,3726512548007385628713),(172,15385039467770273890324),(173,2150116177182228783602249391857673),(174,10133831718),(175,6913040425),(176,8560302679977648242821),(177,520010941839332877980816897041767688683564),(179,1474612),(180,42041886258686790832591912650101039251),(188,2150128559605231334346751075393563),(189,5050896941191304115251306820968541),(190,20804984882),(192,1013430876330262673),(193,77380513756812893495156941),(194,1121520016569073817),(196,636377653938295084474554318944),(197,7933005276386017091719),(198,1121531560635736217),(199,1914157400350056489),(205,8120885333),(206,85837127758382136922685460),(207,11843224059474545426452),(208,74357498236005668038746280),(209,328800158273970193),(213,60479649685552),(214,76171514141209270051733529),(215,66498963579883003948712076),(216,1387164214594281513),(217,74960817217960544197329044),(218,119860593524882),(219,68010121084113462272213138),(220,8265109703064537825376),(227,139102516093015),(228,1040449724912705683),(229,8120606758),(230,1720493268444061799),(231,1139534415615705294),(232,64685353223780759960363033),(233,9076843046387410649286),(234,487302628465916385529830490323858858819628),(240,9335047914476721061916),(242,13134568224772871004165),(244,10773132750418941878276),(245,10773348923201055662084),(246,16913473750),(247,76471347307691621823561876),(251,70126147164344535259332741),(252,68917036823248722171969561),(255,810742502202318980),(256,8043748803320638677191),(257,1026915284316102788),(258,5050894464706615051717605921816744),(259,1067478468093321348),(262,1612345298024521769),(268,10847144907794660253702),(272,37222684248040412920669069232530849817),(273,3726625148993387438100),(274,126455716831366),(276,3557007382),(279,28134854398303107606191469139650165886612687364102),(280,162730472685604),(281,8043744301370278731862),(285,8117414155484079988869),(286,75264155698207547941265545),(290,487342837693925946801428306417017550340162),(299,762601289780520574314646487046),(300,56494400865979539472231711412655800324),(301,5192923331458751030684900537082009),(303,76171514145711771711250580),(305,1031445275242373253),(306,9798992004),(308,222122824515637),(309,2069018730951779147328130038013958),(310,74357498236005667703390343),(311,102266259734690),(316,1013427027636887685),(318,8121065517),(319,1031448572636569773),(321,851279296895164548),(324,574473397570477072627467960454),(328,170428396429334),(329,1612459097813557295),(330,15681453008141989330991),(332,69823399119555766512722052),(333,1121531562514907305),(334,9335079439123485098071),(336,1153058409375146137),(338,1052282282542366818660633903170),(340,21475221545),(341,614066622311299973877240742008),(342,8032745358954830512807285652668457),(346,32946918338681888840368172),(347,8043730788922128744582),(348,1013430876397314193),(350,1396233538000797721),(356,2150173130585281484327152396025884),(360,169330495365149),(365,76473745609631424755228819),(366,102266662445202),(368,8486204891529061244976),(369,29140279599124),(377,136904701288617),(380,626467786025512740781800366233),(397,5132066192780510457893617891967128),(399,29059686441),(400,1040457422434017446),(402,229252201406490),(404,1153060607123661005),(412,841831266642862133021270769670),(413,170441214451765),(415,1139514621251829917),(416,3481969),(417,30528955942405000778661896),(420,10940022939),(421,138551150149788),(422,886463599641378489965073776712),(423,623991603715482566377810067624),(424,15385071001762416197637),(425,191),(426,7933005276387426435225),(430,76473007604735746594119816),(433,32704756601788351189812915342715224059542629457924),(434,51177306289150288878322039418528088070),(435,17614319690372887953074616395503091756),(436,32039670540121858879045636),(437,224307217989731),(438,887298196832829572),(439,896305396087570564),(440,950348591616016516),(450,20737638510),(454,9335097462319832735945),(458,1031444175731146949),(459,1031444175261311109),(461,1026937276964864197),(462,954875284611965060),(463,1026932878649892996),(464,959382182840967301),(466,611612505554079163135789801636),(467,8301863588419735814289),(469,9335092931777203462169),(471,55528894357545),(472,1657520382855127085),(473,8560329696077853892743),(474,616563963369094323334083297414),(475,12027736550504854511622),(483,1013427028240867476),(486,963883583378350214),(487,1035941177416278150),(488,1035945575865442438),(491,68010121075103512023670824),(493,1391668916484743209),(495,67077592113193),(496,557138912068595405627115962525),(500,66522534060052),(501,574474001627504458328219648134),(503,9445746396615218004120),(505,7896021699202881994838),(506,176477454934023),(510,1878047778421514269),(514,1567305453124878364),(515,8120885315),(516,990909029500035206),(517,15053020595190753755202),(519,616564265785079732419792806086),(521,544964694721667089),(522,932334193106534532),(524,126453501861990),(525,119860593524899),(529,1008859098793811993),(530,32987026718728),(532,123324010841229073163264048),(537,8449626711986783191181),(538,1153060606586691772),(540,8080633278769633886343),(542,626463553899457148871869874316),(543,1135045110847455431),(544,4787215711312213236697871265726632),(546,75264155698150365819379737),(547,32040113230447832239292460),(548,108210962383546307593183300),(555,184667377609375752),(556,1076480171736342663),(557,8781618567368733696142),(559,42540427923883355012757652057665847446),(561,193520556802127),(564,75264155698137170002124825),(565,1657385142790660173),(567,8560320689428623818916),(574,8043721778971679006760),(577,32988906012708),(581,1040449722295459972),(584,14647120165776485146642),(590,7822320299544079278120),(591,12101424440460393521157),(607,120960977641668),(610,495452589698654230),(612,20804984885),(615,14430027926),(618,118211393167510),(622,576944441355415021356473294996),(625,500913258204175573393513694477280084017156),(628,32988905996308),(629,118210788794503),(638,238054266839062),(640,262471399174598936929398964252),(641,9335160511064878801074),(646,4464598510128979419209),(652,1031448024424554697),(659,262472607989656995381565898772),(662,53174799168551011043756972159742959622),(677,40878121959863488758076323286667829273),(678,4706086068968265568331064403099785),(680,5679337159514763458467753305325593),(688,1445702215133593620),(690,968389928563171462),(692,74960042364633607356711057),(693,102762421355449467036540948),(697,7785431311701242953865),(698,64987621964039613358063668),(716,202317522141225),(717,1139547610023633044),(718,262471399174598938578800623644),(719,262472305868972655100534734878),(722,1071984270166769830),(723,1261074419674193925),(724,3969995475882491981817564496120655240205901844),(741,4095501482570561929220),(743,1612356293946564646),(745,15034138720),(746,1032498819066746063026261762121),(750,11275468849),(751,1639370194458083372),(754,7859245309593845407878),(756,14363033684),(757,138554371571884),(760,5903665252851260727429),(763,36573917189982056488345625),(765,1076486219453022409),(766,16040902830),(767,16040706222),(768,15385039471619370197028),(774,109958075646019),(784,1945622115810689074),(789,24763506705),(795,12544339966208680501321),(805,1108003719121936531),(817,4058698074115627458598),(818,9076816018191838306482),(819,138555311210682),(822,9445746396614412705941),(832,486445391383273513),(839,841887784256970507512711421961),(840,14361501719),(841,1769950938648330244),(842,9445872500153832145056),(843,30528070408622419048865812),(844,1751958533056086060),(845,1823994134176776196),(846,3318039),(847,1842008532686258180),(849,84632186827337429963423764),(850,900766659550552089),(851,810733705034899477),(852,1002816059322052934992117514246),(854,14227873876),(855,74659618875321500420219049),(856,3350793),(857,7674750867053080682629),(858,12618969118932506058783),(859,3481873),(860,13023761630398553096200),(863,1771072098453726347272),(864,2547760),(868,3449113),(870,3514649),(871,3547417),(872,762659319474213650280250245124),(873,3318043),(875,24696946735),(876,8302016732800453058632),(878,3219749),(879,3252517),(880,1000363149867216657154738290692),(881,3350821),(882,7647077552061305439342092087795732),(883,3252519),(884,207272371085353),(885,1261048029516038151),(886,3800484189479333339161),(888,93095700780472947628744754),(889,30528070408617471045214230),(891,3547433),(892,1769972931565568044),(893,76473007717344430653874309),(894,391839557940879368),(895,14499618272979467206722),(896,1819512527466643500),(897,1842030525603495980),(898,574473397090807682966138028164),(900,1535767607859421204),(901,270245117452124180),(904,3547445),(905,175925887311889),(907,60479649685545),(910,756683907134595081),(911,14942340130748496445506),(912,32038784983802034472189980),(913,1013427028106649745),(914,2621457),(920,3547457),(921,1139536064412590180),(922,9076843046387410387110),(923,202317387923473),(924,46733271146525),(926,3285319),(927,3318087),(928,3318109),(932,56494339993988603185526910993064755220),(933,12081062043),(934,3514697),(936,136903627808918),(937,837766848812695697),(938,74357719601440902301991080),(939,3318111),(940,756685010740740136),(941,1135030266232430748),(942,463910897149222919),(944,8194856082979735404881305390972934),(946,3514709),(949,8744738593318865789014),(950,24092983318),(951,131406069620886),(952,1612349146651181135),(953,4058770141607484588068),(954,123709889429532),(955,1261048030455603207),(959,138548264091780),(960,963850593599782998),(966,66526963794000),(967,1035908187637710950),(969,959366236432547864),(970,1008886589873487968),(972,15385071001765033975876),(973,3481957),(976,1013427027301343385),(978,5704687645),(979,1121514519010271333),(980,12683984918),(982,32946918338680239438708780),(984,9187446939736102576260),(988,495449291499372592),(989,8301994186211859808392),(992,1860053722890649650),(993,9445746396615687774361),(994,66525352632327),(995,16912146517),(998,9335065932723589333078),(999,1139534415078768788),(1003,66527366127657),(1004,11806461201007570575385),(1005,138548934582325),(1016,1139534415213011092),(1017,51177427936563469212387987540404125700),(1019,66527836299305),(1020,815235655193903188),(1021,77380587534781988608737440),(1029,4706083583113257596556229586518148),(1034,12544240880419607224340),(1037,15034138710),(1038,68008866444275232283885589),(1039,1117012568181407864),(1047,74357498236005667501834391),(1051,8121073686),(1052,127008023134415),(1054,77380587539282836839481501),(1055,77380587534781989078606024),(1056,170430141186079),(1064,626466576509383791248390987924),(1067,9445872513899338244253),(1068,8560194581489681236103),(1071,233653469503536),(1072,117111143178387),(1080,463918595274252313),(1083,9224493560170953719986),(1085,1837528577592639554),(1086,262472305979671135590367641628),(1087,138554371571901),(1088,1121523316177797284),(1089,1261048029516038161),(1090,1026937826452086931),(1092,5111776356745770318781379962781864),(1093,9187509990133503131796),(1096,1878056575655616589),(1098,60479716868155),(1099,120960574726291),(1100,9150490359409638965264),(1102,4645201700444790253693602452676741),(1103,9445872513899271258316),(1104,1153058408234393753),(1105,8043748802220925706402),(1106,74960817064825511073480744),(1107,9335065929424986906758),(1108,1040449725516685447),(1110,1040456322922389654),(1118,24696709168),(1121,117108525670534),(1122,45632484220935),(1123,32040113230447830024511492),(1124,58492928527080002236423596970835386388),(1125,75264192600718290529656996),(1126,756671263690883112),(1127,963886878959804444),(1128,16912916504),(1129,7637681711578803675270),(1130,186923084324932),(1131,1139537163924217958),(1132,74357498236005668173193351),(1133,1071983720276877513),(1134,123314344747336099095494722),(1135,1139534415078768836),(1136,136903627808903),(1138,66524480446484),(1140,1548409),(1141,7859141737249454194841),(1142,991292),(1144,139102919499972),(1145,170430141210649),(1147,7859069664260307075112),(1149,1116972980930379896),(1151,8120606749),(1158,262463237744553761984097738756),(1166,1585320400853246025),(1173,487302628465916385530236354725577230975042),(1179,262472305979671133941301526556),(1184,15090697706924220629017),(1188,14905446648647250255913),(1194,1013430875927552145),(1196,626473226892776360600414953525),(1197,2892057),(1199,3416421),(1200,3023205),(1201,1387155418501259289),(1202,3383639),(1204,3383607),(1205,170975736021012),(1206,29138736037908),(1207,46732801155094),(1210,5132066193385084093205220173611176),(1211,153937466564628),(1212,25636585575),(1213,139104932864219),(1215,391846156487073817),(1216,26390359646216),(1217,68009936495049693761577108),(1218,20804182038),(1220,25636487219),(1221,3578997151558109700116),(1222,3383679),(1223,10330559503190271901704),(1225,851228161550262280),(1226,1153060609405583580),(1228,3416349),(1229,16913473632),(1230,990909030104211609),(1231,1153058407294894249),(1232,1139533865390080096),(1234,95668787273862),(1235,1121531562716209305),(1236,833250051756556328),(1237,9445872497405590012092),(1238,9335178538108174434461),(1239,11806393642066029068341),(1240,3416405),(1241,3579082728199984545812),(1242,8707894651363880632489),(1243,9187491968584946090036),(1244,3514721),(1245,4058747622507487240223),(1246,3221536790),(1247,70125113957525223174881425),(1249,1040449725517078678),(1250,1013427028241260745),(1251,118210990096519),(1252,3137857),(1253,2629943),(1254,3355836454),(1255,6825997952935096811548),(1256,1112492474403037332),(1257,959379434061930644),(1258,1139547611433074913),(1259,169328347742228),(1260,3137905),(1261,11843170009681141792776),(1262,14647043593583743614985),(1263,9335079431974511476823),(1264,262470492037476332793191841836),(1265,140754200223928),(1266,9445633786827888050248),(1267,1139511872942481555),(1268,959370087072440467),(1269,116553869893655),(1270,262472607989702051718334824452),(1271,1153060607592718397),(1272,136904768676024),(1273,9445746396615486472337),(1274,9076843046387409870887),(1275,120960709206164),(1277,626466576951970530033482834068),(1278,1139527817807241364),(1279,9445872506202488275101),(1280,70126110207819738898301060),(1281,3416373),(1282,2693440830086247030804),(1283,2951807853050911178760),(1284,77379554481079565893968025),(1285,1914090321282146352),(1286,25692699239112873404039188),(1289,1603340297994674249),(1290,8188182576),(1291,77380439965325850861543593),(1292,725163659088871452),(1293,9076843046386672459944),(1294,127008023158982),(1295,3449209),(1296,101716101103669),(1297,633893310309017287112262819864),(1298,991280),(1299,1031445275377049801),(1300,202317522083857),(1301,127008023134358),(1302,3383655),(1303,1153060607123431581),(1305,274853518764904977228000968708),(1306,1531270607113969684),(1307,495455339417305156),(1308,991249),(1309,74356870952051296463822873),(1310,9224362942036186472595),(1311,968358042658701342),(1312,689133764974657566),(1313,1139528367697264668),(1314,4026941478),(1315,227052506890262),(1317,32988906012692),(1318,4026966036),(1319,3557007380),(1320,3557007385),(1321,170426852696089),(1322,3449161),(1323,21475328041),(1324,1013430876330582176),(1326,1139528917520195732),(1327,135254360367254),(1329,139102516387987),(1330,75264155693717694222860489),(1331,3375164),(1332,21475328017),(1333,138552760770713),(1334,74356870952060642312658969),(1335,1261037034399662085),(1336,15717068780757343856017412),(1337,8560320698775009566884),(1338,3726679202636424093766),(1339,20871856238),(1340,136903627808966),(1342,5071147160726751056049450047938694),(1343,9298203974172413624516),(1344,76171071437359852419358856),(1345,1139514621721690274),(1346,3449129),(1347,169328817643556),(1348,8412152194057900466201),(1349,176474166648857),(1350,851228161550262292),(1351,10201341976),(1352,154484739457046),(1353,74356870965571441194770457),(1354,454896001514602537),(1355,26391030841352),(1356,2695216),(1357,9335097462319832735908),(1358,3394583752915957235732),(1359,712789),(1360,27716804678),(1361,20804182054),(1363,5497566633712541106244),(1364,9334710100518767632471),(1365,1139532216055480416),(1366,968358042658816132),(1367,11363577184513824161817),(1368,812187196989031197201966637124),(1370,1531278304836354068),(1371,9335178530960543686844),(1372,140754200363239),(1374,53332488560700),(1375,3481897),(1376,193520556802121),(1377,2621481),(1378,1612398075388420194),(1380,959370086870974611),(1381,1040457422433755271),(1382,1108003719927685321),(1384,12544240884268099321929),(1385,180871340654600),(1386,1603340847750209572),(1387,1787965337157812228),(1390,21475827757),(1391,32988905996310),(1392,117659019255848),(1393,14362091606),(1394,1753185),(1395,9076870067985173766183),(1396,12101392913613734617113),(1397,96717976576180674074034180),(1398,1878122546353291284),(1399,2621617),(1400,3547447),(1401,13208976760489254903891),(1402,10920801280799883444249),(1403,75263749797769335767507092),(1405,1387155418031357977),(1406,1026930671908069381),(1407,3579082725450735714312),(1408,486445391383396400),(1409,1040384846075437081),(1410,1783483730447679532),(1411,20804755494),(1412,14610298737421724516418),(1414,46732801204249),(1415,574474001812048486650481025181),(1416,1139528917520195718),(1417,6896281736338326593711902633959430),(1418,139102582906910),(1419,1135044011805704416),(1422,3579051196404717559828),(1423,2531609),(1424,6789163017631221293095),(1425,7748152847443435870651825453908012),(1426,11275083816),(1427,3481929),(1428,1040449725516660871),(1429,226526508171317),(1431,227063580770407),(1432,391858252255797268),(1435,11806461201007570526230),(1436,71637267518359673010102420),(1437,153934379556871),(1438,26389956968468),(1439,1139528367697231896),(1440,1657385143259996197),(1441,136351858229289),(1442,304565289076457720656460890156),(1443,9445872477612233072813),(1444,544993833457491990),(1445,1121523316177813670),(1446,135254628819142),(1448,1121517267924459682),(1449,1135044007711441049),(1450,1121531562515046584),(1451,176478998831121),(1452,414377897042878489),(1453,11437458731452430729220),(1454,32946955232168386186657838),(1455,262470492295739760873408970758),(1457,14362534021),(1459,1013422626637553797),(1460,226506777952304),(1463,1139537714687090857),(1464,1819630178432040989),(1465,6912548872),(1466,574473397349116151990498689177),(1468,1153045214363123869),(1472,2064598),(1474,136904701681848),(1475,9334881263145278742681),(1477,238071984275478),(1478,6896653167013176954001666823831620),(1479,990910129817165977),(1481,126458065182804),(1482,959382182505652377),(1483,1022420481855627428),(1485,1022418282630906004),(1486,1139528367697362984),(1487,968391031027835033),(1488,13577236034946177826844),(1489,8781690636508180562086),(1490,71335183677961896652873934),(1492,1720571877619720230),(1493,8449437547608159715461),(1495,1139547059529613432),(1496,1040457422299537541),(1497,1121523864993964185),(1499,7220787912409933663549492291813412),(1500,66497856797758229383905413),(1501,1153045214430617801),(1503,8560221605838372503688),(1504,1130533264211607716),(1506,7382859824),(1508,136904701452472),(1509,170430141087775),(1510,1153045213960839369),(1511,633901773896644841369205645522),(1512,207265190248496),(1513,21475270685),(1514,6641530511650326749316),(1515,9335174023513430990996),(1516,11363649242107861958661),(1517,9335178538108174377117),(1518,1139527816062607517),(1519,102762421323924269040902169),(1520,1477234008990973960),(1521,3579051200253008257049),(1522,3394583752915957219336),(1523,99135643833552435346219033),(1524,2302000),(1525,26389956952072),(1526,1032498819066746063026261762116),(1527,9335174023513430991036),(1528,9298271529816292950212),(1529,77380587620352029118365877),(1530,15384967400829514850324),(1531,1787965337627713540),(1532,6510313489),(1533,13134568225872584286281),(1534,991273),(1535,8412530502476195242009),(1536,15053020599039849799746),(1537,135254628819079),(1538,1139540462862303411),(1539,77380587521265688409940052),(1540,1261030437598470149),(1541,4021840609816753848364),(1544,1603411766250340388),(1545,3023129),(1547,7859209291242790887558),(1548,1139527817807634633),(1550,16643981409),(1552,20804460563),(1553,20803952659),(1554,1531277205727518788),(1555,981897982156275784),(1556,3088432),(1557,207263780880409),(1558,414377897042845716),(1560,1139536064413335652),(1561,202326045212752),(1562,7674777890300112208007),(1563,127008023134409),(1564,193520556744781),(1567,196819494412358),(1568,108208011408954305232699493),(1569,454916893577650201),(1570,7859249834636969386117),(1572,24696938576),(1573,1139547610023633080),(1574,170427658002457),(1576,15090697706923750531080),(1577,8486484173537817460935),(1578,210014908588079),(1580,3129451),(1581,210027525054511),(1584,1139542110049312935),(1586,170427591024662),(1587,1612464595372122159),(1588,1261054627659587589),(1589,1153045213557817489),(1590,6896281739058667973788143892611076),(1591,1612345298024783945),(1592,8188182588),(1593,66522131382292),(1594,83016349327368),(1595,1153058410314539060),(1596,77380587498732848476881044),(1597,13134536697925876686916),(1599,2621629),(1601,108312969494662),(1602,10920927381589449711621),(1604,1400679964164792358),(1605,1265537886321950728),(1606,1387137825643929620),(1610,195720251220036),(1611,25636487227),(1612,1396143374825938969),(1615,140752589529248),(1616,981902380337037398),(1617,3547196),(1618,1531274456948449348),(1619,32987026735124),(1620,76473265944715673285705885),(1621,11363649242107862130708),(1622,2951807851951399550984),(1625,127008023158985),(1627,8560329699926614810760),(1628,8412674679794329354372),(1629,1153060608130384091),(1632,1108003719927234706),(1633,139102448705566),(1634,1603336997244870697),(1636,2941239),(1637,1824016129711505474),(1638,1783483733065171010),(1639,13422567496),(1643,1040457422299799716),(1644,138544169787417),(1646,14462706768234515324934),(1647,9335169515514951745656),(1648,959366236431695900),(1650,102762421292397422382063641),(1651,968391031363379333),(1652,56628070391830),(1653,127008023060630),(1656,74357498236005667501834374),(1657,1044949476249747589),(1661,15384998935374231478297),(1662,1040449722295435396),(1663,16040706225),(1664,16040730798),(1666,6198808653876867432469),(1667,8276134275408166776910129364803650),(1669,1067478469435760772),(1670,6653437517734143567478510691319833),(1673,170431214927919),(1675,421967749342159459622477478531062644752388),(1678,8707894651364685815941),(1679,881501563282706316697627066372),(1682,1589821251701121029),(1683,13422485576),(1684,1153045213558153376),(1685,1835095),(1686,1139547611433017528),(1687,1139534415078654100),(1689,544994935452770372),(1690,233653603532848),(1691,12101519022649973981192),(1692,1603411766250586180),(1693,6789217058628868120709),(1694,6789122481387425898629),(1697,136903627292819),(1699,828750302635262087),(1700,30528992813381748808515604),(1701,68915560935102388437680260),(1702,1139534415614607388),(1703,75264081708555524902273188),(1705,1121526065091354820),(1706,1108003720128938134),(1707,7859128219301800099880),(1708,1121527164602982497),(1709,64381498707634834069553192),(1710,210563859578960),(1711,120960709206212),(1712,170428396429350),(1714,1031445275242807497),(1716,1477220814515544081),(1717,623991905946996016830192525476),(1718,9445872506202488479932),(1719,12544240884268099248148),(1721,196819494387759),(1723,222122824515613),(1724,153933305790469),(1725,981897982155882520),(1726,8120557590),(1729,8120606742),(1730,9224480049372071608498),(1731,8449455562006065258644),(1732,1013430876330598560),(1733,74357498236005668240351430),(1734,9076766473643906711686),(1735,118211392774279),(1736,1139534415481462938),(1737,120960574963845),(1738,7268863942938726662278),(1739,1013429776953188487),(1741,2793783),(1742,118210990121095),(1743,9150287705672744869909),(1744,9445746396614144237717),(1746,1031442526463664276),(1747,136347495702615),(1748,47831977345055),(1749,227056064061513),(1750,1819512527667970077),(1751,1261055726097432584),(1752,193520556679197),(1753,990909029500035205),(1754,1603336999258398788),(1757,1031445275242733716),(1758,13134536697925339783204),(1759,8449599694788474871961),(1760,1603336998251765833),(1761,66498779337645340180627590),(1762,8120508433),(1763,140754200355045),(1764,175928101806101),(1765,1261030437329993745),(1767,1950181790396620825),(1770,15090882344060360769542),(1771,1031441426750709908),(1772,8560329699926145007752),(1773,9335178530960543547549),(1774,9335169523762027266236),(1775,7932928713543084351635),(1776,1139547610023649464),(1778,16846086279),(1779,13578190803563866112045),(1781,8560302670631463428232),(1783,170427859329049),(1784,9335178530961348853917),(1785,140754200355017),(1786,11843246591219194896409),(1787,202315508604967),(1789,4026941462),(1790,21475172369),(1791,170431214952489),(1793,1139547610493542625),(1794,911157118063833467322133741634),(1795,13245091034087286947865),(1796,135254360342663),(1797,130307430326444),(1798,16846086294),(1799,9335065929424987136153),(1800,93702007797175801308446738),(1802,14429773959),(1803,9187523510829668032647),(1804,9335174021312796885161),(1806,4058770140507771895876),(1808,68010121088617062100770900),(1809,14429528199),(1811,1261048029516054545),(1812,1441292635227504860),(1813,127008291610825),(1814,24092491814),(1816,1139528917520589001),(1818,1139528917520195737),(1820,8560329692229227577479),(1821,6896712543703496560642099014475796),(1823,1031441426146295955),(1824,210014841978902),(1826,12544168821175965876229),(1827,170432422879279),(1828,14430027955),(1829,9076766447255224893572),(1830,1022438075987951764),(1831,684613669652701208),(1834,9150292209824074612856),(1835,252559716987521837668862312452),(1838,382838957232504857),(1844,1319612968828518444),(1846,3557138452),(1848,262470492037476332790507159556),(1850,954848886466486293),(1853,64987363763653682459099268),(1854,9187528014426543653016),(1860,633901773896604304574043013321),(1861,990909029500002437),(1862,8117526773515532419205),(1863,8117526774614708363397),(1864,126034243319974085320417305),(1866,1333121018059104264),(1869,66526963793937),(1870,1121522215726686392),(1872,29058572310),(1873,1333091880732368901),(1875,227056063782953),(1879,170981440938022),(1880,1585320400316342301),(1883,99135643833548586854195225),(1887,1139534415213011140),(1888,1139534415213011077),(1889,102762089250996398223433765),(1891,25636429875),(1892,1842030525804879918),(1895,274848683283127074027672223748),(1896,13134536697925339521029),(1899,14647012054643396198404),(1901,1112492474403037348),(1904,1153058410315161801),(1905,7859159753297432559769),(1906,262470492037476332793191866414),(1909,8560221605838170685575),(1913,990909029164490905),(1914,202315508867120),(1922,96717976684280812919078941),(1923,262474118076930293647676858374),(1926,210030746722374),(1928,25636429883),(1930,876631),(1932,8449568166842304110745),(1933,9150490368207477612664),(1934,11275001896),(1935,10201260056),(1936,202317052379177),(1939,1035947774888738918),(1940,180325209153604),(1944,981897982156013608),(1945,59243416400319521383055493),(1947,53175367061162516977590561641689399302),(1948,202317320953929),(1949,1819512527668027438),(1950,8264952076524132671509),(1951,111229735725244657940938832),(1952,1603338098971279396),(1955,725163654659670032),(1957,8264843990133075779605),(1960,8449626716386238996644),(1961,1387164214124494893),(1962,16643981399),(1963,1013398437112283152),(1965,991279),(1967,13134568224772870938629),(1968,15033172055),(1969,15089819494548301324294),(1971,25636585519),(1974,9150598491985956544632),(1975,9150598490336890331256),(1976,623991905946996022877976330372),(1977,56631627259945),(1980,262463237855234218179547938820),(1984,16913268823),(1986,70126184003803232857030790),(1987,74961702832839809687953528),(1988,3023169),(1989,1153051811836035277),(1992,8782530966338520241272636886368262),(1993,1112516666678870180),(1995,193520556802065),(1998,175929175703597),(1999,1657385142521823249),(2001,123314344715804304164331586),(2002,810742502202318983),(2003,1139540462795194525),(2008,262463237855234218180017823750),(2009,15301640289),(2010,66527366406197),(2012,202317388111917),(2013,792313664112040562865685569542),(2014,6491064351629503745803994167164934),(2015,1013430875927584913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692196 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152a120ca9917cd 0x3a546428b5b0242 0xdf43b38af10dee 0x2c4a123c2bf00ea) (w 0x11841238ad1118a 0xdf415f824108ce 0x2ffc48a8935120a 0x130c0b380050442)) (q (w 0x24c45ff88b68443 0x18e40bd82208483 0x130c120801500a2 0xd40b382f30b5a) (w 0x83c230826a82f7 0x54c57a8be715d2 0x1d8c36786f7164e 0x1d41be80050ece))) (q (q (w 0x2e743e34153857e 0x245a151c8b1048f 0x4cc03a8a9f0686 0xbbe54f89008567) (w 0x2a7c48a42b38566 0x5ec0fc82a30566 0x1440b382f3006a 0x21920bdc5ad002a)) (q (w 0xafc01a80750dfa 0x1441778015153e 0x1b642ac42a3802a 0x309a177c1bf16f2) (w 0x19fc31688391f16 0x1a1428d834517b6 0x176c56a42f192f6 0x2d6c4c783090456)))) (q (q (q (w 0x321422f8121137a 0x25a44af8a850d92 0xd7c39387290e56 0xd431c82f11086) (w 0xafc483890b001e 0x24044cd897b0d0a 0x9aa178c5451206 0xf940ab8599089a)) (q (w 0x83c52a86c90682 0xd7c54b872b0e5a 0xc8e15f8075000a 0xc8a0e8c1d11249) (w 0x6d21a1c55308ba 0x4840a941b58036 0xf1424484cf094e 0xd0c27781cf1072))) (q (q (w 0x162c4cd868512f6 0x54e1be80350a8a 0x6d21a1c1bf13e5 0x6fc1a18b7918d6) (w 0xf8c13581568687 0x1cac1078a550d92 0xc8c1af8a9708c2 0x9ae15f8075000a)) (q (w 0xc141b5865d0c41 0x308c0aa894116be 0x2bf44b486c906d2 0x1c9c3958731041e) (w 0x2a5c135846708c2 0x24fc15f832306be 0x1d4002858b02a6 0x54e01a82f103a2))))) (q (q (q (q (w 0x25a454289eb0179 0xd7c54b87270e56 0x246c01a8075000a 0xbc40a982bf122e) (w 0x5402882a30b5a 0x19fa05ec17b02ce 0x15bc39785d718fe 0x13bc30d86cd0d0a)) (q (w 0x12bc25585a91336 0x151400289b112be 0x127401a88af02f6 0x22c42d688b700a2) (w 0x540b382f3017a 0x544095885a82a7 0x9ae68281530d8e 0xd405e88b1029a))) (q (q (w 0xa8e0b382f3002a 0x6fc3fa81a310b5 0xd4457817b0546 0x22dc0288015093a) (w 0x59c17985ad017a 0x27ec06b81528347 0x15146b4899b0e8e 0x127401a88af02f6)) (q (w 0x2f445b8051002a 0x68c0b382f30b5a 0x1a1428d834282a7 0x54c3fa899b0347) (w 0xbcc05e817b0a8a 0x22c40a6826b02ce 0xbcc05e8015006a 0x91c45940bd82ce)))) (q (q (q (w 0x14bc48141539162 0xd422281f882f7 0x7e422282b283f3 0xd45c089a102f6) (w 0xbcc028801502a6 0x380c5c0417b82ce 0x24120bdc0bd02f6 0x22bc01a8bff05e2)) (q (w 0xe5c44041f985e6 0x1c73d824783fa 0x18e41798a1b001e 0x1d52135c5631c2e) (w 0x21dc21f866704ce 0x9947b882d90822 0xa8e31c88890ac6 0x160c20881a10bd5))) (q (q (w 0x132c15181fd048e 0x222450d8e1704d6 0x6b417986390ac6 0xbcc01a801500a2) (w 0x6860bd8167017a 0x145fb801f19f9 0x3744b58c22835b 0x3760028cad13ba)) (q (w 0x333406e81210359 0x22c424e84f508da 0x8840a38bff1176 0x130c120800f000a) (w 0x14431c81f902ce 0x130c1798035002a 0x59c55c868502f6 0x39c206ec0bd0342)))))) (q (q (q (q (q (w 0x308c6348b3b1872 0x25a436489b90a66 0xd7c393872b0e5e 0x240448282bf0a52) (w 0xd4002890b115e 0xd415f8468828f 0x2ae434280dd028e 0x59c1798051002a)) (q (w 0x22d200ac0bd0342 0x1a1400a8051964a 0xbcc05e8ab90342 0x158c465401582ce) (w 0x29dc18440bd8b5a 0xada06ec61f0c2e 0x284c6664017802e 0x494232879b13ba))) (q (q (w 0x2a745f289b30ec6 0x51e1be80051ade 0xaec15886071645 0x30e42a4835f0a66) (w 0x1e1c39480050a52 0x8bc0ab417b8fc2 0x1ec1578b048343 0x55c092812f17ee)) (q (w 0x9dc0a8835f065e 0x258c5578cab17b2 0x25a450186cd0e4e 0xb3400287150e36) (w 0xb7c1d5892501de 0x1ee01a814d002a 0x1b244dc88dd1191 0x1cac39785331362)))) (q (q (q (w 0x1a7c147835f0e52 0xc1c611812f1cae 0x162c6558bd9130a 0x249407782cd000a) (w 0x53400a82df0756 0x8b478341ad806a 0xd7c0ab833318b6 0xb34183835b065e)) (q (w 0xa3c14b81aa83f3 0x8b62138d0c8443 0x2d2c11c8fa51349 0x5416f84550bf2) (w 0x12543308d84845f 0x2e942f08ca08473 0xb6a11cc2dd0472 0x148c0da4241892e))) (q (q (w 0x366c25542478a1e 0x14cc3a1822c84d7 0x1c9c3818ac1135e 0xccc1588b271372) (w 0x1c6438d8969065e 0x145518a45139a 0x3c1a116c46d059a 0x1ddc1ad8277865e)) (q (w 0x280c36687271ea6 0xa5e38a871b12d2 0x1ac5378b1f17b1 0x3ce44b08a128547) (w 0xa8c27a8bf7199a 0x3bc4b78005028e 0x1cbc4d74147859a 0x2fdc4ee8a6f0d9a))))) (q (q (q (q (w 0xabe0928005199a 0xabc27a83771365 0x25bc0a3893f08da 0x4bc72b42b381de) (w 0xa8a15bc9851846 0xa5c15b42a381d6 0x162c11682978442 0x53416f83ab000a)) (q (w 0x5416682a31236 0x83c37942b7806a 0x252424142db825e 0xb6c34d81df1236) (w 0x1a5c06d82a3000a 0xd400a82cd056e 0xefc00e840e81b7 0x159c06d89010b66))) (q (q (w 0x5416f83ab1226 0x2d4200ec035029a 0x81c7d340db801e 0x264587821f049a) (w 0x81e2908db30812 0x16d4103822d1205 0xafc16188b31002 0xcb415380db1252)) (q (w 0xb342c58a45139a 0x53400a82df0756 0x81e2908567006a 0x18e455c8e7d0ca9) (w 0x5416f8035029a 0x292c1108276856f 0x24a44818e6d0d2e 0x13046af80d70443)))) (q (q (q (w 0xb7c1d582cd0b16 0xb6e00a8035029a 0x292a16ec3cb14f1 0xb7411042f1865e) (w 0x376c31689fd01ae 0x99402082db1a16 0xb7c1d582cd0b16 0x298c00a8035029a)) (q (w 0x8862b382070a42 0xed44818c431165 0x2c6c986310926 0x53400a82df0756) (w 0x77c72b42db806a 0x292c241812501d6 0xa3416680051bf6 0x884020832d067e))) (q (q (w 0x542c582db04ca 0x1484531800f006a 0x202a110c2070412 0x10042d28d01053e) (w 0xc5c13280870786 0x8842d98bc91b66 0xd40a682070412 0x1484531801505be)) (q (w 0x6d200ec01d0ace 0x211a103c50b0a3a 0x28ec14b422194a2 0x1423682a3045a) (w 0x32cc421422d859a 0x162c528884f045a 0x7411084930c72 0x540a682df0756))))))) (q (q (q (q (q (q (w 0x2944422422d806a 0x5401a801d045a 0x245434282b6803b 0x148406d422d803a) (w 0x6245288849052f 0x7411682b70d0a 0x5416f8035029a 0x33e0678394803b)) (q (w 0x2b2c5d88d5f0f2a 0x2e1441c8317040e 0x1a140c489310926 0xb7c01a814d056e) (w 0x520c4c00f002a 0x25b2116c03514a2 0x2c4406b8b290242 0x124c116884b14ba))) (q (q (w 0x5416f83ab124a 0x3282151c035029a 0x8f411788f11bb2 0xeac66b838f071a) (w 0xd40a6801505be 0x2dbc5c285ad0ac6 0x99c0098238847b 0x158c0e985ff079a)) (q (w 0x87c12087808473 0x8e42fc873504de 0x5416f83ab0c72 0x158c0078035029a) (w 0x8f45d88b6f0b5a 0x9940678d5e8473 0x124c41c8acb040e 0x356418b8bb10472)))) (q (q (q (w 0x5340c482a3170a 0x3c00a82df006a 0x380c3568914819f 0x7406789170b5a) (w 0xc2c1ba826a803b 0x122409088810412 0x20e43b7822f1696 0x7407782cd078a)) (q (w 0x5416f831716de 0x33e01a814d170a 0x283457d86170709 0xdd40b480bd03ae) (w 0x17b407784a1059a 0x28c67f81f704ca 0x746ac80cf03a6 0x2b2c2b185ad0c72))) (q (q (w 0x2e1400a82df062e 0x13b205ec035029a 0x19a40da88770e96 0x2f46a985e10cde) (w 0x28c0fb82650936 0x2b2c06781d319fe 0x16b46ac85630c72 0x5416f8dc7062e)) (q (w 0x28e01a814d170a 0xa344b48f071545 0x8bc57d85ff0e0e 0x89c00e858b03ae) (w 0x5416f831716de 0x2f601a814d170a 0x824783828d0e69 0xabc0d040cf8b16))))) (q (q (q (q (w 0xb0c27a8a030d9a 0x273433187150e36 0x22041ba80cf1546 0xcbc092812f017a) (w 0x24a47368e5d12de 0x17b418b82270146 0x158c2d68b851ab2 0xeac16680050c72)) (q (w 0x54077814d05be 0x7e2051c035003a 0x280c4c686cd0e52 0x4bc0d687070e1e) (w 0x162c0a3896f00f6 0x2494494801d01de 0x5416f83ab0146 0x299203dc035029a))) (q (q (w 0x1ec05184a1115a 0x5401a896f0242 0x5415986a5003a 0x1ee0518035003a) (w 0xd415b86850845 0x7603d8015003a 0x2a7c491407b8d12 0x1ec6f940a3922a)) (q (w 0x336400e892080f7 0x2f600e8035002a 0x364c27680cb06d9 0x2a403d40cb8972) (w 0x11ec0da407b803a 0x340058d8c819f 0x124c01a814d0c72 0x1b144b48dee801b)))) (q (q (q (w 0x2ca443a812102a2 0x32e406b81050efe 0xd400e807b002a 0x74057800d0926) (w 0x7442a80bd0a8a 0x256c7cb400d845a 0x344cd407b9b96 0x74497400d803a)) (q (w 0x2c0c00a400d801a 0x744cd8035001a 0x59c18889e4801b 0xc440b340158c7e) (w 0x240406a8902803b 0x3a2201acc4b1bc2 0x2f628980af9aca 0x24040b4c0d50151))) (q (q (w 0x68634280a88313 0x31340d6c9cb0e49 0x210c17788630ffa 0x68400a82cd14a2) (w 0xd405440158312 0x5600a8821062a 0x23ca01ac1a10ca1 0x1b6448187fd035a)) (q (w 0x144c066855316a2 0xc440b3899b0d0a 0x62600a88870a8a 0x6240d0cc4b0151) (w 0xc540c24189802a 0x5600a81891042 0xa845e68bbb1af5 0x266c3428513019a)))))) (q (q (q (q (q (w 0x33600a85bf0a8a 0xa84328863b167d 0x16fc06680a90d0a 0x386405440cd802a) (w 0x26b434887a88313 0x18ec1668a511486 0x2a434286510c46 0x7de06680150b7e)) (q (w 0x7dc0b383110311 0x125c0db4189802a 0xe3c28c8d650806 0x2f345dd81b483ef) (w 0x266c342851312f6 0x62600a85450312 0x110c4d8835118d9 0x175c277824702f6))) (q (q (w 0x25bc33c867b025e 0x24a472e80ef065a 0x14bc16689130442 0x1944311863b167e) (w 0x176c0f1877283f3 0x11ac49541e38576 0x1c3451683410a66 0x8862af85ef0e0e)) (q (w 0xd32116cc891545 0x8be2f787ab0a66 0x1c12118c2110461 0x15cc4d38f850016) (w 0x16e400684bd0c4e 0x2d3211cc0d1071e 0x29f425d423d8c76 0x3ef2120c6610a16)))) (q (q (q (w 0xaec1488721042e 0xd6c4c2830d0562 0x1cc457886cf06be 0x2304342805084cf) (w 0x1fa43d58f0c84d7 0x18ec2498acc8543 0x35cc6648c988547 0x1e4412242af842a)) (q (w 0x17bc36286cf145a 0xe1c0f38d48848b 0xade2858cba8567 0x187430d856b155d) (w 0x1f2c4d887d50e22 0x2d042b842db81de 0x45c6ad42dd8bb6 0xbbe0cd88cc822f))) (q (q (w 0x1f22179c38f16e9 0x2302182c7d51716 0x23dc188c4930f9e 0x30e0618166862f) (w 0x59a08cc11902cd 0xb640b3410b8216 0x195c2be8d4a85b3 0x267426086270c6a)) (q (w 0x18fc4d48af700ce 0x3154308432382ce 0x71c48d43518bea 0x11fc710436192a6) (w 0x93417b825086d7 0xc4e189816686e7 0x59a17dc2fb02cd 0xbf40b342ff85fe))))) (q (q (q (q (w 0x44e089816685fb 0x59a180c30102cd 0xb7c08e43038606 0x45608a8166823b) (w 0x59a07fc0ff02cd 0x43c0b34107820e 0xbd617a8166821f 0x59a08dc11b02cd)) (q (w 0xc3c0b342f785ee 0x7ce0f98166861f 0x59a16bc2d702cd 0x7d40b3433d867a) (w 0x7f60fe816683eb 0x7fa18cc2df0631 0xb7c1a541ff85be 0xd161a281668697))) (q (q (w 0x1d2a1c2c99d02cd 0x2e540b3438985be 0xe5e5cf81668717 0x59a1d5cb8d02cd) (w 0x2a0c0b343b5968e 0xf265d581668777 0x59a1e6cb9702cd 0x2fcc0b343d99736)) (q (w 0x103e5f6816687c7 0x59a210c88502cd 0x31840b3443f98f2 0x11366ab8166888b) (w 0x59a22acce102cd 0x361c0b3445f9b7e 0x11a66ca816688cb 0x59a23dc8a102cd)))) (q (q (q (w 0x1fe40b344839c1e 0x12d647581668963 0x59a05ac2df0169 0x2e3c0b344cb99ce) (w 0x143e6e181668a17 0x59a291cddf02cd 0x28bc0b345319a76 0x15ae60b81668a97)) (q (w 0x59a2b6ce8f02cd 0xb7c79e457d9db6 0x169616f86a68aff 0x59a052c0a502cd) (w 0xe940b345ad93a2 0x16ce5c38166874b 0x59a2daca1702cd 0x279c0b345d197ba))) (q (q (w 0x7be0f781668bcf 0x59a02fc2df00bd 0x34740b3435d86ba 0x17fe16f8bd48bf3) (w 0x6ca02cc05902cd 0x2ecc0b341b385be 0x18e677181668c43 0x59a327c89702cd)) (q (w 0xb7c14144dd89ba 0x198e43081668507 0xc6a333c9e902cd 0xa240b3431b85be) (w 0x10ce16f84328513 0x1102334c6fb02cd 0xb7c21c444185be 0x19ae3c981668873)))))))) (q (q (q (q (q (q (q (w 0x59a081c10302cd 0x10c0b341238246 0x19e653581668087 0x8121a7c2df069d) (w 0xb7c2a6420585be 0x1a5e46881668a9b 0x59a1aac35502cd 0xb7c2b443f387e6)) (q (w 0x1a8656481668ad3 0x59a352c2df0e09 0x19c0b345d58baa 0xb7e16f82f280cf) (w 0x2dc20b3c37302cd 0x2f62179c35f1c8e 0x2aba1b9c387146a 0x9401184ab0c3e))) (q (q (w 0x247c0068918804b 0x157c2f7834c8d4f 0x1aee227859e8d57 0xf9611a8ae707c9) (w 0x2f82361c1091e65 0x148444f46d595a6 0x7e431186271832 0x6242df89230ca2)) (q (w 0x1a0452888b3108e 0x7e6481814d0ace 0x55c09280230d35 0x91457d896d1e76) (w 0x91616680ef1cba 0x1abc11f8bbf040d 0x16e41c78f510972 0x8ba357c6270c4a)))) (q (q (q (w 0x3cec39f82450e22 0x25b409782cd1cba 0xac44e6424581de 0xd9425746d9842a) (w 0x13bc0bd8a031362 0xcb409781250cf6 0x244c0778e5d12da 0x194432c86230d5e)) (q (w 0x24942dc82cd1252 0x349461c417b844e 0x1a6c2998ccb11ba 0x4940978f3b1d92) (w 0x248a357c96f1cba 0x240c497818902f6 0x63c38c8dfe82f7 0x24942dc817b1166))) (q (q (w 0x14844ca417b9206 0x248c12289130ca2 0x211c10a81890b7e 0x294411688b30bae) (w 0x5ec2af8f7303f2 0x17bc47189291206 0x1cc44d7417b925e 0x182470e87bf06f2)) (q (w 0xcbc55e41f988da 0x7e42ec8b5d0a02 0x7e652885330a52 0x1f846118c971a2d) (w 0x248c28d80a70e2a 0x3bc0a3837d0566 0x157c16688e31252 0x2944423822d042a))))) (q (q (q (q (w 0x148441f8922828f 0x211c0a3891303f2 0x78c1168a51042a 0x238c49485670abe) (w 0x51e49785ef07a6 0x2fbc06b832d1499 0x3cda0fcc92f17ae 0x2634092868313de)) (q (w 0xc1410b87310e22 0x1f5c0e587d50f92 0x238c0fc892d0c8e 0x144c49285ef059a) (w 0x85438041f9925e 0x379c27085430eae 0x4ac6378683192e 0x1c44516898d0682))) (q (q (w 0x1f543e487d1060a 0x24a449686470396 0x1d22122c5ef059a 0x1c3c516876518de) (w 0x19ec19689630e0e 0x196c30a86170cba 0xb241f3437981de 0x345c01184af0956)) (q (w 0x308c57d825706ca 0x2bc438889b114aa 0x1f843f18211042e 0xde44bc81490fd2) (w 0x211c28d883d051a 0x244c0778a511cda 0x24a40a3892503f2 0x17bc16688e3111e)))) (q (q (q (w 0x1f220fcc923125e 0x191c0e5858d1542 0x7e20e5c92d048a 0x24bc49181cb0d0a) (w 0x1ac1bd86d48397 0x325c68b89e101d6 0xb344b4898d1846 0x7e62f785290a66)) (q (w 0x2b043048ec910f5 0x1c9c3c287b306b6 0x6ac15d853303f2 0xb3423685ef0db2) (w 0x248c40e82ea83f3 0x48412481d715c6 0xb3455189850412 0x330a122c09512d2))) (q (q (w 0x2c5443242c9838e 0xdee15f8ce886f3 0x138635380d5124d 0x16360408c4511f5) (w 0x33a36aca57117d 0x3e1c2ad40cf88ea 0x1bce6948f6d16f2 0x16bc1fc83c30511)) (q (w 0x375a1e1c6630ac6 0x14c2b582890c62 0xa2633183f90806 0xa661df86b30531) (w 0x18c408882830b0d 0x214a088c4b90982 0x271213cc8fb04f2 0x2ac28742838926)))))) (q (q (q (q (q (w 0x124c7048b4d000e 0x38ac44d8b511296 0xfe62a08b5c8157 0x18741698f670ade) (w 0x257c4c683090c32 0x1f543e587c915e2 0x133c090893d0c86 0xdd406583c110da)) (q (w 0x2ac31184b90976 0x38ac44d8b511296 0x14513849309b2 0x116c2f688368157) (w 0x12ec064878f00aa 0xee44a581211d1a 0xa8c26a84751072 0x2ac0da40cb8926))) (q (q (w 0x2ae24989c50196 0x133c00c8a7d0035 0x364c2ff811d09aa 0x6614184930c46) (w 0x1bfc516873b0d55 0x190c2e385d90f92 0x32e2a0853b1a66 0x514003820109a5)) (q (w 0x106a100cacd1c12 0xdb426a834909da 0x5161008623028a 0x382c33e868707dd) (w 0x61e0c38261064e 0x97414f80b10385 0x33c6c4845b0bfa 0x1540c384ed036a)))) (q (q (q (w 0x12e40a289c7009e 0x804311863b1b26 0x2ac2c58a270926 0x6400340ab8506) (w 0x193c06484d50036 0x6605582830026 0x25c25c8d9d06d9 0x124c0a68e8b0202)) (q (w 0x2ae6c18830812f 0x21cc40681ad1bdd 0x4840558fbf1b06 0x64061863b138e) (w 0x4146d98265012e 0x41410080970032 0xa0c24980970032 0x21d200cc4930976))) (q (q (w 0xdd400289450196 0x369425e894d12ae 0xa8c26a88390192 0x124c1e984c30036) (w 0x6428885050a26 0xfec71188d28037 0x20dc4ab4097896e 0x99402a845b0bda)) (q (w 0x48404b84bd0722 0x33c45182a309aa 0x144c249800f036a 0x6c00c85110a0a) (w 0x141c28b88a28033 0x12443bd85428037 0x236a02ac7c109be 0x70429840978bf6))))) (q (q (q (q (w 0x2c631482fe8157 0x95c7c883331e0d 0xa4439040cb8e22 0x2bc41ad89850203) (w 0x186463841458e62 0x6742a441879bf6 0x278436984f902fe 0x308c29b85331b5a)) (q (w 0x1b144cc896918ca 0x54419b83310d8e 0x35c4718929194e 0x211c27e85290f22) (w 0x4020bfc0d7167a 0x9cc362896918ca 0x35c6538151167a 0x6d2080c1911252))) (q (q (w 0x12e42288631071a 0xe3c21c840307fe 0x24941108bd8833b 0x298c2908781033a) (w 0xcd4075892f108e 0x24a41288315104a 0x249c00f82a711c6 0xb340c48923001a)) (q (w 0x6762df891307a6 0xcd44238a63125d 0x7c0ce80870f02 0x3d4c492419d9226) (w 0x3ac0eb8d171116 0x325c52682e701ae 0x85447189290bde 0xb346fd8125148a)))) (q (q (q (w 0x26344b4800d124e 0xd6c3948a030e4e 0xe414381fe81d7 0x189c7c98581097a) (w 0x78449740398c4a 0x75c38541ad866a 0x19bc49741c39166 0xe3c2dc858903c3)) (q (w 0x194406b81c31226 0xe3c10281ad0072 0x3e1201cc9130b72 0x1a94445800b0062) (w 0xe3c2dc800d0072 0x10ec12f40399226 0x18c432885810cde 0x16e46eb84c10c4e))) (q (q (w 0x12e20e1c913071e 0x189c2c081e183c2 0x16e432b86590c4a 0x1942100c913071e) (w 0x3e4c2c4863103c2 0x80417b81e194e6 0x244c1c785b90386 0xe3c2dc81e08387)) (q (w 0x10bc11941e19226 0x3e1420183ff0872 0x195c006818d047e 0x784489838f0072) (w 0xffc3b585808073 0x12e411f86310806 0x78401c8205097e 0x70c489838f0cae))))))) (q (q (q (q (q (q (w 0x636342892e8073 0x70e2de81f50b11 0x78618980b118ed 0xcd442389ff125d) (w 0xf6c2eb81b1065a 0x249c459818d0d02 0x12b20d8c925001a 0x1c3c159876506d2)) (q (w 0x211c22182d101ea 0x19dc277851b0f9a 0xb3449485d70bb2 0x1c4412288008403) (w 0x1e7c3cb82a70586 0x85c1008bfb1602 0x188c1be85ef045a 0x6143428d2d1226))) (q (q (w 0x6c40668315125e 0x249c492855f029a 0x2d120d8c92d001a 0x119c4c68979192e) (w 0x1e5c15882bb08c2 0xdf45fd8b011c3a 0x34b2100c5ef0abe 0x24bc342820587c6)) (q (w 0x36f2110c313065a 0x20040eb8a2912c2 0x3342af83a703c2 0x3449385ef029a) (w 0x5e40cf41e18626 0x78406b886706b6 0x13bc3e6828d0886 0xf8c4ca88470776)))) (q (q (q (w 0x24bc3428d2d014a 0x8042eb85d90bb6 0x249c471888f1252 0x5340668925001a) (w 0x244a066c3130442 0x33618980cd030a 0x249c066815f1165 0x24b40d88925001a)) (q (w 0x186471685ce819b 0x8442f781498292 0x616006892702f3 0x67e55185ef1d5d) (w 0xf7a0c2c1851165 0x61449641b18bde 0x16ec0c6865883c3 0x24b406681e1062a))) (q (q (w 0x23b40c6c81b019b 0x88633a85ea83c3 0x2004090807d02dd 0xb643c08dc50612) (w 0xbf445981fd0596 0x1f5457884650606 0x289203ec18d0c8a 0xbec16583071642)) (q (w 0x1f5457881f50106 0x1f41f9818d0c8a 0x22cc5fe818c80fb 0xbf203ec32d00fa) (w 0x42c0b9423385b2 0x1f603e81e0848b 0x375a12bc36919c9 0xc640b7425d821a))))) (q (q (q (q (w 0xa2c01f425f96c6 0xdba01fc1fb0b0e 0x16e41de85e504be 0x3c641c783fb0806) (w 0x3c24980d10ae6 0x17e4110830083f7 0x36ec01f81fb03fa 0x10341de85e506de)) (q (w 0x15cc1fd86310c6a 0xfe1c780d1001e 0x5c22f851d0cf1 0x7ee068803f092a) (w 0x161c0ff827f017d 0x147c288843b02d6 0x15c02d889d0966 0x100c2d7849307a2))) (q (q (w 0x3c2b9838f07f6 0xfc00b81fb0866 0x3c6431880d1092a 0x1f6c4728956817f) (w 0x110477985e101ae 0x5c0fd80bf1b76 0x3c6420185b9007e 0x15cc24a8631071e)) (q (w 0x149201fc0d1001e 0x16e44ab40bf885e 0xfc0db80bf05be 0x7ee00780d1092a) (w 0x26d40f884310bd5 0xfc318838f1ea2 0x43411c895683fb 0x7f4249800f03f6)))) (q (q (q (w 0x46228801083f7 0x1f441a085ef0c21 0x200c16081fd8c86 0xd3c3c688b51266) (w 0x10bc00b847708a2 0xfc0db845d09de 0x7ec0688495001e 0x187410687f28443)) (q (w 0xbb417481d903ba 0x1c4451687db03b3 0x253432287d50f92 0x16bc02089531182) (w 0xb7c779837101ae 0xe3c1108e8b1b76 0x7ec068800f000a 0x10c4228801683bb))) (q (q (w 0xe3c2de89b507fe 0x3c2b984950c62 0x420fdc03f01a2 0x18c41ff80b5071a) (w 0x10c40888ab68023 0x12543168017040e 0x446088867c816b 0x22cc42384131001)) (q (w 0x3a9c393420d838e 0x203431689590e26 0x124c10688bf1296 0x44631681110a42) (w 0x200432182c117a1 0x184a106c1c71166 0x22fc40682c10c56 0x11dc08885d7041a)))))) (q (q (q (q (q (w 0x442dc85af016a 0x15cc249838f03ba 0x1254007803f08ba 0x36a2008c1fb01a2) (w 0x252c0c688730422 0x2d645f880d0582 0x22d449982bf03f9 0x2d4277845d0f1a)) (q (w 0x11dc22883ff0b5e 0x44c2178239002e 0x6dc0fd801108be 0x12542498573007e) (w 0x46068838f001e 0x235c45981ad03b1 0x3124243875b038e 0x1f54388845d085e))) (q (q (w 0x1f441a087c9145a 0x3a6c407403f8c86 0xfec1de82071276 0xfe02084ef007e) (w 0x14446cb8c350369 0x2146b2838f0a32 0x441d080d104ca 0x44623b8c34816b)) (q (w 0x4441038f81125d 0x21406b8005007e 0x4462d78e38807f 0x94201fcd9d007d) (w 0x2b205cc1710172 0x1d4c12680bb03e2 0x2e40b283530656 0x139c27286330696)))) (q (q (q (w 0x17402b848714fe 0x1d6c21780bf00b6 0x16f417c8f1907fe 0x375c1c5800f007e) (w 0x2d46ce80850222 0x35941d080d104ca 0xfe1c7801104ba 0x255a02dcee112ad)) (q (w 0x1a3402d40ad96a6 0x81c5f880ad16aa 0x97405a83ed08a2 0x3594217803f071e) (w 0x81c4ab405b8022 0x2e66d38938815b 0x21402d83ff0b72 0x2d46ce803f031a))) (q (q (w 0x441d080d104ca 0xef4056405b871e 0x16c20183fb0b72 0x3441328085007e) (w 0x446b283a1071e 0x125c24a80168023 0xfe0828e3e802f 0x53a02dc52112ad)) (q (w 0x4cc16682111522 0x22942a685af1296 0x98c49680d7010e 0x289c25c84c10812) (w 0x1841c7803f00b6 0x203202dc0111062 0xfdc1f8858d17f2 0x1484318893914fe))))) (q (q (q (q (w 0x375c4e984ef0a2a 0x16c08c803f0982 0x29a444c403f871e 0x1b34397833514ae) (w 0x214c03080e702ae 0x16e0088831007e 0xb0c45289930d41 0x22fc44c809303ea)) (q (w 0x21603080111062 0x372c05b81951f2d 0x1cbc36486b71372 0x11cc15f872b0e5a) (w 0x64c35c8f96816b 0x2da05fc473032e 0x1ec36581990d6e 0x2d453480bf02ae))) (q (q (w 0x27b203dc2bf08e6 0x4c44dc80b59b62 0x8dc35f80e50dea 0x23e435081d708ae) (w 0x31415f8831129e 0x302403180b4816f 0x1cac39786c91372 0x31405b832d14ae)) (q (w 0x2034046808111f6 0x253c47c808500f6 0x20c401f885300c2 0x2b202dc05b0022) (w 0x32449684cf0772 0x16c4968da5144e 0x18c711826480c7 0x16c4968da5005e)))) (q (q (q (w 0x844645814e80b7 0x252c40682c10266 0x229413283c30102 0x3c06b802f023a) (w 0x1840088831071e 0x24b428c80cf007e 0xbe02d89390032 0xe3c0178d2f12ad)) (q (w 0x255a017c05b1272 0xe3c017849711be 0x27b2017c05b1272 0x25dc6048db101b2) (w 0x99201fc6c50f0a 0x16e6d284cb020e 0x22fc15f813319d1 0xa241e185bd1296))) (q (q (w 0x146400c80cf125a 0x44418838f001e 0x35c2448b3080c7 0x24b41c784c10972) (w 0xe8c0088831144e 0x15ec6ee895680f7 0x844523803e8103 0x20417d82cb0266)) (q (w 0x2a3449c894f11f2 0x214c4a588bf057e 0x4642d785bd0082 0x19c1ff88fb01ae) (w 0x24b403d86630982 0x44418838f144e 0x2e201fc063005e 0x574267406380c6))))))))) (q (q (q (q (q (q (q (q (w 0xf04088894b0422 0xafc031892d00b6 0x2a02031c02f071e 0x16f40e1835d0876) (w 0xe3c01f8063117e 0x216447d403f805e 0xc0435081670236 0x10ec2f5887f0502)) (q (w 0x46c77588fa80c7 0x19d466f83010d42 0x70c7a8863300c6 0xbc1c785bd03ea) (w 0xfc008831c80c7 0x149a031c06300cf 0x20c44a788f90266 0x4406b811910a6))) (q (q (w 0x1ee0318a27125a 0x393403381f51ea1 0x19e031838f00f6 0x24e40fb85bd0639) (w 0x3c01f806300ce 0x255a01fc02f0022 0x1cb2031c4410bc2 0xcd415f86d510be)) (q (w 0x9e401e85870bae 0x18c00b83bd04ca 0xfc6b28631092e 0x22fc2d7894b07f6) (w 0x146406784030b7a 0x5e1c7802f1272 0x24e400b851312ad 0x1844609814e802f)))) (q (q (q (w 0x17bc03782c10242 0x252c45f880d099e 0x16bc2de845d08ee 0x337c1dc83ff07f6) (w 0xe3c6d28a2701ae 0x255c01780111062 0xbc6d3892c805f 0x4341e34017802e)) (q (w 0xc640b8402f8926 0x230471181430906 0x1fd201ec63f062e 0xf601e81c11472) (w 0x35c01e83e91031 0x22ca01ec31110b6 0x1a7a01ec03d05de 0x14dc45a4063808e))) (q (q (w 0x350a01ec85b007a 0x113447b87590bfe 0x124c3e78ec1022e 0x3824028803d117e) (w 0x124c01e88bf0c76 0x44c19140679182 0xea438e8a0680df 0x33c79888af08f2)) (q (w 0x25ec2a9845d0652 0x22fc00688b90d0a 0x19c459812d007a 0x8a203dc8c110b6) (w 0x6f441d80818276 0x22cc03d881900de 0x216c01e88bf00ce 0x1ee34288c080df))))) (q (q (q (q (w 0xf445f806f0aae 0xf428988c0807b 0x22d40338ae0807b 0x9ec305403d807a) (w 0x19e19982bb05ce 0x1be15d8f9d0c15 0x22fa042c0ef1105 0x9c4543408d9472)) (q (w 0x33c46c8cf0815b 0x18f42d785631c56 0x4c67840b5877e 0x11bc24340138c7a) (w 0xffc23e84530062 0x236205bc39319e6 0x2dc3ac826d08b2 0x18f42d785630026))) (q (q (w 0x4e05a83bf11b6 0x158c24c882f09ad 0x4c1df85af0c7a 0x2d62a0885a8027) (w 0x122c40c87d910b5 0xf1446085030cd2 0x17b416582090b56 0x39044c28309061a)) (q (w 0x22ac43c88bb0242 0x2bc4398863d0ac6 0x19243e4898d0faa 0x39ea05bc00d117e) (w 0x16ac1e583c50cd2 0x17b416582090a06 0x39044c28309061a 0x2bc431e856310f2)))) (q (q (q (w 0x19243e4898d0faa 0x2dc00688bf0026 0x1c1e286688173 0x158c43c84cf19fa) (w 0xbca05bc0b70c7a 0x37c434540bf8d52 0x3d9c41e85d70cb6 0x32c196828d0dae)) (q (w 0x1b5a062c5671f22 0x3c1c1bb87af0bbe 0x39b425586e3065e 0x31c24786d111ca) (w 0x12441d80c50006 0x2dc55182d1059a 0x21e445d88c10172 0x2bc42c585671156))) (q (q (w 0x1f2c4d887d50e22 0x1f441a087c9131a 0x22c400988af0c92 0x4e00688bf007a) (w 0x2ac2004c0ef0011 0x123c06040b78e76 0x129c1f383dd0042 0x21ec1bb8467095e)) (q (w 0x9f458287031816 0x1f2c4d888ab1176 0x22c432087d30e9a 0x3ee44f040b9807a) (w 0x22ec05c860908ce 0x1f441a085ef1156 0x14ec42d40b98c82 0x22e445f85670172)))))) (q (q (q (q (q (w 0x157479f40b98026 0x3ca4637846106ea 0x28b43a683410172 0x19043e487d30fa2) (w 0x17bc1e988bf0b86 0xf3a05cc0131172 0x30631d823d1806 0x1a144bd83d70aa5)) (q (w 0x14ec4f088c1083a 0x18243fa827510b6 0x22ac45d8a290c22 0x1a1471440c5916a) (w 0x17bc34188c10cb6 0x1ecc4c687bf0e62 0x32e03d85528193 0x2d406480c508ba))) (q (q (w 0x17bc59288b50172 0x3cc205ac0131172 0x32c23f84790182 0x190445f8a290fea) (w 0x1f8c3f28a1f0682 0x22e42f783d3192e 0x3164c68c968173 0xd044dc891d1c09)) (q (w 0x14cc64b87e50fce 0x2e445a846d0a52 0x17bc01e88b11156 0x37dc2e740b99172) (w 0x263451685ef06a2 0x32e3e883410f92 0x22ac06487ad0dad 0x95400988b90ace)))) (q (q (q (w 0x1eb41a086d681a3 0x34445f86410fa2 0x22d412a88ab08ce 0x216c2a0853b164a) (w 0x159c00980b9016a 0x324158861081a3 0x3440658641117e 0x2e405a8b25116a)) (q (w 0x4c45c85670bde 0x154c0c18c52816b 0x102a05cc62d099a 0xd32064c53b0a82) (w 0x1a0c37c86150e76 0xa3c2e740d1992e 0xad436b40d998aa 0x1cc403780d10196))) (q (q (w 0x1f244c68a2d0faa 0x15042f787d10682 0x22ec321885b0a76 0x22e426185671156) (w 0x3b82009c0b50026 0x18ec05a88af04d6 0xf40a98013117e 0x1a143d28c768027)) (q (w 0xf4458863b1182 0x2a7c45940b59076 0xf445880b50197 0x39e6098a28816b) (w 0x31ac09087f50d46 0x22bc6298f31099e 0x156400688b90bde 0x105c0604105993e))))) (q (q (q (q (w 0x1ec08240c1801a 0xf445880cb0182 0x22c405a88191a0a 0x5a4459407b807a) (w 0xf45ac88b0816b 0x20643d2847a820b 0x216c01e88b1020a 0x2d42a784ef1076)) (q (w 0x4c03d803d1162 0x17b41048ba280f7 0x734720830d1172 0x66c45984cf0242) (w 0x1f244c687d515e2 0x2d601e88b10c8a 0xe8c1e28aa11171 0x3cc432287c9016a))) (q (q (w 0x22cc46085170a0e 0x22c403d88bf0336 0x230203dc013007a 0x4c03d80b58a36) (w 0x2a8c024898480f7 0x1ee03d8050820b 0x38ea088cdf506b5 0x188208bc4af083e)) (q (w 0x17bc57941198b72 0x16e431d89d4823b 0x4b463988be825b 0x341479884d50242) (w 0x230428d85170a0e 0x22cc009803d1162 0x1ec59288b51e3a 0xe4c35941319032)))) (q (q (q (w 0x11d426a81410eb2 0x145c283801b1e62 0x4c46ce801310f2 0x3c744598b25116a) (w 0x22fa009c8c100f6 0x154a03dc5dd144a 0x1a144bd8131819e 0x2c9445a88c10a36)) (q (w 0x3efc2ee8c28829f 0x146c0a788bf0c8a 0x53e59288b51182 0xb6c0f480271029) (w 0x26c42b785770c36 0x23520a9c7cb12be 0x19243e589b1093a 0x22c400988b7029e))) (q (q (w 0x3d6c5ae415d807a 0x1b5c734815282cf 0x19243e8834102ce 0x16841d18d3682cf) (w 0x15bc0a9855d0d1e 0x1d343e5895f1362 0x1bfc05b41538fa6 0x18f40a985d90c06)) (q (w 0x325c4bc85ed1172 0x22ac45d81670cbe 0x1d343e4898d0986 0xf445886490fa6) (w 0x21f205bc013116e 0xaec286861308da 0x19243e883410bb6 0x54c79480b682a7))))))) (q (q (q (q (q (q (w 0x171424e819102ba 0x19243e9874d0c7e 0x4c45b814f115e 0x22ec455803d1162) (w 0x1d3424e8f28816f 0x22dc45786490fa6 0x2d720a9c03d0026 0x182430882b111aa)) (q (w 0x38c34f415d992e 0x15bc01182591a3e 0x168436e855d1b7a 0x2ac431e873b0e86) (w 0x5742f685ef1172 0xf9c1ee80470746 0xf445888ab1176 0x57600988b70986))) (q (q (w 0x22d43fa80b50571 0x57422e846d08e2 0x18fc2e2849d02a6 0x26343e5895f1362) (w 0xd043e9874d0f92 0x22bc01e86490fa2 0x206400988b7029e 0x3ca458440b5816e)) (q (w 0x3dc1b940b78166 0xf7402380b682a7 0x11b46128be109ea 0x22d44ea88c0808f) (w 0x18ec1358650816f 0x2d445f800d0b82 0x19f205ac013029e 0x53e32d86151a72)))) (q (q (q (w 0x59e4d88ec30c01 0x401183b71a6d 0x1bfc371873b1a3e 0x186c6de848d0816) (w 0x22c405a80ca8003 0x1cfc6d640b5807a 0x1db40c386ab1ae6 0x73c26784430242)) (q (w 0xf4c2af85530036 0x1a144bd80cf0bde 0x22dc43c88bb1182 0x22cc00688b90026) (w 0x14405a883b1e3a 0x341407a86208037 0x2d441d803d1162 0x2da028cf1d1166))) (q (q (w 0x12742e08051163a 0x4c45b801b115e 0x2d441d803d1162 0x3478e88b30c76) (w 0x14607485a88037 0x30fc2f7844b02c5 0x22ec2af83b118ce 0x1cc478e8013116e)) (q (w 0x28b43e5895f0faa 0x1f441a087c9131a 0xcc415883f8816f 0x23b45128ca50f32) (w 0x33c14c885b06ea 0x22ac05b88b91c56 0xf44588013116e 0x22d41e980b51076))))) (q (q (q (q (w 0x26c478e88b3164a 0x6c45f86490f96 0x12244e188b88197 0x54425480b70242) (w 0x22c406588191a0a 0x22cc1e980b5007a 0x26c43ea86cf1e3a 0x6c45f86490f96)) (q (w 0x38ac05b88b88197 0x22fc32483d3019e 0x22cc59288b50036 0x6c03d41639e3a) (w 0x2064682815080f7 0x133c090807b0382 0x155405b88b9077e 0x19243ea86cf07a6))) (q (q (w 0xf4458801b117e 0x22d406584ef016a 0x58c78e88b3164a 0x185c301868280f7) (w 0xae427784a70a1a 0x57422e84710fea 0x1f244c685c50886 0x1f441a087d30e9a)) (q (w 0x12741fe80511032 0x257c3ea86cf1362 0x1ec45786490f96 0x4c45b80b51076) (w 0x22d4455803d1162 0x22fc78e88b3164a 0x141c0e740b78036 0x23600d808c8197)))) (q (q (q (w 0x3c744598f2902b9 0x1d343e4898d0b8a 0x12743e883410fa6 0x19243e5895f1362) (w 0x4c45b807b115e 0x57600d88bf007a 0x1fd40ae845d0571 0x206405b80cb011a)) (q (w 0x257c1fe88c100a2 0x1f543e586cf1362 0x1ec457849d0c92 0x22dc4558b25116a) (w 0x20ec01e88b10026 0x4e00d88bf016a 0x5445786ed1211 0x95a00ac00d1202))) (q (q (w 0x79c0b38c9518f6 0x257c4d8837d05b6 0xe24281401b8f96 0x34793403d9b22) (w 0x1694411407b903e 0x74102408d9cea 0xb640f98aa8816b 0xc3c25882fd0606)) (q (w 0xcc478340b781aa 0x1ad45e58d7d066e 0x104432813b11da 0x47c1d540b7816e) (w 0x257c4d8837d081e 0x47e29f83788197 0x32c489891b016d 0x1f2c3e48af112ca)))))) (q (q (q (q (q (w 0x2943238a430faa 0x30c45d78b3f061e 0x20c205bc0b5044e 0x18b41c28825038e) (w 0x2d405b85130cf6 0x1046328f78816f 0x35c47d8b3d194e 0xdd421f86a10ada)) (q (w 0x15c42b781d70056 0x1461183090c3a 0x214c4a7867b0c5a 0x1947d840cb8a96) (w 0x5541ad835f18aa 0x1b3439387e912ee 0x1438d896915e2 0x316c7d840658266))) (q (q (w 0xd6c1af89770eee 0x1e5c39886cf131a 0x4cc18680050f3e 0x250c42980650196) (w 0x152c0e38133129e 0x2fa032c67b0cb6 0x1cc457886cf1846 0x2fe32087d50f8a)) (q (w 0x194494892d108e 0x144c6b6854b0bae 0x19605b80b5000a 0x15bc30e8c4d06f1) (w 0x233c28d867f0bae 0x14489837d00a2 0x26c43ea86cf15e2 0x32e32387cb12be)))) (q (q (q (w 0x19ec330836b0aa5 0x1f146be8fba8277 0x1ffc09d8d4d12ee 0x3541b081331c4e) (w 0x1f5439886cf0196 0x1946188baf0c8e 0x89c00280b5016e 0x2cfc3ec837880cb)) (q (w 0x19043ea8731000a 0x205ac929175e 0x205434189790be6 0x13bc27d8dc9029e) (w 0xc3c05285d51486 0x244c494837d016a 0x257c4c6874d023e 0x1f243e987311362))) (q (q (w 0x2ebc32087d50f96 0x1a1411380051862 0x18d41c2400180ca 0x219a052c30f0c72) (w 0x1cc441280b58fb2 0x24a449686410faa 0x35e451940b7800a 0xd041868c211a0e)) (q (w 0x25a429e8dab0d92 0x1cac39683f51baa 0x32e09980050e4e 0x29405b81c71ea9) (w 0x19434280010a26 0x250c065835a8003 0x312a032c831129e 0x2de43980a5803a))))) (q (q (q (q (w 0x32e59f80a51061 0x19611380a500c9 0x1a9c1d4806d06b5 0x32c09980d500ca) (w 0x196000832d11d2 0x28b46268c6f0b3d 0x13cc362861f12d2 0x145ef85a9102a)) (q (w 0x3a41be855f1252 0x344938bfb0bb2 0x1ac35486e080db 0x5443758157024a) (w 0x1403687670d9e 0xdf400689270abe 0x13ec1b1406d81d2 0x55c5ef881500d6))) (q (q (w 0x1b3c516874d0eca 0x157c3cf87970f3a 0x244c03680e906fa 0x1400680a5124e) (w 0x1b649482270a8a 0x209403688ed1259 0xcb40328925108e 0x782032c001068a)) (q (w 0x1960008065065a 0x19429f80b706f1 0x20fa000c00111d2 0x19628983d30d0a) (w 0x1ecc1ad8ec91a0d 0x36ac29e82150e4e 0x17c4a5819f0bde 0x250c2a2894f000a)))) (q (q (q (w 0x51c493405f80ca 0x24b4412800d0d0a 0x402f8925031a 0x2094586886680bf) (w 0x17c08f818d1226 0x112400d405f8002 0x1f2c1be8e9115f6 0x12c3e9874d0e22)) (q (w 0xb342af87d515e2 0x345a00dc7c9145a 0x79c61180550cbe 0x15140028f410892) (w 0x1f2451687cb12be 0x1c447a987d30e9a 0x3134689855f1252 0x6c3ea8af1059a))) (q (q (w 0x3cec476401b8c8e 0x24a40028c230d36 0x12c689801b0702 0xb342af87d515e2) (w 0x6e32387c9145a 0x1e8406b8c8d108d 0xdd41be89131a5e 0x376c31689fc80ab)) (q (w 0x211c1968913021a 0x24a464682e904b2 0xb9447640658bae 0x3d0422481e700ca) (w 0x6c41280551a66 0x26c4578855f0096 0x1f2451687cb12be 0x1f5438887d30e9a)))))))) (q (q (q (q (q (w 0x1ccc00082cd0c8e 0x13469b401b80be 0xa3c5124045808a 0x38c55180451cae) (w 0x26c4578800502a6 0x1c443e9874d0f96 0x19f2022c6470faa 0xcb4172804b9822)) (q (w 0xa3c0828e5680cb 0xc22036c00506b2 0x1b2052c2cd018e 0x19454380a503ce) (w 0x144c3e7862d1546 0x89c06b80451226 0x1f2c4af8af10e62 0x1f54388882500aa))) (q (q (w 0x12ea022c2cd0c8e 0x6f428d810d10a2 0x10ac794893680cb 0x12bc30d848d0ade) (w 0xcb40328913102a 0x11464682e9108e 0x1514002882500aa 0x1d343e5895f1362)) (q (w 0x191c3ea87110fa6 0x17c3998001059a 0xb3415e801b1252 0x17c32387d515e2) (w 0x21041bc401b8002 0x1f54578801b038e 0x4166805f0c8e 0x19ec21a80f08003)))) (q (q (q (w 0x25d200dc5131356 0x144c14e892d001a 0x3443884e0808b 0x1145d78b3f03a2) (w 0x116000801307a6 0xa744ef815f0d4d 0xf4c02280cd01aa 0x4a022c0010026)) (q (w 0x6022800117fa 0x1312022c1c7023d 0x243a02ac1330bde 0x23ea02fc143138e) (w 0x2ec009808b00fe 0x2ea2032c2a7057e 0x1b62f78a2d131a 0xf9c1ee802100c5))) (q (q (w 0x1246e48a7080c7 0x185c18384ab094e 0x1cc418286830c32 0x1f2c4d887d515e2) (w 0x2002024c7c9131a 0x1d4c5fc87ff01aa 0x84400981f51a9e 0x13dc19e888f0412)) (q (w 0x3427083451486 0x1ca203fc9130c7e 0xd6c521861f19f6 0x22e1968345148a) (w 0x544758806b118d 0x1ae36689b902ae 0x231a052c10102fd 0x4446538383070e))))) (q (q (q (w 0x282c36540b781d2 0x262c50281570b1e 0x195205dc2bf00ea 0x7d46a740c7803a) (w 0x173c5ae8209124a 0x1a0c64b80d90c12 0xa9c516898d0682 0x1ee429487850f16)) (q (w 0x240c221846d1582 0x312c4cf82071246 0x3449385ef11c6 0x32e2778185003a) (w 0x6242da82011249 0x249c4718929133e 0x336489801d001a 0x2dc045807f1249))) (w 0x244c066892309ee 0x63441288e31252 0xcb40c2801d0c7e 0xff)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1139536065151549513),(2,67),(3,135254628819094),(4,11437368682000677060629),(6,2040039),(7,163),(8,125908377215129),(9,1376296),(10,616562149463792962499334545433),(11,1117018615965098104),(12,123709488275657),(13,77380587534781988608737468),(14,136901614182452),(18,841892317138354110433968857093),(23,1013428127953821849),(26,136905708339425),(27,46525048839010822730986271454626234386),(28,616568497062346368771141845076),(29,70126147164364328548991125),(30,76473634906646785942020149),(31,9150616501986083668020),(33,16912687156),(34,139102583201879),(35,462838519510479098326338532241234886828053),(36,113945317165218371029106692),(37,881489781753644313157145493540),(40,3969995475882491981817564496120655240205934617),(42,56630687899673),(44,1139536064345776180),(45,8449577176790337634356),(47,9150553418601522462792),(49,1012734087004457316413960527890),(50,614066621905435571060833452081),(51,13578190807412156809261),(53,1062184593820073212894859436052),(54,27716804646),(55,202331615248429),(56,1139537164662710374),(60,66527567814685),(61,981897982155620454),(62,8449572657244570042420),(63,42540427931305856723278571105979629597),(64,47832312832029),(66,10330559527381406785553),(70,954848893110493205),(72,4464589503479815667737),(75,1040457422434058441),(78,1121520017106182240),(81,123159665344608),(82,64683028916013072637960214),(83,8458398706495535794414775813185561),(84,16913473761),(85,8301863579623105798196),(86,1387141674136117293),(87,77380587633858431631900873),(88,1112490274037334068),(89,14647097636781151133702),(90,96721961320627716464590873),(92,5192918378791973311432973396664520),(93,3800466168482948653076),(94,77380587633861180410970313),(95,4464589487534816600089),(96,136903896260808),(97,1013428127953821748),(98,27716862011),(99,1153058410314670132),(100,1837526927184248863),(101,633901773859679287930696417332),(103,123709689569481),(104,63477898173746689206588640033191084076),(105,16913186913),(109,136903963369685),(110,7382654998),(111,1531274456545263635),(112,224857241894961),(115,154488766275601),(117,616558824954687005769008062489),(124,126450682503191),(125,25388475337674377253666820),(127,84122639949876),(129,86321663098932),(130,20804182023),(131,117107988783156),(133,86321931657268),(135,84122639835188),(136,3579051193655401619481),(137,117108257234996),(138,86321663090740),(139,6896712543703496560643748416135188),(140,9187509991233014669364),(141,117107988668468),(142,1612423920958103635),(145,76472859846120726573711412),(147,8486204891529061244949),(148,46525130010744942251767831227258888217),(150,9335174023513431007433),(152,1153045214430707913),(155,1042377552306031876766913732630),(158,77380587521235446940540981),(162,15975357774684693430294),(164,7382818854),(165,3726512548007385628713),(167,107603732989098573951705156),(172,15385039467770273890324),(173,2150116177182228783602249391857673),(175,6913040425),(176,8560302679977648242821),(188,843817),(189,633900563642056093007616581657),(190,20804984882),(192,1013430876330262673),(194,136903560331350),(195,7382466582),(196,136904298537032),(197,7933005276386017091719),(198,117658012811350),(199,1914157400350056489),(205,8120885333),(206,338956798379324760349980231910913204428805),(207,6912647206),(208,136904298897592),(209,1139547610023174289),(213,60479649685552),(215,66498963579883003948712076),(216,8188125225),(217,74960817127884703157878837),(218,14631420108),(220,8265109703064537825376),(227,139102516093015),(228,1040449724912705683),(229,64681331811054693141356569),(233,9076843046387410649286),(234,487302628465916385529830490323858858819628),(241,495452590638014509),(242,13134568224772871004165),(244,10773132750418941878276),(245,10773348923201055662084),(246,16913473750),(247,76471347276163675183022132),(249,92919806599220),(250,125905424130100),(252,32040334685956157756317721),(255,774711505958502453),(256,32644908303264906803224642),(257,1026915284316102788),(259,139103053717710),(268,10847144907794660253702),(273,3726625148993387438100),(274,126455716831366),(278,495452590638014502),(279,130576016259440653695107144),(280,162734633459748),(281,846777894948724788),(285,8117414155484079988869),(288,76472638723911762790596742),(290,6789122481387425824820),(291,139103053660317),(301,5192923331458751030684900537082009),(306,9798992004),(307,15975357806022251192342),(308,222122824515637),(311,102266259734690),(315,2150187976193165593699170983927814),(328,170428396429334),(329,1612459097813557295),(330,15681453008141989330991),(331,1139547609352544413),(332,8523364150336397279385),(333,1121531562514907305),(336,28991873094),(338,1052282282542366818660633903170),(340,21475221545),(341,614066622311299973877240742008),(342,8032745358954830512807285652668457),(343,3800470659438595006489),(345,30528992889942942473682949),(347,1153060608130375893),(356,139096341798942),(360,169330495365149),(363,12550823988),(364,12013690932),(366,13578406980197492211757),(368,8486204891529061244976),(369,29140279599124),(376,32439150198804),(378,103916265185332),(381,846777896962129972),(382,846777896961998900),(383,828760198978109492),(384,846774597487591476),(385,846777896022474804),(386,25300942870),(391,101716168220724),(393,136901614051380),(396,136351858360373),(397,5132066192780510457893617891737653),(399,29059686441),(400,1040457422434017446),(402,229252201406490),(412,841831266642862133021270769670),(413,170441214451765),(415,1139514621251829917),(416,3481969),(417,1153045214430208145),(418,139100905775156),(426,7933005276386017091636),(434,51177306289150288878322039418528088070),(435,17614319690372887953074616395503091756),(436,32039670540121858879045636),(445,6912548886),(450,990909030103982132),(458,1031444175731146949),(459,968391031027605556),(461,1026937276964864197),(462,954875284611965060),(463,1026932878649892996),(466,611612505554079163135789662260),(471,55528894357545),(473,8560329696077853892743),(474,9445872477611964604468),(477,1139514621251829812),(484,8449437545956878884916),(486,1022420481855488052),(492,1022418281489924148),(496,557138912068595405627115962525),(497,77380587620352029118365748),(498,446499651826177397732060062507843207897096),(501,574474001627504458328219648134),(514,1567305453124878364),(515,8120885315),(516,990909029500035206),(517,15053020595190753755202),(519,1032498819066385770107799896116),(522,932334193106534532),(524,126453501861990),(528,1026937826451808308),(529,1008859098793811993),(530,32987026718728),(532,123324010841229073163264048),(542,626463553899457148871869874316),(546,1139542110049198132),(547,32040113230447832239292460),(548,108210962383546307593183300),(554,959348637736091676),(561,193520556802127),(564,7268863942936511954996),(565,1657385142790660173),(573,1153058408234164276),(577,9335065929424986906676),(581,1040449722295459972),(591,12101424440460393521157),(602,7859141735599247138868),(612,20804984885),(615,14430027926),(622,576944441355415021356473024564),(624,9335088446873300566118),(625,500913258204175573393513694477280084017156),(628,32988905996308),(629,118210788794503),(640,262471399174598936929398964252),(645,990910129816936500),(657,7932928701997742448692),(662,53174799168551011043756972159742959622),(677,1153060607123234868),(680,5679337159514763458467753305325593),(688,1445702215133593620),(690,968389928563171462),(692,74959304463343812181368885),(698,64987621964039613358063668),(702,1112492474402897972),(703,8264825944947502260245),(716,202317522141225),(717,1139547610023633044),(718,262471399174598938578800623644),(719,262472305868972655100534734878),(722,702645110458195989),(723,1261074419674193925),(726,1112492474402766900),(729,9334881253798960111668),(741,4095501482570561929220),(744,1139527816062410804),(745,15034138720),(746,1032498819066385770107799937076),(755,1139511871331786804),(756,14363033684),(760,5903665252851260727429),(763,36573917189982056488345625),(765,1076486219453022409),(767,5756068781163868618805),(768,15385039471619370197028),(774,109958075646019),(795,12544339966208680501321),(796,7859159753297231028276),(805,1108003719121936531),(818,9076816018191838306482),(819,959370087072161844),(821,959348643239198744),(822,9445746396614412705941),(839,841887784256970507512711421961),(840,14361501719),(841,1769950938648330244),(842,9445872500153832145056),(843,16911859736),(844,1751958533056086060),(846,3318039),(847,1842008532686258180),(851,116556286443604),(854,14227873876),(855,262472607915870032282545143833),(856,3350793),(861,274854728797754442103533355038),(864,2547760),(865,59243416400322270162124933),(868,3449113),(870,3514649),(871,3547417),(875,24696946735),(876,6912622639),(879,3252517),(882,7647077552061305439342092087795732),(883,3252519),(884,207272371085353),(885,1261048029516038151),(888,93095700780472947628744754),(889,77380403053817254934454392),(891,3547433),(897,1842030525603495980),(900,1535767607859421204),(904,3547445),(907,60479649685545),(911,14942340130748496445506),(912,32038784983802034472189980),(913,1013427028106649745),(914,2621457),(920,3547457),(921,1139536064412590180),(922,9076843046387410387110),(923,202317387923473),(924,46733271146525),(926,3285319),(927,3318087),(928,3318109),(932,56494339993988603185526910993064755220),(934,3514697),(936,136903627808918),(942,463910897149222919),(944,8194856082979735404881305390972934),(950,24092983318),(952,1612349146651181135),(953,4058770141607484588068),(954,123709889429532),(966,66526963794000),(972,15385071001765033975876),(979,1121514519010271333),(982,32946918338680239438708780),(984,9187446939736102576260),(988,495449291499372592),(989,8301994186211859808392),(992,1860053722890649650),(993,9445746396615687774361),(1004,11806461201007570575385),(1016,1139534415213011092),(1019,66527836299305),(1021,77380587534781988608737440),(1034,12544240880419607224340),(1037,15034138710),(1039,1117012568181407864),(1052,127008023134415),(1067,9445872513899338244253),(1096,1878056575655616589),(1098,60479716868155),(1100,9150490359409638965264),(1105,8043748802220925706402),(1107,9335065929424986906758),(1108,1040449725516685447),(1118,24696709168),(1121,117108525670534),(1130,186923084324932),(1131,1139537163924217958),(1132,74357498236005668173193351),(1133,1071983720276877513),(1134,123314344747336099095494722),(1136,136903627808903),(1142,991292),(1144,139102919499972),(1145,170430141210649),(1149,1116972980930379896),(1151,8120606749),(1158,262463237744553761984097738756),(1166,1585320400853246025),(1173,487302628465916385530236354725577230975042),(1179,262472305979671133941301526556),(1194,1013430875927552145),(1196,626473226892776360600414953525),(1197,2892057),(1199,3416421),(1204,3383607),(1212,25636585575),(1213,139104932864219),(1215,391846156487073817),(1216,26390359646216),(1217,68009936495049693761577108),(1218,20804182038),(1220,25636487219),(1222,3383679),(1223,10330559503190271901704),(1226,1153060609405583580),(1229,16913473632),(1231,1153058407294894249),(1239,11806393642066029068341),(1240,3416405),(1241,3579082728199984545812),(1243,9187491968584946090036),(1244,3514721),(1245,4058747622507487240223),(1246,3221536790),(1247,70125113957525223174881425),(1252,3137857),(1255,6825997952935096811548),(1258,1139547611433074913),(1259,169328347742228),(1260,3137905),(1261,11843170009681141792776),(1262,14647043593583743614985),(1264,262470492037476332793191841836),(1265,140754200223928),(1272,136904768676024),(1274,9076843046387409870887),(1275,120960709206164),(1280,70126110207819738898301060),(1281,3416373),(1284,77379554481079565893968025),(1290,8188182576),(1292,725163659088871452),(1294,127008023158982),(1295,3449209),(1296,101716101103669),(1297,633893310309017287112262819864),(1298,991280),(1300,202317522083857),(1301,127008023134358),(1302,3383655),(1307,495455339417305156),(1308,991249),(1310,9224362942036186472595),(1311,968358042658701342),(1312,689133764974657566),(1313,1139528367697264668),(1317,32988906012692),(1318,4026966036),(1319,3557007380),(1320,3557007385),(1321,170426852696089),(1322,3449161),(1323,21475328041),(1324,1013430876330582176),(1327,135254360367254),(1329,139102516387987),(1331,3375164),(1334,74356870952060642312658969),(1338,3726679202636424093766),(1340,136903627808966),(1346,3449129),(1347,169328817643556),(1348,8412152194057900466201),(1349,176474166648857),(1351,10201341976),(1353,74356870965571441194770457),(1354,454896001514602537),(1355,26391030841352),(1357,9335097462319832735908),(1359,712789),(1360,27716804678),(1361,20804182054),(1363,5497566633712541106244),(1365,1139532216055480416),(1366,968358042658816132),(1367,11363577184513824161817),(1368,812187196989031197201966637124),(1370,1531278304836354068),(1374,53332488560700),(1375,3481897),(1376,193520556802121),(1377,2621481),(1378,1612398075388420194),(1382,1108003719927685321),(1384,12544240884268099321929),(1387,1787965337157812228),(1390,21475827757),(1391,32988905996310),(1393,14362091606),(1394,1753185),(1397,96717976576180674074034180),(1398,1878122546353291284),(1399,2621617),(1400,3547447),(1402,10920801280799883444249),(1407,3579082725450735714312),(1410,1783483730447679532),(1411,20804755494),(1412,14610298737421724516418),(1414,46732801204249),(1419,1135044011805704416),(1427,3481929),(1428,1040449725516660871),(1429,226526508171317),(1431,227063580770407),(1435,11806461201007570526230),(1436,71637267518359673010102420),(1438,26389956968468),(1439,1139528367697231896),(1441,136351858229289),(1442,304565289076457720656460890156),(1444,544993833457491990),(1448,1121517267924459682),(1450,1121531562515046584),(1451,176478998831121),(1453,11437458731452430729220),(1454,32946955232168386186657838),(1459,1013422626637553797),(1460,226506777952304),(1464,1819630178432040989),(1465,6912548872),(1472,2064598),(1481,126458065182804),(1488,13577236034946177826844),(1495,1139547059529613432),(1499,7220787912409933663549492291813412),(1500,66497856797758229383905413),(1504,1130533264211607716),(1506,7382859824),(1511,633901773896644841369205645522),(1513,21475270685),(1515,9335174023513430990996),(1521,3579051200253008257049),(1524,2302000),(1525,26389956952072),(1527,9335174023513430991036),(1530,15384967400829514850324),(1531,1787965337627713540),(1534,991273),(1536,15053020599039849799746),(1538,1139540462862303411),(1539,77380587521265688409940052),(1548,1139527817807634633),(1550,16643981409),(1552,20804460563),(1553,20803952659),(1557,207263780880409),(1558,414377897042845716),(1561,202326045212752),(1563,127008023134409),(1564,193520556744781),(1568,108208011408954305232699493),(1573,1139547610023633080),(1574,170427658002457),(1576,15090697706923750531080),(1580,3129451),(1591,1612345298024783945),(1592,8188182588),(1593,66522131382292),(1594,83016349327368),(1599,2621629),(1601,108312969494662),(1602,10920927381589449711621),(1611,25636487227),(1617,3547196),(1618,1531274456948449348),(1620,76473265944715673285705885),(1627,8560329699926614810760),(1632,1108003719927234706),(1634,1603336997244870697),(1637,1824016129711505474),(1638,1783483733065171010),(1639,13422567496),(1646,14462706768234515324934),(1652,56628070391830),(1653,127008023060630),(1657,1044949476249747589),(1662,1040449722295435396),(1669,1067478469435760772),(1675,421967749342159459622477478531062644752388),(1683,13422485576),(1685,1835095),(1686,1139547611433017528),(1690,233653603532848),(1694,6789122481387425898629),(1697,136903627292819),(1699,828750302635262087),(1702,1139534415614607388),(1706,1108003720128938134),(1710,210563859578960),(1711,120960709206212),(1712,170428396429350),(1717,623991905946996016830192525476),(1719,12544240884268099248148),(1721,196819494387759),(1723,222122824515613),(1732,1013430876330598560),(1733,74357498236005668240351430),(1735,118211392774279),(1736,1139534415481462938),(1737,120960574963845),(1743,9150287705672744869909),(1744,9445746396614144237717),(1751,1261055726097432584),(1754,1603336999258398788),(1758,13134536697925339783204),(1760,1603336998251765833),(1764,175928101806101),(1767,1950181790396620825),(1776,1139547610023649464),(1778,16846086279),(1781,8560302670631463428232),(1783,170427859329049),(1784,9335178530961348853917),(1789,4026941462),(1790,21475172369),(1791,170431214952489),(1794,911157118063833467322133741634),(1795,13245091034087286947865),(1796,135254360342663),(1798,16846086294),(1800,93702007797175801308446738),(1802,14429773959),(1806,4058770140507771895876),(1809,14429528199),(1813,127008291610825),(1816,1139528917520589001),(1818,1139528917520195737),(1824,210014841978902),(1826,12544168821175965876229),(1827,170432422879279),(1828,14430027955),(1829,9076766447255224893572),(1831,684613669652701208),(1834,9150292209824074612856),(1835,252559716987521837668862312452),(1846,3557138452),(1850,954848886466486293),(1870,1121522215726686392),(1872,29058572310),(1873,1333091880732368901),(1880,1585320400316342301),(1883,99135643833548586854195225),(1887,1139534415213011140),(1888,1139534415213011077),(1891,25636429875),(1892,1842030525804879918),(1895,274848683283127074027672223748),(1896,13134536697925339521029),(1899,14647012054643396198404),(1906,262470492037476332793191866414),(1914,202315508867120),(1922,96717976684280812919078941),(1923,262474118076930293647676858374),(1928,25636429883),(1930,876631),(1933,9150490368207477612664),(1935,10201260056),(1936,202317052379177),(1940,180325209153604),(1948,202317320953929),(1949,1819512527668027438),(1955,725163654659670032),(1957,8264843990133075779605),(1962,16643981399),(1963,1013398437112283152),(1967,13134568224772870938629),(1968,15033172055),(1969,15089819494548301324294),(1971,25636585519),(1975,9150598490336890331256),(1988,3023169),(1993,1112516666678870180),(1999,1657385142521823249),(2001,123314344715804304164331586),(2009,15301640289),(2010,66527366406197),(2014,6491064351629503745803994167164934),(2015,1013430875927584913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2692196 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f2045c0c70309 0x265205bc3e303ea 0xd6c2eb872915da 0x31c403f80e90c2e) (w 0x2dc1968345108e 0x63441289130116 0x3449385ef0c7e 0x3b9203fc185003a)) (q (w 0x2af40d5853309f2 0xa34638865d0cbe 0x238c494832d0776 0x1744423888f0bde) (w 0x267c481800d124e 0x7403f8c4b1246 0x3574341408b830a 0x19fc32d85d7016f))) (q (q (w 0x11b42f780cb0cf6 0x267c4818c4b1246 0x249c0c2801d00fe 0x111a03fc08b001a) (w 0x1fa4235806f192e 0x25a457883410e4e 0xb2c49283090e32 0xc0c17e828d03ea)) (q (w 0x238c49480a503de 0x3449385ef111e 0x6143428923003a 0x1fc31f818d104a) (w 0x1ed423589e08117 0x2edc3b9895f0576 0x14a464b853316ba 0xd9a052c55f0bde)))) (q (q (q (w 0x11b40d58a370576 0x1a4404540c796ba 0x22e31f818d104a 0x24941ad89c90149) (w 0x238c49481d703ea 0xcb4491800d124e 0x16ec2c140a5851a 0x11ac063892a8197)) (q (w 0x1cb451683410a66 0xd6c32e865f0e4e 0x31e2af85ef18e2 0x249406586250535) (w 0x249c4718929018e 0xa34052801d001a 0xcb4338888f0776 0x1fc34289230116))) (q (q (w 0x5ec493407f830a 0x18fc0c68825001a 0xa9c4df88008117 0x342052c35f0e4a) (w 0x14cc51687bf00ce 0x1ca4398898d1406 0x67c10480a50e4e 0x1b6448185ef1252)) (q (w 0x1fc48185bf059a 0x249c0c281891246 0x1b643574067801a 0x6745fb40a5859a) (w 0x824398826706be 0x8b4582873f045e 0xcbc1998f3b0abe 0x244c01c80eb124a))))) (q (q (q (q (w 0x17bc4718929014a 0xb3436c89030b7e 0x63441281891246 0x193400689270c7e) (w 0x61403f808b00ce 0x1fc57281ca8073 0xe431f818d104a 0x1cda01cc00d124e)) (q (w 0x94c009406788e2 0x22e0fa801280ff 0xbfa063c63505f9 0x8ca065c0ff05b2) (w 0x50c47d40cd81fe 0x31c26940d58282 0x14e0a1816f00a6 0xbf2063c06d0f65))) (q (q (w 0xa6c00940d98c5e 0x5cc018826481d7 0x20c00940319a8e 0x3c60a08d428107) (w 0x260a080cbcf0ced 0x93c009411f821a 0x4ee0e48264824b 0x124c71882411145)) (q (w 0x9c07d41478782 0x3ee6258a42804f 0x392c0a38ec11209 0x51e2498e09099a) (w 0x29a0a8c4110879 0x235c27040a786fa 0x5760dd85f082a7 0x3ea044c0890d85)))) (q (q (q (w 0x3c24540fb9bc2 0x3de07b82b282c7 0xc6a0b3c25b1895 0x3b401241698032) (w 0x2e631180b8804b 0x4a076c5ef1375 0x5fe32c817b862a 0x4a0c1c2c70025)) (q (w 0x16fc00941858b76 0x64e2d880128313 0x4a0cac5bd0025 0xb1400941998b6e) (w 0x25604a8012833b 0x4a04cc0990025 0x23c009409b8136 0x21e0438012811f))) (q (q (w 0x4a0d6c1f30025 0x87400941b78436 0x72e10f80128387 0x4a0e6c1f10025) (w 0x90c00940938126 0x74611f8012839f 0x4a0ecc30f0025 0x92c009401d803a)) (q (w 0x786124801283bb 0x80a009c24d0025 0x89c0ff41e7844e 0x7c611385c083df) (w 0xc620f9c2271441 0x22c2c241f5844e 0x7ee0bd865683ef 0x26c1ff41fd8c76)))))) (q (q (q (q (q (w 0x116261804483ff 0x251a101cbe918a1 0xe6a102c94f001a 0x504050808902a2) (w 0x7aa044c1bb01aa 0x1a6409f86db0006 0x3cec19783330d3a 0xc2410b82e905d6)) (q (w 0x2bc416683070012 0x1b046ff40038e22 0x3d5449640a1857e 0x5460cd85e8827f) (w 0x48430a8ac5099d 0x1f5457889850d06 0x190c3e4898d145a 0x20c3dd41bb8bde))) (q (q (w 0x18fc4c281f50242 0x86e04a8170841b 0x99210ecd8b0aa9 0x17ec22988d919e6) (w 0x18f446d85af0ac6 0x7c40bd421f877e 0x88600686550ca2 0x9920fec18503f9)) (q (w 0x2dca049c093010e 0xa9c009422780ea 0x5b404a81c48453 0x13c6aa416f82de) (w 0x7432b404f8782 0x262462641c58312 0x1f543e48af1131a 0x4743e0422d8c86)))) (q (q (q (w 0x72410f411d945a 0xe5a119c933045f 0x43c1e442398732 0x43c0d68302847b) (w 0x63c38c830c847f 0x2d542dc801d0422 0x9060c48656831f 0x8240c481d70025)) (q (w 0x2a8c6ff8aaf054e 0x1cc4578871106be 0x2cbc3934243859a 0xb6404582fe8493) (w 0x5ca125c1d90842 0x894092424d811e 0x119c3d6422580fe 0xac01489d6849f))) (q (q (w 0x73c06582648053 0x2d6a015c083011e 0x7342c141cf83b6 0x23c13241cd8bc6) (w 0x38420541db8106 0x11e252804681c3 0x9460028c2315d5 0x218c129c0050fb1)) (q (w 0x24d4129886884ab 0x966129886484af 0x1f212dc25310e9 0x6fc3f7407d83b2) (w 0x97e12987ee84bb 0x3e7a130c25310cd 0xe0c6da42638586 0x1f54398826084cf))))) (q (q (q (q (w 0xf82135c9290c82 0x3efc0df84010a12 0x9b600784810132 0x912114c2090451) (w 0x91604d81d9037a 0x176092805d0449 0xa3c0828add04ed 0x1cc4551835f11da)) (q (w 0x9c632287d515e2 0x6640ff83930275 0x4ee19081cb077e 0xbea0e5c0cf0ab5) (w 0x94c43541ff85ae 0x13dc2318f0484eb 0x9d213bcc39000a 0x37a13ac7d50e62))) (q (q (w 0x96c41940df81c6 0x1f54398825281c7 0x9e643489350c92 0x30e429a852b0251) (w 0x1cc44a980e28253 0xc02071c6490faa 0xea08ac1151772 0xb5c332427b879a)) (q (w 0x1a47518dae84fb 0x19cc029857480d3 0x95a13fc50b0226 0x14b47de42578e62) (w 0x24ec71a88488503 0xa43494283866a 0x384400486bd095e 0x37c1668005020a)))) (q (q (q (w 0x37e2368f208053 0xbc2143c1df0c01 0x18344774289859e 0x1c947c482628517) (w 0x38469a872c84c7 0xa3e2998547135e 0x1cac4d88a55008d 0x17d40d540478e52)) (q (w 0x316214dc0e113c2 0xa6a14ecf3913b2 0x9a402382891cda 0x13d427885330e3e) (w 0x92023c29d000a 0x1ca45fb8a031362 0x3841348b3d0406 0x13c446e871f1612))) (q (q (w 0x96077828909ea 0x13d42788289051d 0x9629980248407 0x1fa440480990485) (w 0x8144858c5904c6 0x9a600280250b92 0x14134894f0049 0x7ee0c481fa804b)) (q (w 0x78c2af88951609 0x80c48384a30166 0x17bc0fe8215042e 0x344848821033e) (w 0x80c0598ccc83c7 0x20ac0cf85ef042e 0x78c0c4865702f6 0x78e31d800d09ea))))))) (q (q (q (q (q (q (w 0x78c48581fb1059 0x9460e80050c76 0x37bc4394025808e 0x10246f28100808f) (w 0x1ab200bc493002e 0x13bc60e8b51004a 0x14dc41a4025801e 0x17fc52f410189ee)) (q (w 0x80e0958dfa83c7 0x2c5a134c1930b05 0x7ba144c63b0312 0x28401241ef868e) (w 0xa3e29b886c804b 0x9460e829b801a 0x27dc6c981e2804b 0x24ca0f1c63b0926))) (q (q (w 0x7cc6f0429d80e2 0x34050829c8547 0xad60b489308567 0x2e4c15ccb570e49) (w 0x27543ff81891202 0x36c48a8685180e 0x13bc159863b001a 0xaf6012899b004a)) (q (w 0x2cba042c0e70109 0x209a073c9690992 0x1d0427f42c18846 0x1c1c3cb876104ce) (w 0x67c0738217042a 0x10ac49b42c58abe 0xb1626d82c4858f 0x7840ce81831951)))) (q (q (q (w 0x36f451481d71006 0x39c10487970f66 0x76c10085d7033e 0x6242f7890501e2) (w 0x5ec49886570abe 0x239c16082b303fa 0x3414e863b126a 0x3c2778025057a)) (q (w 0x1efc18f867a8307 0x117406785990172 0x7bc5e040b98aa6 0x178442b842d0d2a) (w 0x33c0da822116ce 0xa8c0de87c31412 0x1a144bd8de10c76 0x241c0428804833b))) (q (q (w 0x37bc3f741ef9052 0x5405380850e2a 0x1eca042c6850942 0x1fac4108a2901ce) (w 0x6242f781ef010a 0xd0c0ce817b030a 0x60c6f0868513aa 0x3401284ef053a)) (q (w 0x944cd82bd0c76 0x208c73a8a4e810b 0x2122053c1e3108a 0x266a0c1c5a5149e) (w 0x212a0cec1830546 0x14426884f058a 0x27540c285a5149e 0x60c31d800d1336))))) (q (q (q (q (w 0x9427780a7033a 0xa0c52640a7810a 0x60e48a89f701ae 0x357c00c839502cd) (w 0x37843428a0912f6 0x59c05086a682cf 0x266a0cec1831336 0x6740f1c17b1bc2)) (q (w 0x28449941838306 0xd5a0f7c00d033b 0x1f842248c9701c2 0x2fd439487470f46) (w 0x157c482837d0bde 0x7f432b89310312 0x13ec19a81ef02f6 0x24cc42480f509e6))) (q (q (w 0x1431d800d126a 0x49c15f82e283df 0x78c00680a1109a 0x214053818303de) (w 0x992042c02509de 0x124c7608a631c12 0x940428939123e 0x39c59540a78c7a)) (q (w 0x10143a080a71296 0x2140128191129e 0x2e82053c08512ae 0x2c344394127857e) (w 0x21441880a70307 0x78e30b8978814f 0x58a0f7c62d1be1 0x7d4050894b1a7a)))) (q (q (q (w 0xd040934221837a 0x8844068dfd0e5a 0x24e4053819111f2 0x2da2093c025010a) (w 0x17bc07381a500ca 0x252c267856900ae 0x15e0b180d504ca 0x1b7c044856703d5)) (q (w 0xc945438b0503ae 0xa3438a82bb1406 0xcb419f898515be 0x4240ae823b0242) (w 0x28f40ba8057003e 0x3dbc23f86611b22 0x11744a78fbf0302 0x155c3438e350aaa))) (q (q (w 0xb1a02bc00f037a 0x17bc30784db0a82 0x33ac5b3848480cb 0x2964032894b02c6) (w 0xd044c28121099e 0xd7c393872d12d2 0x253c02b880d0586 0x1174439819111f2)) (q (w 0x6f409384ef0aaa 0x21405380251272 0x226528883080cb 0x70410d40a790a6) (w 0x3d43f8891e824f 0x39c53340f581ae 0x214c07a8a4e82bb 0x94042893900ca)))))) (q (q (q (q (q (w 0x2da012c08512ae 0x26e409440658bde 0x2de0c48658810b 0x3d64ee8bf702a9) (w 0xf92094c37f093d 0x7520aacabf164e 0x4bc12841759ae6 0x2bc40234181930a)) (q (w 0x24e44878ac10f22 0x1a2c00b4047804a 0x21ca00bc9570a42 0x5c48f80ef185a) (w 0x940448853008e 0x3c13740179062 0x22600783ba808f 0x228a0d2c00f0829))) (q (q (w 0x3c67e41d5801e 0x86e00787b083d7 0x51a08fc00f023d 0x30cc4ac400f801e) (w 0x2034391835b08ba 0x39c39387b30e4a 0x379431e894b0bde 0x124c3f888c31c12)) (q (w 0x20c200bc017123e 0x78c25441478306 0x1b1c36289b1131a 0x29c0a380168307) (w 0x15040ba401792ae 0x51e19a815c814f 0x252a0aecc1d1271 0x1ce448f41e3828e)))) (q (q (q (w 0x78e0f188528443 0x124c45488a712ad 0x78c19a8221002e 0x76a0f1c85302ba) (w 0x3f60b8816d01fa 0x88609c813515ad 0x146c51480571019 0x17bc07389570f66)) (q (w 0x252c0f1801702ba 0x2844a54057921e 0x17c72a405780ae 0x15c0de83d30366) (w 0x17e00b81e302ba 0x1c9c4aa87251019 0x17c090830912d2 0x6f437986870a36))) (q (q (w 0x78c0ae8057059a 0x17b40aa4057802e 0x55606a816a80bf 0x5740f1802f123d) (w 0xf1410e402f802e 0x74415541b38c7a 0x2d9c54d80d501fa 0x6cc0e9881f0796)) (q (w 0x250c2b18193007a 0x78c28d81bd0c7a 0x1d9a07ec057002e 0x133c56881211d42) (w 0x6ce41c83c50912 0x2b7a0e8ca2b00ad 0x74409080dd0c0a 0x2b44257848905ca))))) (q (q (q (q (w 0x944d886010f32 0x7aa0e8c90f06fa 0x484003881f16ce 0x6cc0e887150612) (w 0x243c31e802501fa 0x57402b82cd005e 0x1e4ab81e3002e 0x39540d7802d02e5)) (q (w 0x20e46c7849b02c6 0xcb40f740fd837a 0x35c72a84e91652 0x2d9c2f080d502da) (w 0x7d401e80fd103e 0x146c15f81bd0c7a 0x250c2b1801703c6 0xf60ae800700ae))) (q (q (w 0x2034030823b02a9 0x295c6fe8237065a 0xa1c06b87290dde 0x146c01e81df0446) (w 0x5c0f181bd004a 0xafc487815d005e 0x33a003c957000e 0x100460e89391c56)) (q (w 0xefc00b81990136 0x62a017c057000e 0x207c5b388fb03ea 0x724343851b1b12) (w 0x78c0de86f3005e 0x5c02b815d1c56 0x14a41524007800e 0xdf41bb878b0a66)))) (q (q (q (w 0x263462c89ae802f 0xddc3c887850e62 0x11b414589b30a92 0x5c4d9402f81de) (w 0x165a00bc46d0a92 0xce41ea82131c0e 0x245201ec461095e 0x344a640578846)) (q (w 0x2f4c14b884c81fb 0x3456087910e62 0x62e0c2865082ab 0xbc48c815501f9) (w 0x140fc402f801a 0x171c2e6806481fb 0xbc23680fd00cb 0x333c5478025000e))) (q (q (w 0xe8c6e782a0805f 0x6144ea8933099a 0x3f6249863b001a 0x24c40aac7a71265) (w 0x3f600680fd02d2 0x18ec4ea818502d1 0x5a407e882682d3 0x12a4247836481fb)) (q (w 0x1bac383875f095e 0xb342bf818301ce 0x6144ea8933122a 0x6be31d800d0ace) (w 0x1c40468a4f1099 0x2012046c00d1266 0x68e49886f10346 0x6ce48a857f1add)))))))) (q (q (q (q (q (q (q (w 0x1ffc42281bf0279 0x4f61748d6f066a 0x3bc73a8c070ffd 0x68c0d98685027a) (w 0x1c9c383875f0e4a 0x6bc04682cd01ce 0x146c511408d81fa 0xb4451488110fd6)) (q (w 0x17bc07387070f66 0x209c41180c10d0a 0x34012808d1056 0x266c003802f01fa) (w 0x2442046c02f000e 0x5448340fd82d2 0x3f448889d5030a 0x23448288210c76))) (q (q (w 0x1d4200ac02f000e 0x86a046c2bf18ea 0x23400340fd9d82 0x36a046c01500ea) (w 0xbc0468827013a 0x4743d9408d800e 0x187c30b861b0b32 0xafc38484a9007a)) (q (w 0x24542bf89350bde 0xf6006863b1266 0x23401e82a3000d 0x1c012802f002a) (w 0xf6003802f1336 0xcd452586191429 0x2e428d85a51022 0x17bc41380c10d0a)))) (q (q (q (w 0x20ac00a802f057e 0x208c4cd8007001a 0x1c017808d007a 0x340508908805f) (w 0x560178007002a 0x5c451f81091069 0x51c1318f4702e6 0xa6c017c5370bde)) (q (w 0x5407881db02f6 0x340aa403d800e 0xda2046c1fd1262 0x85c2ec8ad11e52) (w 0x3dc10087450ebe 0x157c16680e7033e 0x24c4046891506fa 0x9401e89351266))) (q (q (w 0x540fe8005001a 0x34b4054403d800e 0xf431d817b011b 0x241201ec015000e) (w 0x18ec4888d2d005e 0x242407881db02f6 0x54003803d001a 0x6940a184d0805f)) (q (w 0x674050829a807b 0x144c0b3409d801a 0x1c417040b98152 0x3405c8919129a) (w 0xbc0508071857e 0xd7a00ac007002a 0x5404e40b98492 0x29e200ac007005e))))) (q (q (q (q (w 0x30641c788f103aa 0xa6c003402f8926 0x1e9c0178fb2813b 0x316412187e88183) (w 0x60c0ab80a500c2 0x1ab4547800501de 0x5400380250182 0xbc15a4025813a)) (q (w 0x209c49980570f4e 0x1c00a800d004a 0x9600380150512 0x92017c0991bd5) (w 0x1c0c4863b006a 0x10a42bb4025802a 0x3b244af834116ba 0x1ca439685330a52))) (q (q (w 0x77c1d78a950296 0x2844a3893d06be 0xd600282cd057e 0x34050808d1265) (w 0x340f98e9d006a 0x9400a80070c76 0xd631d81fa804b 0xd4038828f1265)) (q (w 0x9401a80a1001a 0x3872003c007002a 0x14042ce842b084e 0x962b18268802b) (w 0x174a01ac007027d 0xd400380390a5e 0x15c00380d280af 0x63202bc0070ba6)))) (q (q (q (w 0x20443140618a5e 0x23601c892e80e3 0x19443118627015d 0x2960c4817e813b) (w 0x312a057c18d1049 0x34415815302f6 0x3045508a668183 0x7ca060c0c10752)) (q (w 0x144c625859b1b42 0x20443240d38d0a 0x266c54f80c101a6 0x2bc19a8545006a) (w 0x1c45288057000e 0x1c60038a51015e 0x189c05e897f167d 0x62405289d50c46))) (q (q (w 0xd434280070072 0xadc0e54081866a 0x2740f985b902ca 0x1a142898c4b0b36) (w 0x2f40508152817b 0x266c00680070102 0x1c401a80570a8a 0x213402a884680e3)) (q (w 0x62404e4055801a 0x204402a88430103 0x353407d8685139e 0x266c5218847153e) (w 0x28442640558a8a 0xd40038055001a 0x23202ac07100ae 0x14bc04640719a56)))))) (q (q (q (q (q (w 0x155c392825c813b 0x23cc29f89690e4e 0x6c0d387fa817b 0x3043368bee8183) (w 0x166c342851b0102 0x15428d80bc8103 0x23402b80a90d0a 0x7ca05ec007006a)) (q (w 0x312c2cd8081021a 0x448040818152 0x1a140bf80a5030a 0x2f40408b3f0142) (w 0x15c2a280a9053a 0x34003808d153e 0x21aa003c055006a 0x10413240358022))) (q (q (w 0x156002806a8083 0x15e55880630e85 0x211a035c8d71299 0x602040c855038e) (w 0x2bc439880070b4e 0x1c32087d50d9e 0x19043e4898d18b2 0x23fc00340a1800e)) (q (w 0x2f61388006814b 0x150c23380630f05 0x26c479488d50b3e 0x18e3e9874d0f96) (w 0x306050882d0179 0x28400381bb1049 0x393c00340c18182 0x1c5fe80a10182)))) (q (q (q (w 0x3067588cca8143 0x2b619980ad06b1 0x34e4a6829d1099 0x2462073c0cf196d) (w 0x3be484806b0032 0x66404c8481196d 0x3ee5fe800681ef 0x24a2084cd271205)) (q (w 0x18543b8410d9e2a 0x34662c868301a2 0x25c10f849b1599 0x66407340978c7a) (w 0x2f2073ce2b0136 0x190c3e4898d18b2 0x2bc419d40bd800e 0x1c0e386470faa))) (q (q (w 0xb9c01382e8823b 0x2f2013c0a1029a 0x474433413d8b16 0x298c1068264828f) (w 0x7c29b8923023e 0xcbc58281470442 0x26140828081004e 0x28400280a5015a)) (q (w 0x1cc449789290942 0x1f5457882950e22 0x1f4416687c9131a 0x4f408e89270c86) (w 0x131c5504027800e 0x1ac7da80068103 0x332a035c007027a 0xc014876109ea))))) (q (q (q (q (w 0x53400285370012 0x26c449489130142 0x263414a87110f96 0x1f4449382cd0f92) (w 0x19143ea8af1020a 0x1c09e802700d6 0x2c1405987488007 0x185430b865d18de)) (q (w 0x17bc4bc8c9701a2 0x26c449480050006 0x1cc40568a2d0f96 0xb343e4898d052a) (w 0x2bc408287d1124e 0x1f5438882d1027a 0x1ac48980070c8a 0x6ec0034003804e))) (q (q (w 0x1f22001c003017a 0x3ec0014007965e 0x2c0a181ea8007 0x9e01a88628013) (w 0x2134014c6e90c91 0x9e29b8026806b 0xaa462c80c116e1 0x1f4c398898d1372)) (q (w 0x9c32487d50f92 0x10c71a8005006a 0x2c401e40278006 0x44c04581d90496) (w 0xc11c84930022 0xf1432582648023 0x1fda01ac63d1152 0x159c01389330bde)))) (q (q (q (w 0x81c01a80110906 0x124c11c80430a16 0x84406340278006 0x18ec13f403d81be) (w 0x1ae001847b0626 0x252c00882bf0171 0x81c11c80d5006a 0xc03584930a16)) (q (w 0x460018043004e 0x10c0e38bfd00f9 0x3d52013c0030022 0x44c03085d317ae) (w 0x440138003031a 0x9f2008c0030086 0x1c82013c0470006 0x1e447680911e22))) (q (q (w 0x4407140358006 0x13427185ca80c3 0x308c18685f30522 0xc141ac85391856) (w 0xd0457887310266 0xafc37b80690fa2 0x1a632487d50d9e 0x6541e0808707fd)) (q (w 0x1e6001838f00b6 0xc14043c121165d 0x3c12050c5ef0f92 0x14a42a588111d62) (w 0x18fc413868b0a66 0x296001882d000a 0x284704863d1055 0x124c05287f10cd6))))))) (q (q (q (q (q (q (w 0x1f5439881c7104a 0xc32087d31372 0x71c41280791042 0xc02052c01100c2) (w 0x333c48240ad896e 0x28432440b180f2 0x3c31e89090167 0x2c42a287f1020e)) (q (w 0x3e030800300f2 0x1e600180ad0cf9 0xd7c56e82930069 0x1f5457887310122) (w 0x1f244c68c59145a 0x152c42440358c92 0x20d2056c0030d16 0x94c01a80ad0186))) (q (q (w 0x1cc44c68c59017e 0x18fc32487d50f92 0x18401ac003000a 0x982007c0a5001e) (w 0x71c13540ad821a 0x2ff4030800f014a 0xc00e80ea801f 0x16e402783fe80c3)) (q (w 0x18ec1c7805b0782 0x2a4c419404f8006 0x13c488899b0022 0x3c4ab863b00c2) (w 0x29631d806080b7 0x2f12058c00f183a 0x175c2bc8013054e 0x1c9a05ec0030116)))) (q (q (q (w 0xcb41ad8187010e 0x252c2f780bd00f2 0x38246f286290c7a 0x41c47d8e231c2a) (w 0x24e43f88ec11d7e 0x3c04580a50162 0x1e6001805b0926 0x209c043c0fd0fe1)) (q (w 0x3c0088831151e 0x65c651401180b6 0x17bc06f87b90f7e 0x2c623682bf0176) (w 0xd7c38b805f0e59 0x2c44a5863d0ac6 0x1d4345854b10a6 0x243c23682bf0a8a))) (q (q (w 0x3c02d8003007e 0x252a02fc01100f2 0x23ec704863d044e 0x24e43f88ec1020e) (w 0x3c01f890f00be 0x4403c805b0926 0x13c667403f8006 0x17e249863b14da)) (q (w 0x21c48282271265 0xfc006804f00be 0x4603c805b0022 0x7b2007c00f027e) (w 0x2fba01fc00f0022 0xc5eb8c4b05ea 0x4401f800f00e2 0xc03e8824801f))))) (q (q (q (q (w 0x218c095837a8023 0x9940478224807f 0xc0ec8a8e809f 0x13c02e84ea80b7) (w 0x4ec02ec1950136 0x17e001808b0196 0x6dc04481ff008d 0x20c03f8125076a)) (q (w 0x70c04440718006 0x13c047823f024a 0xc065807104ca 0x13e419880e080e3) (w 0x1e340d588ed0a52 0x21145c9846d0a66 0x1e6002891b1202 0x381203ec2771085))) (q (q (w 0x14cc2f789790c6e 0x9dc426408788da 0x1cc4294807d010e 0x26343e589b10faa) (w 0xd043e989b90f92 0x263462c86410fa2 0x159c03c86410f92 0x1b203ec005001e)) (q (w 0x1e140f080878412 0x13dc3dc8549054e 0x214c48785ef08da 0xac03e894b123e) (w 0x16cc02f80710326 0x16c045800f0d2e 0xc2a2868b0022 0x1f6001869680b7)))) (q (q (q (w 0x16e5fe805b151d 0x23e11781791295 0x8c2ca8ecf0b25 0x2a1418382310c3a) (w 0x4e409a8969145a 0x33a454b87270e56 0x8e10882bf06be 0xce202dc05b1839)) (q (w 0x35c08780ff0082 0x6dc09240418006 0x64c0ca80788137 0x2e0454f80710b66) (w 0x76404584c3001e 0x15143458bfd0006 0x3d5402d8f1f00b6 0x3c356405b80b6))) (q (q (w 0x1b9c2f7821880f3 0x1c8464b8d61199a 0x2c6001827309ea 0x14cc08b8f631801) (w 0x391c09780b10a92 0x14a459b835b0bee 0x2bc43988c5906be 0x1f2c4d887d50d9e)) (q (w 0x1f4c4dc87c9131a 0x2ff403c80b18c8a 0x154202dc05b000a 0x1b3404240798a52) (w 0x16e02d8c1c810b 0x1e205dc27b0605 0x1cbc36489b9123a 0x46404e40798e56)))))) (q (q (q (q (q (w 0xf40fe40bd8006 0x3c353852f1226 0x3c05e89010c7e 0xf602d800f1046) (w 0x63c15f81210171 0x46474e882b003a 0x2e6001863b001a 0x2ee001800f0175)) (q (w 0xf641ba84f7154d 0xd142c185891022 0x208423680bb0ce2 0x740c281fd0316) (w 0x2bc31d86970116 0x2f6001863f153e 0xa3c063c21100d9 0x34615f835f0e4e))) (q (q (w 0x2bc00680b9017a 0x16c31f803d153e 0x740c280ba807b 0x8f205cc0030116) (w 0x50c18582650596 0xc205ec0030242 0xc600185b30216 0x3c353802310c9)) (q (w 0x7426183d30c7e 0x72011c0031d3a 0x37e0018e9d02f2 0x21b4042872f1585) (w 0x8c06f8205010b 0x18fc0068e9d003a 0x16c01e809d0006 0x2a7c0464023800a)))) (q (q (q (w 0x1c9c04381dc813b 0x2e4c0d5835b054e 0x22c007800d1202 0x2e41968185003a) (w 0x21e001805b0046 0x14cc08880791085 0x16244c6837518b2 0xd6c33883450e4e)) (q (w 0xc19685450d12 0xe94329808700f3 0x22c00e81850172 0xf4011805b000a) (w 0xfa043c003001e 0xf40118087044e 0x2e403c818a807f 0x27431d808b030a))) (q (q (w 0xc006800f1232 0xfc1028919010a 0x34002800f0046 0x8e01e805b0c7e) (w 0xc0201ec00305f5 0xc181403f8006 0x1e6001810680b7 0x46a042c00305e9)) (q (w 0xc0f440878006 0x38e00182d681bf 0xe12075c0030689 0xc1cb40fb8006) (w 0x226001808881fb 0x108207fc003081d 0xc39041058006 0x4360018444820f))))) (q (q (q (q (w 0x1152087c0031511 0xc23441118006 0x46e00184b4822f 0x148a08ec0030a15) (w 0xc2be411f8006 0x4e600185ac824b 0x16ca09dc0030749 0xc2f3413d8006)) (q (w 0x30e00180c2828f 0x18e202cc00300b1 0xc26e414b8006 0x55e001866682ab) (w 0x48a0b2c003136d 0xc02141238006 0x59e00183548087 0x120a0b4c0030ba1))) (q (q (w 0xc2ea41718006 0x5ee001831282e7 0x44a085c0030215 0xc08141138006) (w 0x2ae00180aa8207 0x7da08cc0030231 0xc00e417f8006 0x22e001808a803b)) (q (w 0x3320c0c00303b1 0xc02440cd8006 0x36600180d88093 0x6b2029c00300a5) (w 0xc02841898006 0x32e00180ca80a3 0x8fa015c0030055 0xc122418d8006)))) (q (q (q (w 0x67600181c4831f 0x4520cfc0030479 0x32c02e40038006 0x26a02ec08b0302) (w 0x2ec02780890106 0x13e04581810196 0x20e1048aef03c1 0x3782014c0291271)) (q (w 0x464014409b82f6 0x1c433880ba8053 0x22c0c080250326 0x2ee11d8162804b) (w 0x4da08ac22116b5 0x4660958a53042a 0x68e06980bf1211 0x1f24398808300d9))) (q (q (w 0x1904499802b0faa 0x24e4345802500e2 0x22c0c081fd00be 0xa4119405f8046) (w 0x93a014c023120a 0x182c32e806f117a 0x6c439387b30b32 0x1b615f80c70bde)) (q (w 0x24cc0068bfd1271 0x159c002802900da 0x8c413807d00be 0x17e01182790053) (w 0x17c49c801d1d39 0x1582038c023120a 0x31c41ad83750c2e 0x19c42f78f4b0b12))))))))) (q (q (q (q (q (q (q (q (w 0x194c499832d01d6 0x18ec05c8185003a 0xf4c02f8939001a 0x8c007891500e2) (w 0xa60458029029a 0x5e4499405f97fa 0x8c02f8939001a 0x28c011893b0052)) (q (w 0x2462014c023001e 0x3c0fe891f0166 0x9604b802480bf 0x1f4007882300be) (w 0x174059882a80bf 0x82405e812680e3 0xa9c16181e1100e 0xd7c04581810196))) (q (q (w 0x20ac0c0804f0056 0x1f543988af10166 0xa403e80710c86 0x224165803e8057) (w 0x168c10481c3060e 0x1f540248af10bda 0xdd41ce801f0c86 0x64c0bf803b1536)) (q (w 0xac2b1863d012e 0x17c03e808b001e 0x50c0cf82648057 0x16441d184cf1c92) (w 0x13e2f786830c2a 0x17602e812d1061 0x13e516898d009d 0x203405580d5024d)))) (q (q (q (w 0x13c3d98a2900bf 0x6040fe80cb121e 0x3782027c5ef0116 0x13c4a54071803a) (w 0x94038883100ba 0x1f401580711062 0x3e463940258052 0x2cc069891901d2)) (q (w 0x94011800f0057 0x25a40be8b2e809f 0xdd46cf84ac80bb 0xbc136810709f6) (w 0xd7c40682bb01c2 0x25a44d887270e4a 0x313410186d90e2a 0x25e430c865d0a82))) (q (q (w 0x3744a7814d192e 0x8a2017c5ef0256 0x1c941af8a531132 0xbc3f4873115e2) (w 0x13c48f894b10e6 0x22c002800f032a 0xbe0128029014a 0x1e0c3498f631c89)) (q (w 0x112c2cf85430ef2 0x185430b865d0b22 0x39043418c23025e 0x1f2c4d887d515e2) (w 0x19243e4898d145a 0x1822041c5ef045a 0x1d242eb8f631f46 0x28e0c880eb1be2))))) (q (q (q (q (w 0x1c9c0518fbd10a5 0x25a44d883410d9a 0x1d7438a87190e36 0x4ac6268541055e) (w 0x196c30c85ef129e 0x25e432e86170c2a 0x243c43980a392ae 0x3c48f894b005e)) (q (w 0x2940028023004a 0x21ca059c04f0052 0x2bc41a0806f0232 0x1fa43f187e50e62) (w 0x944a780050166 0x13c487894b0bde 0xfa017c0a5005e 0x218a023c04701c6))) (q (q (w 0x19143ea87310fb2 0x294a027c0051216 0x167a059c22d13ea 0xf740da846709b2) (w 0x17cc2d083a3078a 0x2e631e84c30bda 0x1bc1828c971219 0x1f5439886d70172)) (q (w 0x1f4c3a687c9131a 0x316405987d10682 0x1f543e48af1131a 0x8c002804f0c82) (w 0xdd42eb863d004a 0x160c21b839d003e 0x5fc04b800f0116 0x9601785630326)))) (q (q (q (w 0xf140e1802700f5 0x18f42c585a10b46 0x4340e18046804f 0x1cd414f8012808f) (w 0x255c0e68027008e 0xec31e80a5004a 0x160c21b839d0066 0x5fc04b800f0116)) (q (w 0x4e01785630326 0x23c418402597fa 0x5944874027825a 0x26c4a5402f9042) (w 0x9c01740339056 0xa4002856700da 0x1f4019807d0026 0x2faa013c0250052))) (q (q (w 0x4b448480e900ea 0x252c48c894d01a6 0x8c00782bf02f2 0x9c01280290026) (w 0x9e4cd89568047 0x1cc23889db1bf9 0xb2c0014033857e 0x5040a1830904ca)) (q (w 0x42c28d816b0242 0xcc05d880c8077 0x146c0758123013e 0xce00681bd0216) (w 0x3b5a023c1770649 0x884184830d05aa 0x14ec0b182ad003e 0x1cb41a0872712d2)))))) (q (q (q (q (q (w 0x1662027c2bf06be 0x3d9a037c4610be6 0x26344b4820b160e 0x1ee198804680e7) (w 0x1cb41a0806f009e 0xcc429835f0e52 0x253c487883110e6 0x34002807d004a)) (q (w 0xafc0148023012e 0x2604439408f8026 0xafc04b890f00ea 0x23c012800d0026) (w 0x7c0b140138046 0x8e2308ef4803f 0x2d2012c00f0bd1 0x4432287d50e62))) (q (q (w 0x14012819b1252 0x1a146b540258026 0x19643128f93024a 0x247c0ca801d00c2) (w 0x186045800f1202 0x23e5c0809d175d 0xa4007802500c2 0x1865fe80258026)) (q (w 0x3c04bc1790d4d 0x4c0308025011e 0x1145c04025801e 0x4fc009801100c3) (w 0x4c05640118026 0x4432087d50e62 0x4fc009800f02a2 0x1a145c040118026)))) (q (q (q (w 0x61400e813b0316 0xa4007808b0022 0x4601283d30026 0x440098bfd1259) (w 0x4fc00980608053 0x54a014c0130052 0x142b38b8100da 0x940088029001a)) (q (w 0x2b0a007c00f0026 0x6040a540119516 0x39407a8ccc8027 0x964dc80551d62) (w 0xa603c808704c9 0x37ea02ac18102dd 0x320c196811b0596 0x4840a18141022e))) (q (q (w 0x60407e811300aa 0x13440d4813880ab 0x6a4126406182da 0x50c0a0811704ca) (w 0x474089849300c2 0x2ff402a818101fa 0x1c0484055951e 0x14dc087886f0c92)) (q (w 0x21bc5a44007801e 0x14dc0038121000a 0x256c060400780aa 0x9202acd770502) (w 0x1cbc4b486c91846 0x4da012c7270e56 0x30402a8789025e 0xd7c6bb82bb0562))))) (q (q (q (q (w 0x1c60e4025804a 0x2872003cae30d5a 0x24cc03e8aab078a 0x95c413811d0142) (w 0x24e449186450faa 0x12a003c007122a 0x3fc06c81d709de 0x257c08580eb027a)) (q (w 0x185c35d86828097 0x13ec26d8dc9102a 0x224439e8ab080ab 0x113c2a189370efa) (w 0x13bc26d814f0d06 0x21b2030c37d12be 0x33413280090142 0x1f543988c7f031a))) (q (q (w 0x2b0c0c086450a6e 0x204c32287d50e62 0xfac03f406d8a6e 0x28940048199054e) (w 0x2540c080a11266 0x322004ca391006 0x5cc03cc70309f6 0xaec158832d0662)) (q (w 0x12c4248a2511da 0x24482837d00fa 0x60449887cb10d2 0x263462c800f104e) (w 0x1b45fe86450f92 0x2c2004c007000a 0x95c0078005021e 0x1c00486450faa)))) (q (q (q (w 0x16a003c81b02ba 0x12e13280098312 0x2613280870011 0x22025c1030095) (w 0x17643cc400982ae 0x2ad4768405b8706 0x744f1406d870e 0x1fe0038689011a)) (q (w 0x24fc48380251095 0x21e00780051052 0xcdc198853302e9 0x157c09081870eda) (w 0x242442185ef0ea2 0x904043800d1216 0xe431d816900d6 0x1ac5474087803a))) (q (q (w 0x44443780248117 0x124c339853702aa 0x7412089f113c6 0x9604580db0c76) (w 0x238406d86730011 0x21a004c01d13c6 0x1c01c8005004a 0x18ec0ce402580fe)) (q (w 0x18ec0858052810f 0x23e0078fb28117 0x1f82010c02100ed 0x25e406b81d702b2) (w 0x301432d80d9007a 0x21c667403d8cfa 0x1c03f803900ef 0x17bc2af80148123))))))) (q (q (q (q (q (q (w 0x8042eb803c802b 0x1e1200ac4ef002a 0x2af45608107018a 0x19415d8529002a) (w 0x24423685330356 0x6442f78149042a 0x1fc04780eb000a 0x341478007003a)) (q (w 0xb0c0104015800e 0x1ee457f8017075a 0x102c358810114ea 0x8042ec85330a52) (w 0x17bc00286ad06fa 0x244236806508da 0xa3c00a8025011e 0x20d200bc007001a))) (q (q (w 0x14dc432837d17c6 0xe4047807708da 0x1c03f8025002e 0x22c0254015802a) (w 0x5e078801d01d6 0x1c0c02387e1192d 0x22414685ef0192 0x13bc01e8021865a)) (q (w 0x8042ed85d90bae 0x11243af8040804b 0x1d1c3d18053165e 0x63407f82650372) (w 0x24c41be855f126a 0x21a40128021001e 0x24c410085d90bb6 0x2124007893511ce)))) (q (q (q (w 0x1ac0788915002e 0x344998087120a 0x1a0a00bc01d0c76 0x110c3f08c97168a) (w 0xf4277824701fe 0x175c2ec85db042a 0x24541be82010292 0x24d4473805901d6)) (q (w 0x17bc4988087120a 0x3c00e800d1266 0x109432f815a8043 0xa02012cc71030e) (w 0x13bc07f81830e52 0x854012832d007a 0x5242eb85db042e 0x3d2c1be85ef0402))) (q (q (w 0x844248009122a 0x24d44998017104e 0x21c482893111ce 0x1fc01c8015003a) (w 0x260078007001a 0x3c414815f1055 0x2400680d0802b 0x57c0044017800e)) (q (w 0x3400b89331262 0x14bc003c00f000e 0x250c39989448013 0x3d840034017801e) (w 0x9d432240078012 0x860de80308013 0x3302012c181028e 0xc60078493020a))))) (q (q (q (q (w 0x30dc0f58e230ac9 0x1a4c1088cdc8073 0xf60028c85046a 0x79a020c04500f9) (w 0xe001803f050a 0x424000c00f0001 0xcb4009403f8152 0x18d451288ed057e)) (q (w 0x144c057882501f6 0x34a009c0070032 0x28e405087eb01ee 0x60441288310c86) (w 0xa022c0070a8a 0x6f40918b39180a 0x3ac0228b430216 0x3c03e80070a36))) (q (q (w 0x2840cc80d28007 0x2c1e086431402 0x12c04988251062 0x3ac0038545031e) (w 0x2e007807d028e 0x860a38021000d 0xafc0108a251061 0x1f400980030016)) (q (w 0x34c5fe80e68007 0x204442986430142 0x1c2a28003108e 0x1fac07b882a8007) (w 0x20c43218a390142 0x2e0038181104a 0x2c1408a80f300d9 0x11600283310043)))) (q (q (q (w 0x331402280470041 0x33c1fd802186ea 0x31040e48e2b1e36 0x250c05786a71296) (w 0x257c50f8c590c86 0x28b44c680731362 0x1c9c394872b12d2 0xafc5a1835f02f2)) (q (w 0x4c00280070016 0x2e007800300fa 0x20044128121024d 0x190c51c80a1060a) (w 0x172022c5ef000e 0xd7c50a87270c32 0x59c0e0880d0586 0x1c02280af1062))) (q (q (w 0x10644a540478bde 0x1c0b380e70382 0x3341d982648097 0x200419680ab0902) (w 0x249c51c88ed0332 0x12e003804b015e 0x1fac06780990801 0x28e41df8e2b0332)) (q (w 0x12c41288311056 0xa62023c047000e 0x252c71580cf0042 0x250c05788310d4e) (w 0x257c50f8c590c86 0x25a44c680731362 0x5e439387290e56 0x2c02382bf06be)))))) (q (q (q (q (q (w 0x1400380130006 0x1b92001c00f00fa 0x181c090813500ae 0x1cc45128add028a) (w 0xdf43e9874d0faa 0x1514069863d0be6 0x3d9c3418979000e 0x257c4c6837d029e)) (q (w 0x146c3e587c91046 0x208432180c301d6 0x20a441688311022 0x1f40028007104a) (w 0x2ba005c00f0006 0x2ff4429802f0066 0x1c2a2817901a6 0x4e005800300fa))) (q (q (w 0x49a000c0011205 0x1fb408f80ab155a 0x944298a391eae 0x4c00381810002) (w 0x2e001807d0016 0x2ac09380cd1559 0x28e44768805065a 0x3c00381811286)) (q (w 0xbc15c805e8027 0x1c0c085ef008a 0x49c0b188068043 0x3340c682650286) (w 0x60451c88ed065a 0x1ec5ae4025800e 0x1cb429d834100ce 0xd7c2fa85f30e52)))) (q (q (q (w 0xbc02f82c30572 0x6040028021004a 0x4e00380010026 0x3afc1cf841d0191) (w 0x8600780071d82 0x9625381970955 0xdf40128dc10191 0x257c38180211046)) (q (w 0xcdc19882b11362 0x190c4768a250f96 0x20a441688311042 0x1400380010026) (w 0x1bc0274013801e 0x1c321894b005e 0xd043958a1f000a 0x1ca403d81790e5a))) (q (q (w 0x20c2010c2bf06be 0x8400040258c86 0x1cac50f8025000e 0x263462c82bf06be) (w 0x4c15f835f0e4e 0x603e80030016 0xb46f88a411c19 0x42c01d81231672)) (q (w 0x1dd441a8a1901d6 0x3c00388670a8a 0x1c56180e68007 0x2e32187d50e62) (w 0x12402d8ca50d75 0x218c1be8055003e 0x26c44c680030016 0x1f24436873115e2))))) (q (q (q (q (w 0x219405087d50f96 0x204c43781710c86 0x1514435886710e6 0x403e8005000e) (w 0x5e449e4001801e 0x26c0214003801e 0x1c000863f015e 0x5403880a88017)) (q (w 0x18fc057800d0016 0x22000c0070002 0xaa004c00f127e 0x1c2a2801901ee) (w 0x4e12d80008017 0x2e392800b04bd 0x128401a80a101dd 0x20c0d1401f800e))) (q (q (w 0x263462c801f04b2 0x1cc400385450f92 0xc200fc0010faa 0x12ba010c63d029a) (w 0x26c4196806100c6 0x1f643e9874d0f96 0x263462c87d50e62 0x400385450f92)) (q (w 0x95405f88ed06fa 0x7c2c5802104b2 0x1461180130016 0x31643ea8af10e62) (w 0x2432187c9131a 0x29a004cbfd0002 0xaec3b680dd112a 0x4439835f0256)))) (q (q (q (w 0x250c2af83d3129e 0x172005c00f0bde 0x2c393898d1d8e 0x58401c8a008017) (w 0x252c1df8e2b0332 0x53400380190016 0x2e00780090002 0xa46858de50cf9)) (q (w 0x1fc42898ec11d7e 0x4dc3f14013801e 0xcb4009891f0146 0x4ac1af835b0576) (w 0x1514013894f000a 0x52410a890f000e 0x345a00fc8730bde 0xb745db8b5d1ebe))) (q (q (w 0x25e464b86190cba 0x257c1a08c2318de 0x1cb44b48a2d131a 0x85400f87270e52) (w 0x142f7855f0292 0x3c487894f1286 0x15dc34780de803f 0x181c30283e70252)) (q (w 0x325c3a787670f3e 0x1f8c1be8107028a 0xaec158812b026e 0x3a403c8c2c804b) (w 0x4c48f80250662 0xd6c15882bb065a 0x253c4a1800506be 0x243c0038545004e)))))))) (q (q (q (q (q (w 0x40058873001e 0xdc52940138012 0x53c4398f670256 0x14442980eb0a36) (w 0x308c010891f06fa 0x26344d8895f0d92 0x1c9c394872b12d2 0x243c00f894b0026)) (q (w 0x250c00280010016 0x240038545004e 0x99c205400b801e 0x18742a0853b0d3e) (w 0x21cc0088c4d041e 0x257c5428c23190a 0x1c9c394872b12d2 0x1c00c891f1586))) (q (q (w 0xafc4a78943000a 0xf475b4013801e 0x2bd4011891f041e 0x2a141a08c230042) (w 0x1cac396896914aa 0x243c03a8ac30e4e 0xafc0bc894b0026 0x400489430016)) (q (w 0x22f45db4009801e 0x263c184822b0c3a 0x25a44af86c90682 0x4ac008807b0a76) (w 0x1ca4395872d00e6 0x2b0c48c80d30e4e 0xafc003854501da 0x21b2005c003000a)))) (q (q (q (w 0x7c400c800b02f2 0x34054807113aa 0x2400780070c76 0x94c00040098002) (w 0x190c3ea87311252 0x219c004808d125a 0x2043e440018012 0x17bc0008643060a)) (q (w 0x2e164807c8013 0x2008c0410001 0x2c00040138a7a 0x395c5ae81e48017) (w 0x17d430e82d31e0e 0xc14184830d009a 0x2c0998c2b0a72 0x257c0048f15080e))) (q (q (w 0x2bc4610853f0f96 0x5c32180130faa 0x2631f80010986 0x101c00480690021) (w 0xa004c0011e2a 0x3c0048943001a 0xc00e81a08007 0x3c00480071286)) (q (w 0x247aa80008007 0x2a008c01d0017 0x9c00380111896 0x4600480070a8a) (w 0x36006817b0029 0x2c0068c4b004d 0x4400380090a8a 0xadc098801a801b))))) (q (q (q (w 0x2d0c2cd8685010a 0x3e00780070a26 0x187416981cf176d 0xc240098539190a) (w 0x82c4b4895f150a 0x26f439387290e56 0x312c4a7813306be 0x140048001001e)) (q (w 0x4415f8003000e 0x1514013800d029a 0x2da001c009000e 0x1514013803f0d0a) (w 0x2400084c3000e 0x25a002c00b003a 0x40018005153e 0x12))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h27 h28 h31 h32 h44 h47 h52 h56 h58 h59 h62 h63 h64 h79 h108 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,Z931,(R Z1869 u108 108),(R Z2858 u127 127)⟩,⟨⟨Z174,Z3991,Z174,Z174⟩,(R u85 Z1106 85),Z2055,(R u63 (R u47 Z3225 47) 63)⟩,⟨⟨Z489,Z4103,Z489,Z489⟩,(R Z1339 u122 122),(R Z2354 u62 62),Z3524⟩,⟨Z651,Z1728,(R Z2588 u122 122),Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3928,(R u1 Z37 1),(R u1 Z37 1)⟩,Z981,(R u37 Z1907 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z284,Z4011,Z284,Z284⟩,(R u85 Z1167 85),Z2117,Z3328⟩,⟨⟨Z512,(R Z4122 u62 62),Z512,Z512⟩,(R u21 Z1452 21),Z2374,Z3602⟩,⟨Z698,Z1763,Z2641,Z3784⟩⟩,⟨⟨⟨Z88,Z3948,Z88,Z88⟩,Z1030,Z1957,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z404,(R Z4032 u62 62),Z404,Z404⟩,(R u56 Z1201 56),(R (R Z2169 u108 108) u122 122),Z3428⟩,⟨⟨Z542,Z4143,Z542,Z542⟩,Z1543,(R u63 (R u47 Z2402 47) 63),Z3649⟩,⟨Z821,Z1800,(R Z2696 u120 120),Z3833⟩⟩,⟨⟨⟨Z141,(R Z3968 u79 79),Z141,Z141⟩,(R u85 Z1062 85),(R u56 Z2017 56),(R u121 Z3137 121)⟩,⟨⟨Z466,Z4082,Z466,Z466⟩,Z1293,(R u47 (R u37 Z2290 37) 47),Z3495⟩,⟨Z599,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2511,Z3708⟩,⟨Z899,(R Z1841 u52 52),Z2796,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z936,(R u37 Z1882 37),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z178,Z3995,Z178,Z178⟩,(R u85 Z1111 85),Z2064,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z496,Z4107,Z496,Z496⟩,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2359,Z3564⟩,⟨(R (R Z666 u69 69) u79 79),Z1735,(R Z2593 u122 122),Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3932,(R u1 Z44 1),(R u1 Z44 1)⟩,Z990,(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨⟨Z291,Z4017,Z291,Z291⟩,(R u32 Z1187 32),(R (R Z2140 u44 44) u58 58),Z3337⟩,⟨⟨Z517,Z4127,Z517,Z517⟩,(R u85 Z1490 85),(R u63 (R u47 Z2385 47) 63),Z3615⟩,⟨Z713,Z1773,Z2645,Z3791⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3952,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1036,(R u37 Z1961 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4039,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1230 u96 96) u120 120),(R (R Z2194 u44 44) u59 59),Z3434⟩,⟨⟨(R (R Z563 u79 79) u91 91),Z4149,(R (R Z563 u79 79) u91 91),(R (R Z563 u79 79) u91 91)⟩,(R Z1547 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3654⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,(R u37 (R u21 Z2716 21) 37),Z3858⟩⟩,⟨⟨⟨Z155,(R Z3972 u79 79),Z155,Z155⟩,(R u85 Z1068 85),Z2024,Z3186⟩,⟨⟨Z472,Z4086,Z472,Z472⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2320 101),Z3505⟩,⟨Z612,(R u37 (R u1 Z1677 1) 37),Z2547,Z3716⟩,⟨Z904,Z1845,(R Z2802 u120 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u27 Z945 27),(R u101 Z1891 101),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z182,Z3999,Z182,Z182⟩,(R u21 Z1132 21),Z2086,Z3318⟩,⟨⟨Z500,(R Z4112 u62 62),Z500,Z500⟩,Z1435,Z2366,Z3570⟩,⟨Z671,Z1753,(R (R Z2615 u52 52) u59 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3937,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨⟨Z333,Z4023,Z333,Z333⟩,(R u56 (R u32 Z1191 32) 56),Z2148,Z3359⟩,⟨⟨Z521,Z4133,Z521,Z521⟩,(R u32 Z1503 32),(R u47 Z2389 47),Z3619⟩,⟨Z720,Z1785,Z2677,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1040,(R u101 Z1985 101),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u65 Z449 65),Z4043,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1245 57),(R (R Z2219 u108 108) u111 111),Z3446⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4157,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2481,Z3661⟩,⟨(R u85 (R u65 Z868 65) 85),Z1817,(R u101 (R u85 Z2742 85) 101),Z3862⟩⟩,⟨⟨⟨Z159,(R Z3976 u79 79),Z159,Z159⟩,(R u21 Z1077 21),(R u56 Z2030 56),Z3199⟩,⟨⟨Z476,Z4090,Z476,Z476⟩,Z1317,Z2330,Z3510⟩,⟨(R Z616 u108 108),(R u101 (R u65 Z1703 65) 101),(R (R Z2563 u52 52) u58 58),Z3724⟩,⟨Z922,Z1854,(R u56 Z2813 56),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,Z959,(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨Z186,Z4003,Z186,Z186⟩,(R Z1154 u31 31),(R u121 Z2102 121),Z3323⟩,⟨⟨Z504,Z4117,Z504,Z504⟩,(R (R Z1442 u91 91) u96 96),Z2370,Z3577⟩,⟨Z691,Z1758,(R Z2620 u59 59),Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3942,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1017,(R u101 Z1938 101),(R u121 Z3027 121)⟩,⟨⟨Z399,Z4027,Z399,Z399⟩,(R u32 Z1196 32),(R (R Z2164 u108 108) u122 122),Z3399⟩,⟨⟨(R u27 Z529 27),Z4138,(R u27 Z529 27),(R u27 Z529 27)⟩,(R Z1525 u62 62),(R u63 (R u47 Z2394 47) 63),Z3637⟩,⟨(R (R Z745 u16 16) u31 31),Z1796,Z2687,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3962 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1050 21),(R u101 Z2000 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z460,(R Z4048 u62 62),Z460,Z460⟩,(R u121 Z1271 121),Z2276,Z3467⟩,⟨Z592,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R (R Z2486 u108 108) u111 111),Z3668⟩,⟨Z894,Z1825,(R u56 Z2765 56),Z3868⟩⟩,⟨⟨⟨Z163,Z3982,Z163,Z163⟩,(R u21 Z1082 21),Z2046,(R Z3206 u122 122)⟩,⟨⟨Z480,Z4097,Z480,Z480⟩,Z1331,Z2344,Z3517⟩,⟨Z622,Z1724,Z2579,Z3752⟩,⟨Z927,(R Z1865 u108 108),Z2851,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3909,(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,(R Z1870 u108 108),(R u56 Z2862 56)⟩,⟨⟨Z175,Z3992,Z175,Z175⟩,(R u85 Z1107 85),(R Z2058 u120 120),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨⟨Z491,Z4104,Z491,Z491⟩,(R Z1340 u122 122),(R Z2355 u62 62),Z3525⟩,⟨Z654,Z1729,(R Z2589 u122 122),Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3929,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z983 u91 91),(R u37 Z1908 37),(R u121 Z2935 121)⟩,⟨⟨Z286,Z4012,Z286,Z286⟩,(R u85 Z1168 85),Z2124,Z3331⟩,⟨⟨Z513,Z4124,Z513,Z513⟩,(R u21 Z1456 21),Z2375,Z3604⟩,⟨Z700,Z1765,Z2642,Z3786⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3949,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1031,Z1958,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z405,Z4036,Z405,Z405⟩,(R u56 (R u32 Z1202 32) 56),Z2170,Z3430⟩,⟨⟨Z547,Z4145,Z547,Z547⟩,Z1544,(R u47 Z2404 47),Z3651⟩,⟨(R (R Z824 u79 79) u96 96),Z1801,(R Z2698 u120 120),Z3835⟩⟩,⟨⟨⟨Z149,(R Z3969 u79 79),Z149,Z149⟩,(R u85 Z1064 85),(R u56 Z2019 56),(R u121 Z3138 121)⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,Z1296,(R u47 (R u37 Z2291 37) 47),Z3496⟩,⟨Z602,Z1659,(R u121 Z2516 121),Z3712⟩,⟨Z901,(R (R Z1842 u44 44) u52 52),Z2797,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u27 Z941 27),(R u37 (R Z1888 u5 5) 37),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z179,Z3996,Z179,Z179⟩,(R u85 Z1112 85),(R u57 Z2067 57),(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z497,Z4108,Z497,Z497⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2361,Z3566⟩,⟨(R (R Z668 u69 69) u79 79),Z1749,Z2594,Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3933,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,(R u37 Z1913 37),(R u121 Z2939 121)⟩,⟨⟨(R Z296 u69 69),Z4020,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1188,(R (R Z2141 u44 44) u58 58),Z3339⟩,⟨⟨(R u27 Z518 27),Z4128,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1496,(R u47 Z2386 47),Z3616⟩,⟨Z715,Z1774,Z2646,Z3792⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3953,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,(R u47 (R u37 Z1969 37) 47),Z3083⟩,⟨⟨(R u65 Z437 65),Z4040,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1235,Z2211,Z3436⟩,⟨⟨(R (R Z564 u79 79) u91 91),Z4151,(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,(R Z1549 u96 96),Z2475,Z3656⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,(R u37 (R u21 Z2719 21) 37),Z3859⟩⟩,⟨⟨⟨Z156,(R Z3973 u79 79),Z156,Z156⟩,(R u85 Z1069 85),(R u56 Z2025 56),Z3187⟩,⟨⟨Z473,Z4087,Z473,Z473⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2322 101),Z3506⟩,⟨(R Z613 u108 108),(R u37 (R u1 Z1678 1) 37),Z2551,Z3718⟩,⟨Z906,Z1848,(R Z2803 u120 120),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3919 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z946,(R u101 Z1892 101),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z183,Z4000,Z183,Z183⟩,(R u21 Z1133 21),(R u121 Z2093 121),Z3319⟩,⟨⟨Z501,Z4114,Z501,Z501⟩,Z1436,Z2367,Z3572⟩,⟨Z688,Z1754,(R (R Z2616 u52 52) u59 59),Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3938 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1935 101),(R u121 Z2943 121)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4024,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1193 32),Z2150,Z3384⟩,⟨⟨(R u27 Z522 27),Z4134,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u32 Z1511 32),(R u63 (R u47 Z2390 47) 63),Z3620⟩,⟨Z721,Z1787,Z2681,Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3958,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1041,(R u101 Z1987 101),(R Z3100 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4044,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u57 (R u27 Z1248 27) 57),(R Z2220 u108 108),Z3447⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4158 u62 62),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R (R (R Z1602 u79 79) u91 91) u96 96) u127 127),(R (R Z2482 u108 108) u111 111),Z3663⟩,⟨(R u85 (R u65 Z873 65) 85),Z1818,(R u101 (R u85 Z2745 85) 101),Z3863⟩⟩,⟨⟨⟨Z160,(R Z3978 u79 79),Z160,Z160⟩,(R u21 Z1078 21),(R u56 Z2031 56),Z3200⟩,⟨⟨Z477,Z4091,Z477,Z477⟩,Z1325,Z2336,Z3512⟩,⟨(R Z617 u108 108),(R u101 (R u65 Z1704 65) 101),(R Z2564 u52 52),Z3742⟩,⟨Z923,Z1856,(R u63 (R u56 Z2814 56) 63),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57)⟩,⟨⟨Z187,Z4004,Z187,Z187⟩,(R u85 Z1156 85),(R u121 Z2106 121),Z3325⟩,⟨⟨Z505,Z4118,Z505,Z505⟩,(R (R Z1443 u91 91) u96 96),Z2371,Z3578⟩,⟨(R Z692 u16 16),Z1759,Z2626,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3943,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1020,(R u101 Z1939 101),(R u121 Z3028 121)⟩,⟨⟨Z400,Z4028,Z400,Z400⟩,(R u56 (R u32 Z1197 32) 56),(R (R Z2166 u108 108) u122 122),Z3412⟩,⟨⟨(R u27 Z531 27),(R Z4139 u62 62),(R u27 Z531 27),(R u27 Z531 27)⟩,Z1532,(R u63 (R u47 Z2398 47) 63),Z3644⟩,⟨Z814,Z1797,Z2688,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3963 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2009 u111 111),Z3105⟩,⟨⟨Z462,Z4079,Z462,Z462⟩,(R u121 Z1280 121),(R u47 (R u37 Z2278 37) 47),Z3488⟩,⟨Z594,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u31 31) 32) u64 64),(R Z2487 u108 108),Z3670⟩,⟨Z896,Z1831,(R u56 Z2766 56),Z3875⟩⟩,⟨⟨⟨Z164,Z3983,Z164,Z164⟩,(R u21 Z1083 21),Z2048,(R Z3207 u122 122)⟩,⟨⟨Z481,Z4098,Z481,Z481⟩,(R Z1336 u122 122),Z2347,Z3519⟩,⟨Z624,Z1725,Z2580,Z3753⟩,⟨Z928,(R Z1866 u108 108),(R (R Z2853 u120 120) u127 127),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3910,(R u1 Z11 1),(R u1 Z11 1)⟩,Z933,(R u37 Z1875 37),(R u56 Z2863 56)⟩,⟨⟨Z176,Z3993,Z176,Z176⟩,(R u85 Z1108 85),(R Z2060 u120 120),Z3302⟩,⟨⟨Z492,Z4105,Z492,Z492⟩,(R u27 Z1355 27),Z2356,Z3540⟩,⟨Z663,Z1730,(R Z2591 u122 122),Z3758⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z988 u91 91),(R u37 Z1909 37),(R u121 Z2936 121)⟩,⟨⟨Z287,(R Z4013 u62 62),Z287,Z287⟩,Z1180,Z2135,Z3333⟩,⟨⟨(R u27 Z515 27),Z4125,(R u27 Z515 27),(R u27 Z515 27)⟩,(R Z1470 u31 31),Z2379,Z3613⟩,⟨Z702,Z1770,Z2643,Z3787⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3950,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1033,(R u37 Z1959 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z406,Z4037,Z406,Z406⟩,Z1214,(R u47 Z2181 47),Z3432⟩,⟨⟨(R (R Z559 u79 79) u91 91),(R Z4146 u62 62),(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,Z1545,Z2435,Z3652⟩,⟨(R (R Z827 u79 79) u96 96),Z1808,(R Z2699 u120 120),Z3841⟩⟩,⟨⟨⟨Z150,(R Z3970 u79 79),Z150,Z150⟩,(R u85 Z1065 85),Z2022,(R u121 Z3150 121)⟩,⟨⟨Z470,Z4084,Z470,Z470⟩,Z1305,(R u101 Z2310 101),Z3500⟩,⟨Z603,(R u37 (R u1 Z1666 1) 37),Z2537,Z3713⟩,⟨Z902,(R (R Z1843 u44 44) u52 52),Z2798,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,(R u65 Z21 65),(R u65 Z21 65)⟩,Z943,(R u101 Z1889 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z180,Z3997,Z180,Z180⟩,Z1129,(R u57 Z2070 57),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z498,Z4109,Z498,Z498⟩,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2362,Z3568⟩,⟨(R Z669 u69 69),Z1750,Z2610,Z3762⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3934,(R u65 Z62 65),(R u65 Z62 65)⟩,Z995,(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨(R Z298 u69 69),Z4021,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1189 56),(R Z2142 u58 58),Z3341⟩,⟨⟨Z519,Z4130,Z519,Z519⟩,Z1500,(R u47 Z2387 47),Z3617⟩,⟨Z718,Z1775,Z2675,Z3816⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,(R u37 Z1970 37),Z3085⟩,⟨⟨(R u65 Z443 65),Z4041,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2217 u108 108) u111 111),Z3437⟩,⟨⟨Z565,(R Z4152 u62 62),Z565,Z565⟩,(R Z1550 u96 96),Z2476,Z3658⟩,⟨(R u21 (R u1 Z849 1) 21),Z1813,(R u37 (R u21 Z2720 21) 37),Z3860⟩⟩,⟨⟨⟨Z157,(R Z3974 u79 79),Z157,Z157⟩,(R u85 Z1073 85),(R u56 Z2028 56),Z3188⟩,⟨⟨Z474,Z4088,Z474,Z474⟩,(R (R Z1314 u28 28) u58 58),(R Z2325 u111 111),Z3508⟩,⟨(R Z614 u108 108),(R u101 (R u65 Z1692 65) 101),Z2560,Z3721⟩,⟨Z908,Z1850,Z2806,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z954 27),(R u101 Z1894 101),(R u57 Z2923 57)⟩,⟨⟨Z184,Z4001,Z184,Z184⟩,(R u21 Z1141 21),(R u121 Z2096 121),Z3321⟩,⟨⟨Z502,Z4115,Z502,Z502⟩,Z1440,Z2368,Z3574⟩,⟨Z689,Z1755,(R (R Z2618 u52 52) u59 59),Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3940 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1936 101),(R u121 Z2944 121)⟩,⟨⟨Z359,Z4025,Z359,Z359⟩,Z1194,Z2152,Z3385⟩,⟨⟨(R u27 Z524 27),Z4135,(R u27 Z524 27),(R u27 Z524 27)⟩,(R u32 Z1512 32),(R u47 Z2391 47),Z3632⟩,⟨Z722,Z1788,Z2682,Z3827⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3959 u62 62),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1044 21),(R u101 Z1996 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z455,Z4045,Z455,Z455⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2221 u108 108) u111 111),Z3452⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4159 u62 62),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,(R (R (R (R Z1604 u79 79) u91 91) u96 96) u127 127),(R (R Z2483 u108 108) u111 111),Z3665⟩,⟨(R u85 (R u65 Z875 65) 85),Z1819,(R u101 (R u85 Z2746 85) 101),Z3864⟩⟩,⟨⟨⟨Z161,(R (R Z3979 u62 62) u79 79),Z161,Z161⟩,(R u21 Z1080 21),Z2042,Z3204⟩,⟨⟨Z478,Z4092,Z478,Z478⟩,Z1326,Z2340,Z3514⟩,⟨Z618,Z1712,(R (R Z2565 u52 52) u58 58),Z3746⟩,⟨Z924,Z1860,(R u63 (R u56 Z2815 56) 63),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3926,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,Z1905,(R u57 Z2927 57)⟩,⟨⟨Z190,Z4007,Z190,Z190⟩,(R u85 Z1158 85),(R u121 Z2109 121),Z3326⟩,⟨⟨Z506,Z4119,Z506,Z506⟩,(R (R Z1445 u91 91) u96 96),Z2372,Z3579⟩,⟨(R Z693 u16 16),Z1760,Z2630,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1023,(R u101 Z1940 101),(R u121 Z3039 121)⟩,⟨⟨Z401,Z4029,Z401,Z401⟩,(R u32 Z1199 32),(R (R Z2167 u108 108) u122 122),Z3424⟩,⟨⟨(R u27 Z532 27),Z4141,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1533,(R u63 (R u47 Z2399 47) 63),Z3645⟩,⟨Z816,Z1798,Z2689,Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3964 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),Z2011,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z463,Z4080,Z463,Z463⟩,(R Z1282 u91 91),(R u37 Z2284 37),Z3489⟩,⟨Z596,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z2488,Z3701⟩,⟨Z897,(R (R Z1839 u44 44) u52 52),(R u56 Z2769 56),Z3880⟩⟩,⟨⟨⟨Z172,Z3984,Z172,Z172⟩,(R u21 Z1085 21),Z2050,(R Z3209 u122 122)⟩,⟨⟨Z486,(R Z4099 u62 62),Z486,Z486⟩,(R Z1337 u122 122),(R Z2352 u62 62),Z3521⟩,⟨(R Z643 u5 5),Z1726,Z2583,Z3754⟩,⟨Z929,Z1867,(R (R Z2854 u120 120) u127 127),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3911,(R u1 Z16 1),(R u1 Z16 1)⟩,Z934,(R u37 Z1878 37),(R u56 Z2869 56)⟩,⟨⟨Z177,Z3994,Z177,Z177⟩,(R u85 Z1109 85),(R Z2061 u120 120),(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z495,Z4106,Z495,Z495⟩,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2358,Z3563⟩,⟨(R (R Z665 u69 69) u79 79),Z1732,(R Z2592 u122 122),Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨⟨Z288,(R Z4014 u62 62),Z288,Z288⟩,Z1182,(R (R Z2138 u44 44) u58 58),Z3335⟩,⟨⟨Z516,Z4126,Z516,Z516⟩,(R u85 Z1481 85),(R u47 Z2383 47),Z3614⟩,⟨Z709,Z1771,Z2644,Z3789⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3951,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1035,(R u47 (R u37 Z1960 37) 47),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z408 1),Z4038,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1220,(R u47 Z2188 47),Z3433⟩,⟨⟨(R (R Z561 u79 79) u91 91),Z4148,(R (R Z561 u79 79) u91 91),(R (R Z561 u79 79) u91 91)⟩,Z1546,(R u47 Z2437 47),Z3653⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R u37 (R u21 Z2710 21) 37),Z3854⟩⟩,⟨⟨⟨Z151,(R Z3971 u79 79),Z151,Z151⟩,(R u85 Z1066 85),(R u56 Z2023 56),(R Z3155 u127 127)⟩,⟨⟨Z471,Z4085,Z471,Z471⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),Z3501⟩,⟨Z608,(R u37 (R u1 Z1672 1) 37),Z2541,Z3715⟩,⟨Z903,(R (R Z1844 u44 44) u52 52),Z2799,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3916 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z944 27),(R u101 Z1890 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z181,Z3998,Z181,Z181⟩,(R u21 Z1130 21),(R u57 Z2074 57),Z3317⟩,⟨⟨Z499,Z4111,Z499,Z499⟩,Z1434,Z2365,Z3569⟩,⟨(R (R Z670 u69 69) u79 79),Z1752,Z2613,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3935,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1001,(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨⟨(R Z323 u5 5),Z4022,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u32 Z1190 32),(R (R Z2143 u44 44) u58 58),Z3351⟩,⟨⟨(R u27 Z520 27),(R Z4131 u62 62),(R u27 Z520 27),(R u27 Z520 27)⟩,(R u32 Z1501 32),(R u63 (R u47 Z2388 47) 63),Z3618⟩,⟨Z719,Z1782,Z2676,Z3817⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3955,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1039,(R u47 (R u37 Z1972 37) 47),Z3096⟩,⟨⟨(R u65 Z446 65),Z4042,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1242 57),(R (R Z2218 u108 108) u111 111),Z3439⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4156,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,(R Z1552 u96 96),Z2477,Z3660⟩,⟨(R u85 (R u65 Z862 65) 85),Z1814,(R u101 (R u85 Z2736 85) 101),Z3861⟩⟩,⟨⟨⟨Z158,(R Z3975 u79 79),Z158,Z158⟩,(R u85 (R Z1075 u69 69) 85),Z2029,Z3198⟩,⟨⟨Z475,Z4089,Z475,Z475⟩,Z1316,Z2329,Z3509⟩,⟨(R Z615 u108 108),(R u101 (R u65 Z1698 65) 101),(R (R Z2562 u52 52) u58 58),Z3722⟩,⟨Z920,Z1851,(R u63 (R u56 Z2811 56) 63),(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3921,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z956 27),(R u101 Z1895 101),(R u57 Z2924 57)⟩,⟨⟨Z185,Z4002,Z185,Z185⟩,(R u21 Z1142 21),(R u121 Z2100 121),Z3322⟩,⟨⟨Z503,Z4116,Z503,Z503⟩,(R (R Z1441 u91 91) u96 96),Z2369,Z3575⟩,⟨Z690,Z1757,(R (R Z2619 u52 52) u59 59),Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3941,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1015 u28 28) u52 52),(R u101 Z1937 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z379 u16 16),Z4026,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u56 Z1195 56),Z2161,Z3395⟩,⟨⟨(R u27 Z528 27),Z4136,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u32 Z1514 32),(R u63 (R u47 Z2392 47) 63),Z3635⟩,⟨Z723,Z1791,Z2683,Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3961 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1046 21),(R u101 Z1997 101),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z459,Z4047,Z459,Z459⟩,(R u121 Z1268 121),(R Z2222 u111 111),Z3458⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4165 u62 62),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R u32 (R (R (R Z1627 u16 16) u28 28) u31 31) 32),(R (R Z2484 u108 108) u111 111),Z3666⟩,⟨Z883,Z1822,Z2753,Z3866⟩⟩,⟨⟨⟨Z162,Z3981,Z162,Z162⟩,(R u21 Z1081 21),Z2044,(R Z3205 u122 122)⟩,⟨⟨Z479,Z4094,Z479,Z479⟩,Z1328,Z2342,Z3515⟩,⟨Z621,Z1723,(R (R Z2567 u52 52) u58 58),Z3747⟩,⟨Z925,Z1863,(R u63 Z2824 63),Z3901⟩⟩⟩,⟨⟨⟨⟨Z35,Z3927,Z35,Z35⟩,Z972,(R u37 Z1906 37),(R u57 Z2928 57)⟩,⟨⟨Z247,Z4008,Z247,Z247⟩,(R u85 Z1159 85),Z2112,Z3327⟩,⟨⟨Z507,Z4121,Z507,Z507⟩,Z1447,Z2373,Z3591⟩,⟨(R Z694 u16 16),Z1761,Z2636,Z3783⟩⟩,⟨⟨⟨Z87,Z3947,Z87,Z87⟩,Z1029,(R u101 Z1941 101),Z3052⟩,⟨⟨Z402,Z4031,Z402,Z402⟩,(R u56 (R u32 Z1200 32) 56),(R Z2168 u122 122),Z3427⟩,⟨⟨Z534,Z4142,Z534,Z534⟩,Z1536,(R u63 (R u47 Z2401 47) 63),Z3647⟩,⟨Z818,Z1799,Z2693,Z3832⟩⟩,⟨⟨⟨Z139,(R Z3967 u79 79),Z139,Z139⟩,(R u85 Z1061 85),Z2016,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z465,Z4081,Z465,Z465⟩,Z1288,(R u47 (R u37 Z2287 37) 47),Z3491⟩,⟨Z597,(R (R u32 (R (R (R Z1631 u16 16) u28 28) u31 31) 32) u64 64),(R u57 Z2490 57),Z3707⟩,⟨Z898,(R Z1840 u44 44),(R Z2778 u62 62),Z3881⟩⟩,⟨⟨⟨Z173,Z3989,Z173,Z173⟩,(R u85 Z1103 85),Z2052,(R Z3210 u122 122)⟩,⟨⟨Z488,(R Z4100 u62 62),Z488,Z488⟩,(R Z1338 u122 122),(R Z2353 u62 62),Z3522⟩,⟨(R Z644 u5 5),Z1727,Z2586,Z3755⟩,⟨Z930,(R Z1868 u108 108),(R (R Z2856 u120 120) u127 127),Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
