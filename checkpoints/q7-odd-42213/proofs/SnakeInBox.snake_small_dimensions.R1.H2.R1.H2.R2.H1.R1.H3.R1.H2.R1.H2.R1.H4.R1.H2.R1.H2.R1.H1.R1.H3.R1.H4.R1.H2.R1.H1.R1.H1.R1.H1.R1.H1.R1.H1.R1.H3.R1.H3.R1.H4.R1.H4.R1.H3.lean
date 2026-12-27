import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s2693847 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967321215016) (lf 57349) (lf 57349)) (lf 128104984289445) (lf 1630405) (lf 62129789829200)) (node (node (lf 11342520453) (lf 15033262176) (lf 11342520453) (lf 11342520453)) (lf 16040452239) (lf 12396716465226540220432) (lf 68727664902236)) (node (lf 5838659603) (lf 6936804533563976614036) (lf 16980386013) (lf 3162407)) (node (lf 123708011454609) (lf 4362592303) (lf 15638257833) (lf 3342703))) (node (node (node (lf 2483101701) (lf 117659824472116) (lf 2483101701) (lf 2483101701)) (lf 876591) (lf 876635) (lf 1007667)) (node (node (lf 113811198713999) (lf 16107044971) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446953) (lf 1728595) (lf 909375)) (node (lf 2147663880) (lf 136901614280873) (lf 53332488618016) (lf 3195197)) (node (lf 55528894341157) (lf 35738154827808) (lf 1941739) (lf 9664552976))) (node (node (node (lf 7231862348606289805445) (lf 15772155968) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315267629) (lf 7315497029) (lf 2056371)) (node (lf 6493974569610265067656) (lf 106114751766673) (lf 1761367) (lf 3162371)) (node (lf 14832279693) (lf 9224227824150620029082) (lf 9003074085041039229124) (lf 3195211)) (node (lf 1368103) (lf 9445602263833815416992) (lf 139104396091621) (lf 1294443))) (node (node (node (lf 11208417415) (lf 16107044931) (lf 11208417415) (lf 11208417415)) (lf 7449485359) (lf 647239) (lf 16712130745)) (node (lf 12013756563) (lf 12550840499) (lf 16846119067) (lf 3211535)) (node (lf 855771350710796430) (lf 12685107381) (lf 131407143297191) (lf 3244383)) (node (lf 1384489) (lf 13758931077) (lf 7449927759) (lf 14362632278)))) (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (lf 128105521160329) (lf 1712325) (lf 141303419363565)) (node (node (lf 11611021453) (lf 138553498501216) (lf 11611021453) (lf 11611021453)) (lf 26941189333009) (lf 132506252353743) (lf 68726725247036)) (node (lf 5838659603) (lf 9002857884217955877012) (lf 794715) (lf 3326247)) (node (lf 417827) (lf 516143) (lf 16712016101) (lf 10604380176))) (node (node (node (lf 2483200005) (lf 12080472116) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 1925325) (lf 67076786634802)) (node (node (lf 927837190414786694) (lf 16912449643) (lf 927837190414786694) (lf 927837190414786694)) (lf 91882494649641645491191848) (lf 14698602707) (lf 141304224751809)) (node (lf 10671579283) (lf 136352328261800) (lf 106993846205060452603936802) (lf 3326269)) (node (lf 88255274414894044026257412) (lf 106115557171377) (lf 1941613) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 14362001475) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 15906513101) (lf 9224480056518695862450)) (node (lf 7674638256168252850312) (lf 132504104607913) (lf 16577650839) (lf 3252619)) (node (lf 990895282853200012) (lf 68723570860085) (lf 9003074083391570215076) (lf 3342667)) (node (lf 6912548903) (lf 680003) (lf 139104396091565) (lf 16912728188))) (node (node (node (lf 1122313) (lf 16912449603) (lf 1122313) (lf 1122313)) (lf 4228243471) (lf 16040730831) (lf 2056315)) (node (lf 3556941843) (lf 1482805) (lf 68725987057755) (lf 3277083)) (node (lf 6510092321) (lf 12953559221) (lf 9076843046387410583718) (lf 3195235)) (node (lf 26940786647049) (lf 56630687883271) (lf 132507192058031) (lf 15302156388)))) (node (node (node (node (lf 1204359) (lf 11275165736) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 1712265) (lf 9445818464107210014928)) (node (node (lf 13758734477) (lf 131956697071716) (lf 13758734477) (lf 13758734477)) (lf 62125695688721) (lf 16174948557) (lf 9445872513900345131196)) (node (lf 117657878806662) (lf 3422871575) (lf 745559) (lf 3260715)) (node (lf 1466531) (lf 1581121) (lf 136905372803241) (lf 98965710602256))) (node (node (node (lf 11074084997) (lf 138550545711156) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 1794243) (lf 2007251)) (node (node (lf 44533509398537) (lf 138555109113976) (lf 44533509398537) (lf 44533509398537)) (lf 97318524493969) (lf 6241804357) (lf 141303956250817)) (node (lf 14698373275) (lf 8254890043) (lf 59930162520101) (lf 3293509)) (node (lf 99517145063557) (lf 141300197695665) (lf 68727060930637) (lf 12080889908))) (node (node (node (lf 4765048839) (lf 15301640259) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 15906611405) (lf 16980549861)) (node (lf 5570207763) (lf 8855301943827497320616) (lf 2040033) (lf 3350935)) (node (lf 87421577519247) (lf 68723570810925) (lf 56631493189671) (lf 3293521)) (node (lf 6912532487) (lf 1728707) (lf 8855504637150434525356) (lf 12080930868))) (node (node (node (lf 2751537157) (lf 126458199326806) (lf 2751537157) (lf 2751537157)) (lf 12819243183) (lf 1712209) (lf 1007707)) (node (lf 172037) (lf 32988906012692) (lf 68725987057741) (lf 3277089)) (node (lf 12953329823) (lf 16980123837) (lf 136904835916005) (lf 3178861)) (node (lf 26391030841352) (lf 15503843527) (lf 1080995317913796782) (lf 1925155)))) (node (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (lf 368675) (lf 630851) (lf 9445818464106941382832)) (node (node (lf 96216999387271) (lf 15772467302) (lf 96216999387271) (lf 96216999387271)) (lf 35737416605713) (lf 16175079633) (lf 9445872510601273245884)) (node (lf 2214764553) (lf 3355754518) (lf 6510321745) (lf 3211569)) (node (lf 55528357437477) (lf 35738221944865) (lf 893035) (lf 117657408552976))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (lf 1053944579064430754) (lf 5436448837) (lf 2023635)) (node (lf 2951695242168969052168) (lf 132503030849681) (lf 6174687300) (lf 1157563659344281792)) (node (lf 10403094669) (lf 12819341499) (lf 59380406698020) (lf 3227975)) (node (lf 125906229502117) (lf 9445602264933595545776) (lf 68726792429613) (lf 14362591318))) (node (node (node (lf 13355786375) (lf 876611) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 1695823) (lf 16712130775)) (node (lf 3025491222364862709779) (lf 3959857203) (lf 745555) (lf 3293449)) (node (lf 720663361889681550) (lf 11658900736126696718380) (lf 56631426072614) (lf 3277149)) (node (lf 127004935774343) (lf 5167947781) (lf 7584211047) (lf 1597475))) (node (node (node (lf 9731907719) (lf 136353804124246) (lf 9731907719) (lf 9731907719)) (lf 11745419407) (lf 62128917192781) (lf 16846119099)) (node (lf 12147925125) (lf 103916265447589) (lf 15101305051) (lf 3227941)) (node (lf 123708011454623) (lf 16980091053) (lf 16175145191) (lf 3211631)) (node (lf 101716705222823) (lf 15503777927) (lf 62129856946257) (lf 16107462768))))) (node (node (node (node (node (lf 155655) (lf 105564391079976) (lf 155655) (lf 155655)) (lf 101716168319113) (lf 1712327) (lf 62129789829168)) (node (node (lf 11342585993) (lf 15772418144) (lf 11342585993) (lf 11342585993)) (lf 8781505959783715618958) (lf 15101206735) (lf 68727664902204)) (node (lf 188423) (lf 9002857885867424759972) (lf 16980353229) (lf 3211559)) (node (lf 1335331) (lf 532543) (lf 136905372803301) (lf 3252619))) (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (lf 876603) (lf 12175328519692063703106) (lf 811091)) (node (node (lf 96217938911367) (lf 16108052592) (lf 96217938911367) (lf 96217938911367)) (lf 62125695639569) (lf 712787) (lf 8188182590)) (node (lf 2147647496) (lf 136902151184553) (lf 1153045214430625952) (lf 3244349)) (node (lf 55528894275589) (lf 106115691421873) (lf 1958123) (lf 15771762704))) (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 7315628109) (lf 1859795)) (node (lf 7674566190327676371080) (lf 132504104607917) (lf 5839052823) (lf 3187075)) (node (lf 846764701211852940) (lf 1548349) (lf 9003074085041039229092) (lf 3244363)) (node (lf 3154452519) (lf 1597507) (lf 132507057823949) (lf 1925278))) (node (node (node (lf 13355901063) (lf 16107724912) (lf 13355901063) (lf 13355901063)) (lf 4228243495) (lf 7449731143) (lf 17249018041)) (node (lf 14161240211) (lf 12148170899) (lf 1126020867820241050) (lf 3244303)) (node (lf 1318945) (lf 139100906021045) (lf 9076870068535266394310) (lf 3293535)) (node (lf 26940786663461) (lf 15369543813) (lf 7449927727) (lf 15033172003)))) (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 1908933) (lf 141303419363505)) (node (node (lf 13758505101) (lf 126459138850916) (lf 13758505101) (lf 13758505101)) (lf 62125695688745) (lf 123709085573265) (lf 139105067180253)) (node (lf 5838659591) (lf 9002857885867424645268) (lf 6510272591) (lf 3162411)) (node (lf 811043) (lf 106115691405471) (lf 136904835899561) (lf 9663963152))) (node (node (node (lf 4630683653) (lf 15772057652) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 1695939) (lf 2023669)) (node (node (lf 1187857) (lf 16913358972) (lf 1187857) (lf 1187857)) (lf 91882494582086001678942224) (lf 14430134419) (lf 141304224686305)) (node (lf 12550660251) (lf 1531963) (lf 15504023779) (lf 3350935)) (node (lf 99517413531813) (lf 141300197728441) (lf 68727060930661) (lf 1294371))) (node (node (node (lf 2617368583) (lf 14362894422) (lf 2617368583) (lf 2617368583)) (lf 12685025453) (lf 14832738501) (lf 16980582645)) (node (lf 7674638256168252833928) (lf 132503030800529) (lf 1108003719927611542) (lf 3260675)) (node (lf 990895282450497676) (lf 35738221977645) (lf 9003074085041038983332) (lf 3178833)) (node (lf 56627600613383) (lf 811075) (lf 139104127590605) (lf 11274616867))) (node (node (node (lf 1140924423) (lf 16913031292) (lf 1140924423) (lf 1140924423)) (lf 7449600047) (lf 16040714439) (lf 1024123)) (node (lf 172051) (lf 33538661834789) (lf 8389369947) (lf 3326235)) (node (lf 53330676293649) (lf 139101174472885) (lf 9076870068535266164902) (lf 3228003)) (node (lf 216195324652584968) (lf 12027664488512300269574) (lf 132507191861423) (lf 15435874339)))) (node (node (node (node (lf 1335431) (lf 15771959336) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 1908873) (lf 9445818464107210014896)) (node (node (lf 918828891648401540) (lf 136354743648356) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416605737) (lf 14027432081) (lf 9445872513900345000124)) (node (lf 2214780949) (lf 4228177943) (lf 712783) (lf 3309867)) (node (lf 1859747) (lf 35738356260913) (lf 16175145129) (lf 105562780467216))) (node (node (node (lf 13221568645) (lf 12885450816) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 1925339) (lf 2007219)) (node (lf 1771031555610981269512) (lf 132503030849705) (lf 6241804309) (lf 141303956119745)) (node (lf 102815008776339) (lf 4228341787) (lf 55531981545509) (lf 3342661)) (node (lf 125906229469349) (lf 141300197695649) (lf 68727060930605) (lf 12886196288))) (node (node (node (lf 9597689991) (lf 15302418532) (lf 9597689991) (lf 9597689991)) (lf 15906218149) (lf 14832738445) (lf 16980549813)) (node (lf 1812127763) (lf 8855234388183685070992) (lf 16644833494) (lf 3178761)) (node (lf 105014032031887) (lf 11658630518499585720364) (lf 61029808136231) (lf 3342673)) (node (lf 88859811084653856798556166) (lf 1859779) (lf 9298240007368015970476) (lf 12885426211))) (node (node (node (lf 2751602697) (lf 14362173526) (lf 2751602697) (lf 2751602697)) (lf 11879702671) (lf 62128917192783) (lf 1007675)) (node (lf 434197) (lf 29140413874196) (lf 8389369933) (lf 3293473)) (node (lf 15100813471) (lf 12685058221) (lf 15638257893) (lf 3244397)) (node (lf 26391030824968) (lf 13893165191) (lf 1080995317913600174) (lf 1335403)))) (node (node (node (node (lf 873787397950718084) (lf 105565196386356) (lf 873787397950718084) (lf 873787397950718084)) (lf 876589) (lf 745549) (lf 9445818463007429755056)) (node (node (lf 113809185431687) (lf 131956831289446) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446957) (lf 15101206673) (lf 1007727)) (node (lf 17593662603272) (lf 4161060886) (lf 6510321697) (lf 3309873)) (node (lf 29139809902597) (lf 35738289143856) (lf 909419) (lf 123154966773776))) (node (node (node (lf 11074183301) (lf 125357211287616) (lf 11074183301) (lf 11074183301)) (lf 1417261) (lf 6241787981) (lf 2023603)) (node (lf 2951695242168969035784) (lf 106114751766697) (lf 6174687252) (lf 1157563659344150720)) (node (lf 14832328853) (lf 12819325083) (lf 55531914428452) (lf 3293511)) (node (lf 125906229436549) (lf 9445602264933595545760) (lf 110016382146554406048989228) (lf 15033679968))) (node (node (node (lf 10134610055) (lf 1925187) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 5436465223) (lf 16577781975)) (node (lf 10134659219) (lf 3557187603) (lf 1007707) (lf 3326217)) (node (lf 855771900802187414) (lf 106115557187765) (lf 60480052314150) (lf 3293533)) (node (lf 127005338427527) (lf 6778560517) (lf 62129856897071) (lf 1335363))) (node (node (node (lf 11342520455) (lf 138552827412566) (lf 11342520455) (lf 11342520455)) (lf 16040452263) (lf 53331750395921) (lf 1135045110511911098)) (node (lf 98966046916740) (lf 101716973625493) (lf 16980353243) (lf 3260709)) (node (lf 12953329809) (lf 1564735) (lf 132506789404841) (lf 3244399)) (node (lf 128104984289447) (lf 127008023109831) (lf 62129856946225) (lf 16644333688))))) (node (node (node (node (node (lf 286727) (lf 11274838056) (lf 286727) (lf 286727)) (lf 101716705222793) (lf 1908935) (lf 62129789599792)) (node (node (lf 1207006484530044932) (lf 131956428636256) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1450033) (lf 16174948559) (lf 68727664771132)) (node (lf 5838659591) (lf 9002857885867424759956) (lf 1135030266232520908) (lf 3227943)) (node (lf 303139) (lf 4362592303) (lf 16175145189) (lf 3187075))) (node (node (node (lf 1409392645) (lf 125356405981236) (lf 1409392645) (lf 1409392645)) (lf 10994736881380318609442) (lf 1695949) (lf 811059)) (node (node (lf 113810124955783) (lf 16643981419) (lf 113810124955783) (lf 113810124955783)) (lf 62126769446929) (lf 745555) (lf 141304224751857)) (node (lf 155037179535378) (lf 136352328261812) (lf 1859683) (lf 3277117)) (node (lf 88253503491431971867082756) (lf 106115691389105) (lf 1925347) (lf 131951059927056))) (node (node (node (lf 1543577607) (lf 136352327729216) (lf 1543577607) (lf 1543577607)) (lf 7315234853) (lf 6241755149) (lf 1859763)) (node (lf 7674638247921714299016) (lf 132503030833297) (lf 47834259308566) (lf 3195139)) (node (lf 990879889287708812) (lf 35738222026805) (lf 8707908163813707907236) (lf 3260747)) (node (lf 56628003282983) (lf 565315) (lf 132507057823917) (lf 16107421808))) (node (node (node (lf 13356032135) (lf 16643981379) (lf 13356032135) (lf 13356032135)) (lf 3154436111) (lf 909391) (lf 16712016057)) (node (lf 7748434236364146507923) (lf 12550824083) (lf 1810525) (lf 3326223)) (node (lf 4362346513) (lf 16980091067) (lf 9076870068535266394278) (lf 3318163)) (node (lf 22542605918217) (lf 1026932878448541828) (lf 110620845065368920025317422) (lf 15033720928)))) (node (node (node (node (lf 1335429) (lf 125355600674856) (lf 1335429) (lf 1335429)) (lf 8560118009301034123428) (lf 1613961) (lf 141303419347121)) (node (node (lf 11610988677) (lf 15301697636) (lf 11610988677) (lf 11610988677)) (lf 35737416622097) (lf 132505178595473) (lf 139104127525053)) (node (lf 118208171532435) (lf 4228276263) (lf 794711) (lf 3195179)) (node (lf 1351843) (lf 106115691307167) (lf 15638241449) (lf 10939924496))) (node (node (node (lf 4630814725) (lf 131953475846196) (lf 4630814725) (lf 4630814725)) (lf 1925293) (lf 1794255) (lf 2056437)) (node (node (lf 26940249612297) (lf 136355548954736) (lf 26940249612297) (lf 26940249612297)) (lf 91882494649641645491191824) (lf 14698569875) (lf 141304224686273)) (node (lf 14698143899) (lf 4228358203) (lf 1876069) (lf 3178821)) (node (lf 95119098552453) (lf 141300197728433) (lf 62129722662989) (lf 1335454))) (node (node (node (lf 2617434119) (lf 15033172035) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 15906480325) (lf 16712114405)) (node (lf 1204243) (lf 132504104607889) (lf 1843415) (lf 3293443)) (node (lf 990895282853150860) (lf 68723839311925) (lf 1892455) (lf 3211601)) (node (lf 3154436103) (lf 1614019) (lf 139104127590573) (lf 11275624488))) (node (node (node (lf 2751537159) (lf 123159664394326) (lf 2751537159) (lf 2751537159)) (lf 4058562945784431820814) (lf 16040714383) (lf 8389615707)) (node (lf 3556941843) (lf 33538661720085) (lf 6510321741) (lf 3178785)) (node (lf 1297089473536073744) (lf 12953559213) (lf 9076870067985174806694) (lf 3309923)) (node (lf 26391030841380) (lf 12027736546106338197510) (lf 131407143362735) (lf 15436374118)))) (node (node (node (node (lf 1597575) (lf 131952670539816) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 1044949476048404616) (lf 8892402629997261095088)) (node (node (lf 1216014783430647814) (lf 138553766936676) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 26941055115281) (lf 132506252353741) (lf 9445872513899808129212)) (node (lf 1543675913) (lf 4161159206) (lf 1576312652178309198) (lf 3326251)) (node (lf 1351717) (lf 35738356260897) (lf 16712016041) (lf 9664225296))) (node (node (node (lf 10000375941) (lf 13087801408) (lf 10000375941) (lf 10000375941)) (lf 1532067) (lf 1053962173398220994) (lf 2056439)) (node (lf 2951623176328392572936) (lf 106114751783057) (lf 5570600981) (lf 141303419248833)) (node (lf 981886983952621714) (lf 8254906427) (lf 59930162274341) (lf 3162439)) (node (lf 125905424130181) (lf 141300197630113) (lf 62129722466349) (lf 1294403))) (node (node (node (lf 10134560903) (lf 15435874371) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 15906480269) (lf 16443547829)) (node (lf 3422740499) (lf 1466419) (lf 1794139) (lf 3211529)) (node (lf 105014031999119) (lf 11658900736126696767532) (lf 60480052543558) (lf 3178845)) (node (lf 96218610196615) (lf 1613893) (lf 9298226494919463764140) (lf 12886237248))) (node (node (node (lf 9740061023700435124228) (lf 15772336214) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040468655) (lf 53331750412305) (lf 16980599003)) (node (lf 3556941829) (lf 32988905898004) (lf 12839492374438441861196) (lf 3326241)) (node (lf 106113677910161) (lf 139100905971885) (lf 128108608659625) (lf 3309933)) (node (lf 97318121824421) (lf 15503909063) (lf 1076488969238724782) (lf 1925283)))) (node (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (lf 385059) (lf 647235) (lf 1007715)) (node (node (lf 96217938927759) (lf 136354877866086) (lf 96217938927759) (lf 96217938927759)) (lf 62125695672337) (lf 16174948497) (lf 8255299647)) (node (lf 2147663892) (lf 106115288703145) (lf 6510223393) (lf 3326257)) (node (lf 55528894308389) (lf 35738289143840) (lf 876643) (lf 125353990062096))) (node (node (node (lf 13221666949) (lf 126456722931776) (lf 13221666949) (lf 13221666949)) (lf 3288703013) (lf 7315529805) (lf 2056419)) (node (lf 97316511015053) (lf 97318390276241) (lf 5503483924) (lf 1157563658807279808)) (node (lf 14832328845) (lf 12550824091) (lf 486444291670442020) (lf 3342663)) (node (lf 6641602578041397330052) (lf 9445602264933595480224) (lf 110016824881924623630434348) (lf 15302115428))) (node (node (node (lf 11208351879) (lf 1597547) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 663631) (lf 2039929)) (node (lf 10403094675) (lf 483379) (lf 745499) (lf 3178765)) (node (lf 855771900802187406) (lf 12953559227) (lf 128108608413863) (lf 3342685)) (node (lf 783718705347707014) (lf 11953940561512599404548) (lf 7584211023) (lf 1597603))) (node (node (node (lf 92918464454789) (lf 125359358771296) (lf 92918464454789) (lf 92918464454789)) (lf 12819226767) (lf 62128917192721) (lf 2072701)) (node (lf 1237015) (lf 134702859460773) (lf 139103322218701) (lf 3309861)) (node (lf 15100813457) (lf 4362592315) (lf 16712016103) (lf 3285391)) (node (lf 101716168335497) (lf 118211393151111) (lf 62129856716849) (lf 16912449571))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087604776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521225897) (lf 1630345) (lf 62129655382064)) (node (node (lf 9731940485) (lf 136354475212896) (lf 9731940485) (lf 9731940485)) (lf 35737416622121) (lf 14027448465) (lf 563017030879117372)) (node (lf 712727) (lf 9002839869819446395028) (lf 6510305367) (lf 3309863)) (node (lf 319523) (lf 516155) (lf 132506789388457) (lf 3219847))) (node (node (node (lf 2483134469) (lf 126455917625396) (lf 2483134469) (lf 2483134469)) (lf 1433773) (lf 1679555) (lf 679987)) (node (node (lf 113811198828687) (lf 16644923512) (lf 113811198828687) (lf 113811198828687)) (lf 91880723694654925561987088) (lf 679955) (lf 141304224751841)) (node (lf 155037179789339) (lf 136351858458792) (lf 6913040483) (lf 3309885)) (node (lf 88255274378863047984037892) (lf 141300197744817) (lf 2056427) (lf 136349106503696))) (node (node (node (lf 2617319431) (lf 138551351017536) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 14832771277) (lf 1728691)) (node (lf 7674638256168252850316) (lf 106114751733905) (lf 14430134423) (lf 3227907)) (node (lf 990895282853200020) (lf 68723839311931) (lf 9003056068993060733092) (lf 3293515)) (node (lf 2751782919) (lf 581699) (lf 139104396091597) (lf 16644292728))) (node (node (node (lf 7305658333200028598407) (lf 16644595832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449468967) (lf 647183) (lf 9445854497302812360888)) (node (lf 1220629) (lf 837768498751226002) (lf 6510321755) (lf 3244315)) (node (lf 6509830161) (lf 106115557138605) (lf 8781695141208057757862) (lf 3342687)) (node (lf 26940786663433) (lf 1630279) (lf 132507192058063) (lf 15301640227)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 1908945) (lf 141303419314353)) (node (node (lf 13758472325) (lf 15772450916) (lf 13758472325) (lf 13758472325)) (lf 62126769446959) (lf 15101206733) (lf 9445872513900345131228)) (node (lf 118208171532423) (lf 4228276247) (lf 794703) (lf 3244331)) (node (lf 1368227) (lf 105565935583406) (lf 16712081641) (lf 92368640737296))) (node (node (node (lf 10000343173) (lf 136351522422836) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 1925327) (lf 2007267)) (node (node (lf 44532435656713) (lf 138554572243056) (lf 44532435656713) (lf 44532435656713)) (lf 106114751783081) (lf 981902380672499858) (lf 141304224555201)) (node (lf 14698111123) (lf 4094124083) (lf 59930162520133) (lf 3227973)) (node (lf 125905692598437) (lf 106115288670369) (lf 62129722662957) (lf 11275583528))) (node (node (node (lf 4764917767) (lf 15033983072) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 13758931085) (lf 16712114357)) (node (lf 1543675923) (lf 7084346957107568115856) (lf 2040023) (lf 3326211)) (node (lf 88521357582479) (lf 68723839311917) (lf 61029808365607) (lf 3244369)) (node (lf 6912598055) (lf 1630403) (lf 139104127393965) (lf 12080021539))) (node (node (node (lf 1140924421) (lf 125358687682646) (lf 1140924421) (lf 1140924421)) (lf 11879702695) (lf 1071971074416623758) (lf 8389615675)) (node (lf 3556941829) (lf 32988906012708) (lf 8389402717) (lf 3211553)) (node (lf 10805829777) (lf 139101174472877) (lf 132506789404901) (lf 3342691)) (node (lf 22542538801160) (lf 14430101703) (lf 1080995317913796814) (lf 876579)))) (node (node (node (node (lf 1335443) (lf 136350717116456) (lf 1335443) (lf 1335443)) (lf 385069) (lf 647245) (lf 9445818464107209818288)) (node (node (lf 87420906365063) (lf 15435915366) (lf 87420906365063) (lf 87420906365063)) (lf 62125695672361) (lf 132505178579089) (lf 9335178535360133824700)) (node (lf 2214780937) (lf 4161159190) (lf 1843297) (lf 3178801)) (node (lf 29140078370853) (lf 35738356162593) (lf 1925227) (lf 13087408144))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (lf 1925307) (lf 1679437) (lf 2023651)) (node (lf 2951695233922430500872) (lf 132504104607919) (lf 6241689621) (lf 1157563659344281824)) (node (lf 10805797013) (lf 4501284810151336230938) (lf 59380406698052) (lf 3211591)) (node (lf 99517413499013) (lf 7121298999747529801888) (lf 68726792429645) (lf 1597598))) (node (node (node (lf 11208302727) (lf 15436636262) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 8707854109071898083468) (lf 16712130791)) (node (lf 5570224147) (lf 434227) (lf 761947) (lf 3227913)) (node (lf 7010483411371519295630) (lf 11658900734477227950124) (lf 60480052543526) (lf 3244381)) (node (lf 127005338443943) (lf 6778626117) (lf 1957999) (lf 548899))) (node (node (node (lf 92918464454791) (lf 131955757547606) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 62127843434513) (lf 16980598971)) (node (lf 12147925139) (lf 99517816152213) (lf 139103322218715) (lf 3178789)) (node (lf 123705863954577) (lf 16980091061) (lf 136905372803303) (lf 3342701)) (node (lf 101716168335525) (lf 14430036103) (lf 1974385) (lf 16107044899)))) (node (node (node (node (lf 1409359877) (lf 13087703092) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 745539) (lf 1007699)) (node (node (lf 113810124972175) (lf 138553901154406) (lf 113810124972175) (lf 113810124972175)) (lf 35737416572945) (lf 132506252353681) (lf 1007679)) (node (lf 1476558856) (lf 136902151184565) (lf 53332555735073) (lf 3178813)) (node (lf 55528088969221) (lf 35738289045536) (lf 1007723) (lf 126453501706256))) (node (node (node (lf 13221798021) (lf 12885778496) (lf 13221798021) (lf 13221798021)) (lf 4094042157) (lf 6241755205) (lf 2056403)) (node (lf 114910844559503) (lf 132503030833321) (lf 6174572564) (lf 1157561459784024256)) (node (lf 14832378005) (lf 16845856923) (lf 59380406452260) (lf 3162443)) (node (lf 8412490009117514285188) (lf 9445602264933327044768) (lf 110016824868412175078228012) (lf 15436333158))) (node (node (node (lf 13355835527) (lf 1925315) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 7449747535) (lf 17249018103)) (node (lf 10403111059) (lf 417811) (lf 14698569883) (lf 3244301)) (node (lf 855771900802154638) (lf 139101174472891) (lf 127008828350631) (lf 3211615)) (node (lf 1035923583015338118) (lf 15369609413) (lf 7584210991) (lf 14362001443))) (node (node (node (lf 9731907717) (lf 126458870415456) (lf 9731907717) (lf 9731907717)) (lf 16040583343) (lf 12396644407632502292496) (lf 68726792364093)) (node (lf 188435) (lf 134702322458773) (lf 15101305037) (lf 3326245)) (node (lf 15101075617) (lf 4362592315) (lf 136904835915945) (lf 3309935)) (node (lf 101716705222821) (lf 127008023044231) (lf 62129722499121) (lf 16912769148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc2a459c0f30239 0xdcc180c3010c66 0xc0245ac0f9036e 0x12e245bc0f90362) (w 0x11ba45cc6810c3e 0x9d409a815f00c6 0x24a45dc23104e2 0x18b434a48bd889e)) (q (w 0x3cc17846958d32 0x1a45fc2d70d33 0x152a460c06d00e2 0xc522a2c5450c5e) (w 0x69c11283890386 0x1b0c36486f70e1e 0x152e00386c10d8e 0x1592461c2810151))) (q (q (w 0x472462c63b0c8a 0x176435148c7820e 0x232e31083169193 0x12ea466c2d7062d) (w 0x80c18248cf8946 0x3dc0a148d18612 0x194c45848d38252 0x1a9c41c48d58c9e)) (q (w 0x1acc42348d78d52 0x1a3a46cc8d71112 0xe3411c48db8c6a 0x149c2aa48dd8716) (w 0x1f1c0bc884491bf 0x1e1c3a048e1910e 0xaec0d5820a91c7 0x239e1fb806691cb)))) (q (q (q (w 0x1502474c5c10a81 0xfd42b448eb8b1a 0x23be25184bc91db 0x8e2478c66b0d45) (w 0x6340d581b3111e 0x23d631d830491e7 0xbca47bc2bb0471 0x99418a48f985ae)) (q (w 0xe0c1cf426584d2 0x23ee16483c084d3 0x1a5a47ec4550d2d 0x1a5247fc4e50b52) (w 0x190434849018b82 0x70418a49038c66 0x241e2ec8604920b 0x108c38987650e8d))) (q (q (w 0x192c4174909844a 0xb8c182490b8ca6 0x243e1fb801a921b 0x1a4a488c1ab0601) (w 0x2456329891386d6 0x1c5611286d10e29 0x245e1bb86530d25 0xaec48cc6770471)) (q (w 0x92411c491b855e 0x1fec433801a923b 0x247e318869290cf 0x140c490c5c70d29) (w 0x249619086669247 0x852487c3cf121d 0x63c10849278592 0x16a434a4929831a))))) (q (q (q (q (w 0x24b606e81569257 0x892497c6270979 0x76410947138e26 0x140448b49318b02) (w 0x12b409784e29267 0xaec0d58214825f 0x172415f861a895b 0x1eb43db801a926b)) (q (w 0x164c16482128f6f 0x24e61c1831a926f 0xbc249dc3830739 0xa841cf493d85ae) (w 0x21dc4a0c383127f 0x251633586849287 0xc524a3c66b0d05 0x9bc1db49498706))) (q (q (w 0x11342e9494b84ee 0x19e633c8648929b 0x1de24a7c62705e1 0x1b1a4a8c42311c6) (w 0x1c38789538f06 0x151c12985d292ab 0xdd411c49578a82 0x254c3a1436386c6)) (q (w 0x1a0a4a9c423000e 0xb5c17749598b52 0x25763c1874292b7 0x257e09684fb09c5) (w 0xc524b0c5cb0a81 0xb5c18a49638c4a 0xd941bc823892cb 0x25a60ce853a92cf)))) (q (q (q (w 0x57c0ac833b071d 0x1b3e36886ce8677 0x151c126860d1299 0xc840d98543042a) (w 0x1b4631383148c1b 0x253625c86230a6d 0x24324b5c0df0221 0x22dc00d890d81ee)) (q (w 0x25be335868092db 0x14fa4b8c38312c9 0x9343084973833a 0x25d630885d50c32) (w 0x25de13781f903b9 0x18424bcc5b30d05 0x7044b8497b8806 0xefc1b688dc92fb))) (q (q (w 0xeea4bfc1710782 0xaec11c88dd06ba 0x7724c0c17112fe 0x9a24c1c18f04de) (w 0x25ec416498582d2 0x13bc34085a90b56 0x184c416497b8cd6 0x25ea4c3c5a90b56)) (q (w 0x25ee32785610aba 0xc840fc898712dd 0x157432b897b0cce 0x1a024bdc4ef0ac2) (w 0x26262a189878b52 0x19ac326866703ee 0x157c2ae8657104a 0x24924bdc97b09de)))))) (q (q (q (q (q (w 0x184c42149258c9e 0x20ec34085a90b56 0x70433589711312 0x1574277855f0ac2) (w 0x7dc191892512f6 0x157432b866703f2 0xb5c29a82f29317 0x263627780f3097e)) (q (w 0x1ef444783231301 0x1b1c00349819076 0x26344c0498f8d92 0x1a044b881d7031e) (w 0x193433584ef0382 0x195c492897b1316 0x19344c4497b8aba 0x262e32685409303))) (q (q (w 0x26362d485ab10de 0x6540ce898110dd 0x15741fa82d705e6 0x13bc33588cf0abe) (w 0x264631384ba9303 0x9bc1de499385e6 0x3cc4c0499584ee 0x26041fa88089303)) (q (w 0x25ec27780f3119e 0x186422485d49303 0x4ac0ad49978c26 0x266e28688209333) (w 0x21da4cec64f07ea 0x1004286898d931a 0x9bc4cb855f07ea 0x25ec0ee82270466)))) (q (q (q (w 0x158433e8065031e 0x24fc404497b8aba 0x24fe0b4850d0706 0x1a024cbc50d106d) (w 0x25ee277866b12f6 0x1ee24cfc0730241 0x261c2a049a18a1a 0x25ec33584ef0802)) (q (w 0x157c2ae8981133a 0x19e6254867892f7 0x1a024c0c34d0d09 0x39c25f499d8882) (w 0x22dc171801a9347 0x75c11c49a5860a 0x26a60958148934f 0x8924d5c0f311f1))) (q (q (w 0x1884178495592aa 0x26041a680f3135b 0x26be40188011303 0x1a024d8c70f0449) (w 0x108a4d9c4bb0c3e 0xd6c11c47438e86 0xdcc1b08238936b 0x269619089a5136f)) (q (w 0x26e625c861f0d09 0x245c4ddc6410611 0x26fe07982f2937b 0x192c35483230ccd) (w 0xb9e07082e69383 0xc224e1c08904b1 0x1b1c46049c585aa 0x17342a149c78d92))))) (q (q (q (q (w 0x1b0c36080069393 0x1b0e190896c8d83 0x21ea4b6c1070989 0x233a4e5c3f50a1a) (w 0x273e27789cd81e6 0x19ac4e8c5ab0d01 0x20dc358887713a7 0x13bc410886f1302)) (q (w 0x25b24eac64d0c9e 0xf9c4ea89d78946 0x6140c489be93ab 0x10044c6868093b3) (w 0x20dc4c6c6b10cd6 0x13bc2af855d1302 0x276e1fa897b0a1a 0x26424eec949106d))) (q (q (w 0x1e624c8c9dd09de 0x26344c849dd80e6 0x13bc2af855d0382 0xfd44e5897b0a1a) (w 0x63c4d281dc8abf 0x264614f8268931b 0x5c43dc49a582ce 0x269441b894b13bf)) (q (w 0x6c01b80c50f32 0x63c182830105c6 0x24ea062c26f04f2 0xda441b89e182d2) (w 0x100c20380c50686 0x12e2062c065079e 0x40c09049e387aa 0x1b1c460800713cb)))) (q (q (q (w 0xd1c112870f0d92 0x21242778945069e 0x20dc0b488730fbe 0x75c40480c5063e) (w 0x3ac078898d04b6 0x276c410855f01ce 0xf3c4ea850d10ea 0x272c4bd83f500ca)) (q (w 0x157e0ba83b6818b 0x31435483f5132d 0xddc361893e8d8f 0x25f44cd850d10ee) (w 0x63c1e786a50d8e 0xfd4062864b00ca 0x1b1e492893e8d87 0x41c36389711041))) (q (q (w 0x157432b86c30382 0x63c4bb46c787ea 0x186408388768d93 0x158403286c70d92) (w 0x192c36184030cce 0xfd42ae8657018a 0x1b1e0e089388ac3 0x5c44ca45618ac2)) (q (w 0x77428687b906e2 0x15844cb818f1382 0x195c1fa80c50d86 0xc62062c55d00ca) (w 0x189c18c455d85ae 0x3bc0914561898a 0x1c3e04480c68d87 0x57a460c50d1011))))))) (q (q (q (q (q (q (w 0x1a1a49fc15d12d6 0x25ae2d486878cd6 0x18624bbc2d5060d 0x4b40a3497b8d4a) (w 0x263606e815892fb 0xcfe19f833d0c91 0x265e2d983510d05 0x238e21188e30ebd)) (q (w 0xe824e0c2790151 0xd9c4da49cb853e 0xd741b68238936b 0x151c226854293ab) (w 0x276e3128538889b 0xad44da49e785e6 0xc0a4f4c3bf0776 0x93434886410492))) (q (q (w 0x27b604e80c893d7 0x195c2b8852b0ad1 0x27c630e868093df 0x22ac4da49f38a6e) (w 0x6fc18149f586d6 0xf024fbc22b05c2 0x65418049f982fe 0x11ae23585f293f7)) (q (w 0x27f62f085e31211 0x15524ffc5d90aad 0x17643014a018bb2 0x281630e85549407) (w 0x2372503c58f1145 0x28261dd83c10586 0xefa505c5ab0d05 0xd9c4da88dd04de)))) (q (q (q (w 0xf0416088dc941b 0x2741414a0f8776 0x26d450688dd056a 0xc12506ca0f06ce) (w 0x14043494a118c82 0x285609583409427 0x285e01780310601 0x51a4fdc0e713f5)) (q (w 0x17043484a198256 0x287635789329437 0x15a248ec2711239 0xb8448e405980b2) (w 0xc2e1e083050616 0x151a48ec0a302bd 0x191418140338066 0x28862a18a1f8c5e))) (q (q (w 0x288e3178645060d 0x322367c6cf000d 0x149c2ab4a25812e 0x28a62938558944f) (w 0x11ba515c24905a1 0x1740604a2d813e 0x23741df4a2f80ae 0xd7c11c4a3182f2)) (q (w 0x14ac2b14a3386de 0xf6c1eb8952946b 0x108c4ae872e946f 0x16ac2d8895d87ba) (w 0xd9c16183c09473 0x19042d0869086cf 0xdac1dd83050616 0xdc12881be8617))))) (q (q (q (q (w 0x230e23688c29477 0x270201cc0391179 0x63451d48bd80ba 0x19ee2d3867a9383) (w 0x17ba2fac5a30be9 0x168c2f845ef8b46 0x12be1e884ae8be3 0x7721f2c3cd07c9)) (q (w 0x63c0ef41dd831e 0x17ce2d185f283bf 0x174a2e8c5a10ba1 0x16842ea45d38b42) (w 0x6fe0c681be8bab 0xb9a0dec18d0379 0x168c23542e7867a 0x11ae2cc85be867b))) (q (q (w 0x16ea2dec5990b79 0x61c0e945bb8b32 0xf761e283dc83a7 0xfb21f5c3c707d5) (w 0x6140d243ed878e 0x16fe2cd85e4834b 0x69a294c59d0a51 0x6140d441a7830a)) (q (w 0x179603d89308353 0x2722256c31d0959 0xdd44f549318ca2 0x27ae11a89f69393) (w 0x28e24fbc175141d 0x166c4fe4a0f8b32 0x28360ba8a0c93fb 0x1832139c2731175)))) (q (q (q (w 0x6142a5460d8c9e 0x1b3636680068a97 0x1a362c6c5000d 0x1c2c11240078d96) (w 0x1c2e38682248d97 0x108a112c7110449 0x1d04211470d8e7e 0x1cfe3a284228e23)) (q (w 0x108a3a0c7470845 0x1dac29444238e92 0x1d1e3b785288e8b 0x14a23a4c7690a51) (w 0x1e1438045298eda 0x1cd63c287348e03 0x1c32365c7850d95 0x1e1c390470d8f0a))) (q (q (w 0x1b163c386c48e43 0x1c42385c7870e15 0x1e1c3a447118f0e 0x1b5e3c186d68e93) (w 0x1c1237cc7830df1 0x1e0c39747058f06 0x1ce63c187388e5f 0x1bea3a2c7830e89)) (q (w 0x1df400346fb8efa 0x8963be8224800f 0x1b6239fc77d0e7d 0x1d9437946d98eca) (w 0x1cc63b287308de7 0x1d4239dc7650e75 0x1d943ad47518eca 0x1d8e3b287628eb7)))))) (q (q (q (q (q (w 0x1d02366c7650d99 0x1cac37247418eca 0x1bfe39586fe8dcb 0x1c22375c72b0dd5) (w 0x1cac36d47098e56 0x1ca639587288db7 0x1c7237ac72b0de9 0x217c00d471d8e56)) (q (w 0x10ae215801a8e57 0x6a1e8c3d10035 0x1f6400d43cd879a 0x1da642e801a8ecb) (w 0x6a1e1c3c30035 0xf4c00d43cf879e 0x109e213801a87a7 0x6a218c4310035))) (q (q (w 0x214c00d476b900e 0x1dbe41a801a8edb 0x6a3bec86b0035 0x212c00d478390c6) (w 0x1e1e42b801a8f0b 0x6a3ecc84f0035 0x1e5c00d4807903e 0x6600c84348037)) (q (w 0x10d23cbc7dd0869 0x5421a400f801e 0x10d63fa8796802b 0xb9a395c7f50e55) (w 0x60c3b242e78322 0x1da63f987688ecb 0xf4a1e1c7db0785 0x62c3a343d38326)))) (q (q (q (w 0x14a60c585288e8f 0x1d123a4c18b0e91 0x1f343b547458316 0x1db63f4876c8ed7) (w 0x1df23b7c7d50edd 0x1fe43c1477d8ffe 0x1e163f087848f07 0x1f623c3c7ed0f0d)) (q (w 0x1f4440347978fca 0x6e3c6801a8fb3 0x283a3eec6531391 0x441394807878a) (w 0x18362c5860c84e7 0x152240fc19d13cd 0x212e34488358b52 0x213e16d82d912a9))) (q (q (w 0x3c00a801910cd 0xb8c1834853914e 0x110448448578366 0x14e429d85990482) (w 0x20b42ec882690bb 0x218e152839e90bf 0x21ae151807303e5 0x1a8a45dc19d05dd)) (q (w 0x18f4334856d0bae 0x279e16a83169393 0xb84507c03b0605 0x9c411c89eb93d6) (w 0xc2c1e083bb0fba 0x28e64e0814c8617 0x27c429c4a3b8602 0x129c252895293e3))))) (q (q (q (q (w 0x276e4ed8316947b 0x14ea51fc4790a41 0x39c3118301032a 0x1742520c4bf0972) (w 0x1a4c181845104a6 0x290e31a863b0d22 0x2462497c92f05e1 0x246634a8693049a)) (q (w 0xc2a4d6c9ad0d09 0x6fa185c36b0ca6 0xc0c182803b04a6 0x291634a86930c82) (w 0x27ae17089eb0609 0x291e16082b50471 0x27040f980690195 0x263a524c1e1032a))) (q (q (w 0x7242ab4a4b81fe 0x293e29385d9149b 0x294623984790845 0x181c28785ad0845) (w 0x3fc367850914a2 0x48c08e807100da 0x14c434e862894a7 0x34428e86070c0a)) (q (w 0xc5c1c387130d9a 0x71c0e1830905aa 0x7c40ca8199033e 0x39c08c811303e6) (w 0x7c4189811e8a63 0x34e06981248d3b 0xc242e886410d2d 0x5344e080890116)))) (q (q (q (w 0x16b43004a558ca6 0x1424350874114af 0xe1c389851d0a1e 0x78c287885c94b3) (w 0xc5c18d862505ba 0xa2c0898a590a12 0x79c18d485d852e 0x14245284a5b823e)) (q (w 0x297e0e48a2694bb 0x23fe29088ff0c0d 0x2852530c44b07c9 0x299633b8a6385c2) (w 0x7c2533c3bd148e 0x1cc534c1210626 0x29b607f895294d7 0x1812537c2dd12a9))) (q (q (w 0x1c7c1ab4a718d42 0x28f425d4a738d96 0x29c428f847308f2 0x14c434e807100da) (w 0x29d628e8a708a63 0x29de2cc859b0c05 0x29e60c3818503d9 0x12e407384e514a9)) (q (w 0xf241e28795097a 0x71c075895494f7 0x7c434e8199033e 0x12a44af469d83e6) (w 0x434072495f8cea 0x4a41718a7d8956 0x291c3d34a7f81ee 0x1d0a453c7fb114e)))))))) (q (q (q (q (q (q (q (w 0x1b44c78a818a12 0x294c34e80f101d6 0x29dc53c83870712 0x294e538847908e6) (w 0x2a0e0438a7f0ed9 0x2a161d889eb148d 0x2a1e3de81750f39 0xc5a3cac1750f29)) (q (w 0x2a2e25d8a898226 0x39c08989e70611 0x67c2d68952951b 0x1d043ba846a92a7) (w 0x2a4622084be951f 0x3fc4a98a8f09da 0x9140e38a8d023e 0x19f40f981f1032a))) (q (q (w 0x12ea4a9ca790ca6 0x46418b86270a36 0x18142ee8953022e 0x142453b851d0c0e) (w 0x58c2fb81e114f6 0x129425d495382ce 0x3ac08186ce9527 0x2a56091812101e2)) (q (w 0x2a5e07f80eb0239 0x2a66038806d0d9d 0x108a54aca97152a 0x14842768a9b8a1e) (w 0x2a7e54a8a9d94a2 0x39c550c9bb0d2d 0x12f40ca85a909ca 0x214429d85370972)))) (q (q (q (w 0x2a7c1e483c50796 0x194c53c850914ee 0xb7407f83169547 0x71c0e187150d9e) (w 0x7cc0f8819f0332 0x2a9e16f8316954b 0x2a645524aa981fe 0x254c5514a999552)) (q (w 0x2a8e07384bc92a7 0x294a552c4650845 0x139c25c45318a62 0x28f439983dd14a7) (w 0x1c454a8531153e 0x11e42398a6900da 0x1e5453d453194e2 0x29d453585310f6a))) (q (q (w 0x254c32985f703c2 0x24aa298ca7714f2 0x1484303879589ca 0x114622885d094d7) (w 0x14ea538c627062d 0xf2c42884bd13f6 0x254a4fdc3c9078a 0x2a5452e495394ea)) (q (w 0x29ac0f0832913f6 0x29e453b86bf12a6 0x14c629885f70a2e 0x2a724a9c6770d25) (w 0x5bc3c94a5d8a12 0x29a44e389b094d7 0x7242ac49c78702 0x2a7654c842294eb))))) (q (q (q (q (w 0x1dba555c5271401 0x2ab600780150032 0xc52298c3770a61 0x40c51b4aaf8c42) (w 0x143c42e8a5b097e 0x217655485090a36 0x29ec14b828b14b2 0x7842fb81630546)) (q (w 0xc6408b81ee946f 0x29660c38189030a 0x14743004ab1946e 0x2ad62cc859b1567) (w 0x17743004ab19562 0x13b4273842308d6 0x71c18c4ab78eee 0x44c313898f1573))) (q (q (w 0x12fc25c80f101d6 0x1a843a086010882 0x26c455b85090a1e 0x29641c387150e26) (w 0x2a0c0654ab7956a 0x100e1fb8403080e 0xc5c07881c714dd 0x296e5548a5b0636)) (q (w 0x196c201c4030995 0x128418a81c91116 0x3f408984bb0c4e 0x147455b851b14b6) (w 0x2ad4558879d0f7a 0xa5c14582850cfa 0x17dc0b182a314f6 0x32a541ca5903c2)))) (q (q (q (w 0x2892558c08700fe 0x121c0654a2580f2 0x21c03f800f156f 0x2aec2818a549577) (w 0x2240604a5581f2 0x21ba55fc097157b 0x2a0c3ef8873146e 0x18a251bc3770a62)) (q (w 0x14ec34f8a838962 0x6140c587e7062a 0x1802560c1870312 0x2a7c561c5990b36) (w 0x2b0628485211582 0x6140c585390fcd 0xc3c25a8628958b 0x14dc0f481210246))) (q (q (w 0x167444686a30a72 0x17fc5628a9f0b3e 0xc3e2848ac10bfa 0xa8c2fb81e114f6) (w 0x14dc1d9879494f7 0x21444fd88330972 0xc3c1e483c50796 0x28dc29882a114f6)) (q (w 0x40c525453186ee 0x27ee2ec86008f2b 0x28de0bd81710f11 0x14da525c4ef12dd) (w 0x2a7e4348a7b8b56 0x217642e83c50796 0x19ac34085fb0d45 0x2ad442e889509de)))))) (q (q (q (q (q (w 0x58c1de837b14b2 0x145c2fb86b7050a 0xf2c54f885090bb 0x21741874a9f878a) (w 0x13bc290430f953e 0x167c34188a890bb 0x19ac5054ab58b32 0xc3e1b4830e9583)) (q (w 0x20ec525c5ab1495 0xc3e150830f108e 0x1b2c563c71f06a5 0x2942565c3311593) (w 0x148433683310e2a 0x27c2566c6890d02 0x263a567c5ab09de 0x71c0788ad181d6))) (q (q (w 0x19bc18c84bb1362 0x2b22569c6210c3e 0x296c5698685065a 0x2b4e04b877c9593) (w 0x2a72187c531061d 0x18142ee86a10a12 0x181c2d68a7714f2 0x2a7654f88950a3a)) (q (w 0x19b4198870d158d 0x1a24340847308f2 0x2b3c2d581990c0e 0x100a56ac4ef14ee) (w 0x18a418b84a101fa 0x14a419582dd148e 0x222c3a0865b0e26 0x177c2ee85090d42)))) (q (q (q (w 0x1fa453b86050bb2 0x16c42d9851d111e 0x58c53c866b0d02 0x1ef40b3879d09de) (w 0x2a741c882e915aa 0x11943024403953e 0x2a7c54a8a5c953b 0x14c42018a7714f2)) (q (w 0x26144234403861e 0x5a456a883a94bb 0xe7c1358acc95af 0x16ac56a81990c06) (w 0x2b362778a77159e 0xd1c1a78a97138d 0x2b3441d83a1073e 0x2a7c1748a5d15ae))) (q (q (w 0xc3c2018a7714f2 0x167c565430f8a62 0xef2201c6890d02 0x167c34049c786f6) (w 0x2b2e16e862894bb 0x100a56bc66f0d09 0xa84145829709de 0x21bc2d587df05d2)) (q (w 0x2b340b48ad495b3 0x1f7c437887b15b2 0x14c41748a9f061e 0x2ac45128866861f) (w 0x2a7e19483008a63 0x219a566c19501ce 0x1c2a56ac10d021e 0xab452d8719070e))))) (q (q (q (q (w 0x1a8a52dc2410b32 0x296a56cc25f04c2 0x1c441eb84bf0226 0x166456c82ad0e32) (w 0x296e0b381690482 0x188430f869f1515 0xf241e284b895b7 0x143c2848a5a95bb)) (q (w 0x296e52c8add15b6 0x2ac453f8a250edd 0x210c3c987b3093a 0x61c02686c095b7) (w 0x3ac29a812103de 0x12ec25c807301e2 0x1c343a884a50902 0x11742de87710eea))) (q (q (w 0x166456e8521087a 0x2ac4512877c8ea3 0x1d4256fca7f093a 0x23723a8c24114b6) (w 0x239c517815f0112 0x1e0c03c8097021e 0x228c3fc87a514aa 0x239e4af8a7f06ee)) (q (w 0x237421a83ef1459 0x185c2d085c70b92 0x2a2a52ac49d0d5a 0x184a52dc6210c3e) (w 0x1724545c617081e 0x29543d1878d11ba 0xdec52d86a30bae 0x257c47386ad077a)))) (q (q (q (w 0x12ea473c37702c6 0x1efc54681c90da2 0x18642e48579037e 0x296c35185d70c2e) (w 0x127455883bd06f6 0x7843e287890d5a 0x239c1bb81630ca6 0x58c56d816703c2)) (q (w 0x185a368c16702d2 0x2a5421146178bae 0x1a8a52ac8a111cf 0x108c2cf8a8d8b36) (w 0x1ab41de837b152a 0x2b6e1bb817114aa 0x142456d87c111cd 0x2b6e22e83d7050a))) (q (q (w 0x239a570ca950ea5 0x2b84240829f107e 0x48402681ee95c7 0xc4c19b4ae580da) (w 0x4840f783590e26 0x1cc14f82950512 0x1b3439287530902 0x189457280070d9e)) (q (w 0x3ac54f81950a72 0x137426d84bb01ce 0x2b6c5718421094a 0x2b740f082e906ee) (w 0x25341ed83d7158a 0x1b44290845d0ea2 0x1ea2210c30f050a 0x58c0b387c915be))))))) (q (q (q (q (q (q (w 0x22a428488e689bb 0x22bc26e852108ba 0x2b144a683d70842 0x2b74142830f0ea2) (w 0x1c343b885bc8843 0x23741de47518b32 0x2b6e12087508ea7 0x97c12e8aaf15b1)) (q (w 0xab43658716955f 0x2b8e015853e95bf 0x12043a5c70d0e95 0x2ba61c3831495cf) (w 0x2bae31281e30629 0x1b2c0f182dd15d1 0xf141e587710a76 0x16643a885bd0fae))) (q (q (w 0x4840f3831895d3 0x2bb6015812283cf 0x14e24e2c1951389 0x16fc3514aef8b3a) (w 0x2bce312855895e3 0x16dc156871d0845 0x1a0456c823f0b32 0x19ac4a285090a1e)) (q (w 0x97c12e831a95eb 0x100a564cac915ef 0x1a0411f8a5b04be 0xcbc3144a5b8d12) (w 0x21641e58adf15f3 0x2b6411f83c90fae 0x2bee335894515ea 0x2bea52ec59914b9)))) (q (q (q (w 0x2bea57ec16902ce 0x6144a481ef00e6 0x108c54a81870312 0x148422e8a5d15ba) (w 0x19ac34085b70a12 0x61c0c281ee95f7 0x2bee1878afa95ff 0x2532580c23f0d11)) (q (w 0x2b5a581c5b707ae 0x10e44f94ad7868e 0x2bf457d49f38b6e 0x1562210c421061e) (w 0x9745134afd809e 0x40c0f34b0584c2 0x2b7c38c82dd0d8a 0x3c40914b07855a))) (q (q (w 0x149c29c4b0980e2 0x12fc1eb8a3c9617 0x1552586cadd0976 0x2bb2587c46108ca) (w 0x13457e4aed80e2 0x2c46293853695fb 0x14fa571c19f15c5 0x1d0a589c43f0886)) (q (w 0x1ab44194ad195a2 0x2a7a58ac86910c2 0x3fc3624b1786ee 0xab409087190206) (w 0x61411e81e9033e 0x2bb453681e69633 0x14e429f86250b3a 0x2b945898adb158a))))) (q (q (q (q (w 0x2d4222808483cf 0x1b0437086dd012a 0x48408180ff0d8a 0x8f40f4819f1632) (w 0x135c28781e7030a 0x14da0f3c51b0a32 0x2abc0f346dd896e 0x10841878b1503cf)) (q (w 0x2bb62e488dc94db 0x2c66329836b1379 0x79e210830f03cd 0x24ae29b836b1255) (w 0xf141e588691066 0x10842728a6d03ce 0x29b62218ada83cf 0x1c441bf877915e1))) (q (q (w 0x2c2c30e859d1212 0x25da58dcb130a72 0x48c4a480e70652 0x2c6c0ca81e903c6) (w 0x135c2878a6d158a 0xe44210830f03c2 0x79c149828702d2 0x6244a449778ca6)) (q (w 0x149c36e4b1d830e 0xdfc33986a30b7e 0x1b7638889090ef2 0x2c6c0f4812309da) (w 0x5a426b850f14da 0x1ff44548293050e 0x79c210830f12ee 0x107c57485368ef3)))) (q (q (q (w 0x10741e283cb0832 0x79c14382930ef2 0x110c29b41e7861e 0x139c27684228833) (w 0x3fc08186cf083b 0x194c4de441f8242 0x25de1fa85628ef3 0x10524dec52715f9)) (q (w 0x16645774ae9893a 0x2c7e1bf839c95df 0x79a590c03f0799 0x6fa0f3c42109de) (w 0x1b44f244218b92 0x139c54a8a9a93cb 0x21443f3888d09da 0x1a545768a669537))) (q (q (w 0x1ef43ce83770d5a 0x58c0b481671076 0x139427788951536 0x79c448888f0fd2) (w 0xa40f74a9b861e 0x3ac06b84ba9647 0x1be40d48ae481af 0x2b9638989b10d9a)) (q (w 0xc5419881c915e1 0x1e041be82dd073a 0x2c2454b8a9515ca 0xa1c149852108ba) (w 0x1f9c44682e902d2 0x1a8418a4af190a2 0x6400a876c964b 0x16ec3404b27801e)))))) (q (q (q (q (q (w 0xab4572847b0cde 0x2c061208b0095cb 0x8ec46e4ae595ca 0x11ec5438b07077a) (w 0xdac35685090846 0x1ef45578ae5112a 0x223444787e905d2 0x1ddc290845d1076)) (q (w 0x2a5c3628719152a 0x22444f287e710a2 0x108a572cb09050a 0x142438e81131522) (w 0x296c1568ac90a1e 0x296e0b382e91602 0x2abc52d86d11129 0x214454d8af115ca))) (q (q (w 0xa140f3888d0fce 0x1c40f941e7861e 0x79c1344a5b833e 0xdac3ff89f49537) (w 0x21a458a892a93eb 0x7ca495c3c50796 0x1d0a564c123159a 0x20cc41f898f0a1e)) (q (w 0x1df2566ca7913ca 0xb8417182390132 0x1f2204cc8ab0ffe 0xc2407b877d012e) (w 0x32406580890132 0x12741668ab11492 0xda445787a902f6 0x1d0a04cc07300d2)))) (q (q (q (w 0xef4287837b151a 0x1e3411c4a8d86d2 0x19dc54682cd056e 0x245c2d085c90cd2) (w 0x28dc1b486ad0d2a 0x2a342878a54951b 0x27944c7809900e6 0x26653c8b09152e)) (q (w 0x3243e48a7f15a5 0x5ec24e82cd1562 0x26432988af0f52 0x26c204cc06900e6) (w 0x14dc30e859d066e 0xc4409283590b7a 0x7c425b81990386 0x29a4090812303e6))) (q (q (w 0x1ba439287730132 0x2b344958007131e 0x27945848a9714f2 0x2a6c27784ed09ce) (w 0x13940f3830f05d2 0x2660738146800f 0x1372188ca39153d 0x59c45787a9059a)) (q (w 0x1e28d800689bb 0x2b22374c18d1641 0x2104556477383c2 0x3ac4c7874e9257) (w 0x1b40398b0d0902 0xd0c4a24a3995ba 0x297451c877314ab 0x29a622e8b091606))))) (q (q (q (q (w 0x2a3621c843d1299 0x1d341d0872106ad 0x1204111821b107e 0x211a1abc0731472) (w 0x1dcc1a183a106ee 0x2a3458482e906ae 0x29e4290845d14d2 0x2b842404357861e)) (q (w 0x2a3422e8add00e6 0x25405947218a42 0x1d3c0e180850902 0x1344c786df0dc6) (w 0x7cc0f880d70332 0x1c8456e8b090242 0x29e42908a8d08ba 0x21600381e7061e))) (q (q (w 0xd4c059c32d062d 0x1a144c782470e46 0x189c30f84a70d02 0x1b408c81170976) (w 0x296c3e9883305d2 0x4642878b0c81af 0x120652e8a5b00da 0x44c18b832d0d39)) (q (w 0x12e425f89b90c4e 0x2b740e184030a6a 0x7cc0cc81f114ba 0x5a417484810807) (w 0x16642ce85368903 0x1b7e33986a28d3b 0x1f4c17480d70805 0xae44f5823881af)))) (q (q (q (w 0x194c3688377058a 0x78419480d7108e 0xc3c421800703ce 0x5a43c988410faa) (w 0x120206bc08502ce 0xb34368440394b2 0x59c3e487c50f12 0x8e446e8a648903)) (q (w 0xb3415b87a30f1a 0xe2c53346e38586 0x1fe43d28a85148e 0x194c36886e31146) (w 0x784201848109ba 0x100e1b4816702c6 0x12342f383fb08dd 0x100c06b4481813e))) (q (q (w 0x79c1878007010a 0x21600c83ce800f 0x1c0f389851075 0x10e421e88b881af) (w 0x1d043ba85ba8807 0x1a04201824709bb 0x14242778521128a 0x2144446850f0cd6)) (q (w 0x1b8e3c085be8da3 0x11ec54387530f79 0x2a5421184ed0a42 0x143c11c82b70a12) (w 0x1a5434985c90cee 0x1f9c446888f0fd2 0xdac44886ad10a2 0x172412c47218ca6))))))))) (q (q (q (q (q (q (q (q (w 0x292446e87538112 0x1e7454382cd077a 0x1ef454a842308f6 0x1484238845d0a12) (w 0xdac356872109ca 0x223c3f486d1112a 0x224442887e7111a 0x1c8639c87428da3)) (q (w 0x12745588a250ed9 0x1ef43ce8a7f059a 0x35c368816302ce 0xc3c0f380071122) (w 0x35e1a78954800f 0x79e1de8aed0c35 0x1c4a368c347163d 0x24223b9c2870526))) (q (q (w 0xe841cf834f070a 0x143c3a086d10ee6 0x48a3c6c4f109d2 0x2b6c58d81e90dba) (w 0x135c2878293050e 0x1f7c27682690f1a 0x2b9a36ec8731092 0x1484546829f08ba)) (q (w 0xc3c28486dd06ae 0x21bc41b88731092 0x543c24357800e 0x1b7643a8019001e) (w 0x1c9c54c838706a5 0x16e43c6c7410846 0x1a042848afb13e6 0x143c2778521128a)))) (q (q (q (w 0x21243ef82e90cd6 0x21bc1ab839110e6 0x2b8c20f4a39800e 0x5ec064441f8246) (w 0x1cc3cc84850142 0x143c15b841f00d2 0x19dc33a86dd0472 0x1a4c2d485c70b92)) (q (w 0x1f8443a84e50d2a 0x21bc43988490fbe 0x286356836b0ca6 0x21243ef8a8d11cd) (w 0x1424290845d10e6 0x21bc43b887b0142 0x1c18783571472 0x142457a878c8143))) (q (q (w 0x16e42db89450a1e 0xba428d866b0d02 0x59c43988490fbe 0x185a1abc86f02d2) (w 0x19a436e86a3091a 0x1a54348850309f6 0x299c1bd88dd0b92 0xd5c43d86530d5a)) (q (w 0x1ee43cc8369059a 0x58c0b48167106e 0x21dc43a87e10142 0x14c2003c30f000e) (w 0x16dc34040a182de 0xe7c14382931212 0xe0c335850f0a12 0x129425c430f95ae))))) (q (q (q (q (w 0x140c27d885286af 0x14c633b8696883f 0x156230bc5270a75 0x724293810307d6) (w 0xc6c3508a5e8f1b 0x1d0c39c878c91cf 0x28e60ba83bc8f1b 0x5d40f34a49859a)) (q (w 0x79e35682cd093a 0x149c52f84630ab1 0x12444294a598392 0x19dc3484a67890a) (w 0xc3e277830e94d3 0x1a42542c5e90ad5 0xd8e11c83630b92 0x1d02543c0150dd1))) (q (q (w 0x2a0254ac50f0a12 0xfc42b54a818a1e 0x12945294a978bce 0x1a941bb892294a7) (w 0x5460a880c29533 0x28344f4827f1369 0x14824f4c17513ee 0x2a6e2768a0d88f6)) (q (w 0x143c28481210f1a 0x2ab61b483b88f1b 0x2b2616182b70471 0x2b360c8818d0605) (w 0x132a569c641060d 0x15a256dc0fd07ce 0x2b32570c4cb0c86 0xfdc0424ae386d2)))) (q (q (q (w 0x27040a1408587de 0x9ec0ee4ae58612 0xc22576c5690ac6 0x283c1824af186ee) (w 0x2bd60e481ec941f 0xfaa57dc4cf000d 0x2c1e2878a810e72 0x2c6e15c809d018d)) (q (w 0xc3a58fc0970181 0x21cc42487df02d2 0x2bec437887b106e 0x2c8609e80c2861f) (w 0xb8436e85eb06c5 0x1de4184868b09f6 0xddc2e387e110ea 0x3dc51287848d17))) (q (q (w 0x5bc55881bf0d16 0x186c4bd85c9093a 0xa1414f8799093a 0x1ee4352864f03c2) (w 0x2bec41b8007061e 0x20dc0b48383073e 0x20dc0b4894315f6 0x293c438430f95f6)) (q (w 0x163c2be88770d17 0x2bec4378007061e 0x1cc0b3878c861f 0x21c43dc89e90f32) (w 0x21d432786670cae 0x21bc43988490fc2 0x1c187831f15f6 0x1c18786b10b1e)))))) (q (q (q (q (q (w 0x283c21083028f1b 0x108631a863b0d22 0x21da4a1c4ef0d01 0x2bec437878d1496) (w 0x27a623485f292f7 0x290c333857d0d15 0x25ec43d86a906d6 0xc3c18f878d10ee)) (q (w 0x1c3278afb10de 0x1a2e582839e861f 0x1dd23c6c05107d5 0x1cc62dd83dd0e62) (w 0xc524bdc45d0a41 0x2ca61c08afb839e 0x1e54595c1d10631 0x2cb638989b10d9a))) (q (q (w 0x2cbe22f845b0aa9 0x32c04b80870edd 0xa641d04b318192 0x2cd612281a49667) (w 0x12fa59bc5170d75 0x2a259cc3db01e2 0x2cee0ad815904fa 0x180a59ec1410185)) (q (w 0x17043474b3f8b56 0x16602b80589683 0x202a5a1c5c30c35 0x2740ab4b459182) (w 0x2d2623e8606968f 0x290a5a5c47d0a41 0x288c2a344218842 0x1b0439683dc969b)))) (q (q (q (w 0x2d462e68696969f 0x2d4e2e281b90a85 0x132a5aac6570ccd 0x3142b24b578942) (w 0x14ac2a140c58ac6 0x2d6e2c1866696b3 0x2d762b8852b1315 0x3dc3b54b5f8b52)) (q (w 0x2d6e3528b5a96c3 0x2d8e1ae8a4712fd 0x195c2b8852b0189 0x195c2b88666818b) (w 0x170446d8b5a96cb 0x291c1e048db8c9a 0x2d8c4fb4b5b82f6 0x5d452383b696c7))) (q (q (w 0x2da624c861a96cf 0xe825b0c0f916c1 0x29ba5b5c34f1602 0xc6c18b8aa9039e) (w 0x2a4e26b8a9294df 0x2db60c381890629 0x2dbe1e483c712d9 0xf141e480f30979)) (q (w 0x170429e885096e3 0x1de434a81950b52 0x2dce1e583c50d5a 0x213247dc31d11f5) (w 0x21a42778b75899a 0x1394073836916e6 0x2dbc4248add097a 0x20741e283c910c2))))) (q (q (q (q (w 0xe0c18b4b7396e2 0x2de609687b496ef 0x2b725bdc66b0c51 0x5a408e4b7d89de) (w 0x2e065b7884896ff 0x2e0e34b83431275 0x2e16355849f0a45 0x2b2a5c3c3f10ac5)) (q (w 0xf2c1e48b898662 0x2e3632d89769717 0xf1c2624b8f8a56 0x195442b4b918792) (w 0x2e5629d88509727 0x1a525cbc2530379 0xf1c53a4b9986e2 0xc741804a758796))) (q (q (w 0x15cc42a4b9b8366 0x20141f18a750a8e 0x2e744b6830e973b 0x20141e18a1d109a) (w 0xc74320864505c6 0xf241e383010612 0x14ea5cec36b0ca6 0x21440ca83cb078a)) (q (w 0xfd42b98aec90a3 0x29d442a852b0cb6 0x2e6c4028b6f1092 0x21461b58b9d10a2) (w 0x196c324833f0cf5 0x2de453a88550a56 0x38c0708b81100a 0x19540dd81b30786)))) (q (q (q (w 0xf140ca8b9510a2 0xc3c5ba40e18796 0xc74402896d1092 0xf241e383690602) (w 0x2de65be884c96eb 0xda418482d516f5 0x195443483cb0792 0x2a8c42880e116ea)) (q (w 0x2072070c3c50792 0x2122070c0e116e2 0x2de4428cb6f099a 0x29ca5bac86916df) (w 0x2abc5bccb8b047e 0xe0c5c5c39f073a 0x21643eb8b9596e2 0x213441981690cfa))) (q (q (w 0x3860708b7510a2 0xa145bac3830735 0x24ce3538932973b 0xc125cfc31f141d) (w 0xb5c3144ba1863e 0x2e960bf85229747 0x132a5d3c2cb041d 0x17042a14ba9821e)) (q (w 0x2e062678b809757 0x28061e583c71401 0x2e8217cc2f90a85 0x139456e4ba18c9e) (w 0x2ebe1658618975b 0xe7c1ce8af716f1 0x2dc41c188590fae 0x525bcc16916fa))))))) (q (q (q (q (q (q (w 0x28c05282390122 0x4ac096814d02be 0x1394073837102e2 0x1ed40878add097a) (w 0xf141e4885b0fb6 0x145c2fb86b706f6 0xc6a5b9c83316e6 0x190c2b68bb18382)) (q (w 0x176442a865b0996 0x43c1fb86a30bae 0x2df458a87b51196 0x21240708b7916e6) (w 0x8e242acb810a1a 0x216c3ed88dd123a 0x95c1288aa0923b 0x4ac329814d123a))) (q (q (w 0x2074073837102e2 0x2dc425e84e510d2 0xf141e48add16fa 0x247607e88330f6a) (w 0x21643eb8b7d1729 0x38442a891d02d2 0x24761fe84ca90ab 0x2a861e583c91745)) (q (w 0x212248fc63f123d 0x2df44344b158a1a 0x18d41fb84ca96e7 0x19dc09a810f0c7e) (w 0x245a270c4e10022 0x13845b8881d175a 0x2c545b9885501c2 0x13863288b4081c3)))) (q (q (q (w 0x213242ac0a502bd 0x2e2a070c0e110a2 0x21661c188590fae 0x148a58ac5d911e1) (w 0xda40a34b418932 0x6cc1834b7382fe 0x39c4774b798caa 0x29a62e08a6896fb)) (q (w 0x244a5c0c52b0a8d 0x194450d49138d5e 0x196c1fa856a9437 0x25e61a789789717) (w 0x2dda5cac1a903e5 0x2ece0838bad85ae 0x138a5dac2550ba5 0x19841824bb789f2))) (q (q (w 0x22c06546618c76 0xc7c3334bb9892e 0x11a43094bbb8c9e 0xd0c1ce4bbd8c36) (w 0x12f42728098977f 0x5a4419837115ba 0x3841e283c902c6 0x21444268b6f10d2)) (q (w 0x1ed60b887b48133 0x51c3da88591065 0x139440e80e706ee 0xf2456e8b71097a) (w 0x2dbc43480e1078a 0x17ac30940998132 0x1ed60ec821081c3 0x1502419c3f90ac5))))) (q (q (q (q (w 0x18c43218547172e 0x2166238852290a3 0x199a56ec6ab1201 0x15dc5b7c64b0d4a) (w 0x2e5e272869696e3 0x6f25e0c655060d 0x4cc1a0425184a2 0x2f1607988c69787)) (q (w 0x51627f808b0289 0xc0a5e3c2750be5 0x23da5e4c1b305c2 0xacc10948f7855e) (w 0x128c2624bcb83ae 0xf601e83e4979b 0x2f3e22184d70845 0x2f461c383891211))) (q (q (w 0x93c01fc03f0379 0x1a3c31e85431316 0x2f4e35285c11202 0x1a52516c4871459) (w 0x14c25eac3710d5a 0x26e2298c23912ce 0x36c4c64bd789de 0x120c2478014931b)) (q (w 0x213e42782f097b3 0x23da5edc3710d21 0x18f40b883bd142a 0x2ae40d34bdd8c8a) (w 0x26c436686f90216 0x9143444ab98e26 0x13125efc35105de 0x42e085831900a2)))) (q (q (q (w 0xc625f0c2e30ec9 0x1faa5f1c7df020e 0x15cc3fb8be593fe 0x2f9e0c581870b0a) (w 0x29e25f4c4e51289 0x16a429c4beb8546 0x2fbe039812297db 0x2fc60c481870631)) (q (w 0x2fce27e85d10d21 0x2fc408384cd0fbd 0x61c2678be297eb 0x6e44984be38312) (w 0xa1451c878a97ef 0x61c0f78a7900e6 0xdac18e87cb030a 0x2db41bd83830fa6))) (q (q (w 0x2c743e94a398f56 0x2fee1bd8b6c97f3 0x60c5e488f70772 0xdac51c86530fe2) (w 0xee448d869097fb 0x2db429c837b0b52 0x1fc40c18bfd0fce 0x28e4329818b030a)) (q (w 0xa141dc418586d6 0x1f2c5b68a7906f6 0x2fe451c836b030a 0x6cc2c68a20830b) (w 0xa0423685f29237 0x1f4c35683b302be 0x2fc2140c185163a 0x2fec14043b3820e)))))) (q (q (q (q (q (w 0x25de29589768503 0x2fc407e8281171d 0xc3c5f387df0f56 0x1f2c1d98bf50fc6) (w 0x6244a487d3063a 0x1ab43fb8be5030e 0x6240c389490fa6 0x23da140c1850316)) (q (w 0x60c0b883b714ca 0x157a510c36b0fe2 0x2fac53c878b050a 0xdec3d58a210f96) (w 0x1ab43fb836b16da 0x6141408b1d0fa6 0xa062518628830b 0x27fe0c5818713fd))) (q (q (w 0x2f82510c4ef119d 0x75c4da8303142e 0x60c106821503b2 0x2c743e9831d0fe2) (w 0x29960eb8a849473 0x1eaa542c0fd0995 0x2db41bd83b702e2 0x29944da8b1d0fa6)) (q (w 0x196c3f881830592 0x2c743e9831d07ea 0x16ac5624b6d8b02 0x2e3e0c287fd0fce) (w 0x28e41ef82bb0ba5 0x14ac0d985430a8e 0x2db43fb8b8f0caa 0x2c743e981850b02)))) (q (q (q (w 0x5d44f480c89473 0x2fac3d582850f16 0x9ec02c805d14f2 0x15cc2b4856315da) (w 0x1f4c3fb8b8f0a56 0x1f2c1fa865b163a 0x2d5c314478b9472 0x15a457680610cd6)) (q (w 0x6143fe818b0312 0x15e451c83f50cb6 0x13343f1478b8f16 0x1f2c3c5852b000e) (w 0x1e5f184c11472 0x1e00383b30fbd 0xc7432a835b1791 0x1c4ff87ea8f17))) (q (q (w 0x1d940b1892c8fbf 0x1a4073802f0246 0x288c01987648fc7 0x85402b865510ae) (w 0x1f7c3fb8587041a 0x1fc40c1878b11ee 0x6cc58e87d3063a 0x36c3f187aa8067)) (q (w 0x9e4019802f0eca 0x83402b81df04ee 0x1f7c3fb8587042a 0xc740d9878b11ee) (w 0x2c743e987f10306 0x27fc1564033800e 0x118c1f5873d0e3a 0x2bfc2ab855900e6))))) (q (q (q (q (w 0x62c002818714f2 0x2c741d9821d0432 0x1c3f580330f96 0x1cdc25287108067) (w 0x15642db846307d6 0x19ac3148ac50aae 0x62c0028189030e 0x6143fe87ef0fae)) (q (w 0x1fac01987e70766 0x95c2e84005800e 0x13b451f400788aa 0x110c21d86068067) (w 0x61612685d08307 0x17d20c3c4ef1359 0x626309861b08d2 0x62e2e384950c35))) (q (q (w 0x192210cc3711245 0xcfc173812d0cf6 0x144ec87ce843b 0x5f424d8ab0800b) (w 0xb9e1e58528855b 0x1d1a1d9c3cb0e89 0xf2c3a445298796 0x17d6225803c8797)) (q (w 0x29a210cc6ad0431 0x193c5cf467b8ca2 0x1d1635288da8e3b 0x2f2a3a3c6531225) (w 0x5f40a247498af6 0x1d962cc8bce828b 0x19823d5c6551791 0x15ec53246618c56)))) (q (q (q (w 0x1f3e2798b028f97 0x9ca3e9c6551235 0x18ac5214273885a 0x1f7e2cc8a8e8faf) (w 0x2912210c62b0841 0x19345e947e38ca6 0x1fae31a89c88fcf 0x2cc21b1c65306c5)) (q (w 0x64c5ee47ef82de 0x159c31b856a8fe3 0x15ae21d8a8c8acf 0x27ca3f3c5830fcd) (w 0x13cc20147f78876 0x1fc62d287f08807 0x1ff640b80830f4d 0x215e40b807b10cd))) (q (q (w 0x52246dc19d11f1 0x25a2227c44b089e 0x6454349138a4e 0x24b6003814c9237) (w 0x2bf44aa49698d2a 0xbbc12f832d019e 0x259418c81ed05e6 0x255600281c905ae)) (q (w 0x25540f6823f05dd 0xbca4aac1c905ae 0x1b40f749c98346 0x145a741cb8396) (w 0x27ce286883893b3 0x5cc09a49ff89a2 0x6fc0a5814d0016 0x13ec48b400b9382)))))))) (q (q (q (q (q (q (q (w 0x16445b741358cea 0x28e626788368297 0x28e251fc4090c21 0xcbc18a4a438a1a) (w 0x258c2ab4a45865a 0x2996130825f12c7 0x2c9a534c107023d 0xdd434a4a79911e)) (q (w 0x13ac25c43758b92 0x1436789d90846 0x42416f8318950f 0x13cc4ce84b8951b) (w 0x1a1401580d6951f 0x35e00284bb0972 0x21e20d4c23d0351 0x9142de4ac58a1a))) (q (q (w 0x16f6311853b0a6e 0x5400780190035 0x140434b4aff8f46 0x125427f85229607) (w 0x9741338604963b 0x2cc6079881e964f 0x27c440f84b712e5 0x1f7a4b9c19d0b56)) (q (w 0x2d3e30086050482 0x2cca5b6c34f0d09 0x16bc4844b3382ca 0x1429d85390882) (w 0x2e3e46586a296df 0x1b3c5cfc73d07d9 0x2f2e1ec84bc9793 0x1bc414b828b0449)))) (q (q (q (w 0x42c0b681f105ba 0x25b402889e500da 0x3c40758bc9000a 0x89600284a312da) (w 0x1428885131211 0x2f3e16c86989793 0x1b024fec00513f9 0x1436246c1800a)) (q (w 0x28f60028a3c8d8b 0x263a367c0050d9d 0x14366498f800a 0x1c4e00287128d9b) (w 0x26c238ac0050e29 0x1436549b1800a 0x1c2e002870a8d97 0x2422586c0051619))) (q (q (w 0x143b94909800a 0x2b7e0028ade8ee7 0x2b42539c00514e5 0x143ca4ad1800a) (w 0x2cb60028b2c8f2b 0x2f42537c00514dd 0x144274bd1800a 0x160028ab8909f)) (q (w 0x2ae6366870703a5 0x1c4a4bbc57312ed 0xa644844bd38d9a 0x6744044bdd95ce) (w 0x1b043694be190de 0x27240ce86d380ea 0x1b3437e4be385e6 0x2f8c0f48021034e))))) (q (q (q (q (w 0x1e5a0f4c0f3137e 0x220c00c800f002a 0x2f96367842297c7 0xef24fcc9d513f1) (w 0x18942ab4be782f6 0x25925f8c31917d7 0x2fe60e78bf58712 0x5325fdc19d05e5)) (q (w 0x269a5fec25704aa 0xef24d3c567031e 0x25925ffc255049a 0x2f4448488f104ce) (w 0xd441a484f309d6 0x177422e86009803 0x142c28387429807 0x301e13085be980b))) (q (q (w 0xc5a604cb151131 0x303616b8c0b820e 0x21d2607c4d11105 0x168c2c08b8d119e) (w 0x6744c94c118b4a 0x304660888131827 0x16842d184990c21 0x169c3288690982b)) (q (w 0x1a544554c178b42 0x30662d084e509de 0x306e3d182cd1145 0x30765c68c0d10e9) (w 0x307e1bd85a50b46 0x1a5427280f31821 0x29e445189731156 0x204c60f85730af2)))) (q (q (q (w 0x1684219842f0852 0x25cc2c08c1c92e7 0xe8c1bd85a50b46 0x168c4194973874e) (w 0xd4c34148338b4a 0x12f40cc85351823 0x39c3918a791156 0xc044c786550ca6)) (q (w 0xb7c0ca80210606 0x7c4310862705ba 0x7ec409831503da 0x10bc21482850382) (w 0x3076415885b0866 0x307460fc4050ad9 0x16942d180431066 0x307c2b24c1d86f6))) (q (q (w 0x30862d285a3183f 0x2e34611c9d710e9 0x309e2b18c2587ce 0x168c61081dd03f6) (w 0xe4460e85a50466 0x30764b983a50746 0x30863a1873907d9 0x2f342318a8f1526)) (q (w 0x216c2cb810711e2 0x10c33584a30a9a 0x22ac07380f70e56 0x1a44507830510ea) (w 0x169c60e862b0cb6 0xe9c1d2837b0b42 0x25ce4b9882b0746 0x307a60ec3ff1751)))))) (q (q (q (q (q (w 0x16942d183150382 0x25cc16a863b06f6 0x18ac31d8a0e92e7 0x169c3298690983f) (w 0x192c3484c298b42 0x30b60e489649857 0x29e25a5c1671695 0x1a5460b84e51826)) (q (w 0x1684219842f0852 0x17640398c1a985f 0xa140e488f103e2 0x204c4b9889906f6) (w 0xdec58a88a30592 0x280a60dc9731132 0xb2425f88a30a6a 0x3cc61789931026))) (q (q (w 0x30a42728a791056 0x306c4558695182e 0xe8c1d385a1050a 0x2264214842f0866) (w 0x176459f43a392e6 0x16842d38c2a92e7 0x30ae0e481f09837 0x1502618c1670a41)) (q (w 0x16942d085a3147e 0x65457a4a3f8b0a 0xa1451f860f0a86 0x28fe40985a50b42) (w 0x47a619c5850a81 0x13bc6184c3581e6 0x30542388be3186f 0x10a42d185850c22)))) (q (q (q (w 0x30562d08433085e 0xbb42a283d5097d 0x25140e481ed032a 0x1ad43078be309de) (w 0x194441588ab182a 0xb3457f8a3f0caa 0x10cc2178429050a 0x1c4251fc8130b42)) (q (w 0x11fc076874d1526 0x11740248623150e 0x18142ad85570b62 0x1adc28b85d91406) (w 0x22ac451885b0b2e 0x20ac0f681f10336 0x195432686510392 0xb4c0558813050a))) (q (q (w 0x8cc116888f147e 0x150c2058548950f 0x16942d081ed032a 0x7244094c159026) (w 0x1d2e3a5847e9873 0xa145438c391829 0x5d43e14a87911e 0x13bc4a283430776)) (q (w 0x22ac1b88c16982b 0xd0c5f44c15982a 0x18125f4c8ab0776 0xdc45f485d910b2) (w 0x305444181810776 0x12e4015895c90b3 0x165c25188cf0a22 0x133436e4c1590b6))))) (q (q (q (q (w 0x148c2728c151873 0x18142d8847108ba 0x10bc21485d91406 0x2f4260ac8a30866) (w 0x16c42d984730a12 0x176458a8a030c0a 0x30545f1885b0b2e 0xebc1d48c171156)) (q (w 0x10bc214828510b2 0x8b416983a30866 0x223c51f88a30466 0x16cc48443af950e) (w 0x67452d895490b3 0x165c142830f1056 0x204c293852d10b6 0x13344414955875e))) (q (q (w 0x10cc36e8955147f 0x30ba4aac429085e 0x2a1e614882b01e6 0x724614c07303e1) (w 0xa0616e8280985f 0x239e0e4810711cd 0xebe1d789551026 0xf5443a80f311dd)) (q (w 0x2aac1f38415099a 0x3cc60084be92ab 0x305c1ea88ab117e 0x220c4aa888f0a8a) (w 0x1814238847708fa 0x216c2d085970bb2 0xc741d482051056 0xa141d8820703fe)))) (q (q (q (w 0x10cc21782c715fe 0xebc16488a30852 0x16842d38bda840b 0x11f430249559156) (w 0xa143578bdb97c6 0x10cc21782c715fe 0xb2445185d90852 0x1444c74c17875e)) (q (w 0x30341f54c3b8e86 0x16bc388873717a2 0x280c23080510b5a 0x3cc5498aab144e) (w 0x194c328882b14f2 0x165c1428c1712aa 0x10a4219842f10b6 0xb2445188ab0bb2))) (q (q (w 0x2fa42914955875e 0x11f444187c302f2 0x19f42ec860508e2 0x2bfc16488a3040a) (w 0x10a4219842f058e 0x255414283a3075e 0x10a43598bda97d3 0x2f6e2ec8433085e)) (q (w 0x19fc4ae802d05e9 0x1d7c28a88cf11de 0x20ac0798a930e22 0x16c423b888f0fa6) (w 0x145c50186050b56 0x16842cb8bdb0d6e 0x228c33e85d910b6 0x8144aa8be9075a))))))) (q (q (q (q (q (q (w 0xebc16382c915fe 0x10cc2178429050a 0xebe054893e840b 0x10bc11981dd058e) (w 0x1840af47d38746 0x1f0c0bc87d300ba 0x25562868874927f 0x168c2b18bdb8cb6)) (q (w 0x16946124be98b4a 0x305e10288990b46 0x196c5f4893f1105 0x169460b85670ac6) (w 0x168c1d182051132 0x1740bc815e927f 0x7ec0ee87c300c2 0x204a5f4c3a30466))) (q (q (w 0x2bfc1dd831d1852 0x10bc214809706d2 0x10f45f24aff8866 0x180c302806d00e2) (w 0xb3440988a303e2 0x20ac57f80a9058e 0xc6c18c86a105ae 0x10bc1198285151a)) (q (w 0x144c083885b0b2e 0x2bfe1d187c30a22 0x15cc53c82251619 0x10cc217842900e2) (w 0x145c44c885b0b2e 0xc241d48306982f 0x121d4c63b0c56 0x6740cb80e9070e)))) (q (q (q (w 0xea441582d7181a 0x29a40ca80e70052 0x70c2728c1703e6 0x204c4518523038e) (w 0x2ac16382cd017e 0x216c2cb8391050a 0x163e18179040a 0x8040df856f05a5)) (q (w 0x7942c08812817f 0xb5c07982f314d2 0x103c2914c259132 0x309441583a90276) (w 0x140548009017e 0x5e40ad815f15fe 0x8cc11685130f86 0xe8c1028899085e))) (q (q (w 0x2c8429140a9927e 0x37c0888055081e 0x144c260800502ba 0x24fc3e181790152) (w 0x15e416940058746 0x2a6119822d0b02 0x305c30186cf0ec9 0x7b4350806d0042)) (q (w 0x228c546831b03e2 0xb1c16680051026 0x15b428980a90156 0xe44142810717d2) (w 0x81444c885b0b4a 0x10cc61c893f0b46 0x57a002c429085e 0x17403987a302ea))))) (q (q (q (q (w 0x7743e181f100c2 0xa140e081fb1026 0x2e7a054c3a30466 0x2f6c2b640bf8d9e) (w 0x16940028be30152 0x24fc2d182051132 0x1014214842f0866 0x13bc3a54005927e)) (q (w 0x2a642d859709d6 0x180c09dc45f1366 0x22ac2d587cf0c0e 0xc3a1d4c65303f7) (w 0x1a5c5f184e5119e 0x10bc21485a70d5e 0x4ea202c5a10866 0x10140fd413b8ad6))) (q (q (w 0x10a42198a790752 0xc0407381fb885e 0x29e40ca819d1056 0xea621784290866) (w 0xfd425a896d10e9 0x13942b68a4107ce 0xc040df8a3b183e 0x26ac41581fb01ce)) (q (w 0x29e41d481ed0382 0x16942d182850ae6 0x228c1da83b1075a 0x10bc21982051132) (w 0xb4c05588130852 0x143078233045a 0x7ee10288990b02 0x21d42b383e713ad)))) (q (q (q (w 0x168c2d281fb171a 0x20aa169c2051132 0x6fc18181ed033a 0x10cc116828514f2) (w 0xec41d68429085e 0x18ec31581c1000a 0xb4c11981dd0012 0x2df418243a99026)) (q (w 0x150c2a081bd07aa 0x18ec0ee80090752 0x1684119822d0c56 0x21d400283b1075a) (w 0x168c2d281fb171a 0xea616982051132 0xea41d6c83303b9 0x22640fd823305a6))) (q (q (w 0x169461342d3840a 0x7643e943a98b46 0x1416987c3076a 0x168c2d281fb171a) (w 0xeba1d8c2051132 0x1f0c1d8856707f2 0xb4c16383b50466 0x7ec5c680050746)) (q (w 0x81444c85a30b4a 0x192c3474005885e 0x15020fdc5a10b4e 0x8b4102c543007e) (w 0x1482169c5a50b42 0x1840ee43a389ca 0x15e42c082d0875f 0xec60028233045a)))))) (q (q (q (w 0x21d21dac3430611 0xeb42b2440587ea 0x1f0c0b1833a875b 0xe0c030805d073e) (w 0x2104142856703ba 0x10a611980050b46 0x17e031805f0675 0x10be1f3865b1845)) (q (w 0x1c425e802d03d5 0x144421186cf01e2 0x2a3c08081050a26 0x216c2cb84a3179a) (w 0x70420283e70cd6 0x22ac214842f0aca 0x168c24f86110d56 0x204c14285a50b42))) (q (q (w 0x8cc11682cf05a2 0x28f425c41eb800a 0x216c2cb850f0a32 0x220c1fa8954880b) (w 0x7ae1d8842903d6 0x8cc44788f30a85 0x10a62d285a1046e 0x2612217c169073d)) (w 0x21044418433850a 0x60f800a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15772164273),(3,131957302001805),(5,37887561966790434683153743409923268756),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(25,62128917159968),(28,108313439240333),(30,125358017388693),(31,887308094182588581),(44,9076843046387410083975),(47,7342668928133107015815),(66,70730204196258027511496836),(76,67),(80,74961075454362627395952760),(84,71029004007257192203386896),(89,33539064479766),(95,30830486412040401280090116),(98,1121527164602982497),(105,155037179535383),(107,170161456337568175438469226766035901890566),(112,77380144848956864486310063),(133,47834259144711),(151,137453719216275),(154,140754468692149),(157,581869601491655315018347610128),(162,1013422626436186257),(165,9335174032860353331369),(168,515031419242265535929763594376),(193,62128648724528),(194,1080994217999302833),(195,563003283762225172),(196,77380144848956866029813934),(197,77380587593332632860598448),(210,10773132750418941878276),(211,10773348923201055662084),(212,10773348927599706152964),(222,810742502202318980),(223,1026915284316102788),(229,56627600588807),(233,10847144907794660253702),(238,95668787273862),(239,126455515504774),(243,5132046387553528776555256953954449),(244,1338770270598555222560026394697734),(245,129208119861416),(253,1153060609539793116),(258,604186074354943536044875022504),(268,139104395829441),(270,623996137740766995190251774107),(274,153825244188251825977789040224553979256848),(296,810740302977540228),(306,3355828239),(308,4362469408),(313,62871780369240584889786503),(320,67076786675771),(342,123706870472837),(361,9003069581441411481768),(371,222108194734179),(380,604186074354943536045479108789),(384,846777897163456660),(389,42540427894171886084087061399695802528),(391,1026920227353051177),(392,5030602148861532873849428419805332),(413,7084333438611232047246),(414,131957435981998),(415,9076897086833086128283),(427,6174761028),(433,5192923331761462141452026243301538),(435,77380144655275690485457056),(442,9445872508950931742893),(465,121502545084448),(468,135255702700263),(470,609138439085688842452064387240),(471,95668787273879),(472,129208254521521),(473,218259904036963),(474,9002826357370357186621),(481,80273342496835),(485,216060880781411),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(494,1459221259950268420),(498,125358017388676),(501,1468220762757849094),(502,1468229558850871302),(513,8389271629),(514,71027970935543119489318916),(524,454917444675936324),(526,15053020599040051101762),(527,1139547059999326328),(528,633901773785923822537653264552),(529,15053020595190753755202),(531,923326993851793540),(532,9003069581438190166116),(533,932334193106534532),(535,53330676531248),(536,986377388634980484),(537,11879063617),(538,119860593524899),(550,9003056068993060806820),(551,923346238124064922),(552,1080994217999442092),(565,13429788191944442740780),(576,8892371093253319286929),(598,8560158544446727987336),(599,119861130453138),(622,2271899778577775274351287710793772),(624,9445872513900143747292),(660,224307217989731),(664,626471413061316077540284399778),(674,1062977070777794724),(677,17614299348536116937945032780293390340),(686,3557081110),(687,58337681405931764137058449),(688,47833453740054),(691,1071984270166769830),(693,6778658893),(733,13429734148748914294828),(734,110016824881920224040419396),(735,13503521126143398363182),(744,1080994217999302828),(745,1135039063399170220),(746,1135037413527748780),(754,1040432680804884615),(759,131957436235982),(760,131957436235950),(761,131957436039342),(762,125359158239381),(774,5213203265182545509298726564601992),(775,15772418225),(779,56631627382820),(816,1121532109519233172),(828,74357940935341591244529842),(829,9445872508951535780027),(835,68726725247036),(837,3800484178484821090336),(842,1153060608667254972),(844,4026966066),(846,7181475908),(864,1751936540138848260),(865,29139205685253),(866,1769950938648330244),(867,11207712790),(868,101716705206406),(869,1751958533056086060),(870,1823994134176776196),(871,1842008532686258180),(872,68723839295520),(873,19948751844240868136501252),(875,3252489),(876,3318025),(877,3350793),(878,981902380337037398),(879,7382483003),(881,15053047628335000698926),(882,3350799),(884,108312969494662),(885,3350811),(889,3318049),(890,3350817),(892,3252517),(893,3285285),(895,3350821),(896,3186983),(898,3252519),(900,3350823),(901,1769972931565568044),(902,14352044320389790793794),(903,7674638263316085088398),(904,14499618272979467206722),(905,1819512527466643500),(906,1842030525603495980),(910,9187347846801680384133),(912,12064648055249806393410),(916,3350845),(917,129202415255684),(919,3252549),(920,33853944789819434383802372),(922,3187015),(924,3252551),(925,3318087),(927,14794766178158820032578),(928,14942340130748496445506),(929,14610298737421724516418),(930,9335174030110769250488),(931,9335178524913699397813),(932,8892371076208741654664),(936,307042983687519092713074475052),(937,76473450268042321884119185),(941,3318109),(945,3318111),(946,1837528577592639554),(948,80273342496875),(949,756685010740740136),(950,1026900988382969956),(951,864771401797632064),(953,14905446628855839596585),(956,77380587498732848476881044),(958,1134987379439861884),(961,1080944183911415920),(962,963850593599782998),(963,1035908187637710950),(965,1031430430090764457),(966,1468220762757849127),(970,218257487486980),(971,1008886589873487968),(981,8449455565305607004329),(986,70126220762165797121491079),(987,86871217586308),(997,9076883578782177681577),(999,8389435469),(1003,633901773785977887723682726069),(1004,810728206269186100),(1006,9445872477612233072813),(1007,307042076661112988414421516332),(1009,633901773084911518939671339176),(1011,76473745654667421699965096),(1013,1130530513351917630),(1015,515041091276029763119016378432),(1016,77379628146444925622624415),(1019,68726255394893),(1022,1116968032187777040),(1027,37783101318059662709923844),(1039,486444288650321940),(1050,9003042556542897651821),(1061,604183958513249628683049336892),(1063,2150098844208105591415719610859524),(1064,70126147096801536703266948),(1065,1117012568181407864),(1066,7637807818416556523655),(1067,9150242661430939549736),(1068,20771479616327491572077834781940203566),(1070,68725986951200),(1071,1080990366486618164),(1073,508942496181780497),(1075,1116972980930379896),(1077,62125158727697),(1107,9150454357554480742416),(1113,3557031958),(1114,101167217877125),(1115,846777897163497605),(1116,68726725247044),(1117,454896551270432809),(1118,113260906021007),(1119,491573),(1120,117659019255848),(1121,131401304367238),(1122,1071984270166614182),(1123,5838733332),(1124,67077793439806),(1125,8254898198),(1126,4161183766),(1127,6174728212),(1128,73751411787513494880026761),(1129,6936791011218947203212),(1130,134702322122872),(1131,1157564209166024768),(1132,1157562001754161216),(1133,55528894308372),(1134,8633945526239057166495),(1135,60480052568134),(1136,1116981226327769152),(1137,12950091770787864870978),(1138,58337460013471634447188104),(1139,56631627538473),(1140,76473561187228334476247236),(1141,9003074083391570215081),(1142,9076843046387410722982),(1143,5839028244),(1144,8389509182),(1145,6863004042621361627236),(1146,9113790554088039424148),(1147,8633945523490613698722),(1148,3557064724),(1149,77380144655277889508679840),(1150,76473782561661419192287373),(1151,5132068673494926788620288161873952),(1152,9445872508951536042172),(1153,1153060608666992819),(1154,11207688242),(1155,62129319837744),(1156,262470492037476332793191841836),(1157,139104663568436),(1158,1098981675520925843),(1159,968383332164452484),(1160,6936804533563641110676),(1161,463926291520200745),(1162,9445872513898734166197),(1163,1153060609606779061),(1164,5192923329947815094563755007525026),(1165,8634058124478226407589),(1166,9076766473647597731975),(1167,1153060607593439420),(1168,9445872508950931939516),(1169,1153060609002676412),(1170,9445854497302006636713),(1171,72846340790327503502999688),(1172,1044936279962443912),(1173,981897982156210240),(1174,72544293960510362747142292),(1175,37387422310420),(1176,9335097462319832473764),(1177,1139548161390158005),(1178,77380587593332631719485609),(1179,8892199939422498898056),(1180,4362387478),(1181,4362567712),(1182,4026966036),(1184,62126769381408),(1185,68727664902241),(1186,8389361724),(1187,8389492796),(1188,4362485798),(1189,7121289990348647751840),(1190,59380406648900),(1191,45633759518740),(1192,13540387581146570522690),(1193,9445872510600199241915),(1194,15772336225),(1195,5111771407403575510474127448834244),(1196,130300517498940),(1197,4026966052),(1198,262473514794756239832709087236),(1199,139102919516319),(1200,76473561146694288360972484),(1201,60480052248614),(1202,4161183782),(1203,1139539361270186146),(1204,633901773527669423098173849748),(1205,130300517253180),(1206,5839142982),(1207,8389492828),(1208,4362510374),(1209,563012082741321776),(1210,5192920853161189796119410466488524),(1211,1108016365720871127),(1212,563017031214440493),(1213,53332488609824),(1214,8117553784115428581524),(1215,77379886400858658216099999),(1216,68725651284021),(1217,97318054715526),(1218,6510092336),(1219,130300517498972),(1220,604184865318429912086009036892),(1221,9187541525778134745284),(1222,720663361554112654),(1223,1787965337157812228),(1224,35736879628305),(1225,50581091942420),(1226,9445602263833211363488),(1227,563017031214342189),(1228,855786744276312214),(1229,117659824562228),(1230,563017029805252677),(1231,22542136033297),(1232,14362591329),(1233,9999974468),(1234,53330676359185),(1235,589330189420618157237992784041),(1236,8117414171977224282252),(1237,434212),(1238,563000534983155732),(1239,7084360464604760604712),(1240,1783483730447679532),(1241,68726725246996),(1242,8633945525140149616802),(1243,1053946228801650850),(1244,68725651308604),(1245,9261364506677514371220),(1246,56631627014151),(1247,3557179428),(1248,125355601207437),(1249,8707709976289488437393),(1250,9002857884215941685285),(1251,9445602263833278414911),(1252,454892702778163205),(1253,292766963879641105),(1254,6174728245),(1255,68725987008565),(1256,563017031214735452),(1257,68727060865116),(1258,1053948428361777314),(1259,712774),(1260,30225949706249592599789572),(1261,486444289254260758),(1262,963849490866184201),(1263,117660697501782),(1264,6510092348),(1265,13221199954),(1266,2751725575),(1267,12012994582),(1268,131957436063918),(1269,73752887558569537844977832),(1270,62870636662092569238446216),(1271,1121523316177813670),(1272,563009333827960868),(1273,123158187925568),(1274,869298644079460476),(1275,633896029395852146902847185041),(1276,633896030576466285619334987938),(1277,62129655570512),(1278,33551491928950896100589612),(1279,136902083272768),(1280,7584145475),(1281,62129655570480),(1282,67627347927110),(1283,136904970150000),(1284,5192893616363044919269152202686623),(1285,563017031214735420),(1286,436899746557460497),(1287,9002857885867424759941),(1288,9261364506677715837076),(1289,9445872513900345041084),(1290,9224227824150620029087),(1291,846777897163235461),(1292,8117414171977224282260),(1293,9445872513900143747260),(1294,1139548159779283125),(1295,1022420481855627428),(1296,68725987008532),(1297,1022418282630906004),(1298,7674638256169192398983),(1299,60480052568102),(1300,56631627399206),(1301,8855301943827497287845),(1302,1071970524056510609),(1303,6494006103054195196039),(1304,5192876282482411811793592086970527),(1305,9335106449725394895010),(1306,9076870068535266418886),(1307,12953329680),(1308,136902083264576),(1310,32039596730626465721270276),(1311,15772344416),(1313,136902083354688),(1314,4094124070),(1315,8633945523490613641361),(1316,77380144655278989489987729),(1317,68727060865121),(1318,60480052543529),(1319,62129320009769),(1320,123314603042287727034376258),(1321,6510305348),(1322,12684599388),(1323,508967237811044429),(1324,56631627472937),(1325,55528558764037),(1326,8389484636),(1327,60480052568105),(1328,125359158239364),(1329,9224227824150620053663),(1330,56628137549862),(1331,1117025213370474616),(1332,5838635016),(1333,864779649812004880),(1334,307042983687532610109160570929),(1335,262474420603605160077153058820),(1336,5570543638),(1337,37480611392548597437677612),(1338,6912761897),(1339,7584178224),(1341,563012082607079492),(1342,7932901679850289528979),(1343,118209647992979),(1344,1783483733065171010),(1345,549493036850651186),(1346,1108003719927611415),(1347,1153060608599883817),(1348,34088216174613),(1349,1153054011731837104),(1350,5838782483),(1351,68727664689229),(1352,59929558360084),(1353,745492),(1354,1824016129711505474),(1355,9076883579334148350118),(1356,1139547611097309365),(1357,53331481591825),(1358,62127776325680),(1359,74960485212607560323203220),(1360,8187830325),(1361,9999892548),(1362,15053043121985788936258),(1363,4160929811),(1364,507923),(1365,62129320009798),(1366,9445602264933327085744),(1367,401455),(1368,936845490254913669),(1369,508967238280945697),(1370,16912310332),(1371,7637744768020833730696),(1372,252559716987521837668862312452),(1373,70730204146703035830247557),(1374,6494033124651959435400),(1375,53199119357156548477517959),(1376,68727060865084),(1377,7584178256),(1378,136353804124257),(1379,14314961665113761153068),(1380,8892384591956164354210),(1381,67076786634811),(1382,1098981675520925859),(1383,563012082607071268),(1384,262470492037476332790708486148),(1385,9261364504478491115668),(1386,9150553421901131186296),(1387,68725651284027),(1388,8187682863),(1389,1108003719926571031),(1390,9335137994716412084412),(1391,277330607695589446404865884176),(1392,74357498235999620187865238),(1393,1098984424299995299),(1394,4949472500775113761823840770670740),(1395,277330608654923736974124138512),(1396,8892375587506359509128),(1397,445890451258810405),(1398,74357498236005667501834374),(1399,7181475876),(1400,9335151479123860553876),(1401,56629546868774),(1402,56628070391844),(1403,3288719382),(1404,549493036112388155),(1405,56629009989679),(1406,56631425687559),(1408,68725651152941),(1409,9335178535360133865660),(1410,56631627227183),(1411,32040113275489326943715334),(1412,2751725573),(1413,59380540940324),(1414,32040260876464610472935428),(1415,6913015887),(1416,59380540940356),(1417,55531578957860),(1418,68727060881470),(1419,76473708540476500770848916),(1420,77380587498735597255950484),(1421,72845455265533977341075596),(1422,1153054010859167904),(1423,53198639737299335484866695),(1425,184668476852469765),(1426,7449493542),(1427,62127776063527),(1428,56629211316271),(1429,56628204453895),(1430,2150190453584585924434242635448324),(1431,56631426162767),(1432,59380406329385),(1433,35738154803217),(1434,10773389459995748507652),(1435,1157563659343888481),(1436,6778748933),(1437,62265583384414002768642182),(1438,66800826099900788803485832),(1439,563012083211083824),(1440,1153054010859290784),(1441,77380144830940816776732848),(1442,123159664984104),(1443,57430433512784046031290513),(1444,508966138030718993),(1445,62128917282833),(1446,604184865318294815096062640276),(1447,2515298598550835422096582739853378),(1448,76473782561666368001245357),(1449,73753367372096930460377261),(1450,9445854496202495418552),(1451,1108003719121911891),(1452,9003074085041173471396),(1453,633896029395852148003835232401),(1454,1121526065091354820),(1455,1121523316177797229),(1456,815243901531111464),(1457,77379886400858657276551313),(1458,9445854496202428293304),(1459,4746561749540568281227065086435473),(1460,9445818463007429894320),(1461,563000535318634528),(1462,563017029805154349),(1463,18777495625973433720823837405930176548),(1464,9335174032860353716408),(1465,8302025731202339782804),(1466,4362567728),(1467,4362485782),(1468,8449437547608159887508),(1469,68726054076466),(1471,53330676203540),(1472,9003056070092773687460),(1473,76473782561670216290934816),(1474,9335137992517052792977),(1475,9076870068535266394319),(1476,53881573187643),(1477,1071984270166909094),(1478,1071984270166999255),(1479,7382482966),(1480,5839020054),(1481,8449437547607555735699),(1482,722987208006830026910370693124),(1483,9335178535360133562461),(1484,1153060608667254977),(1485,8449478083853298245780),(1486,11878801468),(1488,9187347846801680384148),(1489,67076786634805),(1490,1153045214430625985),(1491,72846340682231216505757832),(1492,9076766473646993825927),(1493,76473561187228334476247204),(1494,4362510358),(1495,77380144857964063808102545),(1496,11207688214),(1497,5839003701),(1498,1135039063399170237),(1499,1126023616599310490),(1500,8892253978219376681096),(1501,9445854497302006735029),(1502,9445818463007429746864),(1503,103908211408928),(1504,8449437547608159846548),(1505,75564874335441879278280851),(1506,5838905376),(1507,131957436039345),(1508,32039744295566358048260140),(1509,45085144285189),(1510,5839044630),(1511,4027015221),(1512,32039854985043497655459884),(1513,262463237744553761983627837444),(1514,1139543212715376833),(1515,68725986852924),(1516,1053966022494265479),(1518,152464114477142015958780054190553332850734),(1519,563000534513369133),(1520,8412679160296561352741),(1521,1008926177124515936),(1522,262470492037476332790507159556),(1523,9445602264933595480209),(1525,60480052158502),(1526,130298906689572),(1527,22542136016913),(1528,60480052051990),(1529,42540427933790804778689814218281549996),(1530,3557154854),(1531,9335097462319832539309),(1532,6912647215),(1533,454892702778335252),(1534,1067474069577007252),(1535,9445800424966601416864),(1536,37782842991578438863134773),(1537,7584186447),(1538,14610298741270619193410),(1539,13503521126143398363185),(1540,1058472364658794558),(1541,5838979122),(1542,5838979125),(1543,16712032352),(1544,782415888261715268831107514412),(1545,454914143456403476),(1546,5192891140786378268899747990110256),(1548,1153050709840371805),(1549,1153060609539793084),(1550,9076838533990616129671),(1552,262474119257666047147430658054),(1556,26391030841361),(1557,56628070391816),(1558,56629010014249),(1559,56628070391825),(1560,53332488618001),(1561,9003096605238199337156),(1562,3556950024),(1563,68725986951185),(1565,2150158270771006140764223281709060)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693847,get4 s2693847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158c06e80f9079d 0xc0c3e1862b02b6 0xb540b180fd0602 0x25241cf831b0686) (w 0x7d41c7838316ea 0x168c0e081d903f2 0x169411b82330fea 0x1442081eb050a)) (q (w 0x7e6538896c83d7 0x21d41c1874b820e 0x15942b3865b07ce 0x21042d285a303d6) (w 0x18ac58141eb800a 0xd340e088ab0aca 0x169c1cd89650686 0xa142d285a10b46))) (q (q (w 0x7ac41580051082 0x1442083830c1e 0x2ca448441eb8762 0x19c421e8247165e) (w 0x181436f86210c3a 0x165c2ec88c91406 0x7ac44c828510b6 0xec600288410706)) (q (w 0x228c16581650f45 0xec65ba839f0762 0x1442082850706 0x1f4e079892e8c1f) (w 0x3cc25f47f587aa 0x223c32a84289067 0x24be261831a8853 0xa40d2493f9452)))) (q (q (q (w 0x90c12385389477 0x29c626788749483 0x29e61a2834b0e29 0x26020fdc1fb1155) (w 0x263c540498189de 0x2c8624e861095ff 0x10ce00284331081 0x2bce0e48af31291)) (q (w 0x118c1f586cf0e79 0x11401082df0986 0x2bcc0f6831b0d46 0x7241c18c2b1292) (w 0x184435588ab0cd6 0x16842d18883093e 0xb44167828510b6 0x183c4098233045a))) (q (q (w 0x1442081eb1132 0x13bc0fd42cf8866 0x1be44d841fb89ca 0x19b427586808867) (w 0x24fe0e4893e893f 0x8b416885f7140d 0x165416780050466 0xf9c5794b7d859e)) (q (w 0x204c42081eb1132 0x18ec1814b9f800a 0x18c41814bdb8c56 0x6545ed84cb05aa) (w 0x30b40f683431056 0xa145cf8b751292 0x72400288410706 0x7ac44c860f1026))))) (q (q (q (q (w 0x2fa60e4831a973f 0x3f45f483b11025 0x7ac44c8285173e 0xec600288410706) (w 0xb3c1d882070651 0x2a4a167c00516fa 0x21c06143b181ce 0xe0c4978af296fb)) (q (w 0x183c409892f8392 0x1442081eb1132 0x1e02002c2cf10ea 0x193416941eb8e2a) (w 0xeb632b83ac859f 0x183e45583711835 0x306a5cfc5011105 0x183c4208383177e))) (q (q (w 0x5a45cf4bbf9156 0x1a3c3078841177e 0x16842d388ab0c96 0x2efe0ce8b0a973f) (w 0x169411985a30759 0x223c2d58bbe875b 0x204c1d68899059e 0xb3e18f83231056)) (q (w 0x22fa60bc9811055 0xc844158c1b869a 0x228c5cf82cf1082 0x16842d180050c26) (w 0x307c1d68c08983f 0x2e7c16788410706 0x168c00286131146 0x19644aa42cf8b42)))) (q (q (q (w 0xf040b887c2875b 0x3cc0fd89ad0686 0x141d68bbb1056 0x7ee607860f059e) (w 0xb3c32583ad0ccd 0x199c3278c168c1f 0xb3c30788ab075a 0x7ee60781fb1082)) (q (w 0x1acc167c50d1105 0xb3a1d6ca7103f6 0x2422167c1fb0d4e 0xb3c538460f8536) (w 0x19661c18b14859f 0x1af430a84710a41 0x168c28b816909de 0x21040fd80050b42))) (q (q (w 0x303c16788ab075a 0x204a167ca0703f7 0xb3c52781fb0b2a 0x1624447857d1132) (w 0x16b448441fb83f6 0x3a459642cf8b5e 0x168c54543ad81de 0x228c4aac0050b42)) (q (w 0x29c63ca89b0940f 0x11c424e8c370f45 0x216c2cb8a809517 0x145458614973f) (w 0x472545c5a10b46 0x2a2c4414c0981fe 0x210435688ab0d6a 0x2cd429b4a8b9146)))))) (q (q (q (q (q (w 0x25c3954b358a76 0x28f425d4c0f819a 0x307e16e8314982f 0x296c0b38ad915bd) (w 0xb6c4c780710d86 0x216c2cb89bf05b2 0x16dc2dc8b9f033a 0x19ac0ce8b0b0396)) (q (w 0x2b7e286830e8b6f 0x204c44c85b71056 0x16142c98579111e 0x1ab444188ab1516) (w 0x228c4208a070d6a 0x19f41c88b368b6f 0x2a2e37e81a4940f 0x1dc259bc4eb06ad))) (q (q (w 0x126435d47718d96 0x16842d185930c2a 0x7ec33e8391000a 0x32460786ce973f) (w 0x216c034807100da 0x7ec5034c0f800a 0x308e0ce895a940f 0x404612c0eb023d)) (q (w 0x67c1ed853a984f 0x30e62898742986f 0x204c266892f10e9 0x18542bc88991106) (w 0x2e7c50388830932 0x228c00285a10b46 0x281e45189550b6e 0x1d0c08e80d5131d)))) (q (q (q (w 0x2c2428480f3137e 0x110406ac85b0b2e 0x6744898b0b0396 0x2c3c286830f1056) (w 0x15e444788990a4e 0x16842d186150b0a 0x16dc0b48813000a 0x281c45586ab1106)) (q (w 0x111456841cb9146 0x7c4091804b004a 0xa7c03980b90176 0x14843d184d70a1e) (w 0x165c0e58471093a 0x16dc0b4881310b6 0x281c45586ab1106 0x12e45189551146))) (q (q (w 0x20ac56889bd0851 0x216c2cb80f301e2 0x2264090812309da 0x2e62d185a5171a) (w 0x2ee5688c09131d 0x135c42d85971502 0x1bc03584ed0a1e 0x143c28688750172)) (q (w 0x127429087a309ae 0x168c2c9861508e2 0x47205cc0050b42 0x5a405c41cb8f2a) (w 0x228c45586ab1106 0x2e42c986128173 0x228c2db8a070096 0x12e00285a10b46))))) (q (q (q (q (w 0x20ac0de87f50a91 0x1944581834306ee 0x16942d085a7045a 0x8b61bf86de8173) (w 0x71423f874d0e16 0x2aac51385af08b6 0x181421e80b9111e 0xa842cb85d91406)) (q (w 0x14558804b1026 0x1e8c441849b02c6 0x1445e640b982ca 0x263c607810503e2) (w 0x216c2cb87430846 0x16b42b586068853 0x1cac0668429088b 0x3242898511012e))) (q (q (w 0x14266841310ea 0x223c0258a5b0936 0x2ac402582a10ae6 0x1e8c24d8899000a) (w 0x220c0b187c302ca 0x1fd61bb8b028b6f 0x16842d3865105a6 0x10a46078c2685a7)) (q (w 0x111442d85970846 0x223c52d85130a22 0x133443a85b705a6 0x1424d8ab10172) (w 0x58c02588130542 0x220c3e181650f46 0x169c32987f48173 0x2e413442d38b42)))) (q (q (q (w 0x2e602588130542 0x177c3fb84d71211 0x181c6018681068e 0x165c2d58a0b0c06) (w 0x10a6335897910b6 0x21d4222c65b12ed 0xe6c1a38bc90b6f 0x18142d885df0d42)) (q (w 0x216c2cb85a30c0e 0x12c33589790542 0xe542fc88f08feb 0x148c27289450d02) (w 0x58c33587f508e2 0x12c1508429111e 0xe5460a8898872b 0xa842fb81630852))) (q (q (w 0x1ae4134804b1026 0xe4415080b91156 0x12c40988830bee 0xdc454340b983f6) (w 0x46409d43958d5e 0x71c367413b80e6 0x133443a8c270853 0x108c09d81f110b6)) (q (w 0x180c30387f709ae 0x300c42d859714b6 0x22ac33585ab0d02 0x220c05c8841072a) (w 0x5b209dc8130096 0x1fd619687130de6 0x108c451c6f502d9 0x281e42d859712ab))))))) (q (q (q (q (q (q (w 0x10fc5898aeb14f5 0x300c30086a1140e 0x16ac34084d70546 0x21041ca88ab0cd6) (w 0x23c2503c04b1106 0x17f452dc909065a 0xa5c26b8a070fee 0x216c2cb813b0516)) (q (w 0x16ac3408c031416 0x21041ca88ab0cd6 0x204c02588830172 0x165c2758bd08277) (w 0x19ac3428a0790b6 0x7cc03980a894f7 0x165c27589090486 0x7ca054c43b10b6))) (q (q (w 0xf540ca88ef0232 0x2e342a0854310ea 0x16942d085a30ae6 0x24241a48bce950f) (w 0x195441580f31526 0x16c42ef85dd150e 0x165c30386050b66 0x23c2575c04b10b6)) (q (w 0x1a0c2d985f9140e 0x100c22e866b128a 0x220c42083951156 0x3cc5ca4a078096) (w 0x2a4c37b802b0232 0x165c48486cb06ae 0x46460b4b9590b6 0x98c0f8807100da)))) (q (q (q (w 0x180c2d9867f172a 0x216c2cb86a1065a 0x128c28a41198096 0x2e56173875f0c52) (w 0x2a43a08711065e 0x177c2fc868109ae 0x100c503811911e2 0x1174335885b0b2e)) (q (w 0x22ac447889915d6 0x12c4418841072a 0x2e7e09d88130172 0xe544558119140d) (w 0x16c422e88831082 0x17645018605162a 0x21041ca88ab173e 0x204c02588830172))) (q (q (w 0x228c3b241198276 0x19ac42d89450d06 0x1fd62cb87f49147 0x17ec34084d712a9) (w 0x165c45187f511e2 0xa5c151866b10b6 0x21041ca88ab0516 0x16da4aac04b1106)) (q (w 0x1a022dbc5a30a26 0x2e7e2d88a0789e6 0x22ac33585b712aa 0x223c4418841072a) (w 0x228a2dbc8990096 0x21041ca88ab0fea 0xa5c14582a31106 0x7242ad47f58096))))) (q (q (q (q (w 0x17643fa84611147 0x21041ca88ab162a 0x2e42db804b1106 0x46640981190276) (w 0xb9c3af82810a29 0x135c3a087111212 0x19ac42d8597128a 0x4ee44183951156)) (q (w 0x2a4c38f80f306a5 0x216c2cb89090d96 0xb9c4f286cc8503 0x1364549862901d6) (w 0x2e522dbcb0910b6 0xcbc2db87410e22 0x19ac42d85970502 0x16cc2ec85df0276))) (q (q (w 0x22ac30386050b56 0x220c420804b072a 0x23c42d98a7a8277 0x220c1ca88ab0bf2) (w 0xe2414045b78096 0x17e447885b7065a 0x21041ca88ab0b66 0x14522dbc04b1106)) (q (w 0x2a43af832f1816 0x135c2ef86a10e22 0x16dc34086830c06 0x19ac42d85970276) (w 0x210402583951156 0x117454e40a99106 0x4ec5cf80a88277 0x21041ca88ab0cd6)))) (q (q (q (w 0x2e408c804b1106 0xcb414040a99026 0x133443a428194f6 0x23c414085130b6f) (w 0xa5c14585fb0b62 0x12c42083951156 0x145411288c68feb 0x1c44140875f162a)) (q (w 0x300c34084d709e6 0x19ac42d85970fea 0xa5c14583951156 0x220c420804b0546) (w 0x204c05c81190152 0x2e6169882a8153 0xe14290871514a1 0xd0c1238c1906fe))) (q (q (w 0xe8435f839f0a12 0x216c2cb839102d2 0x7ec02585170bee 0x20ac5e789088233) (w 0x1434302830f0bbe 0x16b428e85090a1e 0x216c2cb852d0b5e 0x176444c42258096)) (q (w 0x1814169ca870503 0x89444786510a3a 0x308c41542258096 0xe56296850d061e) (w 0x23fa3fac3710d2d 0x7b24aac5a706e2 0x91420281f3008e 0x255423c87df12ba)))))) (q (q (q (q (q (w 0xe5444786510a1e 0x165c11285091612 0x2104455804b10b6 0x3cc60942258232) (w 0x1434187882b072b 0x352202c52d0a36 0x3cc0ce812300da 0x143c286830f1056)) (q (w 0x12c29685ad080a 0x181416988fe81ab 0x142428787df08f2 0x91c06a888f0ca2) (w 0x216c2d382250686 0x2f3a06ac8ab0096 0xc3c36f882b065a 0x1424287850d1212))) (q (q (w 0x14b42d6885b0b2e 0x71c4c742258096 0xe1c18c82d39362 0x3c4313861f0d46) (w 0x12fc25c811301d6 0x101642d85970a36 0x110420284430a41 0x14242878225169e)) (q (w 0xa2c14b85fb0bfe 0x204c054885b01aa 0x2cc441540d58096 0x25dc4478225861e) (w 0x226428688750cb6 0x101602585a31406 0x2262112c52d0449 0x168c30085d9088a)))) (q (q (q (w 0xe1c36f45a38096 0x11e42fe89090bff 0x21d4112888f0b46 0xa5c284850f0a1a) (w 0x216c2cb84050516 0x204c05480d50096 0x1484575828081ab 0x271a112c04b0c0a)) (q (w 0x17e43d188f102ea 0x464420822508fa 0x145c33e86b7000a 0x25141a1888f0bee) (w 0x12c2d584ef0f86 0x17ec52d411983f6 0x142428781190516 0x216c2cb84ef128a))) (q (q (w 0x250c02585b10b66 0x204c05480d50cd6 0x356150839a8153 0x46608081050d9d) (w 0x89633783490d05 0x1d3423f42819212 0x168e02681d2880b 0x2f422fec23f1211)) (q (w 0x16041d4474d8b66 0x23cc32a85488753 0xa6c1cd4813911e 0x9043004943869e) (w 0xea632d83a892ab 0xea443a49779132 0x3cc05c43a99132 0x1cfc3ac84f48173))))) (q (q (q (q (w 0x165c28985110eb3 0x23bc467843f10b6 0x2e645588830172 0x16da44cc43f0eb1) (w 0x263a05cc8830172 0x48407580f10092 0x301408388c712da 0x16de42d85970946)) (q (w 0x169c32986bf0d21 0xe4428b85f70b42 0x7ec1c1839d0686 0x7a2441c1690096) (w 0x25944598123009a 0x218c41580f305ae 0xe7c554829b1106 0x12c42d81690706))) (q (q (w 0x30409e815883d3 0x1cac04b8077021e 0xc7453f8697116e 0x142d085a70ca6) (w 0xc5a395c3710152 0x2a045e888838f2a 0x271e287885b0b2e 0x16942d086510a91)) (q (w 0x223c1eb89c694b7 0x90c1ea802d14b6 0xb5c54984bf032a 0x20ac07988bf11f2) (w 0x1e8c28688750e56 0x58c0b3851b0f86 0x22ac05c81e91082 0x5c439587a2911f)))) (q (q (q (w 0x139429087c308fa 0x169c32989f50d2e 0x12c45585a10466 0x90c01089c68b4f) (w 0x23e416b8a930246 0x169c41580f3117e 0x223c01985b710ea 0x2e445581e91082)) (q (w 0x11c2b040b98096 0x148a0f4c1070092 0x30ec18d45618936 0x19ac1c18511151e) (w 0x128c05c885b0b2e 0x3c40758461020e 0x16ac1ea88128b4f 0x8cc26b849f06ae))) (q (q (w 0x2a42d285a1046e 0x25b22d0c04b0172 0x276a2d2c4a30b4e 0x654479837b0b56) (w 0xc741b48301076e 0x8cc07385a51082 0x2e40548005046e 0x8ce08381630096)) (q (w 0xb7c06c8333024d 0x108c37586cf1552 0x13cc0f4802301b3 0x8cc47788cf14d2) (w 0x165c083896d08c2 0x2e42d084a310b6 0x69429f412790ea 0x9ac58087128467)))))))) (q (q (q (q (q (q (q (w 0x1804303866f1196 0x100c2d88a8f09e6 0x7a4366898f0e86 0x41c4b6812108c2) (w 0x216c2cb80eb01e2 0x2e441585a10946 0x263c61c42378096 0x13cc08081050046)) (q (w 0x23bc467811d0246 0x165c2d08127046e 0x20ac05c887510b6 0x8de3858702824f) (w 0x16c4340843b0c01 0xccc4cb8bd08667 0x144c288843b8d42 0x2e442d85970cd6))) (q (q (w 0x21d40938c0d0096 0x8de11b81d2824f 0x2ab2093ca3f024d 0xdec1c18841063a) (w 0x19f435b80a9000a 0x17dc0fd85170172 0x2c544bb40058096 0x2a42868875000a)) (q (w 0x1602580b9024e 0x7ee1c2837f0e25 0x19ac284850f0875 0x12c05c885b0b2e) (w 0x16002882b024e 0x2a42868b150751 0x49c02580b9000a 0x12e50288c8800b)))) (q (q (q (w 0x2e62054c4a3151d 0x155a05cc6af0a02 0x1c7c1aa41278c3a 0x13c4506437f8d96) (w 0x98c13585568753 0x25940f182ee8877 0xe2436545978736 0x181a2d0c3550e3e)) (q (w 0x19442a145a5848e 0x16de07a898e8b4f 0x1cae0368105023d 0x1e8e024805103e1) (w 0x59443147c387da 0x20ae1f484c49027 0xd5a420c1190d9e 0xddc509485b89ae))) (q (q (w 0x106425c48758d56 0x1aac5a0441987ae 0x1d2455c173111f 0x1d7427a48cb82ca) (w 0xf1426281191526 0x128c25d84bd087e 0x105424c84d291e7 0x271e36d807492ef)) (q (w 0x1e8c26249db8846 0x108a3d1c1190d9e 0x140418849f58a22 0x5cc3d7431186ee) (w 0xc461c8865d0622 0x2f92502c5b90d05 0x72452f8a8d0b36 0x7945778710941b))))) (q (q (q (q (w 0x2fc1f68a8d0e6e 0x10fc1ed81e9141a 0x12ec25e8a691526 0x128c4b684610132) (w 0x24fe1c1893e941b 0x3ac0788461017d 0xc6c1cb81f0947f 0x28fc4f281c700da)) (q (w 0x25b404c8a0d127e 0x276a1cbc1070946 0x10fc1ed816503d2 0x12f44638a691526) (w 0x25b423080990976 0xe04537493f8946 0xb7440c80d716da 0x136c40586290622))) (q (q (w 0x263c2118c0509ae 0x149c1f488410832 0x25b423080990a5a 0x3c407381070946) (w 0xe5c408893f01d6 0xc4604c80be81af 0x3c4251896d08c2 0xe5c408893f01d6)) (q (w 0x14449c40d781ae 0x41c4b680d7072f 0x118438640d78946 0x2a4c27a88f30eaa) (w 0x128c25d84bd087e 0x47408c841c8eab 0x128c25d851b0a16 0x24e6036811e91e7)))) (q (q (q (w 0x1b4262805103dd 0x10645e44105820a 0xb740f8819904be 0x1b4082831b0c4a) (w 0x239c51f81c70216 0x41c251896d141a 0x194c34088a880db 0x12dc1b482d50612)) (q (w 0x1a7441f8629032a 0x16642cf859d15de 0x26450680e700da 0x36234ec0d70946) (w 0x2a4c21f83db03d2 0x118425d84bd14d2 0x36608384a312da 0x149c420841913e9))) (q (q (w 0x25b42308811100a 0x2d044b441e98946 0x239e0bf86af0a02 0x281249fc4c1168a) (w 0x276e2888bd11482 0x14431086250636 0x25b423080bf0216 0x7a449f88190946)) (q (w 0x36407380f101d6 0x14b408388051022 0xda449f88190f9e 0x204440180d901ce) (w 0x14b406b869d100a 0x1dbc03c87ee81af 0x1a7608089d883d3 0x27623f7c66f0d05)))))) (q (q (q (q (q (w 0x406080893f878a 0x16144fac6011141 0x126c3a7841508fe 0x223444087a10e5e) (w 0x25741ee85990b36 0x1a403880730a36 0x47c08e83e708c2 0xf1421f8107098a)) (q (w 0x12ec25e8a9307aa 0x1eea23fc0d70946 0x4123a7c17102fe 0x1bfc3d186cf0352) (w 0x126c13981e88dff 0x24c3b782391256 0x6e417082e3025a 0xc140a3814d0376))) (q (q (w 0x19541bb8173162e 0x1f543d98839108e 0x2fa3d1c0051076 0xe0c497831b038e) (w 0x10dc27987a3147f 0x197419484e501ce 0x41c5c884c508c2 0x35c23f80f101d6)) (q (w 0xe0c3514a5b8946 0x167c2cd883f14bf 0x13142308a5b0846 0x3ac0838b910dfe) (w 0xba406b847f01e2 0x2fa52dc4d70946 0x10744f2883f125e 0x3ac37f8a5b0a36)))) (q (q (q (w 0xba406b847f01e2 0x41c26284611722 0x14043d14a5b8946 0x10dc220896f108e) (w 0x20fc32e85110846 0x39c32e83291072 0x2e4437f84c508c2 0x11fc07880eb020e)) (q (w 0x296c25c82e901ae 0x2e4451f47a38946 0x1e8c25184c508c2 0x11fc07880eb020e) (w 0x4140d487c28f47 0x1c9436086fb07d2 0x1bee37f873d0e3e 0x72461581a903dd))) (q (q (w 0x1e8e28687a28f87 0x28fe43e88e71129 0x167c111821b1821 0x86e3ae842309ea) (w 0x41608589c50209 0xc6c18c86a117d5 0x195408280bf0392 0x13cc082c369147e)) (q (w 0x1d941c886fb0436 0x1bfc262846109ae 0x39c25182e91722 0x41210dc0f101d6) (w 0x11841ee844112de 0x2e4437f8733098a 0x86c25184b905d2 0x41607880eb01ce))))) (q (q (q (q (w 0x6a60f781a903e1 0x41c3d1850d0209 0x2762082c0d708fe 0x8c4ec421b887e) (w 0x1184011895c8447 0x48a23fc4c5023e 0x23cc28d86fb8046 0x1cce25184bd0976)) (q (w 0x35c549810708fd 0x12f421f8811100a 0x1e8e08284a30976 0x11fa479c12b02ad) (w 0x12ec25e843f1526 0x276608389c58946 0x140445589fb1029 0x22ae05f896f1032))) (q (q (w 0x2044402851112b9 0x154c18d4a3f88c2 0x2fc1c18b8f14b7 0x1314402839708c2) (w 0x3ac07888030946 0x2fe08281070f46 0x128c26280f1147d 0x4143d180d7020e)) (q (w 0x4a40dd876a872f 0x42c16a87af0612 0x2dcc21186cf0086 0xe5c25c84e509ae) (w 0x3ac0788811100a 0x41c25184c508c2 0x19543d180e706d2 0x202c05f80d7101a)))) (q (q (q (w 0x20144554397820a 0x22ae3d7880b08c2 0x18d450e896f1031 0x203c295857315da) (w 0x22ac1f3804307d2 0x3c425b84390882 0x41c25184c501d6 0x2fc40580d7101a)) (q (w 0xfa61cb81050f46 0x148c0dd849b0125 0x2e43578b1917fa 0x1394279814d1032) (w 0xe5c21b83e90972 0x2034251880b02fe 0x2fc1b480e701ae 0x41446081050f46))) (q (q (w 0x19fc17a40bf8982 0x20a4080847e81af 0x18a2080c3c50e56 0x88c2cf859d05b6) (w 0x1a72082c11f138a 0x40408283c50e56 0x10fc1e28a930e56 0x283425184bb097a)) (q (w 0xdc44734101817e 0x20a440e806c820b 0x71c1f6406d81e6 0x1cf41c1892f0636) (w 0x128c4b68461020e 0x3cc40e806d0dfe 0x108a111c4a301d6 0x1444289866b0152))))))) (q (q (q (q (q (q (w 0x3cc111881a872f 0x24a111c101017e 0x19d4241849b001e 0x148c0a682570b96) (w 0x2e41b886510d26 0x140bf86af0a02 0xfa41cb883087d3 0x1b441286ff0446)) (q (w 0x3ac40e88291046 0x128c08080e701e6 0x1c4534406d817e 0x1b6286806d01e2) (w 0x4061a581a105e9 0x1d52111c0491195 0xfb416d852716f6 0x131408f80490d9e))) (q (q (w 0x108c3a181190e72 0x2a4c25d843f0a26 0x128c07984bd07b6 0x2fc4008811100a) (w 0x204440289d900da 0x2fc036880101e6 0x201440880f30e66 0x2fe05f806d1002)) (q (w 0x1c4a16dc34f1409 0x161430d447f85ba 0x1cec173469d8b82 0x1fba37fc3ed0c52) (w 0x1abc1e04733868e 0x7c591475586d6 0x7c01481f28f47 0x167c2ce86288fdf)))) (q (q (q (w 0x116c23186009157 0xa2614489b088b7 0x118e2cc896f1151 0x152a465c19b11f1) (w 0x15222a5c2d7032e 0x6742a548e78b9a 0x271604b80668a97 0x26c2173c2e70c51)) (q (w 0x1d0a502c2970516 0xa22506c4f309d6 0x140441c4289852a 0x12ec10d84bc947f) (w 0x232e07a88ca8437 0x29be35586ad1071 0x1d6253dc4410c0d 0xdc12841838306))) (q (q (w 0x4ec26b818284a3 0x294453d84228307 0x2a1e0fd86de94f7 0xb9e34d85d905cd) (w 0xac54ec09912b9 0x2bae2b78540955b 0x6f2084c109154d 0x14ac5754aa78b9a)) (q (w 0x8e6002823895d7 0x25fa46ec00511b9 0x14306497f800a 0x259e00289668c1b) (w 0x255a4dbc005136d 0x144da4957800a 0x275600289d4936b 0x28224bac00512e9))))) (q (q (q (q (w 0x144fb4a09800a 0x28c60028a3093ef 0x3a519c0051465 0x14185400f800a) (w 0x246600289188617 0x52523c005148d 0x1400c4015800a 0x79e00281e68033)) (q (w 0x2aea1b1c00506c5 0x145644abb800a 0x21600280849593 0x2d8a580c00516cd) (w 0x145ad4b17800a 0x23de00288f69633 0x14c2591c00517b1 0x1448d4531800a))) (q (q (w 0x27e600289f89237 0x2b2a002c005134d 0xda450449a78cde 0xa141db4acb8d6a) (w 0x2d1600787d89663 0x1742563c6cb158d 0x543c34b5b97fa 0x1b25b1c00f0032)) (q (w 0x5c4421406d83c2 0x29ae0b88a6a96cf 0x2db61b4817f11f5 0x28c25b9c2d70215) (w 0x28c635a82c906ce 0x2d125bdc6551699 0x2e4600c8b45802a 0x6440c68bc10fd1)))) (q (q (q (w 0x212e1ea884a972b 0x2e6607381051045 0x2e7e46e88f7076d 0x2f0600780190ed5) (w 0x24643c5867717e5 0x23ec15787dd11ee 0x1d56329836b0eaa 0x210247ac62b11e9)) (q (w 0x23ee251882701d6 0x2dea020c0870081 0x2d325bdc1b30b1a 0x15d45c04b4d8b1a) (w 0x2f662a881d2979b 0x2f961a2834b0e25 0x15125f5c0f31045 0xc1a5f9c5870b82))) (q (q (w 0x1742602c191031a 0x1a5c0448c098116 0x164c5b44c0b829a 0x2416482820e96d3) (w 0x303e16585930425 0x2f32608c3470739 0x30260ac6550366 0x1ac0904c17813a)) (q (w 0xacc15f82389833 0x36606c89d89847 0x2244ecc12b0471 0x309e4b3814d028e) (w 0x30e60b9817f0f65 0x12f25eccbd90c51 0x6cc6054c3b887e 0xddc18283010c82)))))) (q (q (q (q (q (w 0x18cc50a4c3d8ca6 0x310627d892a987f 0x19e0ea80a300cd 0x10525a6c1b31699) (w 0x19142a14c4380f6 0x311e09487d8988b 0x312624c85930c31 0xe7a5e0c0151781)) (q (w 0x74a625c381051e 0x6545f64c4d84c6 0x24c32088fc97db 0x5341828c3d0356) (w 0x23f645b86530602 0x1974260851709a5 0x14bc57c8352987b 0x25bc4a283dd0b72))) (q (q (w 0xe5a57cc66b0972 0x4ac47b41198232 0x51c5cd83b70f7a 0xdec4ed8b9506d2) (w 0x189457c831b09ca 0x1d3c367810b00a2 0x41c4b680eb01e2 0x39c61e80bf0946)) (q (w 0x1cb43a08727072e 0x2a428980990e1a 0x20ea5cac5110cd6 0x189418d89db16f2) (w 0x1b3c085805105aa 0x41c4b680eb01e2 0x39c04c8397172a 0x2a428980bf0946)))) (q (q (q (w 0x16c0ad4b798cd6 0x4ac5cf4b9582ba 0x2e7c46e8b94973f 0x12f41e280d8972b) (w 0x51a5bcc4a316f2 0x17a44164c4f973e 0xd7434180050b66 0x8ec627834313aa)) (q (w 0x1604272831b17a2 0x131402883e715f2 0x3c447d81190d9e 0x2fc25180e701d6) (w 0x208c0bc83970fa2 0x1c9c40d87b1187a 0x2074386872d0e82 0x144433580a90a26))) (q (q (w 0x2de440e80d916f2 0x150c1a189588233 0x19540d9852b0612 0x18942c089db1076) (w 0x42c41e831b05aa 0x3c4367884100a2 0x41c4b680e701d6 0x144c251831d01b2)) (q (w 0x2641cb866b0152 0x17b4047800e8217 0x4a411c80050fb2 0x5340a3812b025a) (w 0x16cc416435d8fa2 0xd0c1d586831682 0x13945e8823b06ba 0x14457c831b0b02))))) (q (q (q (q (w 0xf9c36788fb0086 0x25b407380eb01e2 0x1ec40bc80d9020e 0x1cb408588231036) (w 0x1d0438683970e4e 0x19ac05481190132 0x144461e80bf0946 0xb1c049410b8a26)) (q (w 0x313c0a183b708a6 0x1f2208ccb9f11ba 0x6c408c87bb020a 0x2e6c180818d0356) (w 0xd7607383690e9e 0x30e4320887511f9 0x194c1bb8a3f060a 0x39c1ae8839108e))) (q (q (w 0xeae357875486bb 0x42c1ae809901b1 0x2e621aec0bf187a 0x36441180e707d2) (w 0x20743aac81b1062 0xd760858c3d06ba 0x7fc049848b0191 0xe245ec448b8356)) (q (w 0x210618b83190d3e 0xb5418488d10915 0x10dc00a80a51082 0x1b3c36284230e06) (w 0xc7404c876f0086 0xc5c1bd815e8917 0x3c11c82d5014e 0x23c04681110612)))) (q (q (q (w 0x4a424580090362 0x5340a3812b025a 0x194c1bb8a3f1872 0x1ecc07380eb01e2) (w 0x36441c87d5108e 0x130418e810713ae 0x144c288806d0946 0xd7404c87550132)) (q (w 0x23661e80bf0216 0x85205fc6b516d9 0x6cc3c5858d11ee 0x42e33b823881b3) (w 0xeaa1aec2bb11b9 0x60a245c653159a 0xf642df84b90536 0x1b143858781072e))) (q (q (w 0x74c38187090e22 0x154c13382dd00a2 0x13145c783170636 0x3c436741838946) (w 0x1b40c143d981d6 0x26428985110a1a 0x23408383830212 0x4262c68544811b)) (q (w 0x10620c1c5df0d45 0x6cc5c044198a4e 0x1a8c603839a8aa7 0x1aac24485228eab) (w 0x23ee2ef860291a3 0xfb24acc243034d 0x1a7c39d86290aa2 0x210418c83170e0e))))))))) (q (q (q (q (q (q (q (q (w 0x412261c5130986 0xfa6073810587d2 0xb5c03684c313ad 0x23604684a316e6) (w 0x29da261cac90779 0x2ad445083431662 0xc740bc83ab1462 0xdec1c18881107e)) (q (w 0x1fcc35187c10a1a 0x234408859b0b3e 0x1b6046882900da 0x1b42ce84a31745) (w 0x2752036c08d0b3e 0xb5c455408d855e 0x1a7e19e85648aa3 0x2b1a420c3d50829))) (q (q (w 0x2b8c3ea48ab848e 0x28c62ca820c93b7 0x2d5251fc6a71425 0x6bc4984ab58afe) (w 0x36c02a811095f3 0x22725aac3010422 0x16044568b6d962a 0x2dce1c1806d0b26)) (q (w 0xacc5bcca0b1159 0xd0c17e89b7041a 0x215c10942fd8ff6 0x4ac06f8b819846) (w 0x303a5ccc7fb03c2 0x51c22980930106 0x27c25cdcb990286 0x2f662d5814709ca)))) (q (q (q (w 0x2c8c20a8a610a45 0x37c088885700c6 0x22b435c8bd9025a 0x6540d582ff1736) (w 0x78417e88b716aa 0xe44335867d0a5a 0x9dc0ae42fd82e6 0x2ec417e4a6184f2)) (q (w 0x3f43e384c116e6 0x46217ec06d0706 0xda445b81ab05fe 0x23745cf834097b3) (w 0x18410582bb11ee 0xc0406d811110ae 0x7841b48bd9116e 0x2384319862d0ff6))) (q (q (w 0x130428b82fd108a 0x48217ec06d0f8e 0x1a43fe834182ca 0x7844db82b30426) (w 0x113c1f24bd98ff6 0x215c0318415089f 0x6ac5cd80db0222 0x2f6445b8b551732)) (q (w 0x5cc07e81e10932 0xa943fe821280c7 0x2f225aac1e1050a 0xd1c1a785df140e) (w 0x16ac5aa8a0b167e 0x130404c8063115a 0x1b43e3866b0a5a 0xc1453089b680c7))))) (q (q (q (q (w 0x44417180db01be 0x5cc5b9806300c2 0x130417e87c70ff6 0x244408c406380da) (w 0x2e5217ec369116e 0x44442b806111ca 0xda417e88b701b6 0x1b43fd81e10982)) (q (w 0x221c031884511c2 0x18e03687c70a1a 0x2de2472c4f910a5 0x57a488c34317b2) (w 0x26dc488827904ee 0x4a45c049118ff6 0x281e3fd81e10256 0xc0410880f710ad))) (q (q (w 0x214a530c8b703c2 0x219c22984f9014a 0xbfc0728143028e 0x25da052c1730c62) (w 0x215c433805f089e 0xb84052830501ee 0x5640ad827d071e 0x22dc0b981e1140e)) (q (w 0x1f3c48440a594c2 0xd1c1a785df04fb 0x22b45aa8a0b167e 0x14b42608099014a) (w 0x244428985110722 0x19ac3e38173020e 0x41c5b98bb100da 0x143444340a58706)))) (q (q (q (w 0x18c03680a505ff 0x2960b88b9480c7 0xedc2f2837b16d9 0x2fc45680a50576) (w 0x3dc433850d110e 0xda40b888b705fa 0x18c42287c70ff6 0xaf4050406380da)) (q (w 0x1bc4c740a58936 0x113e5c288b0817f 0xac40618c090a61 0x219c05280a1012e) (w 0x126c22788fd01ee 0x22dc0b287a70ffa 0x14b43fd81e106ee 0x58c03688b111aa))) (q (q (w 0x296272806d110e 0x113e0b9888f1161 0x231a229c3d70eb1 0x5cc22788fd01ce) (w 0x139444388b106ee 0x12ea052c06d014a 0x113c47e853181ce 0x294280837702e6)) (q (w 0x1b445884a3110e 0x1b43e340a58a1a 0x5fc1d540a5814a 0xeae42287fb110e) (w 0xeaa447c0c90f4d 0x18c05288b10a1a 0x1b1c106406380da 0x2963fd89b70566)))))) (q (q (q (q (q (w 0x854106805710cd 0xc0445b8c2301ee 0x1fec2c380a50f56 0x174c2a240a58366) (w 0x148c247840f0812 0x19f435c87c702e6 0x6cc1b983ab8722 0xb545bb46c7910e)) (q (w 0x29436388fd8606 0x224c0d9865509ca 0x295447e40a580da 0x224c0d98655014a) (w 0x18c286810700da 0x78442b80d8814b 0xc0407b88b70ff6 0x2afa363c1b306d2))) (q (q (w 0x1b1c44948fd80ee 0x294422806300da 0x2ddc42240a580da 0xc0c16a86410e8e) (w 0x224c32a850106ee 0x22c403688930366 0x161c2a146c780da 0xb5418147478b82)) (q (w 0x25de2e682389223 0x1b1e03686c705fd 0x1b1a503c9310471 0x18e03180a5020e) (w 0x281a052c5810f69 0x9bc1bb87ab143e 0x84a363c211042a 0x175c2b247ab8562)))) (q (q (q (w 0x24a436347b58d46 0xc3458a46c78366 0x159a494c629144e 0x2b6447d4a0784ea) (w 0x29861ec842294ab 0x47408f822312d9 0xddc5084223820e 0x24ce32780e71266)) (q (w 0x18a508c23d0c05 0x1ec0524abf89a2 0xfcc2428c42814b 0x1d2420387ca87e7) (w 0xb840d58238880f 0x26dc3a4c3050602 0x101e32b84068f97 0x128c41583d9072d))) (q (q (w 0x101c35e4397820e 0x1f2c1cb887f156a 0x1f94444864f01ce 0xfe43058566872f) (w 0x12f2203c1d90bca 0x1b5c305c22307b6 0x78425d84a3141a 0x21f41cb84a30a26)) (q (w 0xe5e1c8850d1112 0x1e5c03d84ad1729 0xda417e88b701ee 0x1f9441c87bb0e9e) (w 0x26428683970b2a 0x23f21cbcabf00c6 0x13bc25d44ad857a 0x2d56094815c91fb))))) (q (q (q (q (w 0xddc5b6c9e70609 0x39c32781070706 0x1d641eb84bc96e7 0x12ec43e867d0946) (w 0x26425185130a22 0x2de40b488c696f3 0x2fb43484b7396e6 0x21fc31a8bdb0a4e)) (q (w 0x20e455a866706d6 0x1434327887d11ae 0x165455f839716e6 0xf7c5da439780c6) (w 0x103430648d78a86 0x6cc5a68a230c1b 0x2afe2ca89250c9e 0x176e2ed81cf0aad))) (q (q (w 0x2afa42cc5b110b1 0x6cc32783070c76 0xc644db8910860f 0x1ec10881c103aa) (w 0x41c07b80f90f2e 0x1654327850d0fca 0x18c18384d10366 0x3dc5c94307872e)) (q (w 0x204268850d0f2e 0xe5c18386c700f6 0x62031c0630b2a 0x181a183c4f909fe) (w 0x13444174911854a 0x2d360318abf80da 0x2d345b9c50d1045 0xdc440d406380c6)))) (q (q (q (w 0x1b5c1ec860a969b 0x20ac2798a0d0846 0x88a305c4a3020e 0xf6c21186db07b2) (w 0x144c30584b907ae 0x128c083882b0a22 0x214c2f58c488c17 0x19d42e38c230472)) (q (w 0x1fec34986950cee 0x1aac2c98499126a 0x22c41bb85010db7 0x211404c860b11aa) (w 0xc8403681e1063a 0x99c351460b80c6 0xd3c33f8232926b 0x8cc1c187548467))) (q (q (w 0x12f4335851301e2 0x12dc11142338946 0x1be43bf823307b6 0x13cc50687410dae) (w 0x88e28885130946 0x235445883770db5 0x182c2fb84e50446 0x1b4190831d108a)) (q (w 0x88e04c806303c2 0x1a8c2df81cd0635 0x19ac2fb8383020e 0x108c3a083d90efe) (w 0x128c25c84bb07ae 0x211428885130132 0x18c190806d063a 0x22c4280844e8467))))))) (q (q (q (q (q (q (w 0x1f1c30582230466 0x88e031832100da 0x11c424d89110f4d 0x16ac35c81730a46) (w 0x1b445688450cfa 0x19045ad8b028467 0x654589444f8612 0x10dc27280e7089e)) (q (w 0x128c3ac8173097a 0x22c446a88871126 0x22c41bb845300da 0x1f1c04c84e50466) (w 0x88c18e85110a26 0xc840368893110e 0x128c25c423380c6 0x6c4047844e88a7))) (q (q (w 0x51c021812910ce 0x5cc07383d9029a 0xf5c21184bb0a02 0xddc25c88930946) (w 0x8cc4e988d51162 0x144c2888223115a 0x224c04c84a30f8e 0x1b40318321110e)) (q (w 0x181c22f86028447 0x88e28682228467 0x1417183610611 0x100430485c510ce) (w 0x14ac2a9854307c6 0x2d04021882b113a 0x1f1c5068173131e 0x195408384a30a26)))) (q (q (q (w 0x3ac07384e50366 0xc842c3806d01e2 0xc245fe8c44800b 0xeac3e3837302e6) (w 0x142c6844f8caa 0xc7442281b301ce 0x13940368321110e 0x1e9c3fe8ba6800b)) (q (w 0x594463455383c2 0x154e0d985870aa6 0x27a42dfc5671139 0x219c29181cf00be) (w 0x89c11d81730e2a 0x1f1c21180f701f2 0x144c22786b90756 0x1394422867d0132))) (q (q (w 0x16340e084eb09e6 0xc5c0e082dd0aa6 0x41c04c80050636 0x221c18e88450366) (w 0x21141c1806d0642 0x160368321063a 0x59414287fd041d 0x17e0f0839d0736)) (q (w 0x3221d5c1730f8d 0x17a104c209040e 0xc5c0e082d5076a 0x16340d986550636) (w 0x211408384a30a62 0x141c18321063a 0x1b4190831d108a 0x19141da8688800b))))) (q (q (q (q (w 0xf544ae85470882 0x3c4285858d0972 0x13bc28388fd01ce 0x14b404c84a3000a) (w 0xe2002c1b30caa 0x754107814d0562 0x1f1c433885702e6 0x24c42a3823907c6)) (q (w 0xc2432282e105c6 0x78407383770a02 0x16340d986550ff6 0x1d6421f88ee8073) (w 0x221c01c84d70a26 0xe4467806d1162 0x143403688871162 0x2641908223000a))) (q (q (w 0x11c55c400580c6 0x1455f88228073 0x17e2688822800b 0x14340024063905e) (w 0x88e27f88e4800b 0x2d121dac1b317b5 0x2372227c4f9060e 0x1a441dd85078b9a)) (q (w 0x14c614788fa8a17 0x122a9c5d70acd 0xd3449e46099766 0x84413781de8c17) (w 0xa1430246db842a 0x13cc27589089057 0x233e29984bc90af 0x3cc25186291356)))) (q (q (q (w 0x12f246ac66b05ae 0x1bdc0d388e5805a 0x30344d583890d96 0x22fc1a4835111aa) (w 0x140f084a301e6 0x235446c88b091ab 0x16ea488c60900da 0xf545af47718ee2)) (q (w 0x2446286891092bb 0x235603688d51161 0x19343334abf89a2 0x18244f94b458b16) (w 0x63c10649f3957e 0x1d3c1dd4abf831a 0x22fc1a18c0d06f6 0x23544f983231222))) (q (q (w 0x154a46ac50d000a 0xc4c513491187ce 0xbcc472821a93e7 0x218e0b588628437) (w 0x2272472c09f0191 0x10cc0d345538aa6 0x211435782fe8867 0x12f444c84ba96b7)) (q (w 0x128c28985111133 0x3cc4328b5f8cfa 0x1434002806d11aa 0x2e061528b4896f3) (w 0xd944b38c2301c1 0x19ec6118bbc86cb 0x2e662c385c106ca 0xcb45cdc24306fd)))))) (q (q (q (q (q (w 0x19f430488d8974f 0x18262868b7911aa 0x310246ac1290291 0x1d1c3fc48d98a06) (w 0x23741dd4bb5831a 0x25fc1ae83ba97b3 0x1eec1b8835d82e2 0x302630484d10fca)) (q (w 0x143460484d11071 0x302419189fe9813 0x152e0cd854a9813 0x56a607c2711231) (w 0xf9c2624c3991ba 0xde01b8142987b 0xcee2f6846d0675 0x267a620c19d0a71))) (q (q (w 0x59c5f7499f82ce 0x310e46e83bc97df 0xc644d581e5023d 0x3116079810705ae) (w 0x312662284d11015 0x2eec2c4874f0615 0x1aa441187e5063e 0x30242868c4909a2)) (q (w 0x14346048c488617 0xc7c1b58420989f 0x192c51f44218d52 0x10844118a3f86e2) (w 0x58c46344218c6a 0x39c3dd850b118f 0x208c18f836b1742 0x28fc354864b0fca)))) (q (q (q (w 0x302431d86350842 0x27fc627850d0616 0x10864e089ba8617 0xc2c28684d11101) (w 0x26ee0bc8bd88617 0x10524ffc5e70acd 0x2e8602b8a3f87ca 0x285411c4bd98012)) (q (w 0x313e2f386189813 0x19dc4298a671592 0x2b22628c7fb0cea 0x1f1a629c3bd142a) (w 0x28c11c4c5591ba 0x150455385468147 0x6ec2a34aa78ca2 0x1842b44c5787c6))) (q (q (w 0xf7c5de891a80c3 0x150c2a086751592 0x2eae3288baa977b 0x286c33d863d1779) (w 0x2f325dec5c10ca2 0x205a0dac3e3036a 0x5c43e34c5996f2 0x1a7e34f856898b7)) (q (w 0x78462ec2e9064d 0x3032630c30b18bf 0x316c1dd8c6386f6 0x2de262dc30b18c2) (w 0x316c40b830b114a 0x28742694c5b8616 0x31462bc821918a2 0x39c4b4850105fd))))) (q (q (q (q (w 0x31840bf82fe98c3 0x3142630c4c118a2 0x148a628c30b0982 0x3e407b88671646) (w 0x14b409a850112d2 0x3144463850d110e 0x20bc44e852d18c2 0x221a628c30b18b6)) (q (w 0x416073850d020a 0x265413a83f10acd 0x14042e5891910a6 0x15cc3fd81350172) (w 0x31541de850d110e 0x14ac5fb8105118e 0xc2c3fd88930ae6 0x20bc485889d18a2))) (q (q (w 0x2e61b8830b18b6 0x22c42984870141 0x51c0a6812d0252 0x2e41858b5a820b) (w 0x231e1c58a628173 0x1e9c45682a3185d 0x12ec27285611682 0x242e28688870946)) (q (w 0x242a531c5851779 0x143444388e107d2 0xc2c4528c590616 0x2e618580b916b6) (w 0x22fa1f4c4990d39 0x2e234ec9ab12b2 0x19ec56440b980da 0x25661f889fe9217)))) (q (q (q (w 0x25824ffc0fd02c1 0x1214627496187be 0x2e4036884496b7 0x172411c40b98616) (w 0x27b615c89ec8617 0x18c4316813109c5 0x138e2f38b868263 0x17a5c3c4851721)) (q (w 0x139c3a8405f8a1a 0x1024124861a977b 0x160c4c582050a86 0x19d427d8696840b) (w 0x24460e08910985f 0x30a5acc56f16b1 0x5940914c4f890e 0x1b345f24c5180e6))) (q (q (w 0x25de33b897698ab 0x17e02f850d1891 0x1a52624c2d91211 0x25de4b3869312ee) (w 0x115a62cc28f17c9 0xf7c28184930116 0x65c1774c5b8b96 0x20bc622881685df)) (q (w 0x137c2574c4580be 0x15e44ac40e381c6 0x62e355818a895f 0x1d1a26fc65310e9) (w 0x64c5da47478ca2 0x256632a8c5690eb 0x138a1f4c6ab07d1 0xf2451e44e38af2)))))))) (q (q (q (q (q (q (w 0x28f632d8ae08793 0x122a06cc31d01b1 0x30143e5448b863a 0x1d2656687488f97) (w 0x30824bbc65112ed 0xc7417e43c7878e 0x21662cc885885fb 0x2992167c599059d)) (q (w 0x5c45cf4a65839e 0x2e560098b9495c3 0x142a08cc1710231 0x5bc082450b8ca2) (w 0x8163268204820b 0x2dba1e2c3c514f5 0xddc4864a7b95de 0x194443a4aef8ca6))) (q (q (w 0x122e1b5848a90eb 0xbf2256c16f0959 0x5c45ca42fd82e2 0xf1653b83c496df) (w 0x1b225b8c65716e1 0xbe450d4b9597b2 0x2e545ad4b9f8b82 0x2f8c24283f1095e)) (q (w 0x13442be81351532 0x2d7a5cacb710d4a 0x143426888810132 0x2ed61ef891a96bf) (w 0xc2a5eccbe910fd 0xc2e34986950cee 0x17ac30c4be992ce 0x20a40024c21890a)))) (q (q (q (w 0x1a440c283c0800b 0x23a62c288e8830b 0x226262bc2470c05 0x2194452867d0946) (w 0x2d7c28885130a1a 0x281e0ed8a069133 0x2d6a5afc19b05e5 0x260e2bc84af1306)) (q (w 0x8e2630c009001e 0x18f43088bf70bd6 0xe0c5ca8bd88c23 0x19ec3084b958172) (w 0x12145ca85c11436 0xddc54c813517c6 0x1a94286880b020e 0x14343f246118b1e))) (q (q (w 0x76c4f746118c22 0x37c5724a9987f2 0x1542b481110c8a 0x17b419d8415075e) (w 0xfc4229846f07aa 0x293c43f40558982 0x2f8c04f848700aa 0x25a43cd84e50a06)) (q (w 0x21f41cf816302ca 0x221440582a106ee 0x2e41c883830f76 0x2ec44f74055826a) (w 0x14ac4b08be307e2 0x1545ec83830c96 0x192c3328663026a 0xe0c1bb86611016))))) (q (q (q (q (w 0xe0c5b680b9020e 0x1844286810706ee 0x226407380b900be 0x1cc1a040558c96) (w 0x15602a82fe80bf 0x2a06fc09f189d 0x1a543bc867704a6 0xb744d8400b826a)) (q (w 0xd06268805485ff 0xddc280800b122d 0x5342108b028017 0xddc2808653125a) (w 0x39c1d5800b0d56 0x31141a080551132 0x190419483048017 0x20bc1c88377122e))) (q (q (w 0x39c07985010172 0x19441a080551132 0x9cc42940b98016 0x17c3d38c5b020a) (w 0x219c11c8b23020e 0x51c09681290256 0xddc28087fb02e6 0x2a7c0dc81bb0f8e)) (q (w 0x2c44c80e706ee 0x2e440b86af108a 0x2e622834100aa 0x2a02ac1271191) (w 0x1644c80f3000a 0x1b1c1f1807b0799 0x220205ccb7b1726 0x301405c83970a1a)))) (q (q (q (w 0x2264073864b0642 0x2e600580050b2a 0x1419089331131 0x1d22002c00b0172) (w 0x2de400540b986ee 0x1b4002c005114a 0x2e632980b88017 0x194c1bb89530471)) (q (w 0x18f43178692820b 0xbd40d1884e84e7 0x19d434743418202 0x1a942e08204872f) (w 0xadc1de42058a56 0xe7a1d5c37117d2 0x10860fd839d18b2 0xf02308c09f02bd))) (q (q (w 0x8e2330c3bb181e 0x1aa455a466584e2 0xa6c0fd468f8646 0x93e1278238909f) (w 0xe821a0cbe50681 0x14ea427c39d109e 0x85c5f2453b8046 0x271210bc421109e)) (q (w 0xb64178442180ee 0xbd411e83a09133 0x19a43da492d8696 0x2e123dac6350c7a) (w 0x5fc330417d82fa 0x24ce28083710d5e 0xeaa097c12f0031 0x309a4a9cbe9071a)))))) (q (q (q (q (q (w 0x70c4b24ab582de 0x25c0614ae58712 0xb9e36682e69607 0x2d62371c7150dc5) (w 0x72418c4b238ca2 0xc8c5a24b5985ae 0x2db631e8a1a968b 0x8e2185ca330615)) (q (w 0x19dc57c8c2301c2 0x3862c385c10c7a 0xed61b5831d0769 0x24043f3863d05f1) (w 0x160c2e084e10e8a 0x4161ba810485f3 0x1c4a1bac2b71465 0x99c4844745870e))) (q (q (w 0x2be6143839e8fcf 0x2d6a3f1c36b0fc5 0xe1457c4b5b8af2 0x2de614280c895f3) (w 0x2d325bdc2b90471 0x27c0ae4b4d86ee 0x2b3656687d0970b 0x2e4e2ec81c917e1)) (q (w 0x5bc5588a250ed5 0x2aee2498aba972b 0x20525ecc2751459 0x2f025f8c8030d5a) (w 0x27d2602c493090e 0x23924fac5990b36 0x1cec38348e5890e 0x2cce5208b32981f)))) (q (q (q (w 0x309e03d80810f05 0x14ee36181a30a75 0x31162f580a70505 0x14fe01080230a7d) (w 0x313e1c285e30d45 0x280a62cc1071725 0xa6c5014c65847a 0x157e163855e98cf)) (q (w 0x8d611a82310209 0x31a635286ad1089 0x118a635c6cb0e2d 0x2232636c8a909de) (w 0x16042b44c419882 0x166c2ab4c6f87ea 0x179c51a4c718b3a 0x2e9635a8ba4946b))) (q (q (w 0xb4a4a7c94f0975 0x1e5418c42d38386 0x3a407782d318e7 0x73c5134c7585ae) (w 0x30fe3168c3e98ef 0x15942b1806503b9 0x18d431d8a1498f3 0xd6e1ad8ac88c77)) (q (w 0x158263dc6510ba1 0xdbc34a456182ee 0x208263fc5c918fb 0x1443c4c818016) (w 0x320e00587e0800b 0x5240a380350125 0x321600586dc806b 0x472643c6430ad9))))) (q (q (q (q (w 0x26c200fc121003e 0x32a644cb6b15ae 0x2c32645c49d058a 0x2ce408e8123008a) (w 0x323e35f8694991b 0x23720c0c1810191 0xd7c5e1436f86de 0xd44177435f8cee)) (q (w 0x11401183c885df 0x47409184bf0976 0x11c02485589787 0x2b9a648c9bd0242) (w 0xe7a649c28d051e 0x11c5e94af795ee 0xc6c00f812105ba 0x7e5548af7062e))) (q (q (w 0x11aa57bc06d106d 0x295a235c7150eee 0x15c42a34a5788f2 0x5fc4ea83ba992b) (w 0x249e2c88926992f 0x208464cc30f1011 0x63c0c985689937 0x32763f0865b07ea)) (q (w 0x2afa64fc4f90869 0x1ce44d84abf8592 0x280c22d823d07d6 0x9040f6445b9616) (w 0x2c8a650c1991616 0x13fc64f4b238b82 0x238e4718514993f 0x1522651c383171d)))) (q (q (q (w 0x64c0c683df0b96 0x17042a44ca58ca2 0x329e0c9818d0ca2 0x2b8a2dbc0ed0b6d) (w 0x6342264ca98c9e 0x8a42a185d30326 0xa9a114c193031a 0x257c3d6444d98d6)) (q (w 0x5c006800b0f0a 0x1f6c58345d38026 0xcc5a74b078fe6 0x28b400d847d02ce) (w 0x1fa4652843507de 0x1f6c009800d002e 0x14458344358cfa 0x10d45558a57144e))) (q (q (w 0x174c284850f0f5a 0x8bc2fb85f10bb2 0x5c006800b0f0a 0x1f42117c54d0026) (w 0x64407380f315e2 0x1c841f54435831a 0x155c3c685548ba7 0x10d432987d08be3)) (q (w 0x236c3ec443581e6 0x16043b58435061e 0x2c64e85730eda 0x3400b822f0fda) (w 0x22f8026 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139104865665144),(3,131957302001805),(5,2072663),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,32038969482773466383122454),(25,62128917159968),(26,66498447197157976790220944),(27,6936718953624573739141),(28,252559716987521837668862337028),(30,125358017388693),(31,887308094182588581),(32,7231862348606625349765),(37,508967237945180222),(42,508967237945114662),(44,9076843046387410083975),(47,35736879546385),(48,74357498236005667501695111),(49,98964100350004),(51,59848285192545700758487175),(54,991319),(66,8043748802220791185540),(70,869298643810984098),(76,67),(80,74961075454362627395952760),(81,6862963503626974257287),(82,1040432680335081607),(84,68727664730189),(89,33539064479766),(92,9334881263145949929620),(93,8052379083141750634639850207232004),(95,14647012041997536010246),(98,1121527164602982497),(105,155037179535383),(106,508942496182009897),(107,4612176961917619044372),(108,8449478080004202184840),(111,7637672709877039988872),(112,633901773933556344464017268898),(113,14363025563),(128,454899300049461268),(130,77380587593326032837787810),(132,1062975419295539364),(133,1139548706112372898),(140,3914970574576477838236887830134916),(147,67627347927078),(151,1126020866947776659),(152,134704940146875),(154,140754468692149),(157,7583948848),(162,1013422626436186257),(165,9335174032860353331369),(168,515031419242265535929763594376),(190,1139543211977179281),(192,68009752068149049088393352),(193,67077793103919),(194,348491185633614272747026863485177120096416),(195,563003283762225172),(196,77380144848956866029813934),(197,9335137996365679403184),(210,10773132750418941878276),(211,10773348923201055662084),(212,88255274414892394825711620),(218,1099005318040723589),(222,810742502202318980),(223,1026915284316102788),(229,1787965338097451012),(233,10847144907794660253702),(238,95668787273862),(239,126455515504774),(243,626470506219192748801013309585),(244,515041091276029763119016345664),(245,1652879341253935148),(252,47833453936662),(253,1819512527936544812),(258,76473745654668521815572648),(260,70427603671345663134802062),(267,14905478176593689354272),(268,139104395829441),(269,247612793271587090876950790150),(270,623996137740766995190251774107),(273,1117016417478754424),(274,68726724976693),(276,9298258023415658881187),(278,7382507579),(279,139099160584289),(281,62129655373872),(282,9445872508950931792053),(283,262474118076930293647676858374),(284,102266259734690),(295,851282595832701090),(296,98967322140813),(306,3355828239),(308,4362469408),(313,1153060608063275196),(318,2535563674273485014131398117015596),(320,20771378196846996932004104412875571244),(324,14610298719827592028177),(342,123706870472837),(359,279807395833728110513388732462),(361,262463237744544753136515039236),(365,563017030409134125),(371,2292187138127531165985949140172804),(375,562979093835259945),(380,633901773859782885566607753384),(382,7121258456904046469268),(383,1783483729977917484),(384,846777897163456660),(387,123709890871443),(389,633901773675301922483341738146),(391,1026920227353051177),(392,3763487110841554223108),(409,563017031214809165),(413,72241841050086833722220694),(414,131957435981998),(415,9076897086833086128283),(416,8194355953691415560143200380420102),(427,6174761028),(429,8892199942172083364002),(430,77378373745326615426252959),(431,76471679389624492671361171),(433,633901773896662832675353378978),(434,5192923329041194570882719658877090),(435,77380144655275690485457056),(439,9334921801041160978591),(442,9335137974922786513058),(447,37480611406061045989883948),(458,55531511652393),(459,9445872510601273245915),(465,121502545084448),(468,563003284902903825),(469,5192923329948073348983536592634016),(470,2150190453584585937947240675246101),(471,95668787273879),(472,1220699),(473,218259904036963),(474,9335165016312028504233),(481,80273342496835),(482,123314603001751481291939888),(483,32040297760945562395926534),(484,3911083585281550499844),(485,216060880781411),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(492,224854557237254),(494,1459221259950268420),(498,125358017388676),(500,1139543212245655728),(501,1468220762757849094),(502,1468229558850871302),(505,8892375592454162030727),(513,8389271629),(514,14462679743887972073488),(515,77682376285845571971129479),(524,56631627497549),(526,15053020599040051101762),(527,1139547059999326328),(528,59848063818106017361830023),(529,15053020595190753755202),(531,923326993851793540),(532,15089733912412425437188),(533,932334193106534532),(535,53330676531248),(536,986377388634980484),(537,262473513614020486333089488900),(538,16979877909),(541,56631426015279),(546,130857387729111),(550,262462633281657466569179332624),(551,8302030241950336450612),(552,1080994217999442092),(553,6174728260),(557,18777536203173552980157407503300542470),(561,16912310364),(565,307042076882518952194490089516),(575,1819512526996881452),(576,8892371093253319286929),(581,9335065917328211648672),(591,8389492827),(598,779215654939140231),(599,132506654990502),(609,633898145016045481903791554720),(622,2271899778577775274351287710793772),(623,1139548160853287093),(624,9445872513900143747292),(625,1108018014988288207),(643,76473302878746663986675871),(645,42540427933786269572692149901135708319),(660,224307217989731),(664,62129655259183),(669,454917441991213061),(671,59380405968901),(674,1062977070777794724),(677,262463237744585285533027155974),(680,7181320245),(681,74961960997161203802169446),(686,3557081110),(687,58337681405931763667296401),(688,1153045214430224529),(691,1071984270166769830),(693,6778658893),(715,2398355985748044693545),(720,37480611406062145702936620),(721,10847144907794660253719),(722,508950742452011053),(723,9335115478367811158180),(731,1787965339506745350),(733,13429734148748914294828),(734,110016824881920224040419396),(735,74962182511230070920511590),(744,1080994217999302828),(745,262470492332633250670230126598),(746,1135037413527748780),(749,62129319985199),(754,1040432680804884615),(759,131957436235982),(760,12027772588649064611918),(761,131957436039342),(762,125359158239381),(766,2150158270771006118243477641109550),(767,901179),(772,141298586435671),(773,68723839246356),(774,636377351706831180216216756393),(775,18777495598732707710884520403124232238),(776,7637807818416556523665),(779,56631627382820),(797,1112493574183149727),(812,68727060881473),(816,5192923329947298464132501670740128),(818,860289795288826018),(828,74357940935341591244529842),(829,9445872508951535780027),(835,68726725247036),(837,3800484178484821090336),(839,9335174031760170688681),(842,1153060608667254972),(844,4026966066),(846,1315106070330671108),(847,74357793388417197140197542),(864,1751936540138848260),(865,29139205685253),(866,1769950938648330244),(867,76473118411300978417803400),(868,101716705206406),(869,1751958533056086060),(870,1823994134176776196),(871,1842008532686258180),(872,68723839295520),(873,19948751844240868136501252),(875,3252489),(876,3318025),(877,70126183868677649702387846),(878,981902380337037398),(879,7382483003),(881,277332120402588641210264829996),(882,3350799),(884,108312969494662),(885,3350811),(889,3318049),(890,3350817),(892,3252517),(893,37935298805765),(895,302088200883751112916414644230),(896,3186983),(898,3252519),(900,3350823),(901,1769972931565568044),(902,14352044320389790793794),(903,7674638263316085088398),(904,14499618272979467206722),(905,1819512527466643500),(906,1842030525603495980),(910,9187347846801680384133),(916,3350845),(917,47831507435527),(919,3252549),(920,33853944789819434383802372),(921,68726725025851),(922,3187015),(924,3252551),(925,3318087),(927,14794766178158820032578),(928,14942340130748496445506),(929,14610298737421724516418),(930,1819512527802187820),(931,9335137994716478775460),(932,73751411801025943365296276),(933,5839044670),(934,2535581007852476998544657566154815),(935,12953329760),(936,307042983687519092713074475052),(937,76473450268042321884119185),(938,906208985126926689974234890300),(940,307041169819187842248950251586),(941,3318109),(945,3318111),(946,1837528577592639554),(948,80273342496875),(949,756685010740740136),(950,1026900988382969956),(951,864771401797632064),(952,277331515939669825596911108140),(953,14905446628855839596585),(956,77380587498732848476881044),(958,1134987379439861884),(961,1080944183911415920),(962,963850593599782998),(963,1035908187637710950),(965,1031430430090764457),(966,1468220762757849127),(970,218257487486980),(971,1008886589873487968),(977,22542538678277),(981,70124486727690471911596168),(986,1130531065322324030),(987,86871217586308),(993,88255385311535666712084484),(997,9002839869819178000532),(999,8389435469),(1001,4563894325),(1003,633901773785977887723682726069),(1004,810728206269186100),(1006,9445872477612233072813),(1007,307042076661112988414421516332),(1009,633901773084911521688450408616),(1011,2251609936497372893390938084573223),(1013,1130530513351917630),(1015,26391030702085),(1016,77379628146444925622624415),(1018,9335178535360133824705),(1019,68726255394893),(1022,1116968032187777040),(1027,37783101318059662709923844),(1033,62126769553425),(1039,486444288650321940),(1045,97314363261008),(1049,6174572597),(1050,9003042556542897651821),(1056,1044949476047913029),(1061,604183958513105492052281958460),(1063,14905478176593689411616),(1064,70126147096801536703266948),(1065,1117012568181407864),(1066,7637807818416556523655),(1067,309517049787010571166598676524),(1068,309519165997544756919495245870),(1069,745540),(1070,68725986951200),(1071,1080990366486618164),(1073,508960088569397265),(1075,1116972980930379896),(1077,62125158727697),(1082,1139536611148849264),(1089,1787965340110962692),(1095,614081130122143145027645145104),(1100,32989308690452),(1105,60480052314153),(1107,9150454357554480742416),(1109,32947139582506186584784942),(1113,3557031958),(1114,101167217877125),(1115,846777897163497605),(1116,68726725247044),(1117,454896551270432809),(1118,113260906021007),(1119,491573),(1120,117659019255848),(1121,131401304367238),(1122,1071984270166614182),(1123,9224241334949502165151),(1124,67077793439806),(1125,3557105669),(1126,4161183766),(1127,454917993693224980),(1128,9335137992517053178016),(1129,6936791011218947203212),(1130,8117414157133750100108),(1131,5111771407403501709985382514794660),(1132,1139532215585603648),(1133,55528894308372),(1134,869299742987010207),(1135,60480052568134),(1136,1116981226327769152),(1137,32040076400021076062076994),(1138,7637744768021773295752),(1139,76473561133181838197891236),(1140,9335151512112632447172),(1141,9003074083391570215081),(1142,9076843046387410722982),(1143,5839028244),(1144,8389509182),(1145,7010605009111549657230),(1146,1112492474403037332),(1147,869296994543542434),(1148,3557064724),(1149,62129655119919),(1150,68725986967572),(1151,5132068673494926788620288161873952),(1152,9445872508951536042172),(1153,1153060608666992819),(1154,70124191552760944001531954),(1155,62129319837744),(1156,262470492037476332793191841836),(1157,633901773564567400001813487778),(1158,1098981675520925843),(1159,968383332164452484),(1160,1044962114592628775),(1161,463926291520200745),(1162,9445872513898734166197),(1163,1153060609606779061),(1164,633901773675207329297907171490),(1165,981897982156251301),(1166,9076766473647597731975),(1167,1153060607593439420),(1168,9445872508950931939516),(1169,1153060609002676412),(1170,9445854497302006636713),(1171,75264524470950088624341128),(1172,309521886228302928163606642770),(1173,981897982156210240),(1174,292763115857379348),(1175,56630687834153),(1176,9335097462319832473764),(1177,9335151503314123161762),(1178,67074370428967),(1179,8892199939422498898056),(1180,22541464928263),(1181,4362567712),(1182,4026966036),(1183,3689691126247949647876),(1184,62126769381408),(1185,563012080190865453),(1186,8389361724),(1187,8389492796),(1188,4362485798),(1189,7121289990348647751840),(1190,59380406648900),(1191,50581561843732),(1192,13540387581146570522690),(1193,5192923329948073348983534713569439),(1194,508967236401504301),(1195,623995533130310267332200071364),(1196,1044961022799421573),(1197,4026966052),(1198,1121523316177084485),(1199,139102919516319),(1200,9335151507164830122189),(1201,60480052248614),(1202,4161183782),(1203,139100905914530),(1204,633901773527669423098173849748),(1205,130300517253180),(1206,5839142982),(1207,8389492828),(1208,4362510374),(1209,563012082741321776),(1210,633901471333153050184327495884),(1211,9445872502353861918882),(1212,563017031214440493),(1213,53332488609824),(1214,8117553784115428581524),(1215,9445602261634255175839),(1216,68725986828341),(1217,9445818460256972636294),(1218,6510092336),(1219,130300517498972),(1220,604184865318429912086009036892),(1221,9187541525778134745284),(1222,720663361554112654),(1223,1787965337157812228),(1224,35736879628305),(1225,50581091942420),(1226,9445602263833211363488),(1227,563017031214342189),(1228,855786744276312214),(1229,117659824562228),(1230,563017029805252677),(1231,53329065590801),(1232,14362591329),(1233,9999974468),(1234,53330676359185),(1235,68726054076475),(1236,8117414171977224282252),(1237,434212),(1238,563000534983155732),(1239,7084360464604760604712),(1240,1783483730447679532),(1241,68726725246996),(1242,869298644079460514),(1243,103915996954786),(1244,68725651308604),(1245,633893309312758013987875209375),(1246,56631627014151),(1247,3557179428),(1248,125355601207437),(1249,8707709976289488437393),(1250,59847953106111429574983815),(1251,15089616805076205092868),(1252,454892702778163205),(1253,292766963879641105),(1254,6174728245),(1255,68725987008565),(1256,563017031214735452),(1257,68727060865116),(1258,106115557081250),(1259,712774),(1260,783720904035393691),(1261,1098979476296196160),(1262,963849490866184201),(1263,117660697501782),(1264,6510092348),(1265,13221199954),(1266,2751725575),(1267,12012994582),(1268,131957436063918),(1269,73752887558569537844977832),(1270,72845455265533977341075592),(1271,1121523316177813670),(1272,563009333827960868),(1273,495452590638096407),(1274,16107003984),(1275,77378373745326614956466321),(1276,77379554359465331444269218),(1277,62129655570512),(1278,33551491928950896100589612),(1279,855771350710730775),(1280,7584145475),(1281,62129655570480),(1282,14610330271413866733609),(1283,8560329690578685386887),(1284,633898145016036472503902929055),(1285,563017031214735420),(1286,14610384314611744227394),(1287,9002857885867424759941),(1288,508967238280519717),(1289,9445872513900345041084),(1290,9224227824150620029087),(1291,846777897163235461),(1292,8117414171977224282260),(1293,9445872513900143747260),(1294,1139548159779283125),(1295,1022420481855627428),(1296,68725987008532),(1297,1022418282630906004),(1298,7674638256169192398983),(1299,60480052568102),(1300,56631627399206),(1301,8855301943827497287845),(1302,1071970524056510609),(1303,6494006103054195196039),(1304,9187307307807158878372),(1305,1139516821281816738),(1306,74357830281905344760897734),(1307,12953329680),(1308,136902083264576),(1309,10773132750418941878293),(1310,8560329699925943435414),(1311,70126110189806989656260740),(1312,55531914371117),(1313,136902083354688),(1314,4094124070),(1315,869296994543485073),(1316,77380144655278989489987729),(1317,68727060865121),(1318,60480052543529),(1319,62129320009769),(1320,123314603042287727034376258),(1321,6510305348),(1322,67077793480751),(1323,508967237811183693),(1324,56631627472937),(1325,499956188252192790),(1326,8389484636),(1327,8188182593),(1328,32039854985043497655115782),(1329,77380587593330981445533858),(1330,6912614447),(1331,1117025213370474616),(1332,5838635016),(1333,88521356869648),(1334,307042983687532610109160570929),(1335,1157564208629153856),(1336,32038969451239472898433028),(1337,37480611392548597437677612),(1338,6912761897),(1339,7584178224),(1340,15089914069593136472110),(1341,2292162378722577750530310229311524),(1342,7932901679850289528979),(1343,118209647992979),(1344,1783483733065171010),(1345,549493036850651186),(1346,1108003719927611415),(1347,14905464665794807291948),(1348,34088216174613),(1349,14905203422929881440260),(1350,5838782483),(1351,68727664689229),(1352,59929558360084),(1353,745492),(1354,1824016129711505474),(1355,9076883579334148350118),(1356,1121523316177625223),(1357,53331481591825),(1358,32040223973969267557703684),(1359,74960485212607560323203220),(1360,8187830325),(1361,9999892548),(1362,15053043121985788936258),(1363,626467786025566774630070681732),(1364,507923),(1365,62129320009798),(1366,32040223973969267557703701),(1367,401455),(1368,936845490254913669),(1369,508967238280945697),(1370,76472675441733133778714769),(1371,7637744768020833730696),(1372,252559716987521837668862312452),(1373,8043721765227246788741),(1374,6494033124651959435400),(1375,8892375584756775329955),(1376,68727060865084),(1377,7584178256),(1378,136353804124257),(1379,32038895677780574549164076),(1380,1085473625552068770),(1381,596755108134178589692453453983),(1382,1098981675520778292),(1383,563012082607071268),(1384,262470492037476332790708486148),(1385,9261364504478491115668),(1386,9150553421901131186296),(1387,68725651284027),(1388,8187682863),(1389,1108003719926571031),(1390,9335137994716412084412),(1391,125356473065513),(1392,477901681466855204862901346459),(1393,1098984424299995299),(1394,3557154857),(1395,277330608654923736974124138512),(1396,8892375587506359509128),(1397,9003096605238333579460),(1398,74357498236005667501834374),(1399,139100570427539),(1401,56629546983465),(1402,56628070391844),(1403,117660630065216),(1404,35737282355232),(1405,56629009989679),(1406,56631425687559),(1407,32040113230447829554610180),(1408,477902286077402023408285507729),(1409,62870046294216368882516103),(1410,56631627227183),(1412,2751725573),(1413,59380540940324),(1414,32040260876464610472935428),(1415,6913015887),(1416,59380540940356),(1417,55531578957860),(1418,68727060881470),(1419,9445602261633315627153),(1420,77378373745327715944513681),(1421,72845455265533977341075596),(1422,1153054010859167904),(1423,53198639737299335484866695),(1424,9445818464107210014865),(1425,1139543212379906212),(1426,7449493542),(1427,62127776063527),(1428,56629211316271),(1429,56628204453895),(1430,2150190453584585924434242635448324),(1431,56631426162767),(1432,7121298999747529670705),(1433,454917442796625937),(1434,88255311515560969450618884),(1435,8389353540),(1436,6778748933),(1437,62265583384414002768642182),(1438,66800826099900788803485832),(1439,563012083211083824),(1440,1153054010859290784),(1441,77380144830940816776732848),(1442,9445854497301805408425),(1443,57430433512784046031290513),(1444,508966138030718993),(1445,62128917282833),(1446,139100905013300),(1447,2515298598550835422096582739853378),(1448,76473782561666368001245357),(1449,73753367372096930460377261),(1450,855771900802130062),(1451,1108003719121911891),(1452,56628405936150),(1453,1153054011261837488),(1454,1121526065091354820),(1455,238718270792957957),(1456,815243901531111464),(1457,1035947774888738918),(1458,9445854496202428293304),(1459,1080952431926181952),(1460,9445818463006959730857),(1461,563000535318634528),(1462,9445872508951536099516),(1463,58337607600934473249841287),(1464,1139547611097522360),(1465,123157382619188),(1466,4362567728),(1467,4362485782),(1468,7674566190327676338225),(1469,8892168410377017901201),(1470,7674566190327676338309),(1471,53330676203540),(1472,508966138030858257),(1473,76473782561670216290934816),(1474,7637807818416556556433),(1475,8892312543159427432500),(1476,53881573187643),(1477,1071984270166909094),(1478,1071984270166999255),(1479,7382482966),(1480,981897982156111924),(1481,62129319518230),(1482,62870636630566821218623528),(1483,9335178535360133562461),(1484,77380587593330982384902306),(1485,37480611406061045989883941),(1486,11878801468),(1487,42540427933790804815601318963568910517),(1488,574473094674898859266168381572),(1489,67076786634805),(1490,1085491220020068545),(1491,37480611406062145702838309),(1492,9076766473646993825927),(1493,9335137996365948010660),(1494,4362510358),(1495,77380144857964063808102545),(1496,11207688214),(1497,5839003701),(1498,1031444175261311141),(1499,1126023616599310490),(1500,8892253978219376681096),(1501,9445854497302006735029),(1502,2515296122368414729477632626802732),(1503,486445391383273513),(1504,981897982156013608),(1505,3911124117678197047316),(1506,5838905376),(1507,131957436039345),(1508,32039744295566358048260140),(1509,45085144285189),(1510,9003051565391419875492),(1511,4027015221),(1512,32039854985043497655459884),(1513,262463237744553761983627837444),(1514,1139543212715376833),(1515,68725986852924),(1516,7637843856560498139281),(1517,1112492474403037348),(1518,152464114477142015958780054190553332850734),(1519,563000534513369133),(1520,8412679160296561352741),(1521,1008926177124515936),(1522,14905446628856040955950),(1523,9445602264933595480209),(1524,77380587606848379209236642),(1525,123157382692885),(1526,130303201681506),(1527,53329065574417),(1528,9482765956958927716392),(1529,9335137994714465509540),(1530,3557154854),(1531,9335097462319832539309),(1532,6912647215),(1533,454892702778335252),(1534,1067474069577007252),(1535,9445800424966601416864),(1536,37782842991578438863134773),(1537,7584186447),(1538,981899629007347752),(1539,13503521126143398363185),(1540,619027450555899340452879679647),(1541,42041906573286160531337529889851080849),(1542,5838979125),(1543,2679079),(1544,562985691710447648),(1545,454914143456403476),(1546,1040457421158785193),(1547,53199193144132843315757192),(1548,17593662578695),(1549,8389140533),(1550,9076838533990616129671),(1551,4161232934),(1552,9445818460806728515759),(1553,1085469776657326242),(1554,1476550664),(1555,1080956829100482672),(1556,26391030841361),(1557,56628070391816),(1558,56629010014249),(1559,1139544861982810300),(1560,53332488618001),(1561,9003096605238199337156),(1562,3556950024),(1563,55531914207237),(1564,58337017206038325001142422),(1565,51132794249236),(1566,109407246106646),(1567,1103486374928408735),(1568,8412201745201760739369),(1569,633883637721679606424112726175),(1570,72845418439608621499465887),(1571,6641544024097335312436),(1572,2150158270771006118239079124811820),(1573,62126769430560),(1574,10847144917140509089798),(1575,67077122039855),(1576,35736879530001),(1577,42540367064263657467487033707833065631),(1578,2150098845719558045365482201071620),(1579,508967235126427693),(1580,62129319895081),(1581,139103590523025),(1582,136351858360373),(1583,136351857418281),(1584,77380144826431169566670981),(1585,12818505781),(1586,508966138433347621),(1587,508966138433511469),(1588,1157564208629350464),(1590,16912310369),(1591,9076838540038265708710),(1592,7181492262),(1593,1787965339305558020),(1594,982956430162043181591093911573),(1595,60480052568111),(1596,74357719601440902301991080),(1597,9335156015163040694444),(1598,9445872506202152771757),(1599,9445872508950931841197),(1600,139102583685172),(1601,16980295843),(1602,1139530566855147724),(1603,9076870067984168173734),(1604,119688268305298858082418720),(1605,8892109854234201129096),(1606,3911164657771558993940),(1607,626472622134718654160500687036),(1608,463926293533294599),(1609,2150158271677774314969489882882095),(1610,75264635322576059558822052),(1611,77379554359468630516023458),(1612,8412679167448890220630),(1613,8412679160297299820596),(1614,127558852304982),(1615,123709890871459),(1616,463926289976598566),(1617,7382507542),(1619,1139543212245418147),(1620,1121502422436847779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ffc2d584ef0d0d 0x5a46254721845e 0xc7437b876f0d96 0x1a043e681a50cde) (w 0x3c4567830f0486 0xd0c18084ef00da 0x1fcc0c687d10e42 0x34433852d01ce)) (q (w 0x1ffc2d58013002e 0x26e2390c0f3045e 0xc241a184ef1096 0x1fa407987d10caa) (w 0x6340c880e70e42 0x1c8611787ff0326 0x187c1ea88350d01 0x1eb627784bb097e))) (q (q (w 0x1ffc32a8193031a 0x4ea41ac721045e 0x1634397876b140a 0xb42a28a9d07ba) (w 0x12ec25f84a507aa 0xd243f9818d1326 0x26cc2d885a9135a 0x1fa441a87d909de)) (q (w 0x4c00b800d0e42 0x26ca3f4c22f0ffe 0x2b7c3e8483589de 0x16ac296876b103e) (w 0x8bc3ff87210fd2 0x212e0098017001a 0x14fc5c080ff0da5 0x5a408e8123008a)))) (q (q (q (w 0x1c843f485ab0fb6 0x212c0f0822f0ffe 0x2b3e2ed8712935b 0x24f429381a10692) (w 0x16043ec878711f2 0x1b64105820f063a 0x63400d8075058e 0x8bc3ff87f3031e)) (q (w 0x5c00687e90e42 0x1f5442581e10026 0x47236cc069135a 0x3fc00186d902ce) (w 0x1c8407f811f0e42 0x28a42c087ec8007 0xb1c0238049041e 0x59c034801b0da6))) (q (q (w 0x3400b811d023e 0x1f6c0c7818d0026 0x13a4552404983c2 0x11f41d48b4b0c02) (w 0x11408b86cf0db2 0xc02487f30fb6 0x16ac42589ad0faa 0x1c843f4822f0ffe)) (q (w 0x149c0d08ace822f 0x1f643c3822511f2 0x83c366831d0b02 0x20c16381030416) (w 0x45c09181670036 0x1f6c0c7818d0092 0x1c843f485ab0fe6 0x5c006822f0ffe))))) (q (q (q (q (w 0x26b43ea884b0026 0xb5c4e440038006 0x82c18e87d90093 0x59c00d8083058e) (w 0x1f54001853f0246 0x1fa42d5884b135a 0x5c11787ff0e42 0x63c0c68013001a)) (q (w 0x162432682288007 0x8962678784822f 0x1db2114c31f1951 0x17dc3ff81170b56) (w 0xc009800d002e 0x1b662678c82845f 0x1fb42be89cf1939 0x59c08d4721977e))) (q (q (w 0x1f8400d80f3020e 0x84426780690106 0x1c843e685950646 0x634009800d002e) (w 0x1db411487d9031e 0x1b643ff8117045e 0x4c00680170bee 0x20c00d41178006)) (q (w 0x5c14282a5041e 0x63c0c68013001a 0xc15087cd0b2a 0x5c08b876f130a) (w 0x1f92001c013001a 0x1f9208bc00309a2 0x25ba001c003099a 0x196c637411b8b52)))) (q (q (q (w 0x8be03687e08453 0x5c08b88670006 0x3002001c013001a 0x1e1a08bc67f1806) (w 0x175c2ec81c10ada 0x132c07e8b8f0636 0xc1e883cf07a6 0x2c5432d87868db3)) (q (w 0x5a45f147218db2 0x109c2158431099a 0x11841f547db8006 0x1c4c2aa873b0fcb) (w 0x176446486df0c3a 0x40c265865b0f0e 0xa6c147801f01fa 0xf0c3b48383073e))) (q (q (w 0x130400183d1079e 0x188c25c47db8fb6 0x1cec3f4c4410be2 0x1814120871317a2) (w 0x17641c483870c02 0x8e41b4863a8fdb 0x2424079823b0fb2 0x1fb423c851d1786)) (q (w 0x6c0ba815f013a 0x13041e187691696 0x109c218842b1256 0x13243db837b0006) (w 0xe2428785090f0e 0x13263ed865b070e 0x180430282411211 0x143c264851909da)))))) (q (q (q (q (q (w 0xe1c1e187690a12 0x196c3c385d90712 0x3ac07886cc8993 0x212e2668be28fe7) (w 0x109c218842b0992 0x2c3c16744c98006 0xf4c2d488eb0eda 0x1dac00183cd0786)) (q (w 0x158c13d85f291d7 0x31d450249ad8ad2 0x67446d81ed052e 0x13345f1830f0fb2) (w 0x1da40eb876b070e 0x130421384310786 0x13244d685730eda 0xf4c00183cf0856))) (q (q (w 0x7724e7c1c10bee 0x10ac26489ad0b02 0x17dc1e98003079e 0x16044d649cf939e) (w 0xc1e7842b0992 0xeda502c5f707a6 0x22ec435834314d6 0x28143b58327033a)) (q (w 0x109c21887db1256 0x273c2b68bc706f6 0x26b42b9876d05d2 0xc1e7842b0992) (w 0x1edc16b85f707a6 0x13241e789ad0afa 0x17dc001842b07a6 0xc3c2c0876a9177)))) (q (q (q (w 0x15cc45d87d90982 0x17dc1e983cf135a 0x212c001842b0992 0xc21384310856) (w 0x143c1208bd09097 0x180430284d70886 0x22ee23e85d91696 0xc743db836906b9)) (q (w 0x109c21587db1256 0x2e4a4e7c0030862 0xf441e78a05950a 0x273c3b580030992) (w 0x1daa4e7c84b0f0e 0x2816580831d140a 0x1adc00d836b0cee 0x1da42fb865d1176))) (q (q (w 0x24ac1e883cf0786 0x1e1c264837b0fb6 0x10ac2668be31096 0x273c0018431084e) (w 0x133c4294aa58f6e 0xf441e98649154a 0x10c4213842b0992 0x281400d46498006)) (q (w 0x133c35b88bb06d6 0x273c3db864905c2 0xf3c1e187690bee 0xdec3ed892b07a2) (w 0x2f8c42587870992 0x10c4213842b099a 0x292c3b646498006 0x192432986550efa))))) (q (q (q (q (w 0x10ac21884cd17c6 0x17c2324c003084e 0x273e54088bb8e72 0x22ec3a14a058a1e) (w 0x147428d87ec954b 0x1da4284850f1166 0x19243ec84c10786 0x13345f1884b0f0e)) (q (w 0x3f421884270856 0x13241e883cf0996 0xda449544c98006 0x109c218842b0fb6) (w 0x1c843be46498006 0x13cc47147218992 0x18d436c484b89ae 0x1f6c4958a1d0992))) (q (q (w 0xc21384310856 0x196c36c4a1d8e42 0x132435185d90f0e 0x6541678b0a959f) (w 0xc741da8bdb0eda 0x1e1c0e781c90ed6 0xf0c36c865b062a 0x1c8432487db1256)) (q (w 0x188426485090a1e 0x28745f18acf0ce6 0xc218842b084e 0x86c475845a876b) (w 0xf0c3b48aa901e6 0x187c36f862b0982 0x15542ed8c2d0ce2 0x1f644b281d10c3a)))) (q (q (q (w 0x17643518621076a 0x86e264865b0f0e 0x86e10d84c90db1 0x255a1dac57d15d9) (w 0x219a22dc5890c9a 0x32143be44c980da 0x11f415186068c93 0x86c03686dc8db3)) (q (w 0xc218842b084e 0x1f6e4e9876c8e43 0x1f6a1dac6570769 0x19f4390885308b6) (w 0xf34213842b0862 0x116e2fb83d30006 0x10ac27784d117c5 0x116c0018431084e))) (q (q (w 0x10c410d86dd0992 0x192400184270856 0x109c21584310436 0x10ec345421b8006) (w 0x1e4581443b8a4e 0x13260b589ca88b7 0x28d2324c527161d 0x94c0c443fb87f6)) (q (w 0x2ada124c2270492 0xa840f6468b82f6 0x25fc046835c8e43 0x1860308aec811b) (w 0xb4a1aec8dd076d 0x1e420a47db8692 0x14ac64a48eb87f2 0xb24106492b8c9a))))))) (q (q (q (q (q (q (w 0xa1c21749cb863a 0x13bc2018520850f 0x28d654a8712943b 0x2ade2e185870c35) (w 0x21604283ef001d 0xa141e083430d05 0x25ce33585ab12e6 0x122624a8489089d)) (q (w 0x215a24ac6b312e5 0x9fc11c4acf8bba 0x2bc627d8b9095bf 0xa6e14d828f14e5) (w 0x2a960198b0f1549 0x320245dc8bb1361 0x2c6a583c831099e 0x17ac5c8808b092e))) (q (q (w 0x10942e8449782de 0xe74522829a977f 0x5fc4b9429b885e 0x186412a8ade92e7) (w 0x2c2a12ac3390c36 0x2b7e2d78a03047a 0xb4a19fc0e3067d 0xa8c61442d385ba)) (q (w 0xe1c1c48ac69853 0x31ae096815c985b 0x31be50482b713a9 0x266a63ac97f02e2) (w 0x20924cdc82f099e 0x19345b24c9593a2 0x18e4cd806296cb 0x158c2b280650d91)))) (q (q (q (w 0x38e071821c80cb 0x242a10ec4911685 0xfea364c2b71466 0x170c57543fb8cb6) (w 0x266e0b381229217 0x208c3c881670745 0x2bae2388483090e 0x2bc25a1c5011045)) (q (w 0x3252575c44715d6 0x13944d6866b0a56 0x196c1fa840f1062 0x13345758505085a) (w 0x111c416806d1042 0x1e42244c48915e3 0x3256238849d1862 0x12244118af109ca))) (q (q (w 0x2c5428787ec8913 0x1e442438b9109aa 0x11c4414881d1696 0x20b4260844709ca) (w 0x12244138aeb1062 0x208c241844e8913 0x208a227c4470912 0x127424c87911862)) (q (w 0x113e2728471089e 0x2082244c3831859 0x113e22787ed80da 0x1bc05a80250245) (w 0x2d62278062804b 0x2caa025c5d90095 0x28cc5314aeb95fa 0x301c2174af18d5a))))) (q (q (q (q (w 0x132c07e8ca30706 0x187c52f4afd9902 0x5ae0b5839e9657 0x1b22616c4cd1901) (w 0x133441146c98d5a 0xa1464089851863 0x26163e886c91036 0x26141f481691045)) (q (w 0x32a64af8b90994b 0x12e425d84391559 0x18542eb8b2b1957 0x143c41484710a32) (w 0x12dc37d8a9c995b 0x1f4424b8ab4896f 0x242224bcc8112be 0xa6614c828d150e))) (q (q (w 0x1e4424e84970c29 0x2cac25e80e70532 0x2e1a14cc829103a 0xa642eb86150922) (w 0x13b454a895f096e 0x207465683a30a42 0x143c2848c811052 0x208c65282690f62)) (q (w 0x17042c2898507d2 0x2d41cb42998a5a 0x87430d8c211722 0xa6440d86ad15e2) (w 0x1f442e08585130a 0x2d3434b421d8ca2 0xe5e05a86750533 0x13b4273885f169d)))) (q (q (q (w 0x1e4441181670a42 0x11a42438483088a 0x14b440e8b9108b2 0x3204238821d105a) (w 0x18f414c43a38cfa 0x19441cb83a312c2 0x111442f40b5816a 0x257c3d842998bae)) (q (w 0x11241d183979902 0x14245a740b5816a 0x207423e81670066 0x87414c882d0a5a) (w 0x1ba21d1c67d1902 0x15042a1810d021e 0x18d431e863f0996 0x482224c6510d2e))) (q (q (w 0x57c06480fd00d2 0x173430188dd050a 0x27c1b884490b52 0x1ec464087d102ea) (w 0x11641d187910532 0x30b4411821d105a 0x125e05a8c811036 0x1ec422485a91565)) (q (w 0x21414c849706e2 0x87441687d11722 0x206c6408c2d1046 0x258431e87f48893) (w 0x112224bc6510b96 0x112640d8497072e 0x1914072449789f6 0x2a9c0868129131a)))))) (q (q (q (q (q (w 0x20c03c821b10a2 0x572072c40d00fe 0x30c09e808911ba 0x1ec40bd809f01ca) (w 0x2e4422c83a30f22 0x20b43e88c810a06 0x2ab425d40c3843a 0x125c061413d8972)) (q (w 0x2d0c22480b51036 0x146409e40b58892 0xcc5528b4f0c46 0x15242928a4c8187) (w 0x209c0ba80cb04a2 0x16a43c887b11002 0x181430082850546 0x1474061413d9002))) (q (q (w 0x104c09e84730a12 0x208c14c840f0816 0x15cc2c68827185a 0x20a440e881b016a) (w 0x14b433e8c810982 0x2d610e882d0ca2 0x30e284850f0185 0x139407288410971)) (q (w 0x2cac3c8897702de 0x1164234846d0746 0x15cc2b489ad04f6 0x196c1fa84450a56) (w 0x1afc3d880c3104e 0x13043e88829103a 0x2d40b483910a5a 0x1334411821d105a)))) (q (q (q (w 0xa6433e8b071902 0x15a205ac21d1902 0xfd4295857304f6 0x30e2f785f30cb6) (w 0x17fc625860f085d 0x143c0b480330706 0x207426688230a12 0xa6a072cc811052)) (q (w 0x208c2b681690382 0x20a426584cd0c86 0x217c1fa865b0bae 0x17dc1c18c8101ca) (w 0xa84217413d8cfa 0x160426688011046 0x3f418d81c10ace 0xfd42eb8383027a))) (q (q (w 0x32042fb80e510be 0x3ec5238ab081cb 0x124c0a48c0b0256 0x1c3a09ec08b0a06) (w 0x57c09588dd148e 0x2e44243809f02b2 0x1e445a687b1027a 0x17dc05a87d102ce)) (q (w 0x18c431f80e51036 0x58c64084a90956 0x86a10ecc81098e 0x484021806916fa) (w 0x1ec43ca898f013e 0x2e44414881d1502 0x39c0758c0b0a06 0x1e4425d8b3902f6))))) (q (q (q (q (w 0x1484238847d08f2 0x12ac250863f0bee 0x87440d83710952 0x2d441280e50c62) (w 0xb7419b429b9902 0x494130869b0e26 0x16a428c88ff0c02 0x18c431f84e50d2e)) (q (w 0x1bac3948aa906b2 0x8ec20e874117a2 0x20745c885d108b2 0xcc25485f71052) (w 0x1a5c64084e7016a 0xa6c27283710c7e 0x39440d8631043a 0x160419342618cfa))) (q (q (w 0x5c446e8b8d076e 0x1ec414285d710be 0x173c28c88ff0c02 0x190c2fb87d104c2) (w 0x139434b85a91902 0x8741b8863f0536 0x39440d867d160e 0x2d34509421d8c62)) (q (w 0x18c410e88230d5e 0x876072881b0c7e 0x2812130c5091549 0x20a440e885f14ae) (w 0x149c64085f70982 0x20946168823104e 0x27c5c8429b816a 0x4ac61f815d027a)))) (q (q (q (w 0xb0452388dd0cee 0x206c2fb80b50fa2 0xa6c32d84cb021a 0x3945a68163043a) (w 0x208c4af81670f22 0x4f63d88c81185a 0x257c09e8abb1561 0x208c0b181670f22)) (q (w 0x43c086821b185a 0x87414d865b0996 0x54209ecc810f62 0x21c0a68143089e) (w 0x1ac2878ad082a3 0x2d340b881510f22 0x48408e806901ce 0x7409e80330a12))) (q (q (w 0x3f4087810d0436 0x20a440e87b10996 0x208c10e80e51036 0x320414d865b185a) (w 0xfd433e8b07105e 0x115a072cc810536 0x2cea047c3e1011e 0x1f64094810d07de)) (q (w 0x12442e38503011e 0x257c04280e5105a 0x4f664083f70fa2 0x1d444c783db1621) (w 0x2c3c59985091502 0x58c0b988231922 0x23c3ec80cd027a 0x171c10c85031036)))))))) (q (q (q (q (q (q (q (w 0x257c04284370922 0x20b43e88829103a 0x209c29383f701ca 0x209433e8c8107ea) (w 0x4f63d88791016a 0x18642c981c91001 0x4f424e86ad059a 0x20b42eb85270ab2)) (q (w 0x2d441288df01ca 0x32041fa882707ce 0x12742c98bae82a3 0xf9c5798800843b) (w 0x206c64083f5104e 0x2fb4107415182a2 0x164c16580830c2a 0x15642eb81c102a2))) (q (q (w 0x209c29383e711be 0x2d44128c8107ea 0x394416813d093a 0x5466188c80827b) (w 0x5bc22d8c470291 0xd0c4d287910116 0x1f644b388d48537 0x22c0b7845b1636)) (q (w 0x23c14d84c90f22 0x171c24887d10a06 0x1ec40a880e5105a 0x16f425e429b9002) (w 0x1ec1ec841507aa 0x18d45c143598086 0x12ac08684cb0c56 0x108c0b483590fb2)))) (q (q (q (w 0x142428787b10eea 0x3204414881d152a 0x2d40a8813d104a 0x39441685930cfa) (w 0x171c14d8503011e 0x39441684370922 0x23c1cb8b90811f 0x39410c882c811f)) (q (w 0x3204654808f1036 0xb345f3408f8f62 0x263c3ca8c188537 0x15ac0758a8115ce) (w 0x2ce42848521191a 0x27c104832686b3 0x1e443568a0903ce 0x5a40b3881b169a))) (q (q (w 0x19f458387d102c6 0x20b4047848502a2 0x149c2f8420981ca 0x28b424085d7104e) (w 0x263a1cbc4590982 0x178c5548095004a 0x149c2f88c910d42 0x1ab44a940258e72)) (q (w 0x11bc317814f1036 0x179c27184cb15fa 0x1e4401288270cb6 0x2a043bf8739072e) (w 0x107427686e5152a 0x8241ac84e50a32 0x1f44414881d0f62 0x4f44128c810982))))) (q (q (q (q (w 0x20b4047848508b2 0x25605a815101ca 0x18b431988dd1811 0x1ab45ea830b0b92) (w 0x943c8414f92ce 0x1c4428c83970dc2 0x2a0428483590e72 0x207420c87b10412)) (q (w 0x2d441284c11052 0x32042508459027a 0x190c271882702a2 0x18e404780e5105a) (w 0x15bc1fd4025812a 0x3c41e484b8811f 0x2d60998a7c812b 0xc5c18d82dd0fcd))) (q (q (w 0x3962848bd111e2 0x562099c7950e85 0x25c256806713b2 0xe7a033c16f021e) (w 0x5464f0813d847e 0x5660b48383003e 0xad452389d51351 0x2c146488bd28413)) (q (w 0x92c332430b8a4e 0x8447c43598672 0x116a1cbc6c301de 0xe2c47943a38926) (w 0x24fa1edc16f148e 0xfee25e84bb087e 0x6340018b230ff1 0x19545a9440b8ffe)))) (q (q (q (w 0x106610d87828827 0x1062224c0030ff1 0x239a227c0f701f2 0x20ba22bc6550372) (w 0x10f4484445b8fda 0xe841ce868904be 0x22aa239cb6b15ae 0x303c6264481865a)) (q (w 0xfc45d043ed87da 0x15e45318c61095e 0x173c63e44979306 0x12de31089488957) (w 0x1a0c3aa844312a1 0x1a1426b866b128a 0x131e47884650cd6 0x6ec18282e30435))) (q (q (w 0x169a264c3010caa 0x64c0c685c10b0a 0xe720c9c0030ff2 0x313418c44e38226) (w 0x25425f45a7862e 0x301c55781ea812b 0xe6c120868283d7 0x41c18d439b869e)) (q (w 0x173e095815c8b7b 0x1122001c00310e9 0x192c34745ef994e 0x186655f84488c1f) (w 0x258205ac2e50169 0x5dc308462f8ca2 0x5f6280817c8c23 0xd7a318c323124d)))))) (q (q (q (q (q (w 0xc5cc435f8716 0x19963568a628717 0xbe2001c00301c1 0x166423540e18c9a) (w 0x9561ac825485f3 0xfb21acc5990901 0x166c371405180a2 0x8260bd820887db)) (q (w 0xeaa235c651173d 0x88464943ab8d5a 0x2974644448197ba 0x11ce52e84728d13) (w 0x12e425d8a5d1559 0x1b0e1ef890a8d1f 0x1062054c0a90d1d 0x4b409486e1801e))) (q (q (w 0x251c122895a8dc7 0x13bc34246e586a2 0x1ca63588bba8df7 0x19b633684d70d09) (w 0x4843aac10307b1 0x8f429c47758246 0x1ec657b88448f07 0x1f462b983e30a8d)) (q (w 0x23b2059c32f0165 0x1f6632d852b0ae6 0x5221d1c08b0745 0x23744ea87e78112) (w 0x3c408f47ed871a 0x2a4c471407180e2 0x1fe600588708feb 0xc742af4841899a)))) (q (q (q (w 0x59415282688abf 0x2aa419a862890a3 0x1b2c36082dd01a2 0xa41228b350dee) (w 0x34629386171622 0x22c219ac12d176d 0x1ea242fc4d100da 0x224645487582ce)) (q (w 0x217c28688889157 0x196c03084ca90bf 0x18b456948d58952 0x2641cb8c5491bf) (w 0x1dec1508c0691cf 0x40c04c87951572 0xffc64384ca8ef7 0x175c3bd801d0efa))) (q (q (w 0x2914116850f0382 0xe0c5548a7314fe 0x227c32d88a9047e 0x239c41887c901fa) (w 0x22a443d81590206 0xe0c55489e10132 0x14340b48269155e 0x1e040198c068ef7)) (q (w 0x74c38187090e22 0x29cc522822d0a1e 0x40c473823f0a12 0x9a4557809902b2) (w 0x5a44f083831552 0x13c434048ed8a9a 0x143c0f5890910b2 0x7ae33588f1068e))))) (q (q (q (q (w 0x2abc04c854d11da 0x9a411f83830a12 0x7aa476c9e102d2 0xe0c2848aaf0132) (w 0x10843cf41eb847e 0x301c5b182a507fa 0x1e1c3888781086e 0x74c00e87030e12)) (q (w 0x8b428781c11572 0x1dec539895f148a 0x209c4078a7f03d6 0x142428688710f7e) (w 0x40c47380fd047e 0x9a4557809902b2 0x5a44f083831552 0x5cc3dc401d91da))) (q (q (w 0x95c22a85d483d7 0x16e4520894684af 0xff63358978854b 0x215a210c0251061) (w 0x1ccc60189d311f6 0x16ac40e882907fa 0x21721fec2a10842 0x13bc618445582d2)) (q (w 0x1c26031865d08b6 0x1c3459f845f0c0d 0xd4c563871f0516 0x274434381990cde) (w 0x1f3c24f870913e2 0xff42d5881d1052 0x197403143fd8842 0x10861628b7a80c7)))) (q (q (q (w 0x141222fc7f30e25 0x114a282c425085a 0x16ec24f445389de 0x1a122ddc7770846) (w 0xd66335896f06b2 0x2da2337c65116a1 0x18cc34b47098b8a 0x11ce23985208e1b)) (q (w 0x2892261c6ad0985 0x16ea3bbc2cd093a 0x1e54072477b8e2a 0x20a4284881d0e86) (w 0x142440e84dd1672 0x1e0627788290a1e 0x189c25f84891511 0x20a450e8a8f0882))) (q (q (w 0x1e04123866b09de 0x19ac3428681048e 0x17dc012883109de 0x2b6c2ac47819046) (w 0x189c25086230632 0x209e01583dc8ab3 0x16cc1c483331469 0x17fc277866b12de)) (q (w 0x9414c883111e2 0x209422d881d1052 0x208c3c0882d07fa 0x7ca1fec0631002) (w 0xd620f9c023005a 0xd6627783830712 0x206c1648c950c29 0x209222dc3fd1046))))))) (q (q (q (q (q (q (w 0x20c42fb89d30532 0x5ac3c84299804a 0x1aec309821d050a 0x20b42c9845b0722) (w 0x175c4b785a90532 0x2dcc410835911e2 0xff4012883109de 0x1f62012c82300c6)) (q (w 0x1334410416b8382 0x18c417802500da 0x18e02b81de804b 0x180430282410899) (w 0xeec1ad83be843b 0x27ac56442998d62 0xb241b586530d92 0xd6e36483e886b3))) (q (q (w 0xa1416689dd1855 0xd6e3f0835a87d3 0xb5c1ad8be1137d 0x172446e87b886b7) (w 0xb241de87e10d2a 0x2c321fec35b06e2 0x264c0d188cd0206 0x113622c80f310e6)) (q (w 0x113443780031435 0x139427b84fd190a 0xb241de837b07fa 0x1ee21adc35b06e2) (w 0x14043f08105071a 0x3212082c36b077a 0x21c427b84fd092e 0x41456483e9046a)))) (q (q (q (w 0x20241b587e10932 0x11842aa41058916 0xfa63c58024846b 0xc021fec43f1339) (w 0xe3446e89b50372 0x116e07f8b2c889b 0x122e295856f0825 0x19cc16e8387066d)) (q (w 0x24240c184dc89ef 0x2752309c6a308ca 0x2e1418346c9871a 0x1e2e0b783a28f03) (w 0x291c16088dd0b9d 0xb4e16f82d28f23 0x92400cc6f12fd 0x217c43d481b86d2))) (q (q (w 0x20864d087ba903b 0xd661b583590781 0xd9c14c88dd1041 0x1344267831f0d62) (w 0xa66327831f15c6 0xd9e442850d10ed 0xa64410c4d1099e 0x2ce45864299804a)) (q (w 0x21da412c4ef1047 0x9dc1274829899e 0x95420889370c62 0x18641df83c10672) (w 0x163c35883230592 0x61e0798186849f 0x7245fc8c731361 0x19ac4c4852b10e2))))) (q (q (q (q (w 0x6545f0819b0c9a 0x24f44d582ef0692 0x21cc27780f30b1e 0x143416b824f1012) (w 0x2f844d542558132 0xdc400587e10cca 0x20841278255103a 0x18b462942558532)) (q (w 0x133c12a42ef8c66 0xe342e2818884ab 0x1b1219cc3a511ba 0x2ac43778797019a) (w 0x5b4166849d0eee 0x1cac08f80730f36 0x3cc3dd8071178a 0x202c267886d020e))) (q (q (w 0xe44127809909a2 0x1c614c882104aa 0x133c4ef850d0e9d 0x4540f7407180e2) (w 0x3fc081854b11f2 0x7244b28b59070e 0x21844508815019b 0x119c05b424f9136)) (q (w 0x30040b680b788ba 0x8401384bf09de 0x1a74154802d072e 0x1c2c37c86f30e32) (w 0x22fc1a489b10e26 0x2fe437280f31356 0xa66253862884ab 0x27241a48527165a)))) (q (q (q (w 0x2fe407988bf04aa 0x228445786e50cd6 0x78444d82d710c2 0x12c43b28b1084ab) (w 0x119e4e48b0d0d9e 0x1a43d2899b1109 0x16341078083099a 0x119431484671122)) (q (w 0x2aa40e081d10a9e 0xcb452285ff11ee 0xe445fc837f0656 0xb5c43088a10892) (w 0x2c43b80f30cfa 0x22fc4d58243032a 0x129e1c48afa88cf 0xe445cd833108cd))) (q (q (w 0x226c253867d1142 0xcc645f89ab05ae 0x93a233c3970f29 0x2abc13643318662) (w 0xe44198825484db 0x424448424f849e 0x16a425f83d50a6a 0x13bc47c89b3032a)) (q (w 0x1b443b4109915e 0x98c5cd4255899a 0x98e18c83170166 0x98c198c7951501) (w 0x12f425d843f005a 0x3f45ab82ed05ae 0x21dc32d83f504c6 0x19f400589ab117e)))))) (q (q (q (q (q (w 0x10fe16b88611142 0x26ac1a4854b1029 0x40c07981870212 0x22bc43088a101fe) (w 0x143411488768213 0xba41dd83270fe2 0xc640e087c516ce 0x10fc084831706f6)) (q (w 0x22fa084c2d70722 0x1adc08482298686 0x93c12a8885087e 0x42603888ad0722) (w 0x1cc2127c4410e61 0x26cc25f802d0a6a 0x7345fa443f91f2 0x1c412a88ac8c33))) (q (q (w 0x32321b3c36704ab 0xe8c3d2463192f6 0xe8e22c8475002a 0x19c3ca806f0f49) (w 0x48c31884ed1502 0x21844508449023a 0x12b446e406787ee 0x19c0b387a50abe)) (q (w 0x113c61380d91122 0xda422482fd01ce 0x9412a888514fe 0x55a033c3670212) (w 0x3040a081390fda 0x1e9403c809707b6 0x39c2278bef021e 0x23740af40d98892)))) (q (q (q (w 0x25c1ed80c10112 0x10209cc10f00f2 0x10641f181bb00fe 0x50653f84490272) (w 0x19143e887c31135 0x195429681bb0612 0x107404a4157804a 0x228423d83a3127e)) (q (w 0x13b454043a390c2 0xfde43088a10a42 0x11d41d184d50e85 0x55c20c83f708f6) (w 0x3ac3f987950dfa 0x267c58489e50eea 0x1e940b3807317de 0xc3c29680d90282))) (q (q (w 0x2d9c53f8067102a 0x2184450839106d2 0x9544428109004a 0x19e3e283670982) (w 0x12ea06cc00b115d 0x3cc4c9410990ae 0x9562bc8c9c82af 0x2c721b3c06d10e1)) (q (w 0x129426e43a382fe 0x67425d84bf07fa 0x26cc3428993048e 0xd8c01243f78cd6) (w 0x251c12282f486c7 0x275450c44ad86a2 0x13560b882b71592 0x1ee22afc0850995))))) (q (q (q (q (w 0x2c43646338016 0x1cae2008aec8ddf 0x3ec12980111316 0x14ac32b803b037a) (w 0x1ac42f9403b8ae2 0x17cc236870e837b 0x2eea2f9c22713d2 0x183460a47318d52)) (q (w 0xd145e7460d8a56 0x1f0e267881c8f4b 0x22223f8c981115d 0x1344436482189a2) (w 0x85e54a8216905b 0x210a417c9b70609 0xc3c012483180ce 0x20be073882e861f))) (q (q (w 0x218627f84f9001d 0x26040798a21106d 0x100c48448918982 0x195c2bb87288807) (w 0xa064cb82808e53 0x3f444dc1c11479 0x1a1a450cbad12e2 0xc6a343c9b912ba)) (q (w 0x239e04c831705a6 0x1f6a2cbc2d70b2d 0x1f8a3edc09906a2 0x1f6a3f1c6a9063e) (w 0xf3a076c0ed01ea 0x1ee23edc861060e 0x5437048ed820e 0x13fc18384f90dc3)))) (q (q (q (w 0x1b8600c86e089f3 0x238a479c67111c5 0x2c41b48fb88ca 0x242e3358a5e91ff) (w 0x9432b860d1249 0x2c245e9460d8ae2 0x1b4457c8aa913ca 0x2492368c3830132)) (q (w 0x2ec42b349278afe 0x297c1f383830bae 0x217c2be866b13ae 0x274249fc86d020e) (w 0x1bbc49f495189e6 0x24fe26884cf1072 0x92493c657124d 0x252c63c4953936e))) (q (q (w 0xabc0df495d8aca 0x15944628a1f0e3a 0xda41db894b04ea 0x89c18f852d0e9e) (w 0x195c2be87bb071a 0xed2113c93f004a 0x14ac3068a99187a 0x128c083822710fa)) (q (w 0x57a113c4c10dde 0x23bc073844d0e9e 0x16402e841507aa 0x7741d7833d13d2) (w 0x14ac306869f18f2 0x1ca4224831f10fa 0x13042be86ef0f76 0x89c0128657127e))))))))) (q (q (q (q (q (q (q (q (w 0x27a42128a3e867b 0x257402c89ad075f 0x65429c405987f2 0x106402c8525143e) (w 0x14b44f58239116a 0x16622489b5121a 0xe9c47b863d1429 0x2942f2869f05ee)) (q (w 0x1643e5844f03b2 0x26d419e85ab0e9e 0x15f45dd87bb044e 0x195c26086ef10be) (w 0x2214224831f0c9e 0x166012893f0e52 0x164113c4cf10d9 0x133c64c405989a2))) (q (q (w 0x42a17bc059004a 0x102c245846b0bd2 0xc8417b852b018a 0x20a42bb8b710d4a) (w 0x164012867d0016 0x3142eb890a8217 0x42e02c810b0f86 0x22dc48684070f09)) (q (w 0xc84492893b0686 0x195c414810b1932 0x1640b480250c9e 0x162085c4cf0afa) (w 0x42e085833d8a1a 0x42c267833d106d 0xebc0de410b80e2 0x1ec1fc8567055e)))) (q (q (q (w 0x22dc10d81d90bca 0x17dc3278369121a 0x9449283210216 0x145c35e857f0cae) (w 0x195c012892500b2 0x17dc33e860d0afe 0x133c43941bd8216 0x72e1ec81ca875f)) (q (w 0xed604c89e51612 0xa1a203c4cf1011 0x1c9c38983530702 0xe06021872a850f) (w 0x9ec205c40113dd 0x1fcc143832b0472 0xf540dc84bf0702 0x16a42d98b5d0a86))) (q (q (w 0x9432780990cae 0x15c429585f70892 0x1a1c20383af018a 0x42c19e81bd05ee) (w 0x164277896f00b2 0x15fc2b882f6837b 0x5a44a08406850f 0xa1c2678731106e)) (q (w 0x1f0c0058657004a 0xbde02c810b037a 0x18c20ebc1d70f55 0x75c1bb874901ce) (w 0xbdc04186c710de 0x198c1c188630f32 0x5a408583af0c9e 0x941438731106e))))) (q (q (q (q (w 0x6f43e1800b0cae 0xbda0ebc059099e 0x75e01281d7124e 0x183c3548b650fc5) (w 0x75c2728025063e 0x2a041da841c850f 0x20dc0b482f78a1e 0xebc20384ed099e)) (q (w 0x1640eb80990a1a 0x103460a4059850e 0x2efc34b42878d8e 0x15a42b3863d178e) (w 0x2942f283f90356 0x2bbc45b841903b2 0x17dc327865706ee 0xa1c0eb84e50216))) (q (q (w 0x164012857f0642 0x20b202cc1bd0f86 0x6544d540a58016 0x195c4d684011256) (w 0x2d740fb840a8217 0x2dc410285c11646 0x42a0dec05905d2 0x1640de857d0a56)) (q (w 0x1ee41bd89fe8217 0xcfc16b89650632 0x26fc0ca89310472 0x11b42f689ef0382) (w 0x14ac062810b07e2 0x1f8432582d70cae 0x133c2be80a50016 0x97413440c580b2)))) (q (q (q (w 0x252455481031572 0x20dc0b48383175a 0x2fec4e48be10c1e 0xb5c04c854d137e) (w 0x164005886f01e6 0x29626780a5018a 0x31627d85030dc1 0x42e02c819d1355)) (q (w 0x13142308051062d 0x41c02c82d70a9a 0x3cc47e40518216 0x1f0c26784d110da) (w 0xc62085c059014a 0xb5c085810700a2 0x2744038405180b2 0x21b42778981106e))) (q (q (w 0x1f0c26784d100b2 0x128c028861f014a 0x18245a2405180a2 0x21f445f834d1072) (w 0x195c28688811016 0x16405287c309a2 0x36c0ad41bd80a2 0x46446e8ae101f6)) (q (w 0x277c1a181af0f72 0x20dc19181871312 0x193429581b50c3e 0x202408584ef1302) (w 0x6f464e886d10de 0x13442be805905d2 0x14405287c3099e 0xec071814281b7)))))) (q (q (q (q (q (w 0x277c4c487b904a2 0x15f417486570cd6 0x193427780db03c2 0xd0c028886f0a56) (w 0x21b44c08837030e 0x16405287c309a2 0xf54477403b899e 0x14340ca887d1256)) (q (w 0x134402c80f31356 0x200201dc03b00a2 0x2332028c1710d62 0x9202ccbd10f2a) (w 0xbac54140a58642 0x38e42b89d281b7 0x143c4e984f1139d 0x1c82085c5d90a4e))) (q (q (w 0x31ec34941198392 0xc7c01241b58d2a 0x75e2fb8070837b 0x1344405850d080d) (w 0x8161b488c683ef 0xd0c1b488bf0049 0xa1e094815a84a3 0x2e52175ca0f0049)) (q (w 0x74422f431f88e2 0x1b440441cf839e 0xcf60fb88170643 0x1ac3ba433f899a) (w 0x263405a82388703 0x28b45ca870f0bd6 0x59c3c782cd013e 0x121419f880b0f9a)))) (q (q (q (w 0x1d5421140b587de 0x2d450e8bc301ca 0x2514123850902e2 0x2024408880512de) (w 0xcfc40584590a1a 0x3ac57f40e58f5e 0x14846468c910ad6 0x2ce42938171016a)) (q (w 0x199424b880d101e 0x1f34408880506d6 0x2024242842d084a 0xcfc40584590a1a) (w 0x20641c88bf10f5e 0x31d205ac5f701ca 0x2fc405a8327864e 0xe443e680e51032))) (q (q (w 0x2d63d785f703ee 0x13bc40c8bf1064d 0x202c0fb83910f9a 0x2d43d785f7067e) (w 0xe3415b8c4481cb 0x5c45f8814f132a 0x39427783691032 0x1f343d780b509ca)) (q (w 0xcfc40585f70722 0x3962bc8b8a816b 0xeea0a7c95f1781 0x53a193c3bf06ea) (w 0xcbc4fe414f8432 0x12fa1b4ca8f0c52 0x202c27783fd0226 0x2ce41e4436b867e))))) (q (q (q (q (w 0xdac50e437589ba 0x20440e8831706ea 0x189c35085e10bee 0x13bc4b7824706d2) (w 0x142434d854f0df6 0x746402833f1016 0x2d40e8814f1031 0x291456341d18f5e)) (q (w 0x25bc37d824712ca 0x7440a7881909de 0x20442f186a10d36 0x202c3d780b50722) (w 0x2a5439341d1867e 0x3cc21f436986a6 0x20444028a4506d2 0x3940e085f70722))) (q (q (w 0x16e43e7866b0df6 0xcfc40584ef12de 0x2d43d7814f1032 0x7444078445101a) (w 0x55c1a941d18bae 0x137439f85350e4a 0x12221b4c24707fa 0xda4419436b9022)) (q (w 0x1424123832d06d6 0x25bc37d88f10a1e 0x53c40c84ef0cd6 0xe44408880503a2) (w 0x202c3d780b50bee 0x7dc40b8321067e 0x53e266880a816b 0x189431188cf137d)))) (q (q (q (w 0x284429c41d181e6 0x4b4602433f8b5e 0x1e440ae810d172a 0xda60b887cd02be) (w 0xdae4af8c5b1781 0xdd627783330d1d 0x1e3c21b847d169d 0x20644af836b1782)) (q (w 0x188c3d783ef06ea 0x142428788c10c3a 0x2aac2ec880d0aaa 0x201440780b5102a) (w 0xfd4190436b87ce 0xdae1b581f7102e 0x271a1d7c0f31785 0x205a1f7ca5108fa))) (q (q (w 0x2e521f8c4d100da 0x263c037878f180a 0x4dc0af440b900a 0xb8c012413782c2) (w 0x24b462482f082c3 0xb8e1ce83a104be 0x11362ef8ad90c09 0x1fb222fc6ad18fd)) (q (w 0x2374160870f02a6 0xb061b9802482a7 0x920dbc1b70049 0xc0c01241ab8356) (w 0xc1618280248607 0x92184c3090049 0x234c01243018602 0x11ae45b802486e7))))))) (q (q (q (q (q (q (w 0x9207dc2e901f5 0x3dc01240f981f2 0xbee17d802481ef 0x9224bc6530049) (w 0xc74012454f8caa 0x6c60d88024863b 0x92170c2e10049 0x6cc012436186c2)) (q (w 0x6e60dc80248367 0xc920ddc1bb0049 0xddc012432585d2 0x159648b802486ef) (w 0x26ba2b8c9250049 0x285c012457785d2 0x15fe3ee80248afb 0x922dcca1f0049))) (q (q (w 0x29fc01245e59446 0x18363eb80248c13 0x92307ca9f0049 0x2d84012464d8ef2) (w 0x194e48a80248c9f 0xfa09ac1350049 0x2f6c012403f85d2 0x137e26f80248cab)) (q (w 0x9232bc2e917d5 0x23d4012466393b6 0xbf617e80248d0f 0x92347c90d0049) (w 0xba455346b18d8e 0x1af65fb802485d3 0x92363caef0049 0x2e401246ef92b2)))) (q (q (q (w 0x1c7656580248173 0x92390c9cb0049 0x113c01244138826 0x13262648024889f) (w 0x9222bc4570049 0xd64012472591be 0x5060a0802486b3 0x92394c82f0049)) (q (w 0x122c0124105820a 0x9610280248917 0x81625e8627137d 0x1f42395c1031271) (w 0x15cc17487318a56 0x148a174cbcd0a56 0x18ac03244838906 0x81c501891910e2))) (q (q (w 0xef414282af178e 0x172c46e89bb17c2 0x9cc43b87e10956 0x19635786950b52) (w 0x10445f0837b1209 0x19445ff824d081e 0x19d434981b50a46 0x1ee434a8065190a)) (q (w 0x22fc4d58343032a 0xd6c280848305ae 0x1abc08240658d5e 0x6d62418c84820b) (w 0x19d41b886950b96 0x148a103c6af0ca6 0xdc434a85d1091e 0x12ac0da42738d5e))))) (q (q (q (q (w 0x19d4082820704e6 0x140435780650ca6 0x2954140406582fe 0x19ac2d58c03093e) (w 0x6d65498612820b 0x1194549827d10dd 0x2594351870904ce 0xb241de837b11ba)) (q (w 0x21243f088730d6a 0x40c11b42078cd6 0x23344b28183162a 0x241c2d342738cd6) (w 0x5b403580ad015e 0x12fa056c11d023e 0x1e5401680af822e 0x26c43768705015a))) (q (q (w 0x21dc13983890d96 0xe4428b87b9040e 0x7840bf884910e6 0xd241a182d701e6) (w 0x19440e88bf06a2 0xec417e40ad9356 0x1f8443987b911c6 0x11943138a8f1092)) (q (w 0x19ac28b86a3062e 0x45e032881d015a 0x2dba103c0e705f9 0xbf41db844f0576) (w 0xc7438e837b04a2 0x2b40bf81170f72 0x16e42a441178fc2 0x16a41ea854f0366)))) (q (q (q (w 0x274c4b784bf10de 0x19ac47d86a284e7 0x122411d8b6e8503 0x13cc14082fd089e) (w 0x21cc424827309d6 0x1c7443b82510a2e 0x20743f0817f040e 0xc7408b88ed00ca)) (q (w 0xfa44378a0b015a 0xa041bd83b711ee 0x94413984eb09e6 0x23b438e820710ee) (w 0x2b418e866b022e 0x21243f088730a2e 0x2b60bf8065103a 0x90c1da886b02d9))) (q (q (w 0x216421186f10d06 0x45e5e88a0d0e7e 0xedc43b82850276 0x21cc1c885170e3a) (w 0x20240bf88490fc2 0x13cc275866b015a 0x1ee41c3838906f6 0x81e032881d1036)) (q (w 0x13cc275866b022d 0x246a08bc3870712 0x150c1ef82fb12fa 0x153c2b9852b0a82) (w 0x16a42d5887110de 0x17742308c031146 0x2124439811708b2 0x2d0208bc7b909ca)))))) (q (q (q (q (q (w 0x81c08b88770d6a 0x5fc1c885171036 0x207427280ad1012 0x317463a411780ca) (w 0x2b43f0865d0d6a 0x24f42598ba2840f 0x300c451867f0a52 0x81c43b81050bba)) (q (w 0x1b9442b871508c2 0xe241c387b9022e 0x2b4404884910e6 0x19440e84f30cd6) (w 0x145c27584f30502 0x19440e884910e6 0x1d840788882820b 0x2a3c28a84bf0c4e))) (q (q (w 0x269a08bc41b07fa 0x1c8c2dd83530a5e 0x239c081879507b2 0x1294549835701e2) (w 0xe4428b81170502 0x2b4404884910e6 0x414342896f048e 0x207433586a308ca)) (q (w 0x3b41fb411780ca 0x1a8c232811712ca 0x2b4404884910e6 0x207433581050d0a) (w 0x31741dd411780ca 0x45c1bd84890d6a 0x5fc439865d10ee 0x25bc1238343015a)))) (q (q (q (w 0x207433581050d0a 0x21cc244411780ca 0x414342896f048e 0x81e032881d0cd6) (w 0x3b42db80450631 0x8c1ee427385ae 0x19ac3428273097e 0xbb41ee84be8047)) (q (w 0x3b40f742738336 0x1e5408f42ed91f2 0x8c13982ec85f7 0x1b2c4d8872d040e) (w 0x21244398389070e 0x20243358685048e 0x45c2d889d3015a 0x19440e810512de))) (q (q (w 0xd2407681b48047 0x3b6123866b12ca 0x91c4398391158d 0x33c1e482e6836b) (w 0x201a103c5dd0fde 0x81c25f8a9303e6 0x2cc1978a45038e 0x17ec2ee80ed036a)) (q (w 0x16c401186a30306 0x1a144b7811713a6 0x2124439866b020a 0x2b44048065103a) (w 0xc645728a708047 0x18f44c5406585ae 0x2b62c18a1b0b82 0x152a076c9ab0379))))) (q (q (q (q (w 0x3fc08180ed070e 0x212443989650632 0x20240e481bd05ae 0x3b601d88710646) (w 0x192082c0ef16bd 0x66c0cb8965070e 0x1e645f7880880cb 0x21b43dc8b17011a)) (q (w 0x3b43f0865f09a2 0x2343dc411781e6 0xcc54a408d8fc2 0x312c34c8be5032f) (w 0x13444368169036b 0x81e16b884910e6 0x127c1968ad90bf9 0x23c44a38c030c06))) (q (q (w 0xc22139c66b0666 0x2d52173c2e106c2 0x17942a342ed82e6 0x11c423e888e85fb) (w 0xcbe12087828647 0x217a1adc3710cc9 0x30c22243b18016 0x12fc1fe843e87bb)) (q (w 0x10fa1f4c66b09de 0x2af21fbc9b31522 0xff611587a7114e 0x103e1ef85c31865) (w 0x10460b480e70239 0x1ab4193836f1411 0xdbe2ec8a5e864f 0x9ae133826b12c9)))) (q (q (q (w 0x2a0428d839700b1 0x151202cc0990a1e 0x266c00d443f92d6 0x7040e485be8907) (w 0x12ae35f8976891f 0x1d2a259c4870dc1 0xe0c291ca5f14b6 0xc22294c66b020e)) (q (w 0xc220dbc2c1036e 0x43c42a454b8372 0x16ee0fb88168b6f 0x3822dfc3451131) (w 0x3cc17140e18d4a 0x5322e1c34306ee 0x256a2e5c08701f2 0x14ac46a45d1847a))) (q (q (w 0x12aa2fec3f50ae6 0x57a255c7cd0722 0x18fc0b886970a0e 0x200c51980610996) (w 0x23c23687af0956 0x1f34328862f1782 0x15cc01d865b0a56 0x1f64222827b07ea)) (q (w 0x1d32236c5fd099a 0x1424287896f0666 0x2d440a866b11e2 0x12ae27788051022) (w 0x191c250872911f9 0x153c03083290996 0x206427784ab0aee 0x175c13d880b08da)))))))) (q (q (q (q (q (q (w 0x11143ec83f5099a 0x196c29587cd0ae6 0x35c0ab40618076 0x65410240d781e6) (w 0x3cc2a0854307aa 0x11345938126840b 0x4f41ce444d8bb2 0x11b6277814e827b)) (q (w 0xe243898a95029d 0x17641998b15065a 0x1a1412388051022 0x1452255c96f0cd6) (w 0x106c21e875f08aa 0x20443b8870b082e 0x2d44018ad70982 0x2d44018c4f102a))) (q (q (w 0x25bc12384ab102a 0x14b4335846d0d0a 0x56220dc061101e 0x19d4207855f01fa) (w 0x202c31a863d0c7e 0x170456e88030d2e 0x20143e68811016a 0x56620d88190ca2)) (q (w 0x11561c884cd191d 0x12c39b878d024d 0xe4c22e870b0d46 0x280c300853118ce) (w 0x204411684550b52 0x17641a1865d0982 0x1cdc2f8404b902a 0x1b7c351870b0c3a)))) (q (q (q (w 0x2b6412e8126845b 0x8b4196837e84bb 0x180411f845d04ba 0x176426088111406) (w 0x1a8c19685a08727 0x16a412386970cd2 0x20542ec804b0726 0x203c408834302b2)) (q (w 0x106c40c865100c2 0x1cdc3b287e88097 0x566385871505f2 0x1804153847d029d) (w 0x1c2c0ac87191406 0x13042ec88050bfe 0x204411683831022 0xbe20acc5d90982))) (q (q (w 0x105c22e86010bfe 0x4ea0acc5d902b2 0x12ea17cc45d12aa 0x1cbc31184b9104e) (w 0x176428c8a81139e 0x904302814f0727 0x130440288110b6a 0xe4a120c5d905f2)) (q (w 0x1804266880b08f2 0x201440882f90482 0x1a8a120c5d90982 0x10f43ef84db0712) (w 0x113412e845d1406 0x20142ec824102b2 0x13344f0880a82b3 0x56440a80b51006))))) (q (q (q (q (w 0x184407852d0096 0x101c40b404b8836 0x16ec19084c10096 0xc6c0e68ac68097) (w 0x2332030c1030166 0x2f0a059c965009a 0x1e3a0acc4bf0872 0x1345ca809508f6)) (q (w 0x9a44a48317050a 0x3cc25a86090706 0x143c655862702b2 0x1484284880908e2) (w 0x14b440887af0a1a 0x1360b4804b09ca 0x5020e6c9a30611 0x5d43e681390c9e))) (q (q (w 0x2d440a8b4b0f1e 0x200c02584e50f5e 0x1cd42f84139809a 0x203c37b85d90a1e) (w 0x188c1ea82e9034e 0x253c0ca8243005a 0x3cc0ab84bb097e 0x12c272852d0272)) (q (w 0x200c40480b5102a 0xdd209cc651009a 0x143c4e785090c46 0x16c4222880f0bb2) (w 0x1414335896f0186 0x204440481391032 0x12c272852d100a 0x200c05a88150a2e)))) (q (q (q (w 0x7dc40b806d009a 0xec425180a88097 0x12c1f8880a809b 0x2a426688088153) (w 0x2062025c04b1016 0x120421740a99496 0x2dac56b8a9503f6 0x143c28485210f9e)) (q (w 0x15e440740c382d2 0x4840188415137a 0x10c035876b0dd2 0x20445408ae7131e) (w 0x17dc025880d100a 0x2d440181690a12 0x14f2018c4710a1e 0xf5c21e84b90c46))) (q (q (w 0x21430781950062 0x206427d850306ee 0x3cc07586090186 0x2ce4318852101ce) (w 0x20143e6881109ca 0x5a42fb804b101a 0x4e626780b51006 0x1ac40789bd0241)) (q (w 0x2a04018898f07ea 0x5340b7878f08f6 0xddc304860f1382 0x206407380f301d6) (w 0x30c59c86310a42 0x12c40688051022 0x2d440181690bee 0x10ba018c4cf0272)))))) (q (q (q (w 0x1d40fd8a79051a 0x40402482e3008a 0x142407988b30246 0x2aa420540c382d2) (w 0x20440fd842f050a 0x5060b481508203 0x48c02281010706 0x1b5c0618609023a)) (q (w 0x143c54a841d1502 0x5a4277881912be 0x2d4401803109da 0x2044402804b101a) (w 0xe043c741018f5e 0x183c4e0814d02de 0x40407380f115a2 0x10742e186d70186))) (q (w 0x20642878a951502 0x142401884ef09da 0x12c40688051022 0x133c05a880302d2) (w 0xc60a787af0272 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,77380587638373577205080233),(2,139104865665144),(3,131957302001805),(5,2072663),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(14,477437642104381480),(15,32038969482773466383122454),(17,1013427576855535702),(18,1126006022265364532),(24,132505580929064),(25,62128917159968),(26,66498447197157976790220944),(27,6936718953624573739141),(28,252559716987521837668862337028),(29,2040039),(30,125358017388693),(31,887303695867617333),(32,7231862348606625349765),(36,55528894136325),(37,15369306152),(38,4501455964531443032142),(40,9187564022332774432927),(42,508967237945114662),(44,32040113307022221252141100),(47,35736879546385),(48,32038895682285823443959815),(49,126455515504777),(50,3911007010341641306149),(51,16107708528),(54,991319),(56,16711688304),(66,981902929958592674),(70,9445696842174769209430),(71,1085494519158989007),(74,3911124117678197342214),(76,67),(80,74961075454362627395952760),(81,6862963503626974257287),(82,136901614182452),(84,9297915680016198017064),(86,77380587629366377950249148),(87,309519165886765206688030433300),(89,4161183751),(91,355810759982284808),(92,9334881259297323515956),(93,8052379083141750634639850207232004),(95,14647012041997536010246),(98,139104328851662),(102,477438189779722281),(104,17614360282423753547813804542926168070),(105,155037179535383),(106,508942496182009897),(107,68726792036388),(108,131949717749847),(109,36875853478957339491344421),(111,7637672709877039988872),(112,9335174030110769250472),(113,2535581006945598112343154783273004),(114,1085498367583903910),(118,1121513967912951894),(123,10000425012),(124,10000310324),(125,81923415244853),(130,29140413915141),(132,2535563668530644595056546127642644),(133,309519165886922851918858076226),(139,9187591055476014104629),(140,508963387104108580),(141,15905824860),(147,67627347927078),(151,1126020866947776659),(152,134704940146875),(153,32039854985043497655132164),(154,140754468692020),(155,855771350442352782),(157,7583948848),(158,35738289020960),(160,53330676531245),(162,1013422626436186257),(165,9335174032860353331369),(167,118208775061544),(169,544756488549490770724594638993),(171,6174449700),(172,3911124119327598706708),(176,12013690932),(181,127008962699303),(190,139104395993233),(192,68009752068149049088393352),(193,67077793103919),(194,348491185633614272747026863485177120096416),(195,68725986787381),(196,77380144848956866029813934),(197,9335137996365679403184),(201,16980418723),(203,14942371664743256047648),(210,10773132750418941878276),(211,10773348923201055662084),(212,88255274414892394825711620),(213,95119098552372),(216,92919806599220),(217,125905424130100),(218,279806488991681353413076336672),(219,9002812843821622140980),(220,125905692565556),(221,125905155432500),(222,136902151184436),(223,1026915284316102788),(229,15091224617632510558212),(230,73751411773994994248482868),(231,32040334546336321494114325),(232,6778806325),(233,10847144907794660253702),(235,16712081601),(238,95668787273862),(239,126455515504774),(243,626470506219192748801013309585),(244,515041091276029763119016345664),(245,123709420740694),(249,37936372719621),(252,47833453936662),(253,1819512527936544812),(258,9003074085041039228981),(259,9187442381155792855093),(260,66498041319243261653688460),(267,279806488991726389959911186464),(268,139104395829441),(269,80273342496881),(270,2292184664060767528668248936874000),(273,1117016417478754424),(274,1121476580557750358),(275,136904230830166),(276,1548341),(278,272378848977420079788173148204),(279,14362632313),(281,62129655373872),(282,60480052543567),(283,262474118076930293647676858374),(284,102266259734690),(292,9445818460808271995045),(295,4132561619850535206916),(296,1581245),(298,132506654629974),(299,138554371768461),(304,2292184664061616232039470068154400),(305,37480611406061045452939286),(306,3355828239),(308,4362469408),(309,7449518127),(310,495430047025643534),(313,4612194985665668923458),(318,2535563674273485014131398117015596),(320,309517049897745089800708833342),(323,855771900802154643),(324,14610298719827592028177),(332,67076786372627),(333,9445818439365111021713),(338,68726255534125),(342,123706870472837),(352,12684992564),(359,279807395833728110513388732462),(361,32038969419713175794016260),(365,563017030409134125),(368,12550823988),(371,1098981124422664244),(373,9002857885867223064628),(374,1013414380434514062),(375,5192903521998979395646350729412767),(379,32040113307014523999559712),(381,1787965337292046340),(382,604184865318294815094921658420),(383,1783483729977917484),(384,846777896022474804),(385,9002857885867223318580),(386,9002857885867223187508),(387,123709890871443),(388,9002857882567748780084),(389,17614360282423148789742580150055354372),(391,1026874047126208553),(392,3763487110841554223108),(398,106115288604724),(399,53198934885205064928600104),(401,5030473384961714991453310915715153),(402,136352328261685),(403,76473450290564717329252511),(407,55531914272813),(408,3911146634576151109636),(409,563017031214809165),(410,1126023616599310495),(412,42540184500305487898016371450104266911),(413,72241841050086833722220694),(414,14362673192),(415,508967237811191853),(416,8194355953691415560143200380420102),(427,6174761028),(428,633901773564405265465680855092),(429,1139543212245393570),(430,477901681466873220910678278303),(431,9334921798841399500947),(432,12685107252),(433,633901773896662832674883518516),(434,5192923329041194570882719658877090),(435,126458199482470),(436,532372554574029364232237203496),(437,896322439993892904),(439,67077793439809),(441,6936696435076211245108),(443,16980090932),(447,37480611406061045989883948),(453,9445872508951535935657),(458,55531511652393),(459,3557031941),(461,563017027993190445),(465,1153054010859167937),(468,563003284902903825),(469,626471413245720453040263413920),(470,2150190453584585937947240675246101),(471,3911124117678197219360),(472,1015895),(473,218259904036963),(474,224876770435104),(481,80273342496835),(482,123314603001751481291939888),(483,32040297760945562395926534),(484,3911083585281550499844),(485,216060880781411),(486,887298196832829572),(487,896305396087570564),(488,950348591616016516),(489,124804368744580),(492,224854557237254),(493,58337201673478511736791182),(494,1080990919531618510),(498,125358017388676),(500,4612190474915524476948),(501,1468220762757849094),(502,33854018585804027250196524),(503,18777495616067495222806115129147572228),(505,8892375592454162030727),(507,4612190472166745407508),(509,3689718120907678990340),(510,614076596539639125725982687248),(513,2535563670948606968797841114644524),(514,14462679743887972073488),(519,1099010815599329485),(520,81920126361622),(521,8892375604550803234868),(524,131951194325124),(526,15053020599040051101762),(527,1139547059999326328),(528,1085469776657268881),(529,15053020595190753755202),(531,923326993851793540),(532,15089733912412425437188),(533,932334193106534532),(535,53330676531248),(536,986377388634980484),(537,262473513614020486333089488900),(538,16979877909),(541,463926291318824992),(543,70126147029229946415054908),(546,130857387729111),(548,1966243),(551,131951395651636),(552,1080994217999442092),(553,68725987008580),(555,9335083949869669654580),(557,2150190453584585924434242635489284),(559,1139543211641413805),(561,16912310364),(563,1787965339506835479),(565,846777896357896244),(569,2535541388632694783153534759567392),(575,1819512526996881452),(577,44131105681782117572444168),(580,477416199211614252),(581,1085494519158644788),(583,74962182511230067832856615),(586,5050877122664404275556220410847333),(587,16980549684),(591,8389492827),(595,6912622639),(598,68723033874452),(599,132506654990502),(601,1080983771363770513),(603,8254922790),(609,626470504780333200254396809376),(611,309518863655463425418335862844),(612,69217939977452939333476404),(618,72845898068465885713260692),(622,2271899778577775274351287710793772),(623,1139548160853286964),(624,9445872513900143747292),(625,292768064666263573),(635,4027015194),(636,131956496638158),(642,138553499295951),(645,42540427933786269572692149901135708319),(657,4501469472579868147734),(660,68726389661761),(664,62129655259183),(669,454917441991213061),(671,59380405968901),(674,1062977070777794724),(677,73752924452052736723288116),(679,16443547700),(680,7181320245),(681,74961960997161203802169446),(684,1108003712746020902),(686,3557081110),(687,74356981655105213906043030),(688,1153045214430224529),(690,1153060609606778932),(691,1071984270166769830),(693,6778658893),(696,9445854497302006538292),(702,846777894210412596),(703,9445872477611964604468),(715,292768064666509353),(721,10847144907794660253719),(722,508950742452011053),(723,10847144909993683369990),(731,7933032301282316247175),(732,1022420481855488052),(734,5838979110),(735,35738087759892),(741,8117414157132810461236),(743,855786744276312206),(744,32988906004525),(745,262470492332633250670230126598),(746,1135037413527748780),(749,62129319985199),(754,1022418281489924148),(759,139103590449315),(760,12027772588649064611918),(761,8855513612460160712849),(762,125359158239381),(767,901179),(772,118208171499572),(773,68723839246356),(774,633901773785977887723682725940),(775,74960485212600413229056052),(776,8301967182756440096913),(779,56631627382820),(780,3557154823),(791,1139538264443338957),(792,3911164660521277587476),(793,16980295838),(797,1112493574183149727),(804,6913040463),(806,77380587498732847335899188),(810,1112492474402897972),(811,123151745196053),(812,68727060881473),(816,5192923329947298464132501670740128),(817,1098979475087425588),(818,9335137994714264338594),(822,8389353532),(823,9335178527112722612397),(828,74357940935341591244529842),(829,9445872508951535780027),(835,1112492474402766900),(836,14610384306913283522592),(837,7637821338010592051336),(839,1098981675520647220),(842,1153060608667254972),(846,1315106070330671108),(847,74357793388417197140197542),(856,76473118411300977612226612),(862,9335097462319832473652),(864,1751936540138848260),(865,1099010815733571789),(866,1769950938648330244),(867,139100570148916),(868,869299744127860895),(869,1751958533056086060),(870,1823994134176776196),(871,1842008532686258180),(872,4612163435724970205216),(873,19948751844240868136501252),(875,3252489),(876,508966138030661649),(877,70126183868677649702387846),(878,981902380337037398),(879,7382483003),(880,131956026753228),(881,8855365009064680710278),(882,8389042221),(884,108312969494662),(885,3350811),(887,1044961022799028276),(889,3318049),(890,3350817),(892,3252517),(893,68727664812092),(895,302088200883751112916414644230),(896,3186983),(898,3252519),(902,9335178530961013309619),(903,7674638263316085088398),(904,14499618272979467206722),(905,1819512527466643500),(906,1842030525603495980),(912,72846340790319256964464692),(914,1130504672546816052),(917,2751627271),(920,1099005318040682629),(921,68726725025851),(924,3252551),(925,3318087),(928,14942340130748496445506),(929,14610298737421724516418),(930,1819512527802187820),(931,9335137994716478775460),(935,12953329760),(936,307042983687519092713074475052),(937,76473450268042321884119185),(940,307041169819187842248950251586),(941,3318109),(945,3318111),(948,80273342496875),(950,1026900988382969956),(951,864771401797632064),(952,277331515939669825596911108140),(953,14905446628855839596585),(954,224854557327368),(955,8892199926227688104071),(957,20771459326488433853234836775153025068),(958,1134987379439861884),(960,557139817840438243338027688081),(962,963850593599782998),(963,1035908187637710950),(965,112710613344391),(968,58337201673479062096584846),(970,218257487486980),(971,1008886589873487968),(977,22542538678277),(978,4362559541),(982,73752924623181822760329236),(984,136353804714048),(986,1130531065322324030),(987,86871217586308),(999,8389435469),(1001,4563894325),(1004,127008962699430),(1005,8302030241950000758918),(1007,307042076661112988414421516332),(1010,179226167271430),(1011,8117414164280642846865),(1013,1130530513351917630),(1016,9298239938639344181301),(1017,222655533981702),(1018,32040076382002279371784212),(1019,68726255394893),(1020,139103657705574),(1022,1116968032187777040),(1033,62126769553425),(1037,12953559092),(1038,16913186940),(1039,486444288650321940),(1040,138555176222816),(1041,3911164657771558895622),(1042,37782843027617682047533062),(1045,97314363261008),(1048,16107044928),(1049,6174572597),(1050,68726725287956),(1056,139103657795686),(1061,37782843005097485424771138),(1063,14905478176593689411616),(1064,7583834129),(1065,1117012568181407864),(1067,309517049787010571166598676524),(1068,309519165997544756919495245870),(1069,745540),(1070,68725986951200),(1072,123709890871429),(1075,1116972980930379896),(1077,62125158727697),(1082,1134986279256858657),(1096,864759854442143797),(1100,32989308690452),(1101,8560329699925943304231),(1104,8560329699925942607925),(1105,60480052314153),(1109,1085462628690698376),(1113,3557031958),(1116,68726725247044),(1117,2231327530823468051520077376634924),(1118,113260906021007),(1119,491573),(1121,131401304367238),(1124,67077793439806),(1125,3557105669),(1126,4161183766),(1128,9335137992517053178016),(1131,5111771407403501709985382514794660),(1132,1139532215585603648),(1133,55528894308372),(1134,869299742987010207),(1136,1116981226327769152),(1137,32040076400021076062076994),(1138,7637744768021773295752),(1139,3910988990995329368068),(1140,9335151512112632447172),(1141,8560329696077518348423),(1142,14362591255),(1144,8389509182),(1145,37178380095286322009833538),(1148,3557064724),(1151,139102583783488),(1152,9445872508951536042172),(1153,1153060608666992819),(1156,262470492037476332793191841836),(1159,968383332164452484),(1160,1044962114592628775),(1161,463926291520200745),(1166,9076766473647597731975),(1167,1153060607593439420),(1168,9445872508950931939516),(1169,1153060609002676412),(1172,309521886228302928163606642770),(1174,292763115857379348),(1175,56630687834153),(1176,9335097462319832473764),(1177,9335151503314123161762),(1178,67074370428967),(1179,8892199939422498898056),(1181,4362567712),(1182,4026966036),(1184,62126769381408),(1185,563012080190865453),(1186,8389361724),(1187,8389492796),(1188,4362485798),(1190,59380406648900),(1191,50581561843732),(1192,563017031214735437),(1193,103915527094324),(1195,623995533130310267332200071364),(1197,4026966052),(1199,139102919516319),(1201,60480052248614),(1202,4161183782),(1204,633901773527669423098173849748),(1206,5839142982),(1207,8389492828),(1208,4362510374),(1209,633893309312739967149812801637),(1210,633901471333153050184327495884),(1215,9445602261634255175839),(1216,68725986828341),(1219,130300517498972),(1220,604184865318429912086009036892),(1221,9187541525778134745284),(1223,1787965337157812228),(1224,35736879628305),(1228,855786744276312214),(1231,53329065590801),(1232,14362591329),(1235,68726054076475),(1237,434212),(1240,1783483730447679532),(1241,68726725246996),(1244,68725651308604),(1247,3557179428),(1249,8707709976289488437393),(1250,59847953106111429574983815),(1252,454892702778163205),(1254,6174728245),(1256,563017031214735452),(1257,68727060865116),(1258,106115557081250),(1259,712774),(1260,783720904035393691),(1263,117660697501782),(1265,13221199954),(1266,2751725575),(1267,12012994582),(1270,72845455265533977341075592),(1273,495452590638096407),(1274,16107003984),(1275,77378373745326614956466321),(1276,77379554359465331444269218),(1277,62129655570512),(1280,7584145475),(1281,62129655570480),(1283,8560329690578685386887),(1293,9445872513900143747260),(1299,60480052568102),(1300,56631627399206),(1301,8855301943827497287845),(1302,1071970524056510609),(1303,6494006103054195196039),(1304,9187307307807158878372),(1306,32040113230447832239292460),(1307,12953329680),(1308,136902083264576),(1309,10773132750418941878293),(1312,55531914371117),(1313,136902083354688),(1314,4094124070),(1315,869296994543485073),(1316,77380144655278989489987729),(1319,62129320009769),(1320,123314603042287727034376258),(1321,6510305348),(1323,508967237811183693),(1324,56631627472937),(1325,499956188252192790),(1326,8389484636),(1327,8188182593),(1328,32039854985043497655115782),(1330,6912614447),(1331,1117025213370474616),(1332,5838635016),(1333,88521356869648),(1334,307042983687532610109160570929),(1335,1157564208629153856),(1336,32038969451239472898433028),(1337,37480611392548597437677612),(1338,6912761897),(1339,7584178224),(1341,2292162378722577750530310229311524),(1344,1783483733065171010),(1346,1108003719927611415),(1348,34088216174613),(1349,14905203422929881440260),(1350,5838782483),(1351,68727664689229),(1353,745492),(1354,1824016129711505474),(1355,9076883579334148350118),(1357,53331481591825),(1360,8187830325),(1361,9999892548),(1364,507923),(1367,401455),(1368,936845490254913669),(1370,76472675441733133778714769),(1371,77380144817418472820965545),(1372,252559716987521837668862312452),(1376,68727060865084),(1377,7584178256),(1378,136353804124257),(1379,32038895677780574549164076),(1380,1085473625552068770),(1382,1098981675520778292),(1383,2535581008456939921856172757729324),(1386,9150553421901131186296),(1391,62129320009773),(1394,3557154857),(1396,8892375587506359509128),(1397,56631425908743),(1401,56629546983465),(1402,56628070391844),(1408,477902286077402023408285507729),(1409,62870046294216368882516103),(1412,2751725573),(1413,59380540940324),(1414,32040260876464610472935428),(1415,6913015887),(1416,59380540940356),(1417,55531578957860),(1418,68727060881470),(1419,9445602261633315627153),(1420,77378373745327715944513681),(1423,53198639737299335484866695),(1424,9445818464107210014865),(1425,1139543212379906212),(1426,7449493542),(1427,62127776063527),(1428,56629211316271),(1430,2150190453584585924434242635448324),(1431,56631426162767),(1432,7121298999747529670705),(1435,8389353540),(1436,6778748933),(1438,66800826099900788803485832),(1439,563012083211083824),(1443,57430433512784046031290513),(1444,508966138030718993),(1445,62128917282833),(1446,139100905013300),(1447,2515298598550835422096582739853378),(1451,1108003719121911891),(1453,1153054011261837488),(1457,1035947774888738918),(1462,9445872508951536099516),(1466,4362567728),(1467,4362485782),(1468,7674566190327676338225),(1471,53330676203540),(1472,508966138030858257),(1476,53881573187643),(1478,1071984270166999255),(1479,7382482966),(1481,62129319518230),(1482,62870636630566821218623528),(1483,9335178535360133562461),(1485,37480611406061045989883941),(1486,11878801468),(1489,67076786634805),(1490,1085491220020068545),(1491,37480611406062145702838309),(1492,9076766473646993825927),(1493,9335137996365948010660),(1494,4362510358),(1496,11207688214),(1497,5839003701),(1498,1031444175261311141),(1500,8892253978219376681096),(1502,2515296122368414729477632626802732),(1504,981897982156013608),(1505,3911124117678197047316),(1508,32039744295566358048260140),(1509,45085144285189),(1512,32039854985043497655459884),(1515,68725986852924),(1516,7637843856560498139281),(1519,563000534513369133),(1520,8412679160296561352741),(1521,1008926177124515936),(1524,77380587606848379209236642),(1527,53329065574417),(1529,9335137994714465509540),(1532,6912647215),(1534,1067474069577007252),(1536,37782842991578438863134773),(1537,7584186447),(1538,981899629007347752),(1539,13503521126143398363185),(1542,5838979125),(1544,562985691710447648),(1545,454914143456403476),(1547,53199193144132843315757192),(1548,17593662578695),(1549,8389140533),(1550,9076838533990616129671),(1551,4161232934),(1552,9445818460806728515759),(1553,1085469776657326242),(1554,1476550664),(1556,62125158744081),(1557,56628070391816),(1559,1139544861982810300),(1562,3556950024),(1563,55531914207237),(1564,58337017206038325001142422),(1565,51132794249236),(1567,1103486374928408735),(1568,8412201745201760739369),(1569,633883637721679606424112726175),(1570,72845418439608621499465887),(1573,62126769430560),(1576,35736879530001),(1578,2150098845719558045365482201071620),(1579,508967235126427693),(1580,62129319895081),(1581,139103590523025),(1583,136351857418281),(1585,12818505781),(1586,508966138433347621),(1588,1157564208629350464),(1589,986392782737498254),(1590,16912310369),(1592,7181492262),(1594,9445818439364708155551),(1595,60480052568111),(1601,16980295843),(1602,1139530566855147724),(1606,3911164657771558993940),(1608,463926293533294599),(1611,77379554359468630516023458),(1613,8412679160297299820596),(1615,123709890871459),(1616,463926289976598566),(1617,7382507542),(1621,32040223982983064284962894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c2a05ac0e70611 0x1cf40ca85f10bf2 0xebc07383d90c1e 0x201440885211786) (w 0x20342938c910066 0x30e40181690096 0x128409e8b8914e5 0x28a42af8313109e)) (q (w 0x4741a083eb01fa 0x1c443a083d90e6e 0x324406184e7083a 0x1f3440885270876) (w 0x1304025880d100a 0x19f440181690066 0x30e22c842d084a 0x1b5430084650e21))) (q (q (w 0x14fc273807507de 0x4740918631008a 0x2145ec41018066 0x183c28180c51456) (w 0x18241bb8969172a 0x39c0798c0502de 0x1f345c081010f1e 0x1afc0258815101a)) (q (w 0xe4428b80310cba 0x204440287af12be 0x18d4061801c8203 0x125c34a8691018a) (w 0x197435f881506ee 0x20441c885170062 0x201440882168187 0x16a406141398066)))) (q (q (q (w 0xc440a81390202 0x2054025880d0152 0x176413040a98062 0x201440882608187) (w 0x1764025880d0a4e 0x2a440b803b101e 0x2a601888150982 0x2e3a080c5270185)) (q (w 0x204459c879517a2 0x4e6025880d100a 0x4e428c8aaf0c09 0x143c54085ff1212) (w 0x20344028811067e 0x205401985090096 0x168c18b41398062 0x8220a8c2dd062a))) (q (q (w 0xc7c1b480c5017a 0x181c304878f145a 0x68446e88191692 0xb3c11d82a5065e) (w 0x1ebc0a8890914f6 0x4041b587cd0d42 0x175c025880d0982 0x177438887030bbe)) (q (w 0x205401988110272 0x200c28488050062 0x70459240bd8152 0x196c1b585d70ada) (w 0xc440a8101101e 0x189440888050982 0x12c40680bd0a4a 0x1e3a054c0a91006))))) (q (q (q (q (w 0xa1414e8471172a 0xe2416786030c02 0x1ebc2ff860917a2 0x74428780a90d46) (w 0x142401980bd0c3a 0x12c40688051022 0xa9a054c031102a 0x18143008aaf0b5e)) (q (w 0x204454a851d0e36 0x5a452b8167100a 0x12c4068031102a 0x19dc01240bd8152) (w 0x82406e8b948203 0x2f04045814d0292 0xdc44af80c5180a 0x146c51689d11032))) (q (q (w 0xdac05e85d70d36 0x59c401878f0f5e 0x1f34054816302d2 0xc440a804b101a) (w 0x3d40244031829e 0x3c43f98a8a8093 0x2a633f84be8097 0x2482018c0310679)) (q (w 0x2c01140bd89fa 0x134400240dd899a 0x2d8a06ec4cd01ba 0x21e207ac8530076) (w 0x63418441398046 0x2cc55c414f8322 0x1a44228869282a3 0xe2449a896483ef)))) (q (q (q (w 0x1562ec8054842f 0x90607f81030d81 0x157461a80470b4d 0x1a7437b87010482) (w 0xe24372874484bb 0x97616b825c84c3 0x2fba14ec00b0f31 0x11ba152c30f01e6)) (q (w 0x100420485eb014e 0x8e41ef8c850c66 0x286c33d80ad0cea 0x6e408c88770d4a) (w 0xec3fc87e1032a 0x150c31e8690814f 0x4662e085830d4a 0xa9e24b8c9b06ee))) (q (q (w 0xec438805510ed 0x308436e40558706 0x1a4c5f486750572 0x3232167c9230fc2) (w 0x139427d86dd08b2 0x21cc6288799059e 0x1a942c780f31246 0x21b40b483430c96)) (q (w 0x92401f42cf89a2 0x192c01d8119015a 0xb3c437403f8d4a 0x7842c78343007e) (w 0x2b607982f5007f 0x2f8407084e5129d 0x78401f80f3015a 0x1344153886c807f)))))) (q (q (q (q (q (w 0x29a056c03f03c2 0x1344436830f06ee 0x8e201fc0ad007e 0x172461186dd1842) (w 0x1a5433a86770b8e 0x1a9432587e10d26 0x29e01f80310b22 0x116445981031045)) (q (w 0x3cc28184fb0dba 0x1344436816910e6 0x2b61a180a709ca 0x1044081850f1619) (w 0x15c434380e71672 0x1a9443980ad014a 0x21b401f80310b22 0xd0c05384e509a2))) (q (q (w 0x38620786dc815b 0x286c31e86750006 0x192c1a180ad10de 0x2b601f80310d4a) (w 0xc3a38bb51315 0x1644352863d0cea 0x7fc0a540038b82 0x2fcc4c58ab70c6e)) (q (w 0x1644352844b088e 0x13ec36e41198b82 0xc27081190716 0xe01f80310d4a) (w 0x1a4431a88bf0ae1 0x1a9432587e106ca 0x2b401f80310b22 0x17d41f987848233)))) (q (q (q (w 0x15c4343846b0d8e 0x46434688bf014a 0x1a9428184fb0dba 0x2b401f80310b22) (w 0x22fc1bb40038006 0xe0568003014e 0x17dc0018071106d 0x4fc28589a08007)) (q (w 0x199c31a81170d0e 0x21b41b886a90b12 0x3b43f0864b1266 0x2c6433b8184807f) (w 0xfc152879902f6 0x1aa401880030a06 0x192c499886d06e2 0x198201fc0ed0fc2))) (q (q (w 0x1f841b8803f13be 0xfe07686a90c96 0xfc41b81c900a9 0xc01d88710062) (w 0xfc2ca8570807f 0x18340d9865480ab 0x294001805506ee 0x279c1824055807e)) (q (w 0x21b41c180a50822 0x20dc325803f0d4e 0x29ea053c0550d52 0x176428486df0a1e) (w 0x9dc51840ad8a4e 0xc0c170838f04e2 0x212462580ad032a 0x29401d887110ee))))) (q (q (q (q (w 0x45e41b838302d2 0x1ac42dc840d0a8d 0x21bc08cc58b0366 0x294001864b022e) (w 0x1a9c43686a9007e 0x192c08c411780aa 0x17409b4119814a 0x29410d807b0422)) (q (w 0xbc36d405d8b2a 0x5842ca805d0012 0x312c05681950606 0xe0c0b480a51092) (w 0x2643b803b10e2 0xc0412d81950159 0x46443780090172 0x29c07e811711da))) (q (q (w 0x21c432588490706 0x29400188770076 0x21b43548837007e 0x261bb80550d4e) (w 0x3b4354808d007d 0x5a416b81b4805f 0xbc1038836807f 0xe00188770012)) (q (w 0x18f433a88d101c1 0x1aac328850109c2 0x854018400983d6 0x156547877a805f) (w 0xf0202ec1b30061 0xd62046c6b5056e 0x114c1d840a78d5a 0x2e61088030815b)))) (q (q (q (w 0x1b7a070c9370061 0x11941f64117865a 0x4de3108a5f0233 0x23ca09fc3890305) (w 0x16c44fd414b887a 0x61601d887082c3 0x1e9a0d9c1690f75 0x1e120dac79900da)) (q (w 0x5a43cd41eb80da 0x81e1ea8b3683ff 0x84609480f7028d 0x23a205ec6ab0179) (w 0x13343cb42158ca2 0x8be11783cc8493 0xf3411784d10ff5 0x244c187422f899a))) (q (q (w 0x1d44025882484b7 0x1f540b48b0f1922 0x914293818f0e42 0x2c3c3a8404b8062) (w 0x12c07984bf09de 0x91412d80310b26 0x149c52986171622 0x86c20c82550f0e)) (q (w 0x1ba41ea83c30ed2 0xf9421b876d079a 0x2b2025c22f0f2e 0x12c117879707aa) (w 0x12fc1a180b48097 0x13bc41984ef17ae 0x64c3ff40ad8322 0x153a05ac3cd0096))))))) (q (q (q (q (q (q (w 0x2d427780ad1066 0x8bc3cb86e907aa 0x2ef2025c3cd0096 0x192440f892d0882) (w 0x5a4187825b0c62 0x9543c384cd0f2e 0xc41d884350f0a 0xf0c3b4821b0832)) (q (w 0x1df402585ef0eda 0x1bc53840ad8faa 0x10bc00d8a41065a 0x83c14282cb0742) (w 0x106408e812300d2 0x10ec0b483c30ed2 0x10d4124852702d2 0x106412a85930f0e))) (q (q (w 0x17bc3b6818f031a 0x1f543be84c10096 0x13443cb40ad815a 0x2b464140b58a1a) (w 0x20c24140ad8efa 0x10d446d830e8323 0x83c0348190845f 0x8bc01882c90b26)) (q (w 0x63420c83b1086a 0x12c2f7876d031e 0x1df405680dd0f2e 0x1edc0f3801a815b) (w 0x18c401881670b26 0x1db43b48157033a 0x3cc1e9804b042a 0x6463be80ad0832)))) (q (q (q (w 0x18c40c881690edd 0x1db43b4894f0686 0x3cc1e9804b042a 0x1620c8c77d0832) (w 0x6840c884ed09ce 0x1da4266879711f2 0xf4c02582150eda 0x10c4642841901e6)) (q (w 0x1df4056842b084e 0x6462c9803080b3 0x2b20d0c2550891 0xb941af40ad802e) (w 0x7fe0b281fe83cf 0x1dda0c9c1930cc9 0x327c3ed422f82ea 0x96e1bc875284ab))) (q (q (w 0xbf2138c5990ee1 0x178c63b42778a9e 0xa9e2cc84dc854b 0xbba15bc1710f21) (w 0x149c64842cf82e2 0xaee15d803085c7 0xc215ec2bd0061 0x6b401842bf857e)) (q (w 0x6ae0d58030835b 0xc2157c2af0061 0xb2401842c7858e 0xb962c580308593) (w 0xc2174c5870061 0x163401842ef8aea 0xbe62bd803085eb 0xc217ec5810061))))) (q (q (q (q (w 0xb2c018431d863a 0x7d60fa80308597 0xc2159c2b30061 0x80401842b18562) (w 0x20e04180308403 0xc203ec07d0061 0x1ec018407780ee 0x6c60d8803080f7)) (q (w 0xc20eac1d50061 0x6bc01841d983b2 0x2060408030835f 0xc20fec1fd0061) (w 0x29401842038406 0x8361068030814b 0xc2105c20b0061 0x83c01842138426))) (q (q (w 0x7760f081dc8063 0xca20dfc1e1037d 0x784168420f83c2 0x2c4453684be83c3) (w 0xf5c5e140d181a2 0x2e2406884b50962 0x132c32d87870a4e 0x29cc07e81030a1e)) (q (w 0x14240a08aaf003e 0x5a41c18269073a 0x32141e883cf0436 0x2b4213842b0862) (w 0x1df4005830f0eda 0x3463b483c300b2 0x1ab418e82c912fd 0x10643db80d10ede)))) (q (q (q (w 0x1df4005830f015a 0x8fc00f40d180b2 0x132c31a84de803f 0x10641e883cf01fa) (w 0x3214068879700b2 0x2b4213842b0862 0x7c1ce40598efa 0x5f400d401f873e)) (q (w 0xe0c02c801f02ca 0x3443cb80dd0ede 0x1df420c83c30ed2 0x106402583d3042a) (w 0x161420c40598efa 0x158c13d81dc815b 0xf3c1e9865b0ad2 0x18ac2ac40d1815a))) (q (q (w 0x16a41538541151e 0x143c2848681048e 0x19ac29684ef0df6 0x86c1e983c30392) (w 0x2f8c068878700b2 0x10c402580ad099a 0x151a068c4270856 0x55a0a0c54f00ba)) (q (w 0x46c2a24157832a 0x12c0a084ef02ae 0x46e056805907a6 0x17140abc8dd059d) (w 0x1dbc2a385450d6a 0x23e41a1834d032a 0x1e5c16b80f305e2 0xf4c06881410236)))))) (q (q (q (q (q (w 0x2b402c84190096 0x298441240ad8f6e 0x11ec09081030a12 0x1a4041801b08ea) (w 0x1da42908471082a 0x164056876d0786 0x10ac21884cd17c6 0xf3c20c8191084e)) (q (w 0x20c57440d18096 0x13bc068411b8322 0x2f8c08d801b02ce 0x16420c804b099a) (w 0x10ac2188427079e 0x46e174814081a3 0x5f63b483c30199 0x1640ce80d7103d))) (q (q (w 0x684056419d81e6 0x5f43c3819d0eda 0x13bc124417d8982 0x16407985a91366) (w 0x12c056818d0a8a 0x5f620c817d05d2 0x35c29a80a90fa5 0x36c4a340a981e6)) (q (w 0x14e429b866b12de 0x1db402c81d10152 0x86c03840a982fa 0x1dbc60d805881af) (w 0x2a40f540d781ae 0x36c06b886681b7 0x89405a886681af 0x99c09b40b590ce)))) (q (q (q (w 0x36e18b831b05ba 0x148422e866d08e5 0x39c2d48834826f 0x206c0c6814f0a92) (w 0xc3c107854f015a 0x197406b83d30096 0x16426687970982 0x263c344414f816a)) (q (w 0x740bec2e30876 0x2ce40b4863101d6 0x46c18e876d0ede 0x10643b483c3029e) (w 0x35c27783d30096 0x12e02c84cd0f2e 0x59c31880eb02f9 0x20c164801b0ede))) (q (q (w 0x63c05c820d0f0e 0x3440c881a1031a 0xf0c3b6830f1672 0x13bc26084190ed2) (w 0x164266879701ae 0x5a409b401b8096 0x2b456686630686 0x13bc025801b0a9e)) (q (w 0x35c1e184cd0f2e 0x1b405a401b80b2 0x36a00dc01b0f0a 0x19ac1c18a5f05b6) (w 0x47c01082f28097 0x3e40db405981de 0x132a056c6410c5a 0x150c31b80d18802))))) (q (q (q (q (w 0x18ac06840d78a8a 0x15141f18ad501ae 0x229401d889681a3 0x36e18e83b881af) (w 0x46e15f82b30471 0x14e0658053018d 0x159a063c029034d 0xba09bc3f903b2)) (q (w 0x28c05a414f857e 0x56c0af81290256 0xb401588f88147 0x2d61a488988057) (w 0x307a0c6c4610989 0x63e149877303f6 0x2c7a0cec44304e1 0x23c20d0c08900ee))) (q (q (w 0xc20d3c3850bc6 0x6ac01741ad835a 0x6de0ea80570472 0x8320e8cb6d1755) (w 0x3c00d41b7836e 0x962007c019002a 0x560d78089057a 0x661268253005d)) (q (w 0x116a0d7c23f0b49 0x210444f41d5925a 0x22c04d86e083d7 0xc6a029c0530192) (w 0x3a04dc113039e 0x70410641cf813e 0xb5c5ef83f6842b 0x896233811c8437)))) (q (q (q (w 0x53a00ac5cd0029 0x100c303414f8356 0x732119c49f0466 0x15142a183d50c8a) (w 0x9262d481cd8a9e 0x5c00680130035 0x26e41ea843e801b 0x5e0e080308027)) (q (w 0xb1c55880530151 0x2a424984b28153 0x936036886c8153 0x922129c06d0045) (w 0xabc64b42498686 0x10ca12cc17f077e 0x24f447c80b506a2 0xa4e079883484e3))) (q (q (w 0x151c2d483d51171 0x14ac02e854f0a86 0xafe17083028567 0x1dd40fd80b1073d) (w 0x26423a84230e82 0xaf406540b182d2 0x2c2065c16f0112 0xbbc15940b188f6)) (q (w 0x1dc08789c483f7 0x18ba03bc3ff03b2 0x2ea2159c52b0ae6 0xb460068419121e) (w 0xbbe2a782c10a95 0x19e218fc44f0991 0x17344e1432185c2 0xc7a0dcc3770372)))))))) (q (q (q (q (q (q (q (w 0xb7c14c43299036 0x45437b81a88533 0xc6208ac7a30482 0x1a02067c2df019e) (w 0x2dfa0d4c685048e 0x26436687f301fe 0xb7e17d89b0848f 0xb5c59481d516fd)) (q (w 0x43c48e41d582d2 0x24f41a281d485f7 0xc20eac169072e 0x1572196c05d05d2) (w 0x2e6c49e432f8f2a 0x73c064433d91f2 0xa6a0e7c16f1772 0x73a14dc6ad06e2))) (q (q (w 0x1234007433f8596 0xd061658bb9039e 0xd362cf859b14bd 0xdec3508b310c09) (w 0x80c12d88dc86b3 0x257c193829b0682 0xdfa101c00d058e 0x2cc62a4117822e)) (q (w 0x96e57283830b2e 0xa6e1788ba705e5 0x1c321a0c16f0681 0x73c3d3435f8c82) (w 0x299c142828d0ffa 0xd962eb80e4851b 0x299c3fe833f0f4d 0x22cc4e48794867f)))) (q (q (q (w 0x8121b4c0f305ae 0x816295856f0b82 0x17043618c2f001d 0x561bc801486d7) (w 0x211a045c08b001d 0xeaa1bac83909de 0x3422f817111ba 0xe061588c1686f3)) (q (w 0x227a1c5c4ef115d 0xd44484438f89de 0x18121c9c93d016a 0xe341de42918522) (w 0x79c11c43ab82e2 0x3f4459409d813a 0x9e613c815f075f 0x26ac34e80210245))) (q (q (w 0x229454a86fd01e6 0x146c29684ed10ca 0x2a121dcc4cf110e 0x175c5c688b30c86) (w 0x2a021dfc3f50cb6 0x2194452851b06d2 0x2721b4c89309da 0xb1c05083230196)) (q (w 0x11c423e87a70ffa 0x221a04ec00d02e2 0xc8e26783b906d2 0xbde276851b05ed) (w 0x82455a808701f5 0x2c041db823103ce 0x3ee006817106e2 0xc8c43288a505ed))))) (q (q (q (q (w 0xde2104c4cf110e 0x3422f837102ae 0xdb40bd87e682af 0x82626682088463) (w 0x9b217bc5df159d 0x9961c48265164e 0x1a2a136c5db1175 0x57c56a808700fa)) (q (w 0x1f61638171013e 0x8c411c88dd168d 0x2a4086812903ce 0x14840b387a70ffa) (w 0x1f1c0b8895f013a 0x221c00688ad0412 0x237404183fc8153 0x59c3d3809f00fa))) (q (q (w 0x1f1c0b8809d0a42 0x107c44388ad0412 0x132a04ec00d0152 0xdec58a40a9821a) (w 0x1e9c16383bd03cf 0xd44389819702ce 0x2fe40c383430692 0x22b443288a5113a)) (q (w 0x310a0cbc7c702e2 0x1e9c3fe82c70196 0x5c442e847108fa 0x340c383430f8e) (w 0x190c0aa84ca8463 0xfd43fe8b8d0182 0x23742f9808905fa 0x59c3d382c7077a)))) (q (q (q (w 0x196c0c383430462 0x1adc3e38171032e 0x221c456809d1162 0x2d6c0c4409d801a) (w 0x214c46e85c90322 0x5c44af83ab077a 0xe4463483710592 0x1f1c006809d0432)) (q (w 0x55613c8c448183 0xd600689d90069 0x6a0cbc0810359 0x77c0cb8ad5050e) (w 0x14140aa80350b6e 0x4b4429807d0322 0x1f60b882c902b6 0x11c43d387fd0195))) (q (q (w 0x1f446e885d0752 0x21941d78a95086e 0x2fe41a887130686 0x221c49e8349113a) (w 0x1f600688a51162 0x4b4065810d1871 0xcfc3fe849d0142 0x221c03e81670f4e)) (q (w 0x5c4060809d0592 0xf45fe407d801a 0xd40fe8615082a 0x2a5c0aa808f0bce) (w 0xbe432d8505090a 0x230c072403d87ea 0x12a46358c1d117a 0xb241db803d001e)))))) (q (q (q (q (q (w 0x1a8a01ec65b02e2 0x28a072c66b077e 0x20c55880cb075e 0x3941bd803d093a) (w 0x24f41a181710592 0xf600682f91162 0x10dc51a838901c9 0xd2443288a5007a)) (q (w 0x22c4443893d06a2 0x12a4054403d85f2 0x1e9c19f849d0142 0x196c1fa803d02ce) (w 0x274164888700fa 0xd444d8403d8182 0x3cc01e407d8692 0x229401f403d8f8e))) (q (q (w 0xf442288ad10ca 0xa34217403f910e 0x48c03787951362 0x16fc1a5895f067e) (w 0xe0c49e87c71166 0x3cc0b48865114a 0xfc42289811162 0xd7201ec03d110e)) (q (w 0x27c24382b70e1e 0xdc40bd885318be 0x3ea01fc00d12be 0x140c249815318be) (w 0x343d3817b007e 0x221c0798bef0f8e 0x2c5a01fc03d108a 0x1adc3e3800d18be)))) (q (q (q (w 0x3cc5f787a7007e 0xfe01e8845110e 0x324044827f03c1 0x121c23780df02be) (w 0x5bc4298085013e 0x304c449409d801a 0x257c04e40a998b6 0x3f403480a90f8e)) (q (w 0x22c41c888b30246 0x3cc5f787a71302 0xf4104888702d2 0x317c193403f807e) (w 0x93a04ec00d02e2 0x12fc3408627020a 0x17dc10480f30976 0x211404e88b10cd6))) (q (q (w 0x22c40c38351072a 0xfc01e8209013a 0x2763e38845110e 0x12844df819501a1) (w 0x3cc10484bb0c4e 0x304c44985850b82 0x8244c088b101e6 0x221c01f809d0f8e)) (q (w 0x8e201ec4cd007a 0x3446e403f801a 0x2a6006897e813b 0x2752060c00d12a5) (w 0x344fb40cb801a 0x3960068a4681a3 0x2b2207dc00d06c5 0x340424153801a))))) (q (q (q (q (w 0x5560068b00810b 0xf6a0bdc00d13f1 0x342614197801a 0x77e0068420835b) (w 0xce2053c00d014d 0x3463a41fd801a 0x8c600684d48413 0xb3a11cc00d056d)) (q (w 0x34364424f801a 0x146006805084f3 0x28a13fc00d06b5 0x3412c40a3801a) (w 0x46e006811a84b3 0xeea006c00d036d 0x2a40b882bb013a 0x2aa43d28b2c836f))) (q (q (w 0x29940f8428785ae 0xb434e428d838a 0xf6267803c856f 0x26416b806505e5) (w 0x29440b042cf8392 0x12520b0c509152a 0x18c01742f382fe 0x9e412c4063841a)) (q (w 0x144584259836e 0x2b12191c03d04f3 0x2fe41c94327807a 0x229427984eb01e6) (w 0xf443c851310ca 0x128c3358ba28673 0x229443287430766 0x144c01e88790a5a)))) (q (q (q (w 0xcfe01e887909e6 0x1a0c1a88bd11819 0x229443284f30cd6 0x224c2d5803d10f2) (w 0x21e419f8513115a 0x13ac1918339007a 0x2ecc43c43238646 0x273443c4339807a)) (q (w 0x822191c323007a 0x8a41de433f98be 0x318c19182c90d6a 0x1ad419f803d10f2) (w 0xc8c193888711c2 0x59c60c4229908a 0xce411487c68647 0x6dc15780ca8453))) (q (q (w 0xaec01f40a98152 0x28e04e80a28197 0xc9e0a983a51331 0x21ea19cc4d10451) (w 0x2a43df40038006 0xd6e1d88002867f 0x3a1aec03d0452 0x14340014363890e)) (q (w 0x20403d801a86d3 0xdb64c0886c8103 0x1f44df86f9056d 0xec438887317f2) (w 0x61c16b803d0452 0x21cc42484bf0216 0x13bc079803b10e2 0xb3c114803d06ba))))))) (q (q (q (q (q (q (w 0x21b4439887101e6 0x61e114803b007a 0x61a15bc2c70f11 0x13cc5e442c78a1a) (w 0x1a042d88bc8859f 0x2fe41a48351059e 0x2204426866b127a 0xb1c01d887f0cae)) (q (w 0x61e1ae8229030e 0x19f444287f11062 0x61e19c818706ba 0x20dc07680510f71) (w 0x1461148187007a 0xc02884d106d9 0x61a01ec03d0452 0x20e2028c22903ae))) (q (q (w 0x14401e83b11122 0xf601e8bb30672 0x1c0c10f81d31489 0x3fc38f86c506aa) (w 0x90c04c82630482 0x26c411b832e80a3 0x9ac13240ed8132 0x300c3a0418785ae)) (q (w 0x16ac38984f109d2 0x8da0ebc34913a6 0x138c17842298166 0x4943ca86e6846f) (w 0xe1c19b8509119a 0x256c01480990ce6 0x49616b82f101d2 0x3a4596824518c9)))) (q (q (q (w 0xb5c4ad82f10052 0x8fc62b40298132 0x9163fc889e8483 0x22a452f80dd107d) (w 0x20da132c59f0b36 0x3fc12d426b81ba 0x2d416f425b975a 0x9ae135887a858f)) (q (w 0x2de2065c2af0195 0xb3e300860308e2 0x21fa102c6510409 0x167462041eb83d6) (w 0x1ad410442df8b32 0x65408d82148413 0xbc447c832b148a 0x74210ac2d7067a))) (q (q (w 0xd2409241d185d2 0xcbe16b83ac824b 0x116a19bc8d1001d 0x33219cc2d71652) (w 0x23e21a4c1c918e2 0x2dd21a8c93d0486 0x24f21aec34b0ba2 0x1e72063c95b018e)) (q (w 0xdb63cc879f088a 0x26c437c837f018d 0xde628d84be818f 0x2ae41cb802b01de) (w 0xe1c55489650166 0x14521c9c0c706ff 0x1d8c3148395894a 0x74c38187070796))))) (q (q (q (q (w 0x17fc23289650166 0x31c33982d9070e 0x11e43ef40c78726 0x61c338850f0c06) (w 0x31c2ef8217155e 0x4ec21e88e285b3 0x177c55781870c06 0xb6409fc13f0ce2)) (q (w 0x2cc02840c7818e 0x23e449e89c90536 0x5444b240b385ae 0x2ce07980b282a3) (w 0x11608e80450245 0x31a0c3c26b10d9 0x11f414840b38166 0x1c9c1aa82f08523))) (q (q (w 0x60c28487410c42 0x14ea10fc21f0a1e 0xb664e486250a3a 0x1b5c091804500e9) (w 0x181416c8a810a3a 0xa4452b821f04be 0x2cc09f80f30bbe 0xe5c3694045818e)) (q (w 0x8a44b840758246 0x31e2df80b38706 0x3bc074838302a1 0x10bc0a540c7818e) (w 0xe14302813b0306 0x31c14785310bbe 0x2ce40284045808a 0x64c08184e51116)))) (q (q (q (w 0x26ac1a1826302ae 0x1ab416b87bf117e 0x31e418889f107a 0x1e72074c37f0679) (w 0x20ec3de886f0406 0xe5c0d1816302ce 0x2c8c074861900a2 0xb5c47c893d032a)) (q (w 0x3f444d896481df 0x21ec131838907ea 0x3bc45f89ab01d2 0x3a607982f905ae) (w 0x31a077c0830681 0x31e022883101d2 0x21f2074c4cd10fd 0x144024883b01ba))) (q (q (w 0x26ac10282630206 0x14607482d7117e 0x61c02884cd1111 0x1460228831018e) (w 0x31e43b84cd1109 0xb2c3cc84cd0f35 0x44c47c8195041a 0x2cc557839f02ca)) (q (w 0xc9411b81c1068a 0xb5c1c18971175a 0xbe41c8803d0cba 0x11400e81eb018e) (w 0x16401c401d80a2 0x3f414c855d186a 0x196c31484a10996 0x225c43982d707ea)))))) (q (q (q (q (q (w 0x742cf82210b3a 0xac1bc8396803b 0x3a01cc0f304ba 0x257c077404596b6) (w 0x72028c7bb03fe 0xd4200ec3b10132 0xde200ec01d01e6 0x1b3c284850f078a)) (q (w 0x64c43f80ff1062 0xd0c06e8123023e 0xbc441e81e503c6 0x66c12d80650e56) (w 0x3cc46d88f91116 0x2ce04c82d7112e 0x26416b810504b5 0x4425082d0818f))) (q (q (w 0x1940ee85510f82 0x2c8c39881c104f6 0x26432887d9088a 0xfea074c1950cb6) (w 0x98c07e80ff16ae 0x1cac17880e9111a 0xfd432d88db11f2 0x2cc07982d7020a)) (q (w 0x15cc16f40e9803a 0x3a41fa88a1018e 0xd8a059c01d0166 0x23c1b540e98926) (w 0x5ac44a413f8ca2 0x3cc4d588db00ca 0x2cc44f88a910d2 0x24c404e40b3803a)))) (q (q (q (w 0xcac295857302aa 0x2e6c0ca886f0f32 0x26ac46d8bef0686 0x61c3dc80f3117e) (w 0x31c5728c5f106e 0x2c439801d0cba 0x7601e80b3048a 0x7600e80b31039)) (q (w 0x17fc0148241022d 0xa616b84a70bb2 0x3cc23e851d00e9 0x16744fa829915d6) (w 0x2642fb80290b3e 0x172404e402985ae 0x5c41d583bd0312 0xb241b881930f7a))) (q (q (w 0x85203ac1910d5a 0xf432e832501e6 0x2a042768b0c8167 0x12413187950a1e) (w 0x2bac07988bf1356 0x153405980750a4e 0xa441881910132 0x1d600e82d7094e)) (q (w 0x58c44689f31165 0xdec1a183bd0326 0x1a8c45f86ad0592 0x1d42cf859b107e) (w 0x1d600e80291062 0xd22059c95f039d 0x1d600e807514ea 0xd741ce83450671))))) (q (q (q (q (w 0x2641a68383175a 0x7403a8169072e 0xd2c1a2832e80eb 0x31e16b8b290132) (w 0x256c11e837d065d 0x75406383a1073a 0xb5c594809902d2 0x1b14024887c818f)) (q (w 0x29bc266875f03a2 0x17844188a930a2a 0x45c08180ff0bb2 0x129c1a1819504c6) (w 0xb5c45f89ab06a2 0x2202024c0f30982 0x61a024c04904ca 0x264024411780da))) (q (q (w 0x258a024c03d022e 0x45e2f181c50712 0x12604c83490091 0x297c116861d0469) (w 0x1d820a5c383069a 0x11842f885150e72 0x1a8c30e86710aaa 0x12f20a8c5e3070a)) (q (w 0xb42f08763072a 0x26ac143814b0e26 0x5441a6838306ba 0xf403687a501e6) (w 0xb600e80750092 0xb2024c0511109 0x2ac400d402d8132 0xa6014801c80a3)))) (q (q (q (w 0x1a404188750245 0x6544b281c10062 0xb5c4d584a70536 0xb24454801d01e6) (w 0xa44578191108e 0xb445480c7005a 0x22a40664029803a 0xb400e802910d2)) (q (w 0x2224266881c803b 0x14200ec02d003a 0xa60ba82cd045e 0x2ac400d807900a5) (w 0x14607480e5005b 0xb1c3ca80470ab9 0x24f403e80b501da 0x12b40eb8038808f))) (q (q (w 0xe63358217127a 0xfa2029c5990525 0x14c25680990072 0xc201cc0f3003a) (w 0x26411240758102 0xa624e802880fb 0x1c54389816107d1 0xb5c2538099065e)) (q (w 0xe402981250dca 0x85c0234039803a 0x14e256866b008f 0x12b43358397008d) (w 0x1d2023c01d0132 0x56c0af8129117a 0x14c01580ae80eb 0xae00e8099127a))))))))) (q (q (q (q (q (q (q (q (w 0x2be4368139106d 0xaa410d80b71801 0x9c379871702da 0x14c38986cb0042) (w 0x26449e88f9042e 0xac05a84ad0cd6 0x3cc01c801d008e 0xc4c3f2855a804f)) (q (w 0x98400080590e76 0x2c5416b84a704e2 0x28042ec82730b56 0x157404080168057) (w 0xb2403a80fd021a 0x133441c87bb0322 0x58c0b6837b0156 0x1164379807d0502))) (q (q (w 0x26c40ca84eb09e6 0x23e410d88570e26 0x2d425682d7094e 0xf432e80af0132) (w 0x9c079802b1062 0xf200bc039003a 0x5e00b802780da 0x1b4015c4cd10e5)) (q (w 0xe401e80171102 0x5e079801d0c16 0x19201cc023106d 0xac01ec2c703ca) (w 0x12b446582171356 0x5c33580f30132 0xf447c402b803a 0x1b94572866b1542)))) (q (q (q (w 0xf607982d7020a 0x19f401e8c6d1101 0x9c00e802b002e 0x764c78288802f) (w 0x4ba013c0e90059 0xd0c5ce402b84aa 0xa02016c0bd0316 0xc8201ec4f309d6)) (q (w 0xfa023c03f002e 0xb9c01f4053855e 0x1962dc854280b3 0xc6c18b81c308fd) (w 0x1f621e82a680eb 0x2643a08bd100e9 0x25140ce894680eb 0x153c5cb81cc8157))) (q (q (w 0x18f41bb80af802e 0x25ba05ac5c11756 0x5c00980b78492 0xdbc0e481268027) (w 0x2dc37d40bd8bb2 0x143c28c8b4e816f 0x33c36240c78bb2 0xfac25d87370f46)) (q (w 0x155c287804f0c46 0x17640e48b931146 0x92c00c8064809f 0x5c02e802f0a9e) (w 0xba402e80b48033 0x11c0074065802e 0x11e22286c30bd2 0x17fc0e4850f180d))))) (q (q (q (q (w 0xd341348773031e 0xb4205ac77f02d2 0x247c326863501f2 0x5c30483770aca) (w 0x2cf413a8058819b 0x3a4516809f11ca 0x140c00a816f010a 0x1742a7895f018a)) (q (w 0xaaa00ac0170106 0x1dd40e9806f0bb2 0x1074382898f0e36 0x29142878a81152a) (w 0x13bc2768a730bfe 0xaaa02cc017047e 0xf643f98a510e36 0x148428781590162))) (q (q (w 0x2abc11f810300b2 0x142400f839d1552 0x5a41c1834d04d2 0x9a415080b4803f) (w 0x2794584824702d2 0x16604c8169003e 0x143c290850900f9 0x16e4209809c80fb)) (q (w 0xb2440d8171076e 0x17442387c9063a 0x2c6032801705d2 0x2da05ac05909de) (w 0x2d405880170cd6 0x5c02c805d05d2 0x2d6198899e8163 0x2d405bc0290f51)))) (q (q (q (w 0x1f2445484ed1612 0xa443a40cf89de 0x1f2430480cf01d3 0x13bc28b8375103a) (w 0x4cc08e40cf802e 0x39c28d8b090a1e 0x1ab441f820f060a 0x17045a6835f1202)) (q (w 0x139427384ed019e 0x2c404c80590a9e 0x2c843c940cf802e 0x23c42c281670bae) (w 0x25bc24485a900fa 0x1aec33586fb0352 0x17dc28b852d108e 0x2da076c01708c6))) (q (q (w 0x5641ec842308f6 0x142429089e50a1e 0x20743e4860901d2 0x2c406780ed08c6) (w 0x2de00b809900b2 0x2a3c25f86271511 0x142428782a70882 0x6a44b7848900fa)) (q (w 0x118c05b866b0df6 0x33c04c85f70a5a 0xbec46c407d802e 0x6ec323835f0036) (w 0x39c18083050d0e 0x153c290850f02b2 0x2de00b8609107e 0x6ec57a828503d1)))))) (q (q (q (q (q (w 0x12740e6883d032a 0x18242e08585027e 0x2dc0b38793002e 0x20dc3d9820f169a) (w 0x33c05880590a1a 0x9fc00b807d0b82 0x39c3d6407d80fa 0x17418e83010b72)) (q (w 0x6a058c0170a9e 0x5c40d868f0afa 0xb24106802f00ae 0x153c02e82e9063a) (w 0x5c0804057802e 0x257c3048026816f 0x5d405b80e5002e 0x263c0f981fa819f))) (q (q (w 0x1d0c41e85fb012a 0x142458a88f100c2 0x16c428784891552 0x210c4a2896f0b66) (w 0x145c41f8375108e 0x2c43e440e9802e 0x5c18e881b0152 0x1f407485170d6e)) (q (w 0x2d2058c09900b2 0x1ea443a80b59612 0x3b627788a909da 0x17cc0448a2f0ad9) (w 0xffc0cb83bd013a 0x172c00d8097021e 0xe3c295865b01da 0x1f243048171018e)))) (q (q (q (w 0x139c276838b103a 0x206c29684e509de 0x7cc04a40ed802e 0x23c4030898f0bf6) (w 0x16c42448a811552 0x25144b7850f0352 0x118c3e487c50cd6 0xf2465540f3802e)) (q (w 0x142429080330a1e 0x227a080cb0913ca 0x2742f9804f088a 0x5c440d850d077a) (w 0x22bc5a587a9103a 0x772082c01701da 0x227c3ec83dd05f6 0x20744578099009e))) (q (q (w 0xe9431d80250c7e 0x34408282b501ca 0x14344578b4b0f52 0x3a407680f31036) (w 0x1f405885170d6e 0x34600b809900b2 0x1d0c04a81f3131d 0x18441885b10bf6)) (q (w 0x2aa428488f10a1e 0x25144b781a90912 0x3b423180d10cd6 0x1f407485170d6e) (w 0x5c058809900b2 0x1afc06687b28163 0xbd400640d191fe 0xabc227801700ba))))) (q (q (q (q (w 0xb8433780e9807e 0xc7418083030c82 0x153c2728b4d01a2 0x3b600b805d0a2e) (w 0x2d2c06880150f25 0x145c47f88430f66 0x3a2079c01700ba 0xb8425f83d508ae)) (q (w 0xc0418185b901ce 0x3b40798371063a 0x3a600b805d0a9e 0x6ec304863505a1) (w 0x1ecc0688693123e 0x2d342a788ff0d7e 0x59c05a40d1802e 0xed43a140b589da))) (q (q (w 0x139c1ee8459083a 0x2d3a076c7c109da 0x11141ee85d708b2 0x1efc076851f0a5a) (w 0x19f427680c70c66 0xd2076c52d09ce 0xacc2b985ed0d7a 0x1e7c1b6852b07ba)) (q (w 0x2dc02880170a5a 0x5c4af81710422 0xa0c2eb82ce806b 0xfc04e85a903b6) (w 0x6e404b8079185e 0x172c072801b004e 0x2d401a87990ff2 0x13b4063800b0a9e)))) (q (q (q (w 0x2dc29684e70cfa 0x139407681710422 0x1b6401a40b5802e 0x3b405a859910e6) (w 0x19f42968831018e 0x2d3427684e70016 0x5c28b84e501a2 0xa140088026816b)) (q (w 0x17b4216860503ba 0x11141ee87d90bae 0x2c23c804f0f7e 0x20c45a587890c66) (w 0x1f405880e9016a 0x252008c09900b2 0x77402188eb07aa 0x15cc23485ed08b2))) (q (q (w 0x1efc22283dd0fb2 0x1e24319800b009e 0x2c407480b51696 0x4404c805900fa) (w 0x2d4418810102c6 0x16403e80b101d2 0xcea008c52d0132 0xc7c0428a2d021e)) (q (w 0x3c1078793107a 0x1af401f4085802e 0xdb429585730bda 0x5c29680510f3e) (w 0x344281808480a3 0x21600b895f06ee 0x2dc01a80510189 0x2c28b804f010a))))))) (q (q (q (q (q (q (w 0x4040b18b4b06ee 0x1f407480b51062 0x1824296809900b2 0x5c00880b112be) (w 0x9a008c51709a6 0x18244af8a37050a 0x20fc53b87c10f42 0x20c45a5801110e6)) (q (w 0x2c407480b50016 0x5c04c805900fa 0xbc00c80528023 0xca4181807b05c2) (w 0xbd402e854f1036 0x73201ac017063a 0xd0c027c017130e 0x19ac02e81691276))) (q (q (w 0x16e44c44051802e 0x24ec1a786d080b3 0x153c02c407d82d2 0x540664059802e) (w 0x2162fb8034802b 0xa04ac4cf06d1 0x42058c3b1099e 0xd8415f4095812a)) (q (w 0x13bc02840b5802e 0x297403e40518b06 0x290c028807d89de 0xd0c02c405180e2) (w 0x2540288010818b 0x19ac062893a80a3 0x179446b8276812b 0x128c25d80e70602)))) (q (q (q (w 0x17405284cf10ee 0x1f400b85890a9e 0x20c4058867d09de 0x9da028c01100a2) (w 0x17403d840d089e 0x13bc04a407b802e 0x1f60b4850d0006 0x6405c826f007d)) (q (w 0x153c05a807b005e 0x1f200cc01700ba 0x133c2c4805d014a 0x6a017c0170022) (w 0xba03dc07900fe 0xbe02881691282 0x17dc2868035106d 0x44028802f099e))) (q (q (w 0x65414281ec80fb 0x206c51b8059076e 0x1a8c1bd8a39037a 0x2c4277866b1696) (w 0x16240e4850d0bb2 0x14344384059802e 0x1f401d8059099e 0x4601780510022)) (q (w 0xc0a017c0170581 0x5c0de4051802e 0x1f600b830880b3 0xdca03fc0170601) (w 0x5c1a94095802e 0x2e600b81a48163 0x153a062c017092d 0x5c17040c7802e))))) (q (q (q (q (w 0x34600b81ba819b 0x302072c01706ed 0x5c2bf40c1802e 0x3b600b860881d3) (w 0x29ca079c01701f5 0x5c18740fb802e 0x41600b82ea8203 0x2b1a086c0170269)) (q (w 0x5c35e4125802e 0x4ce00b86c6824f 0x122209ac0170ddd 0x5c3924139802e) (w 0x29e00b80a6827f 0x3da0a8c0170915 0x5c01240f7802e 0x55600b844e804b))) (q (q (w 0x172a07cc01701f1 0x5c1734157802e 0x18600b806082b3 0x2920a0c0170281) (w 0x5c02e40a5802e 0x56e00b831c80bb 0x8420afc0170361 0x5c0d54161802e)) (q (w 0x36e00b80da82d7 0x320a7c017029d 0x5c51d400d802e 0x2b600b80ac82eb) (w 0xbba0c3c017063d 0x5c08a4189802e 0x5e00b832c822b 0xe6c31382dd00a9)))) (q (q (q (w 0xe0c4a481a708c2 0x15633581c915e6 0x4620c5c5e9007d 0x131c4788347069e) (w 0x63e26688768233 0x1fd40c9cc3b0975 0xc6c2308627022a 0x1940e48af31292)) (q (w 0x220404c852d0706 0x9fc41c40658022 0x4a032c01100ca 0x17417484651096) (w 0x264296805514be 0x194444866b1102 0x15600888850982 0xa041c381390155))) (q (q (w 0x65402784f309d6 0x30ac0f7828d052a 0x3b4014879b00e6 0x220404c852d04a2) (w 0x20e402b81c90f76 0x194444866b00aa 0x4444285850982 0xb7408a8108809f)) (q (w 0x15618a831b0c4e 0x13e008804f0499 0x54429580c7008d 0x13c43f865b011e) (w 0x441268011110a 0x13e2678886808f 0x83202bc011008e 0x2d408d83831762)))))) (q (q (q (q (q (w 0x160c063805d014a 0xec43f892f020e 0x1c441c40658022 0x221c02b886d00ca) (w 0x11e0088885008e 0xf40094057899a 0x4404c88f10b36 0x3e400d40138706)) (q (w 0x260058008807b 0x166c0e481a700a9 0x23c4232866b0736 0xac00d400b8706) (w 0x159c3da84af07f2 0x44c54787f48057 0x1564a4831b0c4e 0xd9c361802b0382))) (q (q (w 0x34402e86d10016 0x31c29685850026 0x166c2eb806d0022 0x1194335839b0132) (w 0xe0c004881d11e2 0x5a004c057008e 0x39c03481590236 0x31c0e0811d0242)) (q (w 0x5a005c10700ba 0x5943d387fd0596 0xe0c2de81c10016 0x15c00484d110f2) (w 0x7242de400b808e 0x18d431c8334802f 0x2ec4257856901ea 0x5c44e852b0d86)))) (q (q (q (w 0x41c4eb87c707ce 0x16141c180c710f2 0x11c02b80090016 0xa02004c04709a2) (w 0x238a005c8f10b36 0x1b401c402b840e 0x1a626887b080cb 0x28c2e7805b0035)) (q (w 0x4d42078093012a 0x54c16180250c7a 0x31c12883bd1492 0x7f4047c5850d6a) (w 0x1c43e388e10412 0x1a435a80650b0a 0x2402b80110a9a 0xec3d84069808e))) (q (q (w 0x27404740a3907a 0x22740a887c711c2 0x1a403280a300e2 0x11c00480570022) (w 0x1b426888ac8013 0x11c004805710ee 0x242fb80148013 0x1eec428879b00ba)) (q (w 0xe442fb865d0d7e 0x4402780110012 0x540428838802b 0x111200ac0110012) (w 0x21fc5f1810f0676 0x3940868c5b030e 0x1e6c0b181b3017a 0x1afc1078813073e))))) (q (q (q (q (w 0xe4400885f70cba 0x5400482a10706 0x444448011009e 0x13e067879a808f) (w 0x15e2fb8c290f76 0x7040e487d910fd 0x188c0c988e280cb 0x228c2ab8a9308c2)) (q (w 0x15c00440698bb2 0x5403280471072 0x1a200ac0111112 0x11e0e48b93022a) (w 0x17dc00980351071 0x2400a84c10022 0xaa01ac2f500ba 0x109422c89570666))) (q (q (w 0x11141ee85730bae 0x19ac33e85f7018e 0x54023887f0a56 0x2444084c1006a) (w 0x56008852d0132 0x62015c011049a 0x29417280090bee 0x66008802b110e)) (q (w 0x221c01d8b9310fd 0x21b4083801900da 0x460048011002a 0xf645e54015899a) (w 0x14543af87670d8a 0x19c42aa846111c6 0x2aa4081861d0c3e 0x662ec8b8f0d46)))) (q (q (q (w 0x13dc37580d316ed 0x242421182dd068e 0xd641088b08057 0xe0c0e184b70305) (w 0xa5c1458712808f 0x1a607f8c2480cb 0x27142eb80fd1945 0x280c43883f9026e)) (q (w 0x1f405781550b52 0xfc07280cd0cee 0xc414282b1057a 0xbd402e85f7018e) (w 0xe4428829d0106 0x2a8c03e408f80da 0x14ac0a080e507aa 0x188431388c910e2))) (q (q (w 0x23c0e0894905aa 0xbd4009881d0f72 0x31c03680390706 0x17400a80110012) (w 0x20741ad80048027 0x297c58a855280bb 0x7e41f3866b0706 0x21442282f50706)) (q (w 0x2ec443c805d020e 0x41c04288450706 0x24009801510f2 0x782009c01109a2) (w 0x25c1fc80c9140e 0x1ee424d818700f2 0x49c1078813053a 0x94c32e85f7103a)))))))) (q (q (q (q (q (q (w 0xe7c0b180d50686 0x15cc29582a10706 0xe400980bd10e2 0x54008806d0012) (w 0x150425289e2810b 0xbdc34085a910b2 0x23c409d8943068e 0x14ac2b980850cd6)) (q (w 0x2f402380d510e2 0x21cc01c83830542 0x2404c80c700da 0x21600980150022) (w 0x132047c18510f1 0x144c0da856109ca 0x41c3e3805f0a22 0x19f42fb852d0d72))) (q (q (w 0x19ac1b7808f0722 0x54009808500ba 0x4426880090022 0x2ae62c8878809b) (w 0x23c41f385d7091d 0x21e408381f90636 0x54042801300ba 0x71c18686fe815f)) (q (w 0xf1c27984ba818f 0x24a000c00101e2 0x62427c84ff013e 0x5540b0809505da) (w 0x418880430036 0x31c546831905aa 0x634288896d04a2 0x229433585f70a5a)))) (q (q (q (w 0x1f1c0bc81070946 0x24009805d10f2 0x13400880150f62 0x4d4057837b010a) (w 0x2ac44e852b0ae6 0x2400a8013010a 0x50a000c01109a2 0x1ec05940098182)) (q (w 0x6fa008c49d01da 0x19dc01f4013820a 0x31415e82b103ee 0x9bc3f540158002) (w 0xfd407481f703c2 0x407280c5004e 0x7e080801e8087 0x185a026c0010132))) (q (q (w 0xc4471819507ae 0x29145c481c1094a 0x215c59c40318a4e 0x178401880fb0616) (w 0xe741a68aa90296 0x2abc1428383027a 0x7041b2403184d2 0x46407d8a450bfe)) (q (w 0x3b4040803110fe 0x9a41ce813d155e 0x6441c1887d069a 0x186a018c001110a) (w 0x2ee435d88ab0baa 0x3b4165807b093a 0xc40b181ff0092 0x1eec44280990322))))) (q (q (q (q (w 0x2222018c001009a 0xa7c368879b0022 0xe0c134813d050a 0x33400980b48023) (w 0x44c47340138002 0x1f3c23287f501e2 0x222433582db11e2 0xfc0608013018a)) (q (w 0x1ec24e88ab13da 0x440b181ff01da 0x21f404c8031041e 0x1341c187bb110a) (w 0x22008c001069a 0x37c1c083e10dc6 0x5540af80870082 0x257c01340098036))) (q (q (w 0xbda018c0ed02de 0x22244e988f11822 0x9a409e82850062 0x1e6c1c185f710fa) (w 0x22018c00110a2 0x20c018816301da 0x21443cd85f700ee 0x257c021400990fe)) (q (w 0xd1c119403181da 0x222401fc5ab1286 0x35413481630062 0x241508047041e) (w 0x17dc43e86bf0132 0x21443cd83830f76 0xe0c00c800110fe 0x2641a68011009a)))) (q (q (q (w 0x9c35f80148013 0x3943c98a6b01de 0x1ac03780ba8023 0x143c20e87430eea) (w 0x139c4af801102ce 0x20e4076837509da 0x1844c74015907e 0x1f3c0d481391502)) (q (w 0x9e59c866b128a 0x2a043ca8323131d 0x211c4af80111536 0x2ce431880eb004e) (w 0x20e407680151076 0x2aa2018c001107e 0x25140d480270272 0x257c00840278cd6))) (q (q (w 0xc40b38027108e 0x20e4076883b002a 0x1ecc0808001107e 0x404c80091072) (w 0x21b4424801e8013 0x260008009106e 0x9440b8809d076d 0x560ad80e08023)) (q (w 0x56c15d816b0415 0xb2435680da803f 0x57c03f403186e2 0x5ac03140418036) (w 0x102021c38d013a 0x174c514404182aa 0x53c00840498bc2 0x20435b82c90322)))))) (q (q (q (q (w 0x1360ad80ed0152 0xb2401881910085 0x2cbc10e404382b6 0x20ac109405d84da) (w 0xbf409b81d90bae 0x264277802680c3 0x2a6c0248a26804f 0x28dc0e0850905c6)) (q (w 0x204053801502c6 0x17200ac15b0266 0x176c56f85ff02ce 0x1f14024c5d90186) (w 0x2641c88527002a 0x5600087c10f7a 0x1ab410c810d0089 0x11f415b40458592))) (q (q (w 0x56c0ec80610426 0x1143e2804105fa 0x20412880150f7e 0x9c3e4815b0266) (w 0x41c887bd0f82 0xcc2878b4e802b 0x59c23e85d90a12 0x176000879d1116)) (q (w 0x12604c85270091 0x2aa43ba806b017d 0x143c1ac8a810846 0x59c23e85090066) (w 0x56c1c880490f3e 0x11f43d040338132 0x33c02e80331586 0xdc433e809902e2)))) (w 0x84a019c04300ce 0x1040ec801f00a6 0x3b405b80450102 0x7e17e837102b6)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229),(1,136903559970902),(2,139104865665144),(3,131957302001805),(4,136354475802710),(5,37782474043190564507631678),(6,70124560555203011552534568),(7,14631420108),(8,869295894964830367),(9,9002857887516893478953),(10,869281596011364392),(11,56630687809577),(12,34156065577780444559589438),(13,9798992004),(14,2150098843603495085123523357753348),(15,9335092951021409001512),(17,1013427576855535702),(18,137451907014815),(19,563008234316374080),(20,1085473623739875473),(21,2535563670948496279326200072355884),(22,9335137996365679403073),(23,1548461),(24,1139543209829449768),(25,626467181045999494117376835624),(26,138546787582048),(27,6936718953624573739141),(28,1013427572023410752),(29,2040039),(30,10000416902),(31,20771479608898339293588764815945760814),(32,8855283933275399176232),(35,62126769430569),(37,4612190477667524943894),(38,76171477229706724928380968),(39,626470203692689021904746184720),(40,1098981675520901284),(42,170161456337578080168152055788082290802721),(43,626465367657270046884779860006),(44,16711688377),(47,35736879546385),(50,14905478176593219559465),(52,155656),(54,991319),(56,16711688304),(58,32039854985043496178884630),(61,9799082121),(62,1098981675118133396),(63,103366442385556),(69,119860593041549),(70,72846082535912671599255712),(71,117655798071382),(74,846764701547389068),(76,67),(77,262474420603605167775211069461),(78,106115691282591),(80,74961075454362627395952760),(81,117660629909568),(82,16711622696),(84,1153027619828260904),(86,16845742213),(88,1423172670715281452),(90,134152969453732),(91,139101174456479),(92,1315075283132653572),(94,62129319714857),(96,1548462),(98,2072821),(101,106115355779112),(102,1532083),(103,9335133483418055336081),(106,508942496182009897),(107,8053940326),(108,131949717749847),(110,16980385985),(113,2535581006945598112343154783273004),(114,2072765),(118,14429708435),(121,9445872513900143394990),(123,1220755),(128,125350835830825),(133,309519165886922851918858076226),(134,17181941979),(139,6912598057),(140,309518863655463425418335862830),(146,3910998007541573992492),(151,1126020866947776659),(152,134704940146875),(153,16980050067),(156,58278344630316),(159,138001058660500),(162,1013422626436186257),(169,132504104681649),(171,990895282853126277),(173,12953526312),(176,990895282853240979),(181,11611185192),(186,1315075283132653589),(189,9445746381770670342318),(190,2535556246633323034782296531156996),(192,68009752068149049088393352),(197,1085498917339480236),(199,131956495745110),(200,16175145000),(208,53199119357156548477509672),(212,68727664771117),(214,76473450290568017609179296),(215,62127776178221),(218,136353804320784),(219,9445602263833815277608),(223,1026915284114505769),(229,15091224617632510558212),(239,132503634845841),(243,105011749986407),(250,97317987590184),(252,47833453936662),(256,128104984256552),(260,1085491218207932575),(263,136352328261673),(268,139104395829441),(273,1117016417478754424),(275,136904230830166),(280,8892321541560777040020),(284,869292045533061262),(295,77380292445406010682081439),(296,1581245),(299,138554371768461),(300,9445746381770670202920),(309,1013427572224737344),(310,2292184664061616232033422217265196),(316,136353804157048),(318,2535563674273485014131398117015596),(320,309517049897745089800708833342),(338,6913040431),(342,123706870472837),(343,106114751782952),(356,132504104607784),(361,32038969419713175794016260),(377,616562148762744643301225062501),(380,132506789404712),(381,9076766473647597805703),(382,15638257704),(383,1783483729977917484),(387,123709890871443),(392,3763487110841554223108),(403,72844901908257108244291734),(411,76473450434699700372865184),(415,9445768899768806588456),(427,6174761028),(431,1139540462862303411),(435,126458199482470),(461,563017027993190445),(465,1153054010859167937),(472,1015895),(474,224876770435104),(498,125358017388676),(514,14462679743887972073488),(526,15053020599040051101762),(529,15053020595190753755202),(532,15089733912412425437188),(657,4501469472579868147734),(660,68726389661761),(693,6778658893),(743,855786744276312206),(767,901179),(776,8301967182756440096913),(793,16980295838),(797,1112493574183149727),(812,68727060881473),(847,74357793388417197140197542),(869,1751958533056086060),(890,3350817),(904,14499618272979467206722),(917,2751627271),(921,68726725025851),(929,14610298737421724516418),(935,12953329760),(940,307041169819187842248950251586),(941,3318109),(954,224854557327368),(960,557139817840438243338027688081),(965,112710613344391),(970,218257487486980),(999,8389435469),(1018,32040076382002279371784212),(1019,68726255394893),(1033,62126769553425),(1038,16913186940),(1045,97314363261008),(1048,16107044928),(1061,37782843005097485424771138),(1069,745540),(1072,123709890871429),(1077,62125158727697),(1139,3910988990995329368068),(1141,8560329696077518348423),(1144,8389509182),(1153,1153060608666992819),(1156,262470492037476332793191841836),(1160,1044962114592628775),(1172,309521886228302928163606642770),(1181,4362567712),(1186,8389361724),(1187,8389492796),(1188,4362485798),(1190,59380406648900),(1192,563017031214735437),(1206,5839142982),(1207,8389492828),(1209,633893309312739967149812801637),(1210,633901471333153050184327495884),(1224,35736879628305),(1235,68726054076475),(1259,712774),(1302,1071970524056510609),(1319,62129320009769),(1324,56631627472937),(1325,499956188252192790),(1327,8188182593),(1332,5838635016),(1344,1783483733065171010),(1357,53331481591825),(1364,507923),(1367,401455),(1376,68727060865084),(1391,62129320009773),(1409,62870046294216368882516103),(1413,59380540940324),(1417,55531578957860),(1431,56631426162767),(1436,6778748933),(1439,563012083211083824),(1445,62128917282833),(1490,1085491220020068545),(1537,7584186447),(1556,62125158744081),(1563,55531914207237),(1567,1103486374928408735),(1616,463926289976598566),(1617,7382507542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2693847 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1dd4035806f0395 0x2a6c287841d1502 0x10e04c81671696 0x54026801f0065) (w 0x240c02840158012 0xc404e816b0b92 0xdc4062815b0d5a 0xce07b803c8063)) (q (w 0x54004804d0f75 0xedc597882a807b 0x642ff837b04da 0x21fc29385d915be) (w 0x2204426887d003e 0x1eec018888506e2 0xf4000815b0e9e 0x40200ac0150012))) (q (q (w 0x16b44a6401f8002 0x62c30a403187ae 0x95c00784910122 0x51c0a6812b025a) (w 0x42bc82510462 0x7c40cf801c807b 0x1cac08f831303de 0x1cc034803d01ce)) (q (w 0x213443e80290f36 0x296443f80011102 0x2c1c3884b08b2 0x1eec3e784e509d6) (w 0x213444088890e9e 0x76000888510fa 0x14bc39189a70161 0x239c26c885b0f2a)))) (q (q (q (w 0x1a040d481390502 0x1f3c33589451672 0x1c4443584048053 0x4e46018199035e) (w 0x7400585ab1582 0xe44076802909d6 0x220444487bb0f9e 0x400f887d109a)) (q (w 0x2b417d801a8017 0x27407986350c7e 0x3b405b81ad071a 0x43400787bb0e9e) (w 0xdc444286ad0432 0x181c0f18056801f 0x21f42b585ad1626 0x11dc302401d8002))) (q (q (w 0x17fc0b680650053 0x1d6c2ee86f5076a 0x13d43ac875d0eae 0x19f41c8801d09ae) (w 0x764268881001e 0x1cc61480690851 0x1d0c37a83b502da 0xa8c014403d8846)) (q (w 0xa62fb85dd009e 0x66429982d30c51 0x33c02b879b10d6 0xf433884a506ae) (w 0x7459c80310052 0xe4400785f70f76 0x443e8881109a 0x54004801f0016))))) (q (q (q (q (w 0x10c0d087988017 0x21dc02080cb0022 0x20743568133016e 0x9c12880a902e2) (w 0x56c439886f0f72 0xe44005886d0202 0x9f2004c0010012 0x2e1a3834f054a)) (q (w 0x2a007c4cf0011 0x2124284893b0a1e 0x21bc001816910e6 0x4004865d011e) (w 0x23a005c00f106e 0xc424865d0216 0xe000886f10e6 0x1c4004800b044d))) (q (q (w 0x3c43680030012 0x2628680038012 0xcc008816b00fd 0x6fa005c15b04a2) (w 0x296c025400f806e 0x561c18ca303f2 0xe0c00181070a45 0x7e0368002803b)) (q (w 0x21fc038801d1071 0x19ac00f88870076 0x7600180090762 0xec433584a31251) (w 0xec43f85d90a4e 0x21f4001806d110e 0xe000801d0012 0x44378009899a)))) (q (q (q (w 0x99c02a839e803b 0xe0c0018517155e 0x7e3358a5f08ca 0xa00ec06d0039) (w 0x74449802789a2 0x1e5417f401d8002 0x30dc4a4831b1942 0xe0c29381c9022e)) (q (w 0x5944c840298132 0x269c04d817c8063 0x129426b852701e2 0x1f3c01581190fea) (w 0x11940018517003e 0xe6c04c88f10b36 0xe0c00e8aa90cd6 0x944046817a803f))) (q (q (w 0xb240ad86b502fe 0x4340b983368057 0x1aac0c8802d0a02 0x2443d80030c66) (w 0x14040868336806f 0x5dc2bc802d0d56 0xc4014879906ce 0xc43d8633006e)) (q (w 0xa60048873003a 0x20dc014801f106d 0x2400180230012 0x14200fc003031e) (w 0x134443c4023837e 0x7e0018009003e 0x7c08380150039 0x76036801e802b)))))) (q (q (q (q (q (w 0x7e418d891111e1 0xb6294801e8053 0xa2018c4c104f1 0xe0c016889d05f2) (w 0x7c00e8031020e 0xb40158844805b 0x1f1a015c003003a 0x4fc097402d803a)) (q (w 0x4a40178145037e 0xab405080f702c2 0xbe000822302e6 0x4c0a481310115) (w 0x77c16280c10256 0x28b4111802f0572 0xf9c52f87a70bae 0x5cc4eb849900be))) (q (q (w 0x14458866b005a 0x13040018391041e 0x7c00e81070056 0x15e42f389748027) (w 0xe8c1118017113a 0x1ad4015801f174a 0x74009884501ba 0x5e00080030932)) (q (w 0x3e000800f00f9 0xcc193805b0b9d 0xb0c066812b001e 0x1ad412783bd02a6) (w 0x3e12881790412 0xac007837b002d 0xc0098845005a 0x3e00184d1003a)))) (q (q (q (w 0x3c00f801501b1 0x2f4007c00f1062 0x23aa009c0011116 0x55c00d878b07ca) (w 0xbf4072850102c2 0x1ee40bb801910e2 0x21ec40987990936 0x212400780030a2e)) (q (w 0x41c1800910e6 0x5d41cc8122802b 0x1bdc30380b90042 0x242436587f71626) (w 0x177c2ee8347069e 0x23c44b7894709ae 0x16ac1c188731092 0x24437800f002a))) (q (q (w 0xd7c01140158002 0x6c58180070112 0x4cc24d807b02ae 0x3c2fb80c50a02) (w 0x1e000800302ee 0xd0c003803f10f5 0x1e643dc804701aa 0x21c401d8813041e)) (q (w 0xe0c00a82a1149e 0x21bc424800f0722 0x1e000800910e6 0xc00384cd04d5) (w 0x5e527800e802b 0x2400380390005 0x21bc17980148033 0x21e402c808f001e))))) (q (q (q (q (w 0xc00388370032 0xec4003c0010012 0x5603680068013 0x54449803b0025) (w 0x196400740138002 0x227417e80288033 0xd41c181070032 0x13040018517000a)) (q (w 0x160138015000e 0xd3c2ef85dd01c5 0x293c5608b3f01ae 0x4c1d885ab0e66) (w 0x1c00780050542 0xeda002c099002a 0xc0bc800f03ce 0x65405a401384a2))) (q (q (w 0x32c1d38b0b187e 0x2400785ab0026 0x4e128815b036e 0x8ac0b582fd0019) (w 0x2e0ad80110016 0x18f410081f50d3d 0x9431d8c3f016a 0x2c15780cb074e)) (q (w 0x9440db8013113a 0x2114449815b0f8e 0x3c00280150bee 0x2b04007400b8002) (w 0x4941218b0a801b 0x342ec82a50bfe 0x20ec41f80a30b56 0x400780070982)))) (q (q (q (w 0xc12c87bc801b 0x3c00189730002 0xc00686b3067e 0x2c052803b0012) (w 0x1e40c0400b800a 0x572006c49b012e 0xc1c044809f013a 0x2840b08129012a)) (q (w 0xa1415181b50936 0x5400384c1001e 0x46128800302f2 0x8ec2ee851100e9) (w 0x2294422809d167e 0x1f1c4a881070016 0x224c3358007000a 0x40078009002a))) (q (q (w 0x16ac00886068027 0x3c00487c71126 0x2c0028015108a 0x29a400340098002) (w 0x3ac188896c8033 0x2423b801901e2 0x1c44984a3002e 0x540058073001e)) (q (w 0x71c61440018002 0x6005800f0002 0xc04b82390019 0x58409487808013) (w 0x55c3088860801b 0x24006801b0222 0x440098001036a 0x9443e381790016))))))) (q (w 0x211400384c10006 0xc2688005002a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h15 h27 h28 h42 h44 h47 h52 h58 h59 h63 h64 h78 h91 h100 h108 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2693847 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4017,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1028,(R u108 (R u100 Z1846 100) 108),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u100 Z183 100),Z4135,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1171 85),(R Z2034 u36 36),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z516 12),Z1335,(R u78 Z2371 78),Z3498⟩,⟨Z823,(R u27 Z1558 27),(R u100 Z2683 100),Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1052 21),(R u37 Z1885 37),(R u57 Z2925 57)⟩,⟨⟨Z336,Z4154,Z336,Z336⟩,Z1200,Z2064,(R u63 (R u47 Z3231 47) 63)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1435,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3599⟩,⟨Z901,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),Z3912⟩⟩,⟨⟨⟨Z87,Z4074,Z87,Z87⟩,(R u21 Z1080 21),(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨Z400,Z1222,Z2170,Z3317⟩,⟨(R u78 Z715 78),Z1496,Z2588,Z3663⟩,⟨Z936,Z1658,Z2790,(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4095,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1133 21),(R u47 (R u37 Z1969 37) 47),(R u108 Z3088 108)⟩,⟨(R u65 Z449 65),(R u121 Z1268 121),(R u101 Z2322 101),Z3384⟩,⟨(R Z776 u111 111),(R u78 Z1532 78),Z2639,Z3753⟩,⟨Z989,(R u100 Z1751 100),(R u63 Z2823 63),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1035,(R u108 (R u100 Z1855 100) 108),Z2887⟩,⟨⟨(R u78 Z287 78),Z4139,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1188,Z2045,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u27 Z528 27),Z1339,(R u63 (R u47 Z2385 47) 63),Z3506⟩,⟨(R u21 (R u1 Z847 1) 21),(R u63 (R u27 Z1571 27) 63),(R u100 Z2687 100),(R Z3897 u15 15)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4044,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),(R u101 Z1892 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R Z349 u69 69),Z4158,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1204,(R u121 Z2102 121),Z3303⟩,⟨(R u78 Z645 78),(R (R Z1445 u76 76) u91 91),Z2511,Z3604⟩,⟨Z908,Z1643,Z2753,Z3916⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4083,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R u121 Z2945 121)⟩,⟨Z404,Z1226,(R u108 Z2206 108),Z3322⟩,⟨(R u78 Z721 78),Z1507,Z2592,Z3670⟩,⟨(R u27 Z945 27),(R u37 (R u1 Z1677 1) 37),Z2794,(R Z3979 u15 15)⟩⟩,⟨⟨⟨Z141,Z4099,Z141,Z141⟩,(R u21 Z1143 21),(R u101 Z1987 101),Z3105⟩,⟨(R u12 Z462 12),Z1288,Z2332,Z3446⟩,⟨(R u12 Z796 12),(R u78 Z1538 78),Z2644,Z3767⟩,⟨Z1001,Z1785,Z2839,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1039,(R u108 (R u100 Z1862 100) 108),Z2906⟩,⟨⟨(R u78 Z293 78),Z4144,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1192,(R u100 Z2049 100),Z3206⟩,⟨(R (R Z562 u76 76) u91 91),(R u27 Z1355 27),(R u63 (R u47 Z2394 47) 63),Z3522⟩,⟨(R u85 (R u65 Z873 65) 85),Z1606,Z2691,Z3901⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4048,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R u121 Z2933 121)⟩,⟨⟨Z372,Z4165,Z372,Z372⟩,Z1214,(R u42 Z2122 42),Z3308⟩,⟨(R u78 Z654 78),(R u21 Z1456 21),Z2548,Z3639⟩,⟨Z923,Z1650,Z2767,(R Z3964 u15 15)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4087,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),(R u101 Z1939 101),(R u121 Z2977 121)⟩,⟨(R u1 Z415 1),Z1230,(R u108 (R u100 Z2266 100) 108),Z3328⟩,⟨Z761,Z1518,Z2610,Z3694⟩,⟨(R u27 Z956 27),(R u101 (R u65 Z1703 65) 101),Z2802,Z3984⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4126,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1157 85),Z2011,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u42 (R u12 Z474 12) 42),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2343,Z3472⟩,⟨(R u78 Z806 78),(R u78 Z1542 78),Z2675,Z3810⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1797 100),(R Z2854 u127 127),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4032,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1045 21),(R u37 Z1874 37),Z2910⟩,⟨⟨Z332,Z4149,Z332,Z332⟩,Z1196,(R u100 Z2054 100),Z3210⟩,⟨(R u12 Z576 12),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u47 Z2437 47),Z3546⟩,⟨Z896,Z1620,(R u37 (R u21 Z2710 21) 37),Z3908⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1906 37),(R u121 Z2937 121)⟩,⟨(R Z378 u136 136),Z1218,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R Z3312 u127 127)⟩,⟨(R u78 Z702 78),(R u85 Z1475 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3645⟩,⟨Z927,Z1654,Z2771,(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4091,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,Z1958,(R u121 Z3028 121)⟩,⟨(R Z429 u137 137),(R u57 Z1242 57),(R u47 (R u37 Z2287 37) 47),Z3357⟩,⟨(R Z772 u111 111),(R Z1526 u14 14),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3746⟩,⟨Z972,(R u42 Z1730 42),(R u63 Z2811 63),Z3990⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4130,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1167 85),Z2025,(R u121 Z3150 121)⟩,⟨(R u78 Z502 78),Z1325,(R u78 Z2359 78),Z3491⟩,⟨Z813,(R u78 Z1546 78),(R u100 Z2679 100),Z3820⟩,⟨Z1020,(R u100 Z1801 100),Z2862,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4019,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1029,(R u108 (R u100 Z1849 100) 108),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u100 Z186 100),Z4136,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1180,(R u100 Z2042 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u27 (R u12 Z520 12) 27),Z1336,(R u78 Z2375 78),Z3500⟩,⟨Z830,(R u63 (R u27 Z1560 27) 63),Z2684,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1057 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57)⟩,⟨⟨Z343,Z4155,Z343,Z343⟩,Z1201,(R u57 (R u42 Z2067 42) 57),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1438,(R Z2485 u111 111),Z3601⟩,⟨Z903,Z1634,(R u101 (R u85 Z2742 85) 101),Z3913⟩⟩,⟨⟨⟨Z88,Z4075,Z88,Z88⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R u121 Z2942 121)⟩,⟨Z401,Z1223,(R u47 Z2188 47),Z3318⟩,⟨(R u78 Z718 78),Z1500,Z2589,Z3665⟩,⟨(R u27 Z941 27),Z1659,Z2791,(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4096,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1140 21),(R u37 Z1970 37),(R u108 Z3097 108)⟩,⟨(R u65 Z450 65),(R u121 Z1271 121),(R Z2325 u111 111),Z3385⟩,⟨Z777,Z1533,Z2641,Z3755⟩,⟨Z990,(R u100 Z1754 100),(R u63 Z2824 63),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4025,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1036,(R u108 (R u100 Z1858 100) 108),Z2894⟩,⟨⟨(R u78 Z288 78),Z4141,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1189,Z2046,Z3192⟩,⟨(R u27 Z532 27),Z1340,(R u47 Z2387 47),Z3517⟩,⟨(R u21 (R u1 Z849 1) 21),Z1582,Z2688,Z3898⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4045,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),(R u101 Z1894 101),(R u121 Z2930 121)⟩,⟨⟨Z353,Z4159,Z353,Z353⟩,Z1205,(R u121 Z2106 121),Z3304⟩,⟨(R u78 Z647 78),Z1447,(R u121 Z2516 121),Z3613⟩,⟨Z920,Z1645,Z2764,(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4084,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1104 85),(R u101 Z1936 101),(R u121 Z2973 121)⟩,⟨Z405,Z1227,(R Z2222 u111 111),Z3323⟩,⟨(R u78 Z722 78),Z1511,Z2593,Z3689⟩,⟨Z946,(R u37 (R u1 Z1678 1) 37),Z2796,Z3981⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4100,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u42 (R u12 Z463 12) 42),Z1293,(R u42 Z2335 42),Z3449⟩,⟨Z797,Z1539,Z2645,Z3769⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1787 u36 36),Z2842,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1040,(R u108 (R u100 Z1864 100) 108),Z2907⟩,⟨⟨(R Z296 u69 69),Z4145,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1193,(R u100 Z2050 100),Z3207⟩,⟨(R u12 Z566 12),(R u27 Z1358 27),(R u63 (R u47 Z2399 47) 63),Z3524⟩,⟨(R u85 (R u65 Z875 65) 85),Z1608,(R u100 Z2692 100),Z3903⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4065,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),(R u101 Z1901 101),(R u121 Z2934 121)⟩,⟨(R Z374 u136 136),Z1215,(R u42 Z2124 42),Z3309⟩,⟨Z656,(R u21 Z1461 21),Z2551,Z3641⟩,⟨Z924,Z1651,Z2768,(R Z3966 u15 15)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4088,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1109 85),(R u101 Z1940 101),(R u121 Z2979 121)⟩,⟨(R u1 Z417 1),Z1231,(R u108 (R (R Z2272 u76 76) u106 106) 108),Z3351⟩,⟨Z764,(R Z1521 u14 14),Z2613,Z3696⟩,⟨Z959,(R u101 (R u65 Z1704 65) 101),Z2803,Z3987⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4127,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u85 Z1158 85),Z2019,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u42 (R u12 Z475 12) 42),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u42 Z2346 42),Z3473⟩,⟨(R u78 Z807 78),(R u78 Z1543 78),(R u100 Z2676 100),Z3813⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1798 100),(R Z2856 u127 127),Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4035,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1048 21),(R u37 Z1875 37),Z2911⟩,⟨⟨Z333,Z4150,Z333,Z333⟩,Z1197,(R u100 Z2055 100),(R u63 (R u47 Z3225 47) 63)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u47 Z2439 47),Z3550⟩,⟨Z897,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1076,(R u37 Z1907 37),(R u121 Z2938 121)⟩,⟨(R Z379 u136 136),Z1219,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R Z3313 u127 127)⟩,⟨(R u78 Z704 78),(R u85 Z1487 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3649⟩,⟨Z929,Z1655,Z2776,(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4092,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R u37 Z1959 37),(R u121 Z3039 121)⟩,⟨(R u65 Z434 65),(R u57 Z1245 57),(R u47 (R u37 Z2290 37) 47),Z3359⟩,⟨(R Z773 u111 111),Z1527,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3747⟩,⟨Z981,(R u42 Z1732 42),Z2813,Z3991⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4131,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1168 85),Z2026,(R Z3155 u127 127)⟩,⟨(R (R Z509 u76 76) u106 106),Z1328,(R u78 Z2365 78),Z3493⟩,⟨(R u78 Z817 78),Z1553,Z2680,Z3821⟩,⟨Z1022,Z1808,Z2863,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4020,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1032,(R u108 (R u100 Z1852 100) 108),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4137,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1182,(R u100 Z2043 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z521 12),Z1337,(R Z2376 u106 106),Z3501⟩,⟨(R u21 (R u1 Z836 1) 21),(R u63 Z1562 63),(R u100 Z2685 100),Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4042,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1889 101),(R u57 Z2927 57)⟩,⟨⟨Z344,Z4156,Z344,Z344⟩,Z1202,(R u57 (R u42 Z2070 42) 57),Z3301⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1443 u76 76) u91 91),Z2488,Z3602⟩,⟨Z904,Z1637,(R u101 (R u85 Z2745 85) 101),Z3914⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4076,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1083 21),(R u37 Z1914 37),(R u121 Z2943 121)⟩,⟨Z402,Z1224,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨(R u78 Z719 78),Z1501,Z2590,Z3666⟩,⟨Z943,(R u37 (R u1 Z1666 1) 37),Z2792,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1141 21),(R u47 (R u37 Z1972 37) 47),(R u108 Z3098 108)⟩,⟨Z455,(R u121 Z1280 121),Z2329,Z3390⟩,⟨(R u12 Z794 12),(R u78 Z1536 78),Z2642,Z3756⟩,⟨Z992,(R Z1763 u106 106),Z2829,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1037,(R u108 (R u100 Z1859 100) 108),Z2900⟩,⟨⟨(R u78 Z290 78),Z4142,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1190,Z2047,Z3204⟩,⟨Z551,(R u27 Z1352 27),(R u63 (R u47 Z2388 47) 63),Z3519⟩,⟨(R u85 (R u65 Z862 65) 85),Z1587,(R u100 Z2689 100),Z3899⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4046,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1064 85),(R u101 Z1895 101),(R u121 Z2931 121)⟩,⟨⟨Z370,Z4162,Z370,Z370⟩,Z1206,(R u121 Z2109 121),Z3305⟩,⟨(R u78 Z648 78),(R u21 Z1449 21),Z2541,Z3632⟩,⟨Z921,Z1647,Z2765,(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4085,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1106 85),(R u101 Z1937 101),(R u121 Z2974 121)⟩,⟨Z406,Z1228,(R u108 (R u100 Z2254 100) 108),Z3325⟩,⟨(R u78 Z723 78),Z1513,Z2594,Z3690⟩,⟨(R u27 Z953 27),(R u101 (R u65 Z1692 65) 101),Z2797,Z3982⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4124,(R u12 Z149 12),(R u12 Z149 12)⟩,(R Z1154 u151 151),(R u101 Z2000 101),(R u57 Z3111 57)⟩,⟨(R u42 Z469 42),Z1305,(R u42 Z2340 42),Z3469⟩,⟨(R (R Z801 u14 14) u15 15),(R u78 Z1540 78),Z2646,Z3773⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1788 u36 36),Z2851,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4030,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1041,(R u100 Z1867 100),Z2908⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4146,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1194,Z2051,Z3208⟩,⟨(R u12 Z567 12),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u47 (R Z2404 u15 15) 47),Z3525⟩,⟨Z883,Z1609,(R u100 Z2693 100),Z3904⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4066,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121)⟩,⟨(R Z375 u136 136),Z1216,(R u42 Z2126 42),Z3310⟩,⟨(R Z670 u69 69),(R u21 Z1462 21),Z2560,Z3642⟩,⟨Z925,Z1652,Z2769,(R Z3967 u15 15)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4089,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u121 Z2981 121)⟩,⟨(R u1 Z420 1),Z1235,Z2276,Z3352⟩,⟨Z767,(R Z1524 u14 14),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3742⟩,⟨Z968,Z1712,Z2804,Z3988⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4128,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1159 85),Z2020,(R u121 Z3137 121)⟩,⟨(R u42 Z479 42),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2353 u14 14),Z3475⟩,⟨Z811,Z1544,Z2677,Z3816⟩,⟨Z1016,(R u100 Z1799 100),(R Z2858 u127 127),Z4008⟩⟩⟩,⟨⟨⟨⟨Z35,Z4036,Z35,Z35⟩,(R u21 Z1049 21),(R u37 Z1878 37),(R u57 Z2923 57)⟩,⟨⟨Z334,Z4151,Z334,Z334⟩,Z1198,(R u100 Z2056 100),(R u63 Z3226 63)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1431,(R u47 Z2444 47),Z3551⟩,⟨Z898,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z3910⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1077 21),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨Z382,Z1220,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R Z3314 u127 127)⟩,⟨(R u78 Z706 78),(R u85 Z1490 85),(R (R Z2566 u58 58) u178 178),Z3651⟩,⟨Z930,Z1656,Z2777,(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4093,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u47 (R u37 Z1960 37) 47),Z3052⟩,⟨(R u65 Z437 65),(R u57 (R u27 Z1248 27) 57),(R u47 (R u37 Z2291 37) 47),Z3372⟩,⟨(R Z774 u111 111),(R u78 Z1529 78),Z2630,Z3749⟩,⟨(R Z983 u91 91),(R Z1735 u36 36),(R u63 Z2814 63),Z3992⟩⟩,⟨⟨⟨Z179,Z4133,Z179,Z179⟩,(R u85 Z1169 85),Z2031,Z3158⟩,⟨Z512,Z1332,Z2369,Z3495⟩,⟨(R u78 Z818 78),(R u27 Z1554 27),(R u100 Z2681 100),Z3823⟩,⟨Z1023,Z1809,Z2869,Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4021,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1033,(R u108 (R u100 Z1853 100) 108),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u78 Z284 78),Z4138,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1187,(R u100 Z2044 100),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1338,(R u47 Z2383 47),Z3505⟩,⟨(R u21 (R u1 Z842 1) 21),(R u63 (R u27 Z1566 27) 63),Z2686,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4043,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1060 85),(R u101 Z1890 101),(R u57 Z2928 57)⟩,⟨⟨Z346,Z4157,Z346,Z346⟩,Z1203,(R u57 (R u42 Z2074 42) 57),Z3302⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R (R Z1444 u76 76) u91 91),(R u57 Z2490 57),Z3603⟩,⟨Z906,Z1641,(R u101 (R u85 Z2746 85) 101),Z3915⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4077,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u101 Z1933 101),(R u121 Z2944 121)⟩,⟨Z403,Z1225,(R u108 Z2200 108),Z3321⟩,⟨(R u78 Z720 78),Z1504,Z2591,Z3668⟩,⟨(R u27 Z944 27),(R u37 (R u1 Z1672 1) 37),Z2793,(R Z3978 u15 15)⟩⟩,⟨⟨⟨Z139,Z4098,Z139,Z139⟩,(R u21 Z1142 21),(R u47 (R u37 Z1973 37) 47),Z3100⟩,⟨Z459,(R Z1282 u91 91),(R u42 Z2330 42),Z3445⟩,⟨(R u12 Z795 12),Z1537,Z2643,Z3757⟩,⟨Z995,Z1765,Z2838,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1038,(R u108 (R u100 Z1861 100) 108),Z2903⟩,⟨⟨(R u78 Z291 78),Z4143,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1191,(R u100 Z2048 100),Z3205⟩,⟨Z556,(R u27 Z1353 27),(R u63 (R u47 Z2390 47) 63),Z3521⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1601 u91 91) u127 127),(R u100 Z2690 100),Z3900⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4047,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),(R u101 Z1896 101),(R u121 Z2932 121)⟩,⟨⟨Z371,Z4163,Z371,Z371⟩,Z1213,(R Z2112 u106 106),Z3306⟩,⟨(R u78 Z651 78),(R u21 Z1452 21),Z2547,Z3635⟩,⟨Z922,Z1649,Z2766,(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4086,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),(R u101 Z1938 101),(R u121 Z2976 121)⟩,⟨(R u1 Z408 1),Z1229,(R u108 (R u100 Z2257 100) 108),Z3327⟩,⟨Z755,Z1515,Z2607,Z3691⟩,⟨(R u27 Z954 27),(R u101 (R u65 Z1698 65) 101),Z2799,Z3983⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4125,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u85 Z1156 85),(R Z2009 u111 111),(R u57 Z3112 57)⟩,⟨(R u12 Z473 12),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u42 Z2341 42),Z3470⟩,⟨(R u78 Z805 78),Z1541,Z2674,Z3774⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z1796 100),(R Z2853 u127 127),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4031,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),(R u37 Z1873 37),Z2909⟩,⟨⟨Z331,Z4148,Z331,Z331⟩,Z1195,Z2053,Z3209⟩,⟨(R u12 Z570 12),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2435,Z3545⟩,⟨Z894,Z1614,Z2700,Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1073 85),Z1905,(R u121 Z2936 121)⟩,⟨(R Z376 u136 136),Z1217,(R u42 Z2135 42),(R Z3311 u127 127)⟩,⟨(R u78 Z698 78),(R Z1470 u157 157),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3644⟩,⟨Z926,Z1653,Z2770,(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4090,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),Z1957,(R u121 Z3027 121)⟩,⟨(R u1 Z421 1),(R u57 (R u27 Z1239 27) 57),(R u47 (R u37 Z2278 37) 47),Z3353⟩,⟨Z771,(R Z1525 u14 14),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3745⟩,⟨Z969,(R u42 Z1729 42),Z2806,Z3989⟩⟩,⟨⟨⟨Z173,Z4129,Z173,Z173⟩,(R u85 Z1166 85),Z2021,(R u121 Z3138 121)⟩,⟨(R u78 Z491 78),Z1322,Z2358,Z3488⟩,⟨Z812,(R u78 Z1545 78),Z2678,Z3817⟩,⟨Z1017,(R u100 Z1800 100),Z2859,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4037,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R u37 Z1882 37),(R u57 Z2924 57)⟩,⟨⟨Z335,Z4152,Z335,Z335⟩,Z1199,Z2057,(R u63 (R u47 Z3227 47) 63)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1433,Z2450,Z3598⟩,⟨Z899,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),Z3911⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4073,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1078 21),(R u37 Z1910 37),(R u121 Z2940 121)⟩,⟨Z389,Z1221,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R Z3315 u127 127)⟩,⟨(R u78 Z710 78),(R u85 Z1493 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3661⟩,⟨Z932,Z1657,Z2778,(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4094,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R u37 Z1961 37),(R u108 Z3084 108)⟩,⟨(R u65 Z443 65),(R u57 (R u27 Z1251 27) 57),(R u101 Z2320 101),Z3375⟩,⟨(R Z775 u111 111),Z1530,Z2636,Z3752⟩,⟨(R Z988 u91 91),(R u100 Z1750 100),(R u63 Z2815 63),Z3997⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4134,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1170 85),(R Z2033 u36 36),Z3178⟩,⟨(R u27 (R u12 Z515 12) 27),Z1334,(R u78 Z2370 78),Z3496⟩,⟨(R u78 Z819 78),(R u63 Z1557 63),Z2682,Z3824⟩,⟨Z1026,Z1811,Z2875,Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
