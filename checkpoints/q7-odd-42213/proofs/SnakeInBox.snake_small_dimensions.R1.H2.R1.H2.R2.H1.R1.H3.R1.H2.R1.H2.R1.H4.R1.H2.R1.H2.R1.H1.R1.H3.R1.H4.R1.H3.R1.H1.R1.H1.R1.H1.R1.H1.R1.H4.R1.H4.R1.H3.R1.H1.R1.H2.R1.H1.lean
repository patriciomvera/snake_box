import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s2751177 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874371) (lf 57349) (lf 57349)) (lf 16040583343) (lf 121510330671253) (lf 16980598971)) (node (lf 13758505101) (lf 4228358203) (lf 53332690001999) (lf 3211529)) (node (lf 120956615032972) (lf 14295867589) (lf 61029808136231) (lf 3342667)) (node (lf 1384489) (lf 13758931085) (lf 130857723101360) (lf 14362001443))) (node (node (node (lf 1597587) (lf 14227955796) (lf 1597587) (lf 1597587)) (lf 797232803100295312) (lf 135254830145746) (lf 141304224719037)) (node (lf 936845489248256136) (lf 4094074925) (lf 17114603743) (lf 3293473)) (node (lf 303139) (lf 12027736546106338197510) (lf 66527500754985) (lf 3228003)) (node (lf 828759099802157192) (lf 16040730831) (lf 2056439) (lf 17046986878))) (node (node (node (lf 1105927) (lf 15772418144) (lf 1105927) (lf 1105927)) (lf 32988906012708) (lf 14698569883) (lf 69827176415294)) (node (lf 1243039678052057092) (lf 1432213954964701230) (lf 123709958095056) (lf 3244331)) (node (lf 88255274378863047984037892) (lf 13289160840) (lf 16980484325) (lf 3277179)) (node (lf 1417261) (lf 15101206735) (lf 16980549845) (lf 12080144436))) (node (node (node (lf 1188959098322862084) (lf 16644923512) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 855785096552530086) (lf 14832853205) (lf 141304224751841)) (node (lf 152833659912198) (lf 4161142816) (lf 59930162274341) (lf 3195205)) (node (lf 56627600613383) (lf 1925327) (lf 13503584176538449985582) (lf 15771762704)) (node (lf 15906218125) (lf 5839151123) (lf 141303956283577) (lf 15033876576)))) (node (node (node (node (lf 286727) (lf 1597547) (lf 286727) (lf 286727)) (lf 3288719401) (lf 1098999269653364884) (lf 9372081034554964132026)) (node (lf 9731956871) (lf 8254906427) (lf 69825364418639) (lf 3178773)) (node (lf 120958896734348) (lf 14295801989) (lf 495453140528185382) (lf 3162451)) (node (lf 468400752277372964) (lf 1695823) (lf 1007715) (lf 15301640227))) (node (node (node (lf 4630585349) (lf 139652204838996) (lf 4630585349) (lf 4630585349)) (lf 3959840787) (lf 1794139) (lf 139104664527037)) (node (lf 3422724115) (lf 11658900734477227950124) (lf 140202699579599) (lf 3227941)) (node (lf 1351843) (lf 14430036103) (lf 909419) (lf 3244397)) (node (lf 483375) (lf 13893165199) (lf 2056419) (lf 13087604776))) (node (node (node (lf 2617434119) (lf 126459138850916) (lf 2617434119) (lf 2617434119)) (lf 103915996995749) (lf 68725987057755) (lf 9445881521099734106302)) (node (lf 12147925139) (lf 12819292335) (lf 140752589652176) (lf 3227955)) (node (lf 99517145063557) (lf 630851) (lf 16980484269) (lf 10939924496)) (node (lf 4094009381) (lf 14027432081) (lf 16443416757) (lf 123157382692916))) (node (node (node (lf 1122439) (lf 17047576702) (lf 1122439) (lf 1122439)) (lf 1107989974287311014) (lf 15101305045) (lf 3162371)) (node (lf 1507476) (lf 581699) (lf 486445941139210276) (lf 3342661)) (node (lf 127005338443943) (lf 1679437) (lf 17114718415) (lf 11274616867)) (node (lf 4228259887) (lf 14295916691) (lf 136905708437688) (lf 1925302)))) (node (node (node (node (lf 9518817198302440767492) (lf 16912449603) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26941055115281) (lf 1761367) (lf 68727664902236)) (node (lf 13892968591) (lf 16845889723) (lf 123710025195735) (lf 3326229)) (node (lf 14899429518) (lf 125907840311429) (lf 1108016365720846534) (lf 3293533)) (node (lf 97318121824421) (lf 6375989319) (lf 811059) (lf 1925155))) (node (node (node (lf 10000343173) (lf 14362173526) (lf 10000343173) (lf 10000343173)) (lf 12148170899) (lf 6376087635) (lf 9445872513899808129212)) (node (lf 14161191059) (lf 12685058221) (lf 9371954918371161194702) (lf 3162407)) (node (lf 1351717) (lf 8486466157489704943750) (lf 1958123) (lf 3211631)) (node (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 1859763) (lf 125355600674856))) (node (node (node (lf 13355786375) (lf 138553766936676) (lf 13355786375) (lf 13355786375)) (lf 6936804533563976614036) (lf 68725987057741) (lf 9408965512754617893054)) (node (lf 1482901) (lf 1144019321196298414) (lf 15504023779) (lf 3195197)) (node (lf 125905692565637) (lf 745539) (lf 130307497500845) (lf 9664225296)) (node (lf 12685025453) (lf 15101206673) (lf 16712130743) (lf 15772057652))) (node (node (lf 1122437) (lf 136901614297269) (lf 139103053717709) (lf 3227907)) (node (lf 1269907) (lf 1630403) (lf 1062975421309026468) (lf 3260743)) (node (lf 100617059360903) (lf 6241755205) (lf 140203773452463) (lf 1490979)) (node (lf 7449600047) (lf 8043744303020015894674) (lf 8523849851) (lf 14227767363)))) (node (node (node (node (lf 1204359) (lf 117661971955796) (lf 1204359) (lf 1204359)) (lf 11879702673) (lf 51682885550102) (lf 68726725247036)) (node (lf 792713258540826760) (lf 1548349) (lf 140202833862871) (lf 3277079)) (node (lf 122058542629006) (lf 56630687948871) (lf 1108016365720617126) (lf 3277151)) (node (lf 828759099802173604) (lf 7449731087) (lf 2056437) (lf 16644333688))) (node (node (node (lf 13221601413) (lf 139652339056726) (lf 13221601413) (lf 13221601413)) (lf 1482805) (lf 14832853147) (lf 69827243663423)) (node (lf 1220629) (lf 1135011022429913260) (lf 53332622934048) (lf 3309863)) (node (lf 55528894308389) (lf 14027366537) (lf 68726792429645) (lf 3252619)) (node (lf 1532079) (lf 1513254010252525584) (lf 16712114405) (lf 136350717116456))) (node (node (node (lf 891803995215036551) (lf 136354877866086) (lf 891803995215036551) (lf 891803995215036551)) (lf 9002857885867424645268) (lf 123709890978005) (lf 17249067257)) (node (lf 14295670933) (lf 4094042145) (lf 59930162520101) (lf 3277119)) (node (lf 8412526037914533249156) (lf 1679555) (lf 69826438291535) (lf 123154966773776)) (node (lf 11611185293) (lf 5839167571) (lf 16577781975) (lf 1491011))) (node (node (lf 1384585) (lf 12416622761) (lf 9298167940976811344076) (lf 3318163)) (node (lf 14698373275) (lf 55531042086981) (lf 1892455) (lf 3195211)) (node (lf 6715398561535624495238) (lf 14832771277) (lf 17248936113) (lf 1335363)) (node (lf 12819226791) (lf 50583239802948) (lf 8523833403) (lf 15033172035))))) (node (node (node (node (node (lf 155653) (lf 15436636262) (lf 155653) (lf 155653)) (lf 16040452239) (lf 134704470204565) (lf 17114816731)) (node (lf 11610988677) (lf 4094124083) (lf 69825498701911) (lf 3227913)) (node (lf 120958896783508) (lf 15369609413) (lf 495453140528414790) (lf 3178833)) (node (lf 26940786663461) (lf 15906611405) (lf 1153052362329948336) (lf 14362632278))) (node (node (node (lf 873787397950718084) (lf 15772319828) (lf 873787397950718084) (lf 873787397950718084)) (lf 1466419) (lf 135254360342726) (lf 141304224653533)) (node (lf 936845489248239752) (lf 8389107765) (lf 140202699612375) (lf 3326241)) (node (lf 319523) (lf 14430101703) (lf 66527500738601) (lf 3309923)) (node (lf 385069) (lf 14027448463) (lf 2023651) (lf 98967321215016))) (node (node (node (lf 1543577607) (lf 136354475212896) (lf 1543577607) (lf 1543577607)) (lf 32988906012692) (lf 9224371956933029675162) (lf 69826371108926)) (node (lf 1220755) (lf 12819325111) (lf 140752589668572) (lf 3260715)) (node (lf 88255274414894044026257412) (lf 13960265864) (lf 15906676941) (lf 3309947)) (node (lf 3288703013) (lf 14027448465) (lf 16980549813) (lf 13087703092))) (node (node (node (lf 9731907719) (lf 16912449643) (lf 9731907719) (lf 9731907719)) (lf 9076653869361651925158) (lf 16980353243) (lf 17249050849)) (node (lf 12416360585) (lf 4026925088) (lf 486445941139456068) (lf 3227973)) (node (lf 10846892702916925472774) (lf 1794243) (lf 17114718439) (lf 136349106503696)) (node (lf 8707709976289488437388) (lf 102157552558725185994768402) (lf 140754200477940) (lf 15302312036)))) (node (node (node (node (lf 548871) (lf 1925315) (lf 548871) (lf 548871)) (lf 26941189333009) (lf 1098995421161226388) (lf 2072701)) (node (lf 11745239183) (lf 12819341499) (lf 12913153249393756520526) (lf 3227925)) (node (lf 12819062927) (lf 15369543813) (lf 495452590436827174) (lf 3178845)) (node (lf 468396903785332744) (lf 5436465223) (lf 1007699) (lf 15302156388))) (node (node (node (lf 2483200005) (lf 123159664394326) (lf 2483200005) (lf 2483200005)) (lf 11289668610479358230546) (lf 6376104027) (lf 9445872513900345131228)) (node (lf 5570207763) (lf 12685107381) (lf 14967038159) (lf 3260709)) (node (lf 1368227) (lf 15503777927) (lf 876643) (lf 3260781)) (node (lf 876591) (lf 16040845519) (lf 2056403) (lf 116559507521576))) (node (node (node (lf 4764917767) (lf 15301697636) (lf 4764917767) (lf 4764917767)) (lf 103916265447589) (lf 68725718605909) (lf 9445881521099733975230)) (node (lf 14295408787) (lf 140200551833775) (lf 1859683) (lf 3277107)) (node (lf 125906229469349) (lf 745549) (lf 15906480301) (lf 92368640737296)) (node (lf 7315234853) (lf 15101206733) (lf 17114800375) (lf 125356405981236))) (node (node (node (lf 9731907717) (lf 138555109113976) (lf 9731907717) (lf 9731907717)) (lf 1107989974220161190) (lf 139103322218701) (lf 3187075)) (node (lf 12349243528) (lf 680003) (lf 130307497435301) (lf 3162439)) (node (lf 100616656707719) (lf 5436448837) (lf 17114718383) (lf 11275624488)) (node (lf 7449485359) (lf 14698602707) (lf 140754200477880) (lf 16644489336)))) (node (node (node (node (lf 1106053) (lf 16913031292) (lf 1106053) (lf 1106053)) (lf 3288702993) (lf 51682885648454) (lf 68727664902204)) (node (lf 927837190414786694) (lf 12550824091) (lf 140202833862875) (lf 3162391)) (node (lf 14899724442) (lf 125908377182341) (lf 1108016365720846502) (lf 3342685)) (node (lf 101716705222823) (lf 7449731143) (lf 679987) (lf 1335403))) (node (node (node (lf 11074084997) (lf 15772336214) (lf 11074084997) (lf 11074084997)) (lf 12550856883) (lf 8255168603) (lf 9335178535360133824700)) (node (lf 12013756563) (lf 139100905971885) (lf 1843297) (lf 3211559)) (node (lf 29140078370853) (lf 14027382981) (lf 1925347) (lf 3285391)) (node (lf 1433773) (lf 1712209) (lf 1728691) (lf 126455112319016))) (node (node (node (lf 11208351879) (lf 139653278580836) (lf 11208351879) (lf 11208351879)) (lf 9002857885867424759956) (lf 68725718556749) (lf 141304359002361)) (node (lf 1745045) (lf 4228358193) (lf 8634112179769926238370) (lf 3277117)) (node (lf 125906229436549) (lf 876635) (lf 139104127393965) (lf 13087408144)) (node (lf 11879686285) (lf 1712273) (lf 17114783975) (lf 136351522422836))) (node (node (lf 11342585993) (lf 12416639145) (lf 14832804045) (lf 3252619)) (node (lf 1532059) (lf 1728707) (lf 1099004218327990436) (lf 3293511)) (node (lf 127005875364007) (lf 7315497029) (lf 9372022478413690945710) (lf 1491107)) (node (lf 11879702695) (lf 1744981) (lf 8389615707) (lf 14228676692)))) (node (node (node (node (lf 1335431) (lf 123159530176596) (lf 1335431) (lf 1335431)) (lf 11879686313) (lf 122609976631495) (lf 141304224768221)) (node (lf 936828446616682632) (lf 4094124085) (lf 15101321431) (lf 3293463)) (node (lf 6509830161) (lf 56630151012359) (lf 9076870067985174806694) (lf 3293535)) (node (lf 792726454291169416) (lf 4058707078566841466894) (lf 2007267) (lf 16912449571))) (node (node (node (lf 11074183301) (lf 125359358771296) (lf 11074183301) (lf 11074183301)) (lf 33538661834773) (lf 14967070931) (lf 69826438225983)) (node (lf 46732801122323) (lf 1564735) (lf 53332622835744) (lf 3326247)) (node (lf 55528088969221) (lf 13960265924) (lf 68726792429613) (lf 3187075)) (node (lf 1925295) (lf 15101206735) (lf 16712114389) (lf 138549740404776))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 105015777091763) (lf 139103322218715) (lf 141304358969569)) (node (lf 14295408773) (lf 4161241136) (lf 55531981545509) (lf 3326271)) (node (lf 1368103) (lf 1794253) (lf 69826438291503) (lf 125353990062096)) (node (lf 15906218149) (lf 6107603027) (lf 16577781943) (lf 1597622))) (node (node (lf 9731940485) (lf 16711622837) (lf 1826911) (lf 3326211)) (node (lf 12684845197) (lf 55531042021381) (lf 61029942616135) (lf 3244363)) (node (lf 8486322024707362447522) (lf 15906513101) (lf 17248690353) (lf 1597603)) (node (lf 11745419407) (lf 50583239802900) (lf 114248139091603012690067514) (lf 15033983072))))) (node (node (node (node (node (lf 286725) (lf 876611) (lf 286725) (lf 286725)) (lf 8781505959783715618958) (lf 1098999269653364932) (lf 17114816699)) (node (lf 13758472325) (lf 8254890043) (lf 69825498701903) (lf 3293449)) (node (lf 120958896783500) (lf 13758931077) (lf 495453140528414758) (lf 3293521)) (node (lf 57727649128485) (lf 14832738445) (lf 140753461969072) (lf 15033172003))) (node (node (node (lf 1409359877) (lf 136353669906516) (lf 1409359877) (lf 1409359877)) (lf 3959857203) (lf 135254830145734) (lf 141304224522429)) (node (lf 1204243) (lf 8389107757) (lf 14967070935) (lf 3178789)) (node (lf 417827) (lf 15503843527) (lf 1925227) (lf 3178861)) (node (lf 483373) (lf 14966972615) (lf 2023635) (lf 12215189544))) (node (node (node (lf 2617319431) (lf 138553498501216) (lf 2617319431) (lf 2617319431)) (lf 29140413874196) (lf 1810525) (lf 141304358985951)) (node (lf 12147925139) (lf 140200551866551) (lf 1153045214564942032) (lf 3309867)) (node (lf 99517413531813) (lf 13960249480) (lf 15906676909) (lf 3342715)) (node (lf 4094042157) (lf 15101206733) (lf 16443547861) (lf 116560312827956))) (node (node (node (lf 9731907719) (lf 16913358972) (lf 9731907719) (lf 9731907719)) (lf 1107989974287311026) (lf 123709890928845) (lf 17249018081)) (node (lf 12349243528) (lf 1597507) (lf 486445941139456036) (lf 3260741)) (node (lf 10847144907794593103878) (lf 1925339) (lf 16040911055) (lf 138548129792016)) (node (lf 1433647) (lf 14430150867) (lf 1153058410315284664) (lf 15436529766)))) (node (node (node (node (lf 286739) (lf 16643981379) (lf 286739) (lf 286739)) (lf 3288719377) (lf 9003002017000365523092) (lf 68727732019293)) (node (lf 13892722831) (lf 12685107355) (lf 12913288357932669026382) (lf 3277077)) (node (lf 14966841487) (lf 125908377247941) (lf 127008828350631) (lf 3244381)) (node (lf 468400752277372936) (lf 6376005711) (lf 1007667) (lf 15435874339))) (node (node (node (lf 4630683653) (lf 125358687682646) (lf 4630683653) (lf 4630683653)) (lf 12282405043) (lf 6241869907) (lf 9445872513900345131196)) (node (lf 3422740499) (lf 139100906021045) (lf 17114587351) (lf 3309861)) (node (lf 1466531) (lf 127008023109831) (lf 1007723) (lf 3309933)) (node (lf 483363) (lf 14966972559) (lf 2056371) (lf 117659019165736))) (node (node (node (lf 4765048839) (lf 15772450916) (lf 4765048839) (lf 4765048839)) (lf 101716973625493) (lf 53332555767885) (lf 9445881521099197104318)) (node (lf 117110136283283) (lf 17114325175) (lf 6913040483) (lf 3309875)) (node (lf 125905424130181) (lf 647235) (lf 139104127590605) (lf 98965710602256)) (node (lf 7315365933) (lf 14027432081) (lf 16712130791) (lf 126455917625396))) (node (node (node (lf 9731907717) (lf 139654620758136) (lf 9731907717) (lf 9731907717)) (lf 101717107974313) (lf 15101305037) (lf 3195139)) (node (lf 1507464) (lf 811075) (lf 1099008066820260036) (lf 3211591)) (node (lf 127005875314855) (lf 6241787981) (lf 16040714415) (lf 12080021539)) (node (lf 4228243495) (lf 14430134419) (lf 140754200461496) (lf 16912924796)))) (node (node (node (node (lf 1335429) (lf 17046683715) (lf 1335429) (lf 1335429)) (lf 3288670225) (lf 51682885648406) (lf 68727664771132)) (node (lf 1187857) (lf 16845856923) (lf 15101321435) (lf 3211543)) (node (lf 122058542629006) (lf 8412670172895966150788) (lf 1071983720075411622) (lf 3211615)) (node (lf 97318121824393) (lf 5302181903) (lf 67076786634802) (lf 1925283))) (node (node (node (lf 13221568645) (lf 136353804124246) (lf 13221568645) (lf 13221568645)) (lf 12282388627) (lf 14967087323) (lf 9445872510601273245884)) (node (lf 14161240211) (lf 16980091061) (lf 53332690051105) (lf 3227943)) (node (lf 55528357437477) (lf 13356277897) (lf 2056427) (lf 3309935)) (node (lf 1417379) (lf 53331750412305) (lf 9224480056518695862450) (lf 11275165736))) (node (node (node (lf 13355835527) (lf 15435915366) (lf 13355835527) (lf 13355835527)) (lf 9002839869819446395028) (lf 12839492374438441861196) (lf 17249067261)) (node (lf 12147925125) (lf 4228358177) (lf 1876069) (lf 3162431)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 9298226494919463764140) (lf 116557896908816)) (node (lf 15906250925) (lf 15101206673) (lf 17114783959) (lf 138550545711156))) (node (node (lf 1187977) (lf 136901614297257) (lf 16980353237) (lf 3260675)) (node (lf 1794203) (lf 1859779) (lf 9003074083391570215076) (lf 3342663)) (node (lf 127005338427527) (lf 7315628109) (lf 16040960209) (lf 548899)) (node (lf 12819243183) (lf 51132995624981) (lf 8389615675) (lf 14362001475)))) (node (node (node (node (lf 1597575) (lf 125358553464916) (lf 1597575) (lf 1597575)) (lf 11879686289) (lf 1108007568553951430) (lf 139105067180253)) (node (lf 7674638247921714299016) (lf 8389107771) (lf 140202833862863) (lf 3326231)) (node (lf 158336117121040) (lf 56630687883271) (lf 66527500755045) (lf 3318163)) (node (lf 828755251310133384) (lf 14027448519) (lf 2007251) (lf 16912769148))) (node (node (node (lf 13221666949) (lf 126458870415456) (lf 13221666949) (lf 13221666949)) (lf 29140480991253) (lf 16846151899) (lf 69827176546398)) (node (lf 46732801122309) (lf 8523341883) (lf 53332488618016) (lf 3162411)) (node (lf 55528894341157) (lf 114362498449544) (lf 13429720636300764741676) (lf 3195259)) (node (lf 1925307) (lf 1712335) (lf 16712114357) (lf 139649252048936))) (node (node (node (lf 22541129293831) (lf 139653412798566) (lf 22541129293831) (lf 22541129293831)) (lf 101717107957927) (lf 15101305051) (lf 17249067233)) (node (lf 14295670933) (lf 4161241120) (lf 59930430971973) (lf 3350935)) (node (lf 25841275035655) (lf 1695939) (lf 69826438094895) (lf 126453501706256)) (node (lf 12684992653) (lf 5704933395) (lf 16577650871) (lf 14228570196))) (node (node (lf 112709673787525) (lf 16711622825) (lf 53332690034775) (lf 3350935)) (node (lf 14832328845) (lf 11953868503918561476612) (lf 61029808365639) (lf 3260747)) (node (lf 8486285992611741450374) (lf 14832738501) (lf 140753462198480) (lf 14227767331)) (node (lf 16040452263) (lf 46734747664404) (lf 17114833147) (lf 15301640259))))) (node (node (node (node (node (lf 155655) (lf 1925187) (lf 155655) (lf 155655)) (lf 1450033) (lf 990909030104334484) (lf 16846119099)) (node (lf 13758734477) (lf 4228341811) (lf 69825364451415) (lf 3326217)) (node (lf 990895282450497676) (lf 15369674949) (lf 468430992672604198) (lf 3342673)) (node (lf 216195324652584968) (lf 8707854109071898083468) (lf 140753327751344) (lf 15033720928))) (node (node (node (lf 2483101701) (lf 138552693194836) (lf 2483101701) (lf 2483101701)) (lf 3557187603) (lf 1108007568553951430) (lf 139104664527069)) (node (lf 1543675923) (lf 68723570810925) (lf 17114587355) (lf 3195173)) (node (lf 811043) (lf 15503909063) (lf 893035) (lf 3195245)) (node (lf 385059) (lf 16040714439) (lf 2023603) (lf 11274838056))) (node (node (node (lf 4764803079) (lf 139653010145376) (lf 4764803079) (lf 4764803079)) (lf 32988905898004) (lf 53332555817045) (lf 9445881521099734106334)) (node (lf 14295408787) (lf 17114325179) (lf 140752589668560) (lf 3326251)) (node (lf 125905692598437) (lf 647245) (lf 16980484301) (lf 9663963152)) (node (lf 7315267629) (lf 1712333) (lf 16443547829) (lf 117659824472116))) (node (node (node (lf 11342520455) (lf 17046683755) (lf 11342520455) (lf 11342520455)) (lf 1107986675685277862) (lf 139103322218709) (lf 1157564759124410592)) (node (lf 1212552) (lf 565315) (lf 468429893160960036) (lf 3293509)) (node (lf 100617059377319) (lf 1053962173398220994) (lf 16040911023) (lf 139647641436176)) (node (lf 3288719399) (lf 14698586323) (lf 1153058410315284664) (lf 1491051)))) (node (node (node (node (lf 548883) (lf 16644595832) (lf 548883) (lf 548883)) (lf 3288703017) (lf 1098999269653250196) (lf 68727731888189)) (node (lf 11745222791) (lf 12819325083) (lf 12913288357382577635406) (lf 3293461)) (node (lf 12751945870) (lf 117111747289221) (lf 131407143297191) (lf 3277149)) (node (lf 468400752277356552) (lf 7449747535) (lf 811091) (lf 15436374118))) (node (node (node (lf 4630814725) (lf 126458199326806) (lf 4630814725) (lf 4630814725)) (lf 12550840499) (lf 8255152219) (lf 9445872513900345000124)) (node (lf 10403094675) (lf 16980091067) (lf 17114587343) (lf 3326245)) (node (lf 1859747) (lf 127008023044231) (lf 1941739) (lf 3342701)) (node (lf 876603) (lf 16040714383) (lf 1859795) (lf 123156577386536))) (node (node (node (lf 11208302727) (lf 136354743648356) (lf 11208302727) (lf 11208302727)) (lf 103915996881045) (lf 68725987057749) (lf 9445881518900173848766)) (node (lf 1220741) (lf 17114325167) (lf 106993846205060452603936802) (lf 3178813)) (node (lf 125906229502117) (lf 745551) (lf 139104127590573) (lf 12214992912)) (node (lf 11879686309) (lf 1843409) (lf 16712130775) (lf 12080472116))) (node (node (node (lf 11342520453) (lf 139654889193596) (lf 11342520453) (lf 11342520453)) (lf 12416639157) (lf 16980386013) (lf 3219847)) (node (lf 12349243528) (lf 1614019) (lf 1099008066820260004) (lf 3227975)) (node (lf 127004935774343) (lf 7315529805) (lf 140203773452495) (lf 12080930868)) (node (lf 7449468967) (lf 14698569875) (lf 2056315) (lf 17047142526)))) (node (node (node (node (lf 1597573) (lf 17047249022) (lf 1597573) (lf 1597573)) (lf 11879702697) (lf 47834259308566) (lf 563017030879117372)) (node (lf 97316511015049) (lf 9224227824150620029082) (lf 123710025162959) (lf 3227927)) (node (lf 14899724430) (lf 1630279) (lf 1108012517094375590) (lf 3244383)) (node (lf 101716168335497) (lf 7449862223) (lf 2023669) (lf 16643981347))) (node (node (node (lf 11074117765) (lf 138552827412566) (lf 11074117765) (lf 11074117765)) (lf 6863008549520194945170) (lf 16846135515) (lf 2089087)) (node (lf 945853788618653843) (lf 16980091053) (lf 53332622934096) (lf 3260711)) (node (lf 29139809902597) (lf 14027382921) (lf 1941613) (lf 3342703)) (node (lf 1925293) (lf 53331750395921) (lf 16980582645) (lf 15771959336))) (node (node (node (lf 13356032135) (lf 15772467302) (lf 13356032135) (lf 13356032135)) (lf 9002857884217955877012) (lf 12839492372788973043788) (lf 141304359002337)) (node (lf 14295408773) (lf 4228259873) (lf 59930162520133) (lf 3211583)) (node (lf 8412490009117514285188) (lf 1695949) (lf 1957999) (lf 117657408552976)) (node (lf 12684992677) (lf 1728595) (lf 17114783927) (lf 139650057355316))) (node (node (lf 11342585993) (lf 16711622839) (lf 16980353229) (lf 3293443)) (node (lf 14698111123) (lf 1613893) (lf 1099008066820014244) (lf 3162443)) (node (lf 127005875298439) (lf 14027432133) (lf 17248936145) (lf 1597475)) (node (lf 16040468655) (lf 51132995510293) (lf 8523833435) (lf 14362894422)))) (node (node (node (node (lf 1335443) (lf 126458065109076) (lf 1335443) (lf 1335443)) (lf 11879653521) (lf 122060220809414) (lf 141304224719069)) (node (lf 936845489248256140) (lf 68723570860085) (lf 15101321423) (lf 3244321)) (node (lf 1335331) (lf 12027664488512300269574) (lf 57731273498665) (lf 3162467)) (node (lf 828759099802173576) (lf 14966989007) (lf 2007219) (lf 17046683683))) (node (node (node (lf 13221798021) (lf 15033262176) (lf 13221798021) (lf 13221798021)) (lf 33538661720085) (lf 14967070875) (lf 69827176546366)) (node (lf 1243022085866012676) (lf 8523341871) (lf 1153045214564942032) (lf 3195179)) (node (lf 55528894275589) (lf 114362498449544) (lf 13429788191944845393964) (lf 3219847)) (node (lf 1053944579064430754) (lf 14027448465) (lf 16980549861) (lf 12215287860))) (node (node (node (lf 22541129293829) (lf 16643981419) (lf 22541129293829) (lf 22541129293829)) (lf 105015777091751) (lf 139103053766869) (lf 17249050873)) (node (lf 117110136283269) (lf 34088887386144) (lf 57731139018789) (lf 3178821)) (node (lf 56628003282983) (lf 1794255) (lf 13503516619794991923246) (lf 9664552976)) (node (lf 15906349229) (lf 6107619411) (lf 2039929) (lf 14362787926))) (node (node (lf 11611021453) (lf 1116994424628740264) (lf 69825498701915) (lf 3178761)) (node (lf 103364428988556) (lf 11953940561512599404548) (lf 56631493189671) (lf 3293515)) (node (lf 8486322024707295297670) (lf 15906480325) (lf 140753462198448) (lf 14228414548)) (node (lf 12819226767) (lf 50583239688212) (lf 16980599003) (lf 15302418532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x104a2fdc52d0bf5 0x9a2438c3190902 0x962130c2610b4e 0x992128c2510b3e) (w 0x17c43204259845a 0x21ce1ec841484d3 0x21d60eb81d901fd 0x21de308858b07f1)) (q (w 0x18c243cc58b0c81 0x41a318c6350b32 0x9aa083c38106fa 0x6fc165864903fa) (w 0x18d631882af056e 0x13c6278859b09ed 0x144a27bc2030125 0xd9a43dc5a70b62))) (q (q (w 0x105243ec49f092a 0x1674203487f8b26 0x16ac2044407881e 0x22062fe862a881f) (w 0xf641fd48838b82 0x221e2ea8420910b 0x107e20f85a50849 0x102a444c4970646)) (q (w 0x1ada06fc0df0612 0x194c44046b78e66 0x15043e548818b6e 0x150440e488b8faa) (w 0x1684315488d904e 0x22462668502911f 0x17aa449c0d90811 0x1be22f6c5ed0b2e)))) (q (q (q (w 0x1ccc39548958e7e 0x225e2dd85e28e57 0x99244cc2cd04c1 0x13b244dc5d7059a) (w 0x5b428b489d8a82 0x108a44fc3270bb2 0x126c21048a1864e 0x22962c5863c9147)) (q (w 0xc0420248a78826 0x22ae2fe862c9153 0x175425683290849 0x22b62e48892884b) (w 0x5140a5884d037d 0xca420f48af8252 0x22ce28e883a9163 0x94a45ac69501c1))) (q (q (w 0x34407248b78b4e 0x22ee18084069173 0x1f5245ec3cf0991 0x209245fc5bd0b6e) (w 0x18c2460c7d301b2 0x19e434d48c38a82 0x16dc2e088248cf3 0x1f5c06c88288d37)) (q (w 0x1b1438e86fe918b 0x6fa463c1b106aa 0x5ac13348c98ad6 0xe541cc88a69197) (w 0xe661948022872b 0x992453c14504a1 0x19f436348cd8576 0x167421146c78362))))) (q (q (q (q (w 0x173c19485e9119f 0x234e1f2840891a3 0x98246ac5d704c9 0x164427348d782d6) (w 0xad42e1862e91b3 0x2376256888691b7 0x237e06880d30f89 0x1022470c59f04cd)) (q (w 0x8b412948e38b82 0x9cc3df48e58b92 0x9bc3d248e78f46 0x239e47388e984f2) (w 0x23ae1a083770685 0x1a5e34b87390e2d 0x38434ec67d0d39 0x23b60e781be8e2f))) (q (q (w 0x203e3cc880f0045 0x23be3da82730fcd 0x11dc478c5470c61 0x23d6194842291e7) (w 0x94a47bc2350045 0xb140df48f9856a 0xe66178839891f7 0x67247ec5b30845)) (q (w 0x18c247fc1290256 0xf641fe49018a6e 0x241624888b09207 0x1902483c49b083d) (w 0x16cc13349098bee 0x17fc221490b8b4a 0x243e10d819e921b 0xff2488c5d704cd)))) (q (q (q (w 0x1b140d849138b26 0x245625084c68d8b 0x15ca48bc46f11b5 0x23dc1334919874e) (w 0x23de0b685db0656 0x246e21a837d06cd 0x247626384c9074a 0x18d631a859f0c55)) (q (w 0x99a48fc8790829 0x4ac09687730bba 0x8b42e188f89243 0x248e09c824691f3) (w 0x22ea21bc4370b69 0x31c011492588e6 0x1d4073492781ae 0x102c48d84089253))) (q (q (w 0x1914304491b924e 0x18260dd81b9087a 0x19161f2891b0841 0x1efa493c5f10c29) (w 0x1f72495c27704f6 0x30c011492d84ee 0x33c077492f819e 0x24ce32c88289263)) (q (w 0x13ca49ac43f0961 0x181c2da4937860e 0x24ee1e383449273 0x163430a493d8602) (w 0xd5444a8730927f 0x4c40c447318abe 0x250e2fe86469283 0x1b044a2c7390ce1)))))) (q (q (q (q (q (w 0xacc0df49478022 0x252e222840c9293 0x1bea156c2ad1291 0x25161aa8011128a) (w 0x22d24a4c371096d 0x19be008866d0cde 0x1bea4a6c5ad0ca1 0x1624272494f8e72)) (q (w 0x254e241841292a3 0x110a4aac11b0979 0x13b24abc0f508c6 0xa6412949598a9a) (w 0xabc15b81be92b7 0x257609c84e6855f 0x45c088828f05a1 0x19ee33e867a92bf))) (q (q (w 0x138a33ec231016d 0x6fa4b0c3f90b1e 0x95412982c303ae 0x16d24b1c22d04b2) (w 0xbdc27649658466 0x1b41a2496787f2 0x25ae09c818892d3 0x18424b6c233037d)) (q (w 0x17fc2da496f8be2 0xe742a5836692e3 0x25ce17885850afe 0x7562c281d50af9) (w 0x5e24bac57d0aaa 0x6fa4bbc1f30326 0xa8c17146058c0a 0x25ee252842092f3)))) (q (q (q (w 0x18424bec3b30979 0xa8c30a497f8a6e 0x424c1c5f11303 0x13b2338c6730ce2) (w 0xdec2aa46738b72 0x44a4c2c57f0b0a 0xf644a9498781e6 0x24e61f589389313)) (q (w 0x18424c5c6c70e6d 0x25b4132498d86e6 0xffa4c7c12b02e6 0x5a40df49918172) (w 0x265615d863e9327 0x90a4a3c9470361 0x1b040d849978b1a 0x26662c484e28d83))) (q (q (w 0x6fa37dc6fb06a9 0x1852155c2b10556 0x266e1fc82b18b16 0x267632c865f10dd) (w 0x180c25380f50885 0x26860eb8252933f 0x422059c0b3046d 0x3cc14b423780f6)) (q (w 0x26962a784ee9347 0x19024d3c2f707f9 0x19a400849a98b1a 0xb3432846698cd6) (w 0x1f5a4d5c47b0cd7 0x14d430249ad8cb2 0x180c25386508c0b 0x26c623d84b8935f))))) (q (q (q (q (w 0xd9a4d9c2f707f1 0x8cc14b49b581ea 0x26e62fe8648936f 0x105a4bbc12b12ed) (w 0xaf44c549bb87b2 0x18f432081f10abe 0xc4e18984f29317 0x184a4dec4830971)) (q (w 0x178413249bf8546 0x1fc04f49c18b3e 0x271649f82429387 0x1ef24e3c21d013d) (w 0x2da4e4c7ad0906 0x8d406589cb81e2 0x1ac04d49cd87d2 0x27462dd85e8939f))) (q (q (w 0x274e41b89891339 0x17a42f685b7104e 0x9dc4e88317064e 0x11d420449d58b9a) (w 0x276632f85e293af 0x3c408749db8b9a 0x27544ed87ec93bb 0x5e413e85ec93bf)) (q (w 0x2624437864903f2 0xc5c2e6812b106e 0x27542cc850f00ae 0x277c2db85bb104e) (w 0x1d407649d5864e 0x275419389d293c3 0x277c2db85bb104e 0x24bc07449d3862e)))) (q (q (q (w 0x27562278614925f 0x4ac17885e1125d 0x9dc2f445e180ae 0x277e2f085cd125f) (w 0x5e40fd81f9022d 0x15c09585e904fa 0x16d4059810e93c7 0x7e44f1841b0c12)) (q (w 0x9f40bc81b903f6 0x182c02b812b0bd2 0x26244ef87df0472 0x178428683170b9a) (w 0x19143ee40b393a6 0x246c3ee441b8256 0x4ac20d84b10876 0xe94259805705e2))) (q (q (w 0x5e413e89d0874b 0x278c1d281bb1046 0x15c2e6812b13be 0x1082059c0b30bc2) (w 0xa4c2da43a587ca 0x9dc3f74293852a 0x17842f480b3052b 0x225438a40b38b9a)) (q (w 0x10ee247841b86aa 0xae2247c07b139d 0x7ec049450d851a 0x182603c80ee8bc3) (w 0x226a322c21505c5 0x2ca44ac2cd129a 0x167446e40b38cb2 0x25362de85e89237))))))) (q (q (q (q (q (q (w 0x2cc49549cf84f6 0xc5c4c489ac93bf 0x17344ef89d10f8a 0x273c05983270f8e) (w 0x9f42f540b38b9a 0x15c2e6812b02f2 0x9dc2f549ad8166 0x26124e7c0b30b9a)) (q (w 0x178a4efc5e30b72 0x277a4f1c6490b32 0x6cc0dd81f30c16 0x274c05989cf135a) (w 0x2612059c50f0b9a 0x16dc2dc81790366 0x178c13b827d12ee 0x261609588690bda))) (q (q (w 0x17ac13b827d02f1 0x4ac4c289e303f2 0x17ae28785cd00ae 0x45c08983a91369) (w 0x130243ec2f110fa 0x199442349858936 0x101a4d6c5eb0166 0xe7426049b585ee)) (q (w 0x274e0388344939f 0x17ae2f586591359 0x13924d6c27704c9 0x278e12289df8b22) (w 0x27962c2837b0afd 0x4224f3c08b0141 0x15c40df49e980fe 0x27b61f6842293d7)))) (q (q (q (w 0x1cfc37049ef8bba 0x27c602b82668dc3 0x231a4f9c1d90211 0x144a4fac5590ab6) (w 0x7e40be49f789a2 0x108c133826513e2 0x11ac1e284c893f3 0x27f61e084c693f7)) (q (w 0x13224fcc92113f1 0x1c449849ff88da 0x155c18b851a9403 0x28162dc85e89407) (w 0x19942f64a078b9a 0x282e06882509413 0x98a102c08b0409 0xbdc2734a0d82e6))) (q (q (w 0x28462ab8510941f 0x23b2509c5410c59 0x14428b48ed83ea 0x23e0478116942b) (w 0x4250bc0d90815 0x174c289467b8cf6 0x286e24c841e9433 0x287626885d90a2d)) (q (w 0x45a50fc17704cd 0xb2c47d4a218116 0x171c0a9825491f7 0x19240fe82629447) (w 0x28962eb85fd0596 0x8b412c81f904cd 0x168430081bf144f 0x28ae26685049453))))) (q (q (q (q (w 0xd0a516c5db04b1 0x268412a4a2f8656 0x221e24c88869343 0xb2413081fb022d) (w 0x28ce47d82589463 0x258a51ac4cd0a0d 0x175c5194963944e 0x8b451282ac9467)) (q (w 0x28de1e78342944b 0x28e62a1830309d9 0x18fa508c3171421 0xcac51b4a3b8be2) (w 0x192c2b58604947b 0x253c3714a3f8c9e 0x226a4a7c2ff06aa 0x16a427a4a41845a))) (q (q (w 0x192a522c62b1487 0x291e30281bf058e 0x193632685a10c9d 0x193e01b81d902ad) (w 0x178227bc3af09ed 0x4a432745e180a6 0x5ee095817a8c9f 0xcc22b9c5310ae5)) (q (w 0xbd4269433185e2 0xfc617983f089a7 0x5e218ac2ef0629 0x4ac0bf41798256) (w 0x5f6095817c82ff 0x55a2aac52f0aa9 0x4a40aa41578252 0x566094815882ab)))) (q (q (q (w 0x290248cc5311231 0x4a44764a4184de 0x14fe293853e91db 0x58a29ec5270a79) (w 0x48c0b241638246 0x8ae092822a82cb 0xbfa1f1c2eb07c5 0xba418f42ff85ce)) (q (w 0xc861748320863f 0xbf22b0c5290ac1 0x14a42af42fd85ce 0x133e29584ce8abf) (w 0x50a0a0c1210281 0x171449b41438242 0x26962df89a4926f 0xc4a4d6c5d11359))) (q (q (w 0x17444e043138b8a 0x285e2e48a169383 0x2472522c5bf1489 0x176c4c7491d85de) (w 0x25ce0db8972931f 0xe5247bc2f111ed 0x14a44fa43958912 0x18d62fe863493eb)) (q (w 0x4233bc6770021 0x19d4008466d8cda 0x19d635e81b08023 0x6c235ec6bf0361) (w 0x1b2411541b18d86 0x1b0e365822a8d7f 0xd52115c6cd0455 0x1be41aa46c98dee)))))) (q (q (q (q (q (w 0x1b3637e83548d97 0xd5237bc6ff06a9 0x1c241f143558e02 0x1be639084ce87c7) (w 0x133a37ec723099d 0x1d042fd44cf8e3e 0x1c063a285fa8dff 0x17ea384c73d0bf5)) (q (w 0x1cec36a45fb8e86 0x1a4e39d86928dab 0x1baa358c73b0d61 0x1cec33a46eb8e76) (w 0x1b2639d86c88ceb 0x133a1f1c73b07c5 0x1cfc35344cf8e76 0x1b4639f86d08d4f))) (q (q (w 0x19b238fc73f0e4d 0x1cfc35e466d8e7e 0x1b2e39f86ca8d7b 0x1a0a384c73f0e11) (w 0x1ce434546838e72 0x1aa639c86a88d17 0x1b8a35ac7390d69 0x1ce437746e38e72)) (q (w 0x1afe39c86be8ddf 0x1aaa37cc7390df1 0x1ccc37246ab8e66 0x1bc639986f08dcb) (w 0x6c2008c7330021 0x1ccc36641b18e66 0x1a1638e86848d9b 0x1a82347c71d0d1d)))) (q (q (q (w 0x1c7437346a18e3a 0x1bce38e86f28dcf 0x1c42382c71d0e09 0x1c7438d47118e3a) (w 0x19de38e86768e37 0x1b6a37bc71d0ded 0x1b7435746db8dba 0x1aee36e86ba8d5f)) (q (w 0x1a42343c6dd0d0d 0x1b7435146918dba 0x1b7640580228d47 0x8a1aec35d0045) (w 0xbbc01142f385e6 0x1c763bb802285df 0x8a390c8090045 0xbc401142e585ca))) (q (q (w 0xbd617a802285e3 0x8a1acc3590045 0x1ea4011436386c6 0x1c9e3ff80228e47) (w 0x8a399c7f30045 0x205c01147399026 0x1cf63fb80228e77 0x8a39fc7db0045)) (q (w 0x1fec01147419006 0x1d163e180228e87 0xd9a011c7530045 0x1dec1b340218042) (w 0x5e00b83668ea7 0x1d4a00ec01d06cd 0x1e5436e43678f2a 0x134e09784d28dbb))))) (q (q (q (q (w 0x1c8238ec11f0e39 0x1de417247218f26 0xbd609782f485cb 0x133a37ec1270df9) (w 0x49c37c44cf824e 0x1c8e3b587228df3 0x1cca393c78b0e4d 0x1e7439c47338efe)) (q (w 0x1cee3d0873a8e73 0x1cfa39ec7830e79 0x1e3c3a0473f8ee6 0x1d0e3c387428e83) (w 0x8a3a2c76f0e89 0x263c13040238e92 0x1d4e2ee89f88e93 0x278a31ac5d70c69))) (q (q (w 0x4e427447778272 0x4e446c82408ef7 0x1f0e0348a3c8f53 0x1f6e1138225128d) (w 0x1fce1238243026e 0x55a3fbc3070689 0x1fee12a89a10066 0x5c00e8021101d)) (q (w 0xc2c1a247ff90c2 0x176c28b4803879e 0x15f2405c16d1013 0x2352409c5430796) (w 0x35c391481791f6 0x158c2bf48d9818e 0x12741e084be931f 0x98c16288ec93c7)))) (q (q (q (w 0x158c43d819f033a 0x144a162c16d0bae 0x28f62b189f982da 0x1032524c4450971) (w 0xf6c4a24a4b85ee 0x4c4273494587ba 0x293e4898242949b 0x251e0af8161128d)) (q (w 0x622528c5fd0c95 0x2422529c13102b6 0x16ac211490988fe 0x8be11789a294ab) (w 0x295e09181210311 0x17fc25283eb12ad 0x8c41f680b692af 0xff252cc0c901e2))) (q (q (w 0x111c1fc4a5b8172 0x111c23f84b894bb 0x29862568a5094bf 0x2402531c5d514a1) (w 0x135c2ca4a65888a 0x29a6256865094cf 0x1b4e15481b10da5 0x29ae2e184751125)) (q (w 0x22a2536c3830c5d 0x12943ff48a988e2 0x7439d4a6f8956 0x28a538c869002e) (w 0xfea539c07b00da 0x252a53ac633088a 0x184c431494b8172 0x102253bc5270a5a)))))))) (q (q (q (q (q (q (q (w 0x14b43084a798172 0x29f6255841e94f7 0x37a53fc5f50c29 0xf9444940df8b92) (w 0xf4c53948938b92 0x7a40f5863e94e7 0xbac17383f89503 0x7a40f586429507)) (q (w 0x1b24392853e950b 0x2a260e38a878a4e 0x1c0a545c02d09d1 0x1072381c3b90d92) (w 0x14fa546c5d9064e 0x19ec3744a8f838e 0x2a46173802d05fa 0x250a102c2c90409))) (q (q (w 0xb345284a938caa 0x2a5e29584e4952b 0x1b0254cc65514c5 0x29ea54dc2870d7e) (w 0x13342ca4a7b8a4e 0x48c090818a953b 0x7160e28618953f 0x2a8629c82f912c1)) (q (w 0x29fa551c7050771 0x12c2834a7f853a 0x7ac0f38a2a954b 0x2aa626684e4954f) (w 0xfec1ff82f91289 0xe5c28149459506 0x1245524aab8722 0x1754256864a954b)))) (q (q (q (w 0x21ba556c5fd059a 0x158c2c24aaf895a 0x2ace26684e29563 0x13a2545c13b1515) (w 0xf8a55ac37106ea 0xf8e1fa842d0156 0x149c54786c70e5d 0x14b4294863c87eb)) (q (w 0xaf42fc8640956f 0x2aee19385109573 0x13345524abd8ac6 0x2b061e9833e957f) (w 0x29862ea865514c1 0x121425d838f0c79 0x2a5e2938a969587 0x1652562c2bd05b9))) (q (q (w 0x184a26cc60d09b2 0x12b43f749999332 0x2b2601f82ee958f 0x5c010801d0e4d) (w 0x7160e381c49597 0x2282566c5630ca1 0x19543174acf87ca 0x2b4e2e18ad18bfa)) (q (w 0xf9456ac0dd0819 0x2b6615d864095af 0x107a564c1291591 0xdbc4b04adb88f6) (w 0x1214320496186d6 0x2b7e2fc863e95bb 0x22aa570c5691285 0x2b8e2e182b30a92))))) (q (q (q (q (w 0xf0c2b2832d0761 0x9aa572c4ab011a 0x841784ae782b6 0xdac1b7887695d3) (w 0x1bdc396853c95d7 0x1fc2a481e295db 0x2bbe2b1851283c7 0x1b12562c29d1589)) (q (w 0xb82578c209041e 0x5cc2894af3857e 0xad45694af58ace 0x2be632a8ae295ef) (w 0x8400b801d0e79 0xb0416e4afb9066 0x2bfe2f9861495fb 0x1442580c6d90581))) (q (q (w 0xc9c2b184270b5e 0x2c162d486509607 0x23d2581c5d91605 0x17542114b078bba) (w 0x2b8c47d864a9613 0x231a571c5fd0caa 0xf6c1fc4b0b9572 0x11dc23187fe961b)) (q (w 0x2c463008632961f 0x139a537ca6f083d 0x1cd42af4b13899a 0x27962b189e4962b) (w 0x6fa546c3e51519 0x180428b851103fa 0x18c431785490b52 0x2c661938342962f)))) (q (q (q (w 0x2c6e1de83c70ffd 0x158c32385a90a25 0x16a42884b1d8cb2 0x2c742b180b30c8e) (w 0xb3c51f4b1d8cb2 0x121423f86f6963f 0x29761ed8a5c9643 0x29c6434802114e1)) (q (w 0x190a591c4ad1051 0xedc25e4b258aae 0x113c3f643b7889a 0xc8c1948ae8964f) (w 0x37e1f280de95d3 0x107a594c3050689 0x12ac20e4b2b864e 0xc541a04b2d8646))) (q (q (w 0x25c41b34b2f91d6 0x2cc617a82f1025a 0x1b61e9806d0685 0x145c28881fd02f1) (w 0x1941e983429667 0x134e29984d2966b 0x2cde1a180350675 0x102a59cc3150675)) (q (w 0x11dc08440cd819a 0x2cf61f682f29677 0x25d259fc5f10c79 0x2040844b418ad2) (w 0x151c23888829687 0x864045809e968b 0x15ac1678648968f 0x28361648a0c9693)))))) (q (q (q (q (q (w 0x2d2e2e586590bc5 0xfe25a6c2a505c5 0x2a9c1704b4f89ba 0x2aae55584ba96a3) (w 0x1cb218fc04d063d 0x2d4e29e82ff0dce 0x2d561fd81cd005a 0x21da26ec4dd1619)) (q (w 0x140a29cc53905f2 0x2aac43bc38f0716 0x1076251841c9557 0x2af25abc5630a21) (w 0x17ac2894abd8baa 0x17ae2e586370a22 0x19d45acc7250a79 0x2d76068825296b7))) (q (q (w 0x24a4fec49f13f9 0x2d7e089811103fe 0x3ba5b0c5bb0815 0x26e2077c07101aa) (w 0x198c3154b638bae 0x2d9e23d841296cb 0x1c8a5b4c5410c55 0x176c50f4b6b81e2)) (q (w 0x28560278a1496db 0x5f25b7c5430b0d 0x143e02b81fd0a1e 0x2dc62db865f0bcd) (w 0x17b25b9c90b0845 0x1a41794b758cb2 0x2de6035872296ef 0xbfa5bdc06301d9)))) (q (q (q (w 0x19425bec6690dbe 0x26840ab4b7f89ee 0x2dfa5c1c2551703 0x17241294b7f8b5a) (w 0x15140a784ee970b 0x30c0678722970f 0x144405985129713 0x2e3616489ac9717)) (q (w 0x108a5c7c4d109dd 0xe541cd4b9187ca 0xe6e1f28404872b 0x161a5c9c3070809) (w 0x7141714b95879e 0xf3c2634b97854a 0x10ac21883fa9733 0x2e6e2f885948863))) (q (q (w 0x2e76202803d0811 0x1bc4984b9f8b76 0x2a0e2278a829263 0x12fa5d0c3fd0fe1) (w 0x80c08b4ba38cca 0x2e9e1848406974b 0xc1c3fe4ba981b6 0x198c1ea84c49757)) (q (w 0x2b362e98acc975b 0x2ebe07380750ea1 0x14425d8c06b01cd 0x174c2b78bb3864a) (w 0x2460488116976b 0x191a5dbc52309cd 0x254a5dcc5d30ac6 0x5a5ddc2eb05d2))))) (q (q (q (q (w 0x264051808d079a 0x8543a8806b00f6 0x237204cc207100e 0x33c5d8475187ca) (w 0x2ef603880e69763 0x2aea4e7c497139d 0x1e413f4bbf8bb2 0x19325e0c0e701d2)) (q (w 0xb925e1c569093a 0xf045e2c021002e 0x2f2632e8914978f 0x45a5e5c3070815) (w 0x108a1d1c4c70746 0x4e45db4bcd8bb2 0x5525dbc2ed05ce 0x140c4004bcf83b6))) (q (q (w 0x22862ec88a097a3 0x20025e3c3cb178d 0x12bc3264bd3946a 0x11d43194bd58ad2) (w 0x2cdc59c4bd78b82 0x2f661e784c09673 0x11d45d34bdb8936 0x9f42f44ba781ae)) (q (w 0x2ef60678bbc97bb 0x3925efc5fd1691 0x17342f14be180e6 0x2f965dd87f897c7) (w 0x2f9e204837d0815 0x2f1a5f4c21505c1 0x104c3fa4bc7900e 0x2fb62dc85e297d7)))) (q (q (q (w 0x27625f7c465080d 0x724ecc5b70b9e 0x108c20f839f07d6 0x13c2e7834311d6) (w 0x173c33285e297e3 0x2fd62a084ee97e7 0x2c725f8cbf10a2d 0xc1c2764b1d8b9a)) (q (w 0x2fe605c824297ef 0x2f2a5fdc0d301cd 0x17044544bcb8b8a 0x275a5fec3e51153) (w 0xf944ebc5c101a6 0xff405c80e697ff 0x2042600c2e705d6 0x12ac4584c039506))) (q (q (w 0x2da62df8b68980b 0x22c2603c06901cd 0x19742614c098936 0x303606987f09817) (w 0xcf2607c3cb0981 0x15f2608c3c50606 0x745e34c1383ee 0x13242ff83cb0782)) (q (w 0x201c33185410c56 0x30561838406978f 0x241644489050039 0x2f1260bc0790689) (w 0x160a5e2c807003a 0x1c44014c1983ea 0xca460889049007 0xfa45e5490580d2))))))) (q (q (q (q (q (q (w 0x306e24f84c09823 0x39a486c4911219 0x16fc5094c1d80b6 0x11ec24d8bea9427) (w 0x2e6a5f5c2eb05d2 0x18aa5cdc2ed05d6 0xddc1bd84050b56 0x11b42604c1f8b82)) (q (w 0x308e1f584209843 0x1862612c0c705c9 0xa8c1204c278546 0x30ae1f688a09853) (w 0xc9c2e78bf11665 0x30b606880e897e3 0x2fc2612c0d71849 0x1e43fd4bf189a2))) (q (q (w 0xf3404080a2985f 0x17f415a8a129863 0x2f7e32a8bde9867 0xc8c1de83070675) (w 0x30de09884f0986b 0xfe261cc1790a25 0xcac2884c3b889e 0xe6e183839a987b)) (q (w 0x28124bdc3eb12f5 0x3645d04a0584ee 0x30fe11a82669743 0x16bc2798bcf09d9) (w 0x8d44e58bcf8b3a 0x38c038806905ca 0x31063ec826f04e6 0x102a621c3cf0689)))) (q (q (q (w 0x30043f885c501a6 0x35c0734c459882 0x30043f88c45179e 0x1f6413782731882) (w 0x2e41fe8c0c9883 0x303617582e701d2 0x2e45d04c419882 0x30425d0c2e705d6)) (q (w 0x1a40764c11818e 0x311e166826a988b 0x382624c11b05c5 0x2c1a6848d0d2e) (w 0x105c2098351001e 0x3e33188c28017 0x88c1a6c5dd04d5 0x18e420985950fea))) (q (q (w 0xbac17482bb0c76 0x18aa1a8c7d905da 0x16fc2fe85410caa 0x1a5e2eb866a8c73) (w 0x2f4a625c9891029 0x22525e9c15b02da 0x11ec24188150ac6 0x200420987d90bb6)) (q (w 0x226244ac2eb05d2 0x254c51a881502b6 0x14743ec82eb05d2 0x19646254895912a) (w 0xba44e887f10bda 0x225440687d90ba2 0x1e9a44acc410ffa 0x1f044068c4b976e))))) (q (q (q (q (w 0x3136137827704e6 0x31043fe87d9112a 0x313e62687d8912b 0x3ac2cf80790ea5) (w 0x2c1c4508c250816 0x31043fe8c4f0fb2 0x309644a87f507ca 0x1f04625c0791895)) (q (w 0x2e440880eb11f2 0xb9c17583fd1506 0x31463f88c4f0fb2 0x148c400816d0f4d) (w 0x3142629c7d90a3a 0x314662087fd184a 0x5f262ac59f0bd1 0x17742f44c57988a))) (q (q (w 0x20342db8c0298b3 0x1fc43ec8c5918a2 0x1ff46278c51101a 0x225644a87f51882) (w 0x2252601cc5504cd 0x19942f34895984a 0x309603c80ec8bcf 0x1f64627c2771411)) (q (w 0x305a628c8950ff2 0x148c3d38c55879e 0x22543fc8c410ffa 0x203244acc51101a) (w 0x31043fe8c511896 0xa8c29187a89897 0x17042024c598f4e 0x9cc0764c5b88ce)))) (q (q (q (w 0x312c62ecbb70f4e 0x1ff4628880d0fb2 0x5b41334c4b9882 0x3642e4825498a3) (w 0x165c51382aa98bf 0x139c098825104aa 0xb9c40387791742 0x8b462087fd05da)) (q (w 0x1f6462587c104de 0x3640744895912a 0xd401e80ea9743 0x13c0288b72806b) (w 0x9dc4e84c418bba 0x31644064c4b8ba2 0x9bc13b82730f82 0x274262cc7d905ce))) (q (q (w 0x2edc4068c618ba2 0x2f4a631cc590fb2 0xb6a5e9c7d905d2 0x9840cc82bb040e) (w 0xb9c273813117a6 0x99a0ccc7d905da 0x176c4058c658b62 0x1474400830911ee)) (q (w 0x3184406819918a6 0x1f643bc8c630f4e 0x1f020cccc59112a 0x66662c81991742) (w 0x2392630c5dd0749 0x1f6415187c111be 0x31640cc829907e6 0x1ff20ccc8951756)))))) (q (q (q (q (q (w 0x1304183833918ba 0x2fac23388950fb2 0x2e8219cc1991022 0x1f02472c7d904de) (w 0x98219cc8e50672 0x2edc3d3827317a6 0x22543ec83070ffa 0x2f12472c7d9059a)) (q (w 0x108425284ab0602 0x254c3fa85dd07ca 0xbac17488e5102a 0xce43fc88950fb2) (w 0x254c2ee87f491cb 0x2684519881512c6 0x1f04116826f01b2 0xba419c87f911ca))) (q (q (w 0x1f6417588070ef2 0xce60cc88110b82 0x23962e8827716e1 0x20340cc88110fb2) (w 0x23dc28b41998672 0x99c40087a70b62 0x1ff4629851d0a46 0x274440683070612)) (q (w 0x66444a87d90ef2 0x200428e8baa8673 0xce42e885db101a 0xce60cc88950fb2) (w 0x20343d385231755 0x66419c827704e6 0x28120ccc8950fb2 0x111431943398ba2)))) (q (q (q (w 0x8b42e38254940b 0x2e8605c80e89467 0x30bc0754bab87fa 0x1f646268c0c976f) (w 0x2b8624e8ae097a7 0xb9c1fc8445178d 0x16fc0cc87f105d6 0xb6a5e3cbd30ffa)) (q (w 0x2f1c40842898512 0xddc5e24bc78ff2 0x221c4e784c107d6 0x221e44a8a1b0932) (w 0x2054443800b0fe9 0xb9c1fc844505d2 0x1fe40cc87f105d6 0x221e35a81648017))) (q (q (w 0x9ac1a885db17a1 0x2e6c11182ed05d2 0xd4615d87d9178e 0x14c0c4809905c9) (w 0x3d4078835102b6 0xaec5f58113022e 0x2e6c11e82730f4e 0xb9c3fc83fd178e)) (q (w 0x1f64606826f0f82 0x26617581990fe2 0xb6c104820f16b5 0x17c411286130132) (w 0xd2440287751736 0xa8c5e982730f4e 0x303413787c1178e 0x2eba005c00b0fb2))))) (q (q (q (q (w 0xb9c1fe80b90236 0x6643f8800b05d6 0x8fc60e818e8017 0x9cc3d3800b05c6) (w 0x1fc417383fd0172 0x303413787c10332 0x552005c7d905d6 0x8545d7409983b2)) (q (w 0xbac1fe80b90016 0x303413987a705ce 0x2e0cc87f10fb2 0x3de1f780f7016d) (w 0xcd42888565178a 0x5dc17280c301ce 0x13442ed830304ba 0x1ff418585211002))) (q (q (w 0x9cc3d3800b0a46 0x1f646068277101a 0xcd460042e5912a 0x176c0cc87f10a2e) (w 0x1ff4290880109a2 0x9cc3d3800b0a46 0x1f646068277101a 0x142a005c2e5112a)) (q (w 0x175c623419982b6 0x9b40a58a3285cb 0x2cdc1bf831485d7 0xf045a043498676) (w 0x1cca1a8c65d06ae 0x208c00e80170042 0x8be163822e8a17 0x8640df86050556)))) (q (q (q (w 0x3543994775843a 0xcbc59e47d9818a 0x1fc62ec841f0842 0x1ff606180cf0e65) (w 0x15fa400c3191311 0x18c41578567042e 0x22562ed8262900b 0x100601e84010629)) (q (w 0xd524e7c5d30a21 0x2b3a59ec3750856 0x176c4b24acf8bb2 0x158c2e9851892cb) (w 0x2e6e01f81549683 0x2c460df82af1621 0x2ebe05d80bd0cf5 0x24325e2c44f1335))) (q (q (w 0x72486c45b07d6 0x2d8a5e3c3bb078a 0xa2c0df4b6391f6 0x18bc31581df17a3) (w 0x1f6e3ed824297a7 0x10721cdc5c50735 0x39220ec5d507d6 0xbc3374beb80ea)) (q (w 0xfdc1218247044e 0x13640e58b5a8cdf 0x2d6e30a861306ea 0xa9c12081cb0c31) (w 0x30361c583209803 0x30be09081251851 0x3a2623c6f70bf5 0x314e3b88c4d84ee))))))))) (q (q (q (q (q (q (q (q (w 0x314a62cc0750e8d 0xbac3c44c538172 0x3176290851d0ed2 0x26b2631c2bb04d1) (w 0x16f42f349ad8576 0x25322f3c2710ba2 0x249a4a6c2710ba2 0x176c5064c67888a)) (q (w 0x67416188ec941b 0x5ac0338261033e 0x1e4406280d50e3a 0x8b45db4c6984da) (w 0x31a4175859704da 0x6840e88bd085d7 0x47c0a4806f04a2 0xaac12841498f22))) (q (q (w 0xbac5138791023e 0x167405b4c6984da 0x5140df828f12c6 0x47c0a4871d18d2) (w 0x5ac12c8a270f22 0x9b4175822d04ce 0x31406a871c8293 0x99c0b5814918d3)) (q (w 0x526136822d05d6 0x8542ab82050e8d 0x48c52b8505040e 0x31740a48769024e) (w 0x25343cb85db0f1a 0xcfc275864e840b 0x1d1c1e9809d0b02 0x141c10a805b062e)))) (q (q (q (w 0x4840918a570316 0x31740a48769024e 0x7ec0f9894d0f2e 0x8b42cb825503fa) (w 0x289c10285db0f1a 0x8161e78580813b 0x2832175c17313ed 0xc5c02c44eb845a)) (q (w 0x7fc0c5850700b6 0x31406a871d04c2 0x27409381210246 0x1e5c275878d0a42) (w 0x13ae0a48769129a 0x274275817118d1 0x1e241938a1c813b 0x9bc04e44eb8a46))) (q (q (w 0xfb44b88020813b 0x13bc2768ac90606 0x11ec213464f8a82 0x17c42ca863d07ae) (w 0x155c2b2864f0f36 0x2af40bb85110f3e 0x1e4409284eb064e 0x1e2426885db024e)) (q (w 0x13ae290878d0a46 0x2e4c276844512fd 0xf5c1ec877d060e 0x158c3cf85f10b2a) (w 0x193e2688127024a 0x1c740df86070041 0x13b40a9814f0a86 0xf643be8307126e))))) (q (q (q (q (w 0x47c09285ef0b2a 0x171c04e81270f22 0x1444192851302ee 0x176c291878909a2) (w 0x25343cb85210f1a 0x1e7a4b8c1490ed2 0x104c2f8847b0cd6 0x25c42da83d70b2a)) (q (w 0x4943278511062e 0x1e3426885db024e 0x171c27587810a42 0x5243b485230f12) (w 0x193e116894d0f2e 0xf64335ca0507f1 0xc1c0df877d0c02 0x13bc276814f05ee))) (q (q (w 0x193c3cd82ad0a82 0x1e4408f84eb0f02 0x13442e3809d045a 0x14843c685230f12) (w 0x25343cb81490ed2 0x47e1ea80a0813b 0x48c0c5805b1171 0x5243b4809d0242)) (q (w 0x134455e409d84de 0x27604e87708293 0x2692275c27b0bd9 0x174c4dc464f829e) (w 0x1a1c030494d8ac6 0x158410a873712e3 0x141c18c818b14ae 0x1409185210a0a)))) (q (q (q (w 0x69c09381210012 0x12ec08d8746834f 0x18ca3a3c3b307a6 0x134455d497f8532) (w 0x28762e785e893ef 0x295e32885ab084d 0x2aee2f884830c79 0x184a5c9c44f1109)) (q (w 0xeac00e4c5d8a7a 0x31ae03380e498d3 0x30be04e8c2f0ed9 0x17aa636c5cd13a1) (w 0x8cc13145eb8ac6 0x31be22783fa84c7 0x2402638c6631179 0x11bc63849018532))) (q (q (w 0x31d6617879b18e7 0x1c240d386ed0641 0x21cc241839108fa 0x30bc0d68009082e) (w 0x1c5c38041a787b2 0x34004848308fa 0x150431941ad835a 0xe41c083150b7e)) (q (w 0xbdc1fc84450212 0xc5c19f403987e6 0x69c0d684130e8e 0x1e5c3c283d9185e) (w 0x61c10a8c58834f 0x48c01c81a700b6 0x16542f78c2f0f36 0x4841208299024e)))))) (q (q (q (q (q (w 0x31d41ec809d0eda 0x1dc2091c769024a 0x48e074812304e6 0x1db409081250489) (w 0x48c05c81a7813a 0x174413b85e48247 0x1e6c2db8771035b 0x9121c0c123185e)) (q (w 0x1db4090812518a6 0x197c1c04701813a 0x48e617879b0246 0xe0614c84750c5d) (w 0xe02384c0b91369 0x1e407343818b82 0x26d62d589d68e8f 0x1df4617879b0702))) (q (q (w 0x48409282410246 0x13221c0c09d0eda 0x198c3cd477d873e 0x1652629c381185e) (w 0x49c09283df0bee 0xb54070891e824f 0x3400484bb123f 0xdb422b4c598906)) (q (w 0x31d448f84b898eb 0x1e7c241812718b2 0x1a4434987130caa 0x69c12080c10d12) (w 0x4941c08c530f0a 0x4840068009000a 0x1db40918c2f0f36 0x162c4a94005813a)))) (q (q (q (w 0xbaa004cac30716 0x8cc4d1400d8bb6 0x49e1d984ba8247 0xbae2ce859f0ea5) (w 0x227a1c0c29914c9 0x1c41a0469389a2 0xfac63447138616 0x2854450841f11d6)) (q (w 0x14443898c2b0e3a 0x1e442ec84d1064e 0x148c3c480050f02 0x238a002c7010f2e) (w 0xf54263471387ca 0x1d4e13986088e3b 0x69e0d380b90ee2 0x1e323b8c0b90e8d))) (q (q (w 0x1c043cb8521000a 0x2a7a002c1a70ed2 0x1da412280b9183a 0x2743b68125034e) (w 0x1bf2002c0050242 0xbb437c409d85da 0x49617684ce8243 0x234a0d3c37d0801)) (q (w 0x19544a642ed8b76 0x133e06c87d88803 0x2b5a37cc65d13c5 0x147451a46fd8b92) (w 0x1da628e8a2a8e03 0x2e2a3b6c51d157d 0x174c51e47818b9a 0x1e261bc8c1e8f0b))))) (q (q (q (q (w 0x2cf23c6c6551865 0x9cc63547918a4e 0x1e6e28e8aa88f2f 0x2dca29cc4530a71) (w 0xd841a8479f8bba 0x1f662eb8ae286a3 0x145628a85a30a31 0x258228cc4531541)) (q (w 0x114c575489f86da 0xd0401e8b2e91a7 0x1484291884891c7 0x111c2268354923f) (w 0x2576266895c929b 0x11d406e840f11b5 0x14744ae49618b82 0x299609f8244947b))) (q (q (w 0x250a54fc00516f9 0x175c54a4aa18cae 0x2afe4268aca952b 0xace2a482b30c61) (w 0x1f543f68a4110dd 0x19c0b5819c9597 0x2b8e29187bc95af 0x2bae36587150919)) (q (w 0x2cf61aa844b07f1 0x2dce002867b153e 0x2636229898d07f1 0x143348689017d) (w 0x2e2e13c860896fb 0x3a260fc1c30285 0x2e0462f4c2f818a 0x19425c0c0d90b92)))) (q (q (q (w 0x14c44f54c338ae2 0x1df63be84c293d7 0x1312629c44f096d 0x185262cc3cb08da) (w 0x7745e84c69854a 0x444080810303fe 0x121c31e41dd8226 0x1bd419041ff8bee)) (q (w 0x121c24488c697a3 0x195c54a4c6b800a 0x12ec1b684b898eb 0x262e002898a86db) (w 0x1fca4fac00513e9 0x144a347f3800a 0x19a60028668928f 0x19b2008c0050021))) (q (q (w 0x1433d466d800a 0x19c600286708cf7 0x1b1233bc0050ced 0x1436346c5800a) (w 0x1b0600286c08d8f 0x1af233ac0050ce9 0x140d846bd800a 0x251600289448363)) (q (w 0x231a585c0051615 0x1454d48c7800a 0x2bc60028af09537 0x2a42369c0050da5) (w 0x141fa4a91800a 0x19be002866e87eb 0x2d6a3edc0050fb5 0x145d74b5b800a))))))) (q (q (q (q (q (q (w 0x19c0b5819e800b 0x30c067880e975f 0x31e628e87e498ef 0x1c3a63dc2730fd9) (w 0x84c4634c7d8d9a 0x15cc2c042138e06 0x76c0e7858098ff 0x320e334867e9903)) (q (w 0x311a642c4890c85 0x25162ca8945085e 0x1bfc623c4830c85 0x743a146ff8b2a) (w 0x321e4208021002e 0x32262a383c70af9 0xfb4645c5dd0841 0x323e2a08586991b))) (q (q (w 0x422648c1390489 0x264a0f0c1e103be 0x9bc51349938256 0x19b633688b4944f) (w 0x2df245ac1b11601 0x11f437d4b01814e 0x59c4b64c938902 0x1744130826512db)) (q (w 0x25b440b4c9584ea 0x9bc511496d84c2 0x23ec3284a2381aa 0x31462ed8c50992f) (w 0x21925b8c5d116e1 0x14bc222844f0c62 0x14bc2e28bf69933 0x176c4fc4bf78a66)))) (q (q (q (w 0x14cc2988c3c93f3 0x1bec3778320987b 0xf942ee85b49937 0x172411685330a6a) (w 0x327e2e98648993b 0x21925e8c67b17a1 0x2e6c2764ca197ae 0x14bc0db8b9b89de)) (q (w 0xf842ca4ca38a66 0x329e0298116994b 0x3be0778c2f05e1 0x210433283d50af9) (w 0x14cc29785310f02 0x24a42c98bf8985f 0x11ec24d88330826 0xa8c30a84450982))) (q (q (w 0x6dc11083d50fa2 0x2fe618b85f10376 0xf642da85c91045 0x32a6299853507ae) (w 0x11a462189b31045 0x45c2608097088a 0xc5c654841308f6 0x6ec0db822107aa)) (q (w 0x32ae19388329367 0x97412f8bf91366 0x1974434866310ca 0x88429783d50afa) (w 0x6ec61e8179036e 0x26ce29885330a26 0x29e2077c79501dd 0x99412188230b3e))))) (q (q (q (q (w 0x104c2c983d707b2 0xaec22284c108f6 0x1f4415182db0c2a 0x26cc193883301de) (w 0x14cc2898c3d02f2 0x198c43285f1040e 0xf542be865d10d2 0x6dc11085310a5e)) (q (w 0x1fa2077c3170376 0x3be07789b38bb6 0x14c429989b30a21 0x15602a895e9367) (w 0x26aa077c0ef1365 0x32a24d5c5310a6a 0x329a4d9c7d1045a 0x176416881790962))) (q (q (w 0x144428a89cf0bb6 0xd941b081bd0a62 0x29e60dd80ef0a66 0xbc202ac1bb00a9) (w 0x24a4057c03d015e 0xf4c03a83450226 0x1e5420884b100aa 0x884077836506c2)) (q (w 0x6f41688a79036e 0xcbc61c40558376 0x14c402a88330bb2 0x15653c85330376) (w 0x44a168c32714f1 0x24a407680af04be 0xf4c3ca8075068a 0x12c40dd81b70442)))) (q (q (q (w 0x176c2898c3d05a2 0xd941b0853100aa 0x15653c80ef0a66 0x148c0c481391365) (w 0xf644118bf7109a 0x30bc43089ab0826 0x174c289815b062e 0xbc2057c5310a66)) (q (w 0x3be07380cf0186 0x30f40bc80af1955 0x29e402a85d30a26 0x1edc10385330a62) (w 0x1560dd81b70442 0x2be116826f1701 0x13ba168c66d082d 0x6f40dd884d115e))) (q (q (w 0x27e20dec5330a5e 0x316a457c5330a62 0x242c21049b387ca 0x15445787e89217) (w 0x46c10f876080ab 0x29e6139826093f3 0x3092507ca0f0819 0xa8c6504b8184f2)) (q (w 0x2fe629785350532 0xd12617c0b901d5 0x219431680790af6 0x14d414c852f0546) (w 0x8fc1ff4c3985ee 0x18cc2228c3909ce 0x133428e852f0a6a 0xa6402a8857109a)))))) (q (q (q (q (q (w 0x2fe441182a310ca 0x2b7446e88689873 0x15442b8aab05aa 0x30f64038a8695bb) (w 0x198c42043db87b6 0xdd431883db15ba 0xff41ff858b088a 0x14bc27384e3047e)) (q (w 0x15442b84cd0a3a 0xa8c43282a10532 0x18c21edcbf91046 0x255256ec46f0cc6) (w 0x87c2be87610766 0x1fa262dc52f0a62 0x2192650c2bb14f2 0xb6c14c82a315ba))) (q (q (w 0x2b76103852f1942 0x210410389f905c1 0x6f256ecca115ba 0x1f420dec84d0b8e) (w 0x2b7656e8ca19702 0x329e0e481cd09c9 0x2132505c2991415 0xb6a654c51d17ee)) (q (w 0xa843634cab8546 0x19944204cad8536 0x9f432f85ec995f 0x32ce03a83429963) (w 0x300c65ac2770fd1 0x902601c7e90ba2 0x19b43e882a3026e 0xf84130826f154a)))) (q (q (q (w 0xaec3f485930b1e 0x201c13484190826 0x106602a88570a42 0x39c137809712bd) (w 0xa8c3e880d101d2 0x11ec2608445124e 0x1edc1ea86370832 0x25e0dd81b70442)) (q (w 0x1b44f78b3505dd 0x126c646406d8676 0x88401e89288833 0xca436e81bb036e) (w 0xca420c86dd12d2 0xf543f4879500da 0x21040dd81b70442 0x1d419f441995ba))) (q (q (w 0xd841988cb292bf 0xa94463496980aa 0x2bc3e84b35853a 0x16418b8096815f) (w 0x20cc4b480650112 0x15f433188650832 0x14bc298884107aa 0x2b740dd81b70442)) (q (w 0x251a04bcc0310c2 0x14944a9870107c2 0x22402c4419900e 0x156c360496980ca) (w 0x2944a386711456 0xc5c4b4831d0dba 0x139c09a813b0832 0x2fdc184884d099a))))) (q (q (q (q (w 0x6dc11088070a4a 0x14842418ab90376 0x2b7402a88570f6e 0xbdc04b8c0310c2) (w 0xe415a87d08833 0xc7405c894d000a 0x2624400890307f2 0xbdc20c882307b2)) (q (w 0x199c40385250a6a 0x6dc11083d30afa 0x12cc298852f0376 0x2b7402a88570c6e) (w 0x257a20cc0971806 0x6dc110855b87a6 0x20cc20c8add0376 0x21e415d81168833))) (q (q (w 0xc5c19889530112 0x20cc25884830832 0x6dc110836506c2 0x15456e86370376) (w 0x1b7204bc0970966 0x30c067806d0652 0xf4c3ca87e91252 0x6ec0db8add0442)) (q (w 0xc5c659406d812e 0xd8609c884c812f 0x9aa1b2c137031d 0x328c1b044198576) (w 0x9ac137859f0fa2 0x1821b0c7b704c2 0x30a43e848019906 0x984135826f0446)))) (q (q (q (w 0x1fa42eb82cd06c2 0xf4c2be865510ca 0x1b4434852f0a62 0x6ec0db8add0442) (w 0xd8635486c080db 0x1aa62f9844b0c21 0x257e12180b91251 0x19b24b4c29916b9)) (q (w 0x6540be4add8176 0x15c2114195809e 0x14bc0c884ee96bb 0x17145fbc06d0a66) (w 0x213451e80ae9807 0x65419e82f7060e 0x6dc11083d302f6 0x6ec0be80570026))) (q (q (w 0x15442b87b700da 0x1c0418b8a36815f 0x1b40dd819502b6 0x300c426805510ae) (w 0x1b1c39b4c83815e 0x329c0f88561196f 0x46c17182e10502 0x133410385250ec2)) (q (w 0x21043808a2b0726 0x300c4268ca91906 0x56c02a8857015e 0x320e057821f00da) (w 0x27d4543829d05bd 0x72c21583750c76 0x139c27184bd0976 0xd041a182f70766)))))))) (q (q (q (q (q (q (q (w 0x65410388070236 0xc5c2ac84cd0376 0x28ac10f87610e02 0x2134036815b1952) (w 0x15442b8c831806 0x28dc42042df815e 0x2134380831705be 0x6540ad80af1806)) (q (w 0x15442b81bb00da 0x163c0c98baa815f 0xc5c02b850702fa 0xf3c621834305ee) (w 0x6ec036819502b6 0x2bc411805510ae 0x6460c884f085bf 0xb6a5d5c4450211))) (q (q (w 0x21940bf82a3119a 0x165c2cf85bf00ae 0x64c5fb87d1146e 0x14743db884d037a) (w 0x65410382df0a42 0x15442b81bb00da 0xc6c4a7417f9082 0x16242f98a9f0a0e)) (q (w 0x186401680bb06e6 0xa8c4e28bc50c2a 0x1b40ad88070a4a 0x113c26a805510ae) (w 0xb7e0bf80af1046 0x171c3db894109dd 0x81c299852f037a 0xc6e26a806d02b6)))) (q (q (q (w 0x21942df8bf71945 0xb7e18d87d105be 0xbdc43282a31789 0x2fdc0c887d10b7e) (w 0xb7c29087b7037a 0x215c036852f09aa 0x5fc057882300aa 0x8fc48188328323)) (q (w 0x2bc41184e707b6 0x644426851d099a 0x316a0dec05510ae 0x2bc411857b1932) (w 0x6f417b833f02fe 0xc5c0dd81950532 0x15442b884d0e02 0x6442ce806d02b6))) (q (q (w 0x6f64fc82e2815f 0x2be0bf8207015e 0x30e40bf82070379 0x25ac3db8191015e) (w 0x1474036815b040e 0x15442b8191109a 0x22e20bfcca1015f 0x154036819504de)) (q (w 0x1f440bf817b0376 0x1b402a81bb015e 0x1540ca80ec815f 0x5fe03681930376) (w 0x9dc0be8b7b0441 0x6ec0bf817b036e 0x2bc430805500da 0x1b62f8861280ab))))) (q (q (q (q (w 0x14bc29880550afd 0x2ba0bdc65f015f 0x312c3f4417f8cb2 0x64462988228323) (w 0x5ec2c083b310ca 0x120c297853100aa 0x21a42de8a1d1066 0x17442f4419182fe)) (q (w 0x113c49341958fd2 0x6542dd8823036f 0x21a40bd88650546 0x32d40c887d102fe) (w 0x27d2057c0af195e 0x4e4120417b8892 0x646098824682ff 0xfe20cac483096d))) (q (q (w 0x34c5b041bb87b2 0xb7e15d8260837b 0x18f218dc2250481 0x26121edc4850ab2) (w 0x19d4392457b88d2 0x22e6280818a900f 0x233609a820f031d 0x250609d82fb09cd)) (q (w 0x27e60b0831d0e01 0x27da50ec6bf0b29 0x10ac30849f78bb2 0xa643184b618be6) (w 0x2fde136825896f7 0x26aa601c2f71205 0x26ae24188690bae 0x1b1261cc2bb05b9)))) (q (q (q (w 0x26ea629c2bf057a 0xf644c6476d8eda 0x320e2ed826a98b7 0xd5264cc9290ec1) (w 0x1aec0b14ca18726 0x14bc298820482c7 0x1d82102c84100aa 0xecc1e984bb0236)) (q (w 0x14c42c08841840a 0x328a654c0550a5e 0x26ac6544ca38b7e 0x1412654c7e9040a) (w 0x1b72657c1ed03e2 0x1d84027806b14b2 0x81408d80d101ca 0x32e647c8864996b))) (q (q (w 0x99c15d8cb505b9 0x1774116826f04b2 0x2b9a65dcca91066 0x32f612081890446) (w 0x1b7405c806f01d5 0x88c11a816b0486 0x32fe139826504c2 0x14c42bf8ca30ccd)) (q (w 0x12cc05780550a5e 0x1f4409c884d040a 0x2a8a333c7b71976 0x2bc456184bb06da) (w 0x32f42c682d7042a 0x21a455c86670482 0x32a441985dd0a4a 0x32ec3e882050576)))))) (q (q (q (q (q (w 0x14c429a8a690f6e 0xaec65488330bba 0x32a441985dd197e 0x149615d8cbb0fa2) (w 0x199e298853514d1 0x21a643489a912bd 0x32a441985dd0cce 0x81416e811b0ec2)) (q (w 0x199e65d87d10a4a 0x1d8433382cd10d1 0x1f4410282dd0236 0x24a2292c5251976) (w 0x14943f4466781a6 0x113c0688cb88a4b 0x208c1338cb50972 0x177464e822d04de))) (q (q (w 0x46c64c4761840a 0x1d843f44869840a 0x1d8665488330fa2 0x14d42ce83d714e9) (w 0x2c1c3f447d18a5e 0x33c06186dd0fa2 0x257e41187d18172 0x13343cd8aab1879)) (q (w 0x228442688570272 0x111c319859d0b7e 0x21a425c836d088a 0x32a4419852f0a6a) (w 0xa8c43282a10532 0x8142928bf91046 0x257c05788610ec2 0x219414c8ca91066)))) (q (q (q (w 0x1d842928bf90546 0x1f4441945358f6e 0xa8c43282991952 0x272a3e8cbf91046) (w 0x21961f68823846a 0x1d8429287d10e8d 0x1c407745258a6a 0x3234458841f0dba)) (q (w 0x11ec65488330f2a 0x46c5f445258a4a 0x149629287e88a6b 0x20cc42089ab0fd1) (w 0x148442b8581177e 0x14cc29785310f6e 0x2bc430852500aa 0x30c3044205840a))) (q (q (w 0x6840a686dd0a5f 0x215c28e884d00f2 0x15413988af175e 0x81405788610a4a) (w 0x1340c640558fd2 0x2c02057c321008e 0xf6443984130096 0x29c4dd42058016)) (q (w 0x1a4437780bf015e 0x149600583550df6 0x14c6012813b031d 0x31d2299c2c3052d) (w 0x326c20b46918942 0x1d86017818e8dbb 0x29423cac391082d 0xc7420b47b78cae))))) (q (q (q (q (w 0xbfc2158b0c8fa3 0x26ea3f4c6e906aa 0x58418e818d0086 0x1b9c6298c849067) (w 0x210617382ff129e 0x8ac143828305b5 0x6bc3618594909b 0xe4c2b048578a5a)) (q (w 0x1e6c0c18a2b0e02 0x2a9c3978737151e 0x1ba417f8b3c8e03 0x62409a89f490c3) (w 0xe4c59f48699456 0x1db2457c4890826 0x1c3c22a476d863a 0x22419846cd8d9a))) (q (q (w 0x257e19f80a10752 0x26ae2b185d31285 0x104a4ddc34f08a9 0xb342004a69981a) (w 0x2bfe2258afe94eb 0x184a44fc89f0979 0xbe41fc4b3d8a76 0x19ec4a6835517d3)) (q (w 0xa1e143822a97f3 0x62c0c781e702c9 0x31d615d8a3a987b 0x115264cc04d0315) (w 0x694115470b8e16 0x17bc31e4c9d8286 0x1e343f74ca38c66 0x17d462e4ca98fc6)))) (q (q (q (w 0x1b24463872518bb 0x17d43094cb58896 0x6340d181649973 0x32ee61e8c1f0286) (w 0x1c2a65fc2e7153d 0x3172385c6c9196a 0x140431f4c5d853a 0x307c0c64cc18bf2)) (q (w 0xdc454f4cc38316 0x331e0148a9e998b 0x2172664c50112d5 0x332e13385db0bae) (w 0x3336293852d137d 0x1f543e486910fad 0xe4c4634ccf8f7e 0x33461748b3f156e))) (q (q (w 0x8aa669c319118d 0x316c1aa4cd58cee 0x335e24384890be2 0x3366150813d048d) (w 0x1904321842f1941 0x336e33b8ca198a6 0x2cfc13481f119a1 0xc843798b1499a3)) (q (w 0x19b40568595099a 0x2c32081ff057e 0x10bc1a784130096 0x2c5617d887307b2) (w 0x1b3259ec2a51679 0x31143a04cdd8016 0x8b413285db1402 0x4d40c44cdf84de))))))) (q (q (q (q (q (q (w 0x1ae46508af102ca 0x31c43f64ca19572 0x9bc5164ce199be 0x33843f0883d19c7) (w 0x321415d866d014a 0x2c66e83930632 0x104c0258371088a 0x338617d887307b2)) (q (w 0x1bbc0568a9d0641 0xe4c1aa86fb0cf6 0x1bbe0258b3f0be2 0x33843e48c710fa9) (w 0x11140058b150dde 0x21cc20983fb06e2 0x1bbe1ec83fd05f6 0x19dc33d87011099))) (q (q (w 0x1c062668595015a 0x68c0f682a905b5 0x8540c481650352 0x1a1c26d8c3d00c2) (w 0x1bd42ca86d10d76 0x2f4419080ad0dda 0x1b46025800b0e02 0x10bc22583710826)) (q (w 0xbec43983d9069e 0x1e6c0c18a2a8ddb 0x211a380ca890ac2 0x3372426c7e11482) (w 0xf641fe83fb06e2 0x2a761e7833a9513 0x2c563f7826f1859 0x2c5432b85fd122d)))) (q (q (q (w 0x33762508bd8962b 0xfec2228c7110de 0xab2670c3d90dde 0x174c32a8ad31692) (w 0x211c422883d0bfa 0x2a2418c8ce10f0e 0x1bbc37684450826 0x1541ec83fb07fa)) (q (w 0x1f2418b8a9c9513 0xff420982f71512 0x7c45154a8987b2 0x2bc416d82c102be) (w 0x2b42ca85f50c1e 0xd5437b86db0cf6 0x1b6e02584cd0632 0x104c18b82f71539))) (q (q (w 0xf1c19d4ad387b2 0x14442d7899f190e 0x20f41c485d30ac6 0x2b4c42386db1936) (w 0x2c37786ed1512 0xfec1b882f7088a 0x21cc209804b062e 0x1b6e1ec83fd05f6)) (q (w 0x1654056801110ad 0xbec36d852d0a56 0x104c02583fd0016 0x165236dc87307b2) (w 0x10bc0ff832109fa 0x1c3422a86ed869e 0x2b436f86e30dd6 0xdc40058a9f05fe))))) (q (q (q (q (w 0x21cc1ec84130096 0x1c362fe8b688ddf 0xa401788b91935 0x112c59f8393129e) (w 0x34413788f890af 0x5943768cd29173 0x1af435986c10d7e 0x2ae41078af10de6)) (q (w 0xbc0c7818b03ce 0x2c37780030052 0xf64209804b06e2 0xdc4005885710e6) (w 0x21cc1ec84130096 0x2b2c58a8cce8ddb 0x2442377cccf109a 0x19e4070485784de))) (q (q (w 0x1bbe37686ee91f3 0x68c0f681430311 0x183c57882db0582 0x49435785950bea) (w 0x1b7c37486e70daa 0x2a7c17f8319015a 0x1b560258371129e 0x112c463829d0e15)) (q (w 0x244614e8cb88e17 0x1c7e38f8c5d0d79 0x1c2c18c8c3d0d66 0x63c0c581e7041e) (w 0x2a261b88029005e 0x112c02583d90daa 0xff400586ed0dde 0x21cc1ec841307f6)))) (q (q (q (w 0x1abc65d46d58db6 0xbfc36f86e90d62 0x94c13787e68ddb 0x218c30980d10532) (w 0x2adc433865d0e1a 0x171c29383fb088a 0xf6429585950446 0x20fc3e7884b0a5a)) (q (w 0x336a36ac6db0daa 0xb5c64246db8cf6 0x231c1c583930976 0x231a377cab90412) (w 0x1b02569c31902be 0x321415f8887910e 0x6345698c9b0726 0x12c55c88cd0dde))) (q (q (w 0x111c43983d90826 0x1bbe10786ee962b 0x1a1c6538c4900c1 0xc64434894d15a6) (w 0x21a6223800b099a 0x18434386851941 0x12ec642811b057e 0x21a464d838b0726)) (q (w 0x104c0258ab90dde 0x2c54223887307b2 0x21a617d83710016 0x1bdc64d87350e01) (w 0x22e43f747018412 0x1cd432a88da8e6b 0x2b2c46dc7350bfa 0x17ec1428288962b)))))) (q (q (q (q (q (w 0x2c37b86d1050b 0x113c2228b148513 0x156c3a645fb90d2 0x1f322adc317042a) (w 0x1efc144887114ea 0x17ec2ad87d70faa 0xdc417b82fb10d2 0x111c43983d90826)) (q (w 0xc0704289889e 0x2c4a6894f0d3a 0x1ba22adc44706e2 0x17ee17f86ed12e2) (w 0x46c2fd80290ec1 0x156c438838b0976 0xdc4223804b0dde 0x2c43983d90826))) (q (q (w 0x32a452087348bf7 0x13b234ec44f1596 0x21c43e684d11116 0x156c3ea87cb0b7e) (w 0xbdc14485fb0d3a 0x21cc1ec84130096 0x22e43f34289889e 0xa242fdc7cf10c6)) (q (w 0xfec1fe86d5089e 0xe4c651428987b2 0x1b4602a8a288d3b 0x99236ac1770a2d) (w 0x1ba62d085ef15b2 0x1bb6012802b031d 0x2bc2377c26f0fd9 0x29c376876191f2)))) (q (q (q (w 0x2ae4434c66d0096 0xa24053800b156e 0x21cc1ec84130096 0x1f8432b89169117) (w 0x8b442b48f98bfa 0x23e639a88f9122f 0x245e3f6891710dd 0x13fc43389410e15)) (q (w 0x8b466588570632 0x215e229815b04de 0x215c3f78cdd0fc1 0x83c0ad88f9122e) (w 0xac376818b0412 0x11140058205004a 0x165242bc3d90826 0x215a47cc52d0a56))) (q (q (w 0x245a4b8c2891116 0x8e44b8491791b6 0x104c025866c92e3 0xb45804a298016) (w 0x12c005897107f2 0xa2443983d90826 0x82c36049718472 0x4cc15082468417)) (q (w 0x63c16989a895b3 0xa40178245048e 0x2b7605e8adc962b 0x2c5436d4c498016) (w 0x1b6e1fe8ad906e2 0x29c025800b10d1 0x25c414487cf1572 0x21a643983d90826))))) (q (q (q (q (w 0x1b324b8c1c7031d 0x190432185f70726 0x317637382fe962b 0x14fa58acb1518a6) (w 0x4e43bb8247039a 0x3286005866c990b 0xf645144cbb8096 0xe043d44a2990e6)) (q (w 0x28a21c0c3f90ef6 0x4e417d8245044e 0x104a665c3d907fa 0xfec1fe8371162a) (w 0x334258acab707b2 0x90c58a844b053e 0x4e40998a29044e 0xdc4209800b026e))) (q (q (w 0x28a61ec83fb07fa 0x1b6e12282270db5 0x12c0058ab71452 0xf641fd88730826) (w 0x2c0258adc9453 0xf642098a29162b 0x30f2434c86910e6 0x2c5804a298d6a)) (q (w 0x253a669c04b19a3 0xa043204cdb90e2 0x2adc64d45f98bf2 0x2102670c44d088e) (w 0x4cc66d8ce10726 0x104c025800b026e 0x113422383fd10e6 0x2adc1ec83fb1996)))) (q (q (q (w 0x2adc00583fb0db6 0x21cc1ec84130096 0x104c025800b15ba 0x21a4445887307b2) (w 0x210626889ce8db7 0x1a4442948698ac6 0x19b2445c7e31076 0x2b76025800b026e)) (q (w 0x32ec0148761031d 0x12c56e8245044a 0xf6420983fd0ec3 0x150427a4add90e6) (w 0x132c17b888b0b7e 0x10be1ec842f0b2a 0xbdc2178a9d1089 0xa8c09c8131062e))) (q (q (w 0x1c3c37282fe885f 0xbfa22ac37108aa 0x1152665c6c10dc6 0x90c09c82a3085e) (w 0x2b740018227048a 0xf6420983fb07fa 0x29dc1518862885f 0x212c32e870d08ab)) (q (w 0x149c41f88670eee 0xa241fd8445085e 0x9aa217c6db07b2 0x112c37d4add8bae) (w 0x8441054cdb88a6 0x8462a084f08417 0x82c0f388010315 0x82e00586710d82)))))))))) (q (q (q (q (w 0x26ea18dc29f0635 0x8ec1714801868e 0x251c10581889377 0x2c54217420b8016) (w 0x338643983d90826 0x12c672c0a71941 0x339e43983d90826 0x85442b89290e99)) (q (w 0x339c01686ed07f2 0xf6421780b90db6 0x33141fe442f99c2 0x18e4431485787f6) (w 0x1bfa662c8671096 0x1b9414d82d5024a 0xbfc12184bb0dbe 0x89c438838b0726))) (q (q (w 0x12c3b0855b0006 0x111c43983d90826 0x111466283f7089a 0x2a7c66383648dcb) (w 0x1bfe58a841286cb 0x3316439876187b2 0xf643728cc787fa 0x2a7c1b584b68dcb)) (q (w 0xfec1fc80a7017a 0x104c025800b0dca 0x1b6c217887307b2 0xe2c1b588608dcb) (w 0x29ec25b80bd000a 0x1b9422783fb07f2 0xf6443984130096 0x1f52372c42f0016)))) (q (q (q (w 0x21863eb87cb0c72 0xac0c5815b122e 0x111436d8205004a 0x1b94144842f089e) (w 0xfe401682048db7 0xa2436d891787b2 0x1cbc64246db8dca 0x113c17d82270cf6)) (q (w 0xfec1fe8245089a 0x12c66281390016 0xf64217841310e6 0x1ac40b246e58db6) (w 0x79c0258a8f0e4a 0x2504545818b099a 0x814012802b0a62 0xa2436d842f089a))) (w 0xf6420988730dca 0x8163728289122e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,4685909891720273322016),(5,67),(6,1071983720276615343),(7,1139536614907412668),(8,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(26,13221953669),(28,76473782349974640693780562),(42,235),(54,69827377856572),(71,122058542801031),(72,122059683774639),(75,13959831623),(76,810740302977540228),(78,222108194734179),(87,98531291680769657035685929),(89,1121523314164293729),(102,9002970490152766840979),(111,118211795656837),(119,109412279713926),(123,120408469831827),(131,923346238124015764),(143,1013406682913554568),(144,218259904036963),(145,1126004373065261239),(146,213861857525859),(147,114905475432480),(160,10773348923201055662084),(161,10773348927599370608644),(164,140203236565207),(170,810742502202318980),(171,1026915284316102788),(172,1026919682362613892),(177,1841997539046645766),(178,1324114368627269638),(188,819750800968704134),(189,21104030009139818081447655068085469228),(190,1035923583082487942),(191,454896551270432809),(200,90713736257556),(202,572010485164728400),(204,752161617823416390),(211,125359158239381),(214,140754200461495),(216,1806001728584532012),(219,572025878663045180),(221,50583374045252),(222,136903493566660),(226,68725651152941),(234,140753461969069),(238,8634076146570498359444),(240,130306893258900),(241,9334899274795613192337),(255,69826371084375),(258,37481164988545386259587113),(261,17614380569782094230370428678681182212),(264,139103590449316),(265,2150158271677774314969489413120046),(277,1819486138784964626),(279,1148555356550946997),(283,990895282047819909),(296,846777897163456660),(300,1107989974287311029),(304,104465954168998),(305,9076653871010986516646),(308,69827377741886),(322,14905536733288342437936),(323,1819488887564034066),(324,299612925046751752641841537044),(329,9076897086833086128283),(330,139654688350334),(341,1053946228801650850),(342,9335106447525834768546),(343,1139539361270186146),(344,68725651431484),(345,1153060607593193645),(354,77077655117091787232321672),(360,26297162157934531923984388),(367,101167352037439),(370,140200014921894),(373,9039940542241825022120),(374,1121517267924459668),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,124804368744580),(382,1459212463857246212),(383,1459221259950268420),(393,1031448573777313925),(394,1026937276964839556),(397,68723436593188),(399,1468220762757849127),(400,1468229558850871302),(408,1035945575865442438),(412,16711983287),(420,1067478470241157318),(422,968378385771675814),(424,1148556458747240655),(426,15053020595190753755202),(428,923326993851793540),(430,932334193106534532),(432,1319612968828518444),(433,986377388634980484),(434,17281992374352013891766975547645771782),(435,119860593524899),(438,53332622811168),(448,5192923287630503966083896024932393),(458,38387453479846891496267846),(460,968383332164452484),(461,125908847091925),(465,1153045214564835518),(466,135254830145749),(475,436895898266763281),(493,572024229798355023),(497,1751951388109856789),(504,981902380739747986),(506,37480722140567033904218156),(512,140204712976574),(515,120960574849172),(519,1130537661654278292),(524,1107986125593821247),(525,12950091770787864870978),(526,140202431144134),(527,14899929286),(530,17114521735),(535,36573843398507111234838569),(536,52232909922324),(539,74357940935342691024781490),(541,311992929939422362203222278210),(554,16912310325),(583,114358941237381),(615,99515802632276),(617,15436906723),(620,37782953708079925550268453),(622,4021863141561068118101),(629,17181909173),(632,129757741613220),(635,131401304367238),(645,981901280825409620),(646,1135011022027194523),(647,131404995559591),(650,130857387475110),(652,563007134804648013),(658,9683608124917716708978354171954023709796573814788),(663,12349415571),(665,9224218816401341038746),(666,53330475032593),(668,68726255427661),(670,1639370194458083372),(671,1639378441399271468),(682,1135037413527748780),(685,2150183035314816743894709835063302),(687,1648378493358686254),(688,1648386740299874350),(697,1144045712428351662),(701,123709488275664),(752,113260906021007),(755,136904298651829),(757,140204444541154),(758,17181909176),(764,69825297096763),(765,8322375732),(770,1148555905367113890),(772,12349415572),(792,1153060608667254972),(794,633902378470230612824957575330),(796,140204712960220),(802,32988100558865),(806,1153061708313116862),(807,1139536614974202029),(819,1745041),(820,1751936540138848260),(821,626473226745202394264494555204),(822,297250220998180868),(823,230282539526695494737429979142),(824,1787965337157812228),(825,1121526064957112516),(826,1751958533056086060),(827,1823994134176776196),(828,3318039),(829,1842008532686258180),(830,945855437886095507),(833,3252489),(834,3318025),(835,3350793),(837,3252501),(839,3318037),(840,140204712927415),(841,1040457422433869993),(843,1148555359906676919),(845,139104663568468),(846,5132053815797784654234914101256263),(848,3318049),(849,3350817),(851,3219749),(852,68726725238869),(853,3285285),(855,3350821),(858,3252519),(859,3285287),(861,3350823),(862,1769972931565568044),(863,1787960941393371154),(864,1783483730447679532),(865,1801471740275482642),(866,1819512527466643500),(867,1842030525603495980),(868,14352044320389790793794),(869,14499618272979467206722),(870,307041169819187842248950251586),(872,76473819184913246393303202),(873,37480611392548597437677612),(874,9076838540037124972679),(878,17614339972785212019921104479910543366),(880,3219781),(881,3252549),(882,36573843389496063554920489),(883,3318085),(884,9261094287950891442270),(885,3187015),(886,468400752277233669),(887,138550881722492),(888,3285319),(889,3318087),(891,14942340130748496445506),(892,140202833838287),(893,14610298737421724516418),(894,990910129817288885),(895,28412966877263662927765525),(896,94295721614519905073462063883724923224359065864183814),(897,32039854998555396720312336),(898,3318097),(900,120960573808661),(901,170158797759892054830374718422154322755628),(902,1153061709319807196),(904,3318109),(905,1139531666433941652),(907,224851671531526),(909,3318111),(910,140752589668497),(911,118781573940592284986097708),(912,80273342496875),(913,756685010740740136),(915,1026900988382969956),(917,3285357),(920,274854729019115366590001463342),(921,954843394345042004),(922,139654956753022),(924,1134987379439861884),(925,1143994578694602878),(926,963850593599782998),(927,100065357119620),(928,1035908187637710950),(929,1008886589873487968),(930,810728206269186100),(931,1384596),(932,8634116662475946909868),(936,17114521813),(937,12282306708),(944,3468379745757778075669),(948,544996034964398118),(950,4464575992130507022343),(952,1384469),(954,9408893419422357930129),(955,3984965149811403989012),(957,3984965149812410720297),(958,140752589652175),(960,1121527164602957921),(962,1148544913740587177),(964,1153060607123661005),(966,140204712960181),(968,15053034108739421585474),(970,427889798859579414),(971,100616656552071),(973,544994935452770340),(975,968382783885336742),(980,3837377668281373466665),(987,9408979023552627589310),(993,15503990919),(1000,463918595878076423),(1004,77078356106898277798420642),(1005,2150098844208105591415719610859524),(1012,8275485591804860788177345702281220),(1016,1040453574143000708),(1017,2150098844208105591415721020260358),(1019,125908377272456),(1021,604183654732200676539210301577),(1022,116558232862804),(1023,1117012568181407864),(1024,1567320846489067599),(1025,15369773189),(1026,633901773380122498155723169954),(1027,1643872141999194156),(1028,1040455772025577638),(1029,1040455772025577641),(1031,1116972980930379896),(1033,1153052361860325581),(1035,77077654905422054654574754),(1041,115461003051155),(1049,31435871731119442756968455),(1056,1148548762367205574),(1062,123157450047584),(1067,247613700556306142509884555268),(1072,8117378109642684268596),(1074,118209782120595),(1076,140203236565190),(1080,463924093772251215),(1081,51682885672982),(1082,95118830026900),(1083,468430992672694351),(1084,69825297276990),(1085,130857387319462),(1086,1053966021554659518),(1087,51682885394454),(1088,1148557009912430812),(1089,9445881522748330311893),(1090,50583374045204),(1091,32040297616812779986280454),(1092,15101255887),(1093,1139536058506838112),(1094,1067469668241670228),(1095,9445872512251077689564),(1096,495453140528439366),(1097,120960709206197),(1098,8523251547150365376678),(1099,140754200477909),(1100,140200082071718),(1101,140200082071730),(1102,1139544861513105604),(1103,31435797989182994966487072),(1104,15503909074),(1105,135255031472338),(1106,69826371108947),(1107,6936804533563641110676),(1108,139102516822221),(1109,9445881522748867313852),(1110,120960574963893),(1111,572025877991931983),(1112,14899929223),(1113,8412724170455587283040),(1114,4649056922773817245740),(1115,9113790554088039424148),(1116,16980041909),(1117,120960574922900),(1118,17181712604),(1119,136905640345652),(1120,1116974629257904180),(1121,1153060608197492924),(1122,1143996227424780340),(1123,262470492037476332793191841836),(1124,9408915966558156980386),(1125,9076626847213796270215),(1126,468429889603969032),(1127,135256373649606),(1128,136903627571335),(1129,68725181653069),(1130,1148522370933645490),(1131,855785096552456327),(1132,959359089606967336),(1133,139102986346622),(1134,17114521810),(1135,9999908916),(1136,1108020210857074854),(1137,1026937276561793160),(1138,16980582583),(1139,12415565864),(1140,12416622632),(1141,13758939272),(1142,1053947328648847525),(1143,12416016424),(1144,1153060607593390268),(1145,140754468577468),(1146,135254360342663),(1147,69822808715649119333662852),(1148,7181320242),(1149,9408893424920318804130),(1150,135254360244403),(1151,101166412488840),(1152,1153060607592603709),(1153,47834460618772),(1154,1053968221987332231),(1155,15101255878),(1156,69825498669118),(1157,9076798001592225161382),(1158,1139534415481462938),(1159,828757450534731912),(1160,8389492795),(1161,46733808001044),(1162,140754602959056),(1163,3468402264857574277141),(1164,1144045712428294318),(1165,17114767575),(1166,9445786931761113522373),(1167,1035953266741813289),(1168,14429913251),(1169,454896551270359060),(1170,14295867540),(1171,69827377725500),(1172,1212561),(1173,16711622708),(1174,136903426252884),(1175,136905708437687),(1176,12349415557),(1177,1157562007659987028),(1178,9371954918370892693659),(1179,125909249728676),(1180,74357940935341591244529842),(1181,13758922888),(1182,14295867528),(1183,68725651243059),(1184,3837377684775725506565),(1185,9445881522749001547998),(1186,772470550095933517331647990608296416822087462681416089604),(1187,2150190453584585897409895756611588),(1188,436900846270783557),(1189,9002970490152766119957),(1190,123314344747336099095494722),(1191,262473514794756239832709087236),(1192,554002134774620196),(1193,572010484829143110),(1194,53332488618001),(1195,16980336855),(1196,9335151505515361181892),(1197,9002839869819446263869),(1198,3837386693623106936873),(1199,69521130771161211678630024),(1200,140754468642997),(1201,609140252437308577074994495636),(1202,75566866777478066511241399),(1203,73753182891143736221933650),(1204,1098979476296319037),(1205,3837377660034230853670),(1206,631420149206582906963197501602),(1207,69827377856604),(1208,4021858607171692167176),(1209,9445804942310728138925),(1210,77380550686334786272362700),(1211,833265998501306502),(1212,68723033899040),(1213,16510574807),(1214,114905475416096),(1215,9335178535360133824573),(1216,68727664771125),(1217,69827377725493),(1218,123709823836368),(1219,14899724475),(1220,572010484829167686),(1221,38387896255756103330676780),(1222,563017029335531597),(1223,1153061708178972848),(1224,81919790981188),(1225,8634116660276118233255),(1226,105011884277870),(1227,67623992074260),(1228,4612172464368527114300),(1229,563000536661000252),(1230,141303955308668),(1231,140202498285778),(1232,9002839869819446468756),(1233,1126004373065261234),(1234,1139536614974136484),(1235,108307600261140),(1236,69825297104947),(1237,1153061709319823582),(1238,136901480038463),(1239,1148553160883396798),(1240,122602056810528),(1241,1139534415213011140),(1242,16980598997),(1243,9224227824150620070042),(1244,9445881522749001547966),(1245,238718821018632213),(1246,572010485164728352),(1247,68727664902197),(1248,1157562009875103927),(1249,936845491127328910),(1250,563000534983155732),(1251,936843839980814476),(1252,9371909852130196578344),(1253,115460667506835),(1254,14295687315),(1255,1148548762367180998),(1256,136905708183736),(1257,13960249477),(1258,563017030140862524),(1259,16980287698),(1260,16980582615),(1261,139104933019879),(1262,12751888526),(1263,486445941139071012),(1264,1507473),(1265,1153061707440685263),(1266,1153061707843215536),(1267,936845491261546632),(1268,990895283725566097),(1269,9408915964908889538722),(1270,135254360244371),(1271,118210789040275),(1272,9076694401758298259591),(1273,990895283725705364),(1274,314470321470415540720478142508),(1275,130857387729111),(1276,4464575992130506661895),(1277,140754468741325),(1278,17181712591),(1279,140752589553869),(1280,1507461),(1281,9076838540034976899143),(1282,9335178535360133562461),(1283,136904701681848),(1284,16711950520),(1285,101167217803325),(1286,1040432681274720431),(1287,4949452701291341344343972727504932),(1288,1108012517093662791),(1289,1153060609606852796),(1290,1108012517093875847),(1291,117112082825397),(1292,1148548762367180966),(1293,140202833797318),(1294,119990389043703778071969810),(1295,9076838516946374115463),(1296,122058542801041),(1297,1031424932129947781),(1298,5192928284428055190603983178080418),(1299,135252212621487),(1300,119989724978908981572468742),(1301,495453140528439334),(1302,1040435979876753589),(1303,127007552766087),(1304,122058140213423),(1305,8449437548707872800916),(1306,468430992873930790),(1307,15101116552),(1308,134155788370125),(1309,69827377872958),(1310,4464575992129231691817),(1311,77380661402821425928437922),(1312,17114259637),(1313,9261364533069014925476),(1314,77380587570812985120686244),(1315,633902378211967181993612247202),(1316,121502545199136),(1317,9003002017000365129797),(1318,743151119899574340),(1319,382843355748802580),(1320,9445881522749001416894),(1321,752191854459879465),(1322,138005219827910),(1323,77078097870495646521802942),(1324,14429888659),(1325,81919321194564),(1326,53332421550148),(1327,572010485097603104),(1328,140204712845502),(1329,9445881522747390746814),(1330,454892702778163205),(1331,4501496501875354673202),(1332,98531217857769513719308294),(1333,139102516822197),(1334,77380587633871627382005948),(1335,1117010918779699320),(1336,1144034165945630846),(1337,11812348037),(1338,140204712976567),(1339,16912310332),(1340,104465886945446),(1341,8389484636),(1342,14430101702),(1343,8389361723),(1344,69827176046639),(1345,68725986992195),(1346,69825296998447),(1347,37480722203628425615786028),(1348,93545788397299983219852136390490767920206056723103749),(1350,127008492937429),(1352,3099395315889445421062),(1353,1148557009711120606),(1354,1153061709319749815),(1355,58830852235300),(1356,1148557008100319422),(1357,32038858743756181790359570),(1358,15101116612),(1359,30225949706249592599789572),(1360,9408979023553500029150),(1361,1824002384541089808),(1362,468430992672219143),(1363,468430992873758767),(1364,486445941273698340),(1365,3837386691975785865248),(1366,1153061709319692471),(1367,1135029716073300092),(1368,1153061707843240112),(1369,486445941273698372),(1370,468429892825489444),(1371,8523702366),(1372,8523595835),(1373,572025879535558743),(1374,140203236540631),(1375,1026940575633997924),(1376,108864805675144),(1377,572024229395554336),(1378,69827377455136),(1379,122609976393854),(1380,108312969494662),(1381,138546921832500),(1382,1148555359436914878),(1383,15503909077),(1384,1148557009576755388),(1385,144296839210555928168030771995941166981159),(1386,9003002017000365523125),(1387,828762948092854407),(1388,29140078370836),(1389,14430027871),(1390,1148522370866495654),(1391,69826370846779),(1392,9445881522749001441487),(1393,9371702663459204046949),(1394,127008023109777),(1395,1107989974220161063),(1396,70730204196258027511496836),(1397,311992929976338370547801489474),(1398,269902968788186869195566759980),(1399,1148553160413692070),(1400,1819512527466668073),(1401,69822209974304),(1402,1108012517094252719),(1403,140204712886453),(1404,140204712566957),(1405,981902380337037398),(1406,11732696717421565034528),(1407,68725584339004),(1408,2435204417556077133828),(1409,140203236507863),(1410,9408947493957323702462),(1411,118211594346631),(1412,140202162667718),(1413,2576128491365168170659189658861612),(1414,50583642480708),(1415,1139547059999326328),(1416,626471413061316077540284399778),(1417,468430992873914404),(1418,382845004546236437),(1419,42540427923887284243059351183133474978),(1420,127008023117960),(1421,136354073288824),(1422,1148554809681100897),(1423,77380661402821424921804962),(1424,122408425186410819356295234),(1425,1004420928631717972),(1426,131400163115070),(1427,1135007168165814357),(1428,114362967720069),(1429,15503966423),(1430,135254360342735),(1431,1026937276561686660),(1432,42041825443638678169279933591151755396),(1433,74357461319984127709347974),(1434,309517049676330112222436499502),(1435,13960265861),(1436,1026937277233332422),(1437,1139523418284261516),(1438,68727664844845),(1439,69827377872990),(1440,140203236311206),(1441,990904630581035153),(1442,1153061709319676109),(1443,114360954527884),(1444,1153061709118619823),(1445,17114800372),(1446,68722698330144),(1447,4021863141561068068946),(1448,3837386693622704234528),(1449,4021840609817492029444),(1450,269901155104287026273338302525),(1451,1148553160413692102),(1452,1747456585514975276),(1453,2535603289865604191844110128496677),(1454,1108003719927357575),(1455,999912377309855878),(1456,68726725271643),(1457,633902378470239620021729198242),(1458,9335178535360133865692),(1459,122601385640006),(1460,1153060609606852828),(1461,756689958543065128),(1462,1040432681274720391),(1463,1153047412648550576),(1464,139104932528311),(1465,170158797759864816824706172686144343425028),(1466,17114800312),(1467,950348591616041092),(1468,6198763614035793461288),(1469,1153060608667254845),(1470,2435204416456364179460),(1471,631423777164660390964994629766),(1472,1482921),(1473,604183654732200676539210301572),(1474,7859159753297432559764),(1475,1099004218327867565),(1476,92368977051688),(1477,12148088980),(1478,136901480038575),(1479,1099008066954502308),(1480,135254360367302),(1481,563003285574426644),(1482,140753327890608),(1483,68725651120160),(1484,17181712606),(1485,73753182891143742128226472),(1486,1098999269653364869),(1487,1121517267790217349),(1488,1507349),(1489,1121520017173348560),(1490,131406539243695),(1491,16980287621),(1492,14765695109),(1493,103364026269789),(1494,1139534415682830481),(1495,828762948562657415),(1496,1187973),(1497,1108016365720846543),(1498,140203236540623),(1499,9003038029852519579796),(1500,1153061709118496990),(1501,69825498636355),(1502,133),(1503,130857387704535),(1504,136351657132180),(1505,1153061707440578750),(1506,563003285440069692),(1507,1053966022494265479),(1508,17114603728),(1509,125908377288852),(1510,127008023134406),(1511,8449559153044570308740),(1512,30830486412040401280090116),(1513,5192923331761572821935160869372066),(1514,140754602811582),(1515,1139548160517644476),(1516,15101313244),(1517,15101296855),(1518,136905708437673),(1519,140204713099439),(1520,101166412365969),(1521,140754200461543),(1522,123153825849411),(1523,1098995421161300116),(1524,454914145604223053),(1525,12349243537),(1526,140754200477925),(1527,1013427027905642644),(1528,75264266387694584629477544),(1529,136905574064343),(1530,1139544861513105572),(1531,1107989974220185769),(1532,144296507045541279525348927843585333706756),(1533,1745032),(1534,139102651064525),(1535,16980304085),(1536,563000534513369133),(1537,108307734503444),(1538,14430101639),(1539,1212551),(1540,15101255815),(1541,140202833854684),(1542,1468229559052197894),(1543,123709958095053),(1544,15369674899),(1545,1153051260939018415),(1546,125908847075476),(1547,13960249513),(1548,9445804952206936891567),(1549,123709823779023),(1550,1212425),(1551,10773348927599706152964),(1552,123709957996749),(1553,135254830178519),(1554,1507497),(1555,68726725247029),(1556,68723033915428),(1557,15503909011),(1558,1507509),(1559,12349145109),(1560,112711754195080),(1561,77078245480481981489201327),(1562,125908511531215),(1563,129757741613093),(1564,12818284576),(1565,563003285440184388),(1566,88859885123832280323784710),(1567,1107986675685179539),(1568,968375087236456583),(1569,15101100168),(1570,1507463),(1571,572017632325853246),(1572,382835106928304134),(1573,16711852215),(1574,16711606420),(1575,16711950519),(1576,1040432681274720425),(1577,1819524075560099884),(1578,15101100201),(1579,1035929081043288231),(1580,140752589668557),(1581,563017029469773901),(1582,1824012829767278596),(1583,959367887847833764),(1584,122060220833975),(1585,105011884302430),(1586,1108010315252424870),(1587,121504558719036),(1588,68727664771117),(1589,2576128491667288936085707345477676),(1590,136904701550776),(1591,563003285440184340),(1592,16980386012),(1593,2072801),(1594,105011884302446),(1595,136349442162808),(1596,1035927977974374501),(1597,138550881624188),(1598,12876304794493026664514),(1599,76775497444674020832575662),(1600,130855843766437),(1601,1040435979809603750),(1602,901257829137542566309928443924),(1603,1008926177124515936),(1604,140754468847821),(1605,122060220809399),(1606,122060220588179),(1607,1153060608197394608),(1608,454892702778335252),(1609,119687567288493311217205314),(1610,75264266203021708254060706),(1611,5172633493308538258687149508755618),(1612,3837242545447534395399),(1613,262474119257666047147430658054),(1614,1000343807017002160010809196548),(1615,9445881521099197178046),(1616,12645591728132),(1617,626471413061253009550160543838),(1618,549493036447842323),(1619,468429893160902701),(1620,1139510773430599780),(1621,68723637919792),(1622,1842030525804879918),(1623,468430992672546863),(1624,16980582569),(1625,13960265873),(1626,170158797759884624772029103481517429342252),(1627,1652879341253935148),(1628,68726724984891),(1629,39034206437380),(1630,4989943235025432809177219735035940),(1631,3689691126247949647876),(1632,4685936904520669290535),(1633,722988418703555085364703068164),(1635,3468379745759724601397),(1636,274854124593148583168899940393),(1637,262473514278206863475046973444),(1638,8389484597),(1639,810717210481524788),(1640,234199826416320516),(1641,319784162389303300),(1642,19949416080169151068422148),(1643,1010197460063806521014512951362),(1644,55528894341140),(1645,119688268305299409180672066),(1646,17114603740),(1647,855784546662236262),(1649,127006345191605),(1650,12645793054724)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751177,get4 s2751177 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751177 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10bc102844f122d 0x222a102c6e50512 0x2112144c4450c72 0xa26222828919ba) (w 0xfea217c22515e1 0x2a52144c3d90512 0x1ac63f185318caa 0x14c0be46db8c72)) (q (w 0x16b42b5856315ba 0x19362eb864b0c9a 0x4dc1b2842f0489 0x1bdc4a780030002) (w 0x120436d886306cb 0x10c423d800b0512 0xff41fd8371088a 0x644522428987b2))) (q (q (w 0x150400786630532 0x211c2408364801f 0x219c4378853001e 0x11141b882f70512) (w 0xf641fd83fd0862 0x111436d41918016 0x11bc41f428988f6 0x250c14588c886cb)) (q (w 0x4a40eb85a3147e 0x15042df821109da 0x195402a85fd1426 0x1b9617b847b085f) (w 0x232608b83af0ca1 0xa241fc86e50d61 0x45a144c47b07b2 0x1974326c2cd0c9a)))) (q (q (q (w 0x1ce251fc47b0dcb 0x1d940468089002e 0xda41b584bd0236 0x211443183f7129e) (w 0x15dc4204a4580aa 0xc5c18e833f10b6 0x85453987648aef 0x124021818d040e)) (q (w 0xc2c0388577082e 0x253400280410e72 0x3d40788a4507f2 0xb3408981170c9a) (w 0x28fc422848108fa 0xa2443188510fda 0x2f423d800b07b2 0x29c2144c2050322))) (q (q (w 0x13145b283c10bfe 0x15de237866318b2 0x81c20b88330cd9 0xf4c19f895f062e) (w 0x46c42e876700ea 0xdac27684bd09a2 0xf6417b83f7129e 0x120442988670016)) (q (w 0x1f42326c41108fa 0x132c268885d154a 0x10439d830b09da 0x25340ee800501e2) (w 0x120432683f9088a 0x16fc2a08577108e 0x219c3d0886f10a6 0x2e405e80bb0512))))) (q (q (q (q (w 0x11ec00583d90322 0x20020c8c055040a 0x2a1c39684810e22 0x10c456c8ab50a7e) (w 0x4e41ec83fb0eee 0x14fe23788bc8513 0x2e642bbca950fc1 0x11e0238c988c9b)) (q (w 0x193632a847b0c99 0x27e454a89ab0fc9 0xe0417c8c930ce2 0x2a5c23d83d90caa) (w 0x2f4005864d0272 0x10c0c543818176 0xc5c0ad84170c9b 0x2b342d489cf0a26))) (q (q (w 0x19c44fc885b0ac6 0x11ec1ec82f91926 0x2a1a3e8c845152e 0x1dec3d48ab50542) (w 0x11f416687d107f2 0x175c51f88450902 0x4e41ec83810fda 0x81414480bb017a)) (q (w 0x12432643818016 0x2fe4023c047082e 0x31cc423848108fa 0x2f405d838110de) (w 0x64409c8a970512 0x646102800b07b2 0x20fc425800f10c5 0x111417b83710d9a)))) (q (q (q (w 0x253a007c3fb07fa 0x198c5cc4381817a 0x321c16480908c9b 0x77431980f5055e) (w 0xcea048c0550f0e 0x2442318c87077a 0x11c3368417062e 0x84427681310b52)) (q (w 0x1f8441d85bf0a82 0xda43e8c00b0c9a 0x32f2400c2f707b2 0xaec3af85a1042a) (w 0x8f411d8bad16d2 0x1f9c1b2863f0cc6 0x14a441f88f91096 0x20041c043658a5a))) (q (q (w 0x2ec05e80b90016 0x81423d864c9003 0x55415b89f28c9b 0x16a43e8830b09de) (w 0x20ec2df85410122 0x81423d864d0fc2 0xf641fc84450472 0x20041fc86cd06d2)) (q (w 0x2f405c847b06ca 0x121c244800f0176 0x2c0c882050906 0x272c39c409187b2) (w 0x21f45e7806904b6 0x2a7440180e701d2 0x8e417b838106d2 0x211442888630172)))))) (q (q (q (q (q (w 0x11145ec425b80aa 0x211412d83f906cb 0xf6400780910fda 0x121c241847b0016) (w 0x3e0c882050912 0x19ec1aa8ab517d1 0x2a5c02380bd0176 0x122400781390512)) (q (w 0x2c1ec8191090e 0x15dc423400f840a 0x26601b80988123 0x19ea0c8c46f0985) (w 0x91417d8791044e 0x4e41fd83fd0eee 0xa261c882d084b7 0x91412d82fb044e))) (q (q (w 0x4e400583d907fa 0xb46112820a84b7 0x2d621c0c563193d 0x91c09b8ad90cd2) (w 0x19d22bbc243044e 0x14f40c687250412 0xe4420b80430092 0x184c2bb864d929e)) (q (w 0x29dc09b858d044a 0xa8c56c82470486 0xff421884530c16 0x4de1ec800b07f6) (w 0xfdc30b8373153d 0x8f4023823b0b1a 0x2c05d80bd07b2 0x19c41448cda8aef)))) (q (q (q (w 0x2ec05e83d9008e 0xfe453b82898016 0x182c11e823b0aee 0x14f211dc13707b2) (w 0x30042bbc61906e6 0x2bba30bc72f0546 0x185a33dc5d309a2 0xfdc11d800b000a)) (q (w 0xdcc3264617826e 0xf6453f8aff0c32 0x185c0238133047e 0xf6411d88f907ee) (w 0x8140078137017a 0x38420b46178016 0xd5434c864d8722 0x2c1ec80050022))) (q (q (w 0x32d2008c0bb017a 0x12323c8c4530412 0x1c543c882db18a6 0x10ac22786f70d96) (w 0x47457e479188a6 0x1b140d886a10db2 0x14f409087288363 0x32e4350c5950243)) (q (w 0x85410481b10bea 0x10c024818d0a12 0xe441cb8489082e 0xf6447c800b0f22) (w 0x184a36cc453089e 0x42090c5950242 0xa24099823f0db2 0x185c1fc842b08a6))))) (q (q (q (q (w 0x81409b823b11f2 0xb4209bc3d9001e 0x13343cd85950a76 0xd3c219841717a2) (w 0x2f405d80110cda 0x146454b804704b6 0x2c1ec81370272 0x105a007c00f040a)) (q (w 0x1a54070848d1982 0x1ae461e86cb0e2a 0x4de0c5800b0dee 0xa0c09b84b505b9) (w 0xbc014822b050e 0x1b2436f82ff0006 0xdc4218800b0dee 0x4de1ec83fb07fa))) (q (q (w 0xa4115c6b71879 0x3843368699005e 0xe5c20b8503015a 0x164400581370722) (w 0x327209bc3d907fa 0x40238c5d0d5a 0xff41b88137000e 0x3c10283d907f6)) (q (w 0x8ee3ec8866826f 0x4de09b800f0bf5 0x1e843f7826f0da1 0x8fe38682b316d2) (w 0x8fc32a8663108d 0x11146678acb1116 0x96e33187c8847f 0x2bc42808c5315bd)))) (q (q (q (w 0x63c0c58417041e 0xbc01480e1187a 0x1a544a786b90006 0x8fc24486f70d96) (w 0x4dc47c800f0016 0xff41b882050862 0x1ab20c5c3d907f6 0x330c11fc2ff0dce)) (q (w 0xe4420b80430092 0x44a782878002 0x10c41b8818b0513 0xf6447c83fb07fa) (w 0x4dc00782050016 0x218436d8734826f 0x11ec1ec83fb088a 0x81409b84831596))) (q (q (w 0x8ec3f34137801e 0x2e620c5c0550f26 0x8ee3e4847b04b6 0xb4168c00b129d) (w 0x28cc09880468bf7 0x212c13780a919aa 0x2e400581af11f2 0x185e2d484ec835f)) (q (w 0x13b235bc47b1731 0x9bc2a089630b46 0x1adc36cc83b0f0e 0x15417b85c30172) (w 0x1ca65cc87e08d6f 0x1b6235bc47b0d6e 0xbdc2e180b90cc6 0x198c3f046d980aa))))))) (q (q (q (q (q (q (w 0x1ade35b86d90f23 0x9bc5b482b30da1 0x11ec5cc883b0f0e 0x1ca41ec83f9088a) (w 0x22e43c842b388f6 0x8ee11d86b70566 0xace3ea86ef01d1 0x3c10280b90476)) (q (w 0x14c43df4137826e 0x120c23d823b8fae 0x1cd43c686b08d6f 0x2b2c35b848308f6) (w 0x3c10281370906 0x1ac626884ec826f 0x18d20dfc055037d 0x15448e463580aa))) (q (q (w 0x1b4602a87488d6f 0xaba36cc05512c5 0x15415542af80aa 0x1ca602a89748557) (w 0x23ea39ac05511d9 0x154156474980aa 0x1e4602a8a46855b 0x205a3e8c0551449)) (q (w 0x154162480180aa 0x5e02a8016858b 0x8200ec0550039 0x1543ec402180aa) (w 0x205e02a8b168fb3 0x2412420c05515d1 0x1545e9486180aa 0x222e02a8b6290fb)))) (q (q (q (w 0x2fc2402c0551009 0x1543ba48ed80aa 0x23ee02a8bc68eeb 0x772482c0551621) (w 0x15464a41dd80aa 0x258e02a8c96923b 0x25b24bac0551325 0x2c5be405580aa)) (q (w 0x182c09b496d805a 0x29ec43149938302 0x27ce0e581429357 0x4942ca82830d85) (w 0x2bfc4f986a50d56 0x29ec2fd843316c2 0x1c01683f7026e 0x8140078287008e))) (q (q (w 0x1652141c3d90302 0xbfc05486df024a 0xf642fd843316e6 0x60409b800b040a) (w 0x1f9a092c283005a 0x1e520d7c7cf035e 0x814141812519ca 0x604007802d035e)) (q (w 0x10c661412587b2 0x2bc141c4170092 0x105a361c047183e 0x1bc43618ce50642) (w 0x123438a87190d4e 0xd1c1a5837312de 0x3c10283d9024a 0xb41fb8181026e))))) (q (q (q (q (w 0x1e8433d878e824b 0xa0a190c12b0f16 0x1a3436486ab0722 0x405f81af0d12) (w 0x326a141c00b000e 0x2c67284170722 0x1b2c33c864c8d87 0xac61e86b30d72)) (q (w 0x2c3618003004a 0x1aac60f464d8506 0x2df434680471066 0x2c00783d9017e) (w 0x339420b468d8302 0xa1e1a38391050e 0x1f22355c65d1731 0x5c3a246b3909a))) (q (q (w 0x2be0af80ae8d87 0x1a0433f86bd0dd6 0x63c6728061082e 0x63233fc0470312) (w 0x29c0308417015e 0x1a1434780bf000e 0x1a9435686eb0cea 0xa9416c867f0286)) (q (w 0xdcc25e86190236 0x120400785fb06d6 0x264c4d5820508fa 0xb40c0844f14fe) (w 0x622057c3d91876 0xa9435e814302be 0xdcc3538af10c32 0x123457587150e36)))) (q (q (q (w 0x2c0078205024a 0xfe40168a7f015e 0x622246c3d90302 0x1abc36389f30412) (w 0x105c2ca87e909fe 0x2d8405380a918d2 0x1234346834b0866 0x2c0078205024a)) (q (w 0xfe40168a7f015e 0xb414383d90302 0x3c10283d907f2 0xe4457541258302) (w 0xf645808287882e 0x10ac057800b001e 0x12362298181040a 0x19fe070871f0d29))) (q (q (w 0x83c3858391082e 0x123400186ed0412 0x49421584530506 0x2c007820507b2) (w 0x256a092c0af0302 0x29dc2e3822304de 0x1f3c47c884b0fce 0x264c00783d9024a)) (q (w 0x622092c0b90302 0x314c10a82a516b6 0x28ec03082bf057a 0x165427f84fd1986) (w 0x1a3458080a9082e 0x193424486f70506 0x3c24385f118b6 0x335c34386af07b2)))))) (q (q (q (q (q (w 0x604102800b024a 0x824107870a8507 0x17ec1fc82830dda 0x121c057800b07b2) (w 0x17c462d82050912 0xb4c37640af824a 0x14a40d78a771476 0x264c00783d9015e)) (q (w 0x272057c1250302 0x276307859518ba 0x274284815f1995 0xe5c20b866d015a) (w 0x2c1448aeb0722 0x6c204ec2a5053a 0x50a092c209042a 0x221a0a1c189047e))) (q (q (w 0x49416d814303da 0x184a090c1210bea 0x484281858916a6 0x1b5c37082fe8243) (w 0x68c10782db0582 0x19b40568121034a 0x2bac1c88397082e 0x3c04e800b0512)) (q (w 0x2e4c102843107fa 0xf6405783fb08a6 0x83c33f409d8302 0x2a240c784170412) (w 0x2e4c001802f0052 0xfec22983fd0512 0x81400780af0862 0x4861ec81810016)))) (q (q (q (w 0x48404e8489129d 0x81421883fd0016 0xf6405783fb08a6 0x171c1378968813b) (w 0x212c3f38a770446 0xf6404e87cf11f2 0x4dc0c08993001e 0x10c20b409d8302)) (q (w 0x2a9c0c440af831a 0x326c463812195a6 0x11c58084170722 0x18642fa84e10a76) (w 0x3c1028aff0c2a 0xbec28c81810016 0x4de04e83d907f2 0x11c2ca80a916f9))) (q (q (w 0x10cc5b084e109ae 0x7b451d41438016 0x17c4540818903de 0x25042668c3c834b) (w 0x2fc00080250056 0x8a409086c4835f 0x1394306853b0b2a 0x18345334121899a)) (q (w 0x7c429a80608363 0x1c0af8a2b031a 0xa9405f85250d8e 0x4dc341868b15e2) (w 0xd5437b8a7f05f6 0x113c61d8b931926 0x8141ec848108fa 0x27428c800b001e))))) (q (q (q (q (w 0x29c143415f8302 0x2ba143c00b0507 0x19d4578839102ba 0x2df4344868f0d92) (w 0x25ba057c00b017e 0x2a414385f114ce 0xbec1528143015e 0x22141fc8a7f026e)) (q (w 0x1464007820507b2 0x4de0af8181013a 0x50e215800b15d5 0x21ea0aec0d101cd) (w 0x1f5c3e682e50ac6 0x16c0ad815d0f7e 0x2bc461e818902bb 0x5740c742878d72))) (q (q (w 0x184514415d8312 0x57410482150d82 0xa7415282870d0a 0xbec27285890c26) (w 0x57635587ee80c3 0x57466f86e50fad 0x183c09282db0576 0x4d426d85950bea)) (q (w 0x2b40d8889100c2 0xe441cb84170d66 0xf6405280070286 0x1464102847b001e) (w 0x27409b815f0302 0x49665c812480c3 0xa743078a1d0d81 0x136c2708209024a)))) (q (q (q (w 0x10c02388cd031a 0xe4420b866d0092 0xf6417d806115d6 0x27428c800b001e) (w 0x81409b842b02be 0x136427140618302 0xa0a092c4cd0242 0x1ad40d741438856)) (q (w 0x8ac34c415d8d16 0x11c5be80e1004a 0x2a6c16e41af8016 0x266410a84d9023a) (w 0x10c0d4829d031a 0x4d45be80af0092 0x105c44881af0056 0x1a7c66d8391072e))) (q (q (w 0x1841fe814302ba 0x1464005800f07b2 0x4dc215815f013a 0x326a021c181040a) (w 0x12600386f70242 0x2b40d88b350c25 0x17c40d28049082e 0x2b44fa86dc8093)) (q (w 0x314c2ca863f0452 0xf64024813509b6 0x146424486f70be2 0x2c102842b013a) (w 0x49464d4049800e 0xff405380a9082e 0x1bdc1ec80070092 0x10ac04e85190912)))))))) (q (q (q (q (q (q (q (w 0x8140058043026e 0x184c14e86be8093 0x11c26d84e10b2a 0x5741fe82fb0ce2) (w 0x12242f886fb0092 0xf6409b842b0086 0x1464005800f040a 0x282a021c181013a)) (q (w 0x2a5c53b826f0262 0x3c02187cf0fce 0x10e305809d0302 0x1652024c97f05c5) (w 0x1c0464d84cd050a 0x33944b684170152 0x2fa030c00b0dee 0x324c3458061000e))) (q (q (w 0xfec1fc82fb05f2 0x274005800f07b2 0x11f424184810086 0x8ea003c181040a) (w 0x2b2c003844511b6 0x120c021847b001e 0x2b2a003c181040a 0x1860c08043001e)) (q (w 0x2eda054c6570985 0x2be3f7822d04de 0x2fe00b80210e7d 0x48648a89fd11f6) (w 0x94c12a81290fa1 0x11ac090822d04de 0x2bc32b80a908b6 0x11ec00785c30d66)))) (q (q (q (w 0x2e400384d5040a 0x2741ec818107f6 0x10c0078ccf00c2 0x1f82030c181000e) (w 0x31cc15940af9172 0x10c1ec83fb0172 0xacc0578181001e 0x1c1ec83fb0172)) (q (w 0x4860c0800f0086 0x1c43a280a502b9 0x1bec09080e700d2 0xbe403084870912) (w 0xf641fd83f90172 0x274005800f040a 0x34415940618302 0x10c00780a58faa))) (q (q (w 0x1fec07241218302 0x2ba092c26f045a 0x184222800718e2 0x96c29f40618242) (w 0x48403080af8f92 0x1e0038181001e 0x2a4a030c0210e71 0x743a041218ade)) (q (w 0x62a09bc0170042 0x3c3e7820508f6 0x10c00388630302 0x2e409287e68287) (w 0x4962e184d507f6 0x20fc092844518e1 0x1f3c43181430906 0x3c04e8043000e))))) (q (q (q (q (w 0x1e1ec8181040a 0x3e010801d0d85 0x13c2021c54509dd 0x15204ec1470a8a) (w 0x16b43254055859a 0x4962eb82cd1136 0x226c5f08b7f022d 0x50e2eb8797059a)) (q (w 0x57600b80210e45 0x2d243c8415f91f6 0x69616781be8317 0x2b020d4c597116d) (w 0x6be17b874f00e6 0x1fb20d8c53b0c31 0x902102c7bf184e 0x1c47442298b1a))) (q (q (w 0x1c30487a48457 0x8ae11588850172 0x18600b801d00c1 0x8ee27084f10fc5) (w 0x18542c682410262 0x1efc10282a30a6e 0xf6411583f905ee 0x1c3a387ba840b)) (q (w 0xa6c15086c484b7 0x2e4102825a8507 0x1ef2102c3d907f6 0x814003825b9482) (w 0x2e4102826f0c12 0x8a430a4285910a 0xa8c144c4e1050f 0xa763a987a3184e)))) (q (q (q (w 0x18542c68c370481 0x309c15182b38a6e 0xa7417b87a30f62 0x2e41ec83f9050a) (w 0xb060038205110a 0xa1423d81430fad 0xb0413988850172 0x8fc0a042c1840a)) (q (w 0x18542c68c010482 0xb0461382a306e6 0xfe40168285053a 0x1c1ec88850172) (w 0x1e451b423f840a 0x2e463d8142850b 0x8fc3dd886f07f6 0x11ec00383d9040a))) (q (q (w 0x24544fe815e840b 0x195c054845b08d6 0x4a412a415f8f5e 0xb2453c423f825a) (w 0x8fc156825b02ce 0x1c44280b904a6 0x8ac137822d0b86 0xb3c619422b840a)) (q (w 0x5439f425b8ba6 0x20c39f429d803e 0x40c07980f1037e 0x2fa160c29d0212) (w 0xb0423b84630242 0x174c12d829d055e 0x44020876d0fca 0x17f405c847b05f2)))))) (q (q (q (q (q (w 0x168c0c5412188fa 0x84404e84ed0252 0x1f8c2df86550a82 0x1c3d287bf0242) (w 0xfe417b83fb08f6 0x81411585fd07b2 0x1c3a3815e8243 0xfec05c820508f6)) (q (w 0x4863f7812107b2 0x2cea0afc47b0a61 0x1c8c157801700f6 0x13dc5f582730ed6) (w 0x420c5c3af0406 0x62c020801d06d2 0xebc05c80f101ea 0xb3408981170ca2))) (q (q (w 0x11f42eb85fd08f6 0x18c42318c868023 0x15a4157854911e6 0xb2c32a87870e92) (w 0x8140af81208317 0x80e139814282bf 0xfec102c0b90ea5 0xf64090815f0f7a)) (q (w 0x2e043dd4121800e 0x113c222800715ee 0xb3c047415f8242 0x2e2c3d7408f837e) (w 0xb0603887228457 0xbfe26080e711f6 0x774078843181ea 0x11ec003876b0867)))) (q (q (q (w 0x3441158b8b088a 0x57e0af8121000e 0xb2c3a482ab114d 0x113c60587c88457) (w 0x57c090844508f6 0x113c29887d4891b 0x57c3df812108f6 0x135c2468cce89af)) (q (w 0x33c3a1415f82be 0x86c0df448d8186 0x235c24644d7842e 0x1f841398203059a) (w 0x11ec003844f0f5e 0x195404844db8242 0x13de422847b0123 0x1db432a8bb90fc9))) (q (q (w 0x13fe3f685fd0db6 0x1eec63d81430f75 0x13fc00380110287 0x12044a680b9000a) (w 0x11140af84db0016 0x2512008c47b0242 0x90c26685098536 0x19c45dc82270fca)) (q (w 0x2c36d82fb0caa 0x14663f685fd07fa 0x19c411385090485 0x14261fe82fb099a) (w 0x40c03f80f3037d 0x1462292c2af0212 0x44222847b07b2 0x120422686fb09b6))))) (q (q (q (q (w 0x57c090842b0016 0x136c222847b09fe 0x33c39c40118242 0x226c0a188d7046a) (w 0x50e3dd8c7b059a 0x11ec26d80110a62 0x4626d84f7000e 0x4c430985370475)) (q (w 0x90c12382f70b1a 0x1e941ec877107fa 0x8ee0af82a3000e 0x11ec11d80a90fd9) (w 0x2a60908011088a 0x111423d80b905fd 0x1c8c06782fe8477 0x8ec1fe866f0082))) (q (q (w 0xb3408980f101ea 0x8ee005844508f6 0x80e23d80b90405 0x80c12182231135) (w 0xe4420b823b04e6 0x10ac00383d915d6 0x2a4008800b0966 0x57c151812108a6)) (q (w 0x48434881428243 0x4423d80070152 0x1eec34887a48023 0x6fa090c0070153) (w 0x30920a1c2c90586 0x1ef43f7815f84e6 0x2e4a008c011000e 0xf64209804b1892)))) (q (q (q (w 0x245c1fd420390e6 0x152431a423b87b2 0xe462ab889085ff 0xdac1c587070771) (w 0xfe411d811b000a 0x2c25c8885096e 0x21cc1ec84130096 0x3441158bf6882f)) (q (w 0x1e743f687d50bae 0x1e8a115c8e70f76 0xbfa26dc7a51172 0x5ac44c42ff8caa) (w 0x182406780c30e8a 0x8ac26d8af70f7e 0x1114003844f11ce 0x18ca115c011082e))) (q (q (w 0x1e6c42841e183c2 0x21c40988147150e 0xb1410d885b0342 0x1fb463d80550382) (w 0x1eec03c879d0016 0x11342278447000e 0xb16008841707b2 0x6fc515823315cd)) (q (w 0x10042ab856b0f66 0xbfc3d887491116 0x175c3b586550e1a 0x1c20b84450f4a) (w 0x49a26dc2c50022 0xbdc0d7833f0236 0xbfc02a412780f2 0x49c139807911fe))))))) (q (q (q (q (q (q (w 0x104c18b876107fa 0x8ac439844507b2 0x136c1628011082e 0x1bec284855a824f) (w 0x8ae07881dc835f 0x10ca162cb810f5d 0x9e43b580d10942 0x111400382c5185a)) (q (w 0x3c43a242c58476 0xb1466e87c8882f 0x44093823b088a 0xb1617b8c548477) (w 0xbc30984e110ad 0x91c1fe858d044e 0xa8c62483d90486 0x13de02587f909b7))) (q (q (w 0x167c64385530c65 0x226c25384af0532 0x17f43fc80910cde 0x1f84139878700aa) (w 0x31241fd83fd088a 0x104c02584f7108a 0x21cc00387af07b2 0x246008823b024e)) (q (w 0x49e150813d0481 0x136a09ec23518a1 0x2a226dc04b0016 0x136c00380b90e8e) (w 0x4443983d90826 0x572054c23b0122 0x136c090415d803a 0x4443983d90826)))) (q (q (q (w 0x3092090c23b0122 0x7405f44f798f6 0x27ec2498273017f 0x1e44f184c301da) (w 0xfec22284f70cae 0x104c26d812107b2 0x2a4048801110e6 0x1ef2048c23b07b2)) (q (w 0x34404880070c12 0x24400387bd04f2 0x1c3a387bc8153 0x6ba090c0910172) (w 0xdc402588150632 0xf641fd844707fa 0x31442d8880a835f 0x48410181ae8477))) (q (q (w 0x1fbc139823b10ba 0x21cc1ec8413062e 0x1ef400880a90fae 0x211a054c091000e) (w 0x1c3de80a9050a 0x441ec8413062e 0x59c0df40118122 0x35462287228123)) (q (w 0x2a600380e9018a 0x8aa090cc070e45 0x239c05441af88de 0x8aa054cb8b000e) (w 0x50c53c4203803e 0x2a213cc1670457 0x239c61240a981a2 0x2a400384f78f46))))) (q (q (q (q (w 0x1e461783fc8153 0xd9227fc27307b2 0xfe43f0836588f6 0x4424183d909fe) (w 0x77621881dc89ff 0xfe405c84450865 0x13fc3b587af07fa 0x120c23d800707b2)) (q (w 0x261c0df44318022 0x2a0416d44338286 0x121c1b886cc89ff 0x4424182e70912) (w 0x13840e5853c8a13 0xfdc1518613048e 0x316c37b872d0152 0x4424384890be2))) (q (q (w 0x2a44c1843105ce 0xb143f045198022 0x44241843102be 0x50c15781e08a7f) (w 0x166c2d8826b0592 0x6bc0ee41e18b52 0x14241fd80b908de 0x1dac3d785190f76)) (q (w 0x11ec24184310a7e 0x6be008800707b2 0x6bc05483d9198d 0x8ee47b823a83bb) (w 0x10c662989f50c85 0x1bdc21882a10cdd 0x12c18c837105ce 0x2ebc16187348863)))) (q (q (q (w 0x1ce2284c8d715ae 0xb5433745198186 0xe2c1c984bb0c86 0x772218c4311936) (w 0x2ae421842c5858a 0x12c223837105ce 0x1f84439841305cf 0x2a400883d9058a)) (q (w 0xb160af81dd035e 0xfec0d786ff10e5 0xb1605482c507b2 0x2a426d8c710f75) (w 0x6bc43983d90826 0x10c61628007088a 0x10c426dcc4907f5 0xf64209804b0152))) (q (q (w 0x772218c1af10e6 0x21cc209801105ce 0xf6421887af035e 0x136c00382c50152) (w 0xf64209804b0152 0x1ed2008c1af10e6 0x23bc0088007184a 0xcfa003c011000e)) (q (w 0x51c4d2401185ee 0x6be2b385128153 0x8ba0eec45d0ffd 0x1ffa117c1bf0c0a) (w 0x129c3ff42c5893e 0x10c63318b6885cf 0x8ba26dc54f037d 0x19c39c422f8556)))))) (q (q (q (q (q (w 0xaac128453f80de 0xafc134425181a2 0x183e24182688aa7 0x8231ac53b18d5) (w 0x6c2326c45d08da 0x11433b41b1854a 0x19be58f87908cdb 0x77233fc0c5101d)) (q (w 0xc0c27841dd88da 0x12bc17346818a86 0x116c235800e85cf 0x13fe15f84fe8d07) (w 0x31543a382f714b5 0xe74198468587b2 0x13c2343c341068a 0x24720a6c14d0616))) (q (q (w 0xbc527468b8286 0x1a3e08d83b88d1b 0x260a348c27d1849 0x27c41784695889e) (w 0x1a7e403853c8d33 0xf3c14286b718a9 0x1a9e16389868d4b 0x9aa356ca69096d)) (q (w 0x9f450446af8592 0x30c284880e8d6b 0x42284c6091262 0x111423183f91636) (w 0x215c01783fc8023 0x27ac43d402f848a 0x253a35ec8950466 0xfec00186bf889a)))) (q (q (q (w 0x1afa001c02f07fa 0xd840a040018002 0x5064fd8842805f 0x6444fe84950ffd) (w 0x9aa0a0c8430282 0x6bc0df41918bc2 0x50c13585b10466 0x167422143618bb6)) (q (w 0x1b0e07881048d7f 0x2fd2365c47714e1 0x14dc3bd46cd8252 0xeac52846d78c62) (w 0x1dda36dc5fd0c92 0x145236ec2471202 0x268c0df46df8aca 0x1b960b983608dc3))) (q (q (w 0x1bae20085490e91 0x15f2378ca090f91 0x1bee3ff8b1b0aca 0x203a313c4630c4e) (w 0x33c06188e30656 0x188c08446ff81c6 0xde27984ed006e 0x5dc11a8a01101d)) (q (w 0x1c062ed826104ca 0x16fc18580cf006d 0x1c1e034880e806f 0x1c2e185815309e5) (w 0xfec35680050de9 0x148c41d400587b2 0x16fc5fa46ad8f5e 0x4bc3b585230f16))))) (q (q (q (q (w 0x2b8c429470d8252 0x1c6603c88fe8e2b 0x1e8a38dc5710a25 0x259a38fc7cb0a46) (w 0x230c50984450b52 0x26da396c5bf0a82 0x1b823a3c0f30c02 0x1b862ed826b02e6)) (q (w 0xe8a3a9c3cf191d 0xc9436f43a3893e 0x6fc4ba871a8dbf 0xc0c4ac471b8ba6) (w 0x1ffc19288168ec3 0x18763cc85ff0c3a 0x1bee31884630df5 0x1ffc30084630c5d))) (q (q (w 0x1e642b38565037e 0x168430e476d91e6 0xc54046848e8c3b 0x7cc1108075067e) (w 0x1ffc2c286df064a 0x187431784631636 0x23cc1f985490eda 0x8865f188f30df6)) (q (w 0xcfe2b1856514e1 0x6fa247c1430dc1 0x7442bf461d8a92 0xadc37246fb8a92) (w 0x279a372c799055e 0x1b943f5476d8432 0x8861108be30dcb 0x9740df86010dc1)))) (q (q (q (w 0x1e640a1836102e6 0x50c380425d8cbe 0x97632f825d0f32 0x42407a80870ffd) (w 0x1c0658786e18206 0x1d8c084811b1491 0x15942c0821d03a6 0x120c2a48701077a)) (q (w 0x5dc632851683a7 0x74c37f8c770656 0x21b41f985db04ba 0x197c33188430caa) (w 0x976038870683a7 0x88432f81d30fd5 0x74e110865f0dca 0x16742cc80f90885))) (q (q (w 0x1b962b28bb28443 0x15240df80f90a65 0x23cc31387ff0c62 0x16dc3cc859f0b32) (w 0x165c2cd8af50dca 0x15fa07cc5b70fd6 0x159c0d7853383e6 0x165c07c8629055e)) (q (w 0x3e62db87990b36 0x1b8437f8a1f18ed 0x16641f98799091e 0x165c2cd86e50b3e) (w 0x3e430f86210fd6 0x6fa07cc1d30b6e 0x12bc1b381238246 0x17f454a82cd17be))))))))) (q (q (q (q (q (q (q (q (w 0x147c55441d391e6 0x1f8c09c87e5091f 0x197c2db862d0a6e 0x187c2d085e28c3f) (w 0x3e4472865f0b6e 0x174449585e48c3f 0x17963df865f0b6e 0x15ac445461f8c3e)) (q (w 0x15f2310c2af056e 0x18a61de86278ada 0x2fa299c1fd0a65 0x18ac23b84630c52) (w 0x1dcc157848f0a6e 0x178c2d087e50272 0x23943f1865f0b6e 0x123e2f2861f01f2))) (q (q (w 0x195447982e71529 0x123c3cc8621091e 0xb9e247886d0caa 0xa6c10582270489) (w 0x4e427382fb0542 0x3392105c51f099a 0x12c1054245954a 0x4e412383d912a6)) (q (w 0x21ca105c48310e6 0x120c10580bd048a 0x217c33188430417 0x82a122c4cd0a3e) (w 0x504266851f10be 0x213c3e982e7048a 0x1fac07c848f10b2 0x73c2c340f9891e)))) (q (q (q (w 0x2e6c0eb84ee8283 0x16fc2d085a31426 0xaba105c65f0a82 0x16fc2fe88ab1692) (w 0x82c2f142458a82 0x82e07c85bf0cbe 0x2c6c5cd814109dd 0x18c431684630b52)) (q (w 0x13ba0a0c5410b7e 0x1ffa173cb9b039e 0x11dc2318b1b0c4e 0xabc5cd85a916d2) (w 0x15042df8141056e 0x50610580f90f32 0x123e2ff84630c65 0x16c40df8143052d))) (q (q (w 0xb9c10c821d01fa 0x23403a80a10136 0x12e43ff811b0ec6 0x1e64222861b08ee) (w 0x123c58d86631086 0x13b22f2c5bf0a82 0x179431985a9134e 0x2c6a2f2c5410b7e)) (q (w 0x7f4087858101ea 0x9ac30dc1f303f6 0x2e6c2d185b10286 0xf642f282b7055e) (w 0x120c3cc85410b7e 0x198c421865510da 0x97c03480588bcb 0xeac078811705de))))) (q (q (q (q (w 0x320443a83a7075e 0x13bc01b870101d2 0x2c6c3cc8b9b09da 0xde2df8541091e) (w 0x6fc2b681f30b01 0x15b60a1826b1346 0x5f403480570021 0x2c94436401187b2)) (q (w 0x320401c84f08c3f 0x9ac15d861f0a82 0x1ffc2b681b30022 0x16c4268863308ee) (w 0x2c6c01b85a30b52 0x15042df83d9091e 0x179405c84830f32 0x198c421865510da))) (q (q (w 0x168c30d81e08023 0xadc1578b9b0286 0x179405c80110c4a 0x1fac3cc85410b7e) (w 0x4607c820b0282 0x443dc88e50f49 0xde16381a48023 0x16a43008af5037d)) (q (w 0x1dcc12287ee8073 0x5060a1811681f3 0x1b420d2c3bf0135 0xed425d41e18286) (w 0x91613b80ec8417 0x48a1dfc60109b5 0x48e319854f0286 0xc1fd800107f9)))) (q (q (q (w 0xe253815c8003 0xabc31783bf0c61 0x136e0b986ae877f 0x321dfc46f077d) (w 0x2041c3454f8ae2 0x153418184770792 0x15c609982408adb 0x130211bc0cf046d)) (q (w 0xb5425c45e5892a 0x136e2ed84da8c37 0xa5c05a844107e1 0x293a05ac23312ca) (w 0x34c3fe429785ee 0x11061168a2287e3 0x2f8a30fc27311ad 0x9cc56b46258b72))) (q (q (w 0x18a632b8ae08c4f 0x2eba32bc51f12b9 0x4bc36646af84e6 0x1b463328b988d9b) (w 0x1d4a370c5c70e15 0x176c57a46ff8cc6 0xfd60e383f48e03 0x242a383c5d712c5)) (q (w 0x1954310470b8bba 0xefe2df83be8c43 0x326a11fc23f0db1 0x6d417f475385d2) (w 0xbfe2d686e8836b 0x48a297c2730a5d 0x2adc4c541238b7e 0x1b362df86cc8dd3)))))) (q (q (q (q (q (w 0x48a101c0c30405 0x11ec3684123855e 0x4432f84ea8da3 0x18c4300861c89d7) (w 0x6fa3b8c2af0c5e 0x48c2d486010152 0x13ae65884ea8247 0x3a23bbc5d1125d)) (q (w 0x2e923c8cc45091a 0x16b413547958402 0x125416245ad8b42 0x9cc2758508858b) (w 0x4627587eb0022 0x111417b86170c65 0x1fac45c80108a13 0x1a41a1401189d6))) (q (q (w 0x50c510843289d7 0x2804622867e8c2f 0x22aa33fc26f01d2 0x3d4089479794da) (w 0x69604681a48fa3 0x1eca3f4c2af11e5 0x1fee48f87b10a3a 0xf64481850907f5)) (q (w 0x1ebc290883c8a13 0x1ef4290885c8ffb 0x144c2cd862c900f 0x1d2412f85490df6) (w 0x17f432a84010ac6 0xb544cb462d8bb6 0x12ec31e86431892 0x254c025838b0726)))) (q (q (q (w 0x1bee1ec8483082a 0x1422684470ea5 0x20561ec84150096 0xf6424189530df6) (w 0x205c63986ac902f 0x1fec27c800b1096 0x20ce00880070e3e 0x205c426cc730f5d)) (q (w 0x1c5441985230f6a 0x1c34137871f0c5a 0x1c3fd84f90016 0x148c473462d8022) (w 0x18b413f82390fc6 0x18b600880070bbe 0x1b943b0848f14e1 0x2e3c2688b9b03ae))) (q (q (w 0x1ba2419c5bf0a82 0x120c4a98ca30726 0x215e31985ef07b2 0x16fc3728761190d) (w 0x2eac1fc485f89a2 0x75c0ec89030172 0x2e3c1ec826f1736 0x16fc26884ed05ee)) (q (w 0x29c20ecc62d0a82 0x21d62d085ff0dca 0x19ae2a085bf0cd5 0x5d44bb83330b01) (w 0x6fc2b381af0a22 0x92c33585a10c02 0xbdc0ec827f0c9e 0xf642688b8f09da))))) (q (q (q (q (w 0x44003870d0bbe 0x5d631685410b7e 0x17f432a86211425 0x1c316870d03b3) (w 0x31cc3fe43338022 0x2c3e68855102e 0x22b3c011000e 0x7fc31e858d1892)) (q (w 0x1bec439804b09f6 0x1c1ec848312a6 0x1ed4473884d0003 0xccc40385670a42) (w 0x18b426a800b04de 0xcce008800702ea 0x1c3f2852111cd 0xccc13f80110472))) (q (q (w 0x5d600885df02ea 0xcce2418ab7102d 0x16fc222862312cd 0x188e1dd8c1a8acf) (w 0xfec002802d19a1 0x166c43e844507f2 0x12c5a089cf03f2 0x105420982e9062e)) (q (w 0x100427c870d07b2 0x19545dc847b0ac6 0x4400387fb0bfa 0x2afc291815c800b) (w 0x1435686290926 0x158c5dc85d31912 0x1c3fd85fd0caa 0x148c3f140058022)))) (q (q (q (w 0x22e438f46298f4a 0x2adc17488170c52 0xf64356848312a6 0x4400387fb09f2) (w 0x1c002871518e6 0x263c41940058022 0x13442a085bf05ce 0x18a64198655000a)) (q (w 0x18a40eb85a10cd5 0xbdc5c783d91736 0x15042df84d109da 0x16840d74629800a) (w 0xab4222853316d2 0x13b417b872d07f2 0x6be2a085bf09a2 0xad4335876110e9))) (q (q (w 0xbdc31481af0caa 0x1c341ec84d109da 0x15042df8011000e 0xdac65f41af800a) (w 0x104c25b80a70096 0xbdc217847b082a 0x11141fd83f9005a 0x6bc3fe88070c72)) (q (w 0x1354008800707b2 0x17fc42f41af800a 0x75c33588570b42 0x11145c784f90382) (w 0x134427682f707f2 0xf6400285410b7e 0xad434e442f835e 0x2adc20a804b0ea6))))))) (q (q (q (q (q (q (w 0x120c4a98a5d089a 0xf641fc844509f2 0x123c0d4885e8a67 0x2e40ba8533056a) (w 0x6bc27682f71206 0x16fc268842f1736 0x1f32217c0050a82 0x1c1c984fb102a)) (q (w 0x16c413242e985d2 0x75c33543938b46 0x13b42778b9b05ee 0x15042df82ff0726) (w 0x1f9429087a48a67 0x190c15d85330c5b 0x254c002817505d2 0x10bc3fe8483156e))) (q (q (w 0x441ec81af000e 0x2e4127850885d3 0x84427685a30db2 0x15042df81750e1a) (w 0xba40088007000a 0xbdc15a866a849f 0x140ba82ff049e 0x1c21787fd0906)) (q (w 0xba400883d9035e 0x44003842f0c5a 0x4dc290815c835f 0x15f422d846b0ad2) (w 0x150440383cf0c72 0x116c19f424f8cc6 0x1e3443a857d16ca 0x18a42768303079e)))) (q (q (q (w 0x44003824f09a2 0x198c00285410b7e 0x75c5cd424f835e 0x452174c4d1171e) (w 0x6fc1d582bb051a 0x7dc2b983af05b6 0x1bfc2be820703a2 0x16fc38682e9079e)) (q (w 0xa6431b86630a82 0xf3c60986fe851b 0x93c396828d055a 0x142a081af0cc6) (w 0x44003870d07b2 0x6be0058332800b 0x3c41fe80b9020d 0xe1c182835905ee))) (q (q (w 0x15241e38477010e 0x3d435f848e820f 0x41c43a833f08c6 0x11ec15783610a92) (w 0x1e8418b832b0826 0x1e1440587010a26 0x140b685db07b2 0x93e0b6822a820f)) (q (w 0xadc24786cb0c65 0x29d4002824f0a92 0x4bc002816d0dbe 0x41e08385a90b36) (w 0x129c26b89730e35 0x158c5dc82c7139e 0xa362fe86550802 0x174c146812b0a25))))) (q (q (q (q (w 0x41c00287ef0ac6 0x6fc2a4898e85d3 0x10045ef82c709ae 0x41c00287ef0caa) (w 0x41e174812f0b46 0xb1e429851d10b9 0x4dc123854716f5 0x1882174c51d09be)) (q (w 0xba40da81d30f16 0x312448183fb088a 0x175c16686db000e 0x1054209804b094e) (w 0xf6432a8a9508f6 0x14743e641b58022 0x31e400341d38f96 0xb1c0da87e30022))) (q (q (w 0x44003810703a6 0x6d6459883c820f 0x1e41158273121d 0x5b427c81af0f0e) (w 0x9ac15d86428457 0x145c28a85b10aae 0x120c2ed8953062e 0x5b41ec87c9058f)) (q (w 0x6bc3f0422b8456 0x1411587bf09f2 0x1a9400241af820e 0x6be0d7822b8cc6) (w 0x147442a88171079 0x1c0d781d30016 0x20ea174c011020e 0x2c424884b0002)))) (q (q (q (w 0x1c0d781d305d2 0x61158011020e 0x1052083c24f0fdd 0x1f8424189531976) (w 0x240c12780bb017a 0xbdc05483d9020e 0xa342df854109da 0x41e00284d10d9a)) (q (w 0x1b34083824f0f7d 0x400284d10152 0x15042378804820f 0x1408386630d9a) (w 0x9e409141078002 0x13b417b83f9088a 0x15042df83d90152 0xe4a091c0050d9a))) (q (q (w 0xbdc33541af84e6 0x50c164809d055e 0xf6409185a9035e 0x27600080050d9a) (w 0xfe422286390fdd 0x3e2091c00107b2 0x13b42d187ef0caa 0x15042df812305ee)) (q (w 0x161a04ec09d0002 0x3e6171820712fa 0x31241fd855b07f9 0x1bec55b84150096) (w 0x13541ec848312a6 0x91c09882108247 0x14241fe829905ee 0x6be2a085bf07b2)))))) (q (q (q (q (q (w 0x12108c4fb0825 0x48c3f04205840a 0x27400081af040a 0x187c29787448247) (w 0x254c27d86430576 0x1f24241800707b2 0x41c3e6814d013a 0x42a081230022)) (q (w 0x4609187bf000a 0x1b3437f8217077d 0x1400080110cc6 0x45c080048003) (w 0x1e2c28e878e8003 0x1e842b18a18800b 0x1b72008c12b025e 0xfa44e5409d8272))) (q (q (w 0x91c09f87da820f 0x10b4209412399b2 0x4fe37986f7181a 0x5720a6c04502c9) (w 0x99a0b2c45f08e2 0x2bca0d7c12d0256 0x23408b42058412 0x24da127c49f0457)) (q (w 0xe7c050427989a2 0x6fa146c08d022e 0x129c00741f583ea 0xbfe1fa84e485d3) (w 0xaec2ab887b04d5 0xb1c2c588790c7a 0x202a163c5db0906 0x48a199c2f505e2)))) (q (q (q (w 0x90a091c2bf05aa 0x5b41634361844a 0xefe2db89da8727 0xb8c16e82bd15e1) (w 0x10b631088f287eb 0x10be22f8471001d 0x30222fc3df0829 0x2c33480c18d12)) (q (w 0x33941f0841488e3 0x280c20943e188e2 0x4f6139813c89bf 0x137e43c84df0c85) (w 0x139606380d70e85 0x7204dc0890135 0x1ea21d0c3770742 0x119c45e45098532))) (q (q (w 0x280411d44678cc6 0x277c0bf423b84e6 0x20ec29b81390a5f 0x292a299cb690c56) (w 0x170404e87a90172 0x1ea438482468ab7 0x16fc5c7458b8272 0x91c1138a908c53)) (q (w 0xf5c2c78a0e8c5b 0x43c49a81168cd7 0x160a146c08b051a 0x160e1cf854903a2) (w 0x14ca344c5ff16d1 0x14ce2e0855b0b56 0x14dc20682f70ef5 0xa6431786310b56))))) (q (q (q (q (w 0x170404e80b90a66 0x222c2c18942881b 0x2ee2299c5690bae 0xd9c179455b8926) (w 0x1a760ea87488b07 0xb457880470ced 0x91c2c98225044e 0x4e454b817f0f52)) (q (w 0xfa45bb46778a46 0x1b5a352c40901ce 0xdb425c8a91088a 0x14dc29746bf8002) (w 0x170431788830532 0x1422297c5fd0272 0x11c05386bf1522 0x27405c866b082a))) (q (q (w 0x41b684b9088a 0x29e09c85230b82 0xa284cba90d49 0x2d141668a9517aa) (w 0x1422335c7bd0f4a 0x14bc04e87a10172 0x19ac29184750b82 0x14be06c8508813b)) (q (w 0x1efc29982e91529 0x170431789610ede 0xba623a8b450bfa 0x27417489610fad) (w 0x17040698508813b 0x19da174c4750ed6 0x1bb41f0453385b2 0x324409189a887c3)))) (q (q (q (w 0x25ac0c7804507c2 0x148c09c80a70a66 0x2adc5dd800105d2 0x237c28440a78906) (w 0x11d42e089610ede 0x276000809d014e 0x170406984750a11 0x274091c78b014f)) (q (w 0x103429787c8813b 0x1ab423a87870b82 0x27604e87af1076 0x27423a89b516d1) (w 0x103610c81be813b 0x3282297c14d0311 0x89c43f802d008e 0x4e40bf82470b26))) (q (q (w 0x2455145338f52 0xb7425d836d18a6 0x120c171820f042a 0x36413786d88c5f) (w 0x19de63e84568cd7 0x4e40bf862d0f51 0x2600484ba8c5b 0x25ac0c7804507c1)) (q (w 0x1c0a1f0c139190a 0x19dc25c84b70236 0x1a9600580010c16 0x11d43d085c10a11) (w 0x1afe32a86ad81a6 0x1cdc0c486bb0299 0x1ba42af8135119a 0x2b409d8cd4829b)))))))) (q (q (q (q (q (q (w 0x133428085950312 0xb5c16a8533029a 0xafc20a84130096 0xb4c664813e815b) (w 0xafc291862f0506 0x142209dc4bb0972 0x1dcc284413f8ede 0x4fe46f813f1172)) (q (w 0x2b425c84450276 0x2ae42fb890903fe 0x104c20a804b0d7e 0x170400086a507be) (w 0xba429184b3013a 0x2adc43340ad8016 0x162426686e88277 0xdc4271814d826a))) (q (q (w 0x13a2169c375156a 0xdbc1b584e3029a 0x2b435f82d3096e 0x195409d82e90a46) (w 0x4fa056c4b3013a 0x1c443958af107c2 0x12dc22284570e1e 0x148c2e080010c16)) (q (w 0xd3c1a3813b05d2 0x27432a86ad1572 0x254a09fc0ad0966 0x4fc1c5838f114a) (w 0x27432a80ad0d5a 0x120c35f40ad8966 0x276259809d015a 0x2b625c868f096d)))) (q (q (q (w 0x2204ec09d0245 0x7c42af40098906 0x12c3a941238c7a 0x101a09fc413082a) (w 0xc1c23a814d81a6 0x1660bb805885a7 0xa3204ec2d30139 0x9bc11f428d8432)) (q (w 0x219c200885485a7 0xd3e03c8342868f 0x57c1c5c773014d 0xc1c60b409d813a) (w 0x111414c80f882bf 0x17f431c86551426 0x14c43f340f98a82 0xdec1bb84ec87c3))) (q (q (w 0x115e00b82f2882b 0x29a271c3e7133d 0x276233809d0f0e 0x119e1de83c7002d) (w 0x1b4a274c495026d 0x5dc1354501994e 0x1f3c44988208a67 0x26ac4df8445089e)) (q (w 0x14b4293834710c6 0x16a455e43479062 0x126442a865d1772 0xb341a345c190ce) (w 0x20c443385c1107e 0x17744678776868f 0xd1e1a387e68b83 0x140a317c9bf0f9d))))) (q (q (q (q (w 0x12b41f0468f8a42 0x9bc3e789bf10c6 0xf863f3852d0a4e 0x107c38583170331) (w 0xf84256852b0a52 0x20c43f38867068e 0x149c137862e8333 0x31d412c43478a5a)) (q (w 0x17742948ccd0f9e 0x10821a3c863068e 0x177413285b308f6 0x14b44ca86370276) (w 0x64408b43e18a52 0x198c38e85b30746 0xfea0c8c5dd1146 0x46c10a85951376))) (q (q (w 0x2b94213875f07ae 0x111423b8017065a 0x1c8404180cf0212 0x14c157843302fa) (w 0x14ac296879303f6 0x255c63088210bba 0xe8e08d86448107 0x20c1a685b30841)) (q (w 0x20fc089811701e2 0x18fc23d82bb0322 0x23bc13987cf156e 0x14b41a383e104de) (w 0x20e3f385dd0a52 0x6620c8cb3705dd 0x3202041c8310106 0x6cc1ab83c70ae6)))) (q (q (q (w 0x19c466d84708333 0x199442243478016 0x125422c84c087c3 0xa3c10e81be88e3) (w 0x93c0468111023e 0x912088c3c10eda 0x15c0bc411f80f2 0x1f1a122c5130a22)) (q (w 0x1cca127c7c50002 0x1e0c295c09d0002 0x14b600f80150036 0x5c17788411539) (w 0x108a2cac01d0042 0x4285462f8bba 0x16bc28d467195f6 0x1a962ea8aa08a37))) (q (q (w 0x2952356c597111d 0x118427146bb8b42 0xf4c10e80a289c7 0xd340c982648d7f) (w 0x1eda0c9c5dd0286 0x1d32365c5d50932 0x15c33d46cd80ea 0xa9c2b8405790d2)) (q (w 0x1b5e22483548ae3 0x2da36cc20d0e05 0x1cca36ec3ed046a 0x1bee222844f0dfa) (w 0x1f72322c6450045 0x94a37ec7df0002 0x1c2611c829911be 0x1744133817707e1)))))) (q (q (q (q (q (w 0x167c3bb470b84ee 0x2cc470470b8e16 0x9dc38580e88167 0x9dc5b888268e17) (w 0x120c09288288e1b 0x9dc241893308f6 0x99c0fc8c56824b 0x1ad40d6859f04ca)) (q (w 0x1ad613b85d10cca 0x19644e08c631051 0x9dc09287770bda 0x1c2c35a881b0e1a) (w 0x174417585e8824b 0x49440c870b04ee 0xddc63f411f823e 0x1bc199412586ae))) (q (q (w 0x9cc0b6819d0c4e 0x27440d413d827a 0x4bc28b42eb8002 0x176419383338256) (w 0x2d740c843778f06 0xc9c2ec8c2b0676 0x1f1c04e824e8323 0x1c2e48d8b4a8d6b)) (q (w 0x2d2a386c2770e7d 0x9dc0d7470f8b72 0x5400f873f0ba2 0x18a20d7c7990036) (w 0x9bc49046298a82 0x1c6e13989208e23 0x1dbc46f85c904ad 0x4a409682990546)))) (q (q (q (w 0x6c00f80150e66 0xaec641873e8e3b 0x106e20d848a8e43 0x18d2245c4990d49) (w 0xaf415f861306ea 0x28ec2f88927167e 0x1c7413c87270022 0x7c1bb80070e66)) (q (w 0x1de4094801b002a 0x9cc39f42798f26 0x148c31ac76b0e32 0x1a9600d8015003e) (w 0x54096801f0e41 0xc8238cc12b0036 0x1e3c13c86a51476 0xdda13cc78f0e32))) (q (q (w 0x155c13c879d0a56 0x1e3c00d8015003e 0x144c2ed873e84f3 0x4ac00d8015003e) (w 0x9e613c878f025e 0x1a9662f826f0e7d 0x7c00d8129025a 0x5fc3a24719802a)) (q (w 0x1c8c30a858d0e32 0x1a1c2038079088a 0x1c9c1f9871d0822 0x13e40978129126e) (w 0x6c295879d04f2 0x18d238cc015003e 0x6c00a801f0272 0x1c84352876e8e43))))) (w 0x133438c82f709ce 0x4b449b8727000a 0x9e427c812f0252 0x1600d8015003e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,9408843893572164190248),(2,959356340760682583),(3,66527433515093),(4,572010484829118496),(5,67),(6,1071983720276615343),(7,981897982156111924),(8,15503483006),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(23,262473513614020486333089488900),(26,13221953669),(27,140200551743650),(28,76473819464162811703558306),(33,1099004218327802020),(35,3837314625581896466439),(36,76473782561670216290795552),(42,9408668240540165546146),(43,140203236565127),(44,8523287575394876719239),(48,1135026966690889852),(54,69827377856572),(65,876630),(71,9408839378975273009287),(72,6863013048721104756898),(75,13959831623),(76,98967322140813),(77,936828446482432135),(78,139102516093015),(82,16912449588),(83,16980287650),(84,1139536614974136489),(86,12396648918379894784076),(87,139100301295668),(89,616568497541970713639367663713),(90,41543324348218522390642658449754120375),(95,119860593524918),(96,1747442836317552644),(102,9002970490152766840979),(111,118211795656837),(119,109412279713926),(123,120408469831827),(124,1148557008569114656),(131,117109934948499),(136,8302034746096900776072),(143,136903426236500),(144,756686111057674280),(145,110621398517228527652814911),(146,76775497444672370961154222),(147,55528894382125),(155,1035947774888738918),(157,17046528094),(158,1040432130579267746),(159,262474119405294048980687765580),(160,999899734134243470),(161,105015642783906),(164,140203236565207),(166,14765695172),(170,810742502202318980),(171,1026915284316102788),(172,1026919682362613892),(174,981897982156013608),(175,125908377272489),(177,1841997539046645766),(178,9335047913926496157736),(186,1139512421825306709),(188,819750800968704134),(189,21104030009139818081447655068085469228),(190,1035923583082487942),(191,454896551270432809),(197,77078356129417375983788128),(200,8523364151436378431650),(201,64986515114355347831464098),(202,572010485164728400),(204,1144040762948034725),(210,113809185407112),(211,125359158239381),(212,1112492474403037332),(214,140754200461495),(215,1335416),(216,68726255484973),(218,8486529217774857560160),(219,572025878663045180),(221,50583374045252),(222,136903493566660),(223,102266259734690),(226,68725651152941),(233,8486529193585601749044),(234,140753461969069),(236,1148557008569819298),(238,1117016417478754424),(240,1040432681274671266),(241,9334899274795613192337),(250,860289795288826018),(255,69826371084375),(257,14899970195),(258,69822142816288),(261,436900846203306001),(264,4095650118955552137298),(265,2150158271677774314969489413120046),(272,1103503969262198971),(276,67623992074276),(277,122059683774609),(279,1148517422460141730),(283,120958896709765),(285,127005875314850),(287,9076897063741529956500),(290,74357719596934550942761128),(295,1139528367697461300),(296,828761848916770978),(300,1107989974287311029),(301,1148555359436914863),(302,136349240860792),(304,104465954168998),(305,9076653871010986516646),(308,69827377741886),(316,10939736166),(321,1819512527668027438),(322,15101116585),(323,563000534983155748),(324,37782953708079374922121269),(326,76775054650748760080130184),(329,9076897086833086128283),(330,139654688350334),(331,887255859863134228),(334,12215148678),(341,103915996954786),(342,1139514621721690274),(343,139100905914530),(344,68725651431484),(345,69218234859624297375694901),(352,756685010942083112),(354,1117016417612955768),(355,8523220012053610373207),(360,32040223973969267557703684),(361,1108019661034135700),(367,101167352037439),(370,140200014921894),(371,73753182891143742128267432),(372,139102516477992),(373,1139533859148005463),(374,1121517267924459668),(375,887298196832829572),(376,896305396087570564),(377,950348591616016516),(378,124804368744580),(382,1459212463857246212),(383,2515276312909971341079932716826660),(393,1031448573777313925),(394,1026937276964839556),(397,68723436593188),(399,1468220762757849127),(400,89618654216292),(408,1035945575865442438),(409,135255433986211),(412,16711983287),(415,1076487319165960318),(419,309517049787010546424902369284),(420,1067478470241157318),(422,968378385771675814),(423,13960265897),(424,1148556458747240655),(426,15053020595190753755202),(428,923326993851793540),(430,932334193106534532),(432,32989308690452),(433,986377388634980484),(434,15100272733),(435,119860593524899),(438,53332622811168),(443,15503482966),(448,1153061709118496958),(453,16980287670),(456,1076417492459233350),(457,8523220013702877814871),(458,38387453479846891496267846),(460,968383332164452484),(461,125908847091925),(464,1076480171736342663),(465,53330340814865),(466,135254830145749),(475,436895898266763281),(479,16980582631),(493,572024229798355023),(496,1157563659410440288),(497,1751951388109856789),(504,10000318548),(506,14905541226988136898592),(512,140204712976574),(515,120960574849172),(518,837766849014022289),(519,1130537661654278292),(522,1099004218328096973),(523,810733154071511092),(524,1107986125593821247),(525,262472306053458114634320543810),(526,140202431144134),(527,14899929286),(530,17114521735),(534,9445881522746249633954),(535,9335047913926496256052),(536,1139548160047980764),(537,999899734268543138),(539,74357940935342691024781490),(541,311992929939422362203222278210),(544,125906363785349),(554,16912310325),(555,65894242622850079749456006),(559,51683154124822),(563,14631444613),(568,123709756711120),(581,1148557009174143191),(582,123155302629472),(583,1139544861982810300),(615,99515802632276),(617,15436906723),(619,102266461036706),(620,37782953708079925550268453),(621,127005875388591),(622,4021863141561068118101),(623,609136323133165828765366542398),(625,17114554581),(626,1008923424519667808),(628,8486515706431924699238),(629,13960265863),(632,129757741613220),(635,12080021544),(639,69827176136751),(640,2515281265576933626857288125284398),(644,1098999269652971668),(645,981901280825409620),(646,1135011022027194523),(647,131404995559591),(650,130857387475110),(652,1134989028707303548),(653,9076870067984168173734),(658,9335043388883439091857),(661,9334710100518767632471),(662,139102583545977),(663,727940178934465571109608914953),(664,140204712902839),(665,9076838520244908998791),(666,53330475032593),(668,68726255427661),(670,1639370194458083372),(671,1135000024628928636),(679,1148544913941913775),(681,69827377741871),(682,1135037413527748780),(685,9445881521098727366875),(687,1648378493358686254),(688,1648386740299874350),(691,77682818994189795821527122),(694,139103590523025),(696,562979093835259945),(697,1144045712428351662),(699,110016861721360227189096492),(701,123709488275664),(705,65894242622850078675615876),(709,66498778860209895488528425),(714,8302016736099391078562),(726,138001461469350),(736,136903627686071),(752,113260906021007),(754,123709823869136),(755,136904298651829),(757,140204444541154),(758,17181909176),(764,69825297096763),(765,32040223973969267557703701),(770,1148555905367113890),(772,12349415572),(775,572025878663061566),(779,999899734134243473),(781,436900847075975229),(782,1139541010336301218),(783,104465886945415),(784,1148557005885464738),(785,15101296847),(786,140754200355045),(787,100616656683143),(788,139103724937380),(790,257522056647699677509469937670),(791,118211594469559),(792,1153060608667254972),(794,734167012603887656),(796,140204712960220),(802,44131105681782115089588256),(806,123709890871443),(807,1139536614974202029),(811,463926291520200745),(819,1745041),(820,1751936540138848260),(821,9076897079684448559266),(822,14942159958721828036612),(823,9445881518899099697314),(824,9335034403677772824780),(825,1121526064957112516),(826,1751958533056086060),(827,307041169708493863709275947074),(828,3318039),(829,140203236565158),(830,945855437886095507),(831,136351724249208),(832,15369609380),(833,9335065932723052249140),(834,123706400235605),(835,1035945575193837702),(836,1153060608197492955),(837,1121496924073304226),(838,3136216737647807332357),(839,4464607518428148318249),(840,2039977),(841,1040457422433869993),(842,572025878663045173),(843,1148555359906676919),(844,609126650177158998776142250116),(845,139104663568468),(846,77380661366784932395278498),(847,32947139744644019507281964),(848,302090316577803481804960055340),(849,3350817),(851,17114579131),(852,68726725238869),(853,17114603742),(854,1153060609405583580),(855,100617126486151),(856,1099008066954502340),(857,123153758814260),(858,1139528365549494324),(859,1153045213625245893),(861,16846086342),(862,631419242512218195991316447394),(863,95117487734920),(864,1783483730447679532),(865,120958896726156),(866,1819512527466643500),(867,1842030525603495980),(868,14352044320389790793794),(869,1148557008301646014),(870,98965240840208),(872,16711950431),(873,37480611392548597437677612),(874,9076838540037124972679),(875,1010196854899879905402200621122),(876,262470492148165809932798926895),(877,9445881522749001294014),(878,968374535534575763),(879,15503843494),(880,125909249466501),(881,3252549),(882,135255434215631),(883,3318085),(884,4686022489958167199788),(885,9408979018605227597986),(886,468400752277233669),(887,138550881722492),(888,1121497474365390900),(889,3318087),(891,14942340130748496445506),(892,140202833838287),(893,4361203391989789400602839052197981),(894,139102583947446),(895,139103590686896),(896,127008761110703),(897,32039854998555396720312336),(898,3318097),(899,77078245444448234050519202),(900,9002839869819445739581),(901,17114800343),(902,1121498021839814788),(903,17114800357),(904,118209782390947),(905,1139531666433941652),(906,9371972902526926135401),(907,224851671531526),(909,118209782292643),(910,89618586959933),(911,8412526037911579992116),(912,89616976093221),(913,756685010740740136),(915,1026900988382969956),(916,9445868003702574022860),(920,274854729019115366590001463342),(921,954843394345042004),(922,105015844151461),(924,1134987379439861884),(925,1143994578694602878),(926,963850593599782998),(927,100065357119620),(928,1035908187637710950),(929,1008886589873487968),(930,810728206269186100),(931,1139515171947372727),(932,1148522920622260386),(936,17114521813),(944,1139544861513105613),(948,544996034964398118),(952,9445872510600199127202),(954,1148517422661386385),(955,16712106167),(958,140752589652175),(960,1121527164602957921),(964,1153060607123661005),(966,140204712960181),(968,15033892960),(970,16040837295),(971,77380661434362020106969276),(973,544994935452770340),(975,968382783885336742),(980,3837377668281373466665),(993,15503990919),(1000,14899962046),(1004,9408979010355669147810),(1012,1153060606586503330),(1016,1040453574143000708),(1017,2150098844208105591415721020260358),(1019,125908377272456),(1021,1035953269896061033),(1023,1117012568181407864),(1024,9408668240540568223906),(1025,15369773189),(1027,9371981909726180876393),(1028,1040455772025577638),(1031,1116972980930379896),(1033,1153052361860325581),(1041,115461003051155),(1056,8043748802220791185540),(1072,125909182636167),(1074,118209782120595),(1076,140203236565190),(1080,463924093772251215),(1081,51682885672982),(1083,468430992672694351),(1085,130857387319462),(1086,633901773896676362166604251298),(1087,51682885394454),(1088,1148557009912430812),(1091,32040297616812779986280454),(1092,15101255887),(1094,1067469668241670228),(1096,495453140528439366),(1099,140754200477909),(1101,140200082071730),(1102,1139544861513105604),(1103,31435797989182994966487072),(1104,15503909074),(1105,135255031472338),(1108,139102516822221),(1109,9445881522748867313852),(1110,120960574963893),(1111,572025877991931983),(1112,14899929223),(1114,4649056922773817245740),(1116,16980041909),(1117,120960574922900),(1118,17181712604),(1119,136905640345652),(1120,1116974629257904180),(1122,1143996227424780340),(1123,262470492037476332793191841836),(1124,9408965512753544028350),(1125,9076626847213796270215),(1126,468429889603969032),(1127,135256373649606),(1128,136903627571335),(1129,68725181653069),(1130,1148522370933645490),(1132,959359089606967336),(1134,17114521810),(1135,9999908916),(1137,1026937276561793160),(1138,16980582583),(1139,12415565864),(1141,13758939272),(1142,9187519006129790566568),(1144,1153060607593390268),(1145,140754468577468),(1146,135254360342663),(1149,123709689569415),(1150,135254360244403),(1153,47834460618772),(1154,76473561164703735578198178),(1155,15101255878),(1156,69825498669118),(1158,1139534415481462938),(1160,8389492795),(1161,46733808001044),(1164,1144045712428294318),(1167,1035953266741813289),(1169,454896551270359060),(1170,14295867540),(1171,69827377725500),(1172,1212561),(1173,16711622708),(1174,136903426252884),(1176,12349415557),(1179,125909249728676),(1180,74357940935341591244529842),(1181,13758922888),(1182,14295867528),(1183,68725651243059),(1185,9445881522749001547998),(1187,2150190453584585897409895756611588),(1188,436900846270783557),(1189,9002970490152766119957),(1192,554002134774620196),(1193,572010484829143110),(1194,53332488618001),(1195,16980336855),(1199,69521130771161211678630024),(1202,75566866777478066511241399),(1205,3837377660034230853670),(1207,69827377856604),(1208,4021858607171692167176),(1211,833265998501306502),(1212,68723033899040),(1213,16510574807),(1216,68727664771125),(1217,69827377725493),(1218,123709823836368),(1220,572010484829167686),(1222,563017029335531597),(1224,81919790981188),(1229,563000536661000252),(1230,141303955308668),(1232,9002839869819446468756),(1236,69825297104947),(1237,16912310364),(1238,136901480038463),(1239,1148553160883396798),(1240,122602056810528),(1241,1139534415213011140),(1244,9445881522749001547966),(1246,572010485164728352),(1247,68727664902197),(1248,1157562009875103927),(1249,936845491127328910),(1250,563000534983155732),(1251,936843839980814476),(1252,9371909852130196578344),(1253,115460667506835),(1254,14295687315),(1256,136905708183736),(1257,13960249477),(1258,563017030140862524),(1259,16980287698),(1260,16980582615),(1262,12751888526),(1264,1507473),(1266,1153061707843215536),(1268,990895283725566097),(1270,135254360244371),(1271,118210789040275),(1272,9076694401758298259591),(1274,314470321470415540720478142508),(1275,130857387729111),(1278,17181712591),(1279,140752589553869),(1280,1507461),(1282,9335178535360133562461),(1283,136904701681848),(1286,1040432681274720431),(1288,1108012517093662791),(1289,1153060609606852796),(1290,1108012517093875847),(1291,117112082825397),(1293,140202833797318),(1299,135252212621487),(1302,1040435979876753589),(1303,127007552766087),(1304,122058140213423),(1306,468430992873930790),(1307,15101116552),(1308,134155788370125),(1309,69827377872958),(1310,4464575992129231691817),(1312,17114259637),(1313,9261364533069014925476),(1318,743151119899574340),(1321,752191854459879465),(1323,77078097870495646521802942),(1324,14429888659),(1326,53332421550148),(1327,572010485097603104),(1328,140204712845502),(1329,9445881522747390746814),(1330,454892702778163205),(1333,139102516822197),(1335,1117010918779699320),(1336,1144034165945630846),(1338,140204712976567),(1339,16912310332),(1341,8389484636),(1342,14430101702),(1343,8389361723),(1345,68725986992195),(1346,69825296998447),(1350,127008492937429),(1353,1148557009711120606),(1354,1153061709319749815),(1356,1148557008100319422),(1358,15101116612),(1365,3837386691975785865248),(1366,1153061709319692471),(1367,1135029716073300092),(1368,1153061707843240112),(1369,486445941273698372),(1372,8523595835),(1373,572025879535558743),(1374,140203236540631),(1377,572024229395554336),(1378,69827377455136),(1379,122609976393854),(1380,108312969494662),(1382,1148555359436914878),(1383,15503909077),(1384,1148557009576755388),(1386,9003002017000365523125),(1388,29140078370836),(1389,14430027871),(1398,269902968788186869195566759980),(1399,1148553160413692070),(1400,1819512527466668073),(1404,140204712566957),(1405,981902380337037398),(1407,68725584339004),(1409,140203236507863),(1410,9408947493957323702462),(1411,118211594346631),(1412,140202162667718),(1413,2576128491365168170659189658861612),(1414,50583642480708),(1417,468430992873914404),(1418,382845004546236437),(1420,127008023117960),(1421,136354073288824),(1422,1148554809681100897),(1424,122408425186410819356295234),(1425,1004420928631717972),(1427,1135007168165814357),(1428,114362967720069),(1429,15503966423),(1430,135254360342735),(1431,1026937276561686660),(1432,42041825443638678169279933591151755396),(1433,74357461319984127709347974),(1435,13960265861),(1436,1026937277233332422),(1438,68727664844845),(1439,69827377872990),(1440,140203236311206),(1441,990904630581035153),(1443,114360954527884),(1446,68722698330144),(1447,4021863141561068068946),(1448,3837386693622704234528),(1449,4021840609817492029444),(1450,269901155104287026273338302525),(1451,1148553160413692102),(1454,1108003719927357575),(1455,999912377309855878),(1458,9335178535360133865692),(1459,122601385640006),(1461,756689958543065128),(1462,1040432681274720391),(1463,1153047412648550576),(1466,17114800312),(1467,950348591616041092),(1468,6198763614035793461288),(1473,604183654732200676539210301572),(1474,7859159753297432559764),(1475,1099004218327867565),(1476,92368977051688),(1478,136901480038575),(1480,135254360367302),(1481,563003285574426644),(1482,140753327890608),(1483,68725651120160),(1484,17181712606),(1485,73753182891143742128226472),(1486,1098999269653364869),(1487,1121517267790217349),(1488,1507349),(1489,1121520017173348560),(1491,16980287621),(1492,14765695109),(1496,1187973),(1498,140203236540623),(1499,9003038029852519579796),(1500,1153061709118496990),(1502,133),(1503,130857387704535),(1504,136351657132180),(1505,1153061707440578750),(1506,563003285440069692),(1508,17114603728),(1509,125908377288852),(1510,127008023134406),(1515,1139548160517644476),(1517,15101296855),(1518,136905708437673),(1521,140754200461543),(1522,123153825849411),(1523,1098995421161300116),(1525,12349243537),(1526,140754200477925),(1527,1013427027905642644),(1529,136905574064343),(1533,1745032),(1534,139102651064525),(1535,16980304085),(1537,108307734503444),(1538,14430101639),(1539,1212551),(1540,15101255815),(1543,123709958095053),(1544,15369674899),(1546,125908847075476),(1548,9445804952206936891567),(1550,1212425),(1552,123709957996749),(1553,135254830178519),(1555,68726725247029),(1556,68723033915428),(1557,15503909011),(1560,112711754195080),(1562,125908511531215),(1564,12818284576),(1567,1107986675685179539),(1568,968375087236456583),(1569,15101100168),(1570,1507463),(1571,572017632325853246),(1572,382835106928304134),(1573,16711852215),(1574,16711606420),(1575,16711950519),(1577,1819524075560099884),(1578,15101100201),(1580,140752589668557),(1581,563017029469773901),(1583,959367887847833764),(1584,122060220833975),(1587,121504558719036),(1588,68727664771117),(1590,136904701550776),(1591,563003285440184340),(1592,16980386012),(1593,2072801),(1595,136349442162808),(1597,138550881624188),(1600,130855843766437),(1603,1008926177124515936),(1604,140754468847821),(1605,122060220809399),(1606,122060220588179),(1607,1153060608197394608),(1617,626471413061253009550160543838),(1618,549493036447842323),(1619,468429893160902701),(1620,1139510773430599780),(1621,68723637919792),(1622,1842030525804879918),(1623,468430992672546863),(1625,13960265873),(1627,1652879341253935148),(1628,68726724984891),(1638,8389484597),(1641,319784162389303300),(1644,55528894341140),(1649,127006345191605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751177 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dfc00385210c69 0x5400f8279000a 0x1e434340058036 0x240c29082f70ed6) (w 0x104427c801b000e 0x1c8412344e78172 0x133c49b87450e4e 0x2e427387330e3a)) (q (w 0x9e40978129000a 0x5400f852b0f3a 0x2cc2002c1af0036 0x6c00a801f0646) (w 0x14ae255836689cf 0x1dbc388801b0539 0x7c00a80050e7a 0x25c283429d8036))) (q (q (w 0x90c12385910306 0x8c49483d30172 0xaec15182db042a 0x4b409585dd04d6) (w 0x5438d87230a42 0x13d204bc01f0036 0x4bc09483030a9a 0xfac1b341838b7e)) (q (w 0x60c2df832309ce 0x107c1f5852a89cf 0x60e0c184e70846 0x27d2273c32314f9) (w 0x2ae43218909024e 0x1e8424d87871352 0x49e23d82bb0ef2 0xe1c07d808116bd)))) (q (q (q (w 0x151c17b84770c66 0x16ac2ce8657078e 0xda416681270842 0x60c393871b0e46) (w 0x139c13c80970f3a 0x4b409585dd04d6 0x6c00f80150e7a 0x25c4bd8366812f)) (q (w 0x5439e85dd09ce 0x284a04bc01b003e 0x303a093c5fd0caa 0xebc52b412d88da) (w 0x60e08b85d50752 0x1414e80970e7d 0x6c00a801f035e 0x561ee83fa800b))) (q (q (w 0x6e0978129126d 0x140a04bc58907b5 0x3fa097c505063e 0x111456a41af80fe) (w 0x165c46542798b92 0x1cf214ec2730b3e 0x2e12062c0c501aa 0x18c39e40d981b2)) (q (w 0x32bc5a8406380d6 0x19404d431f899a 0x26e1928b3880cb 0x21ba1b3c93f02fd) (w 0x17a21d4c001089e 0x6a613d85bb0352 0x102c1d7c5a50bd1 0x16ec5c1852b807e))))) (q (q (q (q (w 0x6a60d4824904f6 0x6a45e585bb075d 0x9ec30441a984f6 0x1f5c41488c50352) (w 0x35c29541a990da 0xc1c33942498b76 0x5540ed89d10b46 0xa5411c824902b2)) (q (w 0x34c075415990da 0x564436807904fa 0x5a0acc8290352 0x3320d4c47308c2) (w 0x134440440cd8b92 0x3361f480cc83b7 0x12f425c838d0771 0x3044034873a8493))) (q (q (w 0x1ef410a818f0e2a 0x1d43b3807900b6 0x20a45fd81310066 0x1434084405b82b2) (w 0x124461141598202 0xa561e08ba284f7 0x1821d7c4610811 0x177413d88891842)) (q (w 0xee61e78007106e 0x1f0c372864d0e71 0x216c26888030bb6 0xee4291852110a2) (w 0xf3c3dd847b0982 0x2a746248c028783 0x104c43983170096 0x1ce4615883707b2)))) (q (q (q (w 0x20da286c7c31006 0xee600383b90936 0x1484428850d10b5 0x1eec1e083b90a46) (w 0xf0632e8ab08773 0x143622788d30979 0x5a295c0690e89 0x3a31ac8410646)) (q (w 0x19ce21a839f06f2 0x17c432089ad0f7d 0xc361868bee8d4b 0x1bc2388c5cb17d9) (w 0x228a378c4b31256 0x1c6615d82650b66 0x275a38dc5ab1145 0x22fc32f85e30b4a))) (q (q (w 0x9aa127c7d5049e 0x140c0ad831711fa 0x276412745e38a0a 0xf345a3424f8faa) (w 0x17aa390c0810e3b 0x17a22f5cbe30b36 0x1cae2e687810b36 0x1cb659f8a110825)) (q (w 0x1ac23a9c3c716dd 0x19cc19d475f8a86 0x3a339ca8d064e 0xe6c61a83c708c2) (w 0x1f3429087a302be 0x57e183839b0ce6 0x3a339c0791631 0xf1c1cf876d894a)))))) (q (q (q (q (q (w 0x74c38f8a8d0ce6 0x1774213415f82be 0x21cc0168cd28ce7 0x25543a6402d8826) (w 0x11143e483b307a6 0x17443df4779879e 0x1dfe2a286b08ef7 0x165c20283010ed9)) (q (w 0x1de420f8423073e 0x26cc3e4439f87ca 0xdac17c84b70f8a 0x93c3e986b506e2) (w 0x1ad21b8c2f70faa 0x182c12787d312ae 0x1e16252841e8edb 0x1f4c35a83eb1141))) (q (q (w 0x119a3c5c60b049e 0x1e41a18b2f0f0a 0x1ad4193871f02be 0x182c12787d303a6) (w 0xef4344800e82bf 0x15043a985870ef2 0x1db400741d382be 0x67a344c3c7077a)) (q (w 0x14843d1807911ce 0x1e2c2b981fd0f9a 0x1504344858106be 0x1f4c0af81d30caa) (w 0x107a1afc60b049e 0x3c1d5876f0c6a 0x1504344858106be 0x93c3e9815f0d6a)))) (q (q (q (w 0x9ac3df435f8c16 0x13442b981fd0402 0xd5c3b085a30b62 0x1954344858106be) (w 0x57c2a085bf03a6 0x1294255800e83a7 0x148426887cc83fb 0x64a1afc7a305ce)) (q (w 0x135c3df81938466 0x15040e9835f0436 0x1ad43b7815f0b7e 0x57e305824f0fa6) (w 0x1dbc26b821b0325 0x10c444486828327 0x182c12787d30d6a 0x1ad40c987be83a7))) (q (q (w 0x64e305824f0fa6 0xaec29a86cd01dd 0x141c0ad87bf069a 0x74c18b83290f92) (w 0x1ad40af876f0846 0x1e8c305824f0fa6 0xe6c61a842e83a7 0x182c12787d30d6a)) (q (w 0x13440e987cc86bf 0x16a42d885af0996 0x16fc0c982e70b46 0x16fc02441938a82) (w 0x132c2b340498a82 0x58c37a41d38b1e 0x140c282812f009a 0x161c1c6863b03a6))))) (q (q (q (q (w 0x11143bc84bd0972 0x1f242a0815f0822 0xd7c3e281930dfe 0x1ad434987cd0302) (w 0x1efc305824f0fa6 0x16b40548090809b 0x13431985a90c02 0xaec2a085bf0ede)) (q (w 0x294c277404d8f7e 0x19b2048c5a90b5a 0x63c0c486c50dda 0x4c40e083dd07fe) (w 0x13bc5cd856705ee 0x16fc3e787c109da 0x322a054c4450f46 0x11ec05481638b5e))) (q (q (w 0x12450984450972 0x1efc02687a30122 0x1f5c15d8281057e 0xb8c07c82e10532) (w 0x57c2a085bf0d6a 0x1f140c986ff0f92 0x182c12787d306be 0x15b44ab86348093)) (q (w 0x46c3a683d31966 0x93c3e986b50ede 0x64c37f87c90c16 0x16043ca8918809b) (w 0x12f425c83b308f6 0xf1c18189d28123 0x255c10186350e8a 0x1ad4194876f08f6)))) (q (q (q (w 0x2a6305824f0fa6 0x2a14109809710ed 0x11340548ab90976 0xc9c3e68091088a) (w 0x297c35a87cf0f82 0x1240af80f90fae 0x64c37f87c9009a 0x1f14305824f0fa6)) (q (w 0x1b32048c54106be 0xecc1098343076a 0x2ae41b684bb150a 0x1f3c3e0809115b6) (w 0x1f5c52f80490d6a 0x1bfc3e4804d01f2 0x1f4c1af87c50326 0xfea024c60b049e))) (q (q (w 0x2dda026c3f90bf6 0x7f420f409180e2 0xc140428386812f 0x84c65382e2810b) (w 0x1f5c2238ab91616 0x11ec25684b90976 0x2aac28381ef16be 0x26143e4811b1122)) (q (w 0xc5c0af87cf0f82 0xc9c3e684cd0646 0xda43a680490f96 0x1d140788bfd0f8a) (w 0xf1c2a38477010a 0xca43b789570c6a 0x182c12787d30d6a 0x3e62ea8a928153))))))) (q (q (q (q (q (q (w 0x1dbc2a38c230c69 0x93c3e986b50bba 0x8cc13541938c16 0x86410e81bf0586) (w 0x1efa0e9c5dd0ede 0x1efc0e985810326 0x141c0ad80a907a6 0x1f2c4488557099a)) (q (w 0x1f340af83170092 0x93c3e986b5064e 0x29340cd41938c16 0x28d20f7c077043e) (w 0xbdc26681ef02b6 0x1f2c0af8077068a 0xc9c3e683170092 0x1f4c35a80a907a6))) (q (q (w 0x1efa03bc60b049e 0xca410c817d03a6 0x93c3e986b5064e 0x74e03b80a90c16) (w 0x1f2c0af83910b09 0xc9c3e683170092 0x182c12787d30d6a 0x7be0e980a907a6)) (q (w 0x4d41b8842913e9 0x151c3cd8ab30c6a 0x2ae42ab85810a6e 0x7bc32a87d70d1e) (w 0x57c3b787c103a6 0xc9c3e684cd062e 0x182c12787d30d6a 0x2a41e980490f96)))) (q (q (q (w 0x1dc3d1819308f6 0x18c4110861c80ef 0x23cc00784630ee2 0x3e4100876f055e) (w 0x93c3e986b51532 0x12b43eb86550c16 0x93c3e986b50fae 0x7dc3f440a98c16)) (q (w 0xf1c3b785871912 0x233c31941358a8e 0xe8a0c9c5dd055e 0x64c10c874d0a02) (w 0xafc2f785890f7e 0x1dbc3e786430c7a 0x1e8c2a380770f96 0x57c35a84771572))) (q (q (w 0x93c3e980af0092 0x242436441938c16 0xaa415f855d0d9e 0x1d320e9cca70da6) (w 0xf1c03b83a31966 0x1f320f7c7a3015e 0x74c26584cd177e 0x1f042bc819303de)) (q (w 0x2ae41b487cb0f9e 0x2bc35a804902be 0x64e305824f0fa6 0xafc2c4850103dd) (w 0x16042ab86430c7a 0x151c1e387cb0f9e 0x182c024815f1572 0x133429741938326))))) (q (q (q (q (w 0x314c28081c9119a 0x85429a82bd057e 0x105c08241c98d72 0x7243a6808100ca) (w 0x1b0a0e4c7cf0532 0x1945a38745055e 0x7241d1874d0102 0x1f2c3b78477010a)) (q (w 0x57c0578547078e 0x64c590860b0092 0x1f3c3e087a3026a 0xd3c05480af06d2) (w 0x1ad2024c077078e 0x93c3e98077012e 0x12602480778c16 0x126024835700ed))) (q (q (w 0x1de2b484a901f1 0x2f3204bc1230c81 0x177461f40a9865e 0xf6423e804c815f) (w 0x2dc21f8634809b 0xc043b78423074a 0x10242cf8597080e 0xc040fe40f987ca)) (q (w 0x1a41cf841f067a 0x11cc31a41238652 0x1efc63089ef086a 0x1c43a280c701f2) (w 0x1f5207cc76f0246 0x237c07341238092 0x3e607c83f3026b 0x192c43e82011285)))) (q (q (q (w 0xcac02c415f8bfa 0x7440fa405980d2 0x165c57741938516 0xf2403241c98b36) (w 0x7be2f0810e83a7 0x7d611980f304d6 0x25c2fc81f1196d 0x17c424381ff04d2)) (q (w 0xa601482fc812f 0x1f6187807d070d 0x7c62ed832b0da9 0x2e1a10cc3ef086d) (w 0x9aa110c5c709a2 0x176c0b9800d0402 0xe9c51c8020801b 0xfbc2e384d11012))) (q (q (w 0xa2c12f82528403 0x1b94010425f845a 0x9ae27984ef06fe 0x176c05a8a2d0496) (w 0xfa42d585c709a2 0x144a125c3ef07da 0x2c4125825f0402 0x2c62e384d10bb6)) (q (w 0x19f4516824d04d5 0x16d414986070522 0x8b426885db0162 0x2e1c0df40b18b8e) (w 0x7c2e384d102e6 0x93402142018162 0x8b40068267037e 0x804058801f0b8e)))))) (q (q (q (q (q (w 0x95a021c5db09a2 0x171c0a784ef03be 0x80400681be8403 0x134400f80b10086) (w 0x26243a1400d845a 0x2db4399873d0e76 0x3411684d10dc2 0x2c626881f08087)) (q (w 0x2c439981750e79 0x18a20bac26d001a 0x2aec3a141298252 0x145c0bb873d0e76) (w 0x13442ed86e10d32 0xcca125c00d045a 0x9bc021824b062e 0x4a43ce40438bb6))) (q (q (w 0x6fc01c80b48253 0x8b42ed8a0d055a 0x134432781430b8e 0xe437081748073) (w 0x8840f0403989a2 0x10c09480390dde 0x5dc37082f08073 0x176c28985110256)) (q (w 0x158c021c00d09a2 0xf40f882ee816b 0x13440a7820109e6 0x5d600685c7045a) (w 0xbc41778a9d0071 0x10c2ab800d0162 0xe626886e1016a 0xc8409484191475)))) (q (q (q (w 0x10c2ab80390256 0x8b42ed84f909aa 0x13cc18982ee8073 0x14440bb82f102a6) (w 0x342e384d10a26 0x10e2ed80390036 0xbc427685750675 0x10c0f886e1060e)) (q (w 0x171c26880390036 0xcbc36a4039801a 0x159400b40438bb6 0x25ba058c2ef0622) (w 0x1ce42ca87430df6 0xd641ae833f0a82 0x13cc27681530a6e 0x5d40df89390162))) (q (q (w 0x145c288833302e6 0x342e3822d0bb6 0xc9c26880390086 0x176c299400d8072) (w 0x1eac00087ac8073 0x1f4c00387c68163 0x2641c340b58f8a 0xe5c21587308133)) (q (w 0xb6c320863f03d6 0x26fc1ba860b14ee 0x4a615189270be2 0x54e22c846502b9) (w 0x236407389cd0581 0x1ebc16387bc82eb 0x1eb419587c31682 0x7863d58175159e))))) (q (q (q (q (w 0x19aa100c2330e69 0x43422142218b92 0xe840d380390216 0xd042d485b10b5e) (w 0x7c4275851503b6 0x16403481770656 0x4d201cc06901ce 0xc1c3bf40598546)) (q (w 0x1c4011410d8b8a 0x34c4e680e71252 0x27340388744834f 0x2a7202cc2a300b2) (w 0x1c4178874305de 0x27340d380e70236 0xbbc1a041db81a6 0x30e408c424b85e2))) (q (q (w 0x102c2cd87010126 0x119c1f384350872 0x35c4948309068a 0xc941a040939752) (w 0x191418480710126 0xe402c81db139a 0x142ed83f30442 0x16404a81a680b3)) (q (w 0x5dc0ba40398072 0xfcc01c823b03c2 0xdbc4634039800a 0xb8c16e861903d2) (w 0x12c202ccb9714fe 0x241a049c35706b6 0x7ec0bc4095865a 0xec42ed805301af)))) (q (q (q (w 0x6b208cc5110a2a 0x19642f541758b76 0x69e2df876082ef 0x4920c1c4af0305) (w 0x4ac0c8412586fe 0x26e1ab809a8257 0x1b62088c49f0221 0x178a0c8c2130356)) (q (w 0x29ec02c41ab8bba 0xfdc1598c2680b3 0x1a020d6c2a305ee 0xee204cc5430132) (w 0x400687d50d0a 0xfec53d85fa83b7 0x111426041e187f2 0x11ec243848903c2))) (q (q (w 0x76c2f88c5b0e5a 0x13541e783d90bb6 0x11ec26041db89a2 0x127c192811883d3) (w 0x1d7a08cc3cf0aca 0x43f641fb8606 0x4ec09f41db83b6 0x4ec22281e88277)) (q (w 0x18dc27c83cf03c2 0xf6445785f118b6 0x1aa40e6809683d3 0x22bc0f4835315fe) (w 0x13e426a83d903b6 0x1aa45aa8b0c812f 0xf641a5844b15fe 0x5c1788868839b)))))))) (q (q (q (q (q (q (q (w 0x4645388021003a 0x25c008868509a2 0x171c23680988023 0xf3c008830303f6) (w 0x180c2ad40118d0a 0x8d407b40978cba 0x11741e785e48133 0x117424a84c481ef)) (q (w 0x4607b80108233 0x76e62d88af03c1 0x98a0f4c211167d 0x1a143dd42118e92) (w 0x1c008885b0a42 0x143a442138002 0x57422286f8849b 0x201c17b830307f2))) (q (q (w 0x7a418b8285153a 0x3dc00883d90826 0x97e00385210426 0x26342f88bc9100d) (w 0x1a4198838903c2 0xbdc62a8a9d1886 0x73412f836507f2 0x13541e783d90822)) (q (w 0x97e00382130022 0x76a131cc5b03c1 0x2e6432e88070be2 0xf64003847b06ca) (w 0x13540e680110d0a 0xe2409f426b8426 0xc0c1fc813708a6 0x104c18b8a9d05ee)))) (q (q (q (w 0x13541ec81cd04d6 0x97c42a821301ee 0x13740e640118022 0x3de003844b0d52) (w 0x1c00886850ff5 0x7845a7896e8427 0x4ec23d84c1088a 0x3dc2f888af18b6)) (q (w 0x13e41e783d9000e 0x1eea12fc6370426 0x12fa135c8510a46 0xd241c1831716ce) (w 0x158c32e87290afa 0x1a14135825f0e2a 0x1c1ec800107e6 0x461098011079e))) (q (q (w 0x16a430281f30a25 0x18bc39f42138ba6 0x20f212fc2f105e6 0x1852136c83b0cae) (w 0x2072140c5f30856 0xa2e41682858002 0xa46043854b070d 0x1ac20e9c08103a5)) (q (w 0x27440f42938622 0x17743f242a98002 0x1df427484c28567 0xaa442c866108de) (w 0xeec09b42c1905e 0x19843c482c085cf 0x440f82a910b2 0x11bc33084c9105e))))) (q (q (q (q (w 0xb0641782a910b2 0xb9c26043058936 0xb9e160846f12ae 0xb9c24b8491026d) (w 0xc1409641378582 0xe3459f412d826e 0x2743d54137871e 0x143c17242c18f76)) (q (w 0x16ac2d9841f0d2e 0x182173c4ad1916 0xc162cc860303f6 0x28a187c4a70fa1) (w 0x11b40304313870a 0x13242638495093e 0x18625983e1079e 0x110a190c6b71885))) (q (q (w 0x2caa191c0f508ba 0x1fc35f432d895a 0x184008886a865f 0x1841c9884480c3) (w 0x2416a87f28663 0x1134623813b057e 0xfec56c8557088e 0xc5c0258c490a22)) (q (w 0x343ea898910e6 0xcc43dd826b09a2 0x204443184f90bb6 0x21bc241800707b2) (w 0xcc6030884510d6 0x24c430f85190c11 0x262427d8c470576 0x1eec1398061108a)))) (q (q (q (w 0x216c43580070a42 0xcc63f6886f0662 0x189c35781cf00a9 0x1a1a02ac79d0e72) (w 0x4c01d803d027a 0x4e3ce853f00aa 0x1fb400982351135 0x182463d83310822)) (q (w 0x1a5c122401398f6 0x104c23d830504b6 0x13444348bb5062e 0x148442d85d30ac6) (w 0xcc400987bb04d6 0x4e1ec886b000e 0x167c2ab89ad0c85 0x4c13b87770e56))) (q (q (w 0xee03088450906 0xf630184a70c95 0x3a44f8804f11c5 0x17445c6826702fa) (w 0x1ddc2cf833904ee 0x9dc2f6899d0076 0xee00987ed07e6 0x4a02ac2710bd1)) (q (w 0x109a009c03b0d22 0xee1f585d9094a 0x146a030c3271965 0x4f645085d9064e) (w 0x2f22122c20f1699 0x329c036425b879e 0x120c2a9426b8a76 0xc1632d8bec84e3)))))) (q (q (q (q (q (w 0x26c2198c21d0819 0x93c07c87c5089e 0x1efa199c6f10f92 0x1d4077433f8b82) (w 0x46c3a680ef8652 0x1bc43e4876f0666 0x3bc20f4333867e 0x1d141e38b28867f)) (q (w 0xfb404883290c6a 0x1dbc210841f1846 0xcce19985cf0693 0x1a920ddc44f0375) (w 0x1bc43e484830b3e 0x93e12783330f8e 0x1f5c127877b0bd1 0x2bb2127c92b16ea))) (q (q (w 0x14f4354433398d2 0x271a1a5c72f06aa 0x1674149434f80fe 0x126c2a18c8b0fe2) (w 0x9ec04a800f0ede 0x1f5204ac7c90bb6 0x12602482938072 0x93c3e980110f8a)) (q (w 0x2563e480950f8e 0x12405a849b1655 0x1f4c3e480950e3e 0x1d12024c181049e) (w 0x30ac5de85af0086 0x93c05a80439142 0x120c1ec872c812b 0x7c43a28c2b0f8e)))) (q (q (q (w 0x25438f84d1177a 0x1f5c3e281810bb6 0x48c12787d30092 0x3e435a82928093) (w 0x12612787d30092 0x1e8c04ac76f0475 0xe405a40498092 0x1ad43ea87a30a46)) (q (w 0x25604a824f0fa6 0x16ac1eb8b670ca1 0x1974409800e81f3 0x2592007c563012e) (w 0x4342e281bf0c0a 0x316a086c54f09a2 0x1204328804d0bde 0xf64227841308f6))) (q (q (w 0x1f2407c810d0f8a 0x158c434800f062e 0x176c3e7876f176a 0x1ad43ea87c70092) (w 0x1f2c268824f0fa6 0x1241668043012a 0x2d42ee8348801f 0x27b2021c24f07e6)) (q (w 0x1dbc5d8874501de 0x12e422781228093 0x194024404d8236 0x1343a683cd0102) (w 0x11ec24d81fd0f92 0xfcc05a85dd0086 0x148427b4043849e 0x1f3412787d30086))))) (q (q (q (q (w 0x2ef4295400f801e 0x3c3e289cd026a 0x10e02c84bc801f 0x114425b836f0c21) (w 0x3e00787be8093 0x20ba026c5430b01 0x11ac57d40958802 0x127457d40b588b6)) (q (w 0x169416940f98926 0x274142410d8b3a 0x4d62dd84088247 0x7f6116826f18bd) (w 0x4fe24188af027d 0x8ee41b8013104d 0x2d4a127c4950645 0xa4e270828586e6))) (q (q (w 0xb4e2ea84a31845 0x43a191c4651175 0x32921a4c113075a 0xc9c59b4353844e) (w 0x20e4008882886ab 0x2bec008850a86af 0xd96027826086bf 0x130a1b7c1b30aa9)) (q (w 0x4440f43718922 0x72c1234385905e 0xe1e31a84268397 0x20ba1c8c36d0ced) (w 0xbac41542a98552 0x48e091882c85d7 0x1e6c58983730051 0x5ee228817a8053)))) (q (q (q (w 0x1fba1c9c27d140d 0x1e042ab86591576 0x1f7c31284d10fc2 0x23b431286650fda) (w 0xe4e312865f0726 0xfd21cdc389017d 0xe4a1cfc2050506 0x16344df43938672)) (q (w 0x11141b343a58486 0xa6c0bf43a78b16 0x9dc3c843ab844a 0xf3c19043ad8fc2) (w 0xed662783ac8643 0x132422e846d017d 0x225c1c983cf0136 0xeb41da85cd0cca))) (q (q (w 0xef41e380be876b 0xfb450a873e8773 0x2c641aa84230b5e 0xc9c2e684a50772) (w 0x1f7c193841f0fbe 0x2fc18087dc86ab 0xd0c18b83251312 0x13c06b43bd868a)) (q (w 0x159436f83b1032e 0x1f744e88301017e 0x173419d82f70376 0x2c743f783b9077a) (w 0x24206bc3b506aa 0xcee3b9840b07d2 0xcec01880cb05e1 0xcd44c487dd0b76))))))) (q (q (q (q (q (q (w 0xef406b831700a2 0xd5458e87ef0ee6 0x652018c3b9076a 0x262418b8b390766) (w 0x4d2028c7dd089e 0x35e1f3846101a6 0x1fbc018835b00a2 0xd541da8393163a)) (q (w 0x5e41b785808063 0xef4027819712ee 0x12c41dc85650dbe 0x19643f7809301ae) (w 0xe4c2e689d1112e 0x104430583b50966 0x12c2049c03106aa 0x12cc1c981770136))) (q (q (w 0xd5420883b9076a 0x1fba018c0930062 0xc41ad817700a2 0xed41c983550126) (w 0xc41df87ec8063 0xc413b85ec8063 0x118c23b850a80a3 0x1ddc05985c08127)) (q (w 0xc413b83b50b9a 0x2ce06e823e8137 0x3a06bc7770061 0x16ec08f85bd0d2a) (w 0x8ec01880d7076a 0x16ec2ce865f1142 0x15206bc05101ae 0x2e844e240558b7a)))) (q (q (q (w 0x20e41d4800f0546 0x9dc636809b023e 0x267401885cd00aa 0x14432c80d7076a) (w 0x45c980128063 0x26e0d48ba880a3 0xeba06bc47d08bd 0x2854517413587ce)) (q (w 0x65e4a889be82ef 0x4520afc65302bd 0x6ba08ac08b059e 0x3c408a822f0556) (w 0x1fc11741a98192 0x115a07fc11501fe 0x6be1e283bb11f6 0xb3e1958a150681))) (q (q (w 0x106a19ac0170b05 0x7419a433b872e 0x6cc2aa8b94866b 0x2ce4394891903ee) (w 0xdb44fa41f7879e 0xdbe069892486ab 0xd2213cc279001d 0x1a40ae872301e2)) (q (w 0x34c0738925177a 0xe25780028727 0x8aa1cbc4af1191 0x2dc391422b895e) (w 0x16742cf806901ea 0xc0428480e702ba 0x1dac5d4814d01a6 0x1eac00387ac816f))))) (q (q (q (q (w 0x1661408058829b 0x8a61518229137d 0x46c46988710e05 0xf643da87a701ee) (w 0x2da1d4c0010f76 0x374007415382a6 0xa5624b829481bb 0xebe2b58c190c91)) (q (w 0x2f9a1d8c4ad0cdd 0xed62dd83e501a6 0xa8c1da81b70f55 0x6de3dd870b0f7a) (w 0x3c2e780550f49 0x31343d241b7836e 0xee602887ac876b 0xee2068c0d1001d))) (q (q (w 0xa8c4e243b98172 0x1eac1dc83b48777 0x1420dbc1b706de 0x34c3d543b98172) (w 0x12940ae43b98772 0x1eac1f28421165a 0xefe273815c877b 0xef422783bb01a1)) (q (w 0x1eec1dc87ad0b9e 0x29f20dbc0b9036e 0x1dac4bd815d0c6a 0xef6255815c8773) (w 0x12e2118c231001d 0x6dc1da43c58892 0x1f40448722836f 0xae40e881df1386)))) (q (q (q (w 0x42429280f101e6 0x1f6040876b0202 0x3cc0828193021d 0x1c8c044809f0662) (w 0x2d1c03e80db0196 0x290a03ec0810ed6 0x199444b409f8b32 0xb3401e40db8ba2)) (q (w 0x4260a2800e820b 0x3a0a2c255001d 0x94c00741d184b2 0x94e12b800e83bf) (w 0x3a064c0c9001d 0x16f400740d581aa 0x95e2e1800e84ab 0x3a12cc5c9001d))) (q (q (w 0x9bc00743b58b8e 0x8b6116800e84df 0x3a0a5c14b001d 0x8e413f414f829e) (w 0x55611c815484ff 0x3a15cc2390571 0x22b400742b5856a 0x8fe11f800e8793)) (q (w 0x3a155c2ab001d 0x285c00743dd9482 0xfbe4d0800e87c3 0x3a156c2ad001d) (w 0x296400743f594d6 0xffe3ec800e87f7 0x3a200caf9001d 0x1e340074407899e)))))) (q (q (q (q (q (w 0x105e5db800e881b 0x3a06fc0df001d 0x289c00744198eea 0x107e220800e8837) (w 0x3a211cca9001d 0x8bc00744279172 0x946128800e845f 0x3a214c2391735)) (q (w 0x1c24007442b8cfe 0x10c6671800e885f 0x2f0221bc5e7001d 0x36400744398472) (w 0x56611c815881b3 0x3a066c0cd001d 0x3400742218442 0x7f60fe800e801b))) (q (q (w 0x3a02ac055001d 0x2cc00740c5818a 0x436086800e8167 0x3a0d4c1a9001d) (w 0x8e403e400f81fe 0xbec4898a6480fb 0xf8c05580c081ff 0x2094018881e8157)) (q (w 0x3b403480c48183 0xcec134423981d2 0x91a17dc5f10c7e 0x20ba19dc0bd0d1a) (w 0x8ba060c0c10002 0xaaa1f1c2ab13d2 0x742007c00f022a 0x1412f411584de)))) (q (q (q (w 0x11061e7857a83a3 0x2fca177c00505dd 0x128c323444384aa 0x1b222bc5d50c06) (w 0x4cc1538189038e 0x4e0008012838f 0x5162cb85a70289 0xd6222cc13312e1)) (q (w 0x1d5a22fc0cf0186 0xa8c1d344658cce 0x26fc1ba853c88df 0x1f7a243c2a30c2a) (w 0x113c1b344918eee 0x16ec2dc8819105a 0x124624887ad0546 0x5843768227068d))) (q (q (w 0xb5c0e38ad90ae2 0xe7c25a82691616 0x112427f83db0dee 0x1484036892706ea) (w 0x1fd44188491106a 0x5862f882a30f5a 0x275440c80390fbd 0xa8c2f88161105e)) (q (w 0x71e56188c682c3 0xb5e41a8c4f0fbd 0xd410d81250629 0x1a1c5ba8b8d0d16) (w 0x274403c859f053a 0xc43c1833917ba 0x20d43ef85d104fa 0x4964728834806b))))) (q (q (q (q (w 0x64e4dc81930afd 0x2dd2092c1250fbd 0x20e43ef883504ee 0x20ac092883702c2) (w 0x56201ac03505ae 0x20410e84f106fa 0x2f12092cc310a86 0x113c1dd82a3035a)) (q (w 0xd4495823882b3 0x8c40834035906a 0x58606880e4820f 0x1fda10ec0d31795) (w 0x8c6608801b0122 0xd041bd839d0669 0x16bc18385c509da 0x304400d809107ce))) (q (q (w 0xcd200dc21d0462 0x13c210ec3e907ce 0x2c12118c545029e 0xa7625782398b46) (w 0xb0216bc2a30749 0x19745e142c18026 0x54c2348622860f 0xc562e287b082a7)) (q (w 0xcd647380dd01d1 0x46c16e82bb0725 0xa8c27181530f5e 0x1f21a3c2c1066a) (w 0x270a03ec473079a 0x8ac35380370662 0x574001808d0786 0x1dac1a3874b00fa)))) (q (q (q (w 0x1ec2001c4e3066a 0x1ed45858b3d182a 0x249c22484450092 0x9c419a85f10546) (w 0x1e9c16081530f5e 0x1f41c480b680fb 0x27241518927088a 0xb0420880030f7a)) (q (w 0x34c19a81530f5e 0xc3a887ac8007 0x2b140e3407d8f7a 0x71e23f83c4816f) (w 0xc52160c4a50779 0xac055840909b2 0xc6c30a8243088a 0xfcc14f8cb9044a))) (q (q (w 0xc3d685f107ca 0x1eca015c07d01a6 0x11ec59f89f51142 0x1b429d87a51916) (w 0x1124228802b0f4e 0x111420485c50f62 0x1ebc03e80d307ca 0xa8c00187ad02a6)) (q (w 0xae03e85f11302 0x9642ee826f0165 0xac00187ad0f4a 0x1eec27381648057) (w 0x1f600187ad0056 0x1c4c16088b111b1 0xac3dd88a900fa 0xe00187ad07ca))))))))) (q (q (q (q (q (q (q (q (w 0x1e92015c5cb02bd 0xba40db87af01b6 0x152001c0030f72 0x1ddc3d240558ba2) (w 0x32340d7407d8b72 0x9ec24d88a30982 0x443d687a50bba 0x1ee400187ab0ed6)) (q (w 0x113c30d86408157 0x17c405587af13aa 0xd52055c0030f56 0xa8416a8ca314be) (w 0xe3c0c840b38532 0xba06dc7a70f6a 0x18f42c682410386 0x12ec1b682e301b6))) (q (q (w 0x1eac55c87b514be 0x1c84160402f8006 0x1dac15b82af0c2e 0x1eac00987ad0f76) (w 0x2d740be40db8006 0x5c45b5810e82a7 0x16ac2d681530116 0x1d2c06d8633046e)) (q (w 0x2cc19d802f0236 0xafc3d285dd084e 0x1eb455c87bb0576 0xc3d584f90026) (w 0x36c3d2402f8f4e 0xa6416e811b0e96 0xbc32085ef0c66 0x1ab438d402f8f76)))) (q (q (q (w 0xbc3d7866316ca 0x1eec3d685bf0a82 0x1eac03e80ab0026 0x28a017c4d50006) (w 0x1c8a03ec06516f2 0x1f403d807f011e 0x12b410186a70662 0xea43d6407b8ed6)) (q (w 0xecc08d874b00f6 0x1eec22784b70972 0x1eac01787bd0c72 0x12b419f407b8006) (w 0x128c2a6815c80fb 0xac05888810952 0x1ec3dc85b9036e 0xbc3de80030ed6))) (q (q (w 0x197424c84c28057 0xbc3de802b0f5e 0x1ee42e5830480f7 0x1ebc03d87ad0022) (w 0x1eac01787bd0056 0xb4637402b8006 0x443d781590376 0x1ee43d6801307b2)) (q (w 0xb600187ab0062 0x176400c89ef1665 0xbe2338b368033 0x1c8c16783a102ed) (w 0x17642688019005e 0x1ecc016832713ee 0xb4193803b0056 0x1d2a00cc02b0f66))))) (q (q (q (q (w 0xae3b5811b067e 0x113c286833312dd 0x28e41c3402d8be2 0x16fc2d485ab0bfe) (w 0x58c3d2402f8b42 0x18cc15b82b50852 0x1eec2df8541005e 0x11fc242802b005a)) (q (w 0x1dac3da8bdb0f5e 0x135400187ab0f4e 0x18d2016c01908f6 0xcc1a08345082a) (w 0xfac2d7859d09e6 0xbca017c76b0616 0x1dac1f6802f1162 0x1ef446e801908f6))) (q (q (w 0xf4c4af402d805a 0x6e43a5833100ea 0x8c4286822f0236 0x13543b584f903c2) (w 0xbdc0ac844f07b2 0x4c00887af0376 0xbe3d680030f56 0xbc3d9800d0f49)) (q (w 0x2724240847d02b2 0x4c00c80110f5e 0xc3d5802d0f5a 0x6dc36887ae8077) (w 0xc058803b0f72 0x8fa00cc019005a 0xa8c1da80d104de 0xee423b87bb124e)))) (q (q (q (w 0xb600c84450bba 0xa944b788d30d3d 0x9c40ca8ab9124e 0xb43d689c90026) (w 0x135400187ab0f6a 0xb631b8019088a 0x2ef406883fb0241 0xb601687a48077)) (q (w 0x1ee01684ad0f79 0x1661c682a300b1 0x118c23b807702b9 0x12e43d380590f76) (w 0xac00c8445097a 0x16601687bd00f6 0x94a03fc76b045d 0x8c40a782f71322))) (q (q (w 0x1b1c0f282ab00fe 0x14345cb8a7f0696 0xed4116840d0f76 0x12e425e838d00b2) (w 0x1dac3da807b0056 0x6422284d50f4e 0xc3d5802d0f7a 0x734017402b8f4a)) (q (w 0x56400687b310e2 0xac3d6801307b2 0x135400187ab0f4a 0x1c42015c02d0f7a) (w 0xac3dc81b70ca6 0x98a015c02d0f7a 0x1e92016c01307b2 0x1ee43328bed0ba2)))))) (q (q (q (q (q (w 0x1ebc00187ab0022 0x11740ae402f8056 0xac3d7801908da 0x1ebc01787ad1112) (w 0x22240ae40198056 0x2612015c46d08ba 0x2e240738907066e 0xa5a015cc090056)) (q (w 0x39c19e82990172 0x16741f680910c66 0x311422f402f8d76 0x23d202cc27f0872) (w 0x1c8a017c329005e 0x17740178b8910ca 0x5741e3854700b2 0x1a545de87bb12ae))) (q (q (w 0x1ebc3b5803b09ce 0xbe00187ab0056 0xa8c61382891789 0xebc1574059889e) (w 0x1ee1e3854711e6 0x17f403b82d302ba 0xec02c87bb0caa 0x1dac01787bd0baa)) (q (w 0x643d880030f56 0x6da017c02b0f5e 0xac3d7802f13b2 0xbe2b0812e8057) (w 0xac2318477077d 0x1e9417387bc80ff 0x1eec01d82a3124e 0xae015844500fe)))) (q (q (q (w 0x7da01dc0bd01fd 0x1fe018866506a2 0x11740fb8493097d 0x572047c3cf06b6) (w 0x27fc00c800300fe 0x2c400c83cf011e 0x443dc86650062 0xac3d680030f56)) (q (w 0x1ef41ee87a480ff 0x3dc29c813f00b2 0x6dc3dc814d0a3a 0x4c1ec807f0f5e) (w 0x1ed401587ad0162 0xc3d580190f62 0x6623588f08007 0xae06e810d0791))) (q (q (w 0x374116826f082d 0x23e2ea83b080ff 0x4dc2ac84890729 0x5c4164834c8157) (w 0x2ce1e98c808163 0x20e206dcb270fb9 0x1f7a07fc8290002 0x4863f087dd0022)) (q (w 0x1d5a097c34903dd 0x27f2000c7550002 0x2d463841378cc6 0x68400140b5826e) (w 0xdfc1bd833c826f 0x52e0a58002827f 0x4a0a6c3770495 0x148c003414f8376))))) (q (q (q (q (w 0x206a0a9c7270e66 0x6c427415d8036 0x58e08f882482bf 0x1f8a033c0670005) (w 0x67400141658036 0x1044615814c82e3 0x5de09c8196829b 0xb8c15e820f0d8d)) (q (w 0x6461028cad05ba 0x65621a838315f5 0x1d5c3b180110ea9 0x6761378c44832f) (w 0x10dc06280110ffd 0xd641ae81d106c6 0x1406a80c9080e 0x316137819d01d2))) (q (q (w 0x50c133859707dd 0x13e1168365009e 0xcc0a2841b04a1 0x1413780d501ca) (w 0x13c41187428193 0x9bc06880e5021a 0x9bc5f540d5800a 0x32406280d4828b)) (q (w 0x13c4118022818b 0x344072810d028a 0x1413780c50236 0x1b6c0ca40238192) (w 0x2b4432a83ff1156 0x14b412b85d7049a 0x198c00c404f8802 0x3162fe87968033)))) (q (q (q (w 0x3263ef809d0df9 0x35623b8463017d 0x241a049c4750125 0x16fc44e414585e2) (w 0x2b0c0e38b0a832b 0x6865ff8738833b 0x1ffc32f81750e7d 0xd740d0873d013a)) (q (w 0x1ce4002835906c6 0x68412f86708343 0x141ae835906c6 0x126407c41a18e72) (w 0x30615480c081f3 0x78a082c5d70209 0x149c34f41af856e 0x6e6151842e836f))) (q (q (w 0x6a207bc0f70025 0xb0c0fa401f803e 0x6ee2f884fe8353 0x2aa0c9c6550325) (w 0x9f400140ab8632 0x71e10d80028387 0xa084c1090005 0x87c00141cd84ea)) (q (w 0x78e10b800283c3 0xa039c0730005 0x1bc001407980f2 0x7be139800280df) (w 0xa0b3c1670005 0x5bc001416982d2 0x5b60b6800282df 0xa0a3c1470005))))))) (q (q (q (q (q (q (w 0x67c001416b82d6 0xe0cd8002833f 0x5f20bcc18102f1 0x6040ab417d8302) (w 0x5560c0815482af 0x1b20c0c18104fd 0x13ca0cdc2a708b2 0xd020a5c3b50296)) (q (w 0xbc417781f580f2 0x85e2e98b5683ef 0xbcc0038b090e79 0x52c393421b85e2) (w 0xbbc10d851d0a42 0xbd417882170e82 0x14740ac87268297 0xbc410b87410342))) (q (q (w 0x1cf20a5c14b05ea 0x52e0a5800704be 0xf840fa851d08dd 0x52c399801b0e4e) (w 0xbd417782170e82 0x52e17882f30342 0x7d6143894b048d 0x1c9a0fbc00503ed)) (q (w 0x68210bc5230036 0x252c16b421b874e 0x4c427a8537184e 0x86c39385c503ea) (w 0xbbc00282a305e6 0x7dc10b81a105ea 0x85e0fc817883eb 0x366116826f01b1)))) (q (q (q (w 0x37400282f30815 0x7d617781f504b2 0x54c39e80050289 0x74439e414589aa) (w 0x7d426a815303a3 0x25bc39d415383ee 0x13b43a0853710d2 0x1d0c003844f0a42)) (q (w 0xed412f835f0e7a 0xd740fb81530e4e 0x14178835906c6 0x1ccc17a82ef0342) (w 0x5640d0415383ea 0x1c9c0a981f50e66 0x1d0c00881d08437 0x7460fa87330436))) (q (q (w 0x1d0a0a2c1f5028a 0x6840e8814500b2 0x7dc0a981f50e66 0x514386880e828b) (w 0x19644c1873a82a7 0xbcc0de8733089e 0x19943a1800505de 0x51440781530bda)) (q (w 0x15439f41538342 0x1560a2880f02a6 0x9043168593008d 0xe341408042808f) (w 0xa021c4b9097a 0x5c2001c1c7028e 0x2c620a2c1ef00f2 0x7bc1334153879e))))) (q (q (q (q (w 0x96412941a18bba 0x7460b58054837b 0x2b320fac3270ce5 0x7d616681f50b56) (w 0x7de0e381e3037d 0x1e7a10dc44f184d 0x31dc194821f82d6 0x8c60f7807901d6)) (q (w 0x10b211bc0790685 0x16c426f42438caa 0x5b413082670576 0x30c02a424b8bb6) (w 0x94e07680e91882 0x3343a1425f9402 0x100c36e40cd81be 0x18d421e843f0b6a))) (q (q (w 0x1d0c5c884d3046a 0xc241808acf0842 0xf9458385dd0f0e 0x9ce291846e84c7) (w 0x2bc46a82cb02f9 0x1a402a8c2b046a 0x9d6075807100f2 0x47213dc5df0871)) (q (w 0x5bc28a411d80ba 0xe645c8416f8656 0x33613180cc84fb 0x3aa0ccc19902a9) (w 0x7da131c16b09ca 0x7bc0d0819f0466 0x87e1cc821e8343 0x33213fc3031275)))) (q (q (q (w 0x3361f28b070036 0x13920fcc1f902f9 0xa0607480ed00ce 0x9841338201033d) (w 0x9840b381be8403 0xa2640087490466 0x70e03c81c301d9 0x20ec139825900fd)) (q (w 0x1c40d87e10036 0xeb442182eb108a 0xa0440d407f8822 0xeb4421800703de) (w 0x67a03fc7e100fe 0x239c0b0426384c6 0x10cc0b5800282c3 0x28041018a310e86))) (q (q (w 0x2ac23d802d088a 0x17c43c380f703d2 0x147420882eb108a 0x6c40d83d900f2) (w 0x1f840f784f9036a 0xeb4421807f0a42 0x1fe416f81288007 0xb641e816d03de)) (q (w 0x7bc2ed822d04cd 0xb4001883d02da 0x104417588450006 0x152016c3ad1086) (w 0x1fe033806f187e 0x148c00382211035 0x176c3c3800d1076 0x210c001883d005a)))))) (q (q (q (q (q (w 0x7040db40ab875a 0x11ec219420389aa 0xf6422588af0276 0x1e1c101801b1036) (w 0xdd40dd82bd0c6e 0x17c41518615137e 0x1fe4055812909b6 0x210c20882eb108a)) (q (w 0x4ee001883d075a 0x148c09c8007008d 0xa8c30a89bf06ea 0x15c40db42038be2) (w 0x80c41d813b0446 0xaf430a81bb06ea 0x2ac1518129137e 0x21142f887f9005a))) (q (q (w 0x10441d6884305d6 0x722001c7e10006 0x20ec0da852302da 0x77c40d83b5000e) (w 0x210c137822d01b2 0x1f840018847075a 0x7943c380d10556 0x2ae0b6819e805b)) (q (w 0x36609b81470511 0x2ac41e87691076 0x79c106875900e6 0x7bc3c3820703d6) (w 0x15403780e48157 0x226c0b58235091a 0x2ac16d82bb04c2 0x321a055c2a303de)))) (q (q (q (w 0x158c3408bb5135e 0x20ec09bc83d09a2 0x61c29185210262 0x148409b413b831a) (w 0x4dc003815c826f 0xc42383ad1086 0x19a4351811c826f 0x9424387250e5e)) (q (w 0x904123858d044e 0x1fe441d81370262 0xb6c15d813b12f2 0x211400188470546) (w 0xeb4421841105d6 0x94291896a804b 0x2ac10482db03da 0xb415187e10bae))) (q (q (w 0x210c20882eb108a 0x68c0018847075a 0xb614f8360804b 0x1c40d807904c5) (w 0x2ae0f783ad1086 0x5b40da807901b1 0x67a06cc1ef0f0e 0x7bc05580d900fe)) (q (w 0x211c1d688430bae 0x4ba03fc7e10006 0x211c3c380f3006e 0x175c10840ab8006) (w 0x2ac00188470fc2 0x71c3c381f703c2 0x7bc3f0407f80fe 0x9cc422407f80fe))))) (q (q (q (q (w 0x10441d6884305d6 0x6c41d40ab9036 0x2ae40d807f0156 0x366099823d0d41) (w 0x5cc0e086050e0d 0x36418d87e1036e 0x36641e87870c1a 0x4cc0c288b505b5)) (q (w 0x11ec06c82291222 0x266c18b84530826 0x6b42b1867b10d2 0x148c290883b107a) (w 0xa8c055800707b2 0x940018847107e 0x1044175884500fe 0x1aca055c3ad1086))) (q (q (w 0x2ae05580d98006 0xb409c8375036d 0x91c56c82d7138a 0x1fc05580d90546) (w 0x210c1758845004a 0x5c2012c411075a 0x13440ca407f8402 0xab41bc83ae8157)) (q (w 0x17f42a380c50c56 0x62c3f040c584ae 0xbac251845714c6 0x321c12187e081b3) (w 0xbac03b878701b2 0x158c0b740d9908a 0x74010805481e7 0x11ac22d8017802e)))) (q (q (q (w 0x200c4308054803b 0xf040ea82128043 0x27a097c563023b 0x27e2a881510622) (w 0x19e033806f00a9 0x94415406f846a 0x1f7400387de826f 0x42608482508277)) (q (w 0x10e151844f0085 0x51e0c1830f002d 0x366422865501b1 0x18c20a8c1ef01d9) (w 0x197403b8549003a 0x6fc147890c803b 0x6400e856b002e 0x66365848b00ee))) (q (q (w 0x1974183803d002d 0xf60468016803b 0x4264738109045d 0x57602c81590fc5) (w 0x1dc4ab807b002d 0x1fb403dc5fd0caa 0x175400287e102ba 0x33c10f814a82df)) (q (w 0x52e0f782750186 0x5be03c815102dd 0x5a03dc5d500f5 0x1aaa0b8c4e705a6) (w 0x5be0b781738932 0x52e3ee80050295 0xb601681b705ad 0x5cc0b7814b1035)))))))) (q (q (q (q (q (q (w 0x280406181d08297 0x7bc16680e504c2 0xba0b7c13b00f2 0xa0c65686f30e6e) (w 0xbe266831f1556 0x1f7c0ac81d90475 0xb420c1c005105a 0x86c666887106e6)) (q (w 0x4c1ec80f7029e 0x20b20a7c33b0306 0xa8c009823b024e 0x14740a781838532) (w 0x1640ac8848829f 0x4dc0a780c110b6 0x542060c14b02de 0xc8411b414b80f2))) (q (q (w 0x30432e83cf00f2 0xc3c11580168183 0x9840b583f0829f 0x1f740f782cd01ca) (w 0x582060c0c100f2 0x5a060c0c100f2 0x93435e41518946 0x7bc0a2819f039e)) (q (w 0x286a0a2c16d00f2 0x64c4554161864e 0x158c2e986550dd6 0x5b443d82e482d7) (w 0x53420e846682df 0x4f407980790256 0x2af42d783270ac6 0x7240b540f38182)))) (q (q (q (w 0x129c00b412b82da 0x8ec09587de827b 0x4ae06080050026 0x4ac09b814502b9) (w 0x3ce07980c1000a 0x4bc0ea80370c91 0x19742b185d3079e 0x3ce00280c101e6)) (q (w 0x4240f18169033d 0x30400288e700f2 0x158c0b740f381e6 0x3ce07987dd0182) (w 0x42609885931851 0x275200ac0bb0029 0x69a05dc29f0bea 0x8c563412b89a2))) (q (q (w 0x129c07a800e825f 0x25604a823a81eb 0xb942b5805302f9 0x17542d585b30ca2) (w 0x45c0fa80539916 0x18dc5308aaf0fda 0xe5c08280168263 0x175c2fe86550486)) (q (w 0x1409887df0476 0x4c632a8aac820b 0x3cc00982bb0209 0x86c0998284828b) (w 0xac41fc828700b2 0xa8c22789c5017a 0x4ce0a487e2817b 0x2f60a280bd01e5))))) (q (q (q (q (w 0x153c302809f00a9 0x14a04fcacd00ae 0x56c4b54053895a 0x2b3404f85ad1076) (w 0x44c0a380f100a6 0x3cc15d8005022e 0x27e05e87e1095a 0x27c2908b031079)) (q (w 0x4dc05e80f3095a 0x4cc3f2409f817a 0x4ce2ea8114817b 0x5c446e85af1471) (w 0x6c445a4147876a 0x51c3f184cd195e 0x18dc20880830fca 0x2b1c2278a7f1606))) (q (q (w 0x9c14941478c6e 0x6240c68a5d0d52 0x22d41c681ed0876 0x12f45cb850d0972) (w 0x2a0c53f81470046 0x20c22780f30c6e 0x9e0a2809f0822 0x148429181330179)) (q (w 0x27c07982bb004e 0x51651c8016804f 0x13441da89af064a 0x1f8c2e9856310d2) (w 0x4ec29085230fca 0xaec1ee814781e6 0x27c359809f004e 0x3140a840278c6e)))) (q (q (q (w 0x175432a8a9900ee 0xdcc0db409f814a 0x113c2bb8bc4818b 0x1f603e875c829b) (w 0x18543098453036d 0x20ec0a4813682a3 0x1fb42d58c8a82b7 0x175436584990c96)) (q (w 0x316400b415d8cba 0x175424c864b0c06 0xaec01383070cba 0x128462c801c82d3) (w 0x175c013865d0576 0x9c00881690fbe 0x158c08e8380803b 0x512013c3cf0cba))) (q (q (w 0x247c2cc85a90c06 0x175424c81610c96 0x476183865d01e6 0x148408e80270709) (w 0x3ca013c0f3000a 0x1ac02a411d820a 0x53c6188089028b 0x1d3c20c801f022e)) (q (w 0x8c3f08535025e 0xb8416d811d0546 0x7407980050c6e 0x1ac618401f800e) (w 0x58654a87e280d7 0x25ac03e803b128d 0x18c4222801502c2 0x195409385491772)))))) (q (q (q (q (q (w 0x1c04180050bfa 0xb6c14d800b0532 0x1fb200ac01d01e6 0x54200403b859a) (w 0x1429a80370076 0x364256801d01e6 0xde41a74015803e 0x6cc1f184790216)) (q (w 0xdc06880f5001e 0x1f8429a812f0e9e 0xb8416d82a30046 0x182c07980050c6e) (w 0x3e00f801d002a 0x5633d8057042d 0xb3401182a30239 0x7e17082db0fbe))) (q (q (w 0x3e003801d001e 0x7c32a8005011d 0xb6c15282a1014a 0x3c0e08007003a) (w 0xa6400c803a801f 0x74002815d05b6 0x8c1704019801e 0x6405a823a803f)) (q (w 0x3a00cc00f000e 0x7c090403782e6 0x7400c8cab006e 0x412007c00f0966) (w 0x247c41e811502b2 0x148c05e85d50822 0xcb4079800f0a42 0x2af42cd816a8033)))) (q (q (q (w 0x148c002814910a2 0xb3400c403781e6 0x3c2918521017a 0x5641ee401981e6) (w 0x247c41e87e50026 0xb6a03ec521105e 0x3c291801d0306 0x540a3408f81e6)) (q (w 0x1f4047801f0fc6 0x3c291801d0032 0x543f1401981e6 0x7e0688928803b) (w 0x3cc29082cd0fc9 0x1f600c800f004e 0x158c00e83cf0d39 0x3cc291800500fa))) (q (q (w 0x6400780270cba 0x1dc06a8638801f 0x86c0628bc48033 0x1fb400ec2a30176) (w 0x6626a87e10032 0x9e1e980ef1965 0x85400281310eca 0x3c104820f0032)) (q (w 0x14c08b401981e6 0x74013875880a7 0x83c104821509aa 0x3cc00780050032) (w 0x64002809e8033 0x18dc21187ec803b 0x6400e82cd09aa 0xb642868248803b))))) (q (q (q (q (w 0x19d43828725029a 0x9e2278a7f0d8a 0x7401383dd0fc1 0x854104820f0032) (w 0x1c041800f01e6 0x1ec3f6401989aa 0x89417c82fe803b 0x4e40bf87a90b22)) (q (w 0xb34003811c80fb 0x1d3a00ec005003a 0x1c141248023003e 0x29fc02c853915e2) (w 0x1c041844f004e 0x7e1078209042a 0xd9c047c3f7048d 0x20ec151826d0272))) (q (q (w 0x27c1668132813f 0x3cc00e801f0fc2 0xba00cc019001e 0x13c104807d05b2) (w 0x8ec31081270516 0x1c00780050c6e 0x1641ee401d81e6 0x824107801d004e)) (q (w 0x4ec417882b042a 0x3cc00380830032 0x19546474019801e 0x74013885a803b) (w 0x824107875d07a6 0x247c41e8855042a 0x3cc00c85210a46 0x9a00cc00f040e)))) (q (q (q (w 0x113c0e282150412 0x9e2df816a803b 0x1dc22b89e5002d 0x158c00782070caa) (w 0x2af45578238805f 0x6401785630c6e 0xbe00c802f0076 0x1d5c3a480b3035d)) (q (w 0xbc09d80950476 0x81c0798005042a 0x642b184f9001e 0x7c079402f800e) (w 0x1ea200fc02f001e 0xa8c09c8367011e 0x1d641e98060805f 0x1c415800f042a))) (q (w 0x7e00f80f30032 0x148c27c80370179 0x9c416403781e6 0x1401b87df0476) (w 0x6400980f30a46 0x27803e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139528367697166352),(1,123153825923159),(2,163),(3,66527433515093),(4,572010484829118496),(5,67),(6,127008962437172),(7,1148534461332889648),(8,123703179010133),(9,8322211925),(10,9408879935012694573097),(11,14631420108),(12,9408875428665696919637),(13,1876181),(14,37782843023114082890162217),(15,9408848400464755884117),(16,125909182636178),(17,12281348129),(18,15033172055),(19,9408848400464957349973),(20,802221719300356454291347898377),(21,120960574742580),(22,37782621554074615445553172),(23,4612154448319676325929),(24,2040039),(26,14362280022),(28,127007888695421),(30,119860458823823),(33,4612122914324916641824),(35,2109620688964945342835172097466404),(36,563017030140936269),(38,1071982619355881648),(40,53332153114644),(41,77077507502623843809681449),(42,9798992004),(43,140203236565127),(44,563005485268770869),(45,139649050722388),(49,963850594338021462),(50,114358941220999),(51,9799016488),(53,112711754195077),(54,69827377856572),(55,100617327550504),(57,9731907624),(60,1122344),(61,140204712845474),(63,9076626847212990693416),(65,876630),(66,1062970472298815621),(72,116009349562505),(73,139103053660244),(75,140203236532443),(76,120408805376147),(77,14295875717),(78,139102516093015),(82,16912449588),(83,16980287650),(84,127008023134343),(85,139103724937412),(86,12396648918379894784076),(87,968375087236694163),(88,968374537145409671),(90,139103322161238),(91,172884214057987323003512596798382260191264),(95,119860593524918),(96,1148544363044741160),(100,139102583701625),(102,8265109736052033847348),(104,1220660),(107,53332421566486),(109,1135023666544517213),(110,14295408692),(111,118211795263540),(121,140201960611880),(123,66526561099861),(124,1148541615004549206),(127,1144053407936053374),(131,117107921674292),(132,90718098579509),(134,116010758864948),(136,1013423726484660360),(138,135252682399796),(140,140752589643984),(143,136903426236500),(144,963886880704634976),(145,1139536064412590180),(146,623990998366908338002807816245),(148,4686036000755170132021),(149,139103724937421),(150,139103657795686),(154,134155117174932),(155,15034138720),(157,963886880704634984),(158,140202699505868),(159,130305886830728),(160,999899734134243470),(161,105015642783906),(162,80274080735366),(164,140203236565207),(165,1499176),(167,140201424306321),(168,309521885748574968614087933996),(169,127008694263944),(170,774709854475821097),(171,1026915284114505769),(172,1031393040654835765),(173,1148544913605689440),(175,136353737015396),(177,116560514449492),(178,14295679076),(179,100617059360808),(182,127005875298344),(185,17114603735),(186,140754200207543),(187,4612172464368526991401),(188,819750800901324841),(189,2576175538225075449395465035399212),(190,1035923583015108649),(191,454896551270432809),(192,1116994424627699753),(200,15090008667724762652704),(203,9150598488138068394000),(204,76775275971131501166633001),(205,38388006927186405009727496),(206,172884214057987323003660170750971936604192),(208,7932924201697253851176),(210,113809185407112),(212,1107998770581659792),(213,64986773391253539698565218),(219,4021840609816753848364),(220,9002839868166621528125),(221,69827377463343),(222,7859159749997756579892),(223,102266259734690),(225,2039848),(227,11879686184),(229,490925348289355796),(230,136901614297128),(233,13758505095),(237,2576175541549510750351607013744722),(238,1117016417478754424),(240,11879456808),(244,38388006931717495716503634),(247,12416639016),(248,127008761110663),(252,1035932928863944745),(253,134155922612429),(254,117110270623796),(255,69826371084375),(258,69822142816288),(261,436900846203306001),(268,74357940935342691024519315),(270,117112150016204),(272,1108002618603749428),(278,12282388532),(280,1117010917369774120),(285,138552828133500),(287,9076897063741529686068),(289,1148557006959206562),(290,68722496970784),(293,69822255308792517060386856),(295,137454054760658),(297,118209849516164),(298,16712114228),(300,16443416628),(301,2089185),(302,136349240860792),(303,14429913271),(304,104465954168998),(308,69827377741886),(309,4686036001857030864941),(311,12416639028),(312,572025878663061551),(313,7858875991880922210345),(316,959382182504931380),(317,100065491230773),(318,9076766475293845241988),(319,15369609352),(321,1819512527668027438),(326,76775054650748760080130184),(328,990906280989720749),(330,1121520017039089871),(334,1148548762098589886),(340,1139537163924217958),(343,139100905914530),(345,135805122830438),(346,16980090932),(348,1135011022429847605),(354,1117016417612955768),(355,8523220012053610373207),(370,140200014921894),(374,1121517267924459668),(381,2576175536713659888931101622157374),(382,1459212463857246212),(390,1031448024021835924),(393,8154397742013869072520),(401,123709353992340),(407,11611021448),(408,102266460979345),(412,16711983287),(420,13893091482),(423,114360820310158),(425,549493036447866899),(427,9371959417022582866041),(430,932334193106534532),(431,68010121097625910757654649),(434,855785096552194183),(435,4612140932571314167849),(438,53332622811168),(439,1745101),(440,1153045214430716119),(450,8486515701484524347494),(453,16980287670),(456,20605184110272963916698432820180697120),(460,968383332164452484),(461,119860459126863),(463,14905541226987667136544),(465,53330340814865),(466,563009331076177940),(467,64379912048927321551708201),(469,55529297059881),(474,16443547700),(475,436895898266763281),(484,120960574963764),(494,17114259508),(503,9002839868169843277876),(504,10000318548),(506,139102516822068),(509,14429610036),(519,1130537661654278292),(527,125906363392052),(530,17114521735),(531,16980041780),(533,136351723749428),(536,127006345191476),(540,136351656869941),(544,15101255893),(545,136904298913844),(554,16912310325),(559,112710814703750),(562,117662039064592),(568,123709756711120),(583,1139544861982810300),(625,17114554581),(627,1761487),(664,140204712902839),(666,53330475032593),(687,1648378493358686254),(694,139103590523025),(696,562979093835259945),(697,1144045712428351662),(758,17181909176),(775,572025878663061566),(779,999899734134243473),(785,15101296847),(788,139103724937380),(806,123709890871443),(811,463926291520200745),(819,1745041),(824,9335034403677772824780),(828,3318039),(829,140203236565158),(832,15369609380),(842,572025878663045173),(845,139104663568468),(851,17114579131),(861,16846086342),(864,1783483730447679532),(875,1010196854899879905402200621122),(877,9445881522749001294014),(881,3252549),(882,135255434215631),(883,3318085),(884,4686022489958167199788),(894,139102583947446),(898,3318097),(901,17114800343),(903,17114800357),(907,224851671531526),(908,9076811512391107272767),(910,112711687086220),(925,1143994578694602878),(931,1139515171947372727),(936,17114521813),(955,16712106167),(980,3837377668281373466665),(993,15503990919),(1017,2150098844208105591415721020260358),(1023,1117012568181407864),(1025,15369773189),(1031,1116972980930379896),(1033,1153052361860325581),(1041,115461003051155),(1074,118209782120595),(1076,140203236565190),(1081,51682885672982),(1087,51682885394454),(1091,32040297616812779986280454),(1094,1067469668241670228),(1103,31435797989182994966487072),(1104,15503909074),(1111,572025877991931983),(1112,14899929223),(1118,17181712604),(1120,1116974629257904180),(1123,262470492037476332793191841836),(1128,136903627571335),(1137,1026937276561793160),(1139,12415565864),(1141,13758939272),(1146,135254360342663),(1154,76473561164703735578198178),(1167,1035953266741813289),(1169,454896551270359060),(1171,69827377725500),(1173,16711622708),(1174,136903426252884),(1182,14295867528),(1188,436900846270783557),(1193,572010484829143110),(1195,16980336855),(1205,3837377660034230853670),(1213,16510574807),(1217,69827377725493),(1220,572010484829167686),(1237,16912310364),(1239,1148553160883396798),(1246,572010485164728352),(1247,68727664902197),(1248,1157562009875103927),(1253,115460667506835),(1254,14295687315),(1260,16980582615),(1262,12751888526),(1264,1507473),(1274,314470321470415540720478142508),(1278,17181712591),(1279,140752589553869),(1282,9335178535360133562461),(1307,15101116552),(1310,4464575992129231691817),(1321,752191854459879465),(1327,572010485097603104),(1335,1117010918779699320),(1338,140204712976567),(1372,8523595835),(1373,572025879535558743),(1380,108312969494662),(1383,15503909077),(1388,29140078370836),(1405,981902380337037398),(1411,118211594346631),(1418,382845004546236437),(1420,127008023117960),(1421,136354073288824),(1424,122408425186410819356295234),(1425,1004420928631717972),(1430,135254360342735),(1438,68727664844845),(1439,69827377872990),(1441,990904630581035153),(1443,114360954527884),(1466,17114800312),(1484,17181712606),(1486,1098999269653364869),(1487,1121517267790217349),(1491,16980287621),(1492,14765695109),(1498,140203236540623),(1502,133),(1515,1139548160517644476),(1517,15101296855),(1522,123153825849411),(1538,14430101639),(1539,1212551),(1540,15101255815),(1550,1212425),(1557,15503909011),(1560,112711754195080),(1573,16711852215),(1577,1819524075560099884),(1587,121504558719036),(1588,68727664771117),(1593,2072801),(1595,136349442162808),(1644,55528894341140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751177 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x182c22789ab0039 0x3c00f8523004e 0x7c291815b01e6 0x5cc00cc0f30032) (w 0x1d418980f8803b 0x4410388bd1732 0x177c0cb83d50cba 0x7400780f3042a)) (q (w 0x514051400f8032 0xf34198808901e2 0x45c30b8113010e 0x1d5400cc14f0d4e) (w 0x209c00282a30746 0x3c079881b0a62 0x1f7400ec3dd059a 0x90c09e401f801e))) (q (q (w 0x19542eb80050db6 0x9e166800f104e 0x8cc02a833100d5 0x1940be82e5046a) (w 0x5c1e68081168e 0xe8c25384af0eaa 0x7c01380050546 0x3c079881b0fba)) (q (w 0x7e00787dd07ba 0x2c8a013c139008d 0x1a0201bc00f0c6e 0x9c40e867b14a6) (w 0x30c201dc3691032 0x53c01d820700ea 0xe8c3aa8037059a 0x7c53a88270546)))) (q (q (q (w 0x1f7400e80f31036 0xb34218401d801e 0x3c3ee801f003a 0x424209401d84b6) (w 0x640a7847b024a 0x141f88075059a 0x1d54434831700ae 0x29d441382a30746)) (q (w 0x20740a48819001a 0x74290881f0a46 0x132006c00f01e6 0x7cc4d78017078e) (w 0x174c006801502f2 0xc9402b867b0ac6 0x207c291881d10d2 0x3c079801d0a42))) (q (q (w 0x25c4098016801b 0x206a00ac5630cba 0x21a41928015001a 0x1484291881f103a) (w 0x3600780f3003a 0x32007c08502a9 0x1e449e40158ea2 0x30c067873a8033)) (q (w 0x6840578066803b 0xf4050401f82da 0xf0c00b40379862 0xde0f08c31006e) (w 0x12ac07d871d002d 0xb240458617021e 0x144ab82af056e 0xd3c25581408077))))) (q (q (q (q (w 0xf600283c3011a 0xf345a1806508bd 0xf401d80170102 0x5a01dc00512ae) (w 0x255c01e803b08ee 0x15c40bf81b68077 0x16dc0e685e8807b 0x1faa023c2310bba)) (q (w 0x1400f404d93b2 0x11e023804c803f 0xf9406380a900a9 0x34c1188438809b) (w 0x11c435844f104a 0x32c47a8054808f 0xbb45cf83e50b9e 0x70c023404f87ca))) (q (q (w 0x6fc1198264808f 0x9f202bc0050286 0x2ea43f585dd139a 0x3a030c005104a) (w 0x58c06d400f8522 0x182c2278061009e 0xbdc32b404f888a 0x196002807a80c3)) (q (w 0x3e181800f0d01 0x216417b865702bd 0x10245ce8405009a 0x111434d882507ca) (w 0x136027886b008e 0x1ae6038bbd00a9 0x2c6c45080911631 0x13c4358c2b12ae)))) (q (q (q (w 0x15203bc00510b2 0x2ef421c807b90ca 0x6aa03ec0b9180e 0x133428f82e10576) (w 0x111c66c89f48103 0x8541d58081089a 0x1fac01d87630236 0x5c2a3800f109e)) (q (w 0x21b44ab84e71636 0x11c222807d00ca 0x134027886b101a 0x9dc12f403b80ee) (w 0xec4ec87ed008f 0x4b441e403b809e 0x13e3328370809b 0x13c00b83cb13fd))) (q (q (w 0x1f82027c2950cca 0x13a023c03b008e 0x210a023c047088a 0x11c222803b17b6) (w 0x11cc23080168077 0x2cb404d8054808f 0xf942ee89cd160e 0x1964bd8016809f)) (q (w 0xaba03bc005037d 0x141ae407d800a 0x21600289048103 0x29a044c0050285) (w 0x14088408d800a 0x2460028090811f 0x117a04ac0050441 0x141cc4097800a)))))) (q (q (q (q (q (w 0x1600281a08137 0x14a04fc24f002d 0x7a029c4ad059a 0x71c2c0401f83de) (w 0x59c02b85730a96 0x139c03c81ef000a 0x1c40cc40058bba 0x2c6202bc27f0d02)) (q (w 0x25ec4508b1b0122 0x203a048cc2b0bb2 0x28603480e310ca 0x30c04d88eb14dd) (w 0x1e41188439177a 0x26c030833c8147 0x28442780e70186 0x2c6c3ff825300ae))) (q (q (w 0x1774273897b177a 0x18642c80a30fd6 0x10940298c770871 0x213a029c0610146) (w 0x14a030c05902b2 0x301404040538122 0x24608f87dc8103 0x167c4e081f904cd)) (q (w 0x9dc3bb85ed11a2 0x1fb2050c5cf0062 0x70c05087ef1306 0xec029870b13b2) (w 0x74c16284c08077 0x2862cc840e80a7 0xb1a051c923109d 0x19c07240a782da)))) (q (q (q (w 0x2a60f7824a80cf 0x5b4133806f00fd 0x19a037c1ef0bb6 0x19e06981ef139a) (w 0x39a057c2c90519 0x2ce4e680d304ba 0x10e2045c08b13b9 0x2cc3f540bb81a6)) (q (w 0x209403080128167 0x18601d88350166 0x260a059c14b0fd5 0x21ac1e784c1088a) (w 0x2f6030884318e6 0x31dc3e180570145 0xb1415180b30172 0x31cc435886d017a))) (q (q (w 0xae202bc0611086 0x40c2d280870352 0x97407888230202 0x11b43f5805701ce) (w 0x21b405e82c5093e 0x15e030884318e6 0x39c0ee805318ed 0x15c03a83d1011e)) (q (w 0x210c12d80611086 0x5d408f405380c2 0x18600d885080af 0x12e2043c33910a5) (w 0x6ec3f9408f8722 0x2ce0e180528147 0xe2a05ec6670ec9 0x15e029865f00ae))))) (q (q (q (q (w 0x14c02b8c4b0fd9 0x31628f83a680af 0xc60188c4b0fc9 0xc40628c4b02c9) (w 0x2cc02980570546 0x4a018c0530122 0x21c3f7405780b2 0x113c1518053124e)) (q (w 0xc401d80350026 0x9dc38787e280b3 0x94029805916ea 0x9202cc03b006a) (w 0xd4018805900ae 0x27f400b40318076 0xf3c45e811908da 0x14c018803b8cca))) (q (q (w 0x14e154885a8063 0x20ba02bc5d90565 0x1fba02cc85d002a 0x20da043c7df002a) (w 0x20fa048c86f002a 0x1fb2059c5291576 0x72c1d240c58192 0x13442d40c7854e)) (q (w 0xde0398036809b 0xa0c4638b210415 0x2ed42b7829c80e7 0x35600680fe8197) (w 0x5a06cc00d1051 0x1b5a065c0cb09c6 0x87404f40ef88a2 0x11a419186230142)))) (q (q (q (w 0x28e15180a2813f 0x9a016c0c70059 0x148c0bb836706ea 0x7a2063c2a30062) (w 0x3c6009800707b2 0xbe0188523005d 0x2d609b80b5106d 0x54a079c14b0fbd)) (q (w 0x1c6207ac0f300f2 0x4a402640f98bba 0x1f9400581ef01f2 0x3cc07a803100b2) (w 0x20f400f87e0809b 0x98200fc0f3009a 0x1f7c15d81ef02da 0x136417800b0252))) (q (q (w 0x641928471002d 0x9403c83cf146e 0x1bc0904059803e 0x3e613d803081eb) (w 0x104402c80f50061 0x19c1c24059803e 0x7c2088059004a 0x1643f2401f8062)) (q (w 0x1bc3ef401f803e 0x46c3a74025959e 0x138c15d803705ba 0x31415180190196) (w 0x13e400f84110fde 0x1fa00cc031004a 0xde0f7816d0bb6 0x2ea00cc0790032))))))) (q (q (q (q (q (q (w 0x177c0128019014e 0x6601884f9003e 0x9601885df0175 0x2a402cc6950fb9) (w 0x13e400f84830032 0x3401b87ee803f 0x1be03c80310032 0x1bc00c801f0475)) (q (w 0x6427c823b009a 0xdc37e401f80de 0x6600c8079003e 0x120c0288b1510e5) (w 0x139c032401f9312 0x1e419388eb006f 0x6627c801900ae 0x20da026c0d3013d))) (q (q (w 0x19c0124051811a 0x15c06087ee80af 0x1f72032c0310032 0x6424187e501e2) (w 0x484032803100ae 0x3cc0a5803100ae 0x30c04d88ea80af 0x255c21c8bbd017e)) (q (w 0x1e42ef87ed09ce 0x21a032c03100ae 0x15c208806500b2 0x2f6a02cc031004a) (w 0xa8c3f08927088a 0x21c032805900ae 0x16601880570822 0x6401b83c70009)))) (q (q (q (w 0x1642ee8031002a 0x604076400580ae 0x6600280310bbe 0x1a402a80c301f1) (w 0x13c00cc01900e2 0x166150807280af 0x1965de8c0700f5 0x209c03e80930c65)) (q (w 0xbdc1e3833c80df 0xf5c058806f07fa 0x4fc051859d0b66 0x1040348b070d76) (w 0x30c06780970136 0x139c20880830016 0x2e456c85dd006e 0x15c00c8065000a))) (q (q (w 0x1060328018806f 0x12e414c8a050121 0x85408d82e30086 0x74c2ce847b0ece) (w 0x2c1c45886bb027e 0x20a404d801701c6 0x30c0678c0504a6 0x14005801d01a6)) (q (w 0x25ec01880150822 0xdc42380410bba 0x5600c8031002a 0x30c0678c0900a9) (w 0x14400ac0150082 0x12c38b80ee802f 0x89c43f8953115e 0x12415e803d0b26))))) (q (q (q (q (w 0x183c241892700da 0x1400582710be2 0x5405a401d8546 0x54012813a806f) (w 0x18c05740258062 0xa6403e83a30eae 0x10600a8137000a 0x5e00a80171031)) (q (w 0x162021c01b0245 0x297c102829b076e 0x14005811b0746 0x692025c015026e) (w 0x224042834901fa 0x1f4247832f0ce2 0x542b68075015e 0x15042df8031001a))) (q (q (w 0x104044808a80a3 0x2020c2b700fa 0x354418804b00a2 0x15e018801507e6) (w 0xcbc03b80890e8d 0x16600a8075015e 0x9402580010082 0xc400680d51062)) (q (w 0x5441b801707e6 0x5c2598036802f 0xa8c1d18004802f 0x10600a8465002e) (w 0x3440c86951071 0x5c00a80310082 0x872020c015026e 0x171418684090c46)))) (q (q (q (w 0x12025c46901a6 0x20b2031c03104e6 0x10400b80630096 0x2e460e404b802a) (w 0xbc0a8802d0336 0x6ec17d82bd0be2 0xa8c493844b08a6 0x5c002800b1032)) (q (w 0x1041ab84b31062 0x54018804b001a 0x221c3718028802f 0xa6c0f680450d82) (w 0x14d44b5818f0542 0x115400382150746 0x1409c8031002e 0x4dc00d8851017a))) (q (q (w 0xc400a8017013a 0x31c3ad4029809a 0xa8c1d180070036 0xa40188005002e) (w 0xa63338015026e 0x5c00380c70009 0x134014402d8062 0x13f41a980e08053)) (q (w 0x17dc4a9855f063a 0x1cdc1ef81ff01ae 0xe7c0c8808f0cf2 0x408d82050012) (w 0x14241802500a2 0x20840068829026e 0xa441380150016 0x260188017000e)))))) (q (q (q (q (q (w 0x221c37382fd1479 0xe7c1b6805f00ba 0x46c0c7896b040a 0xa8402c8001042a) (w 0x120c55c80250532 0x20840068829026e 0x5400281390052 0x60188017000e)) (q (w 0x1ea4013836b1291 0x4dc24180050002 0xa40068829002a 0x207400b8031000e) (w 0x1c01488270012 0x209a000c031002e 0x5c003802918e6 0x4da000c0010062))) (q (q (w 0x344148015003a 0x5c00380291042 0xd7a004c0010062 0x188c260800f092a) (w 0x11144df8537079e 0x415185f10c2a 0x1c002800d1052 0x540148031002e)) (q (w 0xb400040098012 0x4004881c8003 0xc400b80070052 0x148c00a80428003) (w 0x2600280310002 0x59400d8039123d 0x4291800900c2 0x2062004c0050062)))) (q (q (q (w 0xf1c007401782b2 0x15c40c400f8a86 0x5400484b30032 0x17fc10c8632803b) (w 0x2b2433881d7046a 0x18a4372830b02aa 0x148c009888d0156 0x2411d812b0b7e)) (q (w 0x6426881f10bb6 0x14290801500a6 0xda012c0010062 0x5411d8025003a) (w 0x2400b801d8012 0x2ae401e4017802a 0x254c2c982a3137e 0x1242ab8511062e))) (q (q (w 0x9c455d84d10bb6 0x20a440f85f10906 0x7400c80010a42 0xc4004800d000a) (w 0x5e00e8159002e 0x2642ce81fb15f5 0x176c37280c31046 0x13440f8880300aa)) (q (w 0x5c09b83850032 0x1401885210012 0xd7a00ec0150002 0xfc43268099001e) (w 0x200c02a85db0dca 0x13440f8801d0022 0x5c09b83850032 0xc429080150012))))) (q (q (q (q (w 0x4da007c001000a 0x20b44298011003e 0x24006800f103a 0x1400a80010a46) (w 0xad45eb40018062 0x16cc0de40058002 0x406e82b507ea 0x11d405080048013)) (q (w 0x41a002c00101ba 0x1104066400f8002 0x20402340118002 0x41f283c907f6) (w 0x5e00088e6802b 0x406883fb00d5 0x7606880e88033 0x643ef401f8002))) (q (q (w 0x17c407b81da804b 0x31406480db07b2 0x104400d84d50fba 0x9400d800d0fde) (w 0x24ac00e40258fd6 0x92013c001003b 0x37200ec001003a 0x412a40258002)) (q (w 0xb600082588053 0x8b2017c0010769 0x446040318002 0xe6000823e806f) (w 0xf7201ec0011255 0x41f740418002 0x11600083fa8087 0x107a023c00101bd)))) (q (q (q (w 0x4213404b8002 0x14e000842a80a3 0x25202bc00104f1 0x40fe40598002) (w 0x17e00080a480bb 0x9ba030c0010219 0x406840638002 0x1ae000844280cb)) (q (w 0xaa011c0010045 0x408a402b8002 0x8602280208003 0x169403289cb00a9) (w 0x843f040458b4e 0xec3f04021803a 0x6c01081210fd6 0x364412401b803a))) (q (q (w 0x20d40068838803b 0xd9402280388043 0x19402180e50112 0x18c0258031005e) (w 0x11c00a401b8036 0x238c19483f0802b 0x6c00b807901d6 0x1f7c00a87dc805f)) (q (w 0x14d44f08754802b 0x18c00082bb005e 0x600a804f0bba 0x19c0ab803301c9) (w 0x9402e80630086 0x206400d802d0062 0x20aa000c0150002 0x54000881b0022)))))))) (q (q (q (q (q (w 0x4600b801e8003 0x2da00ac44d113d 0x297c2f8844f18d2 0x5c028805e802f) (w 0x442918205002a 0x8c418882d0fea 0x20d43ef801b1056 0xf4000c0010032)) (q (w 0x42e780290bd2 0x600085df006a 0x314c0bd87050159 0x14a42ac826b0092) (w 0x13341348b3f057a 0x562f884830a3a 0x14004854902ad 0x4402f801b174e))) (q (q (w 0x8ec02880c8800b 0x4c00288250822 0xe6c37440058002 0x5459e813506de) (w 0xb42f884830fc6 0x2600d80250016 0x12413882450339 0x22009c4830be2)) (q (w 0x405980130046 0x169402c40098016 0x55c4de803f00ae 0x8c031805d0086) (w 0x2401b87eb0062 0x6c01683f30002 0x4a004c0050022 0x2e0008be50166)))) (q (q (q (w 0x8c3f185230275 0x6c00084110016 0x394411825c8017 0x1943f5806300c2) (w 0x14004800b0027 0x2002c0270022 0x2d2000c0050006 0x1f7a001c4b30882)) (q (w 0x6e463340058882 0x1401880630056 0x41f9802d0006 0x484031801e8007) (w 0x42598019000b 0x1ac00940038006 0xe00180350002 0x12cc002804d0001))) (q (q (w 0xe00180010822 0xec00180530fd6 0x6401040018002 0x16c02e87ee8007) (w 0x2dd2002c0011052 0x26000801d125a 0x39c034800f00a9 0x24005c025177a)) (q (w 0x1c0014005800a 0x1443688530a46 0x6c00880010016 0x400687ea8003) (w 0x9c00080410016 0x0 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  intro h14 h27 h28 h32 h44 h58 h59 h64 h75 h76 h78 h79 h100 h108 h116 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751177 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4089,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),Z2161,(R u121 Z3138 121)⟩,⟨(R u78 Z288 78),(R u21 Z1449 21),Z2387,Z3352⟩,⟨(R (R u78 Z719 78) u80 80),(R u100 Z1749 100),Z2613,Z3670⟩,⟨Z989,(R u101 Z1938 101),(R u120 (R Z2908 u116 116) 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1229 u96 96),(R (R Z2219 u75 75) u108 108),Z3197⟩,⟨(R Z404 u80 80),(R u32 Z1511 32),(R u79 Z2418 79),Z3473⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1788 u36 36),Z2656,Z3769⟩,⟨(R Z1041 u116 116),(R u101 Z1987 101),(R u121 Z2935 121),Z4016⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2320 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z481 u12 12) u14 14),(R (R Z1579 u15 15) u27 27),(R (R Z2483 u80 80) u108 108),Z3521⟩,⟨Z906,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2790 120),Z3870⟩,⟨Z1076,(R u120 Z2045 120),(R u121 Z2978 121),Z4036⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4157,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R Z1388 u75 75),(R u78 Z2362 78),Z3302⟩,⟨(R (R (R Z533 u12 12) u15 15) u27 27),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2560,Z3633⟩,⟨Z946,(R u101 Z1896 101),(R Z2830 u56 56),Z3913⟩,⟨(R u85 Z1112 85),(R u57 Z2080 57),Z3091,(R Z4056 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4093,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u32 Z1187 32),(R Z2166 u108 108),Z3155⟩,⟨(R u79 Z331 79),(R u21 Z1462 21),Z2399,Z3412⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1753 100),(R (R Z2619 u59 59) u179 179),Z3697⟩,⟨(R (R Z1011 u28 28) u148 148),Z1958,(R u57 Z2923 57),Z4001⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4123,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1254 57),Z2276,Z3202⟩,⟨(R u1 Z414 1),(R Z1525 u14 14),Z2425,Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1800 100),(R u37 (R u21 Z2716 21) 37),Z3813⟩,⟨(R u21 Z1050 21),(R u101 Z1997 101),(R u121 Z2939 121),Z4021⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1319,Z2332,Z3259⟩,⟨(R u78 Z491 78),(R u79 Z1596 79),(R (R Z2487 u80 80) u108 108),Z3557⟩,⟨Z923,(R u37 Z1874 37),(R u120 Z2794 120),Z3899⟩,⟨(R u21 Z1081 21),(R u100 Z2050 100),(R u121 Z2982 121),Z4041⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4161,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R Z1392 u75 75),(R u78 Z2368 78),Z3317⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),(R u37 (R u1 Z1672 1) 37),(R (R Z2567 u58 58) u178 178),Z3641⟩,⟨Z969,Z1905,(R u120 Z2840 120),Z3981⟩,⟨(R u21 Z1131 21),(R u121 Z2100 121),(R (R Z3102 u108 108) u116 116),(R Z4060 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4099,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1194,Z2170,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z346 79),(R u85 Z1488 85),Z2409,Z3420⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),Z1757,(R Z2641 u116 116),Z3747⟩,⟨Z1016,(R u37 Z1969 37),(R u57 Z2927 57),Z4006⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4127,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 Z1271 121),(R u37 Z2287 37),Z3208⟩,⟨(R u65 Z441 65),(R u78 Z1543 78),Z2429,Z3498⟩,⟨Z883,Z1817,(R u101 (R u85 Z2742 85) 101),Z3820⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2009,(R u121 Z2943 121),Z4026⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1335,Z2343,Z3263⟩,⟨(R u78 (R u76 Z497 76) 78),(R Z1601 u96 96),(R u121 Z2516 121),Z3599⟩,⟨Z928,(R u37 Z1882 37),Z2798,Z3904⟩,⟨(R u85 Z1104 85),(R u100 Z2055 100),(R u121 Z3029 121),Z4045⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1424,Z2372,Z3321⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 (R u65 Z1698 65) 101),(R Z2590 u116 116),Z3647⟩,⟨Z979,(R u37 Z1910 37),Z2850,(R Z3985 u27 27)⟩,⟨(R u21 Z1144 21),Z2112,(R u57 Z3106 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u120 Z1218 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z400 u80 80),Z1500,Z2414,Z3427⟩,⟨(R u79 (R Z776 u75 75) 79),Z1782,(R Z2645 u116 116),Z3754⟩,⟨(R Z1037 u116 116),(R u37 Z1974 37),(R u121 Z2931 121),Z4012⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4132,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1288,(R u101 Z2311 101),Z3226⟩,⟨Z459,(R Z1548 u96 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3505⟩,⟨Z898,(R u100 Z1857 100),Z2770,Z3854⟩,⟨(R u85 Z1066 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2974 121),Z4031⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4151,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1340,Z2356,(R u120 Z3295 120)⟩,⟨(R u76 Z501 76),(R u32 Z1620 32),Z2548,Z3610⟩,⟨Z933,(R u101 Z1890 101),Z2823,Z3909⟩,⟨(R u85 Z1108 85),(R u57 Z2067 57),(R u121 Z3039 121),(R Z4051 u27 27)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u76 Z1434 76),Z2376,Z3326⟩,⟨(R u78 Z654 78),Z1729,Z2594,Z3663⟩,⟨Z983,(R u101 Z1933 101),(R u120 Z2894 120),Z3991⟩,⟨(R u85 Z1166 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3118 57),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4090,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1171 85),Z2163,(R u121 Z3143 121)⟩,⟨(R u78 Z290 78),(R u21 Z1452 21),Z2388,Z3353⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1750 100),(R (R Z2615 u59 59) u179 179),Z3689⟩,⟨Z990,(R u101 Z1939 101),(R u120 Z2909 120),Z3998⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4119,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1235,(R (R Z2220 u75 75) u108 108),Z3198⟩,⟨(R Z405 u80 80),(R u32 Z1513 32),Z2420,Z3475⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1796 100),Z2662,Z3773⟩,⟨(R u21 Z1044 21),(R u101 Z1988 101),(R u121 Z2936 121),Z4017⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2325,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 (R u76 Z486 76) 78),(R u79 Z1591 79),(R (R Z2484 u80 80) u108 108),Z3522⟩,⟨Z908,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 Z2791 120),Z3871⟩,⟨(R u21 Z1077 21),(R u120 Z2047 120),(R u121 Z2979 121),Z4037⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4158,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1389,(R u78 Z2365 78),(R u120 Z3304 120)⟩,⟨(R u76 Z605 76),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3635⟩,⟨(R Z957 u27 27),(R u101 Z1898 101),(R u120 Z2837 120),Z3915⟩,⟨Z1128,Z2086,(R (R Z3099 u108 108) u116 116),(R Z4057 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4094,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1188,(R Z2167 u108 108),Z3158⟩,⟨(R u79 Z334 79),(R u85 Z1475 85),(R Z2404 u15 15),Z3415⟩,⟨(R u79 Z764 79),(R u100 Z1754 100),(R (R Z2620 u59 59) u179 179),Z3742⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1959 37),(R u57 Z2924 57),Z4002⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4124,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1256 u27 27),(R u37 Z2278 37),Z3205⟩,⟨(R u1 Z415 1),(R u78 Z1532 78),(R u79 Z2426 79),Z3493⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1801 100),(R u37 (R u21 Z2719 21) 37),Z3814⟩,⟨(R u21 Z1052 21),(R u101 Z1998 101),(R u121 Z2940 121),Z4023⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1325,Z2335,Z3260⟩,⟨(R u78 Z492 78),Z1597,Z2488,Z3559⟩,⟨Z924,(R u37 Z1875 37),(R u120 Z2795 120),Z3900⟩,⟨(R u21 Z1083 21),(R u120 Z2051 120),(R u121 Z3026 121),Z4042⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4165,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z1393 u75 75),Z2369,Z3318⟩,⟨(R (R u76 (R Z615 u75 75) 76) u108 108),(R u37 (R u1 Z1677 1) 37),Z2586,Z3642⟩,⟨Z970,(R u37 Z1906 37),(R u120 Z2841 120),Z3982⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),(R (R Z3103 u108 108) u116 116),(R Z4062 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4100,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u32 Z1196 32),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z349 u69 69),(R u85 Z1490 85),Z2411,Z3422⟩,⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z1758,(R Z2642 u116 116),Z3749⟩,⟨Z1020,(R u37 Z1970 37),(R u57 Z2928 57),Z4007⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4128,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 Z1274 121),(R u37 Z2290 37),Z3209⟩,⟨(R u65 Z449 65),Z1544,Z2435,Z3500⟩,⟨Z894,(R u100 Z1845 100),(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨(R u85 Z1060 85),Z2011,(R u121 Z2944 121),Z4027⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1337,Z2346,Z3291⟩,⟨(R u78 (R u76 Z498 76) 78),(R u32 Z1608 32),Z2537,Z3602⟩,⟨Z929,(R u37 Z1885 37),Z2799,Z3905⟩,⟨(R u85 Z1105 85),(R u120 (R u100 Z2056 100) 120),(R u121 Z3036 121),Z4047⟩⟩,⟨⟨(R u76 Z184 76),(R u76 Z1428 76),(R u78 Z2373 78),Z3322⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 (R u65 Z1703 65) 101),(R Z2591 u116 116),Z3649⟩,⟨Z980,(R u37 Z1911 37),Z2858,(R Z3986 u27 27)⟩,⟨(R u85 Z1156 85),Z2117,(R u57 Z3111 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4115,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u120 Z1221 120),Z2207,Z3187⟩,⟨(R Z401 u80 80),(R u32 Z1501 32),(R u79 Z2415 79),Z3428⟩,⟨(R u32 Z797 32),Z1784,Z2646,Z3755⟩,⟨(R Z1038 u116 116),(R Z1983 u167 167),(R u121 Z2932 121),Z4013⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4133,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1294,(R u101 Z2313 101),Z3231⟩,⟨Z469,Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3506⟩,⟨Z899,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2771,Z3866⟩,⟨(R u85 Z1068 85),(R u100 Z2042 100),(R u121 Z2975 121),Z4032⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z1368,Z2358,Z3296⟩,⟨(R u78 Z503 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2551,Z3612⟩,⟨Z936,(R u101 Z1891 101),Z2824,Z3910⟩,⟨(R u85 Z1109 85),(R u57 Z2070 57),(R u121 Z3040 121),(R Z4052 u27 27)⟩⟩,⟨⟨(R u78 Z284 78),(R u76 Z1436 76),Z2382,Z3327⟩,⟨(R u78 Z705 78),Z1732,Z2600,Z3665⟩,⟨Z984,(R u101 Z1934 101),(R u120 Z2905 120),Z3992⟩,⟨(R u85 Z1167 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3129,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4091,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1180,(R Z2164 u108 108),(R u121 Z3144 121)⟩,⟨(R u78 Z291 78),(R u21 Z1456 21),Z2390,Z3357⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1751 100),(R (R Z2616 u59 59) u179 179),Z3694⟩,⟨Z1002,(R u101 Z1940 101),(R u120 (R Z2910 u116 116) 120),Z3999⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4121,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1242 57),(R (R Z2221 u75 75) u108 108),Z3200⟩,⟨Z406,(R u32 Z1515 32),(R u79 Z2421 79),Z3488⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1797 100),Z2700,Z3810⟩,⟨(R u21 Z1046 21),(R u101 Z1995 101),(R u121 Z2937 121),(R Z4018 u27 27)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4139,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3240⟩,⟨(R u76 Z488 76),Z1592,(R Z2485 u80 80),Z3524⟩,⟨Z920,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 Z2792 120),Z3872⟩,⟨(R u21 Z1078 21),(R u100 Z2048 100),(R u121 Z2980 121),Z4039⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4159,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1390 u75 75),Z2366,(R u120 Z3307 120)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u80 80),Z1659,(R (R Z2563 u58 58) u178 178),Z3637⟩,⟨(R Z962 u27 27),(R u101 Z1901 101),(R u120 Z2838 120),Z3916⟩,⟨Z1129,(R u121 Z2093 121),(R Z3100 u116 116),(R Z4058 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4097,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u32 Z1190 32),Z2168,Z3166⟩,⟨(R u79 Z335 79),(R u85 Z1481 85),(R Z2406 u15 15),Z3417⟩,⟨(R u79 Z770 79),Z1755,Z2636,Z3745⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1960 37),(R u57 Z2925 57),Z4003⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4125,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1265 121),(R u37 Z2281 37),Z3206⟩,⟨(R u1 Z420 1),Z1533,(R u79 Z2427 79),Z3495⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨(R u21 Z1053 21),(R u101 Z1999 101),(R u121 Z2941 121),Z4024⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1328,Z2340,Z3261⟩,⟨Z495,(R u79 Z1598 79),(R u57 Z2490 57),Z3560⟩,⟨Z925,(R u37 Z1878 37),Z2796,Z3901⟩,⟨(R u21 Z1085 21),(R u120 Z2053 120),(R u121 Z3027 121),Z4043⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4166,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1422,(R u78 Z2370 78),Z3319⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),(R u37 (R u1 Z1678 1) 37),(R Z2588 u116 116),Z3644⟩,⟨Z971,(R u37 Z1907 37),(R u120 Z2842 120),Z3983⟩,⟨(R u21 Z1140 21),(R u121 Z2106 121),(R (R Z3104 u108 108) u116 116),(R Z4063 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4101,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u32 Z1199 32),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z353,(R u85 Z1493 85),(R u79 Z2412 79),Z3424⟩,⟨(R (R u79 Z774 79) u80 80),Z1763,(R Z2643 u116 116),Z3752⟩,⟨Z1021,(R u37 Z1971 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4008⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1277 121),(R u101 Z2304 101),Z3210⟩,⟨(R u65 Z450 65),(R u78 Z1545 78),Z2439,Z3501⟩,⟨Z896,(R u100 Z1848 100),(R u101 (R u85 Z2746 85) 101),Z3824⟩,⟨(R u85 Z1061 85),Z2020,(R u121 Z2945 121),Z4028⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1338,(R Z2353 u14 14),(R u120 Z3292 120)⟩,⟨(R u76 Z499 76),(R u32 Z1609 32),Z2541,Z3606⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),Z2804,Z3907⟩,⟨(R u85 Z1106 85),(R u120 Z2057 120),(R u121 Z3037 121),Z4048⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1429,(R u78 Z2374 78),Z3323⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R u65 Z1704 65) 101),Z2592,Z3651⟩,⟨Z981,(R u37 Z1913 37),(R u120 Z2888 120),Z3989⟩,⟨(R u85 Z1157 85),Z2124,(R u57 Z3112 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4116,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u120 Z1224 120),(R Z2217 u108 108),Z3192⟩,⟨Z402,(R u32 Z1504 32),Z2416,Z3430⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),Z1785,Z2649,Z3756⟩,⟨(R Z1039 u116 116),(R u101 Z1985 101),(R u121 Z2933 121),Z4014⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4134,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1296,(R u101 Z2316 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z479,(R u32 Z1557 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3517⟩,⟨Z901,(R (R u100 Z1866 100) u108 108),(R Z2776 u56 56),Z3867⟩,⟨(R u85 Z1073 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2976 121),Z4033⟩⟩,⟨⟨⟨Z147,Z4153,Z147,Z147⟩,Z1369,(R u78 Z2359 78),(R u120 Z3298 120)⟩,⟨(R u78 Z504 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2553,Z3613⟩,⟨Z942,(R u101 Z1894 101),Z2826,Z3911⟩,⟨(R u85 Z1110 85),(R u57 Z2074 57),(R u121 Z3041 121),(R Z4054 u27 27)⟩⟩,⟨⟨Z286,(R u76 Z1440 76),Z2383,Z3328⟩,⟨(R u78 Z706 78),(R Z1734 u36 36),Z2606,Z3666⟩,⟨Z985,(R u101 Z1936 101),(R u120 (R Z2906 u116 116) 120),Z3995⟩,⟨(R u85 Z1168 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3132 121),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4092,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1182,(R Z2165 u108 108),(R u121 Z3150 121)⟩,⟨(R u78 Z293 78),(R u21 Z1458 21),Z2394,Z3359⟩,⟨(R u78 Z722 78),(R u100 Z1752 100),(R (R Z2618 u59 59) u179 179),Z3696⟩,⟨(R (R Z1010 u28 28) u148 148),Z1957,(R u120 (R Z2911 u116 116) 120),Z4000⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4122,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1245 57),(R Z2222 u75 75),Z3201⟩,⟨(R u1 Z408 1),Z1518,(R u79 Z2424 79),Z3489⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1799 100),(R u37 (R u21 Z2710 21) 37),Z3811⟩,⟨(R u21 Z1049 21),(R u101 Z1996 101),(R u121 Z2938 121),Z4020⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4140,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2330,Z3258⟩,⟨(R u76 Z489 76),(R u79 Z1595 79),(R (R Z2486 u80 80) u108 108),Z3525⟩,⟨Z922,(R u37 Z1873 37),(R u120 Z2793 120),Z3898⟩,⟨(R u21 Z1080 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z2981 121),Z4040⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4160,(R u76 Z175 76),(R u76 Z175 76)⟩,(R Z1391 u75 75),Z2367,(R Z3313 u96 96)⟩,⟨(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),(R u37 (R u1 Z1666 1) 37),(R (R Z2565 u58 58) u178 178),Z3639⟩,⟨Z967,(R u101 (R Z1904 u69 69) 101),(R u120 Z2839 120),Z3917⟩,⟨(R u21 Z1130 21),(R u121 Z2096 121),(R Z3101 u108 108),(R Z4059 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4098,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u32 Z1193 32),(R Z2169 u108 108),Z3168⟩,⟨(R u79 Z343 79),(R u85 Z1487 85),(R Z2408 u15 15),Z3418⟩,⟨(R (R u79 (R Z771 u75 75) 79) u80 80),Z1756,Z2639,Z3746⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1961 37),(R u57 Z2926 57),Z4004⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4126,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u121 Z1268 121),(R u37 Z2284 37),Z3207⟩,⟨(R u65 Z437 65),(R u78 Z1536 78),(R u79 Z2428 79),Z3496⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨(R u21 Z1057 21),(R u101 Z2000 101),(R u121 Z2942 121),Z4025⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4145,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1331,Z2341,Z3262⟩,⟨(R u78 (R u76 Z496 76) 78),(R u79 Z1599 79),Z2511,Z3598⟩,⟨Z927,(R u37 Z1879 37),Z2797,(R Z3902 u27 27)⟩,⟨(R u85 Z1103 85),(R u120 (R u100 Z2054 100) 120),(R u121 Z3028 121),Z4044⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4167,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u76 Z1423 76),(R u78 Z2371 78),Z3320⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R u101 (R u65 Z1692 65) 101),(R Z2589 u116 116),Z3645⟩,⟨Z972,(R u37 Z1908 37),Z2849,Z3984⟩,⟨(R u21 Z1142 21),(R u121 Z2109 121),Z3105,(R Z4064 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u120 Z1215 120),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3183 u58 58) u190 190)⟩,⟨Z385,Z1496,Z2413,Z3425⟩,⟨(R (R u79 (R Z775 u75 75) 79) u80 80),Z1765,(R Z2644 u116 116),Z3753⟩,⟨Z1023,(R u37 Z1972 37),(R u121 Z2930 121),Z4011⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4131,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1282,(R u101 Z2310 101),Z3211⟩,⟨(R Z455 u75 75),(R u78 Z1546 78),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3503⟩,⟨Z897,(R u100 Z1851 100),Z2753,Z3825⟩,⟨(R u85 Z1064 85),Z2026,(R u121 Z2973 121),Z4029⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1339,(R Z2354 u14 14),Z3293⟩,⟨(R u76 Z500 76),(R u32 Z1614 32),Z2547,Z3608⟩,⟨Z932,(R u101 Z1889 101),Z2806,Z3908⟩,⟨(R u85 Z1107 85),Z2064,(R u121 Z3038 121),Z4049⟩⟩,⟨⟨(R u100 Z186 100),(R u76 Z1430 76),(R u78 Z2375 78),Z3325⟩,⟨(R u78 Z651 78),Z1712,(R Z2593 u116 116),Z3661⟩,⟨Z982,(R u101 Z1932 101),(R u120 Z2893 120),Z3990⟩,⟨(R u85 Z1159 85),Z2135,(R u57 Z3117 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1227 120),(R (R Z2218 u75 75) u108 108),Z3196⟩,⟨(R Z403 u80 80),Z1507,(R u79 Z2417 79),Z3471⟩,⟨Z830,(R Z1787 u36 36),Z2651,Z3765⟩,⟨(R Z1040 u116 116),(R u101 Z1986 101),(R u121 Z2934 121),Z4015⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4135,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1305,(R u101 Z2317 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z480 u12 12) u14 14),(R u32 Z1562 32),(R Z2482 u108 108),Z3519⟩,⟨Z903,(R (R u100 Z1867 100) u116 116),(R Z2777 u56 56),Z3868⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2044 100),(R u121 Z2977 121),(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z153,Z4156,Z153,Z153⟩,Z1372,Z2361,(R u120 Z3301 120)⟩,⟨Z505,(R (R (R u32 Z1630 32) u64 64) u160 160),Z2557,Z3632⟩,⟨Z943,(R u101 Z1895 101),(R Z2829 u56 56),Z3912⟩,⟨(R u85 Z1111 85),(R u57 Z2076 57),Z3052,(R Z4055 u27 27)⟩⟩,⟨⟨(R u78 Z287 78),(R Z1442 u96 96),Z2385,Z3351⟩,⟨(R (R u78 Z718 78) u80 80),(R Z1735 u36 36),Z2610,Z3668⟩,⟨Z988,(R u101 Z1937 101),(R u120 (R Z2907 u116 116) 120),Z3996⟩,⟨(R u85 Z1169 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3137 121),Z4088⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
