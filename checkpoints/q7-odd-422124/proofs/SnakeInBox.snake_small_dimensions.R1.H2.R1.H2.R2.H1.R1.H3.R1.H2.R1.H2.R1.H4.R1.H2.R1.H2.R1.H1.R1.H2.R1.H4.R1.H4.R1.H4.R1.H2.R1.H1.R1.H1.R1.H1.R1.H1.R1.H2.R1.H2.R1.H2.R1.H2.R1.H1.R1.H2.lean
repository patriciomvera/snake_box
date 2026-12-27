import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2080943 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044931) (lf 57349) (lf 57349)) (lf 11611185293) (lf 53331750395977) (lf 811091)) (node (lf 92919001325701) (lf 32988905898004) (lf 123159866572952) (lf 3195139)) (node (lf 5838675991) (lf 1581247) (lf 6913040483) (lf 3211601)) (node (lf 811043) (lf 119311039013063) (lf 132506789404841) (lf 131951865233436))) (node (node (node (lf 4630683653) (lf 1925204) (lf 4630683653) (lf 4630683653)) (lf 11745419407) (lf 132506252353737) (lf 16980549813)) (node (lf 113811198713999) (lf 12953493673) (lf 51133398294557) (lf 3326229)) (node (lf 13745371906056) (lf 1859779) (lf 9003074085041039229124) (lf 3309933)) (node (lf 1026915284316102788) (lf 12175328519692063703106) (lf 1941613) (lf 13087604776))) (node (node (node (lf 4765048839) (lf 126459138850916) (lf 4765048839) (lf 4765048839)) (lf 62126769446953) (lf 51132995625029) (lf 2072701)) (node (lf 3422724115) (lf 68723839311931) (lf 139103053652125) (lf 3244331)) (node (lf 990895282651873420) (lf 1630279) (lf 128108608413863) (lf 9664225296)) (node (lf 26940786663461) (lf 6241755149) (lf 130307497500845) (lf 117659824472116))) (node (node (lf 40133852209157) (lf 3959840787) (lf 119311441649815) (lf 1958079)) (node (lf 46731190509573) (lf 103916399665309) (lf 14967070935) (lf 3350935)) (node (lf 794649) (lf 127007083520135) (lf 7047274537) (lf 109961363914776)) (node (lf 1433773) (lf 6375989319) (lf 16040714415) (lf 12885778496)))) (node (node (node (node (lf 1106053) (lf 13422461000) (lf 1106053) (lf 1106053)) (lf 8707709976289488437388) (lf 62127843385361) (lf 2056437)) (node (lf 110512261177481) (lf 1564839) (lf 6376087635) (lf 3293443)) (node (lf 10268893331) (lf 4362575921) (lf 59930162520133) (lf 3244381)) (node (lf 29139809902597) (lf 128107132035209) (lf 128108474212521) (lf 12885426211))) (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 16040452239) (lf 8855446076609906966728) (lf 7986798679)) (node (lf 3288473609) (lf 1531963) (lf 53332555767837) (lf 3195173)) (node (lf 102814874558611) (lf 55531042054213) (lf 9003074083391570215076) (lf 3309935)) (node (lf 56627600613383) (lf 1695939) (lf 68727060930605) (lf 123156577386536))) (node (node (node (lf 11208351879) (lf 15435915366) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 50583239802948) (lf 68726792364093)) (node (lf 14161191059) (lf 35738221977645) (lf 6510338139) (lf 3178801)) (node (lf 778267) (lf 56630687899719) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 468400752277372964) (lf 14027432077) (lf 62129856897103) (lf 12080472116))) (node (node (lf 40134926016521) (lf 12148170899) (lf 999917878962176198) (lf 137454927200446)) (node (lf 83418980732527781374738436) (lf 106115557073053) (lf 53332690051153) (lf 3293509)) (node (lf 4362313753) (lf 127008023044231) (lf 62129454227497) (lf 125354526933016)) (node (lf 1417261) (lf 14027448519) (lf 62129722499121) (lf 13422362691)))) (node (node (node (node (lf 1597575) (lf 126457259802696) (lf 1597575) (lf 1597575)) (lf 7449468967) (lf 123709085573321) (lf 2056419)) (node (lf 7379454317793767399556) (lf 12819161239) (lf 14967070931) (lf 3211529)) (node (lf 14429659287) (lf 1597507) (lf 57731139018789) (lf 3318163)) (node (lf 88253503491431971867082756) (lf 8560262138234951729288) (lf 1080992018976014504) (lf 15033172003))) (node (node (node (lf 13221666949) (lf 131955757547606) (lf 13221666949) (lf 13221666949)) (lf 26941189333009) (lf 6107603027) (lf 8255135803)) (node (lf 792713258540826760) (lf 4228341811) (lf 105181121531399715726917660) (lf 3326245)) (node (lf 1286173) (lf 97926681079912863791333380) (lf 56631493189671) (lf 3219847)) (node (lf 11342766215) (lf 1679437) (lf 110016382146554406048989228) (lf 15771959336))) (node (node (node (lf 13356032135) (lf 16108052592) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 50583239688212) (lf 563017030879117372)) (node (lf 1220629) (lf 68723839311901) (lf 6376087639) (lf 3309875)) (node (lf 516111) (lf 56630151012359) (lf 62129454243941) (lf 138548129792016)) (node (lf 97318121824393) (lf 15906611405) (lf 13503521126143666798638) (lf 12885450816))) (node (node (lf 79791760605864921497911300) (lf 1482805) (lf 999917328870719638) (lf 1974497)) (node (lf 99516339658901) (lf 139100905906333) (lf 15101321437) (lf 3342663)) (node (lf 4362280977) (lf 44535120453701) (lf 7584161865) (lf 131951596797976)) (node (lf 4094009381) (lf 13893165199) (lf 508967238012370992) (lf 14362001475)))) (node (node (node (node (lf 1409359877) (lf 14362001492) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 123709085556937) (lf 1859763)) (node (lf 95118293082253) (lf 1482905) (lf 9224371956933029675162) (lf 3178773)) (node (lf 1253401) (lf 811075) (lf 468429893160960036) (lf 3342691)) (node (lf 125905424130181) (lf 745549) (lf 1007723) (lf 16912449571))) (node (node (node (lf 1543577607) (lf 15033262176) (lf 1543577607) (lf 1543577607)) (lf 26941055115281) (lf 14698602707) (lf 16980598971)) (node (lf 936845489248239752) (lf 16845873339) (lf 139103053766813) (lf 3309863)) (node (lf 6241624093) (lf 125907571875973) (lf 4353900032388126785574) (lf 83572547584016)) (node (lf 15503581351) (lf 6241755205) (lf 132507057823949) (lf 12080144436))) (node (node (lf 22541666164743) (lf 8855301943827363070096) (lf 531476438915366934) (lf 16980484285)) (node (lf 46732801122323) (lf 95507501207548606221221916) (lf 15101321435) (lf 3277117)) (node (lf 532509) (lf 118211393167559) (lf 7584161895) (lf 98966247473176)) (node (lf 876589) (lf 1695823) (lf 132507192058031) (lf 117660629778496))) (node (node (lf 110511187370119) (lf 33538661720085) (lf 123709622395033) (lf 16175079617)) (node (lf 1237015) (lf 4362592315) (lf 15101305049) (lf 3260747)) (node (lf 10625756967207180632080) (lf 468418346611163204) (lf 132506789404901) (lf 105563585773596)) (node (lf 11879686309) (lf 1712209) (lf 974899) (lf 15301640259))))) (node (node (node (node (node (lf 155653) (lf 16107724912) (lf 155653) (lf 155653)) (lf 15906218149) (lf 62127843418185) (lf 811059)) (node (lf 110511187370117) (lf 12685058213) (lf 6376104027) (lf 3227907)) (node (lf 47830433718279) (lf 1564859) (lf 106993846205060452603936802) (lf 3244369)) (node (lf 1351717) (lf 119310502125705) (lf 128108608430249) (lf 138548935098396))) (node (node (node (lf 4630814725) (lf 16107044948) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 123709085524113) (lf 16443547829)) (node (lf 113261375783055) (lf 12953493657) (lf 68725718605853) (lf 3244321)) (node (lf 14563877013) (lf 1613893) (lf 9003074085041039229092) (lf 3342701)) (node (lf 1368103) (lf 1695949) (lf 68727060930661) (lf 109962437656616))) (node (node (node (lf 10134560903) (lf 15301697636) (lf 10134560903) (lf 10134560903)) (lf 62125695639569) (lf 51132995624981) (lf 68727732019293)) (node (lf 3422740499) (lf 33539064504349) (lf 1135030266232520908) (lf 3260715)) (node (lf 8117414155484147122316) (lf 47834058006599) (lf 131407143297191) (lf 13087408144)) (node (lf 22542605918217) (lf 14027432133) (lf 8855504637150434525356) (lf 123157382692916))) (node (node (lf 40134925950981) (lf 11289668610479358230546) (lf 122609976631447) (lf 1827007)) (node (lf 46732801187861) (lf 139100906021045) (lf 14967038159) (lf 3178821)) (node (lf 532497) (lf 127008023109831) (lf 57731273269289) (lf 10201235480)) (node (lf 1532077) (lf 7449731143) (lf 8855513644349823500462) (lf 15772155968)))) (node (node (node (node (lf 1204357) (lf 117661166649416) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 62128917192721) (lf 2007267)) (node (lf 110512261243017) (lf 1564823) (lf 8255168603) (lf 3326211)) (node (lf 118207768879251) (lf 35738289143856) (lf 59930162520101) (lf 3277149)) (node (lf 55528894308389) (lf 8560262142083443769540) (lf 132506789159081) (lf 13422362659))) (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 8781505959783715618958) (lf 8855446076609906966672) (lf 2056315)) (node (lf 5435957257) (lf 4228358203) (lf 68725718556749) (lf 3227941)) (node (lf 120409073885339) (lf 46734143692805) (lf 9003074085041038983332) (lf 3342703)) (node (lf 10846892702916925472774) (lf 1794255) (lf 68726792429645) (lf 125355600674856))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 106114751783057) (lf 50583239802900) (lf 68727664902236)) (node (lf 10403111059) (lf 35738221977629) (lf 53332690001999) (lf 3244337)) (node (lf 188431) (lf 47833655336967) (lf 1071984270166769830) (lf 123154966773776)) (node (lf 468396903785332744) (lf 14832738501) (lf 62129856897071) (lf 15772057652))) (node (node (lf 40134926082057) (lf 1532083) (lf 999917878962176150) (lf 2072817)) (node (lf 86321931657363) (lf 103915996946589) (lf 6510338141) (lf 3342661)) (node (lf 6509797401) (lf 7896134315035445444742) (lf 7047258185) (lf 126454038577176)) (node (lf 3288703013) (lf 16040730831) (lf 508967238281003088) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 13422649416) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 132505178595529) (lf 2056403)) (node (lf 9887797121271134789636) (lf 104465551376534) (lf 14967070875) (lf 3227913)) (node (lf 14429642899) (lf 565315) (lf 59930162274341) (lf 3162467)) (node (lf 88255274378863047984037892) (lf 8560262142083443769480) (lf 893035) (lf 15301640227))) (node (node (node (lf 13221798021) (lf 138552827412566) (lf 13221798021) (lf 13221798021)) (lf 62125695688745) (lf 5704933395) (lf 13946297033705294348346)) (node (lf 936828446616682632) (lf 4501284810151336230938) (lf 105181121517887267174711324) (lf 3162407)) (node (lf 33537051025429) (lf 97926681115943859833552900) (lf 61029808136231) (lf 3277179)) (node (lf 15503532199) (lf 5436448837) (lf 110016824881924623630434348) (lf 131952670539816))) (node (node (node (lf 7305658333200028598407) (lf 16912449643) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 1761367) (lf 68726725247036)) (node (lf 15944596496403) (lf 33538661785629) (lf 6376054863) (lf 3178813)) (node (lf 778255) (lf 56630687883271) (lf 7047274597) (lf 85772107743256)) (node (lf 8560081976655523119240) (lf 14832738445) (lf 13503516619794991923246) (lf 13087801408))) (node (node (lf 84122371432583) (lf 33538661834789) (lf 123709622509769) (lf 1974465)) (node (lf 99516339626117) (lf 9298023808194401697964) (lf 15101321433) (lf 3162443)) (node (lf 6509764625) (lf 40136939708425) (lf 7584161833) (lf 138548666662936)) (node (lf 7315234853) (lf 16040845519) (lf 508966138500743216) (lf 14362894422)))) (node (node (node (node (lf 2483101701) (lf 15033172052) (lf 2483101701) (lf 2483101701)) (lf 11879702671) (lf 132505178579145) (lf 1728691)) (node (lf 112710479126669) (lf 1581225) (lf 1810525) (lf 3227925)) (node (lf 1677910037) (lf 1614019) (lf 486445941139210276) (lf 3178861)) (node (lf 125906229502117) (lf 876621) (lf 1941739) (lf 98967321215016))) (node (node (node (lf 4764803079) (lf 15772418144) (lf 4764803079) (lf 4764803079)) (lf 62125695672361) (lf 14430134419) (lf 2056411)) (node (lf 1204243) (lf 9224227824150620029082) (lf 139103322218701) (lf 3326247)) (node (lf 846763051944411276) (lf 125907840311429) (lf 4353927054535982366758) (lf 92368640737296)) (node (lf 15503515783) (lf 7315497029) (lf 132507057823917) (lf 13087703092))) (node (node (lf 40133852209159) (lf 1466419) (lf 531472590289027094) (lf 9335178535360133824700)) (node (lf 46731190542357) (lf 95509714830349899919622172) (lf 123710025162959) (lf 3326269)) (node (lf 794653) (lf 127007486189767) (lf 62129454243913) (lf 105563317338136)) (node (lf 483375) (lf 5436465223) (lf 16040911055) (lf 123158187999296))) (node (node (lf 84122371432581) (lf 32988906012708) (lf 123159866687688) (lf 138554573062336)) (node (lf 1677910035) (lf 4362592303) (lf 15101272273) (lf 3293515)) (node (lf 303139) (lf 468414498119122952) (lf 128108608659657) (lf 10469670940)) (node (lf 12685025453) (lf 53331750412361) (lf 1007715) (lf 15435874371))))) (node (node (node (node (node (lf 155655) (lf 16912449603) (lf 155655) (lf 155655)) (lf 15906349229) (lf 62128917192781) (lf 679987)) (node (lf 110512261111941) (lf 9002857884217955877012) (lf 8255152219) (lf 3252619)) (node (lf 5838659603) (lf 1564847) (lf 15504023779) (lf 3293521)) (node (lf 29140078370853) (lf 128106595147913) (lf 132506789388489) (lf 11274616867))) (node (node (node (lf 9463472261) (lf 16912449620) (lf 9463472261) (lf 9463472261)) (lf 12819226767) (lf 132505178546321) (lf 974951)) (node (lf 113261375774854) (lf 12953395353) (lf 53332555767885) (lf 3326241)) (node (lf 14563877001) (lf 46734412161093) (lf 8707908163813707907236) (lf 3211631)) (node (lf 25841275035655) (lf 1679555) (lf 62129722662989) (lf 11274977320))) (node (node (node (lf 11208302727) (lf 131956697071716) (lf 11208302727) (lf 11208302727)) (lf 62126769446929) (lf 46734814781461) (lf 68727732019261)) (node (lf 3025491222364862709779) (lf 68723570860085) (lf 1826911) (lf 3309867)) (node (lf 990895282651824268) (lf 56630151028807) (lf 1071984270166999238) (lf 109960827043856)) (node (lf 26940786647049) (lf 14832771277) (lf 9298240007368015970476) (lf 125356405981236))) (node (node (lf 22541666230281) (lf 1482931) (lf 118211661586583) (lf 16846282943)) (node (lf 46732801122309) (lf 139100906021021) (lf 1008928926708973774) (lf 3227973)) (node (lf 794641) (lf 118211393151111) (lf 7584161893) (lf 117657945423896)) (node (lf 1532079) (lf 7449862223) (lf 1974385) (lf 131954281152576)))) (node (node (node (node (lf 1597573) (lf 123158724870216) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 101553310987325458780586000) (lf 2007251)) (node (lf 7379454317793297612932) (lf 1368215) (lf 4501428942933745877018) (lf 3350935)) (node (lf 10268893319) (lf 1581245) (lf 55531981545509) (lf 3342685)) (node (lf 55528088969221) (lf 7969930299079227113608) (lf 1080992019110461608) (lf 688163))) (node (node (node (lf 11074117765) (lf 14362173526) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 1728595) (lf 8389615707)) (node (lf 5436219409) (lf 4094124083) (lf 51132995575837) (lf 3260709)) (node (lf 119857237680274) (lf 55531042086981) (lf 1892455) (lf 3252619)) (node (lf 10847144907794593103878) (lf 1794243) (lf 68726792429613) (lf 126455112319016))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 46734747664404) (lf 68727664902204)) (node (lf 14161207443) (lf 68723839311925) (lf 6510338135) (lf 3162419)) (node (lf 516119) (lf 56629748359175) (lf 1071983720075411622) (lf 9664552976)) (node (lf 468400752277372936) (lf 15906480325) (lf 62129856700463) (lf 131953475846196))) (node (node (lf 79790579942186610048679940) (lf 1466515) (lf 972895731106496662) (lf 2072801)) (node (lf 99516339626131) (lf 139100905971885) (lf 6510338129) (lf 3211591)) (node (lf 4362313745) (lf 8486430125394151096454) (lf 7047258153) (lf 10201423896)) (node (lf 4094042157) (lf 14966972615) (lf 508967238281003056) (lf 688195)))) (node (node (node (node (lf 106662426886276) (lf 131954818023496) (lf 106662426886276) (lf 106662426886276)) (lf 4058562945784431820814) (lf 114912858284177) (lf 2056371)) (node (lf 86321394720901) (lf 1581237) (lf 14698569883) (lf 3326217)) (node (lf 14429642887) (lf 581699) (lf 486445941139456068) (lf 3228003)) (node (lf 88255274414894044026257412) (lf 8560262142083443753096) (lf 909419) (lf 15435874339))) (node (node (node (lf 7231862348606289805445) (lf 125359358771296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446959) (lf 6107619411) (lf 2072827)) (node (lf 936845489248256140) (lf 12819341499) (lf 139103322218715) (lf 3211559)) (node (lf 4093878293) (lf 125907840344261) (lf 4353927054535982596166) (lf 3309947)) (node (lf 127004935774343) (lf 6241787981) (lf 110016824868412175078228012) (lf 138549740404776))) (node (node (node (lf 1122313) (lf 16913358972) (lf 1122313) (lf 1122313)) (lf 8855301943827497320616) (lf 52232641372183) (lf 139105067180221)) (node (lf 46730922074131) (lf 68723570810925) (lf 12913153249393756520526) (lf 3195197)) (node (lf 778303) (lf 98531217785703672605851654) (lf 57731273498697) (lf 10200834072)) (node (lf 385069) (lf 15906480269) (lf 16175194343) (lf 109964048269376))) (node (node (lf 92918464454791) (lf 33538661834773) (lf 123709622509721) (lf 1843393)) (node (lf 810731505810817156) (lf 9298023808194401632412) (lf 15101321425) (lf 3195211)) (node (lf 6510092313) (lf 44535120453641) (lf 62129453998121) (lf 92369446043676)) (node (lf 7315365933) (lf 14966972559) (lf 8892402629997261095088) (lf 15033172035)))) (node (node (node (node (lf 4630585349) (lf 15435874388) (lf 4630585349) (lf 4630585349)) (lf 16040468655) (lf 114912724066449) (lf 1126034062429536434)) (node (lf 112710479093893) (lf 1581209) (lf 53332555817045) (lf 3277077)) (node (lf 13745439023113) (lf 1630403) (lf 130307497681061) (lf 3195245)) (node (lf 125906229436549) (lf 745551) (lf 1958123) (lf 105564391079976))) (node (node (node (lf 2617434119) (lf 131956428636256) (lf 2617434119) (lf 2617434119)) (lf 62126769446957) (lf 14698569875) (lf 2056379)) (node (lf 1543675923) (lf 1548349) (lf 123709890863261) (lf 3162411)) (node (lf 990878240020267148) (lf 918844288368394372) (lf 131407277777095) (lf 98965710602256)) (node (lf 1035923583082487942) (lf 5167947789) (lf 139104127590605) (lf 109963242962996))) (node (node (lf 40134925950983) (lf 3959857203) (lf 122610110881991) (lf 2056383)) (node (lf 46730922074117) (lf 95509714816837451367415836) (lf 15101321431) (lf 3277119)) (node (lf 204817) (lf 127008023060679) (lf 62129454243881) (lf 10201096216)) (node (lf 876603) (lf 6376005711) (lf 16040911023) (lf 125357211287616))) (node (node (lf 92918464454789) (lf 32988906012692) (lf 123159866687640) (lf 3162371)) (node (lf 47830433718291) (lf 1432179870104240174) (lf 1013431976714764496) (lf 3342667)) (node (lf 319523) (lf 468418346611163144) (lf 128108608659625) (lf 117658213859356)) (node (lf 15906250925) (lf 62127843434569) (lf 1007699) (lf 15436636262))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913031292) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 62128917192777) (lf 549504032302579762)) (node (lf 110511187435657) (lf 1564851) (lf 6241869851) (lf 3260675)) (node (lf 5838659591) (lf 1581121) (lf 1876069) (lf 3178845)) (node (lf 55528357437477) (lf 114912455598217) (lf 132506789388457) (lf 12080021539))) (node (node (node (lf 10000343173) (lf 123159664394326) (lf 10000343173) (lf 10000343173)) (lf 16040583343) (lf 132506252353681) (lf 974935)) (node (lf 1140957193) (lf 105565197238424) (lf 68725987057749) (lf 3178789)) (node (lf 972861642219094152) (lf 55530505183301) (lf 9003056068993060733092) (lf 3285391)) (node (lf 56628003282983) (lf 1794253) (lf 68727060930637) (lf 117659019165736))) (node (node (node (lf 13355786375) (lf 138553766936676) (lf 13355786375) (lf 13355786375)) (lf 91882494649641645491191824) (lf 51132995510293) (lf 68727731888189)) (node (lf 10134659219) (lf 68723570860061) (lf 53332690034775) (lf 3326251)) (node (lf 221207) (lf 43435608825863) (lf 1071984270166999206) (lf 9664364560)) (node (lf 57727649128485) (lf 15906513101) (lf 1957999) (lf 126455917625396))) (node (node (lf 40133852274697) (lf 12550840499) (lf 122609976533143) (lf 16040845503)) (node (lf 83417800140907063963435012) (lf 139101174472885) (lf 1843297) (lf 3260741)) (node (lf 794689) (lf 127007486173319) (lf 62129454227529) (lf 123155503644696)) (node (lf 128655344124076) (lf 4058707078566841466894) (lf 62129856946225) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 125357748158536) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 101553901350691461298487312) (lf 2007219)) (node (lf 7379454317793767399558) (lf 12013854871) (lf 14832853147) (lf 3178761)) (node (lf 118207768879239) (lf 1581233) (lf 59930430971973) (lf 3211615)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 1080992019110232232) (lf 14362001443))) (node (node (node (lf 13221601413) (lf 15772336214) (lf 13221601413) (lf 13221601413)) (lf 35737416622121) (lf 5839167571) (lf 8389615675)) (node (lf 2951695233922430500872) (lf 8254890043) (lf 68725718556701) (lf 3309861)) (node (lf 119859250946194) (lf 55531042021381) (lf 61029808365639) (lf 3187075)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 110016824881924623630630988) (lf 11275165736))) (node (node (node (lf 13355901063) (lf 16107044971) (lf 13355901063) (lf 13355901063)) (lf 97318390276241) (lf 414377900465750036) (lf 68727664771132)) (node (lf 14161240211) (lf 68723839311917) (lf 6510338127) (lf 3277107)) (node (lf 778263) (lf 56630687948871) (lf 1908841) (lf 131951059927056)) (node (lf 468400752277356552) (lf 13758931085) (lf 13503521126143666995278) (lf 138550545711156))) (node (node (lf 79791760533807327459983364) (lf 12550824083) (lf 999917878962077846) (lf 2072769)) (node (lf 86321931657349) (lf 139100905971869) (lf 53332622934096) (lf 3227975)) (node (lf 6510092317) (lf 1646665) (lf 57731139051561) (lf 15771828248)) (node (lf 7315267629) (lf 16040714439) (lf 4169459615997977296944) (lf 1597524)))) (node (node (node (node (lf 1089541) (lf 138551887888456) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 123709085573265) (lf 1859795)) (node (lf 95117487743109) (lf 1482921) (lf 16846119067) (lf 3244301)) (node (lf 963853893275631750) (lf 680003) (lf 486445941139456036) (lf 3309923)) (node (lf 125905692598437) (lf 647245) (lf 876643) (lf 16107044899))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 35737416605737) (lf 5839151123) (lf 16980599003)) (node (lf 936845489248256136) (lf 12685107355) (lf 123709890977949) (lf 3227943)) (node (lf 6241361941) (lf 112713432342661) (lf 4353927054535982596134) (lf 3342715)) (node (lf 11745419399) (lf 7315529805) (lf 139104396091621) (lf 105565196386356))) (node (node (node (lf 22541129293831) (lf 138554572243056) (lf 22541129293831) (lf 22541129293831)) (lf 8855301943827497287824) (lf 531476438915366982) (lf 16980549821)) (node (lf 46731190509587) (lf 68723570810909) (lf 123710025195735) (lf 3244349)) (node (lf 237593) (lf 98531217821735768159698950) (lf 57731273498665) (lf 92369177608216)) (node (lf 483373) (lf 8707854109071898083468) (lf 132507192058063) (lf 12885590080))) (node (node (lf 110510650499207) (lf 29140480991253) (lf 119311441666201) (lf 16980385985)) (node (lf 810733704834072708) (lf 1564735) (lf 123709890961617) (lf 3244363)) (node (lf 6510092305) (lf 44535120437257) (lf 7047028777) (lf 98966515908636)) (node (lf 3984766962290204639244) (lf 16040714383) (lf 1007735) (lf 15033983072)))) (node (node (node (node (lf 2483200005) (lf 876628) (lf 2483200005) (lf 2483200005)) (lf 12819226791) (lf 123709085556881) (lf 16980549861)) (node (lf 3154255887) (lf 1384601) (lf 68725718605909) (lf 3293461)) (node (lf 1677893641) (lf 1728707) (lf 134706081112293) (lf 3244397)) (node (lf 810742502202318980) (lf 876635) (lf 2056427) (lf 11274838056))) (node (node (node (lf 4764917767) (lf 138553498501216) (lf 4764917767) (lf 4764917767)) (lf 35737416572945) (lf 981902380672499858) (lf 16846119099)) (node (lf 1812111379) (lf 35738222026805) (lf 139103322218653) (lf 3195179)) (node (lf 990895282651873428) (lf 1026932878448541828) (lf 131407277777063) (lf 105562780467216)) (node (lf 1384489) (lf 7315628109) (lf 139104127590573) (lf 12080283700))) (node (node (lf 22541666164741) (lf 3557187603) (lf 122610110881943) (lf 1958111)) (node (lf 46732801155093) (lf 106115557187741) (lf 15101321423) (lf 3326271)) (node (lf 532505) (lf 118210990497927) (lf 7047274569) (lf 13087473688)) (node (lf 10994736881380318609442) (lf 7449747535) (lf 131407143362735) (lf 126456722931776))) (node (node (lf 110510650499205) (lf 29140413874196) (lf 119311374549144) (lf 3187075)) (node (lf 1677910023) (lf 12953575611) (lf 1859683) (lf 3178833)) (node (lf 417827) (lf 468418346611146760) (lf 132506789404873) (lf 123155772080156)) (node (lf 12684992677) (lf 62128917192783) (lf 1007667) (lf 1925187))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115a319c5990c65 0x132c22b48598692 0x118c272485b869e 0x118e30d84910526) (w 0x4ea248c42f08b1 0x112242ec1ff0402 0xe3a42fc64b0bfa 0x37c13e48618b06)) (q (w 0x1494305852a90c7 0x14ae30c85468a4b 0x4f40a282b7025d 0x17e4302845890cb) (w 0x21a6217844a90cf 0x21ae26d835908dd 0x17c2436c7310de9 0x11dc413486f8ab2))) (q (q (w 0x11e44054871901a 0x14a438c87108ea 0x180428c487386be 0x16de2db852090eb) (w 0x21de14e829f0f39 0x21dc3ab829b0eb5 0x21ee0d9854890f3 0x1f543ef887d86ba)) (q (w 0x152243fc7d90f3a 0x21f43ab488186ba 0x220e3b587650ec2 0x1f5443f85830fbd) (w 0x160c441487f8f3a 0x220e3b587610eae 0x1f6a442c35d08d9 0x11ba443c7d508f2)))) (q (q (q (w 0x222e26e888986be 0x1bea31cc6390575 0x77c1d086c50e22 0x223e1af8014911b) (w 0x1b1e0ef868d0d8d 0x1e6a448c6030a31 0x225614c8893853e 0x225e1c883c30725)) (q (w 0x1eba44cc1f903cd 0x10bc226489b853e 0x1dc42b28768913b 0x228618181e6913f) (w 0x2222447c31d111d 0x1814226488989ae 0x1b1636281de9147 0x49a452c5a30ca5))) (q (q (w 0x25405848a7810e 0x22ae31f861c9153 0x21b61d0886d0e49 0x1ce2456c1830391) (w 0x1cb434148af80d2 0x22ce00386c11163 0x148429382030b89 0xb8c17681e68407)) (q (w 0x1c45886f685db 0x1cb437b48b18742 0x22de2de8520916b 0x79a45cc5bd0a45) (w 0x1a2a172c2e505e2 0x18ec30e468b8d1a 0x22ee30085148d1b 0x9ac30e48bd8892))))) (q (q (q (q (w 0x230621c863f117f 0x15a4461c18b0391 0x231e300844c918b 0x112a464c6370c39) (w 0x1462465c4a901c6 0x1f52466c18b0ade 0x79a467c7dd0652 0x16a432648d18c7a)) (q (w 0x2356194844891a7 0x1a46bc0db0eed 0x112a341c6850d06 0xdea342c27f0c0a) (w 0x10e445548d98ade 0x236603588d89157 0x236e3de83290f89 0x192a46ec2cd0c9d))) (q (q (w 0x34422848df8776 0x6be0d781e691c3 0x238e203857506f9 0x9f2459c8b303bd) (w 0xb3406f88e58bfe 0x1e743cd88e791ba 0x237416688e491d3 0x23ae203837891cb)) (q (w 0x192a360c6c103bd 0x1452476c44b0bfa 0x1bdc1d048ef8bf6 0xbac17081e68def) (w 0x23ce3f1877911e3 0x112447ac5fd0c9d 0xca42b3837891ef 0x23ee12088c491f3)))) (q (q (q (w 0x23247ec8a304fd 0x37c13f48ff8052 0x235e06f88d69203 0x1cea481c0950289) (w 0x148a482c06b00ce 0xc8c22649078b7e 0x242e25284489213 0x19f633f867d000d)) (q (w 0xaea33fc59f11a1 0xae417a48d184d6 0x26405a42f5840a 0x243e2ff864e921b) (w 0x6cc3ce491184fa 0x2dc04d84289227 0x10bc46549158162 0x24662d1864a922f))) (q (q (w 0x246e2d482d50c99 0x19a215bc2b705e5 0x1de2179c63d0606 0xfa427e491d85ae) (w 0x9fc3018516923f 0x248e11080a49243 0x249603585750399 0x1522493c4af0895)) (q (w 0x2408b49298a0a 0x17740f341178016 0x10e426b84689257 0x44c21d846c925b) (w 0x1ac0328744925f 0xb7c17481e69263 0xba6467844c85bf 0x1932499c5050a8d)))))) (q (q (q (q (q (w 0xd042a649358b46 0x10241bf49378b8e 0xe3249dc0691273 0x150c334493d8646) (w 0x15dc2b08810927f 0x250e25788689283 0x22624a2c34908b5 0x11c2a442198432)) (q (w 0x251e31384909133 0x163a4a4c5050a99 0xac293494b8a9a 0x1a2e3458006929b) (w 0xdfa4a7c4dd08dd 0x10242f9495180d2 0x15cc2b6884492a7 0x228618288a092ab))) (q (q (w 0xe4a4abc5010a6d 0x1374235495986c2 0x25762e3866892b7 0x257e120823f0e9d) (w 0x14e215cc2b90c39 0x12405849618a02 0x38c4934963808a 0x259e282854492cb)) (q (w 0x1f924b4c1fd0a45 0x25b639f896b8486 0xcc41d088b50dc9 0x25be2d185a7116b) (w 0x25c62bb85731029 0x68601682010341 0x178a491c0491245 0xc741b645e38b3a)))) (q (q (q (w 0xdae18e836a86db 0xcfa21fc31f087d 0xc6c19e433f8636 0x21ae239886a867b) (w 0x17122e1c59b0b85 0x195417a459b8b36 0x16be2c985ae85eb 0x16ca2dac5930b69)) (q (w 0x164c2d845b38b26 0x6ae0be81aa8b63 0x98a0d6c17d0359 0xc4c199426382fe) (w 0xcc618983308667 0xd521abc31506ad 0x5ec0c84355862a 0x17162ca85d08323))) (q (q (w 0x173a2e8c5950ba5 0x165c28145cf8b2a 0x64e0bd81928a07 0x222a0cac17b0329) (w 0x187c45c45d388e6 0x22e630f89069117 0x216a42cc62910b1 0x164c4b7485b8c52)) (q (w 0x25163148944920f 0x1a344c689000d 0x1a1c00346818d02 0x1a1e35e81de800f) (w 0x77a35ec6bf03bd 0x1b3c13141df8d86 0x1b0e36882628d7f 0xe82131c6cd04c5))))) (q (q (q (q (w 0x1bd41d046cd8de6 0x1b4637c83a08d9f 0xe82379c6fb0741 0x1c5428143a18dfa) (w 0x1be638c85028deb 0x140a37dc7170a05 0x1ccc31945038e26 0x1c4e39b86328dfb)) (q (w 0x1aca319c7350c65 0x1cbc34346b38e5e 0x98e39782628d0f 0x140a366c72f0d99) (w 0x1cc435445038e5e 0x1b5639886d48d53 0x1a0238ac7310e39 0x1cc435e46818e62))) (q (q (w 0x1b3e39886ce8d7b 0x1a6a349c72d0d25 0x1cb4355469b8e5a 0x1ade39686b68d57) (w 0x1bba372c72d0dc9 0x1cb437a46ef8e5a 0x1ab639386ac8deb 0x1a373c7270dcd)) (q (w 0x1c9c0ef40078e4e 0x1b4639386d083bf 0x1ba234fc7110d3d 0x1c4438246e98e22) (w 0x1a2638886888e0b 0x1b7a379c7110de5 0x1b8435846df8dc2 0x1aee37086ba8d63)))) (q (q (q (w 0x1a8234ac6e10d29 0x1b8436d46a18dc2 0x1a9637086a48db7 0x521d4c3a90029) (w 0xc6c00a431f863e 0xc4618880148637 0x5218ec31d0029 0xe9400a43218642)) (q (w 0xeb61d68014874b 0x52370c7a10029 0x1fbc00a47118fd6 0x1c663e980148e2f) (w 0x5238ec8070029 0x1fcc00a47279006 0x1cbe3fe80148e5b 0x52398c75f0029))) (q (q (w 0x1eec00a47338fee 0x563a180148e6b 0xeba009c013075d 0x441d7400d801a) (w 0xebe0c086f88023 0x140a37cc1810df5 0x60437a45038302 0x1bee2ba893a8deb)) (q (w 0x248239bc313120d 0x168429447438316 0x62c28d475f8ca6 0x62c448827a8f43) (w 0xb2c16687828f77 0x15dc2b6880e8fa7 0x97c12e88b28fd7 0xa0413e81890fdf))))))) (q (q (q (q (q (q (w 0x434084831a8fe7 0x136426f80108fef 0x1ef41a487c68ffb 0x134c26886f29007) (w 0x1fdc18e8390900f 0x203a3fbc109021a 0x212a407c5650ae2 0x254a448c5530aca)) (q (w 0x6cc2a349078ae2 0x161e2c385050baa 0x17fc490c18b04f5 0x17ec325493b926a) (w 0x10c445849538a2e 0x101c1bf496f8866 0x25d6451827c92e7 0x22ce0d381a91165))) (q (q (w 0x25de0c181a30391 0x92e128824b03cd 0xffe1ff84050741 0x10162c985950bd9) (w 0x5f60be817b0391 0x112a4bcc0370641 0x1c842da497b81b6 0x344226497d8de6)) (q (w 0x260624e844892ff 0x1c624c1c6250a69 0x261600680110026 0x261e035832906fd) (w 0x262604a807f0171 0x17aa4c5c5a10bd5 0x14524c6c5930b2a 0x1934429498f8b46)))) (q (q (q (w 0xb624c8c5930b32 0x129c4a949938da6 0x166432549958b46 0x2666317864e932f) (w 0xc4c22442c7858e 0x994142499b862e 0x91c34386c8933b 0x267e010851a8d93)) (q (w 0x16ca4d0c6cd0dfd 0x165c28b49a383de 0x265e2c98996934b 0x194a4d3c5010c0d) (w 0xcb445e49a983da 0xb044cc49ab8b56 0xecc477864a935b 0x82c4ab49af8b56))) (q (q (w 0x140428b49b1841a 0x26d61f285349367 0x14524dbc3b71345 0x6344cf49b98a02) (w 0xee41df851a933f 0x35406984b29377 0x1bdc36886830e16 0x12ce33787e481a7)) (q (w 0x19cc3f349bd8cd6 0x14524dec9bd10ae 0xd742a249bf877e 0x270e2ea857f1383) (w 0x25824e2c425071d 0x1acc0d649618c4a 0x1ac1be46b38e36 0x26962c989a4938f))))) (q (q (q (q (w 0x142e321850b0c0d 0xc6a4e4c8ef0c99 0x7bc4d449cb8066 0x19a42ea867a9353) (w 0x273e3128956939b 0x26124e8c5d50a95 0xedc45e49858fc6 0x165c28a49d38766)) (q (w 0x68c14949d58b26 0x2766009831c93af 0x276e1d983b710bd 0x277637987210b61) (w 0x277e334829108e1 0x1b124f0c62d0c9d 0x1cb24f1c22f046e 0x20bc009800d0022))) (q (q (w 0x11c430b854493cb 0x279e2bf835d0baa 0xa444f4c6110cd1 0x17544e889e70a8a) (w 0x4cc24649eb86ba 0x27b621884488267 0x7324f5c57f13d5 0x444e549ef834a)) (q (w 0x2606218898093e3 0x15224f9c5a30be5 0x27624fac4710c2e 0x2d24ecc35906be) (w 0x44393424d849a 0xe524fbc8510026 0x11ba4fcc41d066e 0x1fc4fc49fb86ba)))) (q (q (q (w 0xe4c015838a93f3 0xcfe19f838a93fb 0xe324b5c23f12d5 0xcde03f8337083a) (w 0xd7c4ffc11508dd 0x280e21d831e9403 0xa12502c09b0289 0x1bc41ab426984d2)) (q (w 0x28264cd87ec940f 0x16c419886e90e41 0x112c0fa80211417 0x16ac196885e941b) (w 0x1d403e87188b57 0x2dc01280b480eb 0xd740d989d0941f 0x13842344a118b16))) (q (q (w 0x19a42e385369427 0x1894327862b0bf6 0x285e166864c942b 0x13c1f6846706d5) (w 0x28662d189c887db 0xdb250dc32906f5 0x11ac23684db008e 0x22660228898943b)) (q (w 0x11aa50fc2cd1431 0x15943d94a218222 0xd1429a4a238f56 0x1b8c1984a258b92) (w 0x26405c4a278cfa 0x28ae26684ee9453 0x1b82516c5710f65 0x18a42484a2f81da)))))) (q (q (q (q (q (w 0x28c606f844a8c53 0x1bda519c501131d 0x19c49c4a358d56 0x28e610b81bc946f) (w 0x113251dc2450be1 0xca42284a3d9176 0x14042a88516947f 0x28be0798a2e9483)) (q (w 0x122624184890895 0xc4c18b80df0899 0x24ee166893a9487 0x23aa522c4a71335) (w 0x291e18983150ae2 0x176c1adc35b0a89 0x292e2b685189493 0x219248fc4db123d))) (q (q (w 0xc5422d4a4d813a 0x15dc3cf4a4f862e 0xc5402a808106f6 0x3418840818626) (w 0xb2c13e4a518026 0x2043f44a5381c6 0x15dc1bd40818106 0x295e189831514ab)) (q (w 0xc64189818b1495 0x29662ed854c9497 0xcfa52dc06b14ad 0x94093433f93fa) (w 0x14d2012c0ef028a 0x13c2354a5d8b8e 0xc544754a5f88d2 0xd9423748eb8626)))) (q (q (q (w 0x298e026846c94c3 0xc4c18b897f024d 0x299604d886492ff 0xd8428281b50a91) (w 0x29a652b879e94cf 0xe32535c41909f9 0x29be20c8a6d866a 0x42538c10f0ba5)) (q (w 0x2942444c86b1112 0x2982528c7ff0022 0x29bc4444a61821e 0x222603c810f06be) (w 0x149a537c2070b35 0x136c5284a738a0a 0x18d432d4a7589ae 0x29e6041838c94ef))) (q (q (w 0x166a469c2cf11a5 0x10e452f4a7b840a 0x29fe12085f094fb 0x2212540c2cd04f5) (w 0x60c2924a838876 0x2a1e03c83a8950b 0xe42544c4a70891 0x2764528892f150e)) (q (w 0x138423547ff8ffe 0x4443ff8a878872 0xa740bb87d08fff 0x107420c87410fea) (w 0x7323ffc7ff072a 0x256c3fa4a8b8346 0x10ec14e87d102ee 0x21c03c87410622))))) (q (q (q (q (w 0x11aa3ffc1110ffe 0x294453a8a8d8872 0x5dc3a04a758832 0x1f445438a5113f2) (w 0xfa453a87f5053a 0x44404183950722 0x25fc3f647ff8ffe 0xa7c53449f98222)) (q (w 0x1ffc3f489f900aa 0x116c0a784568fff 0x29a618b831513f3 0x1ffe3ff87f10c4e) (w 0x29d606880f9024d 0xc54547c4cd08ad 0x53c22d4a91862e 0x1fc4313845a9527))) (q (q (w 0xc5c18a80f90222 0xc464978310952b 0x1fa452b805512fd 0xe1403c8310952f) (w 0x1e7c54b897f0102 0x2063ff87ed053e 0x1d0427e81770fe9 0x295c3f480870712)) (q (w 0x344262812700aa 0x282422684570936 0x2043f886270fda 0x1ffc1898317062a) (w 0xa7c3cf829d0fa2 0xc463138a4e8103 0x2012040ca950101 0x291c4008a450cd6)))) (q (q (q (w 0x1fd423b87e90fda 0x20431387f108ea 0xb340a6830a870b 0x1f4440287b90482) (w 0xc4433a866d0532 0x291c3fa84750fe2 0x15ec400879f0fd2 0x29a21c4c5790afa)) (q (w 0x1fd423a87f1070a 0x1ffe26687418102 0x2014400861f0b6d 0x1fb43f48a45148e) (w 0x115a2dbc08108ee 0xc542db87f10ffe 0xe141c48505062e 0x1fc21c4c7410102))) (q (q (w 0xc5c18a847513f2 0x201433588008b6f 0x1fd23a0ca4511d6 0x1fb42af87410b6e) (w 0x1fd454887f08b6f 0x16dc3f4847908ee 0xe243fd83850102 0x1ee4525879e8103)) (q (w 0x2043fc8299053e 0xe1633688048103 0x196a1c4c43b12b5 0xe143fa45b78936) (w 0x10e41e18a50870b 0x13744ad891f09fa 0x2060408475129e 0x2043f8814d0621)))))))) (q (q (q (q (q (q (q (w 0xc5c18984490936 0x1fd418587ed152a 0xa643dc8385059a 0x1e7c120829d0fa2) (w 0x20614e87d1053e 0x1fd404086711001 0x20614e87d102ce 0x1ae21c2c201033d)) (q (w 0x116a382c40f0e0a 0xc5c18a87f10202 0x1fd23a0c0810eba 0x296c3f4847302ea) (w 0x1ee43a082970f3e 0x1fb4040875d1486 0x20452d875c8e83 0x290c14a87b88ff3))) (q (q (w 0x1f44040875d0fda 0x19bc40247418e82 0x11cc3f687f5148a 0x189c3f887f90fd2) (w 0xa6c3cf47418e82 0x57c3e847418e82 0x1d06040875d0e82 0x11bc23583691405)) (q (w 0x12f404d813c8ff7 0x2006217845a8fff 0x20161df84830741 0x1de2019c033033d) (w 0x141443d48eb85de 0x156e2ad8a24923f 0x25fe06c80e50d15 0x1cc2501c4a711ed)))) (q (q (q (w 0x1dbc00680110026 0x157c2b8884a9413 0x214400689f6944b 0x1fbe3f7827c93ef) (w 0x1162509c4391425 0x291e21786270202 0x292e088847508dd 0x247a527c5c10a51)) (q (w 0xfdc2f1491f8afa 0xf6c1aa4a518452 0x5ec0bf8a8094af 0x29a61e185f494b7) (w 0x11b2548c3230a49 0x5843c84a958222 0x5f412087970ce2 0xa643c287890eaa))) (q (q (w 0x2a5e2a78297052a 0x292a54cc24102f9 0xca428c4a9b89ba 0x2a7e14a8788953b) (w 0x189c33484c508b1 0x24ce0dc89329543 0x2a8e31389c30f1d 0x1e4c552c5051385)) (q (w 0x1e2c2b087950ada 0x2a9e2b987970aee 0x18ac303842f0f19 0x1e5c551818102fe) (w 0x15b43c985050ae6 0x15843ca85770f16 0x1e420c0c2970f0a 0x10b422b8671099a))))) (q (q (q (q (w 0x15141a081810c3a 0x1e542828aa30baa 0x1e5c2bb878b0ac2 0x188c553878f0ae6) (w 0xa5c3c2856d0f26 0x1e420c0c265152e 0x9043cb867102ce 0x1e140c0817d153e)) (q (w 0x19fc30e417d852e 0x1e2e2b98a988303 0x27023c7c19b1171 0xf3419e47918a0a) (w 0x19a430984708f27 0x270625388688f2b 0x13ba54bc5b10c99 0xfbc1b54a9986e2))) (q (q (w 0x1e1a54fc87b0a8e 0x148252dc17d14b6 0xa743c44aa3878e 0xd0448f4a5b94b6) (w 0x5ec0bf827e954f 0x21f20bdc17d0f0e 0x42c541417f8a0a 0x5ec06f878c90fb)) (q (w 0x22120bdc17d0f0e 0x1541bf417d88ee 0x1e2c14f87848f0f 0x1d543cb866f0f12) (w 0x1e623c2c17b0cd6 0x5ec3c2875514b6 0x1d56211898882f7 0x1be2040c0810eb9)))) (q (q (q (w 0xc6437a46f98632 0xebe18c83ae8deb 0x29ba18cc3190a05 0x17a44db450387aa) (w 0x1e1652180808ebb 0x25823c4c47710f9 0x154c4e7478b8aa6 0x1e5e2c988048f1b)) (q (w 0x26ca0bfc57d02fd 0x12ac2d547998aa6 0x201623b88888b57 0x25f243ec56f130d) (w 0x15944c748858b26 0x200631388009113 0x23e04780090121 0x24612b81e104b1))) (q (q (w 0x274a12bc4ab1355 0xed44d74259876a 0x25f625589da92c3 0x261e1e583cf0281) (w 0x26ae24e84a50741 0x26be280818b0a31 0x1d824dbc01313e1 0x26ba457c931115e)) (q (w 0x63c13f49318aa6 0x273e0bd8a26831f 0x112a4e9c6350c39 0x180c13f49db8c02) (w 0x3f41a788b093e3 0x18a60bd862908ae 0xc9c2d2c5a50a29 0x10e423843278c02)))))) (q (q (q (q (q (w 0xe8424f84489163 0x12ac46f8448944f 0x296e10885d09487 0x5ec33e869901cd) (w 0x7ae0f5819494df 0x203c422856b1029 0x2a0e2ee854a901f 0x24ae2a6859d1255)) (q (w 0x112c228832b12dd 0x2aa60bd86490b4e 0x11c2555c4bf0cb5 0x8442f84aad89ba) (w 0x37c3a14aaf8416 0x134028846e9563 0x2ad61ae892c9567 0x2ade08084d108b1))) (q (q (w 0x218a55cc6f106a9 0x105c006486384ba 0x5ec3f94abb883e 0x22ce0bd88b28fe7) (w 0x1a33ec17b0cf9 0x5ec340400782f6 0x25be0bd896e8d03 0x1a0a345c17b0d15)) (q (w 0x5ec344468382f6 0x1b160bd86c48d13 0x1b02363c17b0d8d 0x5ec34346c182f6) (w 0x1af60bd86bc8d0f 0x22320efc17b03bd 0x5ec4f1488d82f6 0x1b260bd86c893c7)))) (q (q (q (w 0x1fba069c17b01a5 0x5ec4bf47ef82f6 0x25fe14f877282f7 0x14e23c8c57b0f21) (w 0x101c4054abd869a 0x6cc2be8546957f 0x19f43474ac18a0a 0x64c34486ae8d1f)) (q (w 0x1b0435b81aa9587 0x2b1620385f08357 0x1cca37ec6fd0c0d 0x20ec009800d0022) (w 0x2b2634583a0958f 0x137c5044acb87b6 0x10ec089846a959b 0x129c32d8772959f))) (q (q (w 0x8140a24ad18936 0x7c5614ad3840e 0xeba561c27b04fa 0x2b561a4834b02f6) (w 0x152256bc0ff0d05 0x229a0dac1b506d2 0x2f45374ad988ee 0x132c26386f695b7)) (q (w 0x12bc071891095bb 0x2b86450866895bf 0x112a571c3251591 0x15e42a34ae5894e) (w 0x2ba60c581ce95cf 0x2bae2a380510a89 0x2bb637b86ef06a9 0x2232577c0df0241))))) (q (q (q (q (w 0xc419e4af18b52 0x2bd603281cc95e7 0x148255cc68b1571 0xc72019c5230066) (w 0x2bde09380ef01d6 0x19a257cc15f0edd 0x2bee2ce859f09ba 0x2bf61d081050d15)) (q (w 0x2bfe0f881f50a2d 0x1bc2580c0870725 0x11dc5804b038d16 0x2c1619489ae9603) (w 0x1ba583c189039d 0x127c325468f8d1e 0x29d42254b098c5a 0x73a53ac42f128e))) (q (q (w 0x22cc0e44b0b80d6 0x1140e881bc961b 0x298e0288a6283a3 0x19a2587c6c70e55) (w 0x172c44644f389e6 0x2c4e25388e69623 0x2c562d1818b1481 0xdb258bc0df12e9)) (q (w 0x97413d4b198096 0x37c19489749637 0xca424f89ec963b 0x2c86343871a963f) (w 0x103a591c68913c5 0x14cc0e649a19342 0x3f406a8120964b 0x6341978518964f)))) (q (q (q (w 0x6a41a9878a8a33 0x2cae035837e9653 0xc2a596c42309f9 0x19d43f14b2f8482) (w 0x192a57cc83b15f2 0x21a2598c62d0906 0x1dba08dc9470236 0x1a2a3b7caf902c2)) (q (w 0x9ea57cc0fd0206 0xca44444b338a26 0x8f418548898a02 0x17c40f785ea966b) (w 0x2ce6191889c966f 0x17ca59dc25d0565 0x10bc5214b3d876a 0x9043388850967f))) (q (q (w 0x2d0614c876e90a3 0xc2c17b814d1541 0x2084217859d0b3e 0x1dba2cec2cd10a2) (w 0x21542ce87b1053e 0x2d043e587e30cda 0x167641d86751076 0x167e16688510615)) (q (w 0x1f2c2cf829f0f61 0x19d43f1876f1682 0x19b442a8afb05ee 0x167641d859d105e) (w 0x16722cfc5fb0a6d 0x14da2cec7e302ce 0x275a3d8c20f0426 0x1f2e13d81c904b6))))))) (q (q (q (q (q (q (w 0x1dba3f1c1a91579 0x23322cec59d053a 0x1dbe0c5832913e2 0x21d2410c32b08a1) (w 0x1814465482f8652 0x394341483b94a6 0x21561f185f090a3 0x21d637981870d89)) (q (w 0x233602c81030241 0xec4ebc0410399 0xf6c42a49f186aa 0xf941ee85f094a7) (w 0x1ce42118a289543 0x2b6a514c76702c6 0x251c22b8afb807e 0x2d06040842f0c4e))) (q (q (w 0x39c4f880bd1001 0xe8437b86a10dde 0x6340e746a18102 0x1a025a1c019031b) (w 0xfc4f886ed020a 0xc4c4a3845714a6 0x189c217844d065e 0x17cc0b1840c94a7)) (q (w 0x1bfc38384b10b46 0x294c2448aa10d9a 0xee41898241080a 0x294e217844d0896) (w 0x21525a2c023039d 0x1a2c37889f114ae 0x189c4a38457007e 0x4d41854855885e)))) (q (q (q (w 0x47e08f81cc968f 0x1b0c15882ad0615 0xcb44df84488563 0x77435f8606937f) (w 0xf8c2e241dd8b32 0x1e640e089570f16 0x26c4391872b1346 0x1bac1988a268d7f)) (q (w 0x18a41a789b48f17 0x1c34181dd0dee 0x1c2c2584629885e 0x1c3425849578da2) (w 0x116c22b8af90912 0x112c22683b90626 0xe7425849b5885e 0x116c02c89d6944f))) (q (q (w 0x7724ebcaf90d16 0x127c4f04b498b2e 0x275424180d29697 0xca446a834b04b2) (w 0xf8406e842f10fa 0xe8458f835481a7 0x27543458b1f8de2 0x21f419480d304b2)) (q (w 0x35406e83e11572 0x21f62c6838e81a7 0x6b2173c2e711d5 0x23ae0e581cf0416) (w 0x2d3625b84bd1309 0x108c1c786710b19 0xc8c174873f0fb6 0x21f25a7c42f089a))))) (q (q (q (q (w 0x2d3a33cc4230cf2 0x1941a084eb052a 0x3f4593845b00aa 0x189c22584890c52) (w 0x291c0af850704e2 0x26fc28c8b290a5a 0x18a243ec42f0a02 0x26fc43e80d5156e)) (q (w 0x189c2808b290a32 0x1b32314c271085e 0x12c44da870707c2 0x112c22683b90912) (w 0x13ac225487d885e 0x16409049bf885e 0xd52593caf90d16 0x2c9c376845b000a))) (q (q (w 0x2d3e1d086cf15f2 0x122431387e109a6 0x10bc225844d0772 0x11341978329052a) (w 0x1040e54b51885e 0x40c02c845b16a7 0x1ad408e88ea80b3 0x164069868108b6)) (q (w 0x34e06a80dd085e 0x2d5631082e71339 0x181c15682631325 0x1124289850d0ca2) (w 0x17aa131c4830916 0x1f9411985a30ba2 0xd2c0ae840d0ce2 0x1a2c37f872508b6)))) (q (q (q (w 0x1b343678af913ae 0x95c3f080dd0742 0x354069818704c6 0x10bc1388b5101b6) (w 0x133426987db0c4e 0x36c0688b550fce 0x57c5a880d30306 0xa543138a470c52)) (q (w 0x34c14a87d081a7 0xa543ce40d382be 0x1ea2069c0d302be 0x1c1c2584263899a) (w 0x2a5e3178a968c53 0x127c366888d0e36 0x2d56317864c96a3 0x6540e681d50359))) (q (q (w 0x23aa5abc8eb03d6 0xf741d04b598d76 0x1c4e78b49138e 0x115407e831315f2) (w 0x1b345a8862896b7 0x2d762f5884e8c53 0x1c0c1c7840d0b0a 0x20e43a686e50846)) (q (w 0x164c2ca88431026 0x19427588b50662 0xf8402a806b00be 0x40422d81210682) (w 0x122419183130772 0x10bc313844b089a 0x2a5a381ca4701a6 0x7ac02c4a978582)))))) (q (q (q (q (q (w 0x275e35889d70d16 0x1ab4003819500b1 0x181a0ecc1d91692 0x19b43f342ad855a) (w 0x181a5afc7db1693 0x57c5af46338c66 0x275c0ec83a10956 0x9c406e80d50622)) (q (w 0x120c2668627085e 0x404523845b07c2 0x189c21780d30e06 0x1ad43578b5683b3) (w 0x73a5b0c6810d12 0x18bc16c81f103da 0x27c20f8ca430ca6 0x1ab41a9805903d6))) (q (q (w 0x1bc436986d90cfa 0xeec0f8405993ae 0x17ca0f8c42f0892 0x18bc16c87e503da) (w 0xe3c52186530b0a 0x154032873f0846 0x1f5402c8b5f03e2 0xe8419283b30776)) (q (w 0xd043ee87e10fb6 0x9c418889d708b6 0x189c55b84490646 0x764266815f085e) (w 0x35406e80db01a6 0x40422d83e10e06 0x166523842f0c4e 0x732069c4fd1071)))) (q (q (q (w 0x1620ecc1cb03d6 0xdcc4e74059852a 0xdcc45a41f1803a 0x116c09083e1003a) (w 0xee424884890e07 0x1246217844b089a 0x57c3ce49d78202 0x16614a8059156f)) (q (w 0x62c5afc6490501 0x77c36c4b639562 0xe7c25846d985b6 0x164c09c887c873f) (w 0x189c558818b0502 0x10bc225844d0626 0x2d960af87b68273 0x2d6c38141398272))) (q (q (w 0x1c0e18988cd0f92 0xf740b487e10741 0x2be44e789b5138e 0x122446680fd08aa) (w 0x112c22683b90626 0x97c30349b5885e 0x12440f885990b2e 0x26d45adc45b0242)) (q (w 0x233431381390e06 0x11341dc83130912 0x2d9209cc42f0896 0x4e4217844b16c6) (w 0xe8209cc059148e 0x11fc1fc83dd01a6 0x2be44e7836f138e 0x46422980fd08aa))))) (q (q (q (q (w 0x2d6c18988cd098a 0x126c24488cd0e06 0x112c22683b90626 0x19dc3e740d3885e) (w 0x8cc55044558f86 0x1b1439183a10b66 0x97457f8b270d12 0x1424480828104be)) (q (w 0x1154558818b0b26 0xee41898489119a 0x34c217844b089a 0x14b433c44558c4e) (w 0x1540328b4f0e7a 0x116c090834107c2 0x1f243e188db0202 0xca409c845516c6))) (q (q (w 0xc4c1dc80d30a0e 0x112c22684890646 0x291c02c842f0c4e 0x34e34486c280cb) (w 0x57c09cc6750f6d 0x16406f8b6488ab 0x37c3e1867500ca 0x23aa032c05900ca)) (q (w 0x1af41f286b50a6a 0x72c0e7820b111a 0x17c0a781208cef 0x17e523806501ba) (w 0x17e02f84cd148d 0x19d43d44065956e 0x196032805f0cf3 0x291a361c1d505b5)))) (q (q (q (w 0x1e6c06f8065137e 0x1c6202cc05f00b2 0x51403c81a104d2 0x18841738025024e) (w 0x1de43f3888701e2 0x19b43b940258faa 0x1afa078c76700cb 0x1a2434582b10482)) (q (w 0x68628086070186 0x75410782dd0615 0x8fc0e481ad03b6 0x1a5428688eb00de) (w 0x1bc430386d50d76 0x2ae41aa80c30dda 0x115c01f80810342 0x3e401283b90c4e))) (q (q (w 0x9607885070936 0x1f0c0d0c66d0f9d 0x128424f802504d3 0x164217839d090a) (w 0x96194832f128e 0xac601f808115f9 0x294c16ec6710ee1 0x1d9c217844d0652)) (q (w 0x1dcc4a182b1069e 0x1643ad87670cda 0x189c22b83b9128e 0x112c2268025065e) (w 0x10841c542b1885e 0xa6415842e78afe 0xb9c53f87cc8dab 0xf6c1f1834f0f8e))))))))) (q (q (q (q (q (q (q (q (w 0x1edc23c8afd0682 0x20436a87c311b6 0xfc1dc832300b2 0x141c4a3862708ae) (w 0x112c2268025065e 0x1dca012c2b1085e 0xa543ac42b18cde 0x1c0e33a87c28dab)) (q (w 0x16401286d50546 0x30c00381dc804b 0x942cc85970c0e 0x113402c8081065e) (w 0x10bc3138457007e 0x1adc5ab4025928e 0x77636686f70d4e 0x20436ac105139d))) (q (q (w 0x1aec5ab48cd807e 0xdcc1a481dc936b 0xfc04088cd0686 0x73c12082dc919b) (w 0x127c466801d0046 0x189c22b894701e2 0x10bc225844d0772 0xa543ad48cd8ece)) (q (w 0x26d2466c759119a 0x26d618c83af0d4e 0x26d4303848503b9 0xd240eecb610186) (w 0xeba4dac34306e6 0xebe0e5853116b2 0x20dc41e857b13a1 0x9a24dfc835101a)))) (q (q (q (w 0xa643db42698532 0xfc1dc86d494a7 0x223416086288dab 0xb045aa4629893e) (w 0x1c5454b86bc9563 0x18a41a788eb0d6a 0x72c10582370482 0xee400e8023039e)) (q (w 0x1af44da86d48d7b 0xee4217862714a6 0xd0c56446bd807e 0x250c35e46d58656) (w 0x112c226808104d2 0x251c217862708ae 0x9a602c8025119a 0x1c0a35ec2430819))) (q (q (w 0x15ec4944715852a 0x233414e8268936b 0x1012012c02500b2 0x19c442742698482) (w 0xa8c3f0440584d2 0x1db441c87c9080a 0x1632012c059004a 0xf6c1c58aed0a5a)) (q (w 0x168412085f307f2 0x18d43358ad10ee2 0x1d6c3b0862105de 0x1d6423e87730ea6) (w 0xd0402c808108a6 0x10bc3138457007e 0x129c24e84e7128e 0x2232466c5070952))))) (q (q (q (q (w 0x181a54bc34f034e 0x59c3db4b27855e 0x23345acc299169f 0x23361dc83230652) (w 0xcac1a1837303b9 0xfc1dc842f10b2 0x2bb402a8b2483bb 0x17b41fc83db071a)) (q (w 0x1dc42d082410be6 0x1d8431a866b15a2 0x1d4c3ad862305de 0x1d643b4847d0ee6) (w 0xd041dc832308a6 0x129c24e84e7007e 0x10bc22b81dd0952 0x7763138081128e))) (q (q (w 0x211440a89b51095 0x23345ac81dc88fb 0x19bc3e741dd80b2 0x774466c2b10546) (w 0x1f220eec4a700b2 0x7744dac76d0532 0x10bc225844d004a 0xa643ad402580b2)) (q (w 0x2b460dd854883bb 0x38425084ad1591 0x6400f81ce964b 0x2d6e14c877296b3) (w 0xdfa5b1c2dd0ecd 0x2d8a4d0c3431342 0x2d641208b638532 0x181a09bc1371682)))) (q (q (q (w 0x27425b2c5990b2e 0x19ac3b84b678afe 0x2da65ad82410532 0x2dae1ed83e30bd5) (w 0x1541b9888714e9 0x10bc31384570892 0x2db611886c094eb 0x2dbe0c282c90501)) (q (w 0x2dc60c281ed0501 0x73a5b9c1ef039d 0xca45b0475d8eba 0x16141c54b618042) (w 0x16ca5bac4790842 0x62c3a1828103ea 0xdcc1a488ea96ef 0x2dee0ee87b696f3))) (q (q (w 0x1b0454b86b711d5 0x216445a4b7d8396 0x8442f7485990b6 0x259a2f7c233039a) (w 0xc2a5bfc5790baa 0x1b044f18b8185f6 0x1214303825d04e6 0x273c1a486d50df2)) (q (w 0x6240c586830d12 0xfc1dc8081085e 0x2de434781ce84e7 0x1a2435a89e302c6) (w 0x2e0e01f80810d02 0x2e0c00e8309039d 0x9cc13f828104ba 0x17bc4de427396de)))))) (q (q (q (q (q (w 0x181c2da825d0d82 0xdc437c8485093e 0x273c39183490daa 0x1a2c341868903e2) (w 0x10bc0c4818b030a 0x21522f7c3b90102 0x8cc25081c9152e 0x19242d986c105b6)) (q (w 0x2de44e7874315fe 0x1a0439186d70d6a 0x11341dc868b0d06 0x189c22b803f0896) (w 0x180c1408947085e 0xb6a5c2c27f04ba 0x2df436984a1093e 0x73c5b8820b0d0e))) (q (q (w 0x9745c2801d0396 0x9cc2f7827f0502 0x112c22683b90102 0x10bc3138457007e) (w 0xd0c1984273928e 0x1c1c38586cd0dce 0x1be2250c3b90962 0x17be1a183490de6)) (q (w 0x22d4371834f0631 0x191c30385ef0662 0x18ca250c3b90942 0x18ce1a185ef0de6) (w 0x9ce4a3810504e5 0x20e414e84050fc1 0x16401282730eda 0x10160b1868e84e7)))) (q (q (q (w 0x20434489e3039a 0x1b4c17c82b28da7 0x181c56a86f90a62 0x1a242178485090e) (w 0x62c072808101b2 0x1b4a373c27904ee 0x1c4a369c0811166 0x9ec30382bf090a)) (q (w 0xe7e1cd839e8e0f 0x1b02450c59d1141 0x16d25c2c23b0466 0x127c37b4b87877e) (w 0x22841494b898956 0x8e611c8b6c9717 0x20e45b6c6750fc1 0x278c0fb86d2971b))) (q (q (w 0x204344825d04ea 0xc0453a82a6971f 0x9c413d825b0526 0x68c0e7894701f2) (w 0x1a3c0e54a758392 0x1a0c36082390416 0xb1458d4b918102 0xabc4d381ac9637)) (q (w 0x1a3c47549a783b6 0xbe417d86c09727 0xd241b98b60972b 0x1f7c44382e696c3) (w 0x1f6c3ad87e50faa 0xed40e2837e910f 0x1b9c5ca84b10616 0x1c34071818504f2))))) (q (q (q (q (w 0x2e5e223808102f6 0x72418582fb0359 0x2e6612e827513c6 0x5ec2178b970e0e) (w 0xe7c56a83490102 0x38c040817b0e1a 0x17142cf82b28e0f 0x278c0a38ab9172f)) (q (w 0xc2c1cb81c1045e 0x9e43738b950962 0x1a24341818504ee 0xe7c39580bd01ca) (w 0xfc040817b0e1a 0xe5c51346e781c6 0x20420281ce944f 0x2e5415f8b3a880b))) (q (q (w 0x121c202823713c6 0x2043448683090a 0xafc4f18b0c9737 0xefc5c7827b0592) (w 0x1a245cd84b10782 0x2045138ab9073e 0x1b9c5ca8b2e961b 0x1c1c586818504f2)) (q (w 0x1a0c0718627073e 0x1ad40bd870d0d12 0x2f401f80e50d02 0x2d544f1439f8102) (w 0x26445ca85b10616 0x2e6413d46e78c82 0xd3c53f86e7030a 0x26441d083db07c6)))) (q (q (q (w 0x19041668b4b0956 0x1c8c3448683073e 0x39434086b502f6 0xe7e04080bd007e) (w 0x1b041ba8aaf11f5 0xb2415f8b0d0b66 0x1eec4dd88eb059a 0x62c4ea87a1135e)) (q (w 0x1a0c0718447073e 0x1ad40bd87230e1a 0x2f401f80e50d02 0x278c185439f8102) (w 0x181c36a8b950c62 0x61413b827916ca 0x10bc56a832516f2 0x1a0435a86890d06))) (q (q (w 0x51c5cb46e781ca 0xc2c0ed81c10482 0x9dc13c8b950da6 0x20405e8683030a) (w 0x1c1e15f8b828da7 0x2ae43698b8f04f6 0xe5c1cd83bb077a 0x2f407286e7139e)) (q (w 0xfc040817b0e56 0x9744f184048737 0x23544d2870704f6 0xe7c224839b0316) (w 0x3943448627085e 0xe6e04080bd007e 0xdfc1cfc06902f1 0x1c3424284b1076a))))))) (q (q (q (q (q (q (w 0x1b4e1cf88ea880b 0x2e24202860704ee 0x115c1a1834915aa 0x1a0c351817b085e) (w 0x20407286810d6a 0x101622380e3171a 0x1a3c04f814d0429 0x5e204fc081039a)) (q (w 0x1c1e04f86e78472 0x20434186a30d82 0x23ec0a682b291f7 0x121c30385310a5e) (w 0x289c55c84b1090a 0x1c1a243c081007e 0x22cc36086070a5e 0xfc34186a30e26))) (q (q (w 0x51c159452f8102 0x5e40a580ae8e0f 0x14dc0a5c1c3015f 0x1a0c35187070bf6) (w 0x534040803f1572 0x23ee0ed85f30b8a 0x14dc2e2824302f1 0x53438345c583b6)) (q (w 0x23ec0e085c50bf6 0xefc1da852f8a5e 0x9e424383990782 0x1a8c395818504ee) (w 0x1c345138ab90d06 0x121e05e8081007e 0x2044598b910391 0x17c42d781f68b8b)))) (q (q (q (w 0x1a3c29980ab014e 0x1b9c04081cf0392 0x1a8c12e82750b8a 0x20455c8b8d0d06) (w 0x1a3c05481c8814f 0x2ae30383af0a62 0x2ae42588485014e 0x7da053c081144e)) (q (w 0x97413a85c50dce 0x2e3404086830d46 0x181c29881c883ef 0x7b616d871303da) (w 0x7b4055c2af0155 0xf041df81f704f6 0x2ae424380a70732 0x1b5c391870d144e))) (q (q (w 0x20401f80bd0d06 0x52c04f40a7971a 0x1b9c04086830d46 0x24c303862f0d82) (w 0x1a8c34b818504ee 0x27e04080bd0d06 0x68c4df867108f9 0xd0411c81c910aa)) (q (w 0x23ac3478b8d0d06 0x115c01f86810d6a 0x2044a3842f0c4e 0xd3c37c809f1636) (w 0x12ac5c483db07c6 0x1a0c0bd8405014e 0x20405e80e50d12 0x115c1cd8b8d007e))))) (q (q (q (q (w 0x38c4a3842f0c4e 0x18c437380ae813f 0x61413b80930c0e 0x2b541928b790daa) (w 0x38c217837306e2 0x1ad434186a30d2e 0x2f401f80e50d02 0x194c29740938102)) (q (w 0x1cac0c2827704f2 0xfc55c86830d46 0x7b2053c0bd0102 0x1a0c36b85c505aa) (w 0x7dc13d80ab0102 0xeec1de8ab9014e 0x273c1cb83990766 0x5ec04f84490126))) (q (q (w 0x20405e803f01ca 0x189c22b839b171a 0x24e0718947085e 0x62c35183490da5) (w 0x2ae43248a26813f 0x111c3d089af0f76 0x5ec38680e501c6 0x29d436181ac814f)) (q (w 0x23ac34782390392 0x27c053818b0dae 0x1a0435a839b171a 0x24c07180e50d06) (w 0x251c05e8457007e 0x189c02c808104e6 0x7bc53a40ab885e 0x62c3cc85c503ea)))) (q (q (q (w 0xe6c5c6809f014e 0x39434186810d6a 0x115c01f809301c6 0x2041398947017a) (w 0x2be217862700b2 0x29d413a86450c0d 0x1a3c4a982390a12 0x62c05788eb0156)) (q (w 0x2e3404f80a70892 0x1a0c34086b50736 0xfc04980e301ca 0x9cc4a380bd08ae) (w 0x10bc31380590102 0x72c054868e814f 0x97413d89a71186 0x24c0c5809f014e))) (q (q (w 0x1a0c34086b50736 0x16404080e301ca 0x115c01f8273017a 0x24e4a3842f0c4e) (w 0x8fc12083b50e09 0x7c5ac837f11d6 0x1f245928b410032 0xd245b08449026e)) (q (w 0x27e040842f0686 0x229a053c1591681 0x1ef439e80a988f2 0x8fc09b87c30eb2) (w 0x29c0108b590892 0x3e40688059013e 0x115c01f8273017a 0x24c4a3842f0c4e)))))) (q (q (q (q (q (w 0x29e2f58246813f 0x2dec14a829d0eb1 0x23ac121868e8157 0xe8435d81ac815f) (w 0x2dea09bc3430692 0x164055414b8e2a 0x273a049c09f0126 0x27e225844d0772)) (q (w 0x4ca0f6c3bb0ca5 0x12bc2178b4b0c5a 0x1db414e87e08267 0x1f84337885283df) (w 0x91e54c844883ef 0x97c3198b2704f9 0x113421785ef0daa 0x127425289ab02f6))) (q (q (w 0x7bc1238343085e 0x115c01f808102ce 0x9ce21789470c4e 0x115c13984a7048d) (w 0x2c1a123c42f0c4e 0x1be2139c9cf03e2 0xabc5b2860710b2 0x1ba40c286db05b6)) (q (w 0xcc413e827f0dd6 0xa4a157c00304be 0x82c5be87e10602 0x72c12d825d0346) (w 0x9cc0c48b7104fe 0x59c15789cf03e2 0x232c07c8081088e 0x10bc3138457007e)))) (q (q (q (w 0x129424e8247128e 0x9dc0ed86fc84e7 0x1a3c0e681cf035a 0x1a0435a800702ca) (w 0x216c37c8081017a 0x115c01f80bd0d12 0x2e4a003c0810c4e 0x1a0c12e82770472)) (q (w 0x6b604086810d6a 0x76c5c38165014d 0x6b4303871303ae 0x1be434186cb0e46) (w 0x1c04080bd0d12 0x26ac42d83db07c6 0x3940bd816703ee 0x20424e8273089a))) (q (q (w 0x10bc3138457007e 0x13ba003c247128e 0x2f407289cf0766 0x204003844b0892) (w 0x10bc3138457007e 0x1640498247128e 0xf6c1d9878a800f 0x265c27780e502f6)) (q (w 0x1c253844b0892 0x251c22b803f048e 0x164040842f0c4e 0x19ac3e640078126) (w 0x73c1208b690f9e 0x1645a08019003e 0x9404984a9094e 0x23345bd40a7800e))))) (q (q (q (q (w 0x29c0038059035b 0x2d02053c093094e 0x1124010823982b6 0x24c02c8247885e) (w 0x1e0538007004a 0x112422b802115f5 0x2042178627128e 0x295c5578b76814f)) (q (w 0x2e4437887231186 0x1a2c34485c50d8a 0xca40fa825f04ba 0xa0425284a7065e) (w 0x112c226874304fe 0x9ce0c589a50102 0x7d42d980af0be1 0x1eec1ed83e30686))) (q (q (w 0x111c4d587a1135e 0x1ad40bd8723094a 0x39406c80810d02 0x115c4a3803f04e6) (w 0x62c4d2842f0c4e 0x73c35f88ea815f 0x7d40b2868e83eb 0xfc34086b50316)) (q (w 0x364040817b0102 0x251c01f827301ca 0xcb446a862708ae 0x16404980af0892) (w 0x1e620fac007085e 0x102c52b868f0eba 0x2bc46a81f509de 0x1bc406c80e50316)))) (q (q (q (w 0x1c139817b0e46 0xfc02c80810126 0x251c217862708ae 0xe841628b4a815f) (w 0x16b41ed8a570b8a 0x16ac4a988d509de 0x36437880af094e 0xfc13980e502f6)) (q (w 0x62c4a389a508ae 0x164040842f0c4e 0x268a057c0070126 0x7d6105803f0d66) (w 0x14040fa82410359 0x2d0c28c899f0396 0x12a45a08019003e 0x1c0498059094a))) (q (q (w 0x115c4a380af004a 0x8e20fac42f0c4e 0x1640fa8449065e 0x2bc01280070126) (w 0x4cc56541f5885e 0x112405384ef065e 0x7d425385ab132e 0x251c05e8457007e)) (q (w 0x164040842f0c4e 0x2bc01280070126 0x19b4335883c800f 0x20fc3388856804b) (w 0x1b52049c4cd004a 0x116c053c3250696 0x36421784d1029e 0x24e0498006815f)))))))) (q (q (q (q (q (q (q (w 0x41c22d803b16a5 0x13441d0817b0267 0xcb40fac42f09a6 0x20f433a87e48473) (w 0xabe0aa830a84e7 0x17cc27489570596 0x12245b783b9110a 0x2a84134844b089a)) (q (w 0xeec2f942db8482 0x22d41cdc3b30693 0x13440728aa1015e 0x255c1df8b3c875f) (w 0x13441d78449077b 0xebe0718aa1085e 0x14a4016c02d0709 0x2a8424183bc870b))) (q (q (w 0x90404083ae877b 0xffc1a483a0875f 0x17cc1dd88848693 0x5ec099818509da) (w 0x90455082690692 0x131c313842f05b6 0xd2427584488693 0x9a416d83af085e)) (q (w 0x164040842f0c4e 0x116a049c093000e 0x19d441f42db820e 0x19b43ed43498fce) (w 0x13341a483af8cde 0xa02049c093000e 0x1a2a169c18505a6 0xcbc3cb834984be)))) (q (q (q (w 0x112c226874304fe 0x20421784d30316 0xf044d282388783 0x10bc0c581330102) (w 0x2b7425842398c4e 0x8e422489bb0906 0x3640bd86830e1a 0x4cc1e080e301ca)) (q (w 0x189c049818b134a 0x1c02c8081085e 0xe8455085b08127 0x19f4345822f0e36) (w 0xa040c48b6f0fe6 0x27ba11cc27d04be 0x1bcc446805d13c6 0x8bc3434405916a))) (q (q (w 0xf42d881cd0e36 0xf9422d8a7f0072 0x8e420283e107ba 0x6242ff825d0c9a) (w 0x2dbc140827d1322 0x8e63208627059a 0x2e34202c4d30741 0x11f6040825f0d16)) (q (w 0x8560e281c30429 0x128422d84d315f9 0x189c23e8b6504fa 0x12ac11c84a712ca) (w 0x20422684890896 0x8c4207447d885e 0x6941be81cd0466 0x22341a5805d0e02))))) (q (q (q (q (w 0x134c207c8b50d9e 0x614040825d171a 0x1be2242c6270266 0xdf429d83310dd2) (w 0xf741f28039007a 0x1284207860708b6 0x2d9413e82c50c8e 0x11f40998185090a)) (q (w 0x8e425389650c4e 0x1134244844b0956 0x19da207c42f0102 0xb541058b8d16fa) (w 0x72c0e7860304ba 0x62400e827f0502 0x12ac11c840f0002 0x112c2268489094e))) (q (q (w 0x8e621780810c4e 0x19442c983bb03e9 0x9dc13a85ff088e 0x2040fa440f8102) (w 0x11244c8847d8956 0x189c13b8275081e 0x103e11c842f0c82 0x10bc5b28081015d)) (q (w 0x14142ea8ae6890b 0x129613c8652890f 0xb542e283551525 0x189c252827b058a) (w 0x121419883970776 0x2040bd86eb0de2 0x103c5b280d901ca 0x8e42238627085e)))) (q (q (q (w 0x39405788b4872f 0x2e142d88652815f 0xc6439086070c5e 0xcc437186e90dca) (w 0xf41be81cd0a76 0xf741f2845b0072 0x39404080af07c2 0x9e40c2844716ca)) (q (w 0x2d2c0f6842f0266 0x111c1cb813304f2 0x8e4313842f081e 0x7b602c80070126) (w 0xc66040817b0809 0xe5e1a5805d06f5 0x12ac117824116a1 0x1bd438f4405855e))) (q (q (w 0x1012242c6070b62 0x10bc5b2808109a6 0x8c40bc44a58c4e 0x1bd4303862f111a) (w 0xec0208353039a 0xe84352810708b6 0x2045c48b650102 0x129c313842f16ca)) (q (w 0x129426984ab0906 0x11f40c282790632 0x7b422484830956 0x189c11c840f16ca) (w 0x24c4b2800700b2 0x7d41e041ed885e 0x62c12b89a50266 0x204217862703da)))))) (q (q (q (q (q (w 0x24e049800700b2 0x2d5a0f6c4d31711 0x7d622d894506e6 0x30e198868b0186) (w 0x6b2118cb750f99 0x1b4438584b102b2 0xee424484cd0102 0x134c217844b089a)) (q (w 0x1f6c14a87c2835b 0xdce33787da8473 0x24c00380590359 0x213c13481f6835b) (w 0x6b60d688530cd6 0x22d40fbc34b05b5 0x1ba435742db8002 0xdf40ec83310783))) (q (q (w 0xf7422d8039007a 0x116a207c00107c2 0xd2c02e81d9007a 0x103c37988b50d5e) (w 0xd4c4f8434b8002 0xe5c08381eb08b6 0x35c0708b250266 0x1b3c4ab86af0dda)) (q (w 0x7ae223842f0de6 0x9040f584ad0779 0x120c269802504d2 0x1f3a0f5c6270102) (w 0x19b43e1439796b6 0x134c1a58ac8881f 0x1ae40fa447d89a2 0xd2c45a80bd0d5e)))) (q (q (q (w 0x134c010847d100e 0x941cb41f589a2 0x9041cd81f4894b 0x20431384a504d2) (w 0x10bc1cb81eb0892 0x1c02c8397075e 0x1eda0d6c1ad0126 0x13340d641eb8cde)) (q (w 0x121c42741ad800e 0x12962bc85208737 0xe6e421839b1091 0x17ca256c5bf033d) (w 0x22b429444e98482 0x129628284a489d7 0xb920f3c59d03cd 0x167447842e58b3a))) (q (q (w 0x80e2ce820289db 0x86216fc59d05bd 0x167417642198b3a 0x362ce800c85db) (w 0x42125c59d0495 0x167400940118b3a 0x14be2ce87fc8027 0x2012299c59d13b1)) (q (w 0x167455d45af8b3a 0x17162ce89b68b67 0x6ba2f7c59d15c1 0x265c42941af8b3a) (w 0x1a7435681948b3b 0x6fc26680068c63 0xf401c81d88c67 0x4d4329403d88b6))))) (q (q (q (q (w 0x1ab41f0803c826b 0x26d434c869d0d9a 0x204002800101ce 0x174411985f2807b) (w 0x19cc41e41d98bd6 0x24c02f814a8ca3 0x1cd20a5c633037e 0xeec0fa4677801a)) (q (w 0xb444da84490ca6 0x1c313842f095e 0x6fc02f80810126 0x41c56d468f8296) (w 0x58c03746978102 0x1aa435d869516ae 0xd561aa86ed0de2 0x14099863101cd))) (q (q (w 0x1d6411887c48c63 0x13a45b188030f86 0xd0431883550a5a 0x194c167869708b6) (w 0x7d41d983250776 0x20404980070c4e 0xc8c347863300be 0x6fc0a584490042)) (q (w 0x6fc00384d3085e 0x101411b82ae83eb 0x72429886f88463 0x191c4f181950c0e) (w 0x1aac11882c1059e 0x116c1f08b890de6 0x10bc5378adb0182 0x17c04080930c4e)))) (q (q (q (w 0x6fc00384830296 0x134c31441958956 0xabe11782370482 0x12ac01e819516b2) (w 0x189c21781f50906 0x17c0408093000e 0x1a3c319814b037e 0x6fc049805f136a)) (q (w 0x30c250845a807b 0x1abc35c81050dca 0x201c23e86f70742 0x189c040834b09a6) (w 0x30c26982308187 0x113402f80810126 0x250c4e080070912 0x10bc01e844b0956))) (q (q (w 0x73a061c1bf0296 0x2704011801d055e 0x112c255844d1286 0x204003814b007a) (w 0x30c21781bf00be 0x6fc049805f136a 0x116a01ec1bf035a 0x181a061c1cd0072)) (q (w 0x144c284813301a6 0x4d2069c48b1662 0x1bdc34181330a26 0x24c06984d30c4e) (w 0x6fc003805f0102 0xf412b80e101ae 0x189c163842f0892 0x52e32887da81a7))))))) (q (q (q (q (q (w 0x7220cacaff05b1 0x2a5c44681ad9362 0x6b654b81ac83eb 0x116c1f081f515d9) (w 0x144c2d6813315b6 0x2d2c32786530c5e 0x17c0408093000e 0xcbc46a8257037e)) (q (w 0xf421786270892 0x181c317819483eb 0x140608aed0a02 0x1a6c36d845b01ce) (w 0x20437b83a10d2e 0x181c0608a6e8463 0x2cc428985090266 0x8c2157c0810916))) (q (q (w 0x17c0fa82af09a6 0x34c0df80070126 0x112419788d504ae 0x112c01e842f0c4e) (w 0xe7c57640d3885e 0x181c285850111d6 0x116c07380050182 0x1a5c34d86b70d4a)) (q (w 0x120c04086f70742 0x1ae2118c4d30c86 0x146428088eb100e 0x8c40008019003e) (w 0x204313842f1392 0x129c25784ab000e 0x6fc02f8093007a 0x732118c0d3088e)))) (q (q (q (w 0x5e44a88069015a 0x1b6c35282d9134e 0xf8458f8aed0d76 0x10bc00280bd08b6) (w 0x1c24180810c4e 0x145428086030956 0x111c324851b030e 0x24c06984a7095e)) (q (w 0x2b601e81bf00be 0x39c34c84d30d99 0x8c4324899f015a 0x12ac00384830102) (w 0x17c049803d095e 0x17ca056c0d3037e 0x23aa0bcc1cd06ea 0x6400f85190a02))) (q (q (w 0x1b12000c0e70002 0x16b43038261035a 0x6b628085170c86 0x19342ff81490189) (w 0x31628081db032a 0x223431782ad16a9 0x6b40c38513018a 0x1b6c22d8aed0a02)) (q (w 0x2041d086f3020a 0x264a062c0050906 0x134c06241958d0e 0xca425580070c4e) (w 0x12bc21780ad089a 0x6fc02f809301a6 0x19cc44340c5807a 0x8c6194832304e6))))) (q (q (q (q (w 0x27c411886bd03b1 0x41c289845b0682 0x1ca437f8b290266 0x1bcc36686ef0d06) (w 0x204313842f0dee 0xca419781bf00be 0x120c06284d3007a 0x2b422684ab000e)) (q (w 0x6fc06984a7085e 0x2b60df805f03de 0x69c0e6817700dd 0x39c35086c7000a) (w 0x1a4c34d89e3059e 0x23544d6832f03ea 0x270456e83a10de6 0x132c26384a71512))) (q (q (w 0x2040498007085e 0x6fc01e825700be 0x58c03781cc818b 0x1bdc379869313c6) (w 0xf84037caed152e 0x20400280bd08b6 0xf840d280c281a7 0x1a7c366868713c6)) (q (w 0x2040738a6f0d32 0xcbc16782af01a6 0x235422489ad03ea 0x17c313842f10d2) (w 0xf412b8093000e 0x20403740c3837e 0x6b40c385131562 0x1bcc082845b15da)))) (q (q (q (w 0x134c00284830102 0x1c02f8627085e 0x2b406181bf04ae 0x1be01e8329065e) (w 0x144c4f88ab113c5 0x41c594813308b6 0x1bdc37986ef0d06 0xca403784d30c4e)) (q (w 0x17c040842f065e 0x30c241803d04ae 0x1be0df8007015a 0x14040d6850b0a29) (w 0xc2c107813681a7 0x55415940e78392 0x190c32480e713c6 0xf8457686f30a36))) (q (q (w 0x5e42e740e78906 0x17b2082c1c3042a 0x4140e689a114b6 0x278c17d816302a6) (w 0x142c4e482c1111a 0x34c57680e7030e 0x116c1f086f30e52 0x1405e80c1017e)) (w 0x2c4830c4e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,400217923974498900989845403446898097037330),(2,6277751591327273884958395558468239970313189258148799871885331),(3,6198574434810541547561),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(18,16979460192),(22,98967322140813),(25,604186074354943536044875022504),(30,468429342667087913),(44,756661917842055193),(47,6198574430962116272153),(50,123705259687960),(55,309517050192879483630953766940),(58,7084310912915574169664),(64,548888),(71,900812294652559497),(72,1080969475564830864),(73,6198574430962116370473),(79,2028451434957481487536541967368196),(83,2150158273491421285300415744196626),(84,8301940140817106763921),(85,4295393304),(86,4612154440623095021609),(87,10779756650939664321236299883729308835633409990677),(97,2535563675180253206361507312771100),(98,2535563675180437673802244408287260),(120,83571205996568),(139,117657945956485),(141,423388948346871833),(143,3837138962656239230997),(153,35667148993257142550298631),(154,563009333223464981),(156,123707138244660),(165,123152819290176),(189,15089819494550180372486),(190,8523364151435908554902),(191,1040457422434017449),(192,9003029036946714640556),(198,3837377657284981751813),(199,454892702778163205),(200,10773132750418941878276),(201,10773348923201055662084),(202,262462633392378466706752110620),(208,123707138736180),(213,32038674249289998237229062),(215,1040433780048076967),(218,8560329705974398263431),(232,1035925232752582793),(236,906206264896267624863316426793),(238,105565263495192),(239,1806001728584532012),(243,12483674284),(245,139100301033524),(246,980486293957021771605970952258),(248,247610980067397176060280905734),(251,531472590289051655),(257,623995533130310267332200071364),(268,105015844151461),(284,123151745286196),(291,240188780772717486578908463125),(293,106115355779217),(294,8892267488467496321164),(299,563007134804648013),(300,468429892288651341),(305,1008898681883779112),(308,508965588744806441),(313,131948912312384),(344,106113073643544),(347,9298023808193998979227),(348,9003029036947452944562),(355,68725651234845),(361,238715522013962260),(365,160630891486090920759429394964380205465607),(366,123705259589656),(367,106115557081245),(370,139100905914525),(371,72846304040972138493558980),(372,68916151280401209981665300),(374,139100905971886),(377,15973728443),(378,1130533811484336284),(392,5839020054),(396,17614197995917986568899581444951810054),(397,108311694327940),(398,109411205955716),(399,116008275722372),(400,124804368744580),(403,4169432590550513066057),(408,11953940561512800755716),(409,11953940565911115702276),(411,7969916788280344584325),(414,112163609419908),(415,70126110225837986101665990),(420,15089733919010300411908),(427,12027736550504854511622),(429,8781695141208057831625),(437,963883583378350214),(438,1035941177416278150),(441,139103254085696),(450,604186074244249544311061151885),(452,1013428677843796115),(459,138546787024920),(461,747659117976141924),(464,15053020595190753755202),(466,112709740839044),(468,113809252466820),(470,120406322233476),(471,16979329088),(478,20605326109426132610780269359451734044),(480,2662693),(502,122608969900183),(511,123314603042287727034376258),(519,139100301295668),(543,119861130453138),(554,123707138146329),(561,8265145763751085457574),(578,20273120537384713750988959751904575532),(579,132506655170726),(580,52232909922324),(584,2393586806745581217320862983831572),(594,9003096605238333579460),(598,76473302878739515617616004),(601,139104327958592),(628,4169450606598088564777),(629,4949492320208892266954423460503590),(630,103915996954781),(633,1126030763827601598),(641,138554573168781),(658,1062977070777794724),(661,1071984270166614182),(663,123710025072775),(665,8043748802220925706372),(685,4353940564784773193801),(707,132506655170729),(717,1135039063399170220),(718,16912310364),(719,4538430527368699109414),(722,4169432590551519699012),(725,68726255427661),(727,8449622213886123122823),(728,13429734148748914294828),(729,1013429776952729733),(730,13429788191944442740780),(731,9335178535360133562461),(737,1080994217999302828),(738,981897982156251301),(744,1648378493358686254),(745,1013428127148458119),(753,1080995317645164718),(759,137454927200428),(793,468427693399646249),(796,9334908288592877338778),(827,65894058146388948185825332),(828,106114147156008),(830,1751936540138848260),(831,16845750444),(832,1769950938648330244),(833,1787965337157812228),(834,414377898519330836),(835,1751958533056086060),(836,1823994134176776196),(837,1842008532686258180),(838,1099002568590901426),(841,3252489),(845,3252501),(853,3252517),(856,3350821),(859,3252519),(864,1783483730447679532),(866,1819512527466643500),(867,1842030525603495980),(868,277330607695589446404865884176),(870,14352044320389790793794),(871,14499618272979467206722),(876,307041168638452088749129302044),(879,3350847),(880,756685010740740136),(889,14942340130748496445506),(891,14610298737421724516418),(893,508946894631018513),(897,106114952462388),(904,900800198816596040),(907,80273342496852),(908,864771401797632064),(910,1134987379439861884),(915,1080944183911415920),(918,963850593599782998),(919,1035908187637710950),(920,684627416702812184),(921,1008886589873487968),(922,810728206269186100),(923,309519165997544756919897989124),(928,1777731),(929,3984965149811403989012),(938,8301940153461960220805),(943,604183958513249628683049336892),(951,3726625148993387438100),(962,5704802357),(963,617050328923709508),(964,1040449724912705683),(966,60480052568102),(967,9335097462319832539309),(968,1071983720276877513),(969,130305551278212),(970,8781650096413811916950),(984,4353900032388126728239),(989,3837377668281373466665),(997,470462553483873065505227350052),(1001,1134992872366907445),(1009,35667149065323534828773383),(1013,125357748199465),(1015,2150098844208105591415719610859524),(1017,2150098844208105591415721020260358),(1019,70125667436395982534803588),(1020,4899495977),(1021,8523395679932774531204),(1023,8301958157414907936913),(1024,47834460635158),(1027,14942340133497879494722),(1031,131956697792617),(1040,414377899861377029),(1047,3837377677628765970468),(1053,436895897461628957),(1064,119989023840511190087385094),(1069,463924093772251215),(1070,779213455781740692),(1071,563009333223923780),(1072,69823140833611887920095368),(1073,382838957635182617),(1074,8117549263472565567628),(1075,51682885394454),(1076,50583374045204),(1077,1013428127551529110),(1078,13540387581146570522690),(1079,508967237945262128),(1080,977365238222078024),(1081,64987179143083960426365063),(1082,17614319690372888063741565640026431525),(1083,10268180520),(1084,4295295000),(1085,1044962122311188649),(1086,1382806833200303608436959859097664609058979844),(1087,68311392817365298662866984),(1088,8560329705974398525606),(1089,68309917077839401898541080),(1090,307042076661112988414421516332),(1092,4612194981816908292169),(1093,9335097462319832735908),(1094,262470492037476332793191841836),(1095,968384434159108228),(1096,131956831232101),(1097,98966314582056),(1098,10268082216),(1099,8560262140434176327816),(1100,1044962122310688903),(1101,10268532776),(1102,47834460618772),(1103,1080989265095893016),(1104,1564844),(1105,46733808001044),(1106,563012082607030332),(1108,6493961058811382923397),(1109,9003029041897000100018),(1111,900803498021822473),(1112,999919528229519510),(1113,2150190453584585897409895756611588),(1114,2150183033198643116711202311913476),(1115,76473561146694288360972484),(1116,9335097462319832473764),(1117,486445941139333188),(1118,3984965149814021595204),(1119,1126034062429536443),(1120,1099002568590942395),(1121,3837377660034230853670),(1122,4169419053361002782758),(1123,54431530385428),(1124,9335151503865624019122),(1125,436895898602479645),(1127,8412616123095850721344),(1128,1126004373065261210),(1129,563017031214440493),(1130,454914145604223049),(1131,810733700538114069),(1132,3726571104149598183449),(1133,8412616116498780954676),(1134,563017029805154357),(1135,563017029805252677),(1136,81919790981188),(1137,4169401049959085973512),(1138,563000535318700052),(1139,4612100396326712680473),(1140,475423382946137693177195593753),(1141,88859885123832280323784710),(1142,563009333223923732),(1143,554002134774620228),(1145,7084401004151520624668),(1146,68725651431484),(1147,563000536661000252),(1148,4169419070955336572998),(1150,382843355278901268),(1151,7379454324941129851014),(1152,382835108740366361),(1153,8117414155483744444549),(1154,756683907134595081),(1155,508966136420106257),(1156,108307600261140),(1157,436895898602676292),(1158,7674638263315883761806),(1159,68725651243059),(1160,563000534983155732),(1161,1040437078246555688),(1162,4868332964281059952613237246247048),(1163,436896998315434013),(1164,563017031214735452),(1165,563017031214342189),(1166,7084252354570109820981),(1167,127008962560169),(1168,454896551270432809),(1169,13825794191),(1170,4169292949822187552793),(1171,562996688168656916),(1172,1044962122512515238),(1173,8523413684433733386406),(1174,1013430327178879174),(1175,118761685827731),(1176,463926291520200745),(1177,1071984270167023791),(1178,563017031214735420),(1179,1040455769877504071),(1180,4169432575156343152648),(1181,4612194980714980483113),(1182,7969930299079226622021),(1183,9224412490427845296295),(1184,126457259827241),(1185,562997787881611284),(1187,51682885672982),(1188,1071983720276738214),(1189,594283158540450264216363139238),(1190,73753035317191151377784965),(1191,1013428677844189334),(1192,3837283095438514528273),(1193,4612172464368527310884),(1194,131956697014313),(1195,2515281263158786803703400460992540),(1196,70126220906302428157116551),(1197,1013428677844287638),(1198,137453853196399),(1199,1080943079768596521),(1200,563007134804615245),(1201,792725353370058887),(1202,562996688168853533),(1203,1071984270167023814),(1204,73753035317191152250495140),(1205,1080969466973855761),(1206,8855301925678172479529),(1207,262468981064678267941168398340),(1208,131954817966121),(1209,4169432588350818648072),(1210,382843355748802580),(1211,752191854459879465),(1212,124804368728071),(1213,414377900465430553),(1214,68725181653069),(1215,138549807513624),(1216,53332421550148),(1217,495453140528414790),(1218,981897982156210240),(1219,923346238124040346),(1220,7674750854955835465861),(1221,1067415241476603984),(1222,62129588469840),(1223,4612194982366664212548),(1224,16912310332),(1226,37783101295547713162223652),(1228,68725651243067),(1229,6174711875),(1230,1098981675319459988),(1236,68725651152941),(1237,123314344747336099095494722),(1238,68725651284027),(1241,486445941273698340),(1242,7181074456),(1244,486445941273698372),(1246,8322416704),(1248,563003285574426644),(1249,1085494518957662409),(1250,72846340826363998915141768),(1251,3837283095438648746009),(1252,4612172464368527114300),(1253,108312969494662),(1254,76171551048213166906933438),(1255,247610980104290664207699984388),(1256,1085495069048881318),(1257,1139544861311647922),(1258,58830852235332),(1259,292185889495310207192488157204),(1261,54432000286740),(1262,2271899778577775274351287710793772),(1263,75566645376010738036424871),(1264,68725651497020),(1266,981902380337037398),(1267,8892371097102147199126),(1268,130857119236286),(1269,1085494518689226953),(1270,50583642480708),(1273,4612194982366664065072),(1274,70126220933327874010955926),(1275,1080983771162443888),(1276,64877025181766),(1277,8523395679932774949014),(1278,8560262142083443769477),(1279,999917878962077831),(1280,999917878962102407),(1281,563003285440069692),(1282,8117490733720443977873),(1283,15053002578593220976646),(1284,981897982155882520),(1285,277331515718200808123054522372),(1286,18611402971251436539972530031500501053),(1287,936845489248256133),(1288,1085494518219350185),(1289,120411020517574),(1290,549702806031294986360667471910),(1291,563017030878896181),(1292,4612194982366663966780),(1293,3837377677628094857224),(1294,569520428118590078569229238409),(1295,37783101295547711215902773),(1296,999917878962176153),(1297,1080989266169634856),(1298,131956831232073),(1300,4077200137519648869663935199453208),(1301,53332488675408),(1302,1080956276592681000),(1303,6678478045741919027240),(1304,414377900465627161),(1305,4612194982366798454852),(1306,10810269458237556883522),(1307,4169432575156343218193),(1308,1035925232349929606),(1309,4169459613797343305745),(1310,3984965149813551693844),(1311,454914145604149268),(1312,508966138433806372),(1313,563017029335531597),(1314,68725986992195),(1315,51682885672985),(1316,1044962122311262409),(1317,1013431976379072665),(1318,66498963782544987180384389),(1319,73752924623204367514050724),(1320,131957436235919),(1321,105563384447028),(1322,328801260268757000),(1324,1040455772629680294),(1325,1648378493358686247),(1326,8818075149170713051206),(1327,999917878962176135),(1328,8191327264457945718919),(1329,972895731106242695),(1330,66498963782544987180384401),(1331,8560329707622726180999),(1332,72846562344937562689806512),(1333,8302034753247350726857),(1334,69218973103238798703640712),(1335,163423802254450952530827460612),(1336,1013428127148482695),(1337,9003056070092773687460),(1339,1139544861982818492),(1340,65289669010057028514816133),(1341,1135039063399170237),(1342,999919528296767623),(1343,4169459613797343305769),(1344,562985691106394148),(1345,1044962120431952038),(1346,1062977070777794597),(1347,120411020517526),(1348,563003285440184388),(1349,752158315597078536),(1350,999919528296767638),(1351,531478088182808646),(1352,1062977070777532485),(1354,972895731106496665),(1357,123709488152729),(1358,3837377684775725768740),(1359,574474002033391393987513073798),(1361,73753035317191154398240964),(1362,1085494519158989001),(1363,127008962322503),(1364,170159961016954809447304334504568998232070),(1365,76473782561670216627486877),(1366,1013428127752831126),(1368,68726725025851),(1369,999917878961823879),(1370,8523409192380991725769),(1371,105564390883353),(1374,35667149065323534828748807),(1375,7896107245602079424593),(1376,130857387729065),(1377,2028404386586195586886435954900998),(1378,4169459613798484222000),(1379,1008926177124515936),(1382,8302039255746660728856),(1383,122060287959187),(1384,1044962122311188615),(1385,1067474069576982676),(1387,14647012045846229434372),(1388,7933005259342915731601),(1389,163423802254450953630540414980),(1391,562996686692458525),(1393,17614096571487847391846150224063021060),(1394,563003285440184340),(1396,3837377660034230853640),(1397,1071984270166999175),(1399,382835107062530056),(1400,20771479616327491572077834781940203566),(1401,112163609419925),(1402,3837138962656239230993),(1403,65289336770480576039813254),(1404,15089828501747556081668),(1408,70125630574459423940616337),(1409,1472713363241877508),(1410,31435871794169839217975337),(1412,68726725238869),(1413,3837251556495415607321),(1415,1652879341253935148),(1416,18777597050402363529304283675741339692),(1417,4612122914324849532953),(1418,4612194981816908029993),(1419,382843355748802585),(1420,1035941177416278159),(1421,68723436593188),(1422,3726625148993857298457),(1424,1643872141999194156),(1425,2150098845719447346883892655210500),(1429,3837283095438514528281),(1430,8302034753247350694033),(1431,508942496182009897),(1433,4021845109568224796722),(1434,508942496182009901),(1435,508967238012370989),(1436,108307734503444),(1437,4501284810151336255514),(1439,563017029469773901),(1442,3837233542096905895941),(1443,292768063861006357),(1444,123707944042560),(1445,68725584339004),(1446,8302030241949530955840),(1447,105565196656692),(1450,68726724984891),(1452,468400752277233669),(1454,8854932610720404930640),(1455,4612176961917619044372),(1459,1085494517279801510),(1461,508966138500735047),(1462,15100371008),(1463,292763115857453076),(1465,4021858607171692167176),(1471,132506655170758),(1472,35738154827823),(1474,14610330271413866733609),(1475,13429788191944442880044),(1476,119688268305299409180672066),(1477,97868078956694),(1480,1182081064950990600054872032084091945642672132),(1482,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080943,get4 s2080943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7b434d86b70001 0x10bc037844d000a 0x95c02f80810126 0x2b406180c5007a) (w 0x1b02000c1bf000e 0x1a0c5a381c9041e 0x144c2d681331722 0x112432980d701c2)) (q (w 0xb44163894311aa 0x189c2178001095e 0x2b401e805f0102 0x24c02f89b5037e) (w 0x2b4c2e14001837e 0x514335865b07aa 0x17c0498396800b 0x3c2003c1bf0002))) (q (q (w 0x18cc000805f0532 0x24c003840f037e 0x1dfa000c1bf0c66 0x1884002400782b2) (w 0x1cba002c2ef0c6a 0xf600680130022 0x16600080590ead 0x1d9a02fc5830715)) (q (w 0x24e3ad806f8cea 0x1d6a056c6710fc9 0x1c0a05fc7b71462 0xf741bc40c381be) (w 0x433c40c587c2 0x35e000887681a7 0x162070c62f0329 0x133403740e78542)))) (q (q (q (w 0x4c008867680df 0x1334061806e820b 0x1be217844b01ce 0x1d7a061c4cd01a5) (w 0xa9406140d38646 0xa5c3ce406f80de 0x1bc21780bf0002 0x4c370406f81ae)) (q (w 0x25ec3bc40c3801a 0x4ce166865281cf 0x16209bc5ff04f5 0x1d620a9c299052e) (w 0x1eca0bcc77311ba 0x15f453941958ce2 0x6b61688774834b 0x70e3b380df0f85))) (q (q (w 0x17fc09982cd1665 0x57c0f6c1790eb2 0x10bc0a9806f0892 0x14942be876a83df) (w 0xf841f281830a6a 0xb3405785a104f6 0x1da42ff85fb0266 0x266c43481790eb2)) (q (w 0x189c03784490646 0x7bc02c8153085e 0x1d620f7c06f02be 0xeec09981f582be) (w 0x1bc217844903de 0x193a0f7c4d102a6 0x8562898137826e 0xa7c3cd8133059a))))) (q (q (q (q (w 0x15ec1be87a28463 0x14d429280390f5a 0xf741f2818308b6 0x17ec057827b07c2) (w 0x193c5a583190bfe 0x4cc16685a10776 0xc8c4cd879b0f56 0x54c0f782310232)) (q (w 0x21a4313842f0892 0x7bc14f800100de 0xe414b87b48073 0x37c4bf406f8002) (w 0x1ed403787cf0896 0xe6000842f0072 0x1be3b880df0f99 0x235c3a980e30eb1))) (q (q (w 0x7be06f8768815f 0x8c6434866d0385 0x412bc29f0f51 0x1334118866d04c3) (w 0x113201cc1530072 0x19b43da4231865e 0xab60af87e68543 0x11543ac42af8cea)) (q (w 0x54c26687c3058f 0xb64000889285b3 0xec03842d982a6 0x4840ae8329065e) (w 0x1a4c080849108b6 0x1c6217844d1712 0x189c3b381c309a6 0x43fa82d904e2)))) (q (q (q (w 0x1cca1a5c039094e 0x95a1aac0eb01de 0xe41a58001094e 0x120c269895684af) (w 0x1fd4217844d0772 0x13343b381c302ae 0x95c16c82710072 0x26417881448697)) (q (w 0x9142e3874b0bde 0x34401283bd0bd6 0x18d424d842f089a 0x255c1dc83b5077e) (w 0x20424184c509a6 0x1dfc1b980390232 0xd2c2668257107e 0x19bc0ac87da804b))) (q (q (w 0x95c266883f004a 0x7cc3538192804b 0x8c326867d0a26 0x2c5c13e82810bfe) (w 0x406f810301fa 0x95e33a875a81fb 0x1244038823110f9 0x10bc06f81010622)) (q (w 0xb6401c80010c4e 0x1c6269802509ce 0xd041a9891f0ed5 0x287c083876908b6) (w 0x189c21784470632 0x41e25580590906 0x8c49a82db0d05 0x9f414085ff04be)))))) (q (q (q (q (q (w 0xb3416e8107089a 0x189c21784ab1712 0x20426980390906 0xb64012807104ae) (w 0x1c6012807100ca 0x41e3b9866f0eb5 0x1c4257815702b2 0x247c3ef40718072)) (q (w 0x95e06b80708463 0xd2216dc4791659 0xc64226827d0656 0xe84313842f03ee) (w 0x1e8a0fbc08109a6 0x7dc14f873b05b6 0x4640b184ab059a 0x4262849b0906))) (q (q (w 0xb64012807104ae 0x19b440b40398072 0x95e14f82a083ef 0x9403880010072) (w 0xe633a87e6804b 0x1c64e0811b048d 0x1c4083ca47020d 0x129c083407182ce)) (q (w 0x1d62038c071020f 0x94038817502a6 0x270406f887880e3 0x28c4158411b8002) (w 0x9c421780bf0236 0x59c0128071020e 0x2fe25c898480e3 0x1c2083c66f0f69)))) (q (q (q (w 0x24a038c16701ae 0x4043ac40938202 0x251c08087668237 0x3b40798730848f) (w 0x18b424642b18ea6 0x251c0a9811a85b3 0x46e0008895004a 0x27a07ec2cd01f9)) (q (w 0x9412341538046 0x144c04f424780e2 0x97c01180a70c9a 0x9f4140844d0bfe) (w 0x91a04fcb4b085e 0x28ea123c07104c2 0x1c404942618812 0x2b0a049c025128e))) (q (q (w 0x11240f681790bfe 0xb34320878504e2 0x1d840448a2882f3 0x1ce40bc8b890686) (w 0x2e541858163045a 0x1d4c02c800103d2 0x394341842f12ca 0x5e63c282cd013e)) (q (w 0x4cc05383bb0661 0x9c4217844903da 0xb345a586410f0a 0x21ec30c829283db) (w 0x1d843b581b30b06 0x7b45c48343069e 0x1a0c37581791142 0x27c05e80e502f6))))) (q (q (q (q (w 0x3e402c82cd01fa 0x16601f83410f0a 0x91a05ec1590ea5 0x189c22b805900ca) (w 0x10bc0388025128e 0x94523811b0126 0x1c633a87de80b3 0x1122049c0d700b1)) (q (w 0x10bc1a180a71712 0x1e8c054873a814f 0x34407c8163053e 0x3640728683014e) (w 0x41668b4b013e 0x27e01f81190102 0x115c04f800104ad 0x944a3842f0c4e))) (q (q (w 0x46c12380590126 0x16600880c2804b 0x21ea049c5cb0be1 0x2b8a04fc72f0b06) (w 0x37434540a78656 0x27c38840a981aa 0x57c3f0409f8642 0x1ebc44d829b0eda)) (q (w 0xd2000c001004a 0x2572012c5250a06 0x65c45c40c3898a 0x3f62ec854681af) (w 0x246208dc12903cd 0xc43c9412991de 0x2bc20bcc5270a46 0x12f400941ed8b4e)))) (q (q (q (w 0xf7c2f64247896e 0xbac14242578be6 0xc4619e820285bb 0xc660cb896903a5) (w 0x17c21a1c02312e9 0x22321a4c3f9045a 0x11321a5c4ab093e 0x2c842d8434f8a1a)) (q (w 0xe5e2c48a6686a7 0x9f413f82c90325 0x93c12481e6873f 0x25d40a982808493) (w 0x2fe26080be82a7 0x2e121dec6030a69 0x101647581cf0d6e 0x1fca053c313014d))) (q (q (w 0x7fc0cf42d385a6 0x14842568526833f 0x67429344558c3e 0x2554511447d8672) (w 0x12464b887a2891b 0x12863ba85730f01 0x1da2256c5dd0a8d 0x15cc3b844d18ada)) (q (w 0x15cc3cd44d38eae 0x15cc42545098f9a 0x6640d2450b8f5a 0x44388450d8672) (w 0x210228cc013001a 0x12b2298c8450ab2 0x22da0d7c1e7035e 0x10f44c284ad866a))))))) (q (q (q (q (q (q (w 0x26f2137c26f0c3a 0x16b600086410aca 0x19042e1c5e51379 0x6bc13787188b9f) (w 0x35c31a83971492 0x1f543ef85050a1a 0x15cc2b885590f3a 0x1f7430f85cf0fca)) (q (w 0x19bc000854f0b5a 0x1824095849881af 0x175c1ad426f8c1a 0xe5e2ab89b286b7) (w 0x126601981ff0a45 0x143631b84b90cb5 0x952103c2070275 0x155e05c80b30436))) (q (q (w 0x24ca2d6c05d11c5 0x172458845cf8bba 0x107404d83d68bb3 0x18a62de83350982) (w 0x240a318c18504f5 0x124c097463381de 0x33c24a843e8927 0x33e13588bf0576)) (q (w 0x74224ac05d0399 0x11cc55a41d1842e 0x194627088b08c6f 0x9a2193c567064d) (w 0x188c23e42698ae6 0xd6e2bf835a88fb 0x29ba18bc31712dd 0xc4c4e746778102)))) (q (q (q (w 0x1a4e2b78b048d1f 0x7c234ac08115b5 0xc4c45a41f1862a 0x7b62c981ec862b) (w 0x7c22ecc5950bb1 0xb5c56f41f18076 0x1a5e2c98aa885af 0xa4a34dc3290899)) (q (w 0x104400646158c2a 0x2c3c2e8469d8832 0x15341f685ee8d3f 0x6e42ee857b0526) (w 0x141406781e70b9e 0x1ec09343ed9142 0x1d5c06d87748d43 0x1a9613583ec8d47))) (q (q (w 0x1daa354c7eb0f45 0x1d5a356c7570ac2 0x15843d944d189a2 0xbb41f646b38ab2) (w 0x99431086350b9e 0x142c1f6c5050f1e 0x1ad62a7848d0d66 0x1ade3d485731079)) (q (w 0x1fac354856b0f55 0x25c451684908d53 0x1a9635281e68923 0x22e4290850d0b89) (w 0x187c17286a50b7e 0x14362e786350a0a 0x128448b866d0d6d 0x12b42298a490a1a))))) (q (q (q (q (w 0x187c2a784910a0a 0x1424359850b091a 0x15cc427450d8002 0x19ac28645c58f5e) (w 0x433584530d6a 0x1a9626c8acc8a1b 0x44009800d0641 0x227c0af80d68643)) (q (w 0x14c235ac66b0002 0x9ac0d745319122 0xa7c35a46198c32 0x10bc54746b58a1a) (w 0x143448f83410c4e 0x5d43b546b78d6a 0x15640ba87708d73 0x19ac00086b70d72))) (q (q (w 0x275c3b340d781ae 0x227418980d71072 0x35e31386b50a0e 0x1daa189c341151d) (w 0x156435b87c701be 0x406b806f0386 0xa7c286406f8cd6 0x1f342ac87c681af)) (q (w 0x19b406b806e8d6b 0x1bc14b850c80df 0x20542ac881080df 0x1e6c2b787c481af) (w 0x1ade0dc81e68a1b 0x2a7a35cc56d0e85 0x9ac14946bb8366 0x9f235fc8a10d7b)))) (q (q (q (w 0xac05946c384ba 0x10d422c46cb805e 0x19f434c80e88da3 0x91439d46d38102) (w 0xfac00846d58482 0x289406b46d78786 0xe5c0e0878c81af 0xe5e043838c8383)) (q (w 0x2a0a0efc1df0db9 0x9a442746db8372 0x1b7633787e084d3 0x14a429285050b1d) (w 0xc8c2d081830dcb 0x1a44a885f3039e 0x162373c36f0486 0x2d72374c41d082a))) (q (q (w 0x1482376c5930b2a 0xf0c29046ef9316 0x15643b846f5878e 0x15643ef46f98ed6) (w 0x15943ee46fd8fca 0x106c00647058fca 0xbfc46844138826 0x126632c849885ff)) (q (w 0xf1427b848f0985 0xf1605c81450276 0x213c4098a111059 0x5f2261c7af1092) (w 0x11cc23444f78222 0x5fc421465989ba 0x17142b885651026 0x58441c45c5909e)))))) (q (q (q (q (q (w 0x1674253881e8e0f 0x20e436e859d90a6 0x204a36ec3070cea 0x161c3c887af0aee) (w 0x214a2c3c5c50baa 0xa5c3e48a170cda 0x9a22e2c5990b26 0x19ac2ce470b8ce2)) (q (w 0x9a6385883904d2 0xa5414b87e10f5e 0x1c2e0b388388b3b 0x9a636e82690fc1) (w 0x1c361ae85830a91 0x263420385c51071 0xe6c36e88130fc2 0x9a43d781b302fe))) (q (q (w 0x20b442488430b0e 0xd74239805e82ff 0xfe440f83291026 0xc8c42486710dda) (w 0x224430405f93aa 0x102c409874d06ba 0x213c37683f9080e 0x20e450b88530cd6)) (q (w 0xc8c36e87e100be 0x164c13487af13aa 0x21240bf882d0b32 0x15b42b584c280bf) (w 0x1f220bfc17f0aca 0x17e0bf805f0b3a 0x2db20bfc5611305 0x193a134c70702be)))) (q (q (q (w 0x9a43b6439b894e 0xd0454d870a84d3 0x1f842b086250a6a 0x165c2ca829d1136) (w 0x17e416805f04d2 0x9a63e48a170fc1 0x11a2261c5d712cd 0x27f418d45878c1a)) (q (w 0x165e21684708b2b 0x1b4a2cec5a1142d 0x1a0c37b8b890946 0x15d456244a38102) (w 0x171608882928aeb 0x17b2369c3bb0b61 0xdb236ec5a30ad2 0x28f43e246ed94be))) (q (q (w 0x97c0a9470791b6 0x57439f41538c0a 0x144149470b82be 0x1efc03787c080a3) (w 0x1c561ac84688e27 0xca38fc3291371 0x1c52019c5230402 0x252a100c4db08e6)) (q (w 0xc7a38ac3410b8e 0x8045008acf13fa 0x136c239841106b2 0x141435b854c8e43) (w 0x241445787a28d6f 0xc6c29982e68e57 0x4c00689f7007a 0x153201ec4730022))))) (q (q (q (q (w 0xdb23a1c4690c2e 0x11a23a6c3e90022 0x15123aec31d063e 0x2b0a3afc5db06c6) (w 0x28a3c5c5a90b46 0x21c3de478d87ea 0xb54318478f8e7a 0x194c070864a8c63)) (q (w 0x124419a848c81c3 0x1f5c00087d88f27 0x1b9e20486e68f2f 0x1e6636387230b69) (w 0x1e86317862d03d9 0x14923f5c2cd04f9 0x9f40c185ff0b3a 0x206a2cec2cd0502))) (q (q (w 0x143459547f380de 0x1efc46d87bd0f36 0xe2c53185948a1b 0x16561ae878908ee) (w 0x1c5a3c4c2cd0615 0x107c27e47fd8002 0x201612086dc9007 0x29aa409c5bd0a51)) (q (w 0xfdc3ca4841897a 0x364428479587e2 0x213e219844a908b 0xdb2428c15509dd) (w 0x23d422543e987d2 0x133e26784ee90a7 0x217a42ac5710ff9 0x242cc3250b4e)))) (q (q (q (w 0x191c13e485f8ae2 0x129c47646478bfe 0xf3c1e180b890c3 0x36c42943c3867a) (w 0x12bc47a892690d3 0x168c19489c890f3 0x11d40af873090f7 0x137418f831d08d2)) (q (w 0x21f40b38ac690fb 0x21f61d283a9075a 0x1a2242cc4ab10b1 0x2bba06ac0d501ba) (w 0x129c27740dd80d6 0x5423b83968d13 0xfe4203840b0a32 0xea418e831b075a))) (q (q (w 0x19bc38e4397874a 0x21f44c284ef094e 0x13745638397098a 0x1c5c1d683a50752) (w 0x14660b08730872f 0xea426e8ac7072e 0x28221cbc3a5075a 0xeb41d481610222)) (q (w 0xc741cb8471074a 0x19d45634397863e 0xea443e8985072e 0x1ff21cbc3a5075a) (w 0xea41cb89e50ae6 0x1ae238ec3ad074a 0x156404f46b98b46 0x1c74370831d0002)))))))) (q (q (q (q (q (q (q (w 0xeb41cb89e50e2e 0x272204fc3a9074a 0xca434d851b04f2 0x279442a809e8e3b) (w 0xeb41d483a5072e 0x1ff626b8a5e813f 0xbd614182f50a51 0x80a1c7c41d071d)) (q (w 0x248242ac38b1546 0x20bc224487d921e 0x130e1b184c2905f 0x24d2443c2410f11) (w 0xfcc23748918bfe 0x32c09d43ef87de 0x123c09743f3818e 0x38609a80e0891f))) (q (q (w 0x51209ac5771615 0x278209ec13d056e 0xff420186f70946 0xecc19942b78d06) (w 0x135e26b8a8c8667 0x32173c35d05cd 0x412299c53306b2 0x2932449c41f082e)) (q (w 0x49a44dc3a7097a 0x8a405248a781de 0x43c0858734915b 0x22d62038a7e9163) (w 0x22de08a81130e69 0x1efa45cc9fd0e69 0x90c57a48cd894e 0x1ef446d88d891a3)))) (q (q (q (w 0x23763e2834106ba 0x1374475c1610f85 0x12962dc84a491df 0xdb65098a7d06d9) (w 0x1a0a1fbc3f71159 0x1efa341c06100b6 0x23c63e088ad8002 0x11dc51048f588ea)) (q (w 0x8401f869491f7 0x104431b81048d2b 0x243e12580b09207 0x148a48bc1670f85) (w 0x8418a492192ee 0x1d62493c4490896 0x59c207494382ea 0xc9448541eb83d6))) (q (q (w 0x130e2bc84c2881f 0xde41bf803b06ad 0x25161fd84ee9217 0x6d6282857d0369) (w 0x131e21784c7124d 0x1bda493c1b303a5 0x1174334494b8d06 0x2c077889a88bb)) (q (w 0xbc1e7833c92a3 0x1f142d18706805f 0x168c45d869a8e0f 0x1b4444648bb8652) (w 0xbec17c814d02aa 0x1fb440f83fd0da3 0x17c41db86270f12 0x9042b985ed0b52))))) (q (q (q (q (w 0x234c2ff8630876f 0x19d40b0881a92bb 0xe161c283d692cf 0x1dc2395c72b0241) (w 0x25a63ab85770dce 0x1a1a4b7c0fb15ad 0x2b424b8c2fb05f2 0x2284067497786c2)) (q (w 0x260e113829292f7 0x25ea4c5c1b91266 0x9942828293056a 0x10ec30981e30c46) (w 0xd6c00940cd819a 0x148c1e6833d0b36 0x33c17182830a4e 0x78c00586230a0a))) (q (q (w 0x33e21e843b0c26 0x60406782890199 0x794311850504ca 0x18ec00940cd83c6) (w 0x3240bc861d1492 0x148c1e68205050a 0x6e40f3819b0a4e 0x33431182650a0a)) (q (w 0xa4c332861c819f 0x99406380c90303 0x141406785470c46 0x148c1028284818f) (w 0x79a064c6230336 0x33406380c90b9e 0x209a063c2650a0a 0x3363b2877d02d6)))) (q (q (q (w 0xa140f3843f0571 0xdac0bc85bb0756 0x240ce847d0a46 0xb8c0f340cf8c46) (w 0xcec06482850b36 0x33c293852302f2 0x6ec18e819d08fa 0x14142a385451266)) (q (w 0x33e063862304ca 0x6744e589770679 0xe9c2cd82030a46 0x141433f861d087e) (w 0xfb4063862304ca 0xc6a0b5c0cf0baa 0x149c018817912ee 0x994282819b0192))) (q (q (w 0x5ac064c0c70c46 0xc7423e836a82d7 0x177c4c58549009e 0x994282816b0372) (w 0x1c9a067c0cf018e 0x1ac52a409f813e 0xad61b48ad082d7 0x3417185d70b35)) (q (w 0x272c19d82850a46 0x188c282831b0062 0xe5c2ea87268573 0x22ac15c8527033a) (w 0x15140dc80c903ce 0x31c31182650a92 0xae628280cf056a 0x6e407e86550b35)))))) (q (q (q (q (q (w 0x22ac21c81e70c3a 0x5e419d8285001a 0xc740ce85270a46 0x31c31182650192) (w 0xd8c1ae8505056a 0x2282063c0cf0572 0x10ec4e940c98b82 0x3f60af8770819f)) (q (w 0x5e606385790532 0x15e40bc82950fc9 0x10e44644179818e 0x3419d88128573) (w 0x2da171c623033a 0x1b9c39c435b883e 0x33c1cb436b8eae 0x99428282b905c6))) (q (q (w 0x5e41b183690c46 0x5c414a87d4819f 0x22bc1be43ed8ec2 0x24141be443d8812) (w 0xfb4204843d0eae 0xd6079803487db 0xe5c08980c90525 0x60c2948503006a)) (q (w 0x9040b58323039e 0x1cec39f8739115e 0x141404783ed0e8a 0x15ec2a7862304ca) (w 0xa541b483410afa 0xd606385790a82 0xa4c450819b05b9 0x188c132811301da)))) (q (q (q (w 0x14a41e88864811f 0xc740ce833b01e6 0x141401a809b011e 0xda406385410c46) (w 0xdac3b04035874e 0x34401385570e56 0x140c2e083c7050a 0x67419d852905ea)) (q (w 0x44c232831d0c3a 0x1414149829501f2 0x15ec2a7862304ca 0x31c2a085790afa) (w 0x5e4067803506d2 0x1d844b48738806b 0x3260648034811f 0x188c0ce833b0a51))) (q (q (w 0x10ec32e861c819f 0x141406480cf072e 0x5e41b4862304ca 0x29ec2944035806a) (w 0x3421c868c8193 0x10ec3468012819f 0x33c18e42dd84ca 0x994282803505ba)) (q (w 0xa641b183690c46 0x2be421a845a806b 0xff437186eb0d9a 0x271c01183330806) (w 0x189c120816b026a 0x33c14a87d6819f 0x1fb440f83410ec6 0x1e9440482991032))))) (q (q (q (q (w 0x15f42bd854f0a0e 0x322067c035018e 0x326311828305de 0x1e9c3b28b0b1015) (w 0x57c3ec41358002 0x33c14a80010eca 0x31c2a78299006a 0x208c0008830819f)) (q (w 0x15e42a78035019e 0x6e44c14035818e 0xd413281e70d6e 0xa0e31e892a819f) (w 0xb76311819b149d 0x1d5c3b882410bd9 0xa6426e848085eb 0x44c21d892f08e2))) (q (q (w 0xcee55684808667 0x13b21b5c43b125e 0xa142a68293044e 0x5a40c181a30efa) (w 0xdac3b28135124a 0x4d6120800104ca 0x44c113c15f0ec9 0x141414c8001026a)) (q (w 0x15f42bd854f0c46 0x4d60bc8035018e 0x23a1cbc115044d 0x14a41fb86cb0e16) (w 0x16841cb809f033a 0x171c53f85ed07f2 0x15ec282828d0a9a 0x9040008295006a)))) (q (q (q (w 0x5e42bc854f0c46 0x4d414c80c70afa 0x12bc06988f6826b 0x249427687730ea6) (w 0xbdc14981a30372 0x141414282bd0616 0x34e120862304ca 0x66c0e481a31715)) (q (w 0x31c2a782650306 0xb8417580ce872f 0x4d41cb80d287a3 0x34e0bc82410532) (w 0xa6409ac15f0ec1 0x34e06980c70af6 0xd4063857b0665 0xbcc26e867a8667))) (q (q (w 0x33c45082930a7e 0xa54063857904ca 0xfb63518878872f 0xa6421ac15f0ead) (w 0x34e063857d01a6 0xa6421ec15f0ec5 0xb4442940d381a6 0x1a5a22dc4af05a3)) (q (w 0x29fc2f6830b07fa 0x153414985c705ee 0x116c15880370376 0x9943fc815f0ee6) (w 0x10f409a824101a2 0xb742168908826b 0x176c33280590c3a 0x15341498651072e))))))) (q (q (q (q (q (q (w 0x116c3ba8a2f0376 0x1e943da80010f4e 0x188c1328505026a 0x5e401a857b0a9e) (w 0xa6406880c70afa 0x116c158413581a6 0x57c3b28773022a 0x48216ec0d10002)) (q (w 0xb74404876300d6 0xa6409a80f9086a 0x15ec2a780d301a2 0x2c2069c0c70afa) (w 0x87411480c90056 0x23cc04a889b0a9a 0xa143bc87db051a 0x34406d873f02c2))) (q (q (w 0x1ac0ce812102ba 0x44408a875b013e 0x99428280f90226 0x1e7401a85790c46) (w 0x1f642bd87d50afa 0x31c2a787d70002 0xaa420240c9852a 0x66c04f80cf006e)) (q (w 0x153c2968183033a 0x21a2067c0c70af2 0xaf41e88779095e 0xa1209ac2950fae) (w 0x188c1328333019e 0x1f5c00087d90fc2 0x1f5409a806b0a9e 0x31c2be879d0af6)))) (q (q (q (w 0xa543f381790192 0x198414940cf81a6 0x5e6132854d026b 0x3b607680f3013d) (w 0x3b4114c1570ef1 0x141406781790376 0xa5406380350af2 0x34c0ee80d30192)) (q (w 0x18e40f340c9852a 0xa2c09685290b7e 0xbb414280ed0062 0xb8c146854d0bbe) (w 0xae408a809f033a 0x15e431182650a0a 0xc60648035018e 0x57c3b1806f0ec9))) (q (q (w 0xa6401880cf8f2e 0x32414a80c70a9e 0x44c08480ce8063 0xa54063854f0062) (w 0xdac06740318192 0xd414a80310532 0x324063854f0af6 0x42627c865a81a7)) (q (w 0xa4a096c95f12d9 0x6ec0bcc54d0cce 0xae427182e3013e 0xa540188299019e) (w 0x31c2a78579006a 0x141413286230192 0x19b424040d381a6 0xa6406780d308de))))) (q (q (q (q (w 0xd414a80c90062 0xc6063854f0af6 0x19842a68369087d 0x6ec28289d30526) (w 0x42423d40358c3e 0xd84336847a818f 0x197c23840c986d2 0x28a063c635018e)) (q (w 0x67c0fd85290786 0xa9c0928053018e 0x24ac2bd85dd0cde 0x3242a4891f0a9a) (w 0x141401a861b04d6 0x16f430f81bb0062 0x15ec23f40538022 0x28e08681150a92))) (q (q (w 0x6ec2828053009e 0x6ec28280a280a7 0x1f4c48e87e68147 0x58c3a540c784f6) (w 0xa7419d847e8193 0x33e18082930c36 0x1e9c41988870fb1 0x12f453240d39062)) (q (w 0xb5c130877d0e92 0x21c441888330fb2 0x42738a9b11ea 0x1e2c15b8a7e8213) (w 0x194c00f80d904ee 0x4361668853026e 0x129c3a58a650efd 0xdc130810d0936)))) (q (q (q (w 0x364347410d85ae 0x129c50188530042 0x1b4a0eec00110e2 0x194c0bd81850e46) (w 0x129c5018853026e 0x77408687b3107a 0x1d041d88037059a 0x22d441f410d8232)) (q (w 0x77642b87b5102e 0x1ef43cd88b50f85 0x4360ee810d0f9a 0xf0c306819f0a51) (w 0x1cfc238809b078a 0x13bc116896b098a 0x129c20385750ef2 0x1f543f387db05ae))) (q (q (w 0x4343db879d0fca 0x494091810908f6 0x153c283800100be 0x33c153854d0b8e) (w 0x247c28285490af6 0x426018809f0376 0x2a6c40c86270da1 0x29fc56283fd1036)) (q (w 0x1efc120895d0f12 0x202441187d7104a 0xa9c084881f0f4a 0xc405180cf0e82) (w 0x247c02980110762 0x171c2a4857b0a9e 0x27c0dd85050a9a 0xa4c08a843e8147)))))) (q (q (q (q (q (w 0x2284141826b117e 0x28c28f85c103ce 0x14142a4854d0bba 0x28e04f80110376) (w 0x65c067c6bf03cd 0x4262be81a50b9e 0x4361b4836108fd 0x6963b1815d0e8d)) (q (w 0x43604f810d0145 0x67c0a280c711e9 0x148c01983cb0306 0x9ac0f385c10a42) (w 0xc4282825b0c1e 0x1f5c1db88248067 0x43d288091046 0xa4c17b88f501a6))) (q (q (w 0x171c14e81230066 0xc428285cf0a8e 0x13c02980110376 0x434248836908f6) (w 0xce04f80a306c2 0x208c3eb88871049 0x185427940c78f4a 0x31c00080d28247)) (q (w 0x11ec24888f5018f 0x48c17b83010062 0x6ec23d80330a7a 0x13c1b0836900a6) (w 0xa7c04f80a3021a 0x12440634033821a 0x49c0a080f680a7 0xa4c30785210796)))) (q (q (q (w 0x1414478805305ee 0x13c02383690376 0x67c04f83610922 0x19b40978031005a) (w 0x31a029c29f053a 0x19ea069c29305ee 0xcc0f185c100a6 0x196a029c09f0022)) (q (w 0x187c31a84550796 0xc4282819f00a6 0x442e0829d053e 0x183c0694053813e) (w 0x23c4029888b0a46 0xda400880310b82 0xa741b0829f0922 0x141404f81bb009e))) (q (q (w 0x13c0dd85cf019e 0x26c07b4053813e 0x139427a81270166 0x9ac0f3822b0122) (w 0x228430a82930cd2 0xda401980110062 0xa7414f804b008e 0x14f404f81bb009e)) (q (w 0x19b4272409180a6 0x6ec30a866906d2 0x14c29e809f009e 0x261c15e827c819f) (w 0x3441c288f101ee 0x13d4278812f024e 0x96c30780cf0cf6 0x141430a82930cd2))))) (q (q (q (q (w 0x11c1b480330062 0xa741b0829f0922 0x14c29e81bb009e 0x4404885c103c6) (w 0x31c4784033813e 0xda401880350922 0x13c14e8361053e 0xcc17b8287013e)) (q (w 0xd601882a68067 0xf2405b40538066 0xe12048c24b0162 0xf4c1ea83cf0792) (w 0x1774187822a818f 0x33400081a4819f 0xda433a830d028a 0x31c1b0849101ea))) (q (q (w 0xa4c28280310c1e 0x27c02781bb0602 0x23c06f8966818f 0x60c24888f104fe) (w 0x31c28283cb0a52 0x24406781e70b82 0xa4c12d860f04d6 0x6ec01880530602)) (q (w 0x11c1b083690022 0xcc04f804b009e 0x148c0cb81ae8067 0x4240c083cd04d6) (w 0x12e560857d0a0a 0x12c029c60f0269 0x13c0198ac1087e 0x27c00881bb06d2)))) (q (q (q (w 0x6ec1b38a588067 0x23e19488bc8097 0x246218849f05b1 0x1a6a056c0ad0fb5) (w 0x1abc33e80d50866 0x18602d80610d4e 0x18ac2fd8a5d0cd1 0x287421d8734818f)) (q (w 0x444093807300f6 0x8943c6407388ea 0x336359850a80f7 0x1e52067c61f0959) (w 0x10e43fe40d387ea 0x3d623982e681ab 0x1e6207bc56b1435 0x2c44d41098b26))) (q (q (w 0x43620c89028017 0x1262091c6110505 0x159443d41818cae 0x696194882e833f) (w 0x2920eec1bf0dcd 0x29605c80b30436 0x7ee3da857310ad 0x2002112c5591099)) (q (w 0x112c1dc812103e2 0xc52115c89d085e 0x8ac4a3800307c2 0x15cc3ce40039002) (w 0x2ce42ce422b8fca 0x42a780df04d7 0xa1e01885088507 0x33403781fb0506))))))))) (q (q (q (q (q (q (q (q (w 0xade000822b091a 0x424682870199 0x42a7826a850f 0x4dc2d08a8484d7) (w 0xb3419184470266 0x4f40ff81448573 0x2b4c09e402d805a 0x1fdc093413d8a06)) (q (w 0x4c04f4127870e 0x13f4524852f09b2 0x14943c98339024e 0x112424d802d027a) (w 0x128413580d10572 0x11e4143827112ca 0x141411582b709a6 0x10bc24680cd03f6))) (q (q (w 0x1bc33a80010a9e 0x215a0ffc29f024f 0xab43b94225844a 0xd044fc422b80de) (w 0x189c093842f123e 0x1bf414186f884d7 0x7fc115800104d6 0x40c001426b8cea)) (q (w 0x22741dc851102a6 0x2d2c4c8828104fa 0x227c16680df11ce 0x43c2826b0e0a) (w 0x7fc115806f06de 0x57c44f40038cea 0x19d40ff80010e0a 0x49c55388008207)))) (q (q (q (w 0xa5c35a422b8206 0xc09380010456 0xc43ac41018202 0xc0ff80010df2) (w 0xbfa001c1010206 0x40631f82df0256 0x27b2081c59304d1 0x127c5a58b09141a)) (q (w 0xa093c42f0732 0x143c4f640038ce2 0x424f8b09024e 0x211c2b687b4824f) (w 0x3c004803283ff 0xe8c282891f0d76 0x12442a78453074e 0xc33880d7101e))) (q (q (w 0x14c10140338002 0x1aec0278009067a 0x141448f81b31582 0x8ae006809e80a7) (w 0x203c06b803300a5 0x1bc22986710922 0xce00180010a9e 0x1e6a029c0310f79)) (q (w 0x14e02985770062 0x130c31b83350079 0xf62f2852d01ea 0x3d618e831f1529) (w 0x9a641a8931106d 0x9ae31684830c9d 0x78c0f285e30bdd 0x1f5c01987d88507))))) (q (q (q (q (w 0x14142bd8880850f 0xb6626e8a5e856f 0x17aa126c4270499 0x136c27e42dd8212) (w 0x79412a42df882e 0x84c29d41e583c6 0x1bb42c342e7841e 0xc362b78ae885ff)) (q (w 0xcfa199c083114d 0x14ca19dc38b0796 0x11dc4fd433d9082 0xcc0b0883e867f) (w 0xc4c5bf436792fe 0x7fc2b0884d0627 0x41b387b503f6 0xcc41f842f0c4e))) (q (q (w 0x7fe19a838e83f7 0xd9e41981fb1049 0x112c2188433014d 0x42c1c4436b88a2) (w 0x154c4dc438788ea 0x1a6c1df83168713 0x281a1c7c32908a2 0x30c2f843978152)) (q (w 0x298408240c389de 0x7ac3e740d581aa 0x84c43a85168733 0x24d418585fb0c5a) (w 0x90436e83df16aa 0x15a42d184e912c2 0x23d445887fa8427 0x1cf43e1863309ba)))) (q (q (q (w 0xaf437d849b094e 0x67c194808f03ea 0x5643bb88f10b46 0x13f21dbc3990ad2) (w 0x1f0c26e810d08e6 0xf0e478849b094e 0x171c02a8a8b0e85 0x22f419186dd071a)) (q (w 0xd7412085a30ad2 0x23c426e810d08e6 0xe641db87bd0786 0x1f1c3df89170ad2) (w 0x129c0ae840c876f 0x296c08f43c586de 0x1bfc39283c511da 0x17cc1ef86cd0d9e))) (q (q (w 0x16ac3dc87c90dba 0xe642d185691612 0x38607088ec823f 0x47c119823b0786) (w 0x15a43e385a30f92 0x46a08fc399076e 0x25404c87350446 0x4fc01b85450a92)) (q (w 0x1cf41cb84ff028a 0x34446b82bd0936 0x28dc46c851507fa 0x1434383819f011e) (w 0x47c3de859111b6 0x168c2f281bf0f72 0x141c1cc88dd0002 0x1efc3e3856911e2)))))) (q (q (q (q (q (w 0x15a4456411b8eb2 0x1edc2538702823f 0x4fe1cc87bf076e 0x102c45e878f1279) (w 0x1ef41ae84770e06 0x168c2b4813f011e 0xe641db87b70f8e 0x46c08f87c10f7e)) (q (w 0x168c2b485f307f2 0xedc09c411b8732 0x1f0c25380e0823f 0xedc2d187c9023e) (w 0x46c11d82330732 0x23343e140e18f7e 0x1b7208dc3990cea 0x1efa08fc5a30382))) (q (q (w 0x18b431785d9065a 0xe243dc811b1232 0x47c2d18a41030e 0x1efa08dc39901c2) (w 0x47c4b085d91612 0x84c16082cf09d2 0x168c2b487b90f92 0xe6408d87b701c2)) (q (w 0x172c0d3853681c3 0x47e30682fe8237 0x2bda09fc3c70a49 0x2c220c3c35f010e) (w 0x70639183a10b62 0xd2a109c577138d 0x24bc45c42ff8466 0x292a086c473021a)))) (q (q (q (w 0x7d21c4c36309b6 0xa6c3db81bf112a 0x1bc41ed83568733 0x474054837b06fe) (w 0x47623282928153 0xe643cd856d11e1 0xe8628488f086af 0xede0f3867f117d)) (q (w 0x19a4263862b167d 0x129c22b84c50996 0xd043e187bf085e 0xe842ea8b7f0ce2) (w 0x189c1cc87c906de 0x1f1438987cf0f82 0x14c47843a186ae 0xe641ab87c50742))) (q (q (w 0x1edc27b894280a7 0x137433986170f86 0x19421abc9eb1386 0x1fc0ff8105051a) (w 0xadc3ac81730e7a 0x4343e185051492 0x1e6c07087c50af6 0x1ef41ae80090732)) (q (w 0x11dc3068854821b 0x14141ae811102fa 0x1f1419c810d0af6 0x7ac1ab87cd01c2) (w 0x4361cc879b0f7a 0x2c242f583fd0d99 0x1d6416388ea82fb 0xd5e49f8470858f))))) (q (q (q (q (w 0x19ea1d0c29d058d 0xe845a743c38c6a 0x19a42a185c48743 0x2a6c4ad86130c36) (w 0xe843e188f509ba 0x4342bb82c70222 0x4361cc879b00a6 0x245a163c4dd122d)) (q (w 0x19cc3db83c58ce2 0x139c0f5867a8797 0x1f0c47a81f483d7 0x43445b87fb03d6) (w 0x1edc1cc850900a6 0x14c3db82c70796 0x11c421d80a283d7 0xd742bd8a490ca2))) (q (q (w 0x23bc3fd86750902 0x14140f5829d0eb2 0xf2c3e680e10f8a 0x43445b83990f36) (w 0xc045a7405380a6 0x254408240a380a6 0x11d41c487fb09ae 0x5643ac87770222)) (q (w 0xcc3e084dd02be 0x14c18087b70f7e 0xcca029c0a30f86 0x280439a81f50222) (w 0x5643bb8473159e 0x23c416381670f86 0x28e02983c50d6a 0x1cc44a81dd0e79)))) (q (q (q (w 0x14c35a87cd01de 0x224c39e40738f7a 0x225425e81dd09fa 0x1834039873501aa) (w 0x11d41c38a2109ae 0x14c35a87cd0222 0x22243e281f50f7a 0x59c3e180a30f7a)) (q (w 0x1ddc47887c7058e 0xf1435a87cd02b2 0x68448b405380a6 0x3bc350405380a6) (w 0x82c106853a80e7 0x14e02987be8147 0x4e206ac09b0169 0x14e1d087c300a6))) (q (q (w 0x17d200ec01d1689 0xd042cb40e18b72 0xcf2082c8f90d36 0xcf44a7410d88e6) (w 0x6861f88b188273 0x27920f5c3b911bd 0x27720fac4d909be 0x17c2163c88d046a)) (q (w 0x1f7219ec379126e 0x27021ccc0530062 0x1b4c22843a181be 0xf161dd8a0a8773) (w 0x20f214ac29500a5 0xa743b843cb82c2 0x5843b843cb8796 0x454089809e879f))))))) (q (q (q (q (q (q (w 0xf2e33a83ca87a3 0xe3b180030ec9 0x2a121e9c0df0d09 0xf7e2d083d58646) (w 0xfc63be80330ef5 0x44c49784d70a65 0xcc40e43f588e6 0x440d44059056)) (q (w 0x10fe33983ca886b 0x81a22ac7f3104d 0x81642e8523040a 0x10a2103c2bf10c5) (w 0x17fc50b442987d6 0xf261e4842888b7 0x20ca214c45b04f9 0x4ea23cc7d91276))) (q (q (w 0x12dc006447b891e 0x25f4446447d897a 0x1bc4e081fa88ff 0x4a62d18128891b) (w 0xe442a586d70725 0x22ec221871c8933 0x4a62b385a30252 0x2822221c10f013d)) (q (w 0x110c3fd44a1882e 0x110c08587fa8887 0x12b644c89588887 0x1e92263c4c110c9) (w 0xc72265c7a30652 0x27f2272c47d048e 0x2d3407344f18d3a 0x22641c840e78936)))) (q (q (q (w 0x3418f436186c2 0x6b60d687b489e7 0x136021804d0931 0x8aa24cc1ad0f39) (w 0xff41cb422b8022 0x91c25b822a872f 0x4c1154247897a 0x1f5c03787d88457)) (q (w 0xdfc1cb812089eb 0x13ce00884f2872f 0x12e625c84c10455 0x194a20cc4190455) (w 0x14264e4827d088e 0x17b42f983b50bb1 0x142e191859c876b 0x14262d188910a11))) (q (q (w 0x28ca286c42f1511 0x874507450f8aa2 0xf9e1a283e68a23 0x145e14e81610ead) (w 0x19e228fc0330f49 0xd3c48045178a2e 0xd3e06f86030c02 0x2434058804707d1)) (q (w 0x1e9a294c1a10132 0x14a229dc7a50002 0x287c0c84529845a 0xcc3d3453d8a36) (w 0x159628b879c8a83 0xdb61d584e106d9 0x14a151c2a300a5 0xa1402942eb85d6))))) (q (q (q (q (w 0x3ce0798052850b 0x14a1d5c62100a5 0xa5c02945698c46 0xa6614c8052852f) (w 0x14a132c26500a5 0xb84029426784ce 0x66e0cd805285c3 0xa9a0cec19d00a5)) (q (w 0xbbc02942a784e2 0x165e13888e885df 0x14a2dcc8f300a5 0xbb402944ed89da) (w 0x17064ce805285db 0x70a2ebca2f00a5 0x9c405741c384e2 0xac61588052815f))) (q (q (w 0x602002c00500a5 0x9c4016418184e2 0x40e1388102805b 0xe12171c2e300a5) (w 0x3b4029438584e2 0xc6018805281db 0x63a029c2710279 0x240209ec32f1146)) (q (w 0xdb20c7c44d0c0a 0x90c0e7427188ea 0xd0c14041cf8ae6 0x1c54292432f81ca) (w 0x17c41be860b0346 0x73419181830b42 0x73c483840903ba 0x179412180691272)))) (q (q (q (w 0x1a60df857106de 0x152a0e7c3c30cd1 0x176c308861713be 0x7761b184e30ebe) (w 0x1da43b8889f1431 0xd0e2e385ee8487 0xa121e1c4110831 0x2da170c26705c2)) (q (w 0x85e27682170442 0x19a2204c5f70b3d 0x11bc2ed87430522 0x10661ae84690c26) (w 0x1d74334853f13f9 0x184c2378ab30522 0x14fe1ae84690876 0x1f922a5c0d10241))) (q (q (w 0x12ec29943cb8796 0x1bc0fd459f896a 0x1f74467898e83f7 0x13f41fc82128bbf) (w 0x9240cb89268427 0x2614101826f035e 0xc8c20f85050afa 0xde439f87790fba)) (q (w 0x15403382d711f2 0x19b409083f90fce 0x1e74056867109fa 0x1f5c06f84e70426) (w 0x11ac07c84690682 0x19c2b880ac80cf 0xcdc385406789ce 0x10644a7898507a2)))))) (q (q (q (q (q (w 0x1f541ae84730c6e 0x16e40a240ad89ba 0x16440ee86db169a 0x2bbc2a580950062) (w 0x57439f81570ef2 0xdbc3eb81bf00d6 0x6be1e880f9015a 0x2942d984fb1259)) (q (w 0x4540ab8779012a 0x57439f811300ea 0x1f9c27f85de80eb 0x1d42ed866d0a9a) (w 0x6bc3ce89130462 0x15c41b787d70a5a 0x1d61e887e5015a 0xc5c0738067052d))) (q (q (w 0x23e402d825907fa 0x1f5c3f087dd01ee 0x16e00b857109ba 0x55c03382470ef1) (w 0x2b426e805b0062 0xd8c1a083d10fca 0x1e7403a846508c2 0x37407b839880b7)) (q (w 0x1d41a0805b00d6 0x16e05687d701f2 0x10ec18f800b1309 0x1de45568651006e) (w 0x34406d8341072e 0x114c3e8812101ee 0x1ac2b887d70a5a 0x2a445d406783ba)))) (q (q (q (w 0x1f9c0b58067007e 0x1f7446785910cda 0x1f5c29684530fa2 0x1f94056857106de) (w 0x46401a81bf00b6 0x253418c4035837e 0x9b430c831d032e 0x252a01fc5050c1e)) (q (w 0xfc09a406787fa 0xc9c033403f9582 0x41407b84330862 0xda401f87dd05d2) (w 0x1f843e889f50682 0xa5c06f836f09ba 0x22ec5a4403f8fae 0x37c01f857d0fba))) (q (q (w 0xd43ce8913052e 0x1f5c056857100b6 0x1c3c26a40358fca 0x11ec0a2403f8d9e) (w 0x19e0c28b7280b7 0x18e2b780630319 0x1d607780eb0749 0x193c50b83bf0b61)) (q (w 0xae450140a9859a 0x2b625388e5059a 0x36e41886730fb1 0x1fba073c1610ec9) (w 0x6140c486030236 0x24a082c28104fa 0x13c02840938466 0x147453d85c0809f))))) (q (q (q (q (w 0x46e51a819280a3 0x1e74090c16f0ee9 0x4d627381310f52 0xa120abc03b0d15) (w 0x7cc2f6416f8336 0x636164823d04f6 0x1e720d5c0410355 0x84e28b81af82ce)) (q (w 0x1d5a118c42d0899 0x12641f6423d82ea 0x9263da87a50eea 0x16212cc1710e75) (w 0x11d416d836d05be 0x11d4401826f89ba 0x5b439d824905d3 0x5b626e879d0eea))) (q (q (w 0x185c16c83e908d1 0x210427e858f0dea 0x96216cc4dd08ea 0xc5e3ab879d1006) (w 0xc66446834b13c1 0x1d5a193c517156d 0x19c40b682d9156e 0x145c10987a90cda)) (q (w 0xbdc4f442d98a5a 0x7e40fe830b0a46 0x2e42ab8a51045a 0x1421cbc79d0166) (w 0x9c293852500a6 0x9e04688ff0056 0x11c18886171559 0x2601380090086)))) (q (q (q (w 0x171c0f2821908b9 0xd040d08535016e 0xf4455640278a5a 0x184430b84ff004e) (w 0x25428182030a4a 0x241cb8027805e 0x137427e84730b1e 0x1e740b8873b0232)) (q (w 0x19c4066862502da 0x162017c52d0cda 0x13ec211841706da 0x5c439d802f0087) (w 0x9a017c52d0f3a 0x163c0218625019a 0x9e338852d08e6 0x7e40fe8af30a49))) (q (q (w 0x9c05c8557028a 0x13f4239858f0012 0x19c40b684dd0086 0xbc15e81190a5a) (w 0x263ce82590cda 0x9bc013c1630e75 0x14b416c80090eae 0x84c3d485170f3a)) (q (w 0x161c3a684fc805f 0x10e26e847504e2 0x11d402183a3023d 0x137429681710eae) (w 0x28840b887568087 0x183426e804308e6 0x11e2398b2c8087 0x142c58b405189ba)))))))) (q (q (q (q (q (q (q (w 0x1d5a066c2cd01be 0x19c42c780cd05d2 0x15a4021873b00a2 0x14b43d284dd005e) (w 0x19b43da85170f3a 0x1ea42a082130f52 0x1d5a017c7a50426 0x3cc0a24043864e)) (q (w 0x59c3d4411f812a 0x19c40fcc79d03cb 0x101c34441fd8a2e 0x16426e88028407) (w 0x11d416f811109ae 0x1ecc10187a90433 0x14ec02187a50f46 0x159401381fd0922))) (q (q (w 0x41e0d78107004f 0x41c0d7c66d0f51 0x115a013c0270f6a 0x143457289470d2a) (w 0x1ea409a8175015a 0x7ec21780330c4e 0x41e3ce87a50f4e 0x137423983c30a7d)) (q (w 0xcd41fa41358c6e 0x13c4256838b0dc2 0x18dc239803d0786 0xf61ae857b0a0a) (w 0x104c014813f0855 0x27f41c886e907d6 0x1b5c256413f8672 0x24bc09f86e106c2)))) (q (q (q (w 0xd743c8857b0a0a 0x1d7c02c413f807a 0x11dc11e40cf819e 0xf43d4879d027e) (w 0x9c2bd8517020e 0x2732137c02f0f5a 0xa3c148861d0c3e 0x10e4270863b0ca2)) (q (w 0xadc1ae803d04de 0x9c2bd8517020e 0x9e01787ad0a0a 0x18ec3da861f0c39) (w 0xc428b887f1626 0x11c423b828f0eae 0x13143d2843908d2 0xdbc282852d08a6))) (q (q (w 0xf43d4835d056e 0x15ec28280ce805f 0xc2067c027005e 0x1ed425385170b2e) (w 0x4fc23b8757019e 0x9c01e87a9005e 0x2b4018402f8f4a 0x33e5488448807b)) (q (w 0x1e743d2803d0f69 0x60417641078a2e 0x101c2f585a114ee 0x17542ee87b30922) (w 0xbc3d185050b8e 0x29da09fc1070c3e 0x79c01885bf0302 0x19ac17981cf043e))))) (q (q (q (q (w 0x187c01384c50a2e 0x41c09f85050a8e 0x230402c410789ce 0x14142df85bd03ce) (w 0x6061fe85ea827f 0x2c2442c803f07ca 0x1244499813f0f6a 0x9c3cf87af0f66)) (q (w 0x1e9401787a308a6 0x14142a28363020e 0x41c3d486710b42 0x1d5c06f818e805f) (w 0x272c0188acf08ea 0x148429183230306 0x1e9401384c5005e 0x141457581070f52))) (q (q (w 0x4fe23a8a20805f 0x63e06f8b5f07a5 0x9c262813f0085 0x87e30681070f52) (w 0xb4291402f805e 0x11d422180ef00a6 0x131428b85d50086 0x41c3d48505004e)) (q (w 0x1dd4320821f005e 0x1ea415087a505ae 0x1ed2016c031020e 0x1e9416b883b035e) (w 0x145c10c82a6805f 0x14e28b81f90062 0x110c543895109e5 0x11d41c3813f0712)))) (q (q (q (w 0x1d5c08881770f52 0x1dd4029873b02e2 0x145c3ce8031005e 0xb42bc8027098a) (w 0xc942008378805b 0xe5437a8532805f 0x183429380290722 0x14e19c84390c2e)) (q (w 0xf0c39d81770f51 0xe1417141078dd2 0x254418b41718b7a 0x14cc0b8867b02da) (w 0x41c19c861706b2 0x10e430680530b0a 0x131401685170f3a 0x9643ab4171804e))) (q (q (w 0x5c41c6808300fe 0xce40298585020e 0x14e21c85170f3a 0x10ec0298a01063d) (w 0x10a029c027098a 0x9c26280531442 0x14e0ba87a88087 0x1d5c28b879d08e6)) (q (w 0x163a021c04308ee 0x16842b485210ce2 0x1e74327864b059a 0x1ea433687b50a2e) (w 0x20e021802d0426 0x19c43d9858f0ddd 0x13fc1ee82130f52 0xf841f286250a6a)))))) (q (q (q (q (q (w 0x157c01380c50646 0x10c3d1802d0f5a 0x41c3f58568820f 0x13fc1918083088e) (w 0x14d406286030bf6 0xb43d686250abe 0x10c3d185170f3a 0x84c3d4866d0f6a)) (q (w 0x9c1f083e50f4a 0x9645028008820f 0x9ac15e80d102da 0x163c24482b90ad2) (w 0x216401f848313da 0x114c08386710f66 0x1e74013879f0f5e 0x1ea433687b50a2e))) (q (q (w 0x1e9401687ad0426 0x25e2004c0430f46 0x243ab8677070e 0x13fc0ce86070182) (w 0xcac2d080830a4a 0x27b458482b90646 0x10c4241848b0912 0x5b442c8131007e)) (q (w 0x41c33887b30b1e 0x1ea433687b50c4a 0x1e7402187a30426 0x114c01687ad0a2e) (w 0x9c3d2879f0f5e 0x9c01982628013 0x263d280090f4e 0x126c3d282d10ee9)))) (q (q (q (w 0x1a8a013c5650012 0x1dd416b80270532 0xb615080278f4a 0xb34191819d0a49) (w 0x16a40f6831913da 0x98448385cb0b42 0x1e7c3d7873b0daa 0x2164004849b135a)) (q (w 0x444039403f8f4a 0x1ed43d6858f007e 0xe1c37083d9097e 0x12443d984db14c2) (w 0x12f425b80590ce2 0x147c3d384750012 0x1e9c1c487a3005a 0x12f425b80590a3e))) (q (q (w 0xdaa01fc009005a 0x1ebc06885d7006e 0x44c23840438f4a 0x13e400440838876) (w 0x18ac2f085ee8183 0xaf427682eb0c9e 0x2b3c370819d0b82 0x126c3ab85970ad2)) (q (w 0xc1c083c7a50012 0x5b41b289fe82db 0x1e9c26d80430182 0x12dc02c83d90066) (w 0x12fc3da8597097a 0x1d5c004849b005a 0x1e9418387a3007e 0x10c41928a34805b))))) (q (q (q (q (w 0x112c22880230326 0x1592011c0df07a6 0xb62b281e5005a 0x2c0a01fc2130f51) (w 0x242c219803b01ca 0x103c017845112e6 0xdaa017c407064a 0x23841424043908a)) (q (w 0x84c28f87a88183 0x91c2eb810682db 0x280400485850492 0x1ed423984dd0a2e) (w 0x1ea40b687a70cda 0x23b2083c02d0426 0x149423e85a10d46 0xce40ce81070e42))) (q (q (w 0x1ed45008acf0dc2 0x126c3d284dd0cda 0x5b43d384730012 0x41e10987a9005a) (w 0x2425e84b700b1 0x1dd20b8c2130f52 0x7962b2875702d2 0x12fc3da85170b2d)) (q (w 0x1ea4004849b0f4a 0x79408387570426 0x9e01387b4820f 0x42c370833914f1) (w 0x164085c41110d6 0x2425d84b50b3e 0x1ea408385af08e6 0xb40b687a70426)))) (q (q (q (w 0x14cc0854027804e 0x9c25e84b702e2 0x1e9c23981070b5e 0xb410987a902da) (w 0xe1c37040098012 0x29c423b81110666 0x106c2ca4027807e 0x270c27186170642)) (q (w 0x11dc4f58a1316ce 0x280a016c57f06ba 0x129c1668133042a 0x1e74013823c80b3) (w 0x19c43d441078a2e 0x163419d4107820e 0x12dc12385330832 0x11cc0838009097a))) (q (q (w 0x137423984fd09ba 0x1ed42a889f28217 0x1b5431b866d0f5a 0x42c1fc84230786) (w 0x41c3d980090f56 0xa12083c5170f3a 0x41c029410b81a2 0x9c3ab85170f3a)) (q (w 0x64400f869a804f 0x145428d8601069e 0x15141a080f680a7 0x145402984ff00c2) (w 0x7c219867680a7 0x6940ba83790076 0x101c4b98a3f11aa 0x2aac32d87a90936))))))) (q (q (w 0x4c43d282ef0756 0x1eac3d185670996 0x5dc03640618012 0x1b606c86810d22) (w 0x25d41f183090be1 0x159c2038379071e 0x41c06f806c820f 0x159c20383790076)) (w 0x20f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,1013427577392660504),(2,9335079442968889950260),(3,123155772080193),(4,15369306152),(5,1013422626637512837),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,657604719426961424),(14,468412297619251205),(17,144296340790617376876261329175949114408985),(18,5111761501465224958596606862622853),(19,968384432078823464),(22,1085494518219350169),(23,1260133678131243885693762707725487688963866677),(24,15504023604),(25,15100207189),(26,72544072586067930838990873),(28,138553565610048),(30,70126220964803586600640577),(31,15033761832),(33,8052379083746471807875246555832326),(35,8302034753247283585169),(37,127008761307271),(38,574474001738252496559116836999),(39,109414159106183),(40,1013430876867469457),(41,21742424056179064183075154994493244422321114251289),(44,4612140935321771057205),(45,6936813527567078408332),(47,876630),(48,42041906553467028430682242339985326120),(49,454903697760395269),(50,123705259687960),(51,4021858611570007154696),(52,1031386441974095889),(54,132043682751579320620799255567466877730820),(55,16979255381),(56,126458937524288),(57,7969700589106730508421),(58,923324245542609030),(61,122608365469839),(64,548888),(65,122060220711059),(71,3984965149814021595209),(72,563001636575420442),(73,4169432591649823121449),(79,131951194325124),(81,4353900032386247565359),(82,7674773355910401163398),(83,262470492295739760873408970758),(84,901258132033129809411611992108),(85,4295393304),(86,70126146709437536547643445),(87,702645110458195989),(94,85772108046360),(95,9335047910077265846336),(96,604171565252566992884712636468),(97,619027447788554420687454470192),(98,468426593351049284),(99,67102393305367561158582342),(100,123154966773825),(102,70126146709430938135601177),(103,71335183677927803335647314),(105,968387732090044559),(106,7674768869354344947854),(107,131956832010345),(109,117655261069376),(110,3136275284443231625238),(112,72846562326921515114274992),(115,117657945514070),(118,1080950232232017972),(120,83571205996568),(121,86321663090740),(122,7969961797884849471620),(123,454910296508121096),(126,131951596798017),(128,986394433817002141),(129,864759856120029237),(130,160632054682316357338941100557657071321094),(131,84566596391398021728695372393403682661696432104349700),(132,37480722248663321169739820),(133,9002857882567747993621),(134,68010268689594547875405981),(139,117657945956485),(141,17614299407963284412071133995791065092),(142,7933050320630641475750),(143,8117414155483543019572),(144,756690505815302184),(145,1130530513351966886),(147,4612190471619271630920),(148,37783101282028116576337973),(150,1080969473349263401),(153,563009333223759925),(154,8855477610603995537575),(155,563000534983155748),(156,557140121105163047491668779158),(158,454910295165534213),(159,1013431976379170969),(165,123152819290176),(169,2028451431934945550567630908325894),(171,15089756444153048276996),(181,328801260268757017),(183,73752924452052736723288116),(188,69823805015477732058120342),(189,15089819494550180372486),(190,529500134408599053125714860475375153651778),(191,495452590436827177),(192,4169459615997977288777),(195,534855084150575985353580265617),(198,34156213156219589218418733),(199,4612176957519572533273),(200,10773132750418941878276),(201,10773348923201055662084),(202,123706333331496),(205,125905692565556),(206,125905155432500),(207,4612194980716322824252),(208,126457260597391),(210,3837377681477190885412),(213,32039153918680209994088487),(214,9297915703653281800232),(215,139099495989288),(218,1040457422433755271),(224,67793163363561775000773786327532978220),(225,8264825944947502260245),(231,8855509135252101005502),(232,126455716831369),(236,906206264896267624863316426793),(238,127558852731087),(239,1436706559140151340),(243,12483674284),(245,68727664648261),(246,309519165997544756919495245870),(247,8412399899736201928725),(248,3689691127350883926025),(250,1013432526067826774),(251,123708480913480),(253,8322211925),(254,16174612520),(255,70126147069782688925884552),(256,1013428127752904905),(257,4612194978517903646793),(258,604184865318429917035959107732),(259,382841706414252057),(267,62871116241408038460784692),(274,1135039062928752745),(275,117657945423937),(276,105563585773593),(277,131956026753228),(280,116004181540884),(284,123151745286196),(289,72543961576791229438853144),(291,1080987620459790493),(293,106115355779217),(294,8892344049661161619596),(299,508966138500735024),(304,4169459613796873543697),(306,1466420),(307,12550823988),(308,69521647351997886754103337),(313,131948912312384),(321,9224453027224081776827),(322,9002857882567748780084),(323,123709420994624),(330,1581108),(331,1384500),(332,1253428),(336,123706333429800),(337,12953264180),(342,138551351017497),(343,138553565610009),(344,5608481308422950846488),(346,1044962122311327879),(347,1040457422434017446),(348,574473393843658247406673633301),(355,148380726276937133354443399985792811409452),(361,2150098844208105591414070947512326),(363,68725181423645),(365,8302034753246343667857),(366,20605326119329653072569700807524859948),(368,9002853371271070253108),(370,139100905914525),(371,4353900032386247680047),(373,103915459944500),(378,594261999349712000124239487000),(383,170159960956075394195327871815983623929897),(390,3726571094802407170056),(392,5111771407403501709985382984646788),(393,72846304058932653953048658),(394,262473514794756239832910438404),(396,20771337580030681127386425495774412844),(397,108311694327940),(398,109411205955716),(399,116008275722372),(407,46733271146501),(408,11953940561512800755716),(411,7969916788280344584325),(414,4685796217515883806402185171337264),(415,8523395679382079217814),(417,137453853048943),(420,941349636483694696),(421,2535563671855448907461402672087084),(423,454917993894682649),(425,277331515939669825596911108140),(426,8264848494286016135264),(427,619039843300095640392799936662),(429,8301958167859664371848),(435,16913186940),(437,32039928803546089866297350),(438,1035948325315731656),(441,139103254085696),(451,123709487784083),(452,1040455223410811033),(460,1040437073750261812),(461,563017030140862524),(463,722987208486467894123423760388),(464,4612122915425703338009),(466,112709740839044),(468,113809252466820),(470,120406322233476),(471,16979329088),(474,18777536198221792527885992874081648684),(475,1099002567986626732),(476,901254202544546668358113001492),(478,4353927054535982366771),(480,2662693),(481,1080987620258488521),(482,33853944789817235360546820),(484,8855513638850856026253),(485,16107044928),(487,131951596798049),(488,131955824976004),(489,414377898519330841),(490,1062977070776754213),(495,1044961014946766885),(499,33249260492063837212188686),(500,1035942826683719814),(503,1076479072627450006),(504,123709420699676),(505,846763051743076492),(507,16040190086),(511,123314603042287727034376258),(514,126458938441830),(516,554003234286264358),(524,8523395679932774998217),(532,4612172442925298786324),(538,123152282419287),(542,10201235521),(543,1581168),(545,72544072572557683256926340),(554,139103255052384),(557,563009331411722291),(561,8265145763751085457574),(572,623986464415239727803475075113),(573,66800088347235828980924556),(574,1013431426018943109),(575,20771337592412197324946041076980236332),(578,20273120537384713750988959751904575532),(579,132506655170726),(582,53332153114644),(583,121508518387858),(585,122608030015634),(586,3837251556495415623687),(592,68010121075103510949928984),(593,20771337599837721755763337266649415684),(594,9003096602489420095684),(601,139104327958592),(604,1139542661952815261),(609,1085494519158989007),(611,76472601794365677871710348),(613,900812291229392936),(615,53332488618063),(616,1026913084218613784),(617,1080956279747059736),(626,8302030241950000717958),(628,4169450606598088564777),(629,4949492320208892266954423460503590),(630,103915527053364),(632,70125999554385140944257157),(634,139102583783488),(635,1040449725517078681),(644,37783101295547712356712501),(646,563003285574426692),(647,563012082741321796),(648,8818480512172658114693),(651,12953387048),(652,684627416702812257),(658,1062977070777794724),(660,69520614221782105506062385),(661,1071984270166614182),(663,123710025072775),(664,131956832239721),(665,981902929958609095),(670,397470576043269976332657922074799371517956),(672,1013427575177519144),(677,81915294171144),(685,4353940564784773193801),(690,11274813480),(692,16443547700),(698,4169459609948582707241),(717,1135039063399170220),(718,70126147029208501911461908),(722,4169432590551519699012),(725,68726255427661),(726,4169401049959085973511),(729,1013429776952729733),(730,13429788191944442740780),(731,9335178535360133562461),(736,1098981674178478132),(737,16174252096),(738,968378385436033177),(743,127558852845743),(744,1648378493358686254),(745,1013428127148458119),(748,279808000370424893023302664236),(753,1080995317645164718),(759,137454927200428),(788,9335083938325132976273),(792,562979093835259945),(795,1040455223679312073),(803,563017579627978772),(808,120410953269398),(812,1013428127752855750),(827,15717068780756244143063044),(831,16845750444),(833,14647043593583743614985),(834,414377898519330836),(835,1751958533056086060),(837,1842008532686258180),(841,3800484189480675614761),(845,454910297112125460),(847,33551602663459632861003820),(850,1013432525396312088),(852,125357748715625),(853,3252517),(854,1035920283473354776),(856,3350821),(860,4612194980714175078420),(862,104466155356310),(863,102815881281686),(864,1783483730447679532),(865,32989308690452),(866,1819512527466643500),(867,1842030525603495980),(868,277330607695589446404865884176),(869,936857034120347781),(870,14352044320389790793794),(871,14499618272979467206722),(873,13429734148748914237484),(876,307041168638452088749129302044),(879,3350847),(882,604187283428337088971148689572),(889,14942340130748496445506),(891,14610298737421724516418),(892,1080990364607520792),(898,1080989267780247616),(901,12886081561),(902,8523413693780588830886),(904,900800198816596040),(907,80273342496852),(908,864771401797632064),(911,3984965150914137202761),(918,963850593599782998),(919,1035908187637710950),(920,684627416702812184),(921,1008886589873487968),(923,309519165997544756919897989124),(938,8301940153461960220805),(951,3726625148993387438100),(962,5704802357),(963,617050328923709508),(964,562985691710398512),(965,20771479616315401206964439781539463174),(968,1071983720276877513),(971,117660629925952),(976,37783470270965980770877486),(984,4353900032388126728239),(989,3837377668281373466665),(997,470462553483873065505227350052),(1009,35667149065323534828773383),(1015,2150098844208105591415719610859524),(1020,4899495977),(1021,8523395679932774531204),(1023,8301958157414907936913),(1025,8302034753247350726801),(1026,4612194985665198825513),(1027,14942340133497879494722),(1031,131956697792617),(1040,414377899861377029),(1053,436895897461628957),(1058,14647097636781151133702),(1063,50583239294995),(1064,53332488618047),(1068,563012081533165641),(1069,463924093772251215),(1071,62128246136905),(1072,563009333559468052),(1074,8117549263472565567628),(1075,51682885394454),(1078,13540387581146570522690),(1079,508967237945262128),(1080,977365238222078024),(1081,64987179143083960426365063),(1083,10268180520),(1086,4612140932571314167849),(1089,68309917077839401898541080),(1090,307042076661112988414421516332),(1091,4612194960923569856553),(1092,4612194981816908292169),(1094,262470492037476332793191841836),(1095,968384434159108228),(1099,8560262140434176327816),(1103,1080989265095893016),(1104,1564844),(1106,563012082607030332),(1108,6493961058811382923397),(1113,2150190453584585897409895756611588),(1117,37783101295547712356818964),(1121,3837377660034230853670),(1122,4169419053361002782758),(1123,54431530385428),(1125,436895898602479645),(1127,8412616123095850721344),(1128,4169432557562143907857),(1129,563017031214440493),(1137,4169401049959085973512),(1138,563000535318700052),(1139,4612100396326712680473),(1147,563000536661000252),(1149,999917328870744217),(1150,382843355278901268),(1158,7674638263315883761806),(1159,7121280961706701455496),(1160,563000534983155732),(1162,4868332964281059952613237246247048),(1165,563017031214342189),(1167,127008962560169),(1168,4949492321115697447272464794386473),(1169,13825794191),(1170,4169292949822187552793),(1172,1044962122512515238),(1176,463926291520200745),(1181,4612194980714980483113),(1184,126457259827241),(1186,436900847076106313),(1187,51682885672982),(1188,1071983720276738214),(1191,1013428677844189334),(1192,1013422626637553797),(1193,4612172464368527310884),(1194,131956697014313),(1195,2515281263158786803703400460992540),(1197,1013428677844287638),(1198,4612194960922965811241),(1200,563007134804615245),(1201,792725353370058887),(1207,1787965337627713540),(1208,1751958533525987372),(1209,4169432588350818648072),(1210,382843355748802580),(1214,68725181653069),(1216,53332421550148),(1220,7674750854955835465861),(1226,37783101295547713162223652),(1228,68725651243067),(1236,68725651152941),(1237,123314344747336099095494722),(1238,68725651284027),(1249,1085494518957662409),(1250,72846340826363998915141768),(1251,3837283095438648746009),(1254,76171551048213166906933438),(1256,1085495069048881318),(1257,1139544861311647922),(1261,54432000286740),(1262,2271899778577775274351287710793772),(1267,8892371097102147199126),(1268,130857119236286),(1269,1085494518689226953),(1280,999917878962102407),(1281,563003285440069692),(1282,8117490733720443977873),(1284,981897982155882520),(1287,936845489248256133),(1289,120411020517574),(1290,549702806031294986360667471910),(1301,53332488675408),(1308,1035925232349929606),(1311,454914145604149268),(1313,563017029335531597),(1314,68725986992195),(1317,1013431976379072665),(1320,131957436235919),(1321,105563384447028),(1332,72846562344937562689806512),(1334,69218973103238798703640712),(1339,1139544861982818492),(1343,4169459613797343305769),(1344,562985691106394148),(1347,120411020517526),(1357,123709488152729),(1358,3837377684775725768740),(1362,1085494519158989001),(1366,1013428127752831126),(1368,68726725025851),(1374,35667149065323534828748807),(1375,7896107245602079424593),(1376,130857387729065),(1379,1008926177124515936),(1383,122060287959187),(1388,7933005259342915731601),(1394,563003285440184340),(1408,70125630574459423940616337),(1412,68726725238869),(1417,4612122914324849532953),(1418,4612194981816908029993),(1419,382843355748802585),(1421,68723436593188),(1422,3726625148993857298457),(1425,2150098845719447346883892655210500),(1430,8302034753247350694033),(1431,508942496182009897),(1434,508942496182009901),(1435,508967238012370989),(1437,4501284810151336255514),(1444,123707944042560),(1445,68725584339004),(1446,8302030241949530955840),(1452,468400752277233669),(1461,508966138500735047),(1463,292763115857453076),(1471,132506655170758),(1472,35738154827823),(1474,14610330271413866733609),(1475,13429788191944442880044),(1476,119688268305299409180672066),(1477,97868078956694),(1482,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25cc08380e50279 0x18d4030866d0f52 0x1ebc2d085a30f6a 0x159c3d284cb0f3e) (w 0x243d580270f46 0x1b2030c5170f3a 0x101c4b983790076 0x4a41a787b5035e)) (q (w 0x7c28b879d0f3e 0x146c28a86010d36 0x159c3d284cb00c2 0x243d580270f46) (w 0x1a9c2e3817c8077 0x2164469853d00a6 0xa643ab80050f6a 0x17942c8879f0f5e))) (q (q (w 0x1c7c3d685170f3a 0x344047849b0bf6 0x1454300869b003e 0x1e9426580610a36) (w 0x1eac01387a30ace 0x1eca002c03b0012 0x251201dc0050cd6 0x64435386cd018a)) (q (w 0x11440d282cf003e 0x129c02c8a030b56 0x1aa44c0803b0f6a 0x1e7c3d785170f3a) (w 0x1e8c00487ab0996 0x3da00fc7a5004e 0x652013c37f07b6 0x1600f87a9000a)))) (q (q (q (w 0x150200fc64908a1 0x1601f87a5000a 0x6b4452403b8242 0x1400487ab0f6a) (w 0x1ea433681fd0f66 0x12bc15040098076 0x143ba87a50012 0x162b2803b0f52)) (q (w 0x12004c5770929 0x43b1403b854a 0x1be4018889e807f 0x186166850880a7) (w 0x164427f82890a8d 0x10341bb836f0a2a 0x1b3c1088701039a 0x95c4b081670d3e))) (q (q (w 0x9040b184e90b8e 0x18414b800505ea 0x1db40408ab11612 0x14b42f288a103d2) (w 0xc043ad87690b46 0x24343a9406d8ec6 0x1541be83f905ae 0x6d40e983f70682)) (q (w 0x15f4560891f032e 0x8b400288830366 0x58c39c8789110e 0x141429680010eca) (w 0xbdc03687630062 0x1b645083010eb6 0x14dc29a82350355 0xcb42ec88050bda))))) (q (q (q (q (w 0x143c55887631612 0x2043b485010b46 0x23e3ad86250eda 0x1d9c12380510ec1) (w 0x22341ff83d907fa 0x91411a87390d8e 0x2042ec85ed0bd6 0x12028c5e50eda)) (q (w 0x4cc27480c5852e 0x2c2402884ab0766 0x64c13d40f79562 0x1d842ad832b0c06) (w 0x8242c482bd05d6 0x65c04c86ab0a4a 0xb1c00287390d82 0x29fc1168245046a))) (q (q (w 0xc8c283876d0be2 0x2040f485d90b42 0x3b42e9858e820f 0x149414b828b0ece) (w 0x66c2768167050a 0x17943c482650ad2 0x23c01f87650eb6 0x22840f4806d0ed6)) (q (w 0x48617b8301060a 0xb044d684470d85 0x41c1ce83188253 0x8241758129057a) (w 0x1439c81970132 0x90412282350bd2 0x16842d38121045a 0x1db4040832301ee)))) (q (q (q (w 0xfc3b2875b0c4a 0x7a4036876b011e 0x14d207bc3011142 0x17ec20488450082) (w 0x26b432789110d82 0xef413d4107859a 0x394422819306a2 0xd1425141218d56)) (q (w 0x11c3b08379069a 0x126c197897501b2 0x1ce43b384dd020e 0x91411a85e702ce) (w 0x1db404082cd0f12 0x41e2d387630c4a 0x19242ec8431089d 0x145978a7f0582))) (q (q (w 0x13b4142829701a2 0x41c13285690336 0x169c3b181e90102 0x13b432480c0827b) (w 0xc2c13285690336 0x1d6c09e85e90f12 0x1dac047803f0eca 0xc1445081e900da)) (q (w 0x1d8c07b82f70602 0x66c085844e8183 0x17f415e82650ad2 0x12ac32586530266) (w 0x3045588b0900a2 0x1d943ad876301ee 0x1b43b5808f007e 0x2f418088a103d2)))))) (q (q (q (q (q (w 0x1d9a01fc3010eb6 0x1c343b18003015a 0x15c428281b30ec2 0x227c02986f909a6) (w 0x1d6c2f2803f0a9e 0x19c43b3403f8602 0x1dc4180875b02ce 0x22cc55e4053807e)) (q (w 0x97412f8189020a 0x9f414085f90c06 0x155438f406d8ac6 0xde400c8156811f) (w 0xcc3b1401986fe 0x1d4c16b8762817b 0x3de1ae86588183 0x1f62082c0d10b39))) (q (q (w 0xf1c1c6410b8546 0x99c15d413d879a 0x5b628681fa82af 0x20b8c5730869) (w 0x156400041778ae6 0x19cc0af87da82fb 0x225c56341918ece 0x202c0be8810832b)) (q (w 0x2f605e87648337 0x17041ad84a1042d 0x7240e6818300aa 0x18ec33887710482) (w 0x68c00285ef0c12 0x282420f80d48357 0x1ab40d584d909be 0x6f40f082230442)))) (q (q (q (w 0x14c13282931472 0x19a206ac7530562 0x442978141092e 0x105c20f82470bc6) (w 0x2644b180b304a6 0x420d5c049008a 0x9541ad80b7082e 0x79c0ab812b0ce2)) (q (w 0x6dc27681ab0cfe 0x14c14980450092 0x1d4c183826501aa 0x11408a80bc808b) (w 0x56407881630e72 0x16a024c1670ece 0x78c175809907e6 0x18ec26c85ee80b7))) (q (q (w 0x87420b841f1412 0x95206ac0b10166 0x2c405980d5084e 0x1cc408980bc81ab) (w 0xa06ac0d5012a 0x1d9c398808d0226 0x222437287688007 0x13b412687710b36)) (q (w 0x4ae3b08641050a 0x1da433888890ee1 0x1d843b1812b0ad2 0x2c03f80290056) (w 0x99406a8003012a 0xe02d87670ed6 0x18ec33f80a11411 0x2c26e85ef0053))))) (q (q (q (q (w 0x1a942f7402b822e 0x1cc406587ff0052 0x16c00183f70056 0xc1c02280490562) (w 0x1d4c0b380f10ece 0xa5c0b1873902b2 0xfdc28840038532 0x18ec1b6866909f6)) (q (w 0x47c023886509da 0xa604a80f309ba 0x2f2015c15f0005 0x1d4a022c29902be) (w 0x19a2024c15902be 0x11f424785db0c7a 0x2f604a811f0276 0x48c33883630455))) (q (q (w 0x13b42ee86690c76 0x14c02d828d017a 0x3c415887390016 0xac0af81630e62) (w 0x45408984dd09ce 0x114088804902b2 0x59c0af8766808b 0x11614c80450197)) (q (w 0x25408f830308f5 0x2f6076809f017a 0x35626e89eb0269 0x2ec03180090ced) (w 0x1dc405e82411176 0x13740d1876909a2 0xcc3b280d50ec2 0x6ec0dc84ed0ec6)))) (q (q (q (w 0xc413280530526 0x139c09880f1000a 0x58c39c8671052e 0x124015804502be) (w 0x59c06440458196 0x11614c804480c7 0x2ee3a480330e8d 0x131a05ec7f90fd1)) (q (w 0x162c00240d5874e 0x45e21083c281e3 0x294a08fc4dd03e9 0x16640814123853a) (w 0x4ae1d081fa8207 0x1062098c4bd1005 0x164c1a9413589c6 0x24e2ae809282af))) (q (q (w 0x2772093c12703f5 0x11dc0c341ab8b26 0x6b61668428830f 0x9a063c5f7018d) (w 0x93c00240278ad6 0x6d62be8004835f 0x120f2c5890009 0x160c00241f58b02)) (q (w 0x7f614d800483f3 0x12044c0890009 0x1f4002408b8116 0x84614f800480fb) (w 0x120d9c1b30009 0x6640024197832e 0x21604280048333 0x120d8c1b10009))))))) (q (q (q (q (q (q (w 0x6fc0de400583a6 0x74e0df8254837b 0x163a109c1bf0b21 0x6fc2c64215837e) (w 0x2360df808c8433 0xc740b38aad0e65 0x45c1c541bf863e 0x2dfc397411788e6)) (q (w 0x1c6210ec31d013e 0x27c22f81bf0ce6 0xc7407a811108e2 0x19c404f40f5863e) (w 0x3d40dfc5190e66 0x11dc045839081eb 0x3c404489c4843f 0x2240b980148113))) (q (q (w 0x45c563821f0e62 0x27c18d871101e2 0xea41d683a5063a 0x22622d8a80802b) (w 0x27e14e81670e31 0x1ccc01980f50e59 0x28fa04fc717013e 0x129c0d28a0304f2)) (q (w 0x7c58e40f18652 0x7e06f8329011e 0x16d2047c09f037d 0xf8c2f88b6b0476) (w 0x45e15e8208813f 0x2e20b9c3070559 0x25e04b81af00fa 0x273433485431495)))) (q (q (q (w 0x11042228684834b 0x4ca0d7c18b1262 0xce401241bf894e 0x201c36240258332) (w 0x6062e481808413 0xeba10fc2c91669 0x2b64031423d8196 0x5e423742458222)) (q (w 0x13dc1ae861b0c2e 0x9143ed41798222 0x284c0ca4245853a 0x22c41b835d026a) (w 0x6562a785730ab2 0x864120833509d5 0x6c414e81bb0fb6 0x183441e81950346))) (q (q (w 0x225c09e846d0c2e 0x2a1c23784e30022 0x4f61af8079021e 0x1ec10c841d14d9) (w 0x225c271846302f2 0x11bc271801108da 0x1e4439835f150e 0x15b44614079821e)) (q (w 0x8441178b8080f7 0x20fc3ed8045059a 0x20f2087c45308aa 0x43c0b8c67302e2) (w 0x1b0a087c10f0076 0x5c401d4195858a 0x6c6243883482e3 0x9260c282770909))))) (q (q (q (q (w 0x6e40f4867f0bdd 0x190c1248b1b02ae 0x6141044249906e 0x131412480891562) (w 0x23dc1a084ab08ae 0xae42ea848716fe 0x15b42b08835106e 0x206c000842f0a9e)) (q (w 0x43c41c87f5059a 0x1f6c31382110bca 0x114c22a883f02e2 0x20d401888368493) (w 0x844126c56d0ac2 0x926124824f886a 0x6540c583bf02ad 0xa045b781ad1222))) (q (q (w 0x844124824f059a 0x5c43ed810f0bca 0x43e2298455107e 0x1e24104814d10cd) (w 0x16a42d38b1b1502 0x43c33d42098112 0x43e0b8845308aa 0x1f6a0b8c1250165)) (q (w 0x233c22842498ce6 0x2a1c1c08650849f 0x9660b0875a84ab 0x23a12fc6750fad) (w 0x360098011001a 0x2c2008c0c10ee5 0x21bc11680b70792 0x1de2009c5c714a2)))) (q (q (q (w 0x126c254865b05ca 0x16fc0cb8522811f 0x5843b540b18c3e 0x65e0b382588183) (w 0x8440cb80cb0fb5 0x1aac301839e832f 0x2234360855b0242 0x43c41341218bb2)) (q (w 0x3642238018821f 0x29c00d89728033 0x17241f3401b8d16 0x127400d89aa84c7) (w 0x99e1fd84ce8037 0xf4c43083df08a1 0x20fa135c4a701be 0x19b41b3426f8cd6))) (q (q (w 0x25e27d809684e3 0x5ce33681730ee5 0x48213bc1970422 0x9f42d486030f62) (w 0xb345a58195035a 0x6041a684a28513 0x246c2d480c70ca6 0xb3417c8120818f)) (q (w 0x180c1a6878a851b 0x76c3d882e700a2 0xa2406c80c7051a 0x21641668b4b0f0a) (w 0x4a42f4810680a3 0x87c11a81211562 0x216401f80510f12 0x2d2c19787850ee2)))))) (q (q (q (q (q (w 0x2a201fc625059a 0x1ac436687230ab6 0x7cc30181930d4e 0x191c13e82810956) (w 0xfc06f88e7035a 0xb345a5832f0f0a 0x7c121403f8c4a 0xb3401f85070652)) (q (w 0x8d42e685f0803f 0x1a9c366868707fa 0x6b414081f30326 0x67c42c80df040e) (w 0x2d2c3c2884b0ed6 0x8d43c4403f859a 0x21640f982890242 0x6540d688bb0502))) (q (q (w 0xb5c3c280af0f02 0x7a028c2cd1696 0xcbc312805109ba 0x8d4090401f859a) (w 0x81c1448789043e 0x1d94444885901be 0xfc312801f1062 0x40c166832f1696)) (q (w 0x1e140cb803304ee 0x46a00fc0d70422 0x17fc301891b0ab6 0xcbc5a5827d0502) (w 0xbf201fc8590f0a 0x19244ed405183be 0x2a6312855b0302 0x28c1b888c70a6d)))) (q (q (q (w 0x17641da85eb0416 0x8c24f86490696 0x65401f82d50152 0x19b43f3888910b2) (w 0x1f943ad862501be 0x1e1400f87e10fbe 0x7e06b81970422 0x54c2ec83510a69)) (q (w 0x12ac0f987370c06 0x2c5c0d6827d0502 0x1d8406f820711ce 0x1843f4832f0422) (w 0x35c1668b4b102a 0x1f540fb88110c4a 0xdaa00fc197003e 0x7c06240238152))) (q (q (w 0x1f5c108843c803f 0x65c338801f007f 0xce4082401f83fa 0x540f28085004a) (w 0x1845008acf0ed2 0x961b787710ee6 0x144c19883c10325 0xa044ba84ab03e6)) (q (w 0xb3447381ad065e 0x57c012408581be 0x19c4336847309ba 0xce42ce8224804b) (w 0x280456780150cda 0x153c23984dd06de 0x7c37c80df0a62 0x65c10880250ce2))))) (q (q (q (q (w 0x10b41004015803e 0x9624d8b4d0896 0x13742398b2d0e15 0x1f9c16b8779004a) (w 0x8443ad80df0cda 0x560cb801f002a 0x2be0ca81570359 0x209a00ac015007d)) (q (w 0x2143b340c782ce 0x21622a810f107e 0x7c06bc36f02ce 0x8441134105802a) (w 0x540828033020f 0xc544be8a2a820b 0x5b4246885b0042 0x10bc3f0836f024e))) (q (q (w 0x15642a98367094e 0x1e5c27a87d90fb6 0x7c08287df050e 0x59c40d4015802a) (w 0x5600a803e803f 0xed2010c32d0b49 0x17ca01fc49f0c92 0x416584825708fe)) (q (w 0x1dca00ac0150189 0x59439c411b82c2 0x19fc050822a8243 0x9e443041278c76) (w 0x1da428485a3132a 0x5f441341538ee6 0x7f400a416d906e 0x5f60b08762802b)))) (q (q (q (w 0x38c41d84a9049d 0x1f7407887e68303 0xda41fb41938faa 0x67e49185470a92) (w 0x1d9a0d6c02f1109 0x15c43cb410f821e 0x1d9a0edc7d50fca 0x1d6a0efc1670422)) (q (w 0x77e0ef81e590ee 0x22841db861b0239 0x173c282861f0162 0x2c60d981b51252) (w 0x2c40ba80cd107d 0x9a08ec015036a 0x12c44ab87090d06 0x8422884330862))) (q (q (w 0xd3c03083290d36 0x5d4406883d106a 0x47440781690f0a 0x8606f845300be) (w 0x77c01081610fb5 0x9e0b3810e8043 0x2034413885f1079 0x840ed802702c2)) (q (w 0x11ac04b821c8043 0x183c30d826d076e 0x13740d9852d0526 0x14140da82b50b9e) (w 0x13f41a48004804f 0xf44230819900fa 0x13941308739004e 0xb5c02985710ea6)))))))) (q (q (q (q (q (q (q (w 0x13743b987610ee2 0x77449480b10422 0x6d42a385c7056a 0x540af85050366) (w 0x84403240058042 0x14241088768804f 0x8443b88027059a 0x84002815f101e)) (q (w 0x9e01a875a800b 0x540108211000a 0x19b40668366800b 0x540da82110eca) (w 0x18413840358066 0x20c42b880351052 0xcc00282871016 0x225c11540058042))) (q (q (w 0x22c23b8a13026a 0x32c010c35d03f2 0xd412c87da806b 0x8600a80050042) (w 0xd601080d70009 0x1c143f3826b03c9 0xd43ed879709ea 0x5400281f90042)) (q (w 0x10ec026831e8043 0xd7407b894f09e2 0x41c01ac4730c6e 0xcc00a800503f2) (w 0x8401a82870042 0x1600a800503f2 0x1dca010c1b3090d 0xa4a01ac2110cd6)))) (q (q (q (w 0x151c29589e908ce 0x6cc108805313a2 0x140fa85d5006a 0x8400a4035802a) (w 0x4640b081908043 0xd9a01ac005006a 0x7d4056404d8cd6 0x7bc2b5800080c3)) (q (w 0x18410887650ec2 0x5458984a711ca 0x15ac41a4065809a 0x203441380010042) (w 0x8601a800500ca 0x2394108805903dd 0x13404284a700c2 0x1400a802106de))) (q (q (w 0x4ac3ad4015806a 0x543ed87d90422 0x7f40028671006a 0xca419e4005818a) (w 0xec0cb4015880e 0x84002817c8043 0x97a010c0051036 0x8443b1802102be)) (q (w 0x180c0bf4005800a 0x424033818d06ea 0x171c53f85ed0806 0xbdc17c82fb0cd2) (w 0x8612086350c82 0x126c225800902f5 0x196c21881a70e46 0x168444281090b6a))))) (q (q (q (q (w 0x29fc2f6840307fa 0x87c34982410c82 0xd659782bf057a 0x10a01dc1a90011) (w 0x17bc36085bf0b6e 0xafc2e385cb0b92 0x2cbc10f8035057a 0x187c34986350042)) (q (w 0x8600282410076 0xd65ca884500d9 0xc2c01a81850f95 0x18d4331865b057a) (w 0x13043bf40618482 0x8ac2de806102b2 0xec01084e309c2 0x90434988350c3e))) (q (q (w 0x20dc41e880d0222 0x2f4037805f02ce 0x8606580051282 0x9141aa813d00f1) (w 0x32c003c477000e 0x31c002802102ce 0xec01a402180de 0x32c4438007101a)) (q (w 0x9040b6895d059a 0x20e441b883d107e 0x1401081670fea 0x8600c827c800f) (w 0x2e1c12e82ab0e46 0x2cdc049885100a2 0x171c20386930bd6 0x190433786690faa)))) (q (q (q (w 0x17c2b987850c6a 0x8201ac2f700de 0x1444d5825d0556 0x544049885104c6) (w 0x15cc3c287d5080e 0xbf436f89aa8043 0x75c0ea885104c6 0x1f54010840702a2)) (q (w 0x1e1401a84c50cde 0x17aa010c06f00be 0x18d42d085bf0686 0x4c2238786806b) (w 0x78415e85ef04fa 0x18d424d808f14ee 0x33a030c7d5080e 0x9ec15981830bfa))) (q (q (w 0xf54228406584ba 0x4941f7406784fe 0x4e08886690026 0x2b3c0d083e902e1) (w 0x4ec247800f0106 0x34400988a10132 0xaf432d84b900ce 0x184277814900ca)) (q (w 0x85431a82a904ba 0x1cfc20380350c3e 0x15cc34987dd00d2 0x3e00387d5000a) (w 0xb4a009c34d0b59 0x3c3bc80e30586 0x4c20380930f0a 0x3e00280070faa)))))) (q (q (q (q (q (w 0x2114036815b0db1 0x24c009800f0d82 0x1e1432087d5080e 0x1c010806f00be) (w 0xd0c59b400f800a 0x1f54007840703d2 0x1c2b986350cde 0x27c1bc400f800a)) (q (w 0x64223801b0e46 0x974036827b01b2 0x6e009840703ae 0x26aa010c5d905b9) (w 0x2cdc14085c90032 0xaf400d8021030a 0x127430f85bd14ee 0x2fc04984ef0fba))) (q (q (w 0x1f543bc84070d26 0x56c00683b10cde 0x3c26284e309c2 0x15cc3c28641000e) (w 0x3e037805f000a 0x3c00cc66f04b1 0x88c5c5400f800e 0x50c17882e50bde)) (q (w 0x4bc05f8075013a 0xd6446582830ef2 0x186c216831f0a66 0x23ec2378acf1402) (w 0x44423b8a870c6a 0x107410c83928037 0x1cfc04381870c52 0x56c0b2800d0ef2)))) (q (q (q (w 0x444543801b09c6 0x19bc002825908ee 0x1f7a007c007001e 0x3e003800f0cde) (w 0x3c00dc66f0fb1 0x1c259800700de 0x132402186f6801f 0x80c42c801304ce)) (q (w 0x2b92009c4a70f0a 0x2b6423680d1085a 0x4c3ea8477030e 0x96408881650e7e) (w 0x1f643f382d70ef2 0x17c00780070fbe 0x1dca010c00502ee 0x17c0098161053a))) (q (q (w 0x1d82009c00502ee 0x3c0098161053a 0xa7401040138042 0x19441c180b680c3) (w 0x22a2032ca8704aa 0x294403283d100fe 0x18ec14186690496 0xc3c05c40658602)) (q (w 0x20c1c18ace80cf 0x1be03f807701ea 0x3404d841d00cd 0xc3c05b406580ca) (w 0x19e20a830101a6 0x94452881270bdd 0xf4404a89890166 0x1941d1841500ce))))) (q (q (q (q (w 0x1af4125406580de 0x19e05980b91246 0xa4c49181d10169 0x1fc03b80f504da) (w 0xcda033c30100ce 0x19c1e8846708be 0x341fc809b00cf 0x131427184e109de)) (q (w 0x594008873900ca 0x18408d84a702c2 0x3e010800f0026 0x5dc0b0829d0ec9) (w 0x3e010800f000a 0x84007829d0181 0x4606c884e801f 0xf2a009c29d079d))) (q (q (w 0x1f6a007c00f000e 0x1c0078021853a 0x2a417f803e80c3 0x1584323891b00da) (w 0x8c488403f832a 0x158406e80ff007e 0x26c20e80668047 0x19427184e1001a)) (q (w 0x8c406815d0e96 0x1d9c3ed88390fea 0x20fc16b877f0386 0x20f40b6806106e6) (w 0x3c0028007106e 0x3e0988310800f 0x211c034875100e6 0x205c0ac86930f06)))) (q (q (q (w 0x5643c1403f842a 0x223c299806192a2 0x19d43f38475007e 0x44430686170872) (w 0xe1c26e8a9b027e 0xfe00380050cda 0x19a414982230379 0x3c39f404f809e)) (q (w 0x1f54102806901de 0x1de43ee810d042a 0xc0c4508887025e 0x185c21c804f05ee) (w 0x444309860d0c36 0xe1c26e8a9b027e 0xb5c003866d08ea 0x19d4002803f162a))) (q (q (w 0x5cc5a4400f800e 0x1d8201fc00f000e 0x29fc12383fd008e 0x169c0f685d907b2) (w 0x57c02481050e72 0x9040b182f905f6 0xb344ae88871696 0x94596406589ba)) (q (w 0x8c39f87d508e6 0xb5c3bc878502ba 0xfc032875b01be 0x1e14002856109ba) (w 0x3c003803300be 0x3c33a8006801f 0xc2c294874e801f 0x22841668163021a))))))) (q (q (q (q (q (q (w 0x13c3c087e505ee 0x186c21c82d70cea 0x4fc08888570c26 0x8e26e866d1536) (w 0x139c012c0fd04e5 0x1c002800f0046 0x221c336884c801f 0x19d402787df05ee)) (q (w 0x4fc08886130c36 0x8e42584dd1536 0x1c011815f0ed5 0x1c038800f000a) (w 0xff4405400f801e 0x17241238a7f05b6 0x2ec08281ed07b2 0x1fc40b182fb05f2))) (q (q (w 0x1f641208561105a 0x2d2c01988310cea 0x66a011c005080a 0x16841fe83d7066a) (w 0x7b453f841f0136 0xbe42ec80bb020a 0x91c1d8816305f6 0x2d2c01184df023e)) (q (w 0x2574443882907e2 0xd9c23c82d7059a 0x158441687f10cda 0x19d43ec8241080a) (w 0x3c00380331062 0x19d43ec8227000a 0x1e00780070066 0x91c09983d903d9)))) (q (q (q (w 0x58c05d82db0936 0x3e44382fb05f2 0x7b43d082c51675 0x238c02081cd0466) (w 0x1ca402181d900ba 0x13240a486f30dee 0x21643c2826710a2 0x8e2b984070406)) (q (w 0x183430783570525 0xb9401fc5a114ee 0x176c2ee85ed0972 0xbdc3bf81cf0b8e) (w 0x18d42b98b2f02b2 0x10600282410cde 0x73c2e3803f0bd9 0x194201fc66f0c6a))) (q (q (w 0xd54075812f06d2 0x228404c81450282 0xfe088803f0606 0x123c02583550275) (w 0x20c18180990a0a 0xd8c0e785ef0426 0xfc25c85db03ba 0xaf4165877f00c6)) (q (w 0x15cc00381670082 0x90433786350222 0x233c3dd403f800a 0x13240d640418fba) (w 0x187c04784ef04ce 0x168420387850a0e 0x68c27f80148087 0x1f740c588c5153a))))) (q (q (q (q (w 0x17bc18281e90086 0x15d42f985c7039e 0x1f6c20386350a5a 0x10c2f540158cde) (w 0x18d429685c70bba 0xbc436404b880e 0x13bc13385d10992 0xc14021808f0bd6)) (q (w 0x187c01a804b039e 0x101c31a87850a5a 0x2452017c66f0fb6 0x1de427f8055033e) (w 0x62c54e81dd06fe 0x1f7410988cf0302 0x8cc096823b005e 0x15cc0038015045a))) (q (q (w 0x101c229805f000a 0xfc33787d50fb6 0x560038111067e 0x9b413e80d101a9) (w 0xd540a2402f84b6 0xa4c0dc81bb05ca 0x1dfc04d84b9005e 0x2cbc0ac806305ee)) (q (w 0x6ec4a48834806b 0x3441aa876f06d2 0xfc50280c8807f 0x5e40dd8354807f) (w 0xfc4068871048a 0xb2c3bf84b90cbe 0x1c0b38035057a 0x1384006811108a6)))) (q (q (q (w 0xd6002801509c6 0x198c04781b908c5 0x187c2de84ef13a6 0x1f5402084070a0a) (w 0x1d201fc4c50c6a 0x11dc56c81790376 0x1cfc04d802f007e 0x138400681110cde)) (q (w 0x19bc3bc402f89c6 0x124c0f186be807f 0x3ac03a81410376 0xaf439f8a050136) (w 0xfc25c802f0cde 0x15cc003816502b6 0x13840068111000a 0x5401a83af09c6))) (q (q (w 0x59c14e87e6802b 0x19ea00ac015107e 0x8a017c641060e 0x1f543ed8023894e) (w 0x14b419f802f053a 0x21143f7402f8222 0x1741a3837c806b 0x2b64406803f87fa)) (q (w 0x223401a803706aa 0x1dfc17d82f9172a 0xcbc5a5806302ce 0x1e14166895d110e) (w 0xb5c229805f0ae6 0x5e40dd80a48083 0x1cfc04d8477010e 0xa74021c7790faa)))))) (q (q (q (q (q (w 0x80c27783f90816 0xec40208021094e 0x131427184e1001a 0x44400a82d7005e) (w 0x14229800700be 0xb14317839a802b 0x59c00c811a8043 0x4044874019802a)) (q (w 0x7fc07a822b012a 0x197c017c06f0106 0x176c2ee81bb1246 0xd743c882b70af6) (w 0x9643a9876102a6 0x59c0b080230242 0x17c2b980070a5a 0x1416b864108a6))) (q (q (w 0x8f400cc0150032 0xff45c44023802a 0x10b44b789c70896 0x11bc23580170682) (w 0x203406e80f90ff6 0x70c3b387850902 0xbc468874a802f 0x17740d181bb1246)) (q (w 0x1e4415b857b0bb6 0x5e3b3801706ba 0x271c0b583fd014d 0x25bc5c2402f8ae6) (w 0x11340d1832b124a 0xd04236842d08c6 0x3fc0a38091005e 0x203406e80f901f6)))) (q (q (q (w 0x6543b387850902 0x1e42020c4c50386 0x5c27180410cbe 0x1c06587db0602) (w 0x1dfc2b9845300be 0x20fc35c883505ae 0x1400a81c30046 0x59c41e40158032)) (q (w 0xa743f24017802a 0x20f41e78015002e 0x1840064015802a 0x44414e8a870fce) (w 0x171200bc4750712 0x184c30d8019834a 0x137444382f7027e 0x1de2011c005002e))) (q (q (w 0x2a1c00682d712a2 0x11d401183890222 0x11d42218675002e 0x5426e80070cda) (w 0x8e3368014802f 0x5401182af0ee5 0xfc3b04023802e 0x7b41ec8247008e)) (q (w 0x12439c8105006a 0xbec17c8b9502be 0x1e240b187851696 0x9042b9895d065e) (w 0x13741838103059a 0x8c00b8005002a 0x9e33a80268047 0x8c00b8015000e))))) (q (q (q (q (w 0x254416b8780802f 0xe240888a87001a 0x137423a844310ae 0x1c00a80170cda) (w 0x542738017004a 0x209c0b3801a802b 0x5e0028177002a 0x18ac061857b157d)) (q (w 0x20a432782f7015a 0x90449d82cd110e 0xa743ec401b894e 0x5dc2b988270036) (w 0x1c00b8367000a 0x5dc41380e7002a 0x292003c015000a 0x3c043811f0136))) (q (q (w 0xdc01f880b0846 0x4140f6803507b2 0xbec17c8b950176 0xfc43c481631696) (w 0x15cc16b832f12ba 0xb34120882d0fe2 0x19d43ec866d06ce 0x540028177000e)) (q (w 0x1c33a87d9044e 0x1e00a800502ee 0x153c4aa80ad0795 0xcc00081fb107a) (w 0x1400a80071062 0x48c007c045000f 0xa5412c4015800e 0x5e0038167002a)))) (q (q (q (w 0x5c00380450471 0x6e10d81d2802f 0xd1455680a70461 0x3ec048802f0682) (w 0x152c01b8147029e 0x8e03580d101da 0x962b482eb02dd 0x6dc1108a0f0119)) (q (w 0xb8414281e7042e 0x24940e5822d0306 0x945c581a309f6 0x15a4034873f0046) (w 0x2224132806b0fba 0x17c3ad87df0faa 0x11401c857308a6 0x19b4002801508e6))) (q (q (w 0x5c33a8007002e 0xc8c24d88f6805f 0xa142928029057a 0x16c2b4859b0516) (w 0x1f74079800b033a 0x44c1e881150e7e 0x1f540ae888904ca 0xe410a875b0fbe)) (q (w 0x1400a8473008a 0xbc00380170cda 0x2282014c0170cea 0x13c01188cf004a) (w 0x1d6c3ef87d502d6 0x5c26e8007000a 0xd0400a845300be 0x11bc309861b0cea))))))))) (q (q (q (q (q (q (q (w 0xe401484dd12b6 0x1c00b866d008a 0x79c05086ca8047 0x166c00682e10a4a) (w 0x6742d9805b0ad2 0x1cfc3ee80f30016 0x1f540ae888907a2 0x19d410a875b0fbe)) (q (w 0xdb402280390046 0x19b400a8005000e 0x4e2005c029002e 0x2ca011c4dd150e) (w 0x1fc04a87550036 0x57439f842300b6 0x1d6c50083d101da 0x2c33a8023008a))) (q (q (w 0x137400280070052 0x9a005c015002e 0x5c0058015008a 0x57c114400b800e) (w 0x6c022875a8037 0x5c33a8015000e 0x184c027400b8016 0x5626e895b129e)) (q (w 0x4c005800f0fc9 0x9ca009c00b107a 0x4c273800b001e 0x209c08580e68017) (w 0x2c003804502ee 0x1143ec400f800a 0x1c00281770cea 0x2082007c00b001e)))) (q (q (q (w 0xc4425401396b2 0x20c4000856112aa 0x14003800b001e 0x5f2005c01f000f) (w 0x1f5c003881b053a 0x52005c0070016 0x209444382f70032 0x1f5c309861b0cda)) (q (w 0xa64088829d027e 0x10f426e882308ea 0x97c00380050016 0x2a007c00b000e) (w 0x5600388250cda 0x9f421b818901d1 0x219c22c82090d32 0x5340aa82fb12e2))) (q (q (w 0x189c443895d059a 0x3c40c87ed103e 0x1400a80071046 0x1c005825f02b2) (w 0x19d4005400f82be 0x3e003800f0fae 0x208c007824104bd 0x1140058007000a)) (q (w 0x1e005800704be 0x624072801d11f9 0x1c0b3826e8017 0x562e18006801f) (w 0x2b644064017801e 0x6601b803b06aa 0x6e17d80351729 0x72412d81a30b89))))) (q (q (q (q (w 0x6c200ec1850c62 0x174004830d0346 0xd5441b8ad9101a 0x7400d80370032) (w 0x32c031877f0222 0x1c197878502ce 0xb3400282d705ee 0x66229805f002e)) (q (w 0x6e4068aa51069 0x15842bb856d106e 0x140b380070032 0x640af810e8033) (w 0x1f7a00cc04502ce 0x99c0d5401d8ce6 0x4dc1dd8185078a 0xcbc5018b4b0ca6))) (q (q (w 0x240534023894e 0x11441e2843104ce 0x62413c886115ca 0xb14028820f0392) (w 0x584040802305aa 0x142012c4a70022 0x21f458d820f05aa 0x129c012818b1186)) (q (w 0x1f7455287d4804b 0xa600e80278ce6 0x942b085770ada 0x17c00385e5000a) (w 0x19cc003402588a6 0xce0b080aa805f 0x9600b8019004a 0x36c266814d128d)))) (q (q (q (w 0x6400385e5004a 0x6600380190492 0x194a012c3bb02ad 0xde2538a030da6) (w 0xe625383b910c1 0x129c43083c508a1 0x193425581568077 0x19c4003403f8c9e)) (q (w 0x11200cc0190083 0xc2c0078047859a 0x7c429c40498032 0x11442fe860103d6) (w 0x73450a82790896 0x84459807b0392 0x189425380110016 0x402f80050066))) (q (q (w 0x1684490404b8fa2 0x64c3258579090e 0x129c3208007000a 0x182431589c30066) (w 0x1f7c2ea89cd13d2 0x190400387db0096 0x1c3398049002a 0x11441bb803a8097)) (q (w 0x7240e6802304f2 0x2c01088b300f6 0x2201dc4a70022 0x704243868b0346) (w 0x3c400982670326 0xec3ef804306de 0x44277816507f2 0xcc16b81610eb6)))))) (q (q (q (q (q (w 0x143ed87d1094e 0x402f80070bca 0x131402480150c82 0x1384271800d0762) (w 0x4e00386730096 0x45a01dc0470615 0x1f7401181830b76 0x1ec0e4809904a6)) (q (w 0x840b288b30e7e 0x1c2f287df0016 0x1de42538011148a 0xdaa005c00505ae) (w 0x68c0e4800904f2 0x3c413384870046 0x2c4f387d50326 0x22840b080530222))) (q (q (w 0x402f80070bca 0x1452284a70c82 0x2e02e80a68013 0x14a004c3010011) (w 0x198c00481610532 0x1c00b803b0492 0x36a004c0130032 0x1c2f28009018e)) (q (w 0xb5409b40098002 0x140c28015094e 0x6612480068027 0x12400c80130065) (w 0x205a004c0410012 0x211a009caa50cd6 0x15dc00380130cd6 0x1f7a009c0050ada)))) (q (q (q (w 0xa40034019887e 0x142b685770ac2 0x142b080188043 0x1f7200cc0070bca) (w 0x15b433987db0626 0x36c2178627000a 0x6400385e50042 0x8e33983988043)) (q (w 0x10400480490041 0x4440c38b008013 0x280c4d680248053 0x9616684a7037e) (w 0x6ac0e2834506f5 0x26b40948b1b077e 0x2d2c3c282371562 0x17ec3f1403b859a))) (q (q (w 0xec360803f006a 0xcbc3c28237045e 0x12ac0574035859a 0x1d9c0e188e70077) (w 0x20342c284250052 0x1d2c3bf8625006a 0x179416b8025106e 0x8dc117823f0a0e)) (q (w 0x402f8007001e 0x9601580050012 0x1a1c38d8309006d 0x2662014c4a7135a) (w 0x15c0e54035858a 0x9e4422801d1166 0x1c6c01c803701ca 0x179436086870d92))))) (q (q (q (q (w 0x26a40088785000e 0x129c00280350012 0x193c204801c806b 0x7c40e54037894e) (w 0x2b94521844904f2 0x14dc20480a30c02 0x82c25380110c4a 0x83401b801d041a)) (q (w 0x2400380350416 0xd6002800100be 0x9400a85070066 0x9600380250492) (w 0x21f401bc4470501 0x20d416682690316 0x1400781670056 0x6bc303400f804a))) (q (q (w 0x9d400e86250a02 0x254c09b86850c8a 0x1c00280350316 0x541248033094e) (w 0x1a007c007001e 0x5840014015809a 0x8dc00a802900b2 0x3c06d8827045e)) (q (w 0x1794002800100be 0x2132001c009000e 0x8bc11b866b0052 0x15b400c88371092) (w 0x179400280030ac2 0xa2001c009000e 0x3e25389a9045e 0x182431d84a50019)))) (q (q (q (w 0x341fc80e0802b 0x6626284e109de 0x5400685bb14d1 0x173c4e6863b0cfe) (w 0x130c00c86410ce6 0xc2ea84a70af2 0x360038009045a 0xdf41bc84c90015)) (q (w 0x17d413383f909de 0x3445080270b76 0x129c2ea822d0022 0x5c0b380db00be) (w 0x42f280050012 0x2dfc1a085790a0e 0x141c01180070006 0x2e00381670006))) (q (q (w 0x1d6a006c6730fb9 0xf4c33987d5005a 0xc00680f10316 0x5c0b380db094e) (w 0x400385e5000a 0x2e0b380330016 0x71402e8b1b1645 0x3606c82b906f6)) (q (w 0xcbc006803b1221 0xc400d8341059a 0x1fd4283857916fe 0x52c11b822f1072) (w 0xdc3dd400d8bca 0x114166818b10fa 0x5c004800d106a 0x1c2f2814b000a))))))) (q (q (w 0x400588270006 0x1c009804c8003 0xa005c0010006 0x2c000854f007a) (w 0x34421800e801b 0x42b680070bca 0x8400580050012 0x63c044400b8002)) (q (w 0x209c087824d03f6 0x2c339801b0fb6 0x42bb856d038e 0x2400380050006) (w 0x7c000c0070ce2 0x1f5a001c0070ce2 0x8003005e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h16 h28 h44 h58 h60 h64 h81 h91 h92 h106 h127 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080943 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4095,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1108 85),Z2022,(R u57 Z2926 57)⟩,⟨Z181,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2275 u106 106) u124 124),Z3319⟩,⟨(R u15 Z519 15),(R u127 (R u91 Z1586 91) 127),(R u57 Z2490 57),Z3690⟩,⟨(R u21 (R u1 Z849 1) 21),Z1849,Z2680,Z3957⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4119 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1167 85),Z2054,(R u121 Z2979 121)⟩,⟨Z336,(R u92 Z1431 92),Z2336,Z3420⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 (R u65 Z1704 65) 101),Z2588,Z3816⟩,⟨(R Z932 u81 81),(R u37 (R Z1888 u5 5) 37),Z2753,Z4021⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1200,Z2122,Z3158⟩,⟨(R u1 Z414 1),Z1504,Z2375,Z3521⟩,⟨(R Z721 u80 80),Z1765,Z2630,Z3904⟩,⟨Z990,(R u37 Z1914 37),Z2798,Z4040⟩⟩,⟨⟨Z156,(R u57 Z1254 57),Z2205,(R u128 (R u127 Z3246 127) 128)⟩,⟨Z477,Z1532,(R u127 Z2420 127),Z3613⟩,⟨(R u16 (R u15 Z784 15) 16),Z1801,(R u60 Z2656 60),Z3928⟩,⟨(R u85 Z1060 85),(R u37 Z1969 37),(R u127 Z2852 127),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4103 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1128,Z2030,(R u121 Z2931 121)⟩,⟨Z186,(R u92 (R u91 Z1372 91) 92),(R u37 Z2287 37),Z3325⟩,⟨(R u91 Z541 91),(R u16 Z1620 16),Z2547,Z3745⟩,⟨Z897,Z1863,Z2689,Z3987⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4125,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1171 85),Z2058,(R u57 Z3013 57)⟩,⟨(R u16 Z370 16),Z1447,Z2342,Z3489⟩,⟨Z650,Z1726,Z2592,Z3824⟩,⟨Z946,(R u101 Z1894 101),Z2768,Z4025⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3178⟩,⟨(R u65 Z441 65),Z1511,(R u15 Z2386 15),Z3545⟩,⟨(R u16 (R u15 Z728 15) 16),Z1773,(R Z2644 u123 123),Z3908⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1935 101),Z2812,Z4044⟩⟩,⟨⟨Z160,(R u121 Z1271 121),(R Z2217 u123 123),(R u127 (R Z3263 u123 123) 127)⟩,⟨Z481,Z1540,Z2437,Z3639⟩,⟨(R u16 Z789 16),Z1811,Z2660,Z3932⟩,⟨Z1076,(R u101 Z1985 101),Z2875,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4107,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1142 21),Z2042,(R u121 Z2939 121)⟩,⟨Z193,(R u91 Z1384 91),(R u101 Z2313 101),Z3352⟩,⟨(R u91 Z548 91),Z1659,Z2557,Z3756⟩,⟨Z904,Z1868,(R Z2699 u124 124),Z3999⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1188,(R u57 Z2070 57),(R u57 Z3124 57)⟩,⟨(R Z400 u80 80),(R u21 Z1458 21),Z2353,Z3496⟩,⟨Z671,Z1735,Z2610,Z3868⟩,⟨(R u91 Z970 91),Z1905,Z2776,Z4029⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4155,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3183 u58 58) u190 190)⟩,⟨Z459,Z1516,(R u15 Z2395 15),Z3560⟩,⟨(R u16 (R u15 Z732 15) 16),Z1784,Z2648,Z3916⟩,⟨Z1021,(R u101 Z1939 101),(R Z2830 u63 63),Z4065⟩⟩,⟨⟨Z164,Z1288,(R Z2222 u123 123),(R u128 (R u127 Z3298 127) 128)⟩,⟨Z497,Z1546,(R u128 Z2464 128),Z3651⟩,⟨(R u16 Z794 16),Z1819,(R u60 Z2664 60),Z3936⟩,⟨(R u21 Z1081 21),(R u101 Z1997 101),(R (R Z2884 u64 64) u184 184),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4114 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1157 85),Z2048,(R u121 Z2943 121)⟩,⟨Z287,(R u92 (R u91 Z1423 91) 92),Z2325,Z3412⟩,⟨Z565,(R u37 (R u1 Z1678 1) 37),(R (R Z2565 u58 58) u178 178),Z3774⟩,⟨Z925,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37),Z4013⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4135,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1194,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨(R Z405 u80 80),(R u85 Z1482 85),Z2365,Z3505⟩,⟨(R u16 Z687 16),Z1754,(R Z2618 u179 179),Z3895⟩,⟨(R u91 Z980 91),(R u37 Z1910 37),Z2791,Z4036⟩⟩,⟨⟨Z149,Z1234,(R (R Z2193 u44 44) u171 171),(R u128 Z3199 128)⟩,⟨Z469,Z1521,(R u127 Z2411 127),Z3602⟩,⟨(R u16 (R u15 Z780 15) 16),Z1796,(R u60 Z2652 60),Z3923⟩,⟨(R u21 Z1048 21),Z1958,Z2839,Z4069⟩⟩,⟨⟨Z176,Z1305,Z2267,(R u128 Z3310 128)⟩,⟨Z512,(R u15 Z1556 15),(R u128 Z2473 128),Z3666⟩,⟨(R u16 Z803 16),(R (R Z1839 u44 44) u164 164),Z2674,Z3946⟩,⟨(R u85 Z1103 85),Z2011,(R u57 Z2922 57),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4096,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1109 85),Z2023,(R u57 Z2927 57)⟩,⟨Z182,(R u92 Z1325 92),(R u37 Z2278 37),Z3321⟩,⟨Z521,(R u127 (R u91 Z1592 91) 127),Z2511,Z3691⟩,⟨Z883,Z1853,Z2683,Z3959⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4120 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1168 85),Z2055,(R u121 Z2981 121)⟩,⟨(R (R Z350 u69 69) u79 79),(R u92 Z1432 92),Z2339,Z3471⟩,⟨(R u92 Z607 92),Z1712,Z2589,Z3817⟩,⟨Z936,(R u101 Z1889 101),Z2764,Z4022⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1201,Z2124,Z3166⟩,⟨(R u1 Z420 1),Z1506,(R Z2376 u106 106),Z3522⟩,⟨Z722,Z1770,Z2639,Z3905⟩,⟨Z992,(R u101 Z1932 101),Z2802,Z4041⟩⟩,⟨⟨Z157,(R Z1256 u27 27),Z2209,(R u128 (R u127 Z3247 127) 128)⟩,⟨Z478,Z1533,(R u127 Z2425 127),Z3632⟩,⟨(R u16 (R u15 Z785 15) 16),Z1808,Z2657,(R Z3929 u106 106)⟩,⟨(R u85 Z1062 85),(R u37 Z1970 37),Z2855,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4104,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),Z2031,(R u121 Z2932 121)⟩,⟨Z187,(R u92 (R u91 Z1373 91) 92),(R u37 Z2290 37),Z3327⟩,⟨Z542,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2548,Z3746⟩,⟨Z898,Z1865,Z2692,Z3993⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1180,Z2061,Z3105⟩,⟨(R u16 Z371 16),(R u21 Z1449 21),Z2346,Z3491⟩,⟨Z654,Z1727,Z2593,Z3825⟩,⟨(R Z957 u27 27),(R u101 Z1895 101),Z2770,Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4150,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1216,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z443 65),Z1512,Z2387,Z3547⟩,⟨(R u16 (R u15 Z729 15) 16),Z1774,(R Z2645 u123 123),Z3909⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1936 101),Z2813,Z4045⟩⟩,⟨⟨Z161,(R u121 (R u91 Z1274 91) 121),(R Z2219 u123 123),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z486,Z1543,(R u16 Z2439 16),Z3641⟩,⟨(R u16 Z790 16),Z1813,(R u60 Z2661 60),Z3933⟩,⟨(R u21 Z1077 21),(R u101 Z1987 101),(R (R Z2880 u64 64) u184 184),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),Z2043,(R u121 Z2940 121)⟩,⟨(R Z272 u5 5),(R (R u91 Z1393 91) u123 123),(R u101 Z2317 101),Z3353⟩,⟨(R u91 Z554 91),(R u37 (R u1 Z1666 1) 37),Z2560,Z3765⟩,⟨Z906,Z1869,(R u37 (R u21 Z2710 21) 37),Z4001⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4131,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1189,(R u57 Z2074 57),(R Z3129 u63 63)⟩,⟨(R Z401 u80 80),(R Z1470 u157 157),Z2354,Z3498⟩,⟨Z677,Z1737,Z2613,Z3870⟩,⟨(R u91 Z971 91),(R u37 Z1906 37),Z2777,Z4030⟩⟩,⟨⟨⟨Z139,Z4158,Z139,Z139⟩,Z1224,Z2170,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z460,Z1517,(R u15 Z2400 15),Z3598⟩,⟨(R u16 (R u15 Z733 15) 16),Z1785,(R u60 Z2649 60),Z3918⟩,⟨Z1038,(R u101 Z1940 101),(R Z2832 u63 63),Z4066⟩⟩,⟨⟨Z172,Z1293,Z2254,(R u128 (R u127 Z3299 127) 128)⟩,⟨Z502,Z1548,(R u128 Z2467 128),Z3661⟩,⟨(R u16 Z795 16),Z1822,(R u60 Z2665 60),Z3938⟩,⟨(R u21 Z1083 21),(R u101 Z1998 101),(R (R Z2885 u64 64) u184 184),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4115 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1158 85),Z2049,(R u121 Z2944 121)⟩,⟨Z288,(R u92 (R u91 Z1425 91) 92),Z2329,Z3415⟩,⟨(R u16 Z566 16),(R u101 (R u65 Z1692 65) 101),(R (R Z2567 u58 58) u178 178),Z3810⟩,⟨Z927,(R u37 Z1876 37),(R u101 (R u85 Z2736 85) 101),Z4017⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4136,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1195,(R u121 Z2106 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨Z406,Z1496,Z2369,Z3506⟩,⟨(R Z718 u80 80),Z1757,(R Z2619 u179 179),Z3900⟩,⟨(R u91 Z982 91),(R u37 Z1911 37),Z2792,Z4037⟩⟩,⟨⟨Z150,Z1235,(R (R Z2194 u44 44) u171 171),Z3209⟩,⟨Z472,Z1524,Z2413,Z3604⟩,⟨(R u16 (R u15 Z781 15) 16),Z1797,Z2653,Z3925⟩,⟨(R u21 Z1050 21),(R u37 Z1959 37),(R u127 Z2849 127),Z4070⟩⟩,⟨⟨Z178,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2270 u106 106) u124 124),(R u128 (R Z3316 u124 124) 128)⟩,⟨(R u15 Z513 15),(R u15 Z1561 15),(R u128 Z2478 128),Z3668⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1842 u44 44) u164 164),Z2676,(R Z3950 u106 106)⟩,⟨(R u85 Z1104 85),Z2016,(R u57 Z2923 57),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4099,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1111 85),Z2025,(R u57 Z2928 57)⟩,⟨Z183,Z1339,(R u37 Z2284 37),Z3322⟩,⟨(R u15 Z525 15),(R u127 (R u91 Z1597 91) 127),(R u121 Z2516 121),Z3694⟩,⟨Z894,Z1854,Z2685,Z3981⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4122 u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1169 85),Z2056,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R Z352 u69 69) u79 79),(R u92 Z1437 92),Z2340,Z3475⟩,⟨(R u92 Z611 92),Z1723,Z2590,Z3820⟩,⟨Z942,(R u101 Z1890 101),Z2765,(R Z4023 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1202,Z2126,Z3167⟩,⟨(R Z429 u137 137),Z1507,Z2382,Z3524⟩,⟨(R Z723 u80 80),Z1771,(R Z2641 u123 123),Z3906⟩,⟨Z1001,(R u101 Z1933 101),Z2803,Z4042⟩⟩,⟨⟨Z158,(R u121 (R u91 Z1265 91) 121),Z2211,(R u127 Z3252 127)⟩,⟨Z479,Z1536,(R Z2430 u79 79),Z3635⟩,⟨(R u16 (R u15 Z786 15) 16),Z1809,(R u60 Z2658 60),Z3930⟩,⟨(R u85 Z1066 85),(R u37 Z1972 37),Z2859,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4105,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),Z2033,(R u121 Z2933 121)⟩,⟨Z191,(R u92 (R u91 Z1375 91) 92),(R Z2299 u173 173),Z3328⟩,⟨(R u91 Z546 91),(R u128 (R u92 Z1645 92) 128),Z2551,Z3749⟩,⟨Z899,Z1866,(R Z2695 u124 124),(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4127,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,Z2064,(R u57 Z3111 57)⟩,⟨(R u16 Z373 16),(R u21 Z1452 21),Z2347,Z3493⟩,⟨(R (R Z666 u69 69) u79 79),Z1729,Z2594,Z3854⟩,⟨(R Z962 u27 27),(R u101 Z1898 101),Z2771,Z4027⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4152,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),Z1513,(R u15 Z2389 15),Z3553⟩,⟨(R u16 (R u15 Z730 15) 16),Z1775,(R Z2646 u123 123),Z3912⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1937 101),Z2816,Z4046⟩⟩,⟨⟨Z162,(R u121 (R u91 Z1277 91) 121),(R Z2220 u123 123),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z491,Z1544,(R u16 Z2444 16),Z3644⟩,⟨(R u16 Z791 16),Z1814,(R u60 Z2662 60),Z3934⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),(R (R Z2881 u64 64) u184 184),(R Z4081 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4110,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1154 u151 151),Z2044,(R u121 Z2941 121)⟩,⟨Z284,(R u92 (R u91 Z1421 91) 92),(R u101 Z2320 101),Z3359⟩,⟨(R u91 Z558 91),(R u37 (R u1 Z1672 1) 37),(R (R Z2562 u58 58) u178 178),Z3769⟩,⟨Z908,Z1870,(R u37 (R u21 Z2716 21) 37),Z4003⟩⟩,⟨⟨⟨Z87,Z4133,Z87,Z87⟩,Z1191,(R u57 Z2076 57),(R u127 (R u121 Z3132 121) 127)⟩,⟨(R Z403 u80 80),(R u85 Z1475 85),Z2358,Z3500⟩,⟨(R u16 Z683 16),Z1750,(R Z2615 u179 179),Z3871⟩,⟨Z972,(R u37 Z1907 37),Z2778,Z4032⟩⟩,⟨⟨⟨Z141,Z4159,Z141,Z141⟩,Z1230,Z2188,Z3193⟩,⟨Z463,Z1518,(R Z2403 u63 63),Z3599⟩,⟨(R u16 (R u15 Z734 15) 16),Z1788,Z2650,Z3920⟩,⟨(R u21 Z1044 21),(R u101 Z1941 101),(R u127 Z2837 127),Z4067⟩⟩,⟨⟨Z173,Z1294,Z2256,(R u128 (R u127 Z3300 127) 128)⟩,⟨(R Z509 u106 106),Z1550,(R u128 Z2469 128),Z3663⟩,⟨(R u16 Z796 16),Z1825,Z2666,Z3943⟩,⟨(R u21 Z1085 21),(R u101 Z1999 101),Z2908,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4117 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1159 85),Z2050,(R (R u121 Z2945 121) u123 123)⟩,⟨Z291,(R u92 (R u91 Z1426 91) 92),Z2330,Z3417⟩,⟨Z567,(R u101 (R u65 Z1698 65) 101),Z2574,Z3811⟩,⟨Z929,(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101),Z4019⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4137,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1197,(R u121 Z2109 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u1 Z408 1),Z1500,Z2370,Z3517⟩,⟨(R Z719 u80 80),(R Z1760 u106 106),Z2626,Z3901⟩,⟨(R Z985 u81 81),(R u37 Z1912 37),Z2796,Z4038⟩⟩,⟨⟨Z151,(R u57 Z1242 57),Z2201,(R u128 (R u127 Z3241 127) 128)⟩,⟨Z474,Z1525,(R u127 Z2414 127),Z3610⟩,⟨(R u16 (R u15 Z782 15) 16),Z1799,Z2654,Z3926⟩,⟨(R u21 Z1057 21),(R u37 Z1960 37),(R u127 Z2850 127),Z4071⟩⟩,⟨⟨Z179,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2272 u106 106) u124 124),Z3317⟩,⟨Z516,(R (R Z1575 u27 27) u63 63),(R Z2483 u80 80),Z3670⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1843 u44 44) u164 164),Z2677,Z3951⟩,⟨(R u85 Z1106 85),Z2017,(R u57 Z2924 57),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),Z2028,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z185,(R u92 (R u91 Z1368 91) 92),(R u37 Z2285 37),Z3323⟩,⟨(R u15 Z530 15),Z1606,Z2541,Z3742⟩,⟨Z896,Z1857,Z2686,Z3983⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4124,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1170 85),Z2057,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u16 Z364 16),(R (R u92 Z1446 92) u124 124),Z2341,Z3488⟩,⟨(R Z613 u80 80),Z1724,Z2591,Z3823⟩,⟨Z943,(R u101 Z1891 101),Z2767,Z4024⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1206,Z2135,Z3168⟩,⟨(R u65 Z434 65),Z1510,Z2383,Z3525⟩,⟨(R u16 (R u15 Z725 15) 16),Z1772,(R Z2642 u123 123),(R Z3907 u106 106)⟩,⟨Z1002,(R u101 Z1934 101),Z2806,Z4043⟩⟩,⟨⟨Z159,(R u121 Z1268 121),Z2214,(R u127 Z3257 127)⟩,⟨Z480,Z1539,Z2435,Z3637⟩,⟨(R u16 (R u15 Z787 15) 16),Z1810,Z2659,Z3931⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z1983 u167 167),Z2863,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4106,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),Z2035,(R u121 Z2934 121)⟩,⟨Z192,(R u91 Z1381 91),(R u101 Z2311 101),Z3351⟩,⟨Z547,(R u128 (R u92 Z1650 92) 128),Z2553,Z3752⟩,⟨Z903,Z1867,(R Z2698 u124 124),Z3997⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4128,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1187,(R u57 Z2067 57),(R u57 Z3112 57)⟩,⟨(R Z376 u136 136),(R u21 Z1456 21),Z2348,Z3495⟩,⟨(R (R Z670 u69 69) u79 79),Z1732,Z2606,Z3866⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),Z2774,Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4154,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1220,(R (R Z2142 u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z450 65),Z1515,(R u15 Z2391 15),Z3559⟩,⟨(R u16 (R u15 Z731 15) 16),Z1782,Z2647,Z3914⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1938 101),(R Z2827 u63 63),Z4048⟩⟩,⟨⟨Z163,(R u121 Z1280 121),(R Z2221 u123 123),(R u128 (R u127 Z3294 127) 128)⟩,⟨Z496,Z1545,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u16 Z793 16),Z1818,Z2663,Z3935⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),(R Z2882 u184 184),(R Z4082 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4112,Z35,Z35⟩,(R u85 Z1156 85),Z2046,(R u121 Z2942 121)⟩,⟨Z285,(R u92 (R u91 Z1422 91) 92),(R u101 Z2322 101),Z3375⟩,⟨(R Z560 u79 79),(R u37 (R u1 Z1677 1) 37),(R (R Z2563 u58 58) u178 178),Z3773⟩,⟨Z922,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z4009⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,Z1193,(R u57 Z2080 57),(R u121 Z3137 121)⟩,⟨(R Z404 u80 80),(R u85 Z1481 85),Z2359,Z3501⟩,⟨(R u16 Z684 16),Z1751,(R Z2616 u179 179),Z3872⟩,⟨(R u91 Z979 91),(R u37 Z1908 37),Z2790,Z4035⟩⟩,⟨⟨⟨Z147,Z4163,Z147,Z147⟩,Z1233,(R (R Z2191 u44 44) u171 171),(R u128 Z3197 128)⟩,⟨Z466,Z1519,Z2409,Z3601⟩,⟨(R u16 (R u15 Z778 15) 16),Z1791,Z2651,Z3922⟩,⟨(R u21 Z1046 21),Z1957,Z2838,(R Z4068 u106 106)⟩⟩,⟨⟨Z174,Z1296,Z2258,(R u128 Z3306 128)⟩,⟨(R Z510 u106 106),Z1553,Z2472,Z3665⟩,⟨(R u16 Z797 16),Z1831,(R u60 Z2667 60),Z3944⟩,⟨(R Z1102 u150 150),(R u101 Z2000 101),(R u57 Z2919 57),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4118 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1166 85),Z2052,(R u121 Z2977 121)⟩,⟨(R u15 Z308 15),(R u92 (R u91 Z1428 91) 92),Z2335,Z3418⟩,⟨(R u16 Z576 16),(R u101 (R u65 Z1703 65) 101),Z2578,Z3813⟩,⟨(R Z930 u81 81),(R u37 Z1885 37),(R u101 (R u85 Z2746 85) 101),Z4020⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1199,(R Z2112 u106 106),(R u121 Z3150 121)⟩,⟨(R u1 Z411 1),Z1501,Z2371,Z3519⟩,⟨(R Z720 u80 80),(R Z1763 u106 106),Z2627,Z3903⟩,⟨Z989,(R u37 Z1913 37),Z2797,(R Z4039 u106 106)⟩⟩,⟨⟨Z155,(R u57 Z1245 57),Z2203,(R u128 (R u127 Z3245 127) 128)⟩,⟨Z475,Z1529,(R u127 Z2416 127),Z3612⟩,⟨(R u16 (R u15 Z783 15) 16),Z1800,(R u60 Z2655 60),Z3927⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1961 37),Z2851,Z4072⟩⟩,⟨⟨Z180,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2273 u106 106) u124 124),Z3318⟩,⟨(R u15 Z517 15),(R u91 Z1580 91),Z2488,Z3689⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1844 u44 44) u164 164),Z2679,Z3952⟩,⟨(R u85 Z1107 85),Z2019,(R u57 Z2925 57),Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
