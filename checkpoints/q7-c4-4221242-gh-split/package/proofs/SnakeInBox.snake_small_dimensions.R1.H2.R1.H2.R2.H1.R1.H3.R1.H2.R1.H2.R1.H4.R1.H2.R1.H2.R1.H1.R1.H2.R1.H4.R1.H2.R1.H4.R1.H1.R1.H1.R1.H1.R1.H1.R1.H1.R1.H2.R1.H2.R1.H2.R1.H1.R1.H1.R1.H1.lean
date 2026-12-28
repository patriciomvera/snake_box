import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10201096216) (lf 286725) (lf 286725)) (lf 1466531) (lf 7121298999747529801888) (lf 16040911055)) (node (node (lf 9887797121270329483268) (lf 876579) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4228259887) (lf 7315497029) (lf 14020088513050675347516)) (node (node (lf 100615985504407) (lf 136352864600136) (lf 100615985504407) (lf 100615985504407)) (lf 11437512784544503480342) (lf 6376054807) (lf 3424553)) (node (lf 105014166282391) (lf 139100906021045) (lf 6510338141) (lf 3490145))) (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (lf 3691307015) (lf 55530505183301) (lf 974899)) (node (node (lf 113810124972175) (lf 12080472116) (lf 113810124972175) (lf 113810124972175)) (lf 4362477615) (lf 7449747535) (lf 140754267390142)) (node (node (lf 101715094462601) (lf 876644) (lf 101715094462601) (lf 101715094462601)) (lf 136902151184567) (lf 14967087323) (lf 3506485)) (node (lf 1318945) (lf 9298010295745849426076) (lf 1053968771877191842) (lf 3408241))) (node (node (node (lf 4765048839) (lf 105563719991326) (lf 4765048839) (lf 4765048839)) (lf 1333091880531165192) (lf 127007083520135) (lf 8121131061)) (node (node (lf 7674638256168252850316) (lf 13087801408) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105564995960976) (lf 1712209) (lf 3227907)) (node (lf 120407194820755) (lf 12819341499) (lf 12839366271999406604316) (lf 3506497)) (node (lf 53330676293657) (lf 106115691307167) (lf 1071984270166999206) (lf 3219847))) (node (node (node (lf 4899086345) (lf 12885426211) (lf 4899086345) (lf 4899086345)) (lf 4094042157) (lf 1044945627757707400) (lf 16712007864)) (node (node (lf 29139004465157) (lf 819267) (lf 29139004465157) (lf 29139004465157)) (lf 11363464594523139899412) (lf 123709085524113) (lf 3457297)) (node (lf 121506572230797) (lf 35738221977645) (lf 1826911) (lf 3293515)) (node (lf 123705863938193) (lf 11806208975238779502624) (lf 2056427) (lf 13087408144)))) (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 6778363941) (lf 9445602264933327044768) (lf 1076488969238724782)) (node (node (lf 95118293049477) (lf 16644333688) (lf 95118293049477) (lf 95118293049477)) (lf 7449600047) (lf 14832771277) (lf 14020088509751603462204)) (node (node (lf 711652314142883974) (lf 15435874390) (lf 711652314142883974) (lf 711652314142883974)) (lf 105015777091751) (lf 8120967255) (lf 3162411)) (node (lf 105014032031895) (lf 139101174472885) (lf 12986944728738600452128) (lf 3391845))) (node (node (node (lf 4630814725) (lf 10469687324) (lf 4630814725) (lf 4630814725)) (lf 56628540137479) (lf 13490495621) (lf 811059)) (node (node (lf 927837190414786694) (lf 105565330604086) (lf 927837190414786694) (lf 927837190414786694)) (lf 4362477613) (lf 7449731087) (lf 17249050849)) (node (node (lf 101165338640520) (lf 15435915366) (lf 101165338640520) (lf 101165338640520)) (lf 136901614280857) (lf 14967070875) (lf 3473719)) (node (lf 53328528793629) (lf 35738356244511) (lf 13134604253569890156580) (lf 3506545))) (node (node (node (lf 13355786375) (lf 10603905054) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 1646665) (lf 8121147495)) (node (node (lf 1543675923) (lf 12885721152) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 5436448785) (lf 3326211)) (node (lf 981886983818403986) (lf 12819325083) (lf 16980353243) (lf 3227973)) (node (lf 106113677910173) (lf 12819325111) (lf 136904835915977) (lf 3473789))) (node (node (node (lf 110510650499207) (lf 1335363) (lf 110510650499207) (lf 110510650499207)) (lf 90673421238059478307602444) (lf 12175328519692063703106) (lf 8389615675)) (node (node (lf 30238650343447) (lf 1925187) (lf 30238650343447) (lf 30238650343447)) (lf 11363716799950764670996) (lf 1728595) (lf 3408153)) (node (lf 846764701413228684) (lf 68723839311917) (lf 52232909938719) (lf 3408215)) (node (lf 123708011454617) (lf 106115691421873) (lf 7315693613) (lf 9664495632)))) (node (node (node (node (lf 1335431) (lf 15771828248) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 581699) (lf 202317522370608)) (node (node (lf 918820095555379332) (lf 105565196386356) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 15906480325) (lf 1153060609606779068)) (node (node (lf 819742003734659206) (lf 16912449622) (lf 819742003734659206) (lf 819742003734659206)) (lf 855785096552530070) (lf 8120885273) (lf 3309867)) (node (lf 122606218043535) (lf 103915996946589) (lf 141302345474209) (lf 3359079))) (node (node (node (lf 13221601413) (lf 10469859356) (lf 13221601413) (lf 13221601413)) (lf 127005338427527) (lf 56630687899719) (lf 2056403)) (node (node (lf 82209907429036952849055752) (lf 12214517814) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4362477585) (lf 14027448463) (lf 17248821441)) (node (node (lf 17044376608787) (lf 16643981419) (lf 17044376608787) (lf 17044376608787)) (lf 1116994424628740248) (lf 1810525) (lf 3178813)) (node (lf 53328528793617) (lf 34638576148511) (lf 13208400242012121219110) (lf 3252619))) (node (node (node (lf 13355901063) (lf 10604077086) (lf 13355901063) (lf 13355901063)) (lf 1925293) (lf 12101424440460528091144) (lf 7986798647)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (lf 12282405043) (lf 6510223377) (lf 3514795)) (node (lf 51129505521685) (lf 9224227824150620029082) (lf 15101304989) (lf 3293511)) (node (lf 123705863954585) (lf 12819292319) (lf 1925227) (lf 83572547584016))) (node (node (node (lf 110511187370117) (lf 704547) (lf 110511187370117) (lf 110511187370117)) (lf 12684992677) (lf 1794255) (lf 2056411)) (node (node (lf 47832446984211) (lf 16912449603) (lf 47832446984211) (lf 47832446984211)) (lf 101167217918116) (lf 1728659) (lf 3359007)) (node (lf 990895282651873420) (lf 68723570810909) (lf 123710025195679) (lf 3178841)) (node (lf 8265006124671490523280) (lf 141300197744817) (lf 68726792429613) (lf 138548129792016)))) (node (node (node (node (lf 873787397950718084) (lf 10469269532) (lf 873787397950718084) (lf 873787397950718084)) (lf 98967120789636) (lf 1630403) (lf 1007733)) (node (node (lf 43432789811215) (lf 12080300084) (lf 43432789811215) (lf 43432789811215)) (lf 16040583343) (lf 8707854109071898083468) (lf 17248936159)) (node (node (lf 2214797321) (lf 15772418144) (lf 2214797321) (lf 2214797321)) (lf 106115288719541) (lf 8120770585) (lf 3375413)) (node (lf 8191210140627843104918) (lf 7084401006900703232156) (lf 1153045214564843680) (lf 3539303))) (node (node (node (lf 2617319431) (lf 10603487262) (lf 2617319431) (lf 2617319431)) (lf 1035923583015338118) (lf 98530627489893313900199942) (lf 1728691)) (node (node (lf 97317584773257) (lf 15772074038) (lf 97317584773257) (lf 97317584773257)) (lf 106114751783057) (lf 16040845519) (lf 141303956119745)) (node (node (lf 102815008792731) (lf 138555109113976) (lf 102815008792731) (lf 102815008792731)) (lf 4228358203) (lf 68725987057741) (lf 3375425)) (node (lf 35736342732817) (lf 106115691405471) (lf 128108608413863) (lf 3449251))) (node (node (node (lf 1140924423) (lf 12080021539) (lf 1140924423) (lf 1140924423)) (lf 1532067) (lf 128106595131529) (lf 141303956185273)) (node (node (lf 29138736029715) (lf 704579) (lf 29138736029715) (lf 29138736029715)) (lf 12282388627) (lf 123709085573265) (lf 3211529)) (node (lf 85837127663781805736230924) (lf 68723839311931) (lf 16980353229) (lf 3539273)) (node (lf 88521223381137) (lf 35738356260913) (lf 1007723) (lf 98965710602256))) (node (node (node (lf 900803498022609028) (lf 819235) (lf 900803498022609028) (lf 900803498022609028)) (lf 15906218125) (lf 1679437) (lf 68727732019261)) (node (node (lf 84023517438318590189256710) (lf 13422592072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11437260579116744491030) (lf 1720516) (lf 3211559)) (node (lf 86441664369572614550798358) (lf 106115557187765) (lf 14967070879) (lf 3318163)) (node (lf 417827) (lf 141300197728433) (lf 1957999) (lf 10939990040))))) (node (node (node (node (node (lf 286727) (lf 13087473688) (lf 286727) (lf 286727)) (lf 1859747) (lf 9445602264933595545776) (lf 16040911023)) (node (node (lf 86321394720901) (lf 1925155) (lf 86321394720901) (lf 86321394720901)) (lf 7449485359) (lf 5167947789) (lf 14020088513050675216444)) (node (node (lf 100615582834823) (lf 138551887888456) (lf 100615582834823) (lf 100615582834823)) (lf 93696104730988573316399126) (lf 5839052823) (lf 3457321)) (node (lf 122606352326807) (lf 139100906021021) (lf 6510338081) (lf 3514795))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (lf 6912663591) (lf 11953832472922519257092) (lf 1007715)) (node (node (lf 96217938911367) (lf 15772057652) (lf 96217938911367) (lf 96217938911367)) (lf 401455) (lf 6375989319) (lf 140753462083774)) (node (node (lf 828750302635278472) (lf 1925220) (lf 828750302635278472) (lf 828750302635278472)) (lf 136901614297241) (lf 14832853203) (lf 3522869)) (node (lf 18144022470681) (lf 9298023808193998979228) (lf 59930162274341) (lf 3441009))) (node (node (node (lf 9597689991) (lf 10603749406) (lf 9597689991) (lf 9597689991)) (lf 162730271342600) (lf 127007486173319) (lf 8389566565)) (node (node (lf 7674638256168252850312) (lf 109964048269376) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 105564995944592) (lf 6510223439) (lf 3252619)) (node (lf 837756402579759250) (lf 12685107379) (lf 15101305051) (lf 3522881)) (node (lf 53330676293649) (lf 12953575599) (lf 1044962122311188646) (lf 3391869))) (node (node (node (lf 4899151881) (lf 12886237248) (lf 4899151881) (lf 4899151881)) (lf 7315267629) (lf 1044949476249747592) (lf 140754200363192)) (node (node (lf 10182728842672787832836) (lf 1597540) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11363716799950764785700) (lf 941365585509941392) (lf 3490065)) (node (lf 121508719730843) (lf 35738221977629) (lf 53332690034775) (lf 3342667)) (node (lf 123708011454621) (lf 1441187619047604256) (lf 1941613) (lf 109960827043856)))) (node (node (node (node (lf 1335429) (lf 10201366552) (lf 1335429) (lf 1335429)) (lf 3557072901) (lf 9445602263833815416992) (lf 7449976913)) (node (node (lf 112710479093893) (lf 16912449571) (lf 112710479093893) (lf 112710479093893)) (lf 11879702695) (lf 15906513101) (lf 141304224522429)) (node (node (lf 819742003801809042) (lf 876630) (lf 819742003801809042) (lf 819742003801809042)) (lf 105015777091735) (lf 6510272537) (lf 3195179)) (node (lf 122606218076311) (lf 106115557073053) (lf 123710025212113) (lf 3424613))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (lf 88859811120685952352403462) (lf 13758931077) (lf 679987)) (node (node (lf 927837191354310790) (lf 12214362166) (lf 927837191354310790) (lf 927837191354310790)) (lf 401453) (lf 14027448519) (lf 17249050817)) (node (node (lf 828750302635278472) (lf 15772467302) (lf 828750302635278472) (lf 828750302635278472)) (lf 136902151184537) (lf 14698569883) (lf 3506487)) (node (lf 18144022437905) (lf 35738356211759) (lf 13134604257418382180388) (lf 3539313))) (node (node (node (lf 10134610055) (lf 123155906297886) (lf 10134610055) (lf 10134610055)) (lf 1433773) (lf 4899528773) (lf 8121147479)) (node (node (lf 3422724115) (lf 126456722931776) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 6510223433) (lf 3350935)) (node (lf 981886983952621714) (lf 16845889723) (lf 14832853149) (lf 3293509)) (node (lf 123705863954589) (lf 12819325087) (lf 16644907238) (lf 3506557))) (node (node (node (lf 110511187370119) (lf 1597603) (lf 110511187370119) (lf 110511187370119)) (lf 11879686309) (lf 1695949) (lf 2072827)) (node (node (lf 47830836387863) (lf 1925315) (lf 47830836387863) (lf 47830836387863)) (lf 103916265447589) (lf 6107619411) (lf 3490073)) (node (lf 990879889489084556) (lf 68723839311901) (lf 52232641437727) (lf 3473751)) (node (lf 123708011454609) (lf 106115691389105) (lf 8389501005) (lf 126453501706256)))) (node (node (node (node (lf 1597575) (lf 136349643374616) (lf 1597575) (lf 1597575)) (lf 88255274414894044026257412) (lf 680003) (lf 202317522141232)) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (lf 12819226791) (lf 13758931085) (lf 1139548160517701820)) (node (node (lf 1253401) (lf 15033204832) (lf 1253401) (lf 1253401)) (lf 828762948696850582) (lf 8120967241) (lf 3326251)) (node (lf 122608365592727) (lf 139100905971885) (lf 1153045214564942032) (lf 3408231))) (node (node (node (lf 13221798021) (lf 15771861020) (lf 13221798021) (lf 13221798021)) (lf 127005875298439) (lf 56629748359175) (lf 2056371)) (node (node (lf 97316511015053) (lf 123157516910646) (lf 97316511015053) (lf 97316511015053)) (lf 532529) (lf 14966972615) (lf 141304224751841)) (node (node (lf 32437673631771) (lf 16644923512) (lf 32437673631771) (lf 32437673631771)) (lf 1116998273120780440) (lf 68725987057755) (lf 3277117)) (node (lf 53330676293663) (lf 34638307647519) (lf 13208400238163494748198) (lf 3375481))) (node (node (node (lf 13356032135) (lf 15771877406) (lf 13356032135) (lf 13356032135)) (lf 1433763) (lf 128106595147973) (lf 7986667575)) (node (node (lf 14161240211) (lf 138551351017536) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 101553310987325458780586000) (lf 3547567)) (node (lf 33537050976269) (lf 1548349) (lf 139103322218701) (lf 3342663)) (node (lf 106113677910161) (lf 12819226783) (lf 893035) (lf 85771570872336))) (node (node (node (lf 110511187435657) (lf 1335382) (lf 110511187435657) (lf 110511187435657)) (lf 11611185293) (lf 1925327) (lf 2056379)) (node (node (lf 30238650327047) (lf 16913031292) (lf 30238650327047) (lf 30238650327047)) (lf 103366241173668) (lf 14832787653) (lf 3490079)) (node (lf 990895282853224588) (lf 68723570745373) (lf 15101321423) (lf 3342681)) (node (lf 1335331) (lf 106115557171361) (lf 139104127393965) (lf 85772107743256)))) (node (node (node (node (lf 1089541) (lf 10940022812) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 1728707) (lf 958515)) (node (node (lf 87420906365063) (lf 123157382692916) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 1695823) (lf 17248936127)) (node (node (lf 10330320810210796666888) (lf 136354475212896) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 101717107974297) (lf 1549304248956157976) (lf 3391797)) (node (lf 8191210140627843104910) (lf 9298023808194401697964) (lf 1153045214430625952) (lf 3285391))) (node (node (node (lf 4764803079) (lf 10940039198) (lf 4764803079) (lf 4764803079)) (lf 3288653861) (lf 98531217785703672605851654) (lf 137454121795762)) (node (node (lf 6493974569610265067656) (lf 136351656640566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751766673) (lf 14966972559) (lf 1157563659344150720)) (node (lf 120407194837147) (lf 4094124083) (lf 53332555702301) (lf 3408193)) (node (lf 53328528777233) (lf 12953575611) (lf 127008828350631) (lf 3473785))) (node (node (node (lf 1677795335) (lf 12080930868) (lf 1677795335) (lf 1677795335)) (lf 1925307) (lf 128107132035209) (lf 17181909224)) (node (node (lf 29139004465171) (lf 1597526) (lf 29139004465171) (lf 29139004465171)) (lf 6863008549520194945170) (lf 123709085556937) (lf 3326217)) (node (lf 103914654638235) (lf 33539064504349) (lf 14832738461) (lf 3162443)) (node (lf 106113677893785) (lf 11806208975238779502624) (lf 1941739) (lf 100065222246416))) (node (node (node (lf 1155085) (lf 1335396) (lf 1155085) (lf 1155085)) (lf 8707709976289488437388) (lf 5436448837) (lf 68727731888189)) (node (node (lf 87421443301523) (lf 126457259802696) (lf 87421443301523) (lf 87421443301523)) (lf 11437512784544503578662) (lf 14765670596) (lf 3227943)) (node (lf 86441664369572614550765582) (lf 106115557187741) (lf 14966972575) (lf 3342687)) (node (lf 811043) (lf 141300197728417) (lf 7449927759) (lf 98966247473176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1351717) (lf 9445602264933595545760) (lf 131407143362735)) (node (node (lf 95118293082253) (lf 1925283) (lf 95118293082253) (lf 95118293082253)) (lf 4228243495) (lf 7315496973) (lf 14020088513050138345532)) (node (node (lf 100615985488019) (lf 15033172054) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091763) (lf 103367511432038389123694614) (lf 3506473)) (node (lf 105014166282383) (lf 106115557138605) (lf 6510321745) (lf 3539297))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 6912532487) (lf 13758963909) (lf 1007667)) (node (node (lf 113810124955783) (lf 136351522422836) (lf 113810124955783) (lf 113810124955783)) (lf 4362477615) (lf 7449731143) (lf 137454927200446)) (node (node (lf 87971199107208) (lf 16643981412) (lf 87971199107208) (lf 87971199107208)) (lf 106115288703129) (lf 16846135515) (lf 3359031)) (node (lf 18144022470673) (lf 1564735) (lf 13134604257418382426180) (lf 3457393))) (node (node (node (lf 10134560903) (lf 13087522846) (lf 10134560903) (lf 10134560903)) (lf 162730942447624) (lf 927851487757353094) (lf 8389566517)) (node (node (lf 7674638256168252833928) (lf 12885606464) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 53331750412305) (lf 3260675)) (node (lf 981871590655615122) (lf 12685107355) (lf 139103322218715) (lf 3547567)) (node (lf 88521357631641) (lf 12953575583) (lf 1071984270166769830) (lf 3416479))) (node (node (node (lf 79791760533807327459983364) (lf 548899) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094009381) (lf 1044949476249731208) (lf 2056315)) (node (node (lf 1237015) (lf 15435874371) (lf 1237015) (lf 1237015)) (lf 11363716799950764785684) (lf 1008921229322158224) (lf 3178773)) (node (lf 121506840682637) (lf 68723839311925) (lf 53332690001999) (lf 3293521)) (node (lf 106113677861009) (lf 1441187618913386528) (lf 8389501029) (lf 9664380944)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 6778429477) (lf 1597507) (lf 7449976881)) (node (node (lf 112711552835717) (lf 16912769148) (lf 112711552835717) (lf 112711552835717)) (lf 12819243183) (lf 14027432077) (lf 1153060609606910172)) (node (node (lf 819738705199775878) (lf 1925206) (lf 819738705199775878) (lf 819738705199775878)) (lf 101717107859607) (lf 8120885321) (lf 3244331)) (node (lf 122606218076303) (lf 139101174472877) (lf 123710025212065) (lf 3457381))) (node (node (node (lf 13221568645) (lf 10469802012) (lf 13221568645) (lf 13221568645)) (lf 100617059360903) (lf 918844288368394372) (lf 111830139851395718072385586)) (node (node (lf 1187857) (lf 13087719478) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 14966989007) (lf 17249018081)) (node (node (lf 101165808427144) (lf 136354877866086) (lf 101165808427144) (lf 101165808427144)) (lf 864792845495992472) (lf 16846119067) (lf 3522871)) (node (lf 35736342749209) (lf 35738356211743) (lf 1892455) (lf 3359091))) (node (node (node (lf 11208351879) (lf 10604019742) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 40136939708425) (lf 8121147447)) (node (node (lf 10403111059) (lf 12885778496) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 53331750363153) (lf 3416479)) (node (lf 1286173) (lf 12550824091) (lf 15101305037) (lf 3342661)) (node (lf 88521357598865) (lf 105015642808479) (lf 15638249672) (lf 3539325))) (node (node (node (lf 84122371432581) (lf 13422362659) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 1794253) (lf 16980599003)) (node (node (lf 30238247673863) (lf 16643981379) (lf 30238247673863) (lf 30238247673863)) (lf 846777897163571364) (lf 5839151123) (lf 3522841)) (node (lf 990895282853224602) (lf 33538661785629) (lf 12913148743045081579550) (lf 3490135)) (node (lf 7084274890716363292816) (lf 106115691389089) (lf 8389500973) (lf 15771762704)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 99517413499013) (lf 811075) (lf 202317387923504)) (node (node (lf 17043571204103) (lf 13087703092) (lf 17043571204103) (lf 17043571204103)) (lf 11745419407) (lf 15906611405) (lf 1153060608667254972)) (node (node (lf 1677910025) (lf 126458870415456) (lf 1677910025) (lf 1677910025)) (lf 855785096552431766) (lf 6510157849) (lf 3391789)) (node (lf 7010483411371519295630) (lf 139100905971869) (lf 1013431976714698912) (lf 3424615))) (node (node (node (lf 882795696314450053) (lf 136349911810076) (lf 882795696314450053) (lf 882795696314450053)) (lf 819750800901554310) (lf 56630687948871) (lf 1859795)) (node (node (lf 114908697043081) (lf 12214632502) (lf 114908697043081) (lf 114908697043081)) (lf 401425) (lf 16040714439) (lf 141304224751809)) (node (node (lf 50029859676187) (lf 16912449643) (lf 50029859676187) (lf 50029859676187)) (lf 1116998273120764056) (lf 53332555816989) (lf 3277119)) (node (lf 35736342732825) (lf 11732412989545260630046) (lf 13208400242012120989734) (lf 3408249))) (node (node (node (lf 7305658333200028598407) (lf 136350046027806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532079) (lf 110514274869385) (lf 2039929)) (node (node (lf 945853788618670227) (lf 13422362691) (lf 945853788618670227) (lf 945853788618670227)) (lf 12148170899) (lf 123709085573321) (lf 3383707)) (node (lf 85837127663781805736280084) (lf 35738222026805) (lf 123709890863261) (lf 3375433)) (node (lf 123705863954577) (lf 7084410014100092207262) (lf 909419) (lf 86871082516496))) (node (node (node (lf 900799099506311300) (lf 15033172003) (lf 900799099506311300) (lf 900799099506311300)) (lf 15906218149) (lf 1925339) (lf 16846119099)) (node (node (lf 47832447049751) (lf 13422477384) (lf 47832447049751) (lf 47832447049751)) (lf 103366442524836) (lf 14765670596) (lf 3522847)) (node (lf 1302559) (lf 95507501207548606221221916) (lf 123710025097375) (lf 3490139)) (node (lf 303139) (lf 141300197728441) (lf 138554371817676) (lf 86871619387416)))) (node (node (node (node (lf 1409359877) (lf 98966515908636) (lf 1409359877) (lf 1409359877)) (lf 3691372583) (lf 1859779) (lf 1007735)) (node (node (lf 113809185431687) (lf 12080414772) (lf 113809185431687) (lf 113809185431687)) (lf 8781505959783715618958) (lf 5436465223) (lf 140754267521246)) (node (node (lf 88520954929289) (lf 138553498501216) (lf 88520954929289) (lf 88520954929289)) (lf 136901614297269) (lf 1794139) (lf 3424565)) (node (lf 8191210140627843072142) (lf 9298023808194401697948) (lf 1859683) (lf 3342703))) (node (node (node (lf 2617434119) (lf 98966650126366) (lf 2617434119) (lf 2617434119)) (lf 1333091880531165192) (lf 127007486189767) (lf 8389599349)) (node (node (lf 7674566190327676371080) (lf 138550679928886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 105564995961004) (lf 16040714383) (lf 3162371)) (node (lf 102814874558611) (lf 8254906427) (lf 68725987057693) (lf 3440961)) (node (lf 53330676293661) (lf 106115691372719) (lf 131407143297191) (lf 3539321))) (node (node (node (lf 1677795333) (lf 12214255651) (lf 1677795333) (lf 1677795333)) (lf 1053944579064430754) (lf 1044949476249747652) (lf 140754200363192)) (node (node (lf 29139004497941) (lf 15033172035) (lf 29139004497941) (lf 29139004497941)) (lf 1482805) (lf 114912724066449) (lf 3178765)) (node (lf 121506840682651) (lf 68723570860085) (lf 16980353181) (lf 3195211)) (node (lf 123705863938201) (lf 1441187619047702576) (lf 1958123) (lf 105562780467216))) (node (node (node (lf 24740957921293) (lf 15435874339) (lf 24740957921293) (lf 24740957921293)) (lf 1433647) (lf 6241787981) (lf 68726792364093)) (node (node (lf 100615582834835) (lf 13422649416) (lf 100615582834835) (lf 100615582834835)) (lf 11437512784544503578646) (lf 1802436) (lf 3375401)) (node (lf 105014166282395) (lf 139101174472891) (lf 1008928926708908190) (lf 3408225)) (node (lf 1351843) (lf 141300197695665) (lf 7449927727) (lf 100065759117336))))) (node (node (node (node (node (lf 1106053) (lf 10201251864) (lf 1106053) (lf 1106053)) (lf 3557138469) (lf 9445602264933595480224) (lf 16040714415)) (node (node (lf 112710479126669) (lf 16643981347) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 14027432133) (lf 114852565098911132447113276)) (node (node (lf 100615985488007) (lf 819286) (lf 100615985488007) (lf 100615985488007)) (lf 101717107957927) (lf 6510272585) (lf 3522857)) (node (lf 87421577519247) (lf 106115557138589) (lf 6510321697) (lf 3375461))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 112713432342661) (lf 811091)) (node (node (lf 113811198828687) (lf 138550545711156) (lf 113811198828687) (lf 113811198828687)) (lf 3288719377) (lf 7449862223) (lf 17249050873)) (node (node (lf 101165808427158) (lf 16912449636) (lf 101165808427158) (lf 101165808427158)) (lf 136902151184565) (lf 14832853147) (lf 3408183)) (node (lf 35736342749213) (lf 35738356244535) (lf 13134604257418382426148) (lf 3482023))) (node (node (node (lf 11208302727) (lf 109961766567966) (lf 11208302727) (lf 11208302727)) (lf 162730942431240) (lf 1035941177349128326) (lf 7852564533)) (node (node (lf 1204243) (lf 123158187999296) (lf 1204243) (lf 1204243)) (lf 3691421747) (lf 6510223437) (lf 3293443)) (node (lf 981886983952629915) (lf 16845873339) (lf 123709890977949) (lf 3178821)) (node (lf 88521357631633) (lf 105015911309471) (lf 1071983720075411622) (lf 3441021))) (node (node (node (lf 84122371432583) (lf 1597475) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 647245) (lf 8389615707)) (node (node (lf 30238247673875) (lf 15436636262) (lf 30238247673875) (lf 30238247673875)) (lf 11363716796102272647188) (lf 1008921229187940496) (lf 3277079)) (node (lf 121508719763613) (lf 35738221912093) (lf 53332690001951) (lf 3359063)) (node (lf 123705863905425) (lf 106115691421881) (lf 7315693645) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 10201423896) (lf 1204359) (lf 1204359)) (lf 6778298373) (lf 565315) (lf 202317522370640)) (node (node (lf 112711552966797) (lf 100067638165556) (lf 112711552966797) (lf 112711552966797)) (lf 11879702671) (lf 14832738501) (lf 1153060609606910140)) (node (node (lf 819742003801809030) (lf 16643981398) (lf 819742003801809030) (lf 819742003801809030)) (lf 855785096552530086) (lf 5839069209) (lf 3260715)) (node (lf 105014031999119) (lf 139101174472861) (lf 123709890896033) (lf 3539301))) (node (node (node (lf 11074117765) (lf 126454307012636) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 1630279) (lf 2056419)) (node (node (lf 82209907429036952849072136) (lf 109963377180726) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4362477613) (lf 16040730831) (lf 17249018049)) (node (node (lf 1269787) (lf 138553901154406) (lf 1269787) (lf 1269787)) (lf 1116998273120780468) (lf 9224371956933029675162) (lf 3391803)) (node (lf 35736342749201) (lf 35738356146207) (lf 13208400242012121219142) (lf 3391859))) (node (node (node (lf 11208417415) (lf 126454441230366) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 5436416009) (lf 7986798679)) (node (node (lf 14161207443) (lf 15772155968) (lf 14161207443) (lf 14161207443)) (lf 3691405331) (lf 5436416017) (lf 3482023)) (node (lf 51129237069845) (lf 16845856923) (lf 16980386013) (lf 3227975)) (node (lf 106113677910169) (lf 12819292335) (lf 16644907208) (lf 3383707))) (node (node (node (lf 110510650499205) (lf 13423108168) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 1925325) (lf 16980598971)) (node (node (lf 47832447000599) (lf 16644595832) (lf 47832447000599) (lf 47832447000599)) (lf 103366442524850) (lf 1794259) (lf 3490077)) (node (lf 8117414157133615939724) (lf 68723570810925) (lf 15101321435) (lf 3539287)) (node (lf 8265006124671624773776) (lf 106115691323553) (lf 68726792429645) (lf 136349106503696)))) (node (node (node (node (lf 1597587) (lf 86871887822876) (lf 1597587) (lf 1597587)) (lf 94569074278532) (lf 1614019) (lf 974965)) (node (node (lf 25840603766799) (lf 109963242962996) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 15906480269) (lf 17249034479)) (node (node (lf 18143619751945) (lf 15033262176) (lf 18143619751945) (lf 18143619751945)) (lf 855784546461073558) (lf 8120967193) (lf 3522861)) (node (lf 8191075032088930599054) (lf 139100905906333) (lf 1153045214564941984) (lf 3457383))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 1035927981531652258) (lf 56630687883271) (lf 1859763)) (node (node (lf 114910844559501) (lf 126456051843126) (lf 114910844559501) (lf 114910844559501)) (lf 4362477585) (lf 13893165199) (lf 141304224555201)) (node (node (lf 87421711769747) (lf 16913358972) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 68725718605853) (lf 3350935)) (node (lf 53328528777241) (lf 106115691405495) (lf 131407277777063) (lf 3424633))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 128106595147913) (lf 206716307161204)) (node (node (lf 15944596496403) (lf 13423370312) (lf 15944596496403) (lf 15944596496403)) (lf 12550856883) (lf 114912858284177) (lf 3178761)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 139103322218653) (lf 3408201)) (node (lf 123708011454623) (lf 1581121) (lf 876643) (lf 10939924496))) (node (node (node (lf 900803498022609030) (lf 15033720928) (lf 900803498022609030) (lf 900803498022609030)) (lf 15906349229) (lf 1053962173398220994) (lf 2072701)) (node (node (lf 47832446984199) (lf 123158724870216) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 1802450) (lf 3178789)) (node (lf 86440483642843358226989070) (lf 95509714816837451367415836) (lf 15101321375) (lf 3178845)) (node (lf 319523) (lf 106115557105825) (lf 130307833036972) (lf 10200834072)))) (node (node (node (node (lf 2483101701) (lf 100066027552796) (lf 2483101701) (lf 2483101701)) (lf 6912598055) (lf 1613893) (lf 974947)) (node (node (lf 96217938927759) (lf 126455917625396) (lf 96217938927759) (lf 96217938927759)) (lf 1450033) (lf 6376005711) (lf 140754267521214)) (node (node (lf 101715631349911) (lf 15435874404) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719513) (lf 104576584825608357357961242) (lf 3473717)) (node (lf 8191210140077751713934) (lf 9298023808194401632412) (lf 6913040483) (lf 3375473))) (node (node (node (lf 4764917767) (lf 100066161770526) (lf 4764917767) (lf 4764917767)) (lf 162730942447652) (lf 113812943986823) (lf 8121131109)) (node (node (lf 7674638247921714299016) (lf 12885450816) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318457409680) (lf 8781650092566125265038) (lf 3187075)) (node (lf 120409073885339) (lf 94905178124558541550665754) (lf 68725718491165) (lf 3473729)) (node (lf 35736342700049) (lf 12953575607) (lf 1071984270166999238) (lf 3187075))) (node (node (node (lf 1677860873) (lf 12215148598) (lf 1677860873) (lf 1677860873)) (lf 1417261) (lf 936859236700815496) (lf 17181909176)) (node (node (lf 29138736029701) (lf 15033983072) (lf 29138736029701) (lf 29138736029701)) (lf 33538661720085) (lf 123709085556881) (lf 3440913)) (node (lf 103914386186381) (lf 68723570860061) (lf 9298167940976811278492) (lf 3244363)) (node (lf 106113677893777) (lf 1441187619047702560) (lf 1925347) (lf 9664225296))) (node (node (node (lf 42333143965709) (lf 15436374118) (lf 42333143965709) (lf 42333143965709)) (lf 3288719399) (lf 6241755205) (lf 14020088513050675347548)) (node (node (lf 87421443301511) (lf 15772221512) (lf 87421443301511) (lf 87421443301511)) (lf 11437512780695877238806) (lf 6376054855) (lf 3408169)) (node (lf 122606352326811) (lf 103916399665309) (lf 1843297) (lf 3473761)) (node (lf 1368227) (lf 141300197630113) (lf 13503516619794991923246) (lf 105563317338136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24ee0d383ad07bd 0x24f645885091165 0xd8c349855d1069 0xe4417a493f86a6) (w 0xb441884941842a 0x9c413981689287 0xeec1e1825c928b 0x1ac0388018928f)) (q (w 0x252e358859a9293 0x1e843c4c7c50f11 0x253e19282ee929b 0xbfa4a8c7cf0ecd) (w 0x1c924a9c5b30c52 0x1f143e149558f9e 0x256610e82fa92af 0x1a72054c29b0151))) (q (q (w 0xd140a5495b8c62 0x13da4aec16b02e6 0x2586346895f8c62 0x3d44b1c2c705f9) (w 0x3ec07f801892cb 0x25a621484f892cf 0x255c3d0496b8c62 0x25be06e82e492db)) (q (w 0x229c4b8c6a712c1 0x1acc4634973914a 0x1ae446949758d6a 0x215a4bbc975123a) (w 0x25e648e88d303ae 0xee61dc83c104b9 0x1a421e0c59f0b5d 0x23424bdc66b0d56)))) (q (q (q (w 0x25f648d885503ae 0x234a4bfc7c50e75 0x212a4c0c6af0d4e 0x1a424c1c1e9039e) (w 0xe244bd49858cd6 0x1b543d6862c930f 0x26262e486608f5b 0x15dc4c5c6b10b2d)) (q (w 0xe4c348498d83ae 0x196a4c7c6a90cd6 0x264e2e489918d4e 0x245447b891d1236) (w 0x1c763dc871c932b 0x260449c86ab11a1 0x26664aa8718932f 0x1e024cdc3d10621))) (q (q (w 0x26763a087818f06 0xf6c4cfc97f0e35 0x109427a49a185c2 0x2696335868e9347) (w 0x26124d3c7cf0e71 0x255439c49a98d52 0x1cf438e82e89357 0x26864d083db0c36)) (q (w 0xbea4d6c42509f9 0xb1c17349af8e4a 0xba430d82e09363 0x1e443e7879e85c3) (w 0x26ce36886ee85d3 0x11a438887790ec1 0xb5417749b58492 0x73c1e28408936f))))) (q (q (q (q (w 0x92436587129373 0x1c6c3e287b48e27 0x26f61e2819c9377 0x1a424dfc6290b51) (w 0x19bc12e49c1872a 0x27160e281249387 0x11da4e3c55d09ed 0x118a4e4c54b0ab6)) (q (w 0x9724e5c461090e 0x1f1438d49cd84d6 0x22244778018939f 0x27462ad84fc91df) (w 0xe5417749d3884a 0xf261e4825c93ab 0x22424ebc99f07c9 0x23124ecc89b03d2))) (q (q (w 0x212a4edc90503d2 0x1a524eec1dd038a 0x1ee43db49df8bc6 0x195c4f0c73d0f6f) (w 0x7442a7859693c7 0x279e0ee812493cb 0x1e424f4c26f04b9 0x27b63c389eb8f9e)) (q (w 0x9224f7c66d0a5d 0x153c4d447118e22 0x7442bb859893e3 0x27d6293859693e7) (w 0x1e9432b86cf0f75 0x27062ab89c08d9f 0x12cc290848f08ed 0x26f24fbc5990b36)))) (q (q (q (w 0x624dec1d70aee 0x2122422c83b108a 0x259e43988db12ce 0x23d24eac2d113a9) (w 0x26ac1ef49f9887a 0x1c7638e87c693f7 0x1f1a4e4c9c909ed 0x123c27c49fd8f72)) (q (w 0xacc4eb82e093ff 0x10642224a01841a 0x2312501c053088b 0x2312502ca010d5e) (w 0xdc41b189110d6a 0x281c5028906940f 0x6dc32d889901ba 0x119401582f2940b))) (q (q (w 0x13f42ac8489073e 0x13c423b8019084a 0x18ea503c63909de 0x6423b82d50a4a) (w 0x13e427b8429084a 0x92c12a8a07940e 0x2814193831d046a 0x198448681ff029a)) (q (w 0x13bc4e98476940b 0x28144148a099392 0x14544fc8a03121a 0x16ec2dc80530832) (w 0x119424484fc93f3 0x13c423b8949084a 0x1494352494989de 0x13dc21284770a42)))))) (q (q (q (q (q (w 0x149620c894909f2 0xf924a4c0730249 0xa4c2924a058566 0x7fc3308323046a) (w 0x10f42de85b900a6 0x282e48689f9100e 0x1622506c1a107c9 0x1e8430a4a0f8376)) (q (w 0x132c15985e51423 0xd94171871b0d9a 0x2444483820d0c8e 0x231444c82c70d4e) (w 0xc8c19583291162 0x23d440386610cb6 0x285639d8a049427 0x1ff250bc7c30d9a))) (q (q (w 0x223a50cc7fb063a 0x286650c83230652 0x1bfc50dc2b3047d 0x2876171871b0d9a) (w 0x16e44fc8a0b1425 0x25fe4bf87c293f3 0x282e38d87c50dfd 0xf92509c20d1439)) (q (w 0x17943404a1d856e 0x1c043dc873c943f 0x7fc21e85249443 0x23e2292c5bd0b72) (w 0x240c1b286451426 0xa4c292821b0d4e 0x14c0ff823504ae 0xc8c4fc85070cb6)))) (q (q (q (w 0x22bc16385b90cc2 0x8d412b82930a4a 0x198402981ff0646 0x230c4fc85070b72) (w 0x95c1498525112e 0xcac1918329046a 0x27e4283805303fe 0x1c22292c5b90cc2)) (q (w 0xcb433045bd8f7e 0xb741eb85250b72 0x2896106880a9447 0x202a513ca131015) (w 0x124427e4a298c8e 0x1574277869308ee 0x20543f9866f1392 0x20441a9836506c6))) (q (q (w 0x10942ac84fc9457 0x9242de86dc945b 0xa8415882a90102 0x1cec37783e502ae) (w 0x1f2c09786cd0da2 0xe8c34183510f86 0xf5c0a6853d037a 0x27443f94081866e)) (q (w 0x6c51688150102 0x1fdc31884f10032 0x109423c82dd101e 0x6c339863a8037) (w 0x18ea00dca2b1452 0x6c23b84ef0cea 0x28a45158a270c4a 0x288c117830704ba))))) (q (q (q (q (w 0x14c10d81ff0832 0x20442dc86610b76 0x141c2928805087a 0x18ea00dc9f90a16) (w 0x8f2040c4ef0ce2 0x1b3413d86ff053e 0x11943e180570056 0x12542448683073a)) (q (w 0x205427e85310ab6 0x13c400c8a2d011a 0xf5c513862509f2 0x1094512824f05ba) (w 0xc1c04084771452 0x198410d81ff046a 0x11da040c24b1022 0x18c427786930be6))) (q (q (w 0x20543f989c90aba 0x2041a9836506c6 0x16e402984190036 0x201421e88110b76) (w 0x27e428585070a4a 0x6c184832c8037 0x14942dc866105ba 0x2824503401b87ae)) (q (w 0x20611a824b04aa 0x6c50c87fb05ee 0x14c0ff841907ae 0x20442dc86610b76) (w 0x141c2928805087a 0x1ffa00dc9f90a16 0x196c292801b0d5e 0x6e2dc89f90a16)))) (q (q (q (w 0x7fc193831d0101 0xe9435240818cc2 0x55e0d987f4811b 0x1f4211ec66b0d39) (w 0x1ec4360430780c2 0x972184c0050e1a 0x1ee438045258726 0xe061c085248b7b)) (q (w 0x1a02292c2c705c5 0x1ec43af46758f86 0x1b7631185a68da3 0xbea377c2d105e1) (w 0xe5c12e4701858e 0x8342d443838706 0x1b2636586c8872f 0x18ea365c2d501a9))) (q (q (w 0x1e0c3b649c985ae 0x274603784648edb 0x9724fcc20d047d 0x28644a14a0785ae) (w 0x22d2504c7fd0ff6 0x267c1ef4a238bca 0x241a514c2e5144f 0x16e432d4a2b8bca)) (q (w 0x25963298964945b 0x972517c2b307c5 0x25fc3404a318ce6 0xd9432283e51467) (w 0x28de2f68680946b 0x1bb233ac6cd0ce9 0x179451a46ed8da6 0x1b040024a358566))))))) (q (q (q (q (q (q (w 0x1b544d746c18d86 0x26be09c81988d87 0x1e7251cc5e511f1 0x28ee1b483590e26) (w 0x7fc1178a070621 0x28f616882ec940f 0x1cb2383c6d30e0d 0x1b4c391472d8da6)) (q (w 0xc2618482488e47 0x922377c31d0ddd 0x188c2d2470d8e1a 0x1d7e3af8468947f) (w 0x972520c37904b9 0x1a22521c39106fe 0x1e9c3d24a4592fe 0x249a3bfc77f0f4b))) (q (q (w 0x4ec2974a478d4e 0x292e33885791493 0x1bfa526c2b313f1 0x1b4c3d54a4f8f12) (w 0xbba369c7430c2a 0x34416d4a5184e2 0x28f618e8a3c85b7 0x12529c31d1285)) (q (w 0xf9235ec6bf0d7a 0x1e9c38146bf8e76 0x295e1df869e94ab 0x1a92518c5e11461) (w 0xeb41804a598af2 0x19ac34f4a5b8ca6 0xc0431082f894bb 0x231419088b085f3)))) (q (q (q (w 0x20fe075883e8603 0xbfa3b3c9a70ecd 0x14c427b49a7858e 0x106421e808094bf) (w 0x2062dd85b900a6 0xbfa2ddc3d10d49 0x1c0236ac6d50e4a 0x4dc0b6472593f6)) (q (w 0x2986312868293f7 0x1b3438d87c305ca 0x13c416c863a8d9b 0x1f0e09b80d48e37) (w 0x1a92531c4f105b2 0x190c44e4a658796 0x29a603680bc94cf 0x1bf2535c3230cc1))) (q (q (w 0x4ec0b64a6d8f9e 0x29c615887f094df 0xb8a539c3ad0e01 0x179433f4a27944e) (w 0x29de14a80ba94eb 0xe6a53cc08314d1 0x19cc532439b868a 0x1a043d387c894cb)) (q (w 0x284c52686250e06 0x1c0e2f283650c8a 0x290253dc3290cc1 0x8bc1778a41870a) (w 0x29fe138839e94fb 0xe761ce824f0745 0x14c11ac1ff0469 0x2a064cc82e48747))))) (q (q (q (q (w 0x2a0e1f189ab05f1 0x13f2381c7031225 0x1c0c44d4a85883e 0x8fa543c91d0436) (w 0x29ec5434a898e0e 0x1abc46386a70b72 0x16e651686ad0036 0x2a1e482850f11ed)) (q (w 0x1ab42dc8809087a 0x1c0a2dcc01b145a 0x231c353891d0436 0x6c51686ad0d5e) (w 0xdac0da83e48e07 0x226c0408a029517 0x6c48c85b90e06 0x1692040ca2d0d5a))) (q (q (w 0x40418845b98c3e 0x18a42d347038646 0x1982516c2e71407 0x18c1224a8d8656) (w 0x101415c8a40951f 0xaec4a34a918812 0x66a549c4050816 0x4d44da4a95814e)) (q (w 0x1ae432f41338266 0x240038108952f 0x2a6e04281729533 0xafa54ec60304b9) (w 0x10141488a9f84da 0x27f43c54aa18812 0x2a8e16882ee93fb 0x2a96205826b05e9)))) (q (q (q (w 0x1f8e031805f0fc5 0x2a9e1c489371481 0xdee1bd838b04b9 0x1e8a554c5770d41) (w 0x16c43ca86110f72 0x2aae023812a8f2b 0x2ab6096802b05e1 0xdea557c94d0c21)) (q (w 0x2ac6204840b077a 0x166a559c6230b5d 0x2ade2a98ab589b6 0x1a3a3c5c7b90f15) (w 0x1e9c3cb47b98bc6 0xbbc13882168f2f 0x29b43c8427185e2 0x29b622485cc8f23))) (q (q (w 0x7fc14581030471 0x4b255cc30f0622 0x27f43434abb80e2 0x1e9c3c64abd8b56) (w 0x2afe29884fc8f1b 0xbc4177834114fd 0x2b06145840894ff 0xc3a561c09f0539)) (q (w 0xedc12e4ac5845e 0x2b2609c8350958f 0xbd2565c3bf061d 0x1a3c49b4acd8056) (w 0x273614689cc959f 0x2732568c0490b85 0x102c17782f505a6 0x19fc4b6861495a7)))))) (q (q (q (q (q (w 0x1b26364800495ab 0x5540ac807d0265 0x2b041874ad7834a 0x8cc1894ac1877a) (w 0x2b6e15a87ee95b3 0x30a56ec4e10185 0xf3c1e44adf8136 0x2b8612a839e8793)) (q (w 0xc3a571c5f90d3d 0xf3c34f8ae5852e 0xa4c1894ae78cd6 0x16c2574c2d11286) (w 0x29441784aeb8b3e 0x24003811094a3 0x2bbe15a87dc95db 0x1d0a578c5f90d49))) (q (q (w 0x133c30a47438e8a 0x2bd61e4894295e7 0x16ca57bc02f02e5 0x193c2188af98b3e) (w 0x2bf615a87d095f7 0x12fa4a1c3bf1285 0x2b9c1c04aff8142 0xad43f84ae785a2)) (q (w 0x11c02680ba9603 0x2c16332863a9607 0x1fa2583c50f1201 0x3c0854b09856a) (w 0x13c187410b821e 0x2c2e26787d0821f 0x28c2586c54f09ed 0xdf412e4b0f8522)))) (q (q (q (w 0x9541d04b11871a 0xa4452e43a18496 0x18cc34f4b139622 0xefc2048ac10522) (w 0x101454f8408962b 0x13e258ac3bf162a 0x29141f04b17805a 0x1d1437a43e18bca)) (q (w 0x2c6608081268deb 0x2c6e45e836b103d 0x2c76481836b104d 0x1b4623486d10e91) (w 0x18e42488a510bed 0x153c27b84fd12c2 0x2c863a183e2963f 0x153c58f85db12c1))) (q (q (w 0xb44080899a963f 0x9741e586a09337 0x176c3474b239462 0x10141778ad30c66) (w 0xb540884ad38712 0x9cc10b4b2585a2 0x12f4054402f805e 0xbe0fe802e8153)) (q (w 0x111a11bc1ff046d 0x177430444478832 0x107620e85a08c13 0x8e2216c4170859) (w 0x176c2fa423983fe 0x17d62ed85f68b43 0x86210bc1fd042d 0xd3416d421983fa))))) (q (q (q (q (w 0xd3618c894285b7 0x27322fbc31b1335 0x7dc115494383fa 0x10e620884388457) (w 0x108a21dc4110875 0x17542ff4423881e 0x84e0fa82128bff 0x2a8a4cdc6411361)) (q (w 0x76453c49b1863a 0x29e63238396939b 0x27da52dc0f514b5 0x190c55e49f7882e) (w 0xf8632183e0957b 0x121fcc3f91625 0x1b1400246c78d8e 0x1b163848248800b))) (q (q (w 0x922384c70b0491 0x1c5413442498e1e 0x9a638b82688e17 0x11a219fc72f067d) (w 0x1d74234470f8eb6 0x1c5e3b084688e2b 0x147a234c76308d1 0x1ebc316451f8eea)) (q (w 0x1bc63e786f08c5b 0xcfa385c7c50e15 0x1f14316433f8f8a 0x1b863d386e08c5b) (w 0x1baa371c7830dc5 0x1e0c37946eb8f06 0x147e3c1851e8de7 0x1b12134c74504d1)))) (q (q (q (w 0x1efc38746c58f7e 0x1c263e087088e1f 0x1bea38ac7c10e29 0x1ec43a446fb8f62) (w 0x1d163d8874e8e5f 0x922002c79b0009 0x1de43a542498f36 0x1d2e3bc87508e93)) (q (w 0x1b1a3a7c7790ec9 0x1de438b46c78ef2 0x1b6e39b86da8e2f 0x6239bc8eb0031) (w 0x105c00c441b8836 0x1d464338018882f 0x62206c40d0031 0x238c00c44198832))) (q (q (w 0x1d7646b80188eb7 0x623b0c8c10031 0x236c00c476391e6 0x1dd645680188ecb) (w 0x623bcc8e70031 0x237c00c47839006 0x1e9e44a80188f37 0x623d7c7e10031)) (q (w 0x5c23b4019904a 0x1ec64358476802f 0x11da006c00d08ed 0x22143d840138026) (w 0x1cde442873688ef 0xb6a20ec2030839 0x7cc3a842db8402 0x1036434840c8ea3)))))))) (q (q (q (q (q (q (q (w 0x1d723adc87b0eb5 0x218c3b0475d90de 0x1d8e44687628ec3 0x1dd23b2c8730ec9) (w 0x21fc3bc477590be 0x1e0e3fc87828ef3 0x1e9a3cdc8770f35 0x1f5c3d747a790b6)) (q (w 0x6640d80188f5f 0x284a3d8ca070629 0xfa41fc47bf8c8e 0x1f061068a2c87f3) (w 0xf6a3e2c9e307c9 0x1f3e1d689651356 0xb8a3ebc20d0b55 0x106a3f0c20d137e))) (q (q (w 0x13dc27e84f10852 0x20da412c54f1007 0xc2242fc36306ca 0x82c431c2cb0592) (w 0x85a433c2e105ca 0x21ae1788a510056 0x191c4e787890fc1 0x4c00b88ee8fc3)) (q (w 0x169a44ac933001a 0x188c39d88ad8f12 0x8342f28a3507ca 0x3f420b48c18c8e) (w 0x3f447748d78206 0x280c17148db8206 0x1f1c391878b11bf 0x8342f286810f9a)))) (q (q (q (w 0x3d417e48e38c8a 0x190c50f48e7875a 0x15bc2b9801291d7 0x26fe13b869091e7) (w 0x124431889e38bea 0x258427b84fd1407 0xbba509c54f140f 0x18cc3398a51073e)) (q (w 0x195c4dd82e4943f 0xf2418849bb858e 0x27864f083de945b 0x195a51ac3630f89) (w 0x179457949e193c2 0x15a438b4af3856e 0x10642304b138ad6 0x2c9e07e810311ae))) (q (q (w 0x2ca61b2836b1039 0x249a4f1c9e30d19 0x2cb631e8b2b8c7e 0x13dc597c4f1082d) (w 0xd8c3e74b3189fa 0x40c07e87a68f9f 0x2c3e1368b0e9667 0x188c38f878d0b4d)) (q (w 0x83432388e305c6 0xf0c2044b358bca 0xb8a1fccb1107f2 0xaec56349d793ae) (w 0x2b1e20584050572 0x2c4415c83bd0811 0x13740624b37958e 0xfe61fc84049673))))) (q (q (q (q (w 0x230615983651181 0x189459a4b3b8382 0x2c0c18948e391c6 0x2cf61a983e49607) (w 0x83c3a3c7470845 0x130c2d385a50e1e 0x188c33385390996 0x1e9447586890c2a)) (q (w 0x1cec39f878912ae 0xacc2f2864307ca 0xbd40178172967f 0x169c311867e9683) (w 0x2d0e321878912ae 0x2cfa5a2c2750be9 0x12545a24b478382 0x1a4413789c29693))) (q (q (w 0x89418449c38d2a 0x19ac3504b4b843e 0x1a4431982ee969b 0xaec15c825c969f) (w 0x2d4e07386c096a3 0x2d5626184c708d1 0x2b225abc22315d5 0x17543084ac985a6)) (q (w 0x7d411f4b598ba6 0x2d443f74b5b83ee 0x1b225aec8891266 0xbf25afc05d00b6) (w 0x1c4c36482cd01ce 0x83c1048221043a 0xbf25b0c247048a 0x39e0738b63859e)))) (q (q (q (w 0x39e0738b5f16c1 0x17d25afca550f75 0x2840604b61892a 0xddc124873296cb) (w 0x1cce135821686ef 0x16ca5b3c0330859 0x2dae2cf8b698446 0x1a425b6c43f08bd)) (q (w 0x15644d14b6f892a 0x4c00b876096e3 0x88417f4b73801a 0x20c03780c496eb) (w 0x2de63558b4c96ef 0x101a56fc06915bd 0xc641884b7b878a 0x2dfe2d3887896fb))) (q (q (w 0x2d4a5c0c1f503f6 0x1bd40bc40ed81da 0x2e0e2f285a496a7 0x103c20a88e111e2) (w 0x17643408934970b 0x1cc41ba4b878ba6 0x1cc61df840086eb 0x10b25c4c3a5080d)) (q (w 0x19fa5c5c4930062 0x19a43414b8d8bb2 0x13da5c8c35f171f 0x5cc01782f30c72) (w 0x2ddc56f88ee9727 0x2dde28b890e95bf 0xcca5cac6ab1349 0x2e5e17a82f305a2)))))) (q (q (q (q (q (w 0x16aa5bdc1c916f5 0x1b243a64b99804e 0x2e6e20780270846 0x2e76168831905dd) (w 0x2d325cfc3cd1585 0x175c2d34ba187a2 0x2e9614082fa9747 0x90a5c6c5d31719)) (q (w 0x1a225d3c1f703ea 0xd645c74ba984c2 0x2eae51f867e971f 0x16ca5d6c5ef08f6) (w 0x9fc5754baf807e 0x1e343dd4bb18506 0x2ed61c48b9c9767 0x108a01ec03d175d))) (q (q (w 0x167c2d24baf88f6 0x2e661078b98976f 0x2e8a57cc64915f1 0x28fc3404ba38ba6) (w 0x2df61688b7c947f 0x90a5dcc033082d 0x4c3ad4bbb804a 0x2ea25dec00d002e)) (q (w 0x1aec3504ba984c6 0x83c02e8246977f 0x2f0e3248aea9783 0x2a9a5afcb5f048d) (w 0x2ee2553c389111a 0x233c5b94bb983fa 0x2f1610285aa96e7 0x157a5e3c0e905fd)))) (q (q (q (w 0xc5a5e4c4f9091e 0xe9434f4bcb8436 0x2f3e10785a8979b 0x2f4615082a90e21) (w 0x5c00680130ec9 0x71c56f4bd3921a 0xed639a83b495bf 0x1cd61f18a210489)) (q (w 0x1a925eac21d0756 0xb541384bd78c5e 0x19445ab427192d2 0x2f6e3c8824497b3) (w 0x2f76328822316ae 0x2f7e2d386230d0d 0x16ca5f0c9fd0b49 0x19442cf8b57094a))) (q (q (w 0x1d4c21c4be38446 0x13e4247842c97cb 0x2fa60048be789ee 0x1e625f5c00d0859) (w 0x28cc1ef4bed8e5a 0xa861508bd497df 0xf6a361c6c30df9 0x293c2d44a219442)) (q (w 0x88c5ed85b297ab 0x46a5edc59f0ca2 0x1a9c4d24bf18dd6 0x2fd63538b4c97e7) (w 0x1a925fbc5e50c29 0x7f41764bf9896a 0x18cc17842ed8402 0x2ff6193865e97f7))))) (q (q (q (q (w 0x197a5ffc6af16ee 0x19445b44c018d5e 0x30161b58b469807 0x301e179802f02d1) (w 0x2eae3c489571755 0x2cfc2618a3b0bfd 0x18543088223043a 0xbe45c28b8116b2)) (q (w 0x1cfc4aa87890f4a 0x17941f187390e76 0xeb451dc6430566 0x255417e4c0981d2) (w 0x1dfc2c44c0b8e72 0x109c232477f8c2a 0x199c33f442789ba 0x291652283e4981b))) (q (q (w 0x2912607c3690bda 0x190c2f2853d06d6 0x304e03484629823 0x170c2df82970469) (w 0x109e0378426982b 0x2a0a20ec5df0839 0x30661d68c178446 0x8fa60dc2230e69)) (q (w 0xa643044c1d8446 0x30865b78bf2983f 0x5ca3dcc3530f71 0x2b9c4d84c23810e) (w 0x145447a4c25863a 0x30a61e68ac4984f 0xbba615ca4305dd 0x236459f8c2d86a6)))) (q (q (q (w 0xc7416881c11216 0x22c446289071222 0x1a9c6124c2f96ee 0x21cc4868c2f184b) (w 0x3022617cb771162 0x126c5e94c098382 0x13f423484ef084a 0x14c429c853309ee)) (q (w 0x2c82618c90b11b2 0x185438987ab0756 0x242c43885851862 0x66c0b080bc8b0b) (w 0x2f4c2bd84d70142 0xe945c9855b0a96 0x4543f28a3b038e 0x20a4613805700be))) (q (q (w 0x70459f8353180a 0x302442488d91216 0x241c4628c2f1222 0x184411185fe822b) (w 0x1f2438387a5048a 0x2b5433f84c30f9a 0x2f0421185a49477 0x1e8423387070f12)) (q (w 0x1dfc30a856d0f56 0x28ec311866716aa 0x1c4c3a6877b0f3a 0x21c460481150542) (w 0xda42c286430892 0x23644858b3f06b2 0x244448382b30bca 0x23140e08c27185e))))))) (q (q (q (q (q (q (w 0x4544c88b76822b 0x1d0c59e8bf28543 0x2d5c3ca87990bc6 0x19442cf82b308cf) (w 0x39c5f2456d8446 0x25544f585bd0b66 0x1cd439c873d00b6 0x17ec52e83a507c6)) (q (w 0xacc353856d0bf2 0x242411186510b3e 0x30bc08a82a10b92 0x23140e08c270892) (w 0x242c46c887116ee 0x3a442440e7920e 0x2ddc5ff80e6822b 0x106020843881cf))) (q (q (w 0x5ee07483ad02f5 0x19441d5822705f5 0x8a611482fe8543 0xbe2156c2ad07c9) (w 0x17022b6c0e9075a 0x1a02040c5bf0102 0x13542cc458586ca 0x1a7a51dc5750ef7)) (q (w 0x1acc32f4b218c12 0x2d5e4ab88ea967b 0x111a5bbc6ad0cbd 0xe145524b938966) (w 0x13f2552c6b1128e 0xefc1fc4be58a9e 0x2ffe019821687f3 0x4a2568c04715a1)))) (q (q (q (w 0x1a22602c313008e 0x191c1b285e517c2 0xfe635583f897c3 0x4b2604c6ab14b9) (w 0x1ad432f4c2f80da 0x30ce26886149863 0x4aa61ac06b0835 0x19c0e68c3781fe)) (q (w 0x30ee4fe86889873 0x30f609380450259 0x85a61fc429042d 0x1702620c2f114a2) (w 0x2ea00dc5bf0036 0x2b92621c09f0516 0x30fc27e4ae58532 0xb440878a52988b))) (q (q (w 0x311e0278238821f 0x25ea624c4cb0c29 0x100a625c38f0aba 0x190c5c14c4d84de) (w 0x2d442004b838b3e 0x1abc35041d383a6 0x31461028b42989f 0x8e2622cc4505e1)) (q (w 0x7ac59b4c538516 0x31562cf85a6966f 0x60e0c1818b02d5 0x62e1b48ba907c9) (w 0x2ea60fb81f905f5 0x165a62bc36511c5 0x1acc2cb4c598d72 0x317629584f698b7))))) (q (q (q (q (w 0xa6c0ce4c5f8a4e 0x10a427e4c618d46 0x195c5d985a498c7 0x1054207863f18cb) (w 0x31a64708c678bca 0x16fa635c8ed0c9a 0x1dba636c601087a 0x142446c4b5396a6)) (q (w 0x31a44784c6f91ba 0x7740e8814498d3 0x10445a9850498e3 0xadc1f14b538826) (w 0x31ae63588f098e7 0x13f443484291661 0x31d428688d498eb 0x15cc3514c7591b2))) (q (q (w 0x5c006840c98ef 0x31d42a78c6898f3 0x31a6455864d18de 0x31d62cc84b10339) (w 0x49a63dc63909f1 0xe5a63ec147039e 0x19041cbc415081e 0x32063da865698ff)) (q (w 0x321663f8c838f12 0xe3c34a4c8791c2 0x322e30085c69913 0x2da2646c1371045) (w 0x16a25b4c4150822 0x1e245c24c839906 0x32462bb86a2991f 0x2702649c55d0d25)))) (q (q (q (w 0x323442149c18cd6 0x30842bd800c991b 0x93c12a83451646 0x23a44348149028a) (w 0x237264ac66b0d4e 0x122c5f54c978a16 0x166c4128be50aea 0x52c0a481cb0b2e)) (q (w 0x18c4348868d068a 0x21a4359854f09ee 0x159c5a94c9991d2 0x141c46a4c9b81ea) (w 0x13f446c8429193b 0x326446e8c950aba 0x17244724c95881a 0x2a26544878e9933))) (q (q (w 0x1acc33583d31551 0x23b462f8c94993f 0x13642cc4c9598d2 0x328e391878e9943) (w 0x116403a4ca585ce 0x198c09484f90172 0x2e61958403080a 0x2004201c50b11b1)) (q (w 0x153c46e80b9194f 0x34c00483490d6a 0x7a409340b9819a 0x102c14689e89953) (w 0x27a64748869080a 0x27a40ed81cf028d 0x153c46e49e98656 0x27a440084031957)))))) (q (q (q (q (q (w 0x1ad4348868f0172 0x27a624a8bf28173 0x27a64f486a70d21 0xb8a4a4c1cd1291) (w 0xf7c39d89cf041a 0x32b616383630c8e 0x1a82657c32905dd 0xeb442186a70af6)) (q (w 0x32b44494cb1874a 0x208c0de88e1195e 0x32b628588010aba 0x32360d981bd1919) (w 0x32ac65880d11959 0x326a655c0d309ee 0x32ac00b4c9b8ca6 0x2e445f88d913d2))) (q (q (w 0xcac32f40b991d2 0x2e633580b893d3 0xd141c7832b18f9 0x5fc0be8bf498fb) (w 0x196a655c0cd024e 0x172420e4cad8b92 0x196c2ac84f9085a 0x1a9c335863b0d1a)) (q (w 0x32ac194839904ee 0x3440698009026e 0x316c46e40d1868a 0x1db428285610ace) (w 0x224c16388e70e56 0x3d41ca815b02c6 0x194c0688843028e 0x22fc1a284130822)))) (q (q (q (w 0x56e37f824681a3 0x33463e80d111b1 0x2c3464b40b98172 0x2e440080d311b2) (w 0x23b462f88ab192a 0x27fc27b40b998d2 0x1db65e484f681a3 0x32724ffc40311b9)) (q (w 0x2cd44704bc980e2 0xb1c1b88b3591e2 0x5241a28caf1126 0x20043b6863901a6) (w 0x27fe478882313fe 0x71442183ad1935 0xd9459a4c5b8342 0x4b41948893058e))) (q (q (w 0x23c40978bc918b6 0x31a4476840d0172 0x3002206c8ab11b2 0x103445f4b358656) (w 0x103663488ed166a 0x29e45e4cca305c5 0x31f616e832c98b7 0x329a64acb6911c9)) (q (w 0x23b405c89ff081a 0x23744558c5f18d2 0xeb464d88d8881b 0x49c19588bf191a) (w 0x33409784031002 0x4dc42184f702ba 0x22ac4ff840d01a6 0x2e463488ed18be))))) (q (q (q (q (w 0x19445b4440391ba 0x27fe60583de881b 0x1a82646c5f90b5d 0x238264bc34f0692) (w 0xca4449836511c6 0x2e420188f116ee 0x2e1264dcc6911da 0x27a2653c8e10c86)) (q (w 0x326c45f89e98d72 0x326e2018c6911da 0x68426085310b29 0x1f241f186150cfe) (w 0x1e243c687430f42 0x190c2f28b850f1e 0x196a655c8f111c2 0x27b45b44caf8d5a))) (q (q (w 0x17244728b85970a 0x2364329850f11aa 0x200444988f10c8a 0x154427b4cb19156) (w 0xe5c1068ca49967 0x190c6478792994b 0x143c46a4c8f91e2 0x323c64a8cb58b92)) (q (w 0x1ab432d88d90ca6 0x100c64d880111c2 0x22ac63488ed0172 0x100e0ea85988173) (w 0x31a63ab8789194d 0xf8a647c4910be9 0x196a64ac3ad0366 0x19e42d24c9b8d5e)))) (q (q (q (w 0x32de25680128cf3 0x50c29381dd0b2d 0x32aa65cc10b0296 0x19941d288bf056e) (w 0x1a7435189bd0fbe 0x4c30080a509b2 0x165c2cc85570aaa 0x3c47481490396)) (q (w 0x165a4dec6ad192e 0x14b429386a102fa 0xf524dec6ad137a 0x1a842cb860303c6) (w 0x50c29685270d3a 0x3c64b89bd0296 0x22fa0a1c6ad0172 0x6840f18b53075a))) (q (q (w 0x5e24dec0f50ca6 0x101a5a9c3ad035e 0x1f7c5a988bf057e 0x1bd44de859b09be) (w 0xd141a485050ede 0x155407a824f04aa 0x23cc421814b028a 0x10442b085290aee)) (q (w 0x3c097841311d2 0x196a37ac6ad0ca6 0x32e407f8801196a 0x1ab437a8c970286) (w 0x236405c800f1156 0xacc2658a108287 0x17242d288d50f12 0x190c2f28415081e))))))))) (q (q (q (q (q (q (q (q (w 0x196c2e48c9c8deb 0x29ec62b88928edf 0x2d4e28588009423 0x284647888e11422) (w 0x22fc0a188dd11b2 0x238264bc6a70d5e 0x22fc4788c970dea 0x50c46e86af0d4e)) (q (w 0x50c46e88d90ede 0x1dbe28788008287 0x72c2cb4c978652 0x31c407f819c9957) (w 0x2941a4876f001e 0x4c0a281490aea 0x23a4293854d0aa2 0x165a65ac8dd001e))) (q (q (w 0x20040e88cb98aee 0xd245904cbb8a1e 0x12b40a58255069e 0x3c2cb859b0a52) (w 0x14a42718592869f 0x31c40f3847108da 0x14a44de81449643 0x26f6421812f0ac2)) (q (w 0x32ec1a78b210edd 0x3c22486ad196a 0x1a823b7c8d911ba 0x14b4590c69d183e) (w 0x164c26d84d50026 0x3c474834f137a 0x23643b788d511ba 0x13544798598869f)))) (q (q (q (w 0x5142aa815d0026 0x3c474834f0a4e 0x1ab43b788d511ba 0x28ec590414591ba) (w 0x15dc3358bf502fa 0x23843218b8482bb 0x1ab40ae834f91e2 0x23743b788d5028a)) (q (w 0x22ac46c86530172 0x2d4a0a2c14311ca 0x2934449415d8656 0x88c0ae8329117e) (w 0x200403580ff0252 0x2da43cc87070a16 0x236432980b911c2 0x5140a188e51156))) (q (q (w 0x1dac3cb8b6882bb 0x104420985670a0a 0x574421865301ea 0x50c47288ab11b2) (w 0x51446c8c9d028a 0xb1c32282e48287 0x18e434582ee828b 0x1520aec4f909fa)) (q (w 0x1424476476b846e 0x5224dec1430edf 0x2362337c66f0a5a 0x18c434849bd937a) (w 0x2e16288880096a7 0x1a441a28c5d0291 0x3c354854f0cde 0xd164de88dd0172))))) (q (q (q (q (w 0x166c2cb8491196d 0x2f9431886a90d1a 0x23a40ee8c5f09ee 0x23741a285570172) (w 0x50c4768b85137a 0xb7419740b991b2 0x50c05c8c6a865f 0xb1c17240b99156)) (q (w 0xd1629489f48287 0xf7a337c4db0b29 0x13da4dec3ad035a 0x4c63c49f589e2) (w 0x1ecc32b4b8591d2 0x31763268c66983f 0x23c462fc6a91425 0x317645588e118ba))) (q (q (w 0x319e2b786710a5d 0x31ae25684af0d45 0x1a32316c62d0e4d 0x121c24584f50c62) (w 0x2e1427789ee98e3 0xca45bb49ef98e2 0x32d61938b7698f3 0x165251bc369146d)) (q (w 0x236265bc5550396 0x172446a8c97992e 0x32ee4f5840d11ca 0x32f60ee81e30659) (w 0x32f665e85510b35 0xd8c400832b117d 0xb8c65e882301ba 0x8343c78ca50e46)))) (q (q (q (w 0x224c1638a790c8e 0x105420788e11976 0x197c62e88ed1156 0x23b432d8c5d11da) (w 0x196c4764ca598ba 0x15dc2014cbb98ba 0x15b43ef88430807 0x1e64122872d00be)) (q (w 0x22fc1118b690566 0x194419483271002 0x29cc4f98842997b 0x224c45588bf065a) (w 0x19ac5548842997f 0xcac4008cb1178e 0x1cb438083a5197e 0x19441118b690f32))) (q (q (w 0x2ddc65e8893058e 0x23b465286fd1976 0x197a5b4c8ab18ba 0x238453c8893192e) (w 0x2da447285c911aa 0x103c65287871976 0x1ab462e88ed082a 0x319a5b4cc5d11da)) (q (w 0x325e2a180b909de 0x23921a7c34f1931 0x914206821b0b8e 0x1d643aa870713d6) (w 0x1f7c15a806108a2 0x136425784ab11aa 0x104464b8b8509aa 0x2da426088ab081e)))))) (q (q (q (q (q (w 0x1846348450992f 0x135426c88d50fbe 0x13042078411170a 0x150c2974c698cee) (w 0x2e464b862f0c6a 0x278a297cb6918d2 0x86c47285c70c5e 0x1c1c4f58245081a)) (q (w 0x18422887590eaa 0x12ac46a87df056a 0x2e1426a84d9095e 0x1acc260840f0822) (w 0x1d5423889ee8eab 0x2da405c88ab0a9e 0x23b429788f10d66 0x15bc5c240b998ba))) (q (q (w 0x2e65b480b9095a 0x23c2297c48918e1 0x1e242978755994e 0x104403084510eae) (w 0x136c46a84c1081e 0x2da405c84df0fbe 0x2e662e88ed0d5a 0x39a1cbc647072d)) (q (w 0xca440084518a16 0x224c32f80b911ba 0x10343c98789072e 0x22ac2e488e511c2) (w 0x235428388d8872f 0x2e446e8397081b 0xacc30943978cb6 0x1d6635783968eaf)))) (q (q (q (w 0x22ac329834f1421 0x2e446e8759117e 0x23721a7c3970d4e 0x23641a780b9193a) (w 0x2e428488dc869f 0x2e646c834f11da 0x30121a7c4d508c9 0x1a9c32f43978206)) (q (w 0x210c2b385048eb3 0xc3c18983d101ca 0x104e05c84130822 0x13d4449853117c1) (w 0x86c209863905a2 0x25444f5864f0b66 0x22fc37a878711ca 0x1d6435788f10eaa))) (q (q (w 0x238420a840f0822 0x1dbc33080b90cbe 0x104c191876e8827 0xc52209c8d90172) (w 0x2ddc46e46f5877e 0x104e05c83230826 0x104c476864b11b1 0x153c35489608eab)) (q (w 0x23b431f8c848edf 0x1d563aa88e10826 0x2364102864b1905 0x224c168831b05e2) (w 0x104c476863f0eaa 0x2e420a840f11c2 0xcc46b8af48827 0x23a443482f114a2))))) (q (q (q (q (w 0x105605c82d10826 0x28d23aac06b0251 0x1f7c45f88230562 0x1cc0d081e903ba) (w 0x10a446b8129024e 0x2364325850d11aa 0x21a420a88930c82 0x321a20ac4130172)) (q (w 0x224c32088d90c96 0x31bc05c84150636 0x116446b8128882b 0x104c43486610852) (w 0x2e420a88ed0646 0xc8c5bb88dd081a 0x103605c841511da 0x1d62209cc4d1349))) (q (q (w 0x21ac09444158646 0x208e37d822a8fbf 0x117a421c3d1062d 0xf2c564486980de) (w 0x1554043816a9157 0xe9c0648308917f 0x239617d82a105fe 0x1f524f7c4d715fd)) (q (w 0x55a508c1c30366 0x185c17e41578382 0x5c3c14ac98c36 0x2bfe408800d0026) (w 0x522365c4f10d95 0x136c00943498692 0xf2452e4b6989aa 0x9dc1a0825c970b)))) (q (q (q (w 0xb92602c6910d1a 0x3fc4e2486390c6 0x31761a48196989b 0x2dd24d1c54d1345) (w 0x1c443638b7581ee 0xa6c25e860898d3 0x127624e843a98df 0x255417f80ef10e1)) (q (w 0x7dc1598b5b0dfa 0x1ab443a4c7183f2 0x321639c83dc9907 0xbe44aa8739145d) (w 0x29f41874a2f875a 0x220c0f9831905a2 0x7cc4418c2494fb 0x325e18e8b76990f))) (q (q (w 0x22044328b4710f1 0xbbc1a98c9710ea 0xc74643888b05a2 0x218418e8c00968f) (w 0x320c32f4b47968e 0x326618e865e9907 0x1eb264ec5e50b4d 0x1b6438a84eb0cce)) (q (w 0x185426384d100ca 0x17ec38387a10482 0x1e543c787870f12 0x1794159864f1702) (w 0x172443c887d0c86 0x1984438850710da 0x7dc64c86af10c2 0x7d4001800103f2))))))) (q (q (q (q (q (q (w 0xc74440886503f6 0x320c5a38c871116 0x293c5c04001863a 0xacc32185e516b6) (w 0xb44620400390f2 0x1c561598b5a8db3 0x219632b87bd0e0e 0x2206430863d0c96)) (q (w 0x2d1e00088870632 0xf240008a7d0b95 0x220c0f982d114a2 0x2d1c00088871102) (w 0xc6c551488190e2 0xc3c11785ca94fb 0x29f41c983810792 0x220c0f987f70636))) (q (q (w 0x2204445800105a2 0x29f600088870a2e 0xbc45288bff17c9 0x21d4440888b05a2) (w 0x1444438488194fa 0x1fdc000888714fb 0x1ed2440c8810636 0x69c1ef4b479686)) (q (w 0x320e288888697cb 0x1d44038834f0019 0x153427c84f1072e 0x29446228c3f0a86) (w 0x21d4436831b05e2 0x1444284850d0fee 0x221c168888310e2 0xbc2000c8810002)))) (q (q (q (w 0x1aa458f434f8c72 0x20e42bb89e48ea3 0x7dc37e895514b6 0xc9443086a90e2a) (w 0x442e88710ea2 0x1c5453e87f68e2b 0x2206354865a8ea3 0x21824f2c751110e)) (q (w 0x21f45fe865118e2 0x1d4444386a90b92 0x217438a87f713ca 0x185c5bf487d8002) (w 0xe945f98ba90bc6 0x15dc64f8bf50702 0x220c0f9856d1072 0x1e243a8888703f6))) (q (q (w 0x90c37e89550dfe 0x7dc43e886d00c6 0x217438a87f703ea 0x3bc17f41f38002) (w 0x7cc5fe88608c2f 0x7ce3a888870d52 0x1c5619480e70fed 0x1d460f9850b10e9)) (q (w 0x1fdc436c3290cbd 0x1c5432f47518ea2 0x1c560f988750ea2 0x21d43a8c50910e1) (w 0x1c5638a888703e6 0x21f62f183530d25 0x21d43538751110d 0x21820f9c71503e6))))) (q (q (q (q (w 0xc44547158006 0xc9c001c86103e6 0x1ab432e47519802 0x22b645686fe9107) (w 0x2182001c7510005 0x7dc30b47518d5e 0x2ecc5c049e583f2 0x193443c85e50cae)) (q (w 0x222c31e800110ba 0x6001888703e6 0x2e02001c4f104e1 0x11120f9c8790bca) (w 0x4b2138c5c1096a 0x19140f94a7d80ae 0x7ce3c4800110b2 0x2c7e38a83211905))) (q (q (w 0x7dc58f861710b9 0x185e0f9872703f2 0x1c541958657110d 0x1ed400088590c8a) (w 0x185e30b87f703e6 0x442c86450cad 0x1d4258fc1f30f6a 0x7dc32f8879149a)) (q (w 0x7cc37f800110b2 0x7ce58f88870c2e 0x17d230bc35313bd 0x2cf23a8c49704f2) (w 0x157440c49df8646 0xd4c1b186911033 0x2dfe31884fa963f 0x2ece0f984151115)))) (q (q (q (w 0x2ece5d9850b0fed 0x21d4622c6b31425 0x2ece0f9888b1766 0x3741a988190d29) (w 0x169c17382e30bc6 0x31c61908c309033 0x20e409281cf10c1 0x39407a805707b2)) (q (w 0xbfc5d38b5b05c6 0x1cb438387231752 0x21640fa81f903ee 0xf665d9885d0002) (w 0xcac1a987bf10c1 0x7dc318865f0d1e 0x7cc44586a703f2 0xf643c785a70bc6))) (q (q (w 0x216432381f503f6 0x16a420f84f90002 0x7ec0fa83d90f1e 0xf6600088590c8e) (w 0x1c9c4e787891031 0x191c1ec87f713ca 0x21640fd81f503f2 0x2ecc42e86a70002)) (q (w 0x7ee43c81f31116 0xf660008b1f10b1 0x2c323fbc50910e9 0x221a40cc54f16a6) (w 0x166a41cc1fb0a12 0xd4c40c49e5895a 0x2c7e33689e29033 0x19044b085e31701)))))) (q (q (q (q (q (w 0x1e342a7800110b2 0x21d440c82e30e3e 0x222c0fa81f91072 0x7ec443864103e6) (w 0x21920fac00110b2 0x218400088590c82 0x221c0f9888b0d6e 0x221c3fb81f503f6)) (q (w 0xefc60441f383f6 0x7ee1908c0083eb 0x192c443865310ba 0x1c5638a87f783e6) (w 0x7e40fb87bf10f1 0x1fdc430800110b2 0x222c33586a707b2 0x221c3fb88610e2a))) (q (q (w 0x643881f30c96 0x13f20f9c32b1861 0x1c620fbc1731716 0x103440041f98daa) (w 0x43e18e810e87b3 0x239a206c1e1117d 0x191c3eb46d58ca6 0x1f3e0d387ce8e2b)) (q (w 0xa3ebc66b143d 0x6b40bd4003802a 0x1fde3358c2082f7 0x2cda400c64d1375) (w 0x190451a48198d6e 0x1f0632387c09073 0x2eb242cc643147d 0xabc607485d8c86)))) (q (q (q (w 0x1dc003807890c3 0xb0412582c280ef 0x139c23584e480f3 0xb0e2788be88583) (w 0x2002272c6a70fed 0x11f442e44e78c82 0x20062cf8a788fef 0xc1e3f183071009)) (q (w 0x1a543a8c75102e5 0x32401e83088fc7 0xb9c17182810672 0x1c8c38082ff047e) (w 0x1944163872d0e0e 0xb8a140c0010446 0x1c8c140823f04c2 0x98611182c70e0e))) (q (q (w 0x2ec414486c3047d 0xa065ec82230ca2 0x9c01e80c90d8d 0x255417385a905fe) (w 0x1bfc37e89cf0f12 0xbdc05c82c70c8e 0x88c10686510b3e 0x74173403d8002)) (q (w 0x2e4163872304c2 0x18342d3426185ee 0x8fc184c2610f1e 0x191c388803d0486) (w 0xb1c140859f0446 0x45ec85d5041a 0x17543238308807b 0x88c121823f17b2))))) (q (q (q (q (w 0x17a438642818b3e 0x90a184c0010baa 0x8f202dc22500b6 0x88c17f460d8d52) (w 0x217624886948d87 0x16ba432c4e10b35 0x2f6448a48718862 0x167c43848759166)) (q (w 0x221e4918bbc90f3 0x522445c66b0c75 0x67e0ce819f038a 0x22fe07882cf05fd) (w 0x4b2109c6f70425 0x193445846f783d2 0x180c35248e78c96 0x22ec329890e9377))) (q (q (w 0x1b744754a1f91ce 0x28d661d8c548dbb 0x28fe2e385dd1539 0x29e6284851311e9) (w 0x8f24f2c9e50b2d 0xf145544a9d8d4e 0x2d4e3c487c0966f 0x2a52156c1bf0559)) (q (w 0x302c1ee4a9587a6 0x21a6214886896b7 0x325c0c7530875 0x2e825c5c4df09b2) (w 0x18d427d4ba18d52 0x4ce0008132974f 0x219a56bc00115ad 0x45a548678002)))) (q (q (q (w 0x1af600086bc9697 0x1b22002c0010009 0x436046c98002 0x1b1e00086c68d83) (w 0x1c4a388c0010e21 0x438647138002 0x1b1600086c48e1b 0x922384c0010e11)) (q (w 0x44da42498002 0x2ea60008bd0936b 0x2e6a1bbc00106ed 0x40764b9b8002) (w 0x239600088e481db 0x31a2431c00110c5 0x14842be40018002 0x2ec63638710975b))) (q (q (w 0x23d2219c4330b65 0xc8c4c44bb38996 0x2f461068906977b 0x1e6a36bc6bd0dad) (w 0x246400b800d0026 0x302e364846897d3 0xf7c1f283a71751 0x308631485b0981f)) (q (w 0x5fe0b8817f02e5 0xb9a247c48f10b9 0x122422f485d841a 0x2c2e58588049877) (w 0x31a613c827702e5 0x522574c31b15d1 0x1502295c0d30a56 0x101a2a0c70f0eee)))))))) (q (q (q (q (q (q (q (w 0x2aea13bc27704de 0xf243524777864a 0x194c07782fc9907 0xfac32f4c87858e) (w 0xf1442943f187e2 0x17843474c9f92ca 0x1242224ca58bb6 0x32c60728126994f)) (q (w 0x1cb464382fd1022 0x22e416386570f7a 0x19041d2864b077e 0x11d4239846f17a6) (w 0xfc449983ef07d6 0x32ee106824687e3 0xbbc31c8bff09f1 0xfac1f4825105ea))) (q (q (w 0x1cda1f4c3f11146 0x1c021f5c0fd0206 0x3a417c43f18446 0x17b44da47378446) (w 0x32fe357869e997b 0x17842ee83e90d3d 0x330e11c830e9983 0x23fc662c0730259)) (q (w 0x2fa428b85131022 0xff41ff86b1057e 0x94465f89331982 0x11bc12b85dd0bc2) (w 0xfa61f4847508e6 0x32921ffc2230489 0x311c188446f8d6a 0x2a242d34475861e)))) (q (q (q (w 0x43c1688cc29513 0x2df4623830e994b 0x282c1234b7d85a2 0x91c50582e2988f) (w 0x3306323820d058e 0x228a663c05f0489 0x1b245c04cc981ce 0x332e02782349703)) (q (w 0xaf2555c04f1555 0xfa61f4825704a2 0x3336168831b1881 0x99613282670b4d) (w 0x99e16482cb1695 0x20ca36bc6d700c9 0x18fc32b4ccf86d6 0x334e29e877e99a3))) (q (q (w 0xe9442985770d49 0x335e1e88aa899ab 0x2b3a66cc063048d 0x176c2f0835306ca) (w 0x336e5a5823e959f 0x1e7266ecafb1245 0x17f44da4cdf8e26 0x27e43c88aea99c3)) (q (w 0x25541598c848f23 0x31544f6803c95d7 0x238c1b7835d041a 0x248c4f6c6450bca) (w 0x15dc34e4c859146 0x22e2671c5dd0bc2 0x19841918329190a 0x177c2ee801b1256))))) (q (q (q (q (w 0x2462642c991126e 0x321632d8c850d5a 0x204435684511231 0x228a672c65b190a) (w 0x264449b8ce51676 0x233c32d86ad1232 0x248c64288111936 0xba61748870990b)) (q (w 0x6840e18cc50fd9 0x248c59d8cc890e3 0x8141a982f49677 0x27b45448b3f1146) (w 0xacc47485d10446 0x17462f286430b3e 0xe94631853107c1 0x26c46528ccd06a6))) (q (q (w 0x174445c88c11146 0x172449582b304ae 0x20444388c851246 0x174660088cf0a16) (w 0x24342e88759126d 0x23fc283890c8ba3 0x1ab467145d18ba2 0x17842ab868c90e3)) (q (w 0x2ddc48c48e98bb6 0x107c55f45d18ba2 0x179438a8b43194b 0x248c664c789041a) (w 0x24dc4868c870e4e 0x228c40888b908de 0xc9c195832107ce 0x174432c869f074a)))) (q (q (q (w 0xf9e2ee85e1190a 0x142c2ae80e70731 0x26941f3825b04a2 0x19642f085db0d1a) (w 0xe62237cc850ba2 0x21c447483d5063a 0x9444d2846f1232 0x1a7c2ed825b04ae)) (q (w 0x178464285d10cb2 0x2cea237c3e70bba 0x233c23789370a16 0x230449148e987ce) (w 0xf540d6831d1146 0x23a448c887110a6 0x96c12b846f126e 0x32142e886590d3e))) (q (q (w 0xf9c46785dd0bc2 0x83432382e288df 0x1cec4e7892310e3 0xacc56782c707ba) (w 0xc8c19488b91146 0xf9c467846f1022 0x17742f0869f074a 0xf9e64285d10cb2)) (q (w 0x19142cf820d1939 0x17742f08a5688df 0x230618c8b7c8ba3 0xbea474c2c905c5) (w 0xaa41234a57859a 0x4143e14acf8412 0x2be259dc4f105b2 0x1652112c225086e)))))) (q (q (q (q (q (w 0x8843604b7d89c2 0xacc1ee4c858e1a 0x176e2ed876e993b 0x24cc40885111219) (w 0x1ac42e8481187ce 0xda415783dc8ba3 0x19fc23e860e99c7 0x1e943da89570bd6)) (q (w 0xacc1224ce58f76 0xc4c673c21b00ae 0xe7a674c8110252 0xfac1778aad03ba) (w 0x1c1c12d825119d2 0x24dc31e86570f7a 0x24cc32588cf0bb6 0xb44408831b07ce))) (q (q (w 0x28fc22b85c087d7 0x1fb415883ff1256 0x22142ee825100e6 0x15c40885df04b6) (w 0x24ac1118cdc84a3 0x94447f8ca70b8e 0x339c2ef84730bba 0x1ecc4f587bd0e0e)) (q (w 0x176c49b863d0cae 0xf9c499864b119e 0x24ea128c3eb1172 0x774429883306d6) (w 0x49212dc81103a2 0x22e412d881104a2 0x195c3de874307d6 0xf9c499864b0c7a)))) (q (q (q (w 0x94646785db126e 0x14c42a88ccf0d11 0x114c49184fd0bca 0x171c2e08051088a) (w 0x18f42ef84730bba 0xbe212dc3e71266 0x24ac1118a5b19aa 0x3942ee85e104b6)) (q (w 0x1cb412b82511996 0x195c3da89570f7a 0x233c2ed89370c7a 0x22e41f389330c96) (w 0x3102128c91907d6 0x2c945768811064a 0x1ac44dc8c3d024e 0x9440f483250ba2))) (q (q (w 0x94648c881107d2 0x248a12bc3a5193d 0x233c2ed893718ae 0x96e12889191146) (w 0x17742f082570d3d 0x95e2e888b90d62 0x192c12b8955183d 0x96c1f389330c82)) (q (w 0x243448c82511146 0xf9c284893284a3 0x6f441c425184a2 0x96e29989b484af) (w 0x1b021f3c0730185 0xa242d843e981ee 0xb145e543eb850a 0x946128890c88af))))) (q (q (q (q (w 0xf74380823b05c5 0x11ce3a1872d0e46 0x33422e8c42f15f1 0xc7c37a45db8c9a) (w 0x167c13082428bbb 0x76c0934261841a 0x17860e18c728bbf 0x1bd638b82090e21)) (q (w 0x127e253849f0c25 0x8e2253c5771741 0x6743f6c04d052a 0x72c42183d11023) (w 0x207c42188169067 0x20ce2bb883290a7 0x90c123827f0455 0x221602f824684ff))) (q (q (w 0x228e1c486b7169d 0x185245cc6690d01 0xd8c17048cf856e 0x1aa44e048ff841a) (w 0x1fec40487f3102a 0x24662fb884a921b 0x248e45785f7108d 0x1d8a495c2cd0e21)) (q (w 0xe1c5a0493380d6 0xc6c4ea4937864a 0x246648c88b29277 0x22e24e0c31b0625) (w 0xacc5ac49d586b2 0x24de0ed8936969f 0x2e8618f83bf0621 0x2eea5e5c2330b85)))) (q (q (q (w 0x941234bbb803a 0xc6c45e401d803a 0xb444e04c1f902a 0x81c1b082e09383) (w 0x329e04d8054993f 0x1c32665c31f024d 0x336a667c2ab0546 0x23a266ac36106aa)) (q (w 0xebc38648e986ba 0xcf43d64cdb8752 0x189433f433d85f6 0x337619282f48f5b) (w 0x2a9e1928aa705e9 0x205a673c04d0471 0x120430a4ce983a2 0x2de2675cb5508d2))) (q (q (w 0x2d2c2d84b79877e 0x1aac35488c699db 0x33c602b824499df 0x33ce103836d05c1) (w 0x16d267ac3bf0d41 0xc7c56545b58446 0x33e6081876299ef 0x183248cc9191011)) (q (w 0x3c45b14cfb8c06 0x7a4552840496c7 0x251a67ec251064a 0x94412e494784a2) (w 0x27de12889f684bb 0x1ec21dcc2510771 0x9441c147b184a2 0x290e1288a428707))))))) (q (q (q (q (q (q (w 0xdea520c2511481 0x944558437b84a2 0x250e12889429563 0x2c421e4c2510791) (w 0x9441c04b1184a2 0x2c8e1288b228703 0x2bd2573c25115cd 0x9445484af584a2)) (q (w 0x28b61288a2c9523 0x2b1a006c2510019 0x9445494ac784a2 0x270e12889c29527) (w 0x4a5a8c25116a1 0x94400b401384a2 0x23ce12888f2802f 0x30aa5f5c25117d5))) (q (q (w 0x9445524c2b84a2 0x30961288c24954b 0x74a1fcc25107f1 0x94440c41d384a2) (w 0x30161288c049033 0x2da25c2c2511709 0x9445c54b6984a2 0x9461288c829717)) (q (w 0x17fa19ec2cd0679 0xa0e30786150506 0x320e18c83250ff9 0x49c67fc0fb0ec5) (w 0x75c3fa4d01987a 0x11d24c1c9831012 0x2b0616883bf1582 0x1e9a48cc9191135)))) (q (q (q (w 0x17dc40b4d03801a 0xacc30a4d05903e 0x34261d587109a0f 0xdd267bccf70ee9) (w 0x31a42fa43758d8a 0x125e0b98693092e 0x34634c0170ec5 0x342e26d84d516d2)) (q (w 0x34361ca866b092d 0x251a687c62f0d39 0x4c6814d11870a 0x7fc67b4d03802e) (w 0x54100800b0022 0x344e1e9825c99ef 0x3fc0528c5d0339 0x340098c6898bb))) (q (q (w 0x34560df87d298d3 0x345e10081fd05e1 0x318268ccc6f0339 0xf4c3514c6187a6) (w 0x135426d84769a37 0x26ee1e989ba9a3b 0x2c8a68fc5f90d45 0x33a44154c6198c2)) (q (w 0x7343e949dd93ba 0x7643ea4ce9838a 0x16aa674cce9102e 0x6bc3e84d218bca) (w 0xfe667b83f89a47 0x31bc3048471033d 0x72c0f18840833f 0x7a40ee88209a4b))))) (q (q (q (q (w 0xf341e3825c9a4f 0x5c0098018878f 0x15ec5f44d29801a 0x33e445e4d2b8af2) (w 0xd8410882e299f3 0xef41db825c8423 0x414083879a876f 0x34be0e8884c9a5b)) (q (w 0x34c62b885751a05 0xf1e1e389af04b9 0x26be083810511dd 0x29fa138c2710b85) (w 0x66a699c2ef0702 0x2240b44c6f98de 0x261635389848113 0x34d607d80ff11dd))) (q (q (w 0x34de26c84df1129 0x22ae12e8a311155 0x225269cc5751129 0x12a40994d3b8af2) (w 0x12a621785048267 0x34f63ad80fb1099 0x1eaa69fca4305e9 0x17d45f94d418e86)) (q (w 0x17e42e04d4389ca 0x17f411385b09a8b 0x32f62f58cbc844f 0x5a6a3c0fb0f4d) (w 0x18426a4c5470aaa 0xf8a6a5c6150942 0x181c35242a5854a 0x15bc2b988949a9b)))) (q (q (q (w 0x34ee2bd8d3a9a9f 0x111a67fc0ff19fd 0x354623084650956 0x354e08281070ec5) (w 0xc5a6aac4b708bd 0x19c459b43cd879a 0x16642448c6b112a 0xf142bb81d70b2e)) (q (w 0x355e2b78894966f 0x22da6acc3a507b5 0x32aa6adc64f0ca6 0x4ec0b54cab8aee) (w 0x1c0e1e887029abb 0x10de21b84351815 0xf726afc4d10c25 0x154c44a4d618da6))) (q (q (w 0xeac5d84d638a8a 0x2adc4804bb1874e 0xadc6194d659236 0x34261d38d089acf) (w 0x26a26b4c6010479 0xa021c1c5570706 0xa344e14d6b93d6 0x19762e4865c9387)) (q (w 0x1e3c3c387071ad5 0x35ae2cf820d0b4e 0xcf26b6cab70be9 0x12e45a6433d92aa) (w 0x333a25cc66b0d3e 0x9fe13f82470df6 0x219a37dc2970629 0xc84447486799e6)))))) (q (q (q (q (q (w 0x185c3e04cf3864e 0xa5c304461785c2 0x28e051825c9adf 0x170a6b8c06b11dd) (w 0x180c6044d73809e 0x56403f8ad69813 0xe344a38c0880ff 0x4c3ae4ad79622)) (q (w 0x31d2604c017001a 0x1c46b84c758aea 0xc16182863a9ae3 0x20aa6bac1c300c9) (w 0xf2c6894d77836a 0x344e2ab89a88797 0x197a6bcc1010249 0x135c05e4d7b8646))) (q (q (w 0x35fe3d086109afb 0x31526c0c60914b9 0x15d42c94aaf955e 0xa3c15e4d8389aa) (w 0x4aa147c0c5017a 0x2c626c2c3230202 0x2ccc0954b198646 0x278a095c1d91576)) (q (w 0x7840614d878916 0x362e0ee859a9b13 0xe626c0c4b91b01 0x361c34643998682) (w 0xf3611783cc9b0f 0x175c5ac82e91251 0x253468342e98baa 0x16642a98d308baf)))) (q (q (q (w 0x154e0e886b30b36 0x208e1d7882319b5 0x17ec6704929875a 0x40468c85ba929b) (w 0x355c2cb4ce187a2 0xd8401c88229a33 0xf941f18a4d048e 0x83415987430e0e)) (q (w 0x34c610382e29047 0x280216fc2df19a9 0x18044ad4cd5836a 0x3636294814a9aaf) (w 0x22fa54ac57b1529 0x194c5b148bf8ca6 0x50e320814296c7 0x21e26c7c63d0cad))) (q (q (w 0x19441f848798c9e 0x1b5e1ec86d687e3 0x16d25c0c4111701 0x18fc53a45b58ca2) (w 0x84632382109b23 0x22aa690c6431a41 0xbdc1fc48ab9486 0x1616322858487f3)) (q (w 0x89a53ac64314e9 0x1ac467e42278ca2 0x31760078c5c99fb 0x32f2560c3191581) (w 0x104421b4cbd8ba6 0x10de3588b368823 0x34ca4a6c5d51299 0x8341404b379a2e))))) (q (q (q (q (w 0x33ae2078cea8503 0xb7a472c65111c9 0x194c000401d803a 0xb7e18f83f88003) (w 0x35aa1fcc47118b9 0x2d646754c5d8c8e 0x34ce3598cac99d7 0x2d365a68cfb1809)) (q (w 0x33ee20f842f08b9 0xfc251dc1d11475 0x295414049999332 0xc8459e4d6b93d6) (w 0xf6e39c83da9b27 0x1e4c17c85030b65 0xc5a6cac64f0e4e 0x15c469c4d978c66))) (q (q (w 0x2dbe5b789a49a73 0x36662bd860113dd 0x6622ffccdf0bfd 0x82c1734cdf8276) (w 0x34664f28d189b37 0x358c3bdc5730ef5 0x1aa44808d651a32 0x7043f94d199236)) (q (w 0x71c3f74d63837a 0x36762fc8bd89acb 0x35362bd83d31a99 0x35f23b3c76707c5) (w 0x15c42cb4d7d8142 0x5c4224d9f8a8a 0x351e07f8d469b43 0x8344e787890c2d)))) (q (q (q (w 0x1f0e27887c28c2f 0x35fc5a9c9cf16a5 0xd8c68988349aff 0x17cc15e4d1386a6) (w 0x13c424c8c2915be 0x10945b880870c72 0x165442a88351a72 0xf5c0d081ad036a)) (q (w 0x280224cc4e10a9e 0xe411545f39a26 0xd8414287090df2 0xacc50083e306aa) (w 0x293412381190457 0x83430b873b0dfe 0x23f4359854f0566 0x26442e488f711f2))) (q (q (w 0xa16285850f0b5a 0x17cc0df84990fdd 0xcd449289011236 0x142c28783d7050a) (w 0xd8414288ba86c3 0x226c6998896850b 0x142c2878285114a 0xd864c98804850b)) (q (w 0x19b434644998a0e 0x27942f1852f15fe 0x113c0d08d070b36 0x1e8452682470456) (w 0x201430b873b0dfe 0x202469986b30a9e 0x203c10682b30932 0xa1440987fb1016)))))))))) (q (q (q (q (q (w 0x13642ca422b8b5a 0x17ce2128b72850b 0x329a37cc4f1138d 0x8cc220810700d2) (w 0x2b7e33b89808e13 0x230a614c3bf0971 0xc8432f4ca78a1e 0x368e28788ae9a27)) (q (w 0x19dc4bb8ca71a26 0x22446c9889a9b4b 0x32b46d24da7911e 0x8ac33b850b12ee) (w 0x32262ae8c889b4b 0x1ffa6d4cad712f5 0x8ac6d287fd18e2 0x31c4285881298e3))) (q (q (w 0x2adc69c85969b4b 0x246c35b897d10aa 0x7ac432497d91a2 0x3ac08d805f0fde) (w 0x153c287890112fa 0x3ae468891b0d6e 0x3ac37486171249 0x246c35b854f114a)) (q (w 0x13843f74ab791a2 0x153c4be859b0356 0x684468891b0d6e 0x204c6d28ab7160e) (w 0x2582115c22b18e2 0x8aa4bec66b137e 0x20c0b949bf8a12 0x61c5c580bc956f)))) (q (q (q (w 0x2840ce4c718276 0x102a6d2c5751a73 0x8aa4e1c4051386 0x28941704dab8a22) (w 0x20243fd89f106a6 0x195a4dfcdab137e 0x36b63fd86410c96 0x36b43de8723137d)) (q (w 0xed2115c22b1b56 0x156444a42498492 0xa3412e43b58a92 0x19b45b88894937f) (w 0x72c6384b718c62 0xd9c3884c718106 0xdb4388435786ae 0x121c216435b86b6))) (q (q (w 0x1aa42bb8b4c86cf 0xb24172436d8cd6 0x22241b68854969b 0x2176323885c86db) (w 0xb1c39389cf124a 0xb1c36a836c9b57 0x246a1b6cdab0a9e 0x23441b68dab8a16)) (q (w 0x36be4c488f686db 0x36c659e850b0a1e 0x8ac17b832d06da 0x153c6d4436d8a22) (w 0xed26dac8891b67 0x36d46d54db78972 0x36ca6d5c36d0a22 0x36ac699850f10de))))) (q (q (q (q (w 0x32b447b4db386da 0x36cc285850f1b6b 0xdb61b68dab0d6a 0x229417b832d1b61) (w 0x36ae115836d0a22 0x36c64f2852f1a05 0x32b46d9c50f112d 0xdb44528dab0d6a)) (q (w 0x1c8c42e436d8a22 0xb1c6d6880b0f7a 0xdb43fd822b1026 0x153c6d4832c9b57) (w 0x36b63fc82f7167a 0x20226dcc5071009 0xdb46d58dad0932 0x3494410422b8456))) (q (q (w 0x13f4501896086db 0x2c1a24cc55d138e 0xac41234a038a22 0x5c20d84fa9a4b) (w 0x11dc009800d17d6 0x270e0f189c29b57 0x26d6c4ef1a05 0x1adc4e14001840e)) (q (w 0x11dc20c49c3871e 0x10a421284f109de 0x119427b843d0882 0x106a6ddc5c908c6) (w 0x13c42e18ad103fe 0x13f401684550c6a 0x11562e48dbb09ee 0xbdc05c82c70001)))) (q (q (q (w 0x36ee1d289648003 0x20fa6dec6a90931 0x36f448d483f81de 0x374288850b106a) (w 0x15ec54e422b8456 0x11b42be4dbd8c02 0x31144ca4dbf88d6 0x8ac32a850b0a1e)) (q (w 0x340a115c5ad0cee 0x14444524dc18ab2 0x31b46d64dc38456 0x37062a48dc09b5b) (w 0x370c622850b1135 0xb405e4dc38456 0x1b940714dc58062 0x95a6e3c3d90d7a))) (q (q (w 0x14ec4da42578566 0x141c1b088128a77 0x370c62f88090a12 0x178c2608d0686c3) (w 0x16526e1c68d0b36 0x2e2c6d58a690976 0x13bc27e842b0062 0x35e44ae4dab89ee)) (q (w 0x4a018c031005a 0x237a6bcc487095e 0x2a143f048df841a 0x1ec26e5c9131b93) (w 0x38436347b1876e 0x282c1704dcd81b6 0xdcf848e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509734987502575441508606129532452868),(1,110513268105363),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,9187550532977523703905),(14,49183586034495472141669255949402152978),(23,1351821),(24,4462669914206844764081978162167941),(30,108202661339683947196882988),(32,12027664488512367419431),(45,1333122116966621191),(59,109961364504713),(60,12886352016),(63,3166850113202627106908418604445470220431294481),(64,1121527164670107874),(68,6936754982421794078853),(70,137454927200319),(81,6862963503626974257287),(84,131401304367238),(92,1491011),(104,1720525),(115,99512312578073),(117,46528111916156310226554271495929143316),(118,14647012062339038109700),(133,100066162573463),(135,1121500773102297223),(138,711616023815725079),(149,4077219947583440557539644436185140),(153,18445188565120529758305334745335291919),(161,11363739317949035880468),(162,11363757332347545362452),(171,711652310518341665),(173,228701640097800),(174,1157564205609975989),(189,86441664383096057816621070),(191,8228238752157246136460),(193,8228238736214193266828),(197,940931148534666665823371108384),(207,39715351877986009869311789911239737490),(233,477902286077402023408285507729),(249,139104932602009),(250,139104194404535),(251,990901881802064029),(252,11400619292548458135574),(253,16711688375),(264,11363649248705133297709),(265,14315123789751604518916),(267,11544076420),(268,12080947332),(274,13208413748962578325511),(275,1612345298024587311),(276,93696104915636158038458375),(277,76473081297118850762317849),(282,100067236438150),(283,126456052433063),(284,126455515504774),(286,140754468847838),(292,32038858770779428822024222),(296,9224444015624163000482),(299,4464643543924417667101),(301,20771337609745775615891122542405337132),(302,102266259734690),(304,71951727107392244935817947157054791718),(306,13134604253569890099245),(307,262474420603564631530274086916),(308,130870204740245898366582796),(312,8560329705973391605894),(315,9445800424966601416864),(319,732892543554561939917777207302),(320,13209201878897367900213),(321,13578452015094321250382),(322,8302034753246746378385),(327,62871226944392128122421384),(336,11437445232199360462895),(338,1441187619047596064),(342,11806208974138261053457),(352,123159329702032),(353,1638547),(365,100067639189659),(367,1139516820879048857),(368,1387141674136010772),(372,8486033757492134617136),(374,103366442524835),(380,1396149973036613654),(384,1121498017812709430),(386,9224389965832101765303),(387,109961364504585),(388,14610321265866765189166),(407,1116998273120780341),(414,1022574140041488761575365337126),(415,126035017979635242799349786),(418,1153045214363123867),(420,981889732597473426),(422,106115154485398),(423,116010826244260),(427,14905446628856040898589),(429,14905446626656480772125),(432,1139537711398584407),(435,114912388489348),(438,8301899612812734611484),(442,262462633392378466706752110620),(443,307041168527758110209454997532),(445,869298643609600157),(448,1139514621721690274),(449,1139534412461129885),(459,828762948696744071),(460,7084410015749225414812),(461,9298023808193998979227),(462,1135012671898681500),(464,1135011022027219100),(465,109413622202535),(474,1139547059999326328),(475,869299743725289634),(476,869299742987010207),(480,13208400242012121243718),(483,4503148070659668846165739286274198),(484,105015642783906),(485,105014904504479),(486,8523220018653901873302),(492,548888),(493,15200409884801336999968),(496,309515538592784015738666352672),(499,62871559003799853940744334),(500,119989097627488584571437060),(501,13208400238163494690863),(504,1396172513494884405),(508,67103020661321796974485639),(511,1333122118241878024),(513,1153045213624918161),(518,1013422626637562001),(520,262474421489161483201370275844),(521,77380587377136758519431341),(522,139104932520089),(523,887298196832829572),(524,896305396087570564),(525,950348591616016516),(526,1884387),(529,1459208065542299652),(531,1044947826981871749),(534,112163609419908),(537,108203214751035349178564615),(539,1117016415599321208),(540,12027664488512367419398),(541,12027736546106405347334),(546,113263121064070),(547,126457663250566),(552,12147499033),(554,1121523315573915849),(555,855784544581083175),(563,2821383208459921340043965777265016786945097760),(564,15053020595190753755202),(567,1603350193733673013),(569,8782575547291691768124030245576754),(570,8486358059002946273454),(571,119860593524899),(583,1153060606586691772),(587,9335178522162772574365),(588,17181941917),(590,12027736547755672788998),(591,202316515500080),(595,139103321907359),(596,103370499912668569754288150),(604,140754468593854),(626,139104932700348),(627,544968543952085012),(655,129661795582611912733114394),(658,11363716799950899028004),(661,116010960257179),(663,140754468610253),(669,17614238568165740544017971682778382365),(672,262472305979671133941301526556),(681,626472923812645110623591669812),(694,11437274089914821238809),(706,14020088513050138124341),(720,16913375436),(730,1612349146650951735),(732,13134617772615780835396),(733,1126030763625996447),(734,3449129),(744,13208765039629252206630),(747,196270073970753),(749,206716307021879),(750,869295344537772182),(751,869295893689606294),(752,1441205211435089937),(761,8043708268174743437376),(762,15906472108),(763,100617461948569),(767,33551602663459632861003820),(772,131407076245678),(774,139104194666718),(779,126039962567322489535766548),(790,93998484012079937745469490),(814,1153058409308299448),(823,8302034753246612496544),(826,15385147574505182167100),(828,881451091441475228111125119037),(862,1751936540138848260),(863,1873533183140954144),(864,1787965337157812228),(865,11437512807084491948054),(866,1751958533056086060),(867,1823994134176776196),(868,1842008532686258180),(869,99516138307731),(870,126035128903311657187844116),(871,202868016463988),(872,11990861078954968186946),(873,176478864670768),(874,11437373174605322534943),(875,21761550277852453192908804),(876,101167352160388),(877,3350793),(878,940942028867043206284452528164),(880,3481873),(881,3514641),(885,3514649),(886,3547417),(887,136901480063140),(888,3383583),(889,3514655),(890,2150185509078721687468452836917285),(891,1013416031379726472),(892,16979828883),(893,8818399452329718177942),(896,11437512784544503603238),(897,1121496924475875481),(899,3547433),(900,8523301086194899755143),(901,126034501461787381667758092),(902,1783483730447679532),(903,14352044320389790793794),(904,1819512527466643500),(905,1842030525603495980),(906,1603340847750348853),(907,14942340130748496445506),(909,137454121574547),(910,3121461),(913,3547445),(914,292173496603584993958035767328),(918,3547447),(919,3252549),(920,7121289990349184696480),(921,11879620740),(922,2398355979149968146440),(923,11437445230550092865561),(929,3547457),(930,3252551),(931,1747438441694011396),(932,3318085),(933,3318087),(935,3318097),(936,1067474070583640221),(938,905324690440110215),(939,202317522141249),(940,16980582584),(941,80273342496868),(942,900800198816596040),(943,14610298737421724516418),(944,864771401797632064),(945,1134987379439861884),(946,80273342496854),(947,1544770410477125664),(949,569512266614744402236087009415),(950,1135030266031128732),(951,16980476129),(954,819735405523927094),(955,7416460411875863240837),(956,1035908187637710950),(957,1153045213558153376),(959,32644576221334235246886944),(960,3514721),(961,684627416702812184),(964,3416421),(965,3449189),(966,3481957),(968,35667370426254067268714534),(970,35667370448773167937093670),(971,3481959),(973,1008886589873487968),(978,3481969),(979,810728206269186100),(982,14020088509751603462195),(983,657604719426961424),(984,69822587354720235020370070),(987,3449209),(988,1153060609605869629),(991,3726535069854014521382),(992,13135468948546837192724),(993,801728155383677075),(994,36574359997397222918848544),(999,26296534901074886576562205),(1003,1130509071935774876),(1007,828761849185116310),(1008,1878056574514593845),(1009,9445872497403911995549),(1014,15436406927),(1019,14021128846212858519629),(1024,1603338098971279413),(1025,120959769264262),(1032,69521425837985653746557078),(1036,76472859994754360032903313),(1041,8782545832500836729427037855678495),(1042,1139534414273069190),(1049,69521536486930945859100822),(1052,36574359767707044047749149),(1055,819741999438700567),(1057,824256599485046934),(1058,711649014467035166),(1065,53803323994527478711566364),(1068,114861087508179586625601596),(1070,1387164214124494868),(1071,1134992872366907445),(1072,4612208486566060204064),(1073,419247152002633912475140212974032112369668),(1074,9445746396615218036881),(1075,51177630859696522518938014278050021382),(1076,936859236700397701),(1077,101167217918089),(1078,140754199945369),(1080,1387164214594281522),(1082,108207347366689597001867360),(1084,13208364209366677250121),(1086,1139548159443050557),(1088,139104932921569),(1089,136904768757944),(1090,1333091880396857361),(1091,119860593524836),(1093,139103389237426),(1098,1117012568181407864),(1105,9335065932172424052917),(1109,6678505075586893078685),(1110,10957888456720655335460),(1116,14020088509751603200059),(1119,1396163716931960851),(1120,8486371573100363292846),(1127,1657384041869484049),(1131,7268841412844082880644),(1133,9150409303414520447096),(1135,107605761662528338814009397),(1137,68726255222837),(1138,3456759802610970310560007358970267057571020804),(1139,12214804599),(1140,11363757363134139375652),(1141,1711436586065633340),(1143,1116972980930379896),(1145,123710025072775),(1151,11363649248705133125652),(1158,5608368697541545656344),(1164,8264573720276410548248),(1169,7379512865133846511646),(1172,262474118335261271873208705030),(1173,14905446623357811671084),(1177,76169742915970285777748092),(1179,990898033041580185),(1181,1139511323186667673),(1182,123157517115446),(1183,626473226892776309469433274421),(1184,828761848849604741),(1185,105015844151461),(1186,779213455983091866),(1187,106115691282594),(1188,905310946544763025),(1189,1013430876397641888),(1190,33551491928950896100589612),(1191,869298094323679385),(1192,3383639),(1193,886458764233247921232484286486),(1194,3383607),(1195,3416445),(1196,11437512784544503578671),(1197,140753462083795),(1198,66498963579883554308505740),(1199,2056412),(1200,140754468831452),(1201,11437512784544503603222),(1202,11437373172956055117855),(1203,689133764974657566),(1204,14094508165),(1205,16845971589),(1206,3121521),(1207,93091568025196665124397081),(1208,139104932954332),(1209,8707854093673298853940),(1210,1157564209166024768),(1211,1157562001754161216),(1212,9297884160865784561694),(1213,139102986444988),(1214,140754468700333),(1215,3121473),(1216,141303955292224),(1217,869283245211238424),(1218,139104932823228),(1219,139102986444981),(1220,136904701452472),(1221,1013431976714576032),(1222,123709823656095),(1223,1139534415548293293),(1224,16980582632),(1225,139104932913353),(1226,8264699857353216622664),(1227,141295566651456),(1228,1391668913867513909),(1229,11363739315200122454036),(1230,2892097),(1231,2629941),(1232,160950945671151468505186172948),(1233,123709152665801),(1234,140754468831420),(1235,11437512780696078565398),(1236,139103322210492),(1237,2629943),(1238,14765629641),(1239,9150409306713055330424),(1240,136901815623861),(1241,3514653),(1242,262470492037476332793191841836),(1243,103366442524819),(1244,9445602261634255151257),(1245,1126026915335233695),(1246,11806208974138932191257),(1247,860289795288826018),(1248,824258248752439446),(1249,76472860116356497841340573),(1250,716158662683574408),(1251,16980263069),(1252,1126024165750956215),(1253,1044947826982305928),(1254,7674552683927042113669),(1255,3416373),(1256,8560226109437798129797),(1257,13758963869),(1258,14020088509751603241019),(1259,287221736372624968617094840352),(1260,6641553030194527731764),(1261,725163659089330240),(1262,725163659088871452),(1263,1139547610023387289),(1264,36574359997397223053164576),(1265,1153060609606779084),(1266,1153045214430617760),(1267,1013396238090027144),(1268,136904298733721),(1269,3383655),(1270,563006585048588341),(1271,71939277553794800009076881),(1272,16980385980),(1273,1153045213624918169),(1274,1802387),(1275,9445746390018014355616),(1276,1333121018596032550),(1277,8117414157133750182035),(1278,3121509),(1279,292173496603584993957834391574),(1280,3726535069854014373908),(1281,136352864329753),(1282,175926223011872),(1283,17181941980),(1284,75262642718388286111776792),(1285,2531625),(1286,1441240395807162416),(1287,106389051217826614903808017),(1288,711647912471830561),(1289,17181941985),(1290,228702781145120),(1291,209461327659040),(1292,1121498015665127448),(1293,162732083298340),(1294,1441187618913255441),(1295,16644489335),(1296,10957658747848140128288),(1297,100063947628598),(1298,83566440783896),(1299,287221736446443471758726299680),(1300,287221736446443471758726266900),(1301,8389501014),(1302,6789226075725002719382),(1303,2398324448454615752726),(1304,138000387637410),(1305,11843372712352948256828),(1306,309520072655074539185241554980),(1307,14020088513050674995245),(1308,109959552278600),(1309,9445746389468392448153),(1310,1121499673590669476),(1311,69823804902881143901438114),(1312,869298644079460514),(1313,851279847053607069),(1314,309520072655024979795983597600),(1315,141303955292260),(1316,75566055071195379098968221),(1317,990912328638914717),(1318,1333121019401379878),(1319,2924841),(1320,101167217918125),(1321,1121500773102297238),(1322,3481897),(1323,11437512784544772055078),(1324,1126030763424727199),(1325,11437373174605322436639),(1326,140754468847806),(1327,1720413),(1328,14020088509750529458227),(1329,824246153520529555),(1330,130856783405215),(1331,98964436066356),(1332,62870046267194771252543621),(1333,136904768413849),(1334,15638249545),(1335,8117553784115428581533),(1336,1134986279256596529),(1337,93696104744499372399837215),(1338,1711436586065633372),(1339,53199193175658590463164552),(1340,13422764129),(1341,136904768397465),(1342,101165808427017),(1343,76169411045734638519992476),(1344,11474397264393022095380),(1345,19647332212727234408218646),(1346,1802309),(1347,123158724870169),(1348,35062833720461608985346084),(1349,11806479192864883712025),(1350,136904768495769),(1351,1333105625097617433),(1352,633883637795502616463772221585),(1353,77378373745326614956474513),(1354,932341340871843994),(1355,136904298733752),(1356,86871620378757),(1357,8117414164280642871441),(1358,139104932970718),(1359,103915728519312),(1360,77380070868302694383354000),(1361,103366442541237),(1362,68009198656824039009697952),(1363,7121258459652959707260),(1364,1153058958661370015),(1365,828754151395762311),(1366,6789217068524942598277),(1367,35062907538965853551067172),(1368,633883637574137181230851162269),(1369,13208422764408774385734),(1370,9445746396615486808224),(1371,8117414157133615865989),(1372,69520245219352135872159897),(1373,905324690909896837),(1374,309521886043794948980335935524),(1375,1605725),(1376,9445768899768740126880),(1377,71938096822548198350643345),(1378,8523251547150365376687),(1379,633883637721715641268445642897),(1380,1396180210076278806),(1381,869295895434641574),(1382,846777897163235461),(1383,1333121019401314312),(1384,1044962122310688903),(1385,77380587377133459514605728),(1386,37783433390988083417710640),(1387,1139537712271302818),(1388,8523224525002509566087),(1389,136349106503729),(1390,68009493737162027396350088),(1391,141304224751680),(1392,9298023808193663434908),(1393,140754267127919),(1394,1076461478293684399),(1395,77380587359119061139497122),(1396,824258249356419222),(1397,170978420703292),(1398,100066162565253),(1399,105562780467249),(1400,137453853196399),(1401,13577366643733887983633),(1402,6789226077374270161046),(1403,8117414159882596360325),(1404,13208413748962578186278),(1405,13208332683068834390054),(1406,83572547788824),(1407,981897982155882520),(1408,138548129792049),(1409,3732416506929978754610264835981447),(1410,124258908258427),(1411,1117002666804437017),(1412,9664495665),(1413,900803498022150168),(1414,16980386002),(1415,1130534910794539170),(1416,1139516821281816738),(1417,122407650373614628820762655),(1418,9445602261634724921488),(1419,14093983877),(1420,1121496923267915929),(1421,9297978754048064987190),(1422,9298059818841827450941),(1423,1153060607593504972),(1424,1153058958997176526),(1425,9445732860525622345887),(1426,815249949449183366),(1427,574464933503090080909326614660),(1428,810733703222796349),(1429,138546787590261),(1430,16912425077),(1431,950367834143244420),(1432,120957151789188),(1433,6752319063033396625460),(1434,16711688345),(1435,58035486826500206619902108),(1436,61964864639088881522802824),(1437,100615985537171),(1438,139104932864184),(1439,309517050082244044739341418528),(1440,8117414170329366134941),(1441,15385147566807594008612),(1442,15906472101),(1443,13909408040910829879332),(1444,15906611365),(1445,262474420603587145679784525828),(1446,11363716799951167463444),(1447,24696938561),(1448,869296994543485073),(1449,1878060425019826196),(1450,15053020599039849799746),(1451,1878069772278341692),(1452,24696938544),(1453,292173496603584993957834522646),(1454,9150454357554480742416),(1455,207261163356168),(1456,15906611372),(1457,1396163717401862163),(1458,62871780364728738858016908),(1459,112163609419941),(1460,1013429776953188487),(1461,13208400238163696074807),(1462,7674777890300112208007),(1463,1153060609606656188),(1464,9335183041156771029112),(1465,981897982156210240),(1466,11437512798288398925831),(1467,16711950520),(1468,139103120662711),(1469,9445602263833278406813),(1470,8302034753246343725201),(1471,16846127300),(1472,30830486416546749686530052),(1473,1603350193733673028),(1474,9445872507299181199522),(1475,1711506404651393084),(1476,9445602263833278414911),(1477,1013429776952729733),(1478,1711436585663029340),(1479,14020088509750529499195),(1480,14020088509750529450013),(1481,126458804101254),(1482,139104060186812),(1483,9150449855054633795736),(1484,13134604257418381795333),(1485,2804229396311583113222),(1486,106115490046133),(1487,71937838568131166416920721),(1488,869295345343078550),(1489,1603345246199783460),(1490,93696104699460627078701094),(1491,15235514564),(1492,1819512527936503857),(1493,126035128903320456032649284),(1494,1008928926910234782),(1495,1459210814321369092),(1496,2150098845719631841347876782391300),(1497,109957673042001),(1498,139101174423733),(1499,13134604257418516668484),(1500,108312969494662),(1501,162730271219717),(1502,1121523314298642585),(1503,76171551124774360572231870),(1504,1333121018260299781),(1505,13208413752811003355174),(1506,13134824938198639878212),(1507,93696104699460626340372505),(1508,13171497719174300844068),(1509,8560329705973257527431),(1510,140754267521087),(1511,13134604253569890156549),(1512,5771796517),(1513,119860593524822),(1514,10957888452872163065892),(1515,130857119236286),(1516,1612349146651205687),(1517,3800484181233130405896),(1518,4058747622506749100040),(1519,7708197100478817945882237258399780),(1520,37782658546663396620116021),(1521,1612345298226110519),(1522,11806208975238779363357),(1523,14094499972),(1524,1008926177124515936),(1525,981897982156275909),(1526,2941239),(1527,309521886338974364513270726688),(1528,15827450544176243048456),(1529,139104932954300),(1530,139104932839614),(1531,1657393389127729200),(1532,1126021966526472382),(1533,138001058799780),(1534,140754200043701),(1535,13221855397),(1536,16711688376),(1537,1612345298024710199),(1538,77380587633858430155210914),(1539,6936791021114619043994),(1540,981897982156275784),(1541,262470492037476332790507159556),(1542,14020088509751603462235),(1543,122113314174702019414515744),(1544,37782658542144952243322909),(1545,8560226109437932347527),(1546,8560329705973257519238),(1547,31132238211059700178616342),(1548,31132238179530653422575638),(1549,31132238211059700178616328),(1550,1333122118241878052),(1551,9297992278594801811480),(1552,13208400242012120834086),(1553,8117490733720645378193),(1554,1139547607204798626),(1555,109957673041945),(1556,1153060606720876727),(1557,6789217068525882196125),(1558,101167217918013),(1559,828750302635237509),(1560,139104932602040),(1561,1657384043010195473),(1562,63778253305456582278062212),(1563,6789122482486937452679),(1564,828749752879423623),(1565,8154384229017440518280),(1566,101165808427143),(1567,110514140446885),(1568,101167217918084),(1569,52896666541324006669254792),(1570,16980582625),(1571,169877768011784),(1572,1657384043010400304),(1573,16980123805),(1574,716158662683459719),(1575,1126036810940031166),(1576,15385327720139007500380),(1577,126455716831366),(1578,13134604257418516668452),(1579,68726255263797),(1580,9187491980684071280800),(1581,287232618107021609373897474084),(1582,486445391383289909),(1583,2072801),(1584,77379443584413201310408854),(1585,14765596805),(1586,36574359997420865170718788),(1587,1013430877135978650),(1588,1135026966690889852),(1589,140751515803838),(1590,1044962122311262409),(1591,72241804224151581202047130),(1592,557121078272726585324201902213),(1593,1441187619047473169),(1594,77379554422519023688474774),(1595,1153052361591742654),(1596,136904298635417),(1597,1605811),(1598,864792845495762997),(1599,1603347994575921205),(1600,228706539716724),(1601,869296445055221784),(1602,2150098843603716468584701136879620),(1603,11437373172956055117849),(1604,1153060608667033757),(1605,1040455772629680294),(1606,13208945181965079560262),(1607,15906414764),(1608,1153052361591603359),(1609,1139548160517439645),(1610,11806353092075787255839),(1611,136904298651829),(1612,140754199961781),(1613,16712007873),(1614,175926223028284),(1615,1387144422915153940),(1616,9445746397715132317841),(1617,2924853),(1618,761925),(1619,900825484429361177),(1620,1013416031379726486),(1621,1153045214430224541),(1622,140754200355017),(1623,16712007905),(1624,101165808427031),(1625,15101214877),(1626,136904298733749),(1627,8302034746649542385821),(1628,1153045214430232735),(1629,1333121018596032520),(1630,37782953658532082238308398),(1631,1126036812013772990),(1632,3726512549107098583048),(1633,69520245219352135872135302),(1634,905324690909896849),(1635,1333091880531075089),(1636,229256563826741),(1637,869295344135118998),(1638,100617461899396),(1639,217710416314417),(1640,206716307161189),(1641,309517654397566396360810561565),(1642,30527775292244085549768724),(1643,1153058958661312671),(1644,1333105625097601049),(1645,14610298723676822274079),(1646,869298094323564697),(1647,67103463518288104782012566),(1648,75566350228087963141791897),(1649,1441220604597878829),(1650,13909408048608418054221),(1651,126455515504783),(1652,725163654659670032),(1653,123324010841229073163264048),(1654,487303957775049238012145730433519987081220),(1655,141304223498304),(1656,162736915218470),(1657,1121502422502916148),(1658,1153058958460068023),(1659,106113812078646),(1660,76167972019532010070442038),(1661,1044949476248707141),(1662,8301904131263621775513),(1663,9297875169613139968124),(1664,76169115758204124943908988),(1665,981897982156111924),(1666,6678424000340991131676),(1667,202317387923521),(1668,14905446628856175190060),(1669,9298172442926567202940),(1670,1139531664151806109),(1671,140753462124766),(1672,869299744128016546),(1673,140754200043703),(1674,5756032705080064180249),(1675,12349513891),(1676,9335169481973605072968),(1677,1153052361390153887),(1678,1013429776953188515),(1679,140752388079727),(1680,1603350193599184932),(1681,5608458752490387791896),(1682,1333101226245627912),(1683,1013398437112578076),(1684,981897982155915292),(1685,1008928925768999008),(1686,8264965591174996852832),(1687,1013398437112872990),(1688,11363716799950764785709),(1689,1139547610426384585),(1690,9150301217023463555192),(1691,9150598490336890331256),(1692,67103020796430335752716433),(1693,1117015316825890936),(1694,5645383803774993989662),(1695,6789217066326187851933),(1696,3023169),(1697,139104932561068),(1698,1044962122310926447),(1699,6641544022998964535348),(1700,1013431426018943123),(1701,202317387915312),(1702,137452846440607),(1703,1117016417612955768),(1704,8560325188629600206982),(1705,9297983259302731743356),(1706,7674777890300112265352),(1707,1153048513099751631),(1708,11806776430441095626784),(1709,126456051982423),(1710,8117553768722198667404),(1711,1657385142521823249),(1712,3984857043629741932592),(1713,702645111263600673),(1714,9150310227521655734288),(1715,1657384043010334737),(1716,1153060608331727055),(1717,15681592505930850164789),(1718,77380587575314384449536160),(1719,131407076245671),(1720,9150490368207477612664),(1721,8560329705973257265287),(1722,5354796317494725334120294602817540),(1723,8264843959344669401113),(1724,1076480171736342663),(1725,140754199961753),(1726,62569327476838052316414088),(1727,4058770140504751734804),(1728,1153060608264356014),(1729,9445746396615621025951),(1730,9187302795410767290504),(1731,1153060609606779089),(1732,68009751991577410062631048),(1733,9445746396615687774361),(1734,1004404982089474194),(1735,206716575621238),(1736,14020088513051010834524),(1737,1139547610023469239),(1738,125732085710601214736392230),(1739,1130507972356915350),(1740,8523328117690885988497),(1741,11363716796102272516101),(1742,1612420065151197239),(1743,9445872500154771439775),(1744,65894058146376852752597022),(1745,900819986871140377),(1746,68009715161141307633746065),(1747,76473745379874716437102644),(1748,1139537714083274914),(1749,68010194821523219953098885),(1750,574474002033377885389801816116),(1751,9187519003378930417736),(1752,5192923324204900933564548378787892),(1753,900818887359496217),(1754,9445854489055131861064),(1755,9445872512799289622648),(1756,900803494868082712),(1757,11437841561061196996639),(1758,1139547610426237087),(1759,123160269267102),(1760,1139532215585505332),(1761,911201249501673743506635751489),(1762,7674732831760427630725),(1763,1033125766064871882756),(1764,1878121997671039029),(1765,15385593484743019036725),(1766,14942159966419147726854),(1767,2213848006016091979784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115e438845713f1 0x21c21adcdcd06b5 0x178c62e4dcd858e 0xf64f5803c9ba3) (w 0x374e19583291121 0x375617082cb1735 0x1ca452a87970501 0x1ba630b86e88503)) (q (w 0x80c23b84ef0c75 0x17344c84dd78402 0x3d407787f49bb3 0x92c12783d49bb7) (w 0xe661cc8d429bbb 0xb1c62e87b910e1 0xbe45f68bd88f73 0x2fd454e83a50bf2))) (q (q (w 0x107c38a4bed8446 0x377e28688f69a87 0x2fa26f0c22315f5 0x31da6f1c5490ab2) (w 0x14344024de58786 0x4c46054de78a22 0x7a44a54131826a 0x37963038de49817)) (q (w 0x181411884430b8d 0x153c6c38c0a8c0b 0x13542c94de98cd6 0x37b626d85929bd7) (w 0x228a540ca81190d 0x143c4044def8632 0x17346de8ddc9be3 0x21b46bd865b0732)))) (q (q (q (w 0xa0417f4dbd8972 0xb1c6fac2231be7 0x33c26fbc64f01de 0xd4c1ed4df9853e) (w 0x18c458643db92aa 0x361c1f9859a9bf7 0x91a6fecdfb0d22 0x361a6ffc2b3060e)) (q (w 0x106a6fdc54f1bf6 0x17c0ad4e0188ee 0x88c130415b856a 0x15cc2cc42618e0e) (w 0x26664cc87b89c07 0x21e457d82870611 0xb240138b9b0d82 0xd4c43882e10196))) (q (q (w 0x169c24085e3172a 0x167c10682251002 0x1e243de872318fe 0x195c3d989eb0f6a) (w 0x377a013c6410c96 0x2e8c13040cb8a12 0xd5c6074261841a 0xd5c1d582a486af)) (q (w 0x21e60308d24854b 0x13dc09284f11869 0x3ec20b4afb98c6 0x318c57d84fd01fe) (w 0x9e013891495f7 0x2f0a5d1c1c515f5 0x2f0e31f8c550476 0x13ea607c55d15f5))))) (q (q (q (q (w 0x73c2034c7f8852 0x9dc2fa4d25878a 0x1fcc0dd87d084ef 0x3816050819a9bbf) (w 0x1192703c26d0579 0x2dfc3484e0980e6 0x2e2614f8b889c17 0x346a176c2ed10b5)) (q (w 0xa241244d1b8c0e 0x2b5c013889a8493 0x2972013c8770712 0x25842f186110bf2) (w 0x12e46f14e0d8566 0x1e941ee83a51c1a 0x195c3de87bb0e86 0x18fc01388c70566))) (q (q (w 0xd4c284864b1226 0x212c6dd84b8804f 0x20246148d251166 0x9bc1b180dd118e) (w 0x244c2fa88df0f82 0x1cb439187890bc6 0x190432b87bd0f6a 0x378c4d284950c96)) (q (w 0x19ac348855d1056 0x20223e0c509004e 0x19dc4638aa70a22 0x2d944254aa79136) (w 0x6840dc81a70fce 0xf8c1d284b896cb 0xacc68384c116ca 0x1eec3a187a5154e)))) (q (q (q (w 0x9d413c86570f7a 0x17d431f824b04de 0x12542f1864b1226 0x15744158de3134a) (w 0x1424013866b0d22 0x157468640278f82 0x21c46ea87e084eb 0x10f42e54279841a)) (q (w 0x125a3e0c45f08ca 0x10d41e044978aba 0x2e8c44b43c18bf6 0x10d641e881d10b6) (w 0x225a4d2caf10c21 0x3c41f449239246 0xfa60e28c0e81e3 0x30fa553c00d0835))) (q (q (w 0xc6c178815d14a2 0x33bc013415d85a2 0xacc3e24af18a12 0x303e50980ca96cb) (w 0x26a46e183531419 0x1d0c2a782b30cd6 0x26a63dd87a50f7a 0x283606586a9181d)) (q (w 0x31524d4c6a91351 0x18fc1068dcb10fa 0xc2243ec7891226 0x8fc5db801f0d82) (w 0x89c19e841f117e 0x13f4274822307fe 0x57427b88b310ea 0x167c46e887d1136)))))) (q (q (q (q (q (w 0x1e243de87070e5a 0x1ecc4f582250f6a 0x192c31f8a0d0cae 0x244c578866b0566) (w 0x9e2184c0270a12 0x20041b18c550902 0xd5a19ec789041a 0x7c36b86c70372)) (q (w 0xffc11388bf047e 0x226c0ae88b30446 0xc242ae882b067a 0x27ac1128af10566) (w 0x1d0c39687070e46 0x195c3de87b50f66 0x192c489863f0b3e 0x202448b88dd0892))) (q (q (w 0x14442848a0d004e 0x8962778a4a82bb 0x11720aecc5f02b9 0xc5a184c4650092) (w 0x1adc509433d820e 0xd5e284815d122a 0x195c1ab89a91195 0x2454325891f0c7e)) (q (w 0x2f920aec50902ba 0x125c415435786c6 0x1b1c07882288903 0x8a61d38d090e1a) (w 0x221243ac1e116f9 0x2774240487d856a 0x1b54240c35306c6 0x18fc10682c705c6)))) (q (q (q (w 0xdda442c5091226 0x9961ee8265034e 0x9d641589dd04e9 0x1a2c1f281a115f5) (w 0x2f14179437786a6 0x13f42f18639083e 0xf8a345c69309ee 0x18a4166821d04ca)) (q (w 0x99636a8a5b075a 0xe943f381b907c5 0x10f42bd86a513de 0xddc3458de30c02) (w 0x32c132884b04ea 0x245c33b88851136 0x1c8c396874310ee 0x195c3da87890f7a))) (q (q (w 0x19ac489863f0c96 0x2bc401382b302ba 0x17a449440278a12 0x125c1a988df07ba) (w 0x208c0d081a71056 0xe43918743122e 0x2934159820d048e 0x115a132c9130e0e)) (q (w 0x212c1e881010902 0x1c8c383891304ca 0x99645982b30cd6 0xbbc0d383530f89) (w 0x24ec168831b1056 0x22cc132889b1232 0x1ef42d68809004e 0x192c32b87b50f12))))) (q (q (q (q (w 0xacc0ae89130c7e 0x317c288850915e2 0x1a4c5a282f2804f 0x9960da8a0482bb) (w 0x240213ac2330679 0x9c19ec91b0a0e 0x21741ad887086ef 0x125e2eb8c548903)) (q (w 0x175e2e6899106ed 0x198a345c50b1009 0x175a411c3210b9a 0x173444045d798be) (w 0x221650188129103 0x36d2345c5070d15 0x175c1bb868b1be2 0x15746de8de291bf))) (q (q (w 0x24a61bb83d7140e 0x24ee0de81c30fa5 0x15646de85071811 0x281c1eb855d0a92) (w 0x21c2494c3771252 0x6f41b183e5133e 0x237e49488de9323 0x18e4649849102b9)) (q (w 0xe544e384fd0c62 0x1f8435f415d8aba 0xddc35388de872b 0x124456f83768923) (w 0x237e28388c28d7f 0x1afc248836117fa 0x237a35fc5d706ee 0x12441bb86bf03e6)))) (q (q (q (w 0x2ff40f983608d7f 0x124435f8975118e 0x31141bbc5d706ee 0x1aa450983768923) (w 0x1c409446bf86ee 0x2fcc2728b449253 0x23324bacae7147a 0x344a4cfc8a10b0a)) (q (w 0x2cfc44e49a98d72 0x292e1948a66941b 0x32f45aa849f0b11 0x228408983d90e26) (w 0x127c1d58958893f 0x2e3c312861d0cce 0x1e943c086830d12 0x1cfc3a0895512ae))) (q (q (w 0x21841f287390e76 0x6f429e8a4b0566 0xcac4488a1906d6 0x226a24fc3290226) (w 0x2074453849f0d5a 0x87464249598652 0x1d7c29b8dc69497 0x244a360c3d90d82)) (q (w 0x15d41424a6798ae 0x2bc64a68cec95bf 0x18425a2c2b31321 0xe8c2df4b7d8bca) (w 0x19b46c343a38b82 0x15162a285930a8a 0x1f52336c0271189 0x1f725e2c1bf035a))))))) (q (q (q (q (q (q (w 0x2f965e288410356 0x33d2029c053062d 0xc645694c098ade 0x369c01388a495a7) (w 0x1a341c68d6c981f 0x1adc2a785d70d22 0x1a3635b8ad306c2 0x175c6c989e516e1)) (q (w 0x2b4c1b080270a9e 0x22222ebc6b70d1a 0x3aa346c0271b26 0x1adc60780dd0dd2) (w 0x78c41a854f05ee 0x204c2bf83d7124a 0x9c34685d70342 0x3ae2a78def1b26))) (q (q (w 0x175e18c854f1145 0x2f4406e861702b5 0x201c3f289071052 0x20642a789c31132) (w 0x56e2eb80eb0d6e 0x175e2a786b71bf9 0x3ae075887302b6 0xb7a0adc789176d)) (q (w 0x1eb2075c0eb03d2 0x186434446178c36 0x152c11246858d0a 0x62c5c7870c844b) (w 0x1a266848b5a8317 0x13f427c85230abd 0x1a366e988a48a47 0x1ba63ec8073112d)))) (q (q (q (w 0xafe1278255057d 0xd223d6c36f1a61 0xd162cb83450aa2 0x11a240cc63901a1) (w 0x16e432b48a38a66 0x16e631f87b70f16 0x1a043c4861d1901 0x16e43e3863f10b2)) (q (w 0x1e2e1918b768b73 0xac40308a21048d 0x19a43338cbc8f8f 0x28861638a809387) (w 0x8fa540c0271131 0x1c1c1048c5504c6 0x98e3da87890f7a 0x2234569cc5710f5))) (q (q (w 0x2e3e62b87a696b7 0x7f4100832905e1 0x32161b283dc981f 0x1ca452a8a4d10f5) (w 0x222460787a707e2 0x2c00a87610446 0x1a9c6c04c938022 0x94c64983a516b6)) (q (w 0x222460787a70b5a 0x2c00a87610ff2 0x315c3ad42538022 0x94c3ba8415111a) (w 0x222460787a70ec2 0x1fe400a800b0022 0x12464c9849084a7 0x94c43f8ad3111a))))) (q (q (q (q (w 0x22244398c0f0f4e 0x2c00a87610ff2 0xbcc42d42538022 0x7f4100835306ca) (w 0x2d6e286875c95a7 0x21ca607c6711bad 0x2c00a875d0a1a 0x2b4c3404c938022)) (q (w 0x255c3db86570c3a 0xacc5be87a10f46 0x2c00a875b0bca 0x543b0863d0022) (w 0x1d92676c0110016 0x17e4676888d004e 0x33b6008800b002a 0x33be27e85310d09))) (q (q (w 0x17946c787b512ae 0x171c229875b15a6 0x9c446864b0b82 0x21fc6498ced10e6) (w 0x543b0820303fe 0xffa101c0110016 0x1ebc09282b100ae 0x20ec0728949038a)) (q (w 0x1dd411186d505fe 0xbc4179831b073e 0x9640fe8201049a 0x9c10186490ec2) (w 0x93600580150022 0x189412688710f4d 0x2b4c27e85310d06 0x1c8c383872d0eb6)))) (q (q (q (w 0x195c3da89570f7a 0x18f410186490ec2 0x540088027111a 0x17945db424d8016) (w 0x1ed43c4824d083e 0x80c324875b0cae 0x54013888d0c7a 0x94c5ad80110016)) (q (w 0x1fe4008800b002a 0x107c2d18cee8407 0x2c00a8764849b 0x155433742538022) (w 0x80e101825284b3 0x2c00a82610eb5 0x27ac3c486410022 0x195c3de87b50f66))) (q (q (w 0x11da129c6410ca2 0x16642a1854d09aa 0x153455a42618b2e 0x15cc2b784770b47) (w 0x2222130c6b104c2 0x1fe41298477966a 0x80c3fc8cf70406 0x216c1c482ec84a7)) (q (w 0x19be19282f085db 0x7f4100825310b6 0x238a129c2030ff2 0x11b460747af86e2) (w 0x11dc1014ab588e2 0x11de28a85130ff2 0x21fc2e486af0cc5 0x1fe410182530656)))))) (q (q (q (q (q (w 0x94c285876484a7 0x144e008800b002a 0x144c47785090ec9 0x21bc008800b002a) (w 0x1042d7447788ee 0x1d3421140418b62 0x14ce2998c0c8a27 0xbb616e832705d9)) (q (w 0x16be38c8d6b0e3d 0xb9c06e8c891035 0xd8443942e7858e 0x8342d782e68cc7) (w 0x1de443d8dd10c8e 0xbb435a87a70cc6 0x44c008800b002a 0xb9e3bc89ed111a))) (q (q (w 0x21dc176c6b90cb5 0x1724173466388ee 0xc843d387750cc6 0x440058253064e) (w 0x11dc43b8b77002a 0xb9e2a884fc84a7 0xcac3c1850f0ec9 0x1d6c129875d1802)) (q (w 0x94e00880150016 0xdac41d81cb1035 0x6841f183e5075a 0x23ac4b68b7c8cc7) (w 0x1ab443b474d8566 0x143c3ae481b88ee 0x206c4398203195a 0x44005801504a6)))) (q (q (q (w 0x206e68b885a8ebb 0x641b581b51489 0x15b2437c5310aa2 0x15dc39c884512aa) (w 0x1d842cd85930cc6 0x80c008800b002a 0x2ad42e6886f1a3a 0xacc11186ad195e)) (q (w 0x21dc40d831d0eea 0x1d743bc820308ee 0x2c00a82530ec2 0x223432185e50022) (w 0x1d844468b8f05ba 0x44005801504a6 0x11dc43b8c4510f6 0x198e2a1859684a7))) (q (q (w 0x8060fe82010cdd 0x992337c5110f05 0x17942dc426586d6 0x23bc28882028b73) (w 0x4400a800b04a6 0x19be0f4866e8ebb 0x21dc337826116b5 0x2c12988ef08ee)) (q (w 0x1d943ae8011002a 0x94e00880150016 0x94c20d841709f1 0xb1c1b289fe84c3) (w 0x11de2f5867e882f 0x221a337c2d11115 0x250c205475d98ae 0x2c3c2024761880a))))) (q (q (q (q (w 0x30523bac6a30812 0x2140b447798b92 0x134415a86149037 0x15d40e883f890df) (w 0x21fe0f4898a87f3 0xf8a2a2c6a90a89 0x13c565488b9a12 0x23be1688319069a)) (q (w 0x1d9607e81030ec9 0x9824b6c6ad1955 0x2da400b898b801a 0x166c2b78a4589b6) (w 0x2ad6356859713ca 0x1cec565c9570d09 0x285e50b868495a7 0x13e2587c36b036a))) (q (q (w 0x21c25adc0d116ce 0x29864e7895714c2 0xf9250ec1c31439 0x2a225b3c2b1035e) (w 0x269a5c7c2230b3e 0x17945a14c0d8446 0x322601984fc981f 0x77c06284b10175)) (q (w 0xdee15c837a83bf 0x289a10cc2dd0431 0x3212513c64506ca 0x1cbc2114c858566) (w 0x30566b98c149927 0x32ae2ad854b0019 0x32242a685430019 0x33be066816899db)))) (q (q (q (w 0x33de06e837105c1 0x13e2686c5270295 0x17b43424d1d89e2 0xdac5b24d3186e6) (w 0x2d7e5af86569ad7 0xe6e0b5839b02e5 0x35b61b581b907c9 0x21c26b9c54b09ed)) (q (w 0x19e26c0c2c70b5e 0xc8c09346798c46 0x369e2a885949b27 0x36d63ac8b771239) (w 0x4b427b802d165d 0x7742a882e7187a 0x36ee2bf8db4965f 0x285a6dec1af18e5))) (q (q (w 0x11c42af4dc39652 0x1224681455f88d6 0x30026e5c521095a 0x2a5a6e8c8910d1a) (w 0x1a3632a88910d1a 0x153c2a98d9f1b61 0x1e822a9c1d10d66 0x15446838b291596)) (q (w 0x15dc4f985970982 0x154c453889d0bca 0x154e5bb8dd303a2 0x2b2e26f84d91a05) (w 0x367e5798d411b79 0x355a6d8cad31ad9 0x367c4b94d578d5a 0x25ce26d848b112e)))))))) (q (q (q (q (q (q (q (w 0x2ca45f7862513fd 0x229a6eac6430bca 0x25cc6c58dd5140e 0x28641d6865301ea) (w 0x1ab444e86550226 0x1ab432f81af1132 0x79c565859a92e7 0x1f644b9868c9b17)) (q (w 0x1a7a346c6ad1b16 0x153434649739542 0x15bc2b9883d1a06 0xeb46b0468d8aee) (w 0x774260883d1652 0x2a862cb859303a2 0x20746e181a71079 0x2a8429885510aa6))) (q (q (w 0xacc50988a70bca 0x223c346889d1ba6 0x154e3568b771af6 0x13c460a80510f4d) (w 0x152c4ac468d8c6a 0x1d0c2f049598a92 0x135c2c487d90f0a 0x340c21e84630982)) (q (w 0x2f9c27b853112b2 0xeb40d9868d01a2 0x196c33088910242 0x159c599888f151a) (w 0x226c6a3883d1132 0x141c44b468d8aa6 0x226434685c912b3 0x2262346c5531136)))) (q (q (q (w 0x18042e24a138a0e 0x225c509889a9543 0x154c27c84291667 0x12242324d8b8d1a) (w 0x340c222842b18c6 0x13bc60a801b096a 0x29ac0908d8b0c6a 0x1c2a9889b0cc2)) (q (w 0x284c44b401b8d1a 0x226c00d85c90d1b 0x343c2e3401b8aa6 0x12dc4e6855e9427) (w 0x134422f87d9088e 0x1c4003889b0982 0x135c6aa89cc896f 0x1b0c50c49cd80e2))) (q (q (w 0x81401a8165025a 0x1e84312872d1686 0xad430a8ad50f56 0x44c2af89cd0fb2) (w 0x17942a986430cee 0x30ea0b2c0710a62 0x5946818447888e 0x154c0038071096e)) (q (w 0x19dc44f88990c9e 0xad40d8877e82cb 0x122468184d70fb2 0x1142b3845f0982) (w 0x351c130883d00a2 0x39429884f302ca 0x154c44d801b1132 0x225c27784f10bca))))) (q (q (q (q (w 0x6c632a8dd082cb 0x1e3c111872d14b5 0x351c5db888f107a 0x13f4631841f11ae) (w 0x216c536889702ca 0x190c00d889f1132 0x20f225bc1b10bca 0x4b46a38a190daa)) (q (w 0x29b444b86e90852 0x185c3ec8b2903b2 0x1e843e48d670d0a 0x1e3c3c4878d0e5a) (w 0x13e452f841f176e 0x227c44c8113096e 0x154c44d86430036 0xbfa25bc1b10bca))) (q (q (w 0x1e3439687c90c2e 0x297c20f8bb70f1e 0x2864111864309f2 0x378421a46c38226) (w 0x1e1c39689eb14b6 0x107c2798bb70f1e 0x141c0b244358446 0x127c361843509fa)) (q (w 0x6c425b86611432 0x226432780e50226 0x226c321801b113e 0x229a0b2c5e50aa6) (w 0x367434e41b18eb2 0x377439c857b13d6 0x12e41d2839907c6 0x152440e8d03037a)))) (q (q (q (w 0x1a9c50384990ab2 0x374c50c82b30cd6 0x44c0d883230656 0x6c645385531136) (w 0x6c444f899306ed 0x18b20d8c8a70aa6 0xb3e16788bf09da 0xf5c17b81b10659)) (q (w 0x1afa1bbc8a70eb2 0xddc44e4399995a 0x10d6196865e86ef 0x1a9c25c8dc1140d) (w 0x6c43fd44b7914e 0x22642a7889b0a16 0x22420d8c8a7113a 0xf244a3888f06ee))) (q (q (w 0x216c25b81b112fa 0x6c644c88a70d4e 0xdde2d28a4f0489 0x20745948a331515) (w 0x154c28787fa896f 0x1cdc41e44ed9132 0x2f02316c3a5078a 0x1662361c20f115a)) (q (w 0x2b8c5ec48ad98d6 0x18b64aa89eb0c5a 0x340a276c4ed1149 0x14842a6897d8ae6) (w 0x7ac2708ab50b32 0xad46634a338d5e 0x1bf451987d914db 0x227c111889d0c5a)))))) (q (q (q (q (q (w 0x1abc2768897195a 0x229467985530ff6 0x27ac6ce86a28c5b 0x9142cc86fd07da) (w 0xad402f857309aa 0x28cc4d187d91a06 0x32b444f8223113a 0x1fec35784ed112e)) (q (w 0x18c44528cf30aa6 0x300444d862d0ce2 0x142c3fd44ed914a 0x22642768c010656) (w 0xdec56344ed914a 0x8145af437b9562 0x28ce28488988c5b 0x135444b850d1131))) (q (q (w 0x226c24485431a06 0x31bc3524ab19466 0x2b8e2a58d02958f 0x36ca60ac5431135) (w 0x122460a8d0309aa 0x229444d85530ff6 0x142c60ac8991562 0x31be4ac8c149877)) (q (w 0x116c44e81650251 0x223c0d88a6b18de 0x229461d8a190ff6 0x1cc09541659562) (w 0x116e2448ae28257 0x6c445088931419 0x116c40e8b29037a 0x224445281b1182a)))) (q (q (q (w 0xbf222dcab109da 0x1894332872d011a 0x1dfc56a87ab0a02 0x227432185e51ace) (w 0x1f6415b86530362 0x372c29884c109ae 0x116c25781651122 0x2ac44528c1509da)) (q (w 0x2cca0b2cc1512b2 0x5940e187d909ae 0x2ac4276889108b6 0x59644c8c150afe) (w 0x100a22dc4d1141d 0x1c461a440389c2 0x16640b2859692b3 0x56e0ad87a082cb))) (q (q (w 0x2072506c6b102c9 0x152c52449c5938a 0x29262a58d5c941f 0x8f2558c6711641) (w 0x19ac3508c050532 0x1e244ab8858847b 0x56e0ad861090b3 0xd061a0826d137d)) (q (w 0x191451b86250f59 0x1ed44ab87bd0e46 0x184410d8d44937f 0x3744144ae3848a) (w 0x2cce44c8b21900e 0x108a299c6430a65 0x2cac32b4c058042 0x2cae325873d0f6e))))) (q (q (q (q (w 0xeb445e8c1f1545 0x2cac50283e306a6 0x2a8e01382b30226 0x111622284b317f1) (w 0xea61d783a90d89 0xebe0f0855110c9 0x5dc3b1812f0d95 0x12fc0858093013a)) (q (w 0x16cc2fc842f10d2 0x1cac3cb86f317b2 0xeb42b680e90e52 0x7540f5885711a6) (w 0x31a42c7858d0342 0x88c2cf854d0a86 0x24bc64c88bd0ca2 0x16444368815195a))) (q (q (w 0x12fc0c286a2825f 0x10bc4f58bd90bf2 0x7b41228bdb0dfa 0x17c11183d70562) (w 0x234a0bbc8150fe2 0x21b40978177196a 0x16342a88c99117a 0x15342a18c690b1e)) (q (w 0x4be2c88cad125e 0x194414082c7178d 0x344c40a88bd0446 0x15fc469897903d2) (w 0x17c62388fe82ef 0x616158820d01ba 0x215c259c7cf1221 0x20546bd8a3b117a)))) (q (q (q (w 0x4c20c2c2b1030a 0x5640aa80230906 0x1e344d9805b1002 0x23fc38f872114aa) (w 0x75440a885701ba 0x8340c287f103ce 0x24bc453817706c6 0x23c449a8cad025e)) (q (w 0x20dc2c885310342 0x150c634849b0aa2 0x11045e540238a9a 0x4be26f8d8880b7) (w 0x243c6f3851911e9 0x19cc51f41319406 0x5662ac869282ab 0x2b620bbc1ad102d))) (q (q (w 0x294451641858206 0xacc577448385a2 0x163618f87308adb 0x16463f381af1095) (w 0x1bce11984431915 0x2492395c2b11ad9 0x14f41f2873b14c2 0x20d43f7891b0562)) (q (w 0x6840e281cd03a2 0x229409383650c8a 0x1cc65de88550bee 0xb6406a817d0621) (w 0x24a4130486589e2 0x20f41b289e09253 0xc440d08865074a 0x18f400182d9024e))))))) (q (q (q (q (q (q (w 0x21943aa892890cb 0x2d92398c7310c96 0x68409247558c96 0x1d5631e806b0eaa) (w 0xdac1b289c51079 0x24a662b892490cb 0x21943aa8979914a 0x1e9a3aacbbd00d6)) (q (w 0x2ca44328a6300e2 0x1c413047a786ca 0x21960d08a63024a 0x20b440e820d16bd) (w 0x1ba24e2c2b10372 0x1cc4e287e918ae 0x192c18d844900ae 0x68443281250c7a))) (q (q (w 0x192c31e8b6490cb 0x17dc3aa87a710ca 0x1cc608081750e62 0x22643aacc57120d) (w 0x2ef44bc85f70e62 0x94c4a347318bee 0x188c64686a48f4f 0x153444a48658cca)) (q (w 0x4e40cd49798a86 0x28b63558c28938b 0x379251dc54f1bc5 0x32c19e4a638d62) (w 0xcf62bb8d2a8197 0x4c22a2c56f0a89 0x7546d241318226 0x2bbe2a68dec95b3)))) (q (q (q (w 0x355a5b2c6711811 0x13bc5074bbd8ae6 0x2dd63298b74941f 0x25d21e0c64f0781) (w 0x19143d649758d4e 0x186630c86788f5b 0x31820aac62f02a9 0x194c167467984a6)) (q (w 0x120e68b8482859f 0x29825e5cc631b55 0xdac6d84a618c86 0x1fe0d2807e97b7) (w 0x62a0d2c9cf04f1 0x193c114418b971a 0x9e62e9899e8453 0x267e2bf89dd0b29))) (q (q (w 0x2b825c6c2530791 0xedc1874ae18496 0x2e9411f4bf98632 0x19141b8896e974b) (w 0x25b62a8896c92df 0x31ca604cc79112d 0x11fc23b4c158372 0x30a61928cc488ef)) (q (w 0x4dc0b483410335 0x93c12a82bc986b 0x30ee0e08d7484ab 0x311e2bc81c519bd) (w 0x198a630c86d0361 0x2403a45718ae2 0xfe40cb8125068a 0x31a425884d918ea))))) (q (q (q (q (w 0x342c65c858b0912 0x12ca1a2c1d10ae2 0x20dc26c86639602 0x12242a1855118d2) (w 0xb9c259883698df 0x12ce26f84871602 0x165c4f2856f18d1 0x79c33188369603)) (q (w 0x31bc2598b0103ba 0x234c6bd88bd10ae 0x36ec19488a70656 0x198e5f887208967) (w 0x2c062cb84890b31 0x20dc0f38a710f9d 0x27cc4b6834494e3 0x15bc2a68c68868b))) (q (q (w 0x2fc62cc859b0ae6 0x31be32f84b3023e 0xac40308cc1124d 0x217c5c589030fe2) (w 0x25b446987631a16 0x27cc07f80fb0ae2 0x31bc45e832b023e 0x31be6308d7b0cbe)) (q (w 0x31bc1a284b317e1 0x12cc0ee8a708967 0x22f4195885711a6 0x31846bd865f068a) (w 0x4921a2cc6f1222 0x1ab41a244b380e2 0x13dc2778d0a868b 0x143c4884a7188aa)))) (q (q (q (w 0x31be1a2881517e3 0x15346858e0318d1 0x31bc4818ab50a86 0x19c46344c738d5a) (w 0x15dc6c18aa915de 0x2aa61d283ad10ae 0x15cc2b7842518d1 0x1fc4270859308be)) (q (w 0x16cc02b805f085e 0x1ca452a8797048a 0x8c1118aa905f2 0x32b4493892f0b3e) (w 0x240c63982b30d5a 0x2054077865318de 0x6c2011c911068a 0xb1c6f945b397fa))) (q (q (w 0x25dc46989270b66 0x88c328857f0046 0x16cc07789108b67 0x32b22d9c345102a) (w 0x24bc2bf802312ee 0x2fc448140238b66 0xd1440a80230b67 0x234c4bb8d128047)) (q (w 0xd142d988148e53 0x25de18e84828b67 0x100a554c6ad19ad 0x2bbe2d984038d5a) (w 0x17a42f383a90e8d 0x191c106880118aa 0xea465188fe8753 0x24bc41b885f1342)))))) (q (q (q (q (q (w 0x215c3568cad075e 0x91c3f8811915de 0x24d437f887d1782 0x8342248345102a) (w 0x22f42d987290566 0x2a121d4c57f0046 0x20dc2d483af8aa2 0x1e2442e88ff0c52)) (q (w 0x191c10683a9139e 0x15fc01188bd0e52 0x325c0d843a9924e 0xea601188bd0752) (w 0x1bbc435803308bd 0x318a019c31d05a2 0x37441b89a18aa2 0x16cc1a28815114e))) (q (q (w 0x22f40198a858752 0x1bba019c5b30046 0xcc26a8a8519da 0xce2d98023117a) (w 0x281236cc31d0db1 0x1e3c3a18707003a 0x6b4493841f1002 0x154439484fd0566)) (q (w 0x229c06c80dd106e 0xcc6a988570db2 0x20542bf88f1126a 0xea401188bd068a) (w 0x115c08b8d588067 0x1c1c3918247003a 0x834400878f0e86 0x13f41598927083e)))) (q (q (q (w 0x37441b85510e52 0x23c449a88a701b2 0x22f41a288150afe 0x25dc00ec3a90046) (w 0xce01188bd0066 0x29c206cc31d1311 0x229c06e88370aa2 0x22f41a2881501b2)) (q (w 0x3661d485b30046 0x20dc2a889f50ec5 0x2a1400e80dd00a2 0xea41a28815114e) (w 0x325c06c892f0066 0x254a00ec023117a 0x1ef43d9872d13d6 0xce2228a3e8047))) (q (q (w 0x244206cc1d10259 0x19443c841178a12 0xa8411443458446 0x19c409d8ac68453) (w 0x111603889328753 0x115e33885790d41 0x24722d9c0fd19f1 0x2d6a36ccca90a12)) (q (w 0x18e433084f908b2 0x4a41fd82ef05ea 0x1b6449c886d024e 0x24e44cb886c8db3) (w 0x7a448e850907ae 0x5d4592886a8e53 0x1ca40968c3d0db2 0x2c5c31c8aac8f23))))) (q (q (q (q (w 0x215c499ccff11e3 0x1ca436c812d0f22 0x16ce2d988bc8db3 0xc55d8c3d0ec5) (w 0x30f416187628e53 0x14941ad899a8f23 0x19c3b1435b8c82 0x69c517476380da)) (q (w 0x2f9c31c8c4092a7 0x2a8c49c49779312 0x88c49789771337 0x215c0d380e512a6) (w 0x254e2d9891119fe 0x24444a983291335 0x254e67f8857034e 0x19343db8b2d0cad))) (q (q (w 0xbcc596862c945f 0x133c481844505aa 0x15dc0ce8093015e 0x281460a8353074a) (w 0x1b7c39e864d0372 0xc9446982b3145e 0x24e40e8812500ae 0x24e0898c1f0652)) (q (w 0x2bec316c50d1205 0x24c41b85511222 0xca40e88939111a 0x252416187628127) (w 0x74409280930fe2 0x1b7e28689388127 0x150c6348d0b0f81 0x223457d84290a9a)))) (q (q (q (w 0x48467f81d10652 0x1b7c48140938126 0x24e19489110126 0x215c49c8aa31221) (w 0xc9446983290126 0x16544798b308243 0x1fc441b85511796 0x11ac09081af034e)) (q (w 0x215c19288d3111a 0x143448841218126 0x13da36fc3291272 0x240a3b1c4ef0a86) (w 0x153427e84250dbe 0x206427e842b1882 0xeb43e346df8a9a 0x79c45e88570fe2))) (q (q (w 0xe5c1fc89030342 0x2ee41a98c3f0f22 0x294446982051912 0x2cbc36c82f105de) (w 0x1d8c36f8c69111a 0x13dc31c84fd13ea 0x69c55143f99222 0xc9446987919222)) (q (w 0x24c42b801d1272 0x136409047c187f2 0x7745958dbd0fe2 0x1b7c63487c1106e) (w 0x7449c89110ec6 0x307c0498857075a 0xfe419288d30226 0x744cd4121923a))))))))) (q (q (q (q (q (q (q (q (w 0x234c0498857034e 0x4842a88837064a 0x20da049c911123a 0x234c00e89390f22) (w 0x48648e81210aa2 0x74406c8933024d 0x22b206cc093123a 0x4840f486b1154a)) (q (w 0x1b7c634888d0ae6 0x215c049891d0ec6 0x141c488409381b2 0x1ca4090c90301b3) (w 0x45c04943f98126 0x1ca619489390dbf 0x45c49c43f987f2 0x4a40018444822f))) (q (q (w 0x24a394c729088b 0x366394890301b2 0x2ac2448255017d 0x7bc570839f0a46) (w 0x32240b3855f0db2 0xbc45288bb9005e 0x3f408182ef1222 0x15fc45e85b305a2)) (q (w 0x36408e811f0126 0xac454140ab87f2 0x24bc0ec82230fe2 0x2bb44a98977106e) (w 0x234c1d686df1272 0x47c07288570342 0x2ac17b83f901b2 0x2ac36c89108157)))) (q (q (q (w 0x2ae1fc80d9023e 0x148a05fc5071205 0x10a44c4855f088e 0x24c2bf80bf18c6) (w 0x33fc08e811f01fe 0xfe405581c51222 0xd3a055c093022e 0x2fa06ccb170056)) (q (w 0x2ae0558093088a 0x2ac19485091271 0x1a8a049c9110126 0x10fc23140ab8d76) (w 0x18fc2cf8c64817f 0xd4c1028a34822f 0x47e2f282ef05e2 0xf920f7c38d0825))) (q (q (w 0xaa41b485f115a6 0xe36285889884ab 0x28321cfc6e90259 0xfe644d889113b2) (w 0x2292209ccaf1149 0x6c645381b11502 0x1d1a222ca331135 0x199c30c85b38e1e)) (q (w 0x2d0c6c88685041e 0x1b664ab87890bca 0x199c14486f50b4d 0x22e447583dd0c46) (w 0x12843de87430c86 0x341c3fb82b316fa 0x255c2f287bb0f4a 0x165236fc7b50f12))))) (q (q (q (q (w 0x1fec0ee89d312fa 0x14c42a0851d0a22 0x128426088970db2 0x341c519889b0fee) (w 0xacc3dd87a516fa 0xdac3da878912ae 0x192c32b86df1652 0x224c32185e51132)) (q (w 0x226428681b11142 0x225c2e484128a3b 0x1fec2a9889a8827 0x12de40e84b70a7a) (w 0x154c3fd850f0825 0x18d46d64413914a 0x225c52f85c913a6 0x14f440e88990a0e))) (q (q (w 0x104c44d45418362 0x229444f88990a82 0x104c44c45418a3a 0x16564b482608827) (w 0x252237ac7091676 0x262437a832d0036 0x20740de8dc28037 0x1c264e98d028deb)) (q (w 0x6c112863518da 0x1104609401b8b92 0x15c20f83768e1f 0x118c22e859d0436) (w 0x180421e8c6d0b8a 0x274c22a854b1a06 0x130426588970b92 0x22940d885e50c86)))) (q (q (q (w 0x16242b3889886ef 0x180438447298366 0xe942c485610d4a 0x6c3ec85e10386) (w 0xf5c394883d044a 0x1ea43c087ab0e86 0x199434682b30c2a 0x226c37a837715aa)) (q (w 0x179432185410826 0x147445282b30362 0x144444c401b913e 0x6c448837789da) (w 0x143436c44138ff6 0x14763c489570fee 0x252a2a0c41f1a41 0x226c4ec851d0a62))) (q (q (w 0x185425084c11466 0x1ed43dd87a516fa 0x224c450864b1b1e 0x6c44884ed0bca) (w 0x147644c84130362 0x333c44780f105fd 0x8ec33483530b1a 0x29d430b8685041e)) (q (w 0x179444988a11686 0xad43ec81e5053e 0x255c3de872d0a3a 0x22643258d8f0f6a) (w 0x6c44884ed0826 0x9342d3468d8362 0x190c311867b0b4a 0x363c3da89570f12)))))) (q (q (q (q (q (w 0x13b42f288990c96 0x6c4346801b1122 0x86c561883c8b4b 0x251c17d80f50c06) (w 0x216c2c6888f05fa 0x974276864b03ca 0xcdc19c833b010a 0x23ac1a9837502e6)) (q (w 0x216c29e881d0b4a 0xa8c14f889f1142 0xad43ec81e50556 0x255c3de872d0a3a) (w 0x22643258d8f0f6a 0x6c44884ed0826 0xcde34685310362 0x252c43f856f1595))) (q (q (w 0x14c419b889b03ca 0x147415a87d90d1a 0x6e00d88910826 0x13b43248ca5022d) (w 0xcde0d8801b0bca 0x33ac5be85fd0e25 0x2df219cc6690cce 0x118219dc5e51786)) (q (w 0x225c374823b0ba2 0x25343fb84210c2a 0xcdc53a86670cd2 0x19542e58893015a) (w 0x255c08b841f0b5a 0x190c2f28c550412 0x27ac3dd87a50676 0x363c3da87890f66)))) (q (q (q (w 0x6c400d84ed0c92 0x11940248b928477 0x133c44b83f908ba 0xad461986150982) (w 0x107c3d2823b0fb2 0x172c6c781170f76 0xf5c27686550c92 0x6c2d681b10bca)) (q (w 0xcde173889a8477 0xcec3fb894d0a66 0x2ca41ac83691a0e 0x1e244ab89eb0f4a) (w 0x1ecc3dd86df083e 0x19246c781170f6a 0x6c2f288931142 0xdd60d8823b1122))) (q (q (w 0xfe615984b70de9 0x4ae4478a190255 0x82419c83f91806 0x22843c6879718aa) (w 0x44c00d859f0c86 0x10bc3ec84c30566 0x359c374841f08be 0x341c26588970982)) (q (w 0x8ec44881b10bca 0xdd445285531136 0x207429e86f487f3 0x1a141b483388827) (w 0xfe43e48abf14ea 0xacc00d88a1083e 0x6c42f28d070986 0x154c44d823b1122))))) (q (q (q (q (w 0x19219cc375114a 0x300c122820f0076 0x4ac2cf8223171e 0x1f2429984690db6) (w 0x1e1c3c6870713d6 0x225c19c8bb70f1e 0x130c26384cb0fb2 0x224c4508d071ace)) (q (w 0xacc089801b0c86 0x22942a9889b0826 0x179411d889106ea 0x7641cf40658362) (w 0x226c2f284130fb2 0x22441ba88a50aa6 0x102095c1b10476 0x21942fc84a309fe))) (q (q (w 0x62c2b087450d4a 0x70c1d283eb0efe 0x187409584d10bc2 0x167c55f8a750cca) (w 0x22942a9889b0566 0x1d0c11d889106ea 0x1e7c4f589570f56 0x1e843c48bb7083e)) (q (w 0x1794321801b00ca 0x173433040418362 0x16b402084490257 0x10600d8375114a) (w 0x19643328bcd05f5 0x2afc2308a750c2e 0x10bc02b844d112e 0x2f6460182450bf2)))) (q (q (q (w 0x10450c86510446 0x255c4f58bb7083e 0x1e7c39687070f12 0x229403287ab0f42) (w 0x8ec44882b306ea 0x6c42f286430226 0x1fea020c01b0b3e 0x2eba032c041071a)) (q (w 0x20f20c5c7110e92 0x6840d681650aee 0x8ee4ea818a82cb 0x87e2fe821f0b61) (w 0x1b42032c065066d 0x14fc44c84230782 0x19440e8b0f0a6e 0xacc36188931142))) (q (q (w 0x1fec32a84ed1122 0x179400d859f0082 0x8ea032c1b10c86 0x341c5be82090bfa) (w 0x1e244ab879f18aa 0x1794321879313d6 0xacc36180650566 0x17942cf80410ff6)) (q (w 0x22840d8801b0c86 0x19632a84ed1122 0xcdc2f2853316a9 0x207444988a10e26) (w 0x6c402087fb1516 0x195427688910566 0x15c0d0828e8477 0x2b3c502807b0fb2))))))) (q (q (q (q (q (q (w 0x8241b48269055a 0x13044ea823b04be 0x1c1c3d087c91a0e 0x1e243c685fd0e86) (w 0x1945db815b0f1e 0x1fec00d85e50c86 0x224415981b10082 0x2532032c65509da)) (q (w 0x14cc2638b3f06d2 0x190c2f289d50382 0x15cc2128d0280f7 0xe9434f86a30ce2) (w 0x226c356816507c6 0x1e843e48d0700f6 0x1e243c685f90e86 0x107c5db815b0f1e))) (q (q (w 0x13b444882b300ca 0x190c44988a10caa 0x1fec00d81b10bca 0x340a032c8970082) (w 0x1a8c31885731346 0xefc3588b650d3e 0x1e9419d85f9088a 0x1ecc3dd878913d6)) (q (w 0xcc43248d8f0f6a 0x225c03288a5066a 0x196020801b0362 0x19403dc5150ff5) (w 0x1464276415b8082 0x59603280410ff6 0x1040b28caf0669 0x16b403284490b9a)))) (q (q (q (w 0x1960ad889b0036 0x56e02083770ff5 0xd641b4818b1a0d 0x45c3dd86df0f4a) (w 0x17f42f286491b1e 0x5945bb88a482cb 0x1b0c03288931142 0x167c02087fb0566)) (q (w 0x224432185e50036 0x2dda0b2c1b102b6 0x19246c7418b80ca 0x1e8c3db818b114a) (w 0x6c400d816516fa 0x56e0ad88910566 0x1fec0ad838d1135 0x220c452415b8082))) (q (q (w 0x1ec44d80650a32 0x1fec2d684490b9a 0x227400d815b0082 0xd6416689fe8037) (w 0x19621584fc8083 0x1ee26f86ad0b35 0x1a920adcae508e9 0x1ac45b241658a52)) (q (w 0x97451889c88317 0x8ee3f68d968363 0x2c52134c0870181 0x1b12147c6b106f6) (w 0x72c6d342ad8756 0x11c455842cd8aee 0x5a409c81d28663 0x1cb43838ba483a7))))) (q (q (q (q (w 0x15145e94335843a 0x1dbc2cd89e50916 0x1cdc42443378a9e 0x6a19cc3a5078a) (w 0x1f4385433b9482 0xdd61c4801a80fb 0x120a1bbc6710d41 0x313469e437b8636)) (q (w 0xe360ba8c631292 0xe6c19486bb18d5 0x2ec5a8826d0d7e 0x31c40c3818914d2) (w 0x29240b588870272 0x241c0418ab70856 0x4b462684fd1a7a 0x7140ba887b024a))) (q (q (w 0x3fc69e426d871a 0xd0c06a438d82ea 0x221c12e875b09de 0x654050809f0136) (w 0xd1c12e409b90f6 0x64404f8887141e 0x21c042887b0142 0xd0e2bd88868323)) (q (w 0x6440cd8347844a 0x71c04280830136 0x21ec1e5808702be 0x2d425f409b810a) (w 0x58454a8886816b 0x2dc25f415f8a96 0x1440278607053a 0x27ec3ad80130312)))) (q (q (q (w 0x26c0e3809f02be 0x64609d80870106 0x2d2033c06704d9 0x12ac06140498092) (w 0xa64146804900aa 0x4c0c8819d0526 0x27ec0b6875b0276 0x20c04381c702be)) (q (w 0x29ba024c09f0136 0xd1c02440b58a96 0x15ec0cd4049810e 0x12412e81390796) (w 0x221c050808510f6 0x21c0e3809b016a 0x26e11288868093 0x71c050816b0ab6))) (q (q (w 0x221a05ac1370092 0x14840608489095a 0x21ec0b4816b0682 0x1240e380b5032e) (w 0x13646a440b5826e 0x57c285891282bf 0x30d40b589070182 0xe340c781931016)) (q (w 0x1240e3887b016a 0x14841a140b5826e 0x66c050809a8183 0x5ac2ad81c70182) (w 0x2d409b8049038e 0xaec1dc89c48137 0x153403240b596a2 0x47608e88f08183)))))) (q (q (q (q (q (w 0x57e168831b05e1 0x13dc27e84ef0be5 0x6460358c36831f 0x6440c9c0fb04c1) (w 0x6ae0d5811a8323 0x3744b780e90cc5 0x7ac4138847060e 0xb1c0d081e303ae)) (q (w 0xb1c3288df4851b 0xa662a885968527 0x350c27e434183c6 0xd1e298867d0687) (w 0x12cc092806b04c1 0xe7e2a1887e8737 0xbd21dcc54d1359 0xe245ca89871692))) (q (q (w 0xc6618c801a8713 0xfae32586491211 0xfe602380450629 0x13dc4fa8c890835) (w 0x108604988148827 0x2412215c0271211 0x2f4462a4445804e 0x1ed43c48509120e)) (q (w 0x190421584450cae 0x11c60138906889b 0x2472251c57919bd 0x15bc1bb44b7803a) (w 0x130e28788b086ef 0x8343c483471685 0x131e4fa8260868f 0x114419644ed98c6)))) (q (q (q (w 0x22bc65681130d5e 0x32bc459451d8986 0x130c45785c90a3a 0x315c24888bc8987) (w 0xcac45888b51152 0x124626187fd1432 0x1972261c5570d29 0x141c458451d8d72)) (q (w 0x12444c488af1166 0x325c248c49116ee 0xdc459788208a53 0x197c35c87ff11c6) (w 0xc8c19087fe8aa7 0x6c62b85530aaf 0x154e24882530a52 0x12422bcc3690e25))) (q (q (w 0x154e2a9880b0f16 0x32ba270c4e10e1d 0x143c483458d8b92 0x16342d8c8f90b4b) (w 0x78c14745d198ae 0x174412988c90642 0x1476190851c851f 0x18c46185c909c1)) (q (w 0x2adc130803704fe 0xd1c37f887d0fba 0x16b4471835306ba 0x2334147820d0bca) (w 0x154c2e8855113ea 0x1e241a1427f8922 0x7843ee887d0dfe 0x17942e8855104fe))))) (q (q (q (q (w 0x12442a9828f041a 0x6a13fc4911352 0x124413f828f992e 0x238c2c688f884ff) (w 0x20821a1c01b06e2 0x20b44138c570a3a 0x20821a1c01b0686 0x1692270c82d18ae)) (q (w 0x238c464451d98ae 0x26a427083710a3a 0x9fc2a984910686 0x7213fc5290036) (w 0x9fe13f8343988a 0x14766e4853114c1 0x2b12294c3cf1589 0x262435f43bd877a))) (q (q (w 0x169631a805a8aa7 0x23e42e8c507120d 0x142c48845f398ae 0x309a2f9c5f30cbb) (w 0x17ce00d85f306c2 0x17cc331c5151185 0x124418e83210646 0x315c1b088148be7)) (q (w 0x19ee4058557100e 0xc7400d83230be6 0x169427b45f38922 0x2444599855d09da) (w 0x17241918c570a16 0x241a2d2c31d0036 0x35fa2d2c5a50a16 0x18bc2fc86930bc6)))) (q (q (q (w 0x8cc220805b0b8a 0xd8c414855d09da 0x315c500891106a6 0x7042d2850b120e) (w 0x124418e801b0566 0xc0202dc5f30b92 0xc8c33d805b0a16 0x16e248831d0036)) (q (w 0x16961a985e317e5 0x240a2f9c515104d 0x7ba33dc8f918ae 0x39c00d41ef877e) (w 0x230c35f867a8cfb 0x20a233dc8f503f6 0x315c488468d838a 0x1d642838695918a))) (q (q (w 0x1b16248805b0cf6 0x30f407e806d04c1 0x1b460ec8d93025a 0x124433d86c50ba1) (w 0x17440fd84908ba3 0x348423b84228ba3 0x1742211c78912ae 0x23e223bc05b1312)) (q (w 0x14f458745d18a0e 0x17ce6dc85e50be6 0x17442f986630ffd 0x2eb42db86a48be7) (w 0x1f5c644830f0abe 0x33342fb8a6b166e 0x262461585f302be 0x30940fd82d10a52)))))))) (q (q (q (q (q (q (w 0x142c21045b784a6 0x16de1298c250b6e 0x341c29e8b430f41 0x81452184cb1052) (w 0x262437782ef11ea 0x231448389110bca 0x309429481fb0b6e 0x16c23b801b05a2)) (q (w 0x16e13f849104a6 0x190c3c489570db9 0x113c68344778bca 0x11dc37f87a10482) (w 0x1bbc18782050436 0x26c452883530792 0xb4448985e504a6 0x7ec4638daf0566))) (q (q (w 0x9042a9891c8483 0x112c2824241920a 0x315c35788c68897 0x35ec48286bf096e) (w 0x262448982410036 0x154e02d827f0922 0x231a2dbcd0d02d1 0x90400d8c5703f6)) (q (w 0x9fc02d89130922 0xd8c06e8cd48be7 0x24741b089048cc7 0x9042a985f306c3) (w 0x90613f805b0922 0x6c4638c5706c1 0x904191831d0642 0x124413f805b1226)))) (q (q (q (w 0x1cc0e68d8480b7 0x1e6c21489d08483 0x151c006427f8e1e 0x290c0b943618aaa) (w 0x154e1598b7c8923 0x2d122f9c2d505e5 0x328c690467b858e 0x2eaa362c20d10ba)) (q (w 0x2f7a36cc5e50c86 0x1b7632385e506e2 0x1960068cab00c9 0x23c0b9817d02e1) (w 0xe9c020408f8ab6 0x5f60c981268083 0xbb61768a8d1011 0xafc36fcd8d02dd))) (q (q (w 0x166c57f807b091a 0x27d44b6834113ca 0xdc420387f30aa2 0x112a15fc6b906a6) (w 0x1fd440380f50c3e 0x14c462c898d0ac2 0x169c31186270d0e 0x25443c687cd0e2a)) (q (w 0x21c438c871f0e46 0x83416385e50c86 0x12341dd86de880f 0x166c2b78aff057e) (w 0x27d44b6834113ca 0xd4c1b887f30aa2 0xc9c00d805b080e 0x330215fc6b90cbe))))) (q (q (q (q (w 0x2bf43f9840786e2 0xafc0f581e3060e 0x201432f83270036 0x16c35c89e91016) (w 0x2cd440442bf8b92 0x2cf215fc2ed057e 0x12dc0f988090bae 0x7543fa42bf857e)) (q (w 0x341c3128b0b0daa 0x25544ab87a50d02 0x281439c873b0e7e 0x7562f286430342) (w 0x27942cd848715fd 0xc1e5278d2085db 0x1fcc10281e11bfe 0x7541a9836b05e6))) (q (q (w 0x18e4277841f05da 0x16c27b84fd100e 0x7564058c570036 0x1f440d085731941) (w 0x2bfc1b58bdb142e 0x150c2a8854d0fe6 0x179415981d50a62 0x20542c686ad1016)) (q (w 0x1d320eac7ff188a 0x1a8c35085f90cca 0x112e1d585fe85db 0x75615f81d51011) (w 0x2082246c4d915fd 0x21b4173801b080e 0x25c415a8061096e 0x137c24588c30fba)))) (q (q (q (w 0x1ab42c584db090e 0x15342cd448b9192 0x16c5b98b010916 0x180463b448b8d5a) (w 0x6c20384b68b17 0x230c030886d0d7e 0x231465682b51192 0x122c0f38d270fba)) (q (w 0x1ab42c5837700b6 0x1cac6a08af2880f 0x12dc69986be8c4f 0x15dc426884918ae) (w 0xbb6176884c8d03 0xbb40e88b010eb9 0x1a045fa84b706ca 0x101c1d6886d0036))) (q (q (w 0x16c35683770b16 0x1afc48242ed874a 0x6c62b84b7195a 0x231c1bbc86d1226) (w 0x101e15f81d505da 0x1a9c25b8a67118d 0x1e6c16a8c408d03 0x73431387e68dbf)) (q (w 0xca374c84b13ba 0x2504319863705a6 0x91436f886b0436 0x1eac3838c3d025a) (w 0x1843138af31056 0xce47b89130566 0x1b7e6178c390dbd 0x1ba4019c0330fce)))))) (q (q (q (q (q (w 0xca44c4891311ee 0x1a9c25b86810036 0x231c1d6884b080e 0x80c02d83a505da) (w 0x1e6a176c1d5057e 0xd4c4a089b7187a 0x133c3138d611056 0xcc1e586df0fce)) (q (w 0x315c00d85e50566 0x25da019c8f71226 0x367c3f38407985e 0x262447b80331096) (w 0x12dc4898c570036 0x93423b40338eb2 0x20ac1b5824d90b2 0x1cec3f3895703b2))) (q (q (w 0x68437483e31b3e 0x17944c488f70066 0xacc3ac8913096e 0x12dc35383768067) (w 0xca400d891318ae 0x75410188c70066 0x11ca019c2bf05da 0x172435f4377858e)) (q (w 0x153c6fd859a88e7 0x18042558a128c4f 0xbf40648a4a8957 0x2e430e86690e02) (w 0x38a334c2c705ee 0x1af419f86e5029e 0xbf411080c91496 0x19a417b80b90e02)))) (q (q (q (w 0xd9417282e30416 0xb1c4e787ad0c8a 0x194c48340e392aa 0x82c334868301c6) (w 0x255c3d682e305ca 0x1cec4908955139e 0x191464288e30e72 0x21b400d82c706ca)) (q (w 0x16c62284b70d5a 0x38e0ea803305da 0x53e69382991041 0x53c2b9856f0915) (w 0x1a1a0a7c6ad1a4e 0x1e343e68715194a 0xdc4438871f0e46 0x191402d82c7029e))) (q (q (w 0x38c2f281d50066 0xafc07188c9057e 0x169c1b88bc88533 0x23242f2814f041a) (w 0xb1c32282990c46 0x38c0ea803300b6 0x374c5bb414f857e 0x38c0ea8033029e)) (q (w 0x53c62288d2829f 0xce15f803301c6 0x234c32d84731189 0xcd45ba848081c7) (w 0xbdc05c872d0e46 0x38a0a7c20d058e 0x2dca071c655132e 0x75631a84ef18da))))) (q (q (w 0x1c4445f8bbb0d8d 0x1e3c2e283350436 0x3484362843d0c02 0x13e42a5841f16e6) (w 0x2dd44e981d509ee 0xd1c41087270dfe 0x238c1b7837106ba 0xb1c46485e5041a)) (w 0x2e42e48a7b0036 0x194c07188cd05ee 0x71c05b118a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509734987502575441508606129532452868),(1,110513268105363),(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,1474612),(14,138555177050236),(17,113945612394189443387670550),(19,16979533911),(23,1351821),(24,4462669914206844764081978162167941),(25,136904700592152),(30,124825391359385098349092908),(32,37783285587324972227100694),(36,716158662146629732),(41,7342659925882862485639),(45,16711999542),(50,119860593139845),(51,66496786850569308114837604),(59,109961364504713),(60,12886352016),(61,9187491979583552749713),(62,1032474635974962230622274428945),(63,386578382959305066761281567924922548912145),(64,1121527164670107874),(68,6936754982421794078853),(70,137454927200319),(71,7564025361115448074397),(73,138550613057660),(77,5866771761404971090020),(81,6862963503626974257287),(84,131401304367238),(85,76171477292762069460320446),(90,4503172830366779974592985813885070),(92,1491011),(95,8560226112736668483719),(96,15101173893),(101,136354475868247),(104,1720525),(108,101167217582213),(113,9187518990735084036160),(115,99512312578073),(117,139103321989303),(118,14647012062339038109700),(120,14647106643980540108804),(133,100066162573463),(135,1121500773102297223),(138,711616023815725079),(139,4464643549974282149956),(142,6789217054780443140229),(143,455616644917961407105642307676),(144,138551887888481),(149,136904634335416),(151,68009641311112967805321352),(152,16644636697),(153,18445188565120529758305334745335291919),(161,11363739317949035880468),(162,11363757332347545362452),(167,1072091741243982604644532002845),(170,9261305965379312730274),(171,711652310518341665),(172,1139548160517578940),(173,8818579599613415055538),(174,16980025501),(175,100617461989529),(178,1126030763424727195),(187,5829873724570430832665),(189,86441664383096057816621070),(190,6789122482486937436292),(191,8228238752157246136460),(193,8228238736214193266828),(194,8523224525002509590663),(197,123709756547255),(199,990905181209624640),(200,60755311558117602966560900),(201,716156463525970052),(207,39715351877986009869311789911239737490),(210,126034243279441138918268934),(213,84625951183758698876117000),(216,8338874177855457427618),(233,32071479521656860587655894855100539020),(239,62569032400989367489888392),(247,9445872482560236773549),(249,139104932602009),(250,139104194404535),(251,990901881802064029),(252,11400619292548458135574),(253,16711688375),(256,106115020120217),(257,12886237208),(264,11363649248705133297709),(265,14315123789751604518916),(267,11544076420),(268,11074043957),(271,1612353544697692207),(274,14698143901),(275,1612345298024587311),(276,3456759802611396243640586916833859183545827332),(277,76473081297118850762317849),(282,100067236438150),(283,126456052433063),(284,126455515504774),(285,9261301457382376915087),(286,1153060607727730850),(288,9187383872848443678865),(292,33551602487808252008824862),(294,15386295994058892156988),(296,9224444015624163000482),(297,163),(298,4612140932571649646624),(299,4464643543924417667101),(300,8302034745000006516893),(301,20771337609745775615891122542405337132),(302,102266259734690),(304,9798992004),(305,13909367505765404090406),(306,1441220604597608473),(307,262474420603564631530274086916),(308,62871706577752443885592718),(310,66496786850569308114845796),(312,8560329705973391605894),(314,8523251546600273862791),(315,9445800431014116835488),(316,14020390286112150470763),(319,574474001959577396643122782304),(320,1400676115739500597),(321,13578452015094321250382),(322,8302034753246746378385),(326,37388594341265009296273825903220793369),(327,136904298651700),(329,463926290647785494),(336,11437445232199360462895),(338,122113314174702019078783005),(342,117571946960034927953240108),(352,123159329702032),(353,1638547),(358,123709018071197),(359,36876517584271886373928979),(365,100067639189659),(367,1139516820879048857),(368,1387141674136010772),(371,15101100189),(372,8486033757492134617136),(380,1396149973036613654),(384,1121498017812709430),(386,9224389965832101765303),(387,1337637815584325668),(388,1044949476249731207),(396,106115288719412),(407,1116998273120780341),(408,140752925212891),(410,15975411822828427010084),(411,1153060607928565846),(412,93698872323590372375060505),(413,869298643609600052),(414,122609238007904),(416,1153045214564720797),(417,16711950460),(418,4058747622506749141040),(419,15385147566807593754677),(420,981889732597473426),(422,106115154485398),(423,116010826244260),(427,11806208975238309601309),(429,51177732271744540592822693277680771078),(432,1013431426018943109),(435,114912388489348),(438,8301899612812734611484),(442,139101174472756),(443,1072091741612755342788577910837),(445,100617461899414),(448,1139514621721690274),(449,1139534412461129885),(452,139101174431925),(454,716156463525953636),(458,30527885995230375845429280),(459,828762948696744071),(460,1153060609539760215),(461,905311496300576914),(462,1135012671898681500),(463,1013431976647467161),(464,1135011022027219100),(465,8781695141208057626798),(468,69521425968602687324020893),(471,15100780613),(474,1139547059999326328),(475,869299743725289634),(476,15101173961),(478,8523265057949247488175),(480,1612345298226176079),(483,4503148070659668846165739286274198),(484,105015642783906),(485,105014904504479),(486,8523220018653901873302),(492,548888),(493,11474726029915203174432),(496,309515538592784015738666352672),(499,62871559003799853940744334),(500,9334957813893248032921),(501,15436030071),(504,1396172513494884405),(508,855785096552194183),(511,1333122118241878024),(513,1121520015763562641),(515,75264155495534567915462801),(518,1013422626637562001),(520,262474421489161483201370275844),(521,120957353345158),(522,139104932520089),(523,309520675531379683284700364822),(524,896305396087570564),(525,950348591616016516),(526,1884387),(528,138550612819992),(529,8458567027651636884188372203241476),(531,1044947826981871749),(533,139103656943718),(534,112163609419908),(537,108203214751035349178564615),(538,9445854467611837235352),(539,1117016415599321208),(540,12027664488512367419398),(541,12027736546106405347334),(546,139103254290528),(547,569519218823790541521518919814),(549,2251609940124150302693580440264748),(550,76473044601772046598111285),(552,12147499033),(554,1121523315573915849),(555,140752186753183),(557,12986944728738600034321),(563,2821383208459921340043965777265016786945097760),(564,15053020595190753755202),(567,1603350193733673013),(568,16979533924),(570,8486358059002946273454),(571,1878069770868719652),(577,101167352160406),(582,68010121075103510949928984),(583,1153060606586691772),(584,66497598583874693809545356),(587,35062833729470459655233572),(588,17181941917),(590,12027736547755672788998),(591,75262458255437407633965085),(593,8080529676185585819798),(595,139103321907359),(596,103370499912668569754288150),(597,9445773419313031143590),(601,905311496300576901),(603,138555176222816),(604,140754468593854),(609,9445872506202488275101),(611,14765047940),(624,864776898751143964),(626,139104932700348),(627,544968543952085012),(630,14765596806),(649,1837510434241421316),(654,1878069770868719669),(655,129661795582611912733114394),(657,1135030265091489948),(658,11363716799950899028004),(660,1040432681274720431),(661,116010960257179),(663,140754468610253),(665,14020088505353087230043),(669,17614238568165740544017971682778382365),(672,1603389777628667940),(674,16980386011),(681,1657393389731881025),(683,1121498024322269208),(687,1135030266232430748),(694,12886081585),(696,1153045214363123871),(700,123617277219031559224901678),(706,14020088513050138124341),(709,1153048513301045438),(710,136904701649097),(712,8264852992934283845665),(714,115462210994310),(720,16913375436),(721,1153045213423935648),(722,139104931913789),(727,1391668916484759605),(728,13422592025),(729,262470492037476336092465086468),(730,1612349146650951735),(731,547226323740569427308912459916),(732,563016480653344828),(733,1126030763625996447),(734,3449129),(744,109957874458711),(747,139103321989305),(749,206716307021879),(750,869295344537772182),(751,869295893689606294),(752,1441205211435089937),(761,103366241058963),(762,15906472108),(763,100617461948569),(767,33551602663459632861003820),(770,1040455772629491847),(772,131407076245678),(774,139104194666718),(779,1711436585126035507),(780,13134644798061365723197),(787,140754468741280),(790,1135017065582633047),(814,138546787393561),(817,454899300049330201),(820,51510120442431235019892844550089252868),(822,139101106806848),(823,1139534964633034933),(826,15385147574505182167100),(828,9445732859425305387158),(829,3726679187791003688989),(830,53332085735449),(834,1711436585126035516),(836,67128407373934418065678652638176313366),(837,109961364119639),(838,725166961449418780),(842,1135012665992331317),(863,16980181079),(864,20771337599837721755763337266649415684),(865,35062833720461608985239557),(867,1823994134176776196),(868,1842008532686258180),(869,99516138307731),(870,126035128903311657187844116),(871,202868016463988),(872,9187307311654644162705),(873,176478864670768),(874,11437373174605322534943),(875,21761550277852453192908804),(876,1878069770868981828),(877,3350793),(878,940942028866975643490727526429),(880,3481873),(881,3514641),(885,3514649),(886,3547417),(887,136901480063140),(888,3383583),(889,1040455772629557383),(891,1013416031379726472),(892,16979828883),(893,8818399452329718177942),(896,11437512784544503603238),(897,1121496924475875481),(899,3547433),(902,1783483730447679532),(904,1819512527466643500),(905,1842030525603495980),(906,1603340847750348853),(907,14942340130748496445506),(909,137454121574547),(910,3121461),(913,3547445),(914,292173496603584993958035767328),(917,1441220604597608465),(918,3547447),(919,3252549),(920,69822882498108619330920513),(921,11879620740),(922,2398355979149968146440),(923,11437445230550092865561),(929,3547457),(932,3318085),(933,3318087),(935,3318097),(936,1067474070583640221),(938,68725248630837),(939,202317522141249),(940,16980582584),(943,14610298737421724516418),(944,77378373745327715944538272),(945,1843419),(946,824242854582845526),(947,1544770410477125664),(949,569512266614744402236087009415),(950,1135030266031128732),(951,16980476129),(954,633901168400519186650141835424),(955,7416460411875863240837),(956,75264155684696749931675782),(957,1153045213558153376),(960,3514721),(961,684627416702812184),(964,3416421),(966,3481957),(970,35667370448773167937093670),(973,1008886589873487968),(978,3481969),(979,12953575596),(982,1387177408264028205),(983,68726255165469),(984,69822587354720235020370070),(987,3449209),(988,762648444787428043440544735285),(991,3726535069854014521382),(993,801728155383677075),(994,36574359997397222918848544),(999,26296534901074886576562205),(1007,828761849185116310),(1008,1878056574514593845),(1009,9445872497403911995549),(1019,14021128846212858519629),(1024,1603338098971279413),(1025,120959769264262),(1032,69521425837985653746557078),(1036,1679539),(1037,6936754982421794078865),(1041,9445854488503766229175),(1042,1139534414273069190),(1049,69521536486930945859100822),(1052,36574359767707044047749149),(1055,819741999438700567),(1057,824256599485046934),(1058,711649014467035166),(1065,53803323994527478711566364),(1068,15385147566807593812028),(1070,1387164214124494868),(1071,1134992872366907445),(1072,4612208486566060204064),(1073,419247152002633912475140212974032112369668),(1075,51177630859696522518938014278050021382),(1076,936859236700397701),(1077,101167217918089),(1078,140754199945369),(1079,202317388062737),(1080,1387164214594281522),(1082,8302034753246343700625),(1084,1333105626238451729),(1086,162730137034769),(1088,1139547610359275720),(1090,1117002668952191063),(1091,119860593524836),(1093,1000352269719158940294464241696),(1098,1117012568181407864),(1105,1010196854899879905402200621122),(1109,6678505075586893078685),(1110,9445746397715132563616),(1116,14020088509751603200059),(1119,1396163716931960851),(1120,8486371573100363292846),(1127,1657384041869484049),(1131,7268841412844082880644),(1133,9150409303414520447096),(1135,900825485100638272),(1137,68726255222837),(1138,3456759802610970310560007358970267057571020804),(1139,12214804599),(1140,11363757363134139375652),(1141,1711436586065633340),(1143,106115154485383),(1145,123710025072775),(1151,11363649248705133125652),(1158,5608368697541545656344),(1164,8264573720276410548248),(1169,7379386719812851236894),(1172,1116961435118215221),(1173,14905446623357811671084),(1179,990898033041580185),(1181,702640713217089569),(1182,123157517115446),(1183,626473226892776309469433274421),(1185,105015844151461),(1186,779213455983091866),(1187,106115691282594),(1188,905310946544763025),(1189,1013430876397641888),(1190,33551491928950896100589612),(1191,869298094323679385),(1192,3383639),(1194,3383607),(1195,3416445),(1196,7785431311701242953865),(1197,140753462083795),(1198,66498963579883554308505740),(1199,2056412),(1200,140754468831452),(1201,11437512784544503603222),(1202,11437373172956055117855),(1203,689133764974657566),(1204,14094508165),(1205,16845971589),(1206,136904298455197),(1207,11363757328498918924313),(1209,77380476696672315993489552),(1210,9335173998771600531618),(1211,1121523313157775492),(1212,1117016417478754424),(1213,139102986444988),(1215,3121473),(1216,141303955292224),(1217,869283245211238424),(1218,139104932823228),(1219,139102986444981),(1220,136904701452472),(1221,981897982155833478),(1223,1139534415548293293),(1224,30528955906382802507399197),(1225,139104932913353),(1226,8264699857353216622664),(1227,141295566651456),(1228,633901773896041289189545140277),(1230,2892097),(1231,68010268698597895616839708),(1232,123708548292741),(1234,13577929660215614865456),(1235,11437512780696078565398),(1236,136904298733751),(1237,2629943),(1239,9150409306713055330424),(1241,3514653),(1242,262470492037476332793191841836),(1244,9445602261634255151257),(1245,1126026915335233695),(1246,11806208974138932191257),(1247,1697925783357923373),(1248,824258248752439446),(1249,4612240021110173220910),(1251,16980263069),(1253,1044947826982305928),(1254,62569327638966539927036037),(1255,3416373),(1257,13758963869),(1258,14020088509751603241019),(1259,287221736372624968617094840352),(1261,725163659089330240),(1262,725163659088871452),(1263,1139547610023387289),(1264,36574359997397223053164576),(1265,1153060609606779084),(1266,1153045214430617760),(1267,1013396238090027144),(1268,136904298733721),(1269,3383655),(1270,563006585048588341),(1271,71939277553794800009076881),(1272,16980385980),(1273,1153045213624918169),(1274,1802387),(1275,9445746390018014355616),(1276,1333121018596032550),(1278,3121509),(1279,292173496603584993957834391574),(1280,3726535069854014373908),(1281,136352864329753),(1282,175926223011872),(1283,17181941980),(1284,75262642718388286111776792),(1285,2531625),(1288,711647912471830561),(1290,228702781145120),(1291,4612172457769041362976),(1292,1121498015665127448),(1293,162732083298340),(1294,1441205211435073553),(1295,16644489335),(1296,287228385538451353318900047892),(1297,100063947628598),(1298,83566440783896),(1299,37781330218939061262123040),(1300,287221736446443471758726266900),(1301,8389501014),(1302,139102114029751),(1304,138000387637410),(1307,14020088513050674995245),(1308,109959552278600),(1309,139103053660256),(1310,1121499673590669476),(1311,69823804902881143901438114),(1313,851279847053607069),(1314,1013429776953229513),(1315,141303955292260),(1316,986376289995956364),(1317,262463237744594294381683556356),(1318,1333121019401379878),(1320,101167217918125),(1321,1121500773102297238),(1322,3481897),(1323,11437512784544772055078),(1324,1126030763424727199),(1325,11437373174605322436639),(1326,140754468847806),(1327,1720413),(1329,123708951240879),(1330,130856783405215),(1333,136904768413849),(1334,162730271252497),(1337,93696104744499372399837215),(1338,1711436586065633372),(1339,53199193175658590463164552),(1340,13422764129),(1341,136904768397465),(1342,101165808427017),(1343,76169411045734638519992476),(1345,19647332212727234408218646),(1347,123158724870169),(1348,35062833720461608985346084),(1349,11806479192864883712025),(1351,1333105625097617433),(1352,633883637795502616463772221585),(1353,77378373745326614956474513),(1354,932341340871843994),(1355,136904298733752),(1356,86871620378757),(1357,8117414164280642871441),(1358,139104932970718),(1359,103915728519312),(1360,1044962121036120230),(1362,68009198656824039009697952),(1363,65894242622850079749456006),(1364,1126036811141275807),(1365,828754151395762311),(1367,35062907538965853551067172),(1369,13208422764408774385734),(1370,1121520017038975136),(1371,8117414157133615865989),(1372,69520245219352135872159897),(1373,905324690909896837),(1374,309521886043794948980335935524),(1376,9445768899768740126880),(1380,1396180210076278806),(1382,846777897163235461),(1383,1333121019401314312),(1384,1044962122310688903),(1386,37783433390988083417710640),(1387,1139537712271302818),(1388,8301967182756440096913),(1389,136349106503729),(1390,68009493737162027396350088),(1391,8302025738897511932049),(1392,1135012671898640540),(1393,911213337985021070851900309512),(1395,77380587359119061139497122),(1396,824258249356419222),(1397,170978420703292),(1400,3991994021428528500292411056726106324471005188),(1402,6789226077374270161046),(1403,8117414159882596360325),(1404,13208413748962578186278),(1405,8117472705028484751513),(1406,83572547788824),(1407,981897982155882520),(1408,1153045214564819104),(1409,3732416506929978754610264835981447),(1410,124258908258427),(1411,1117002666804437017),(1412,9664495665),(1414,16980386002),(1415,4612172457769041109017),(1416,1139516821281816738),(1417,122407650373614628820762655),(1418,9445602261634724921488),(1419,14093983877),(1420,1121496923267915929),(1421,9297978754048064987190),(1422,9298059818841827450941),(1423,1153060607593504972),(1424,702645110525304853),(1425,9445732860525622345887),(1427,574464933503090080909326614660),(1430,16912425077),(1431,1013411082101039257),(1434,16711688345),(1436,61964864639088881522802824),(1438,139104932864184),(1439,309517050082244044739341418528),(1440,8117414170329366134941),(1441,15385147566807594008612),(1442,3726679187790869446685),(1443,13909408040910829879332),(1445,262474420603587145679784525828),(1446,11363716799951167463444),(1447,24696938561),(1448,869296994543485073),(1449,1878060425019826196),(1450,15053020599039849799746),(1451,1878069772278341692),(1452,24696938544),(1453,14094500005),(1454,9150454357554480742416),(1455,4464643554368637141000),(1456,15906611372),(1457,1396163717401862163),(1458,1153045214363394231),(1459,1441187618913247249),(1460,1013429776953188487),(1461,13208400238163696074807),(1462,7674777890300112208007),(1463,1153060609606656188),(1464,9335183041156771029112),(1465,981897982156210240),(1466,1396163716932059143),(1467,16711950520),(1468,139103120662711),(1469,9445602263833278406813),(1470,1657393389731881008),(1471,16846127300),(1472,30830486416546749686530052),(1473,1603350193733673028),(1474,9445872507299181199522),(1475,1711506404651393084),(1476,9445602263832203878449),(1477,1013429776952729733),(1478,12819292332),(1479,35062833729470457977372708),(1480,14020088509750529450013),(1482,139104060186812),(1483,9150449855054633795736),(1484,13134604257418381795333),(1485,2804229396311583113222),(1486,106115490046133),(1487,71937838568131166416920721),(1488,869295345343078550),(1489,8117472705028417626265),(1491,15235514564),(1492,1819512527936503857),(1494,1008928926910234782),(1496,2150098845719631841347876782391300),(1497,109957673042001),(1498,139101174423733),(1499,13134604257418516668484),(1500,108312969494662),(1501,162730271219717),(1502,1121523315909484751),(1503,76171551124774360572231870),(1504,1333121018260299781),(1506,711647910324084761),(1507,93696104699460626340372505),(1511,13134604253569890156549),(1512,5771796517),(1513,119860593524822),(1514,10957888452872163065892),(1515,130857119236286),(1516,1612349146651205687),(1517,37782916774043986040168465),(1518,4058747622506749100040),(1520,37782658546663396620116021),(1521,1612345298226110519),(1522,864777999537676313),(1523,14094499972),(1524,1008926177124515936),(1525,981897982156275909),(1526,76473745569029751560396822),(1527,309521886338974364513270726688),(1531,1657393389127729200),(1532,58337423119986236008480930),(1533,138001058799780),(1535,13221855397),(1536,16711688376),(1537,1612345298024710199),(1538,1459208065542299657),(1539,6936791021114619043994),(1540,9187491968584946090036),(1541,1013430876397641881),(1542,11437512807084491972630),(1543,1878069770868981796),(1544,37782658542144952243322909),(1547,31132238211059700178616342),(1548,31132238179530653422575638),(1549,31132238211059700178616328),(1550,1333122118241878052),(1552,13208400242012120834086),(1553,8117490733720645378193),(1555,109957673041945),(1556,7416460411875863240849),(1557,6789217068525882196125),(1558,101167217918013),(1559,828750302635237509),(1560,139104932602040),(1561,1657384043010195473),(1564,828749752879423623),(1565,653661659850430338636724617220),(1566,101165808427143),(1567,110514140446885),(1568,101167217918084),(1569,52896666541324006669254792),(1570,16980582625),(1571,8080529675635695755414),(1572,1657384043010400304),(1573,16980123805),(1575,1126036810940031166),(1576,15385327720139007500380),(1577,126455716831366),(1578,13134604257418516668452),(1579,68726255263797),(1581,287232618107021609373897474084),(1582,486445391383289909),(1583,2072801),(1584,1153058404073177140),(1585,14765596805),(1587,1013430877135978650),(1588,1135026966690889852),(1589,140751515803838),(1590,1044962122311262409),(1592,557121078272726585324201902213),(1596,136904298635417),(1597,1605811),(1598,864792845495762997),(1599,120960373563525),(1600,228706539716724),(1601,869296445055221784),(1602,1441220604597878837),(1603,11437373172956055117849),(1604,14765301893),(1607,15906414764),(1608,1153052361591603359),(1609,1787970838340345860),(1610,11806353092075787255839),(1612,140754199961781),(1613,16712007873),(1614,175926223028284),(1615,1387144422915153940),(1617,2924853),(1619,900825484429361177),(1621,121509860581509),(1622,140754200355017),(1624,101165808427031),(1625,15101214877),(1626,136904298733749),(1627,8302034746649542385821),(1629,1333121018596032520),(1630,37782953658532082238308398),(1631,1126036812013772990),(1632,3726512549107098583048),(1633,69520245219352135872135302),(1636,229256563826741),(1637,869295344135118998),(1639,217710416314417),(1640,206716307161189),(1641,309517654397566396360810561565),(1644,1333105625097601049),(1645,14610298723676822274079),(1646,869298094323564697),(1648,75566350228087963141791897),(1649,1441220604597878829),(1650,13909408048608418054221),(1651,126455515504783),(1652,725163654659670032),(1655,6936696433976968110220),(1656,162736915218470),(1658,1153058958460068023),(1659,11363757328497979400217),(1660,76167972019532010070442038),(1661,1044949476248707141),(1662,8301904131263621775513),(1664,76169115758204124943908988),(1666,6678424000340991131676),(1667,202317387923521),(1668,14905446628856175190060),(1670,995397782834733202),(1672,869299744128016546),(1673,140754200043703),(1674,5756032705080064180249),(1676,9335169481973605072968),(1677,1153043564290498719),(1678,1605779),(1679,140752388079727),(1680,1603350193599184932),(1681,5608458752490387791896),(1682,9445602263833278406809),(1684,981897982155915292),(1686,8264965591174996852832),(1687,1013398437112872990),(1688,1711436584051908637),(1690,9150301217023463555192),(1691,9150598490336890331256),(1692,67103020796430335752716433),(1693,1117015316825890936),(1695,6789217066326187851933),(1700,1013431426018943123),(1701,202317387915312),(1702,137452846440607),(1703,1117016417612955768),(1704,8560325188629600206982),(1709,126456051982423),(1711,1657385142521823249),(1713,702645111263600673),(1714,9150310227521655734288),(1715,1657384043010334737),(1716,1153060608331727055),(1717,37783396506511531487526941),(1719,131407076245671),(1720,9150490368207477612664),(1721,14698561693),(1723,8264843959344669401113),(1724,1076480171736342663),(1725,140754199961753),(1726,62569327476838052316414088),(1728,463926290983346229),(1731,1153060609606779089),(1735,206716575621238),(1738,125732085710601214736392230),(1740,8523328117690885988497),(1741,11363716796102272516101),(1743,37782658434058562125946897),(1744,65894058146376852752597022),(1745,900819986871140377),(1747,1013431975908999325),(1748,1139537714083274914),(1754,136901546704992),(1755,9445872512799289622648),(1756,900803494868082712),(1759,123160269267102),(1761,54407417829818643465642016),(1762,7674732831760427630725),(1763,1033125766064871882756),(1764,1878121997671039029),(1766,1387164214594297909),(1767,2213848006016091979784),(1772,139104932905160),(1773,711652309847171095),(1775,5756068777312087449624),(1776,13208332683068834390071),(1779,109961364316247),(1780,1153060607928836249),(1781,9445746397716005118153),(1785,292184982837694851586690695190),(1787,3800484190578979282969),(1788,162739600302118),(1792,65894242622850078675615876),(1794,67103020796430335752749201),(1795,105565801291950),(1796,8560226109437798195345),(1797,1153060607593316540)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc07188df1189 0x53e329814e81c7 0x7565498d111521 0xca071cb3501c5) (w 0xa6607188070a0e 0x38c14c8cad1009 0x38e07187ff0d5e 0x86c17982051511)) (q (w 0x18042e286370b3a 0x35ca14cc43d18da 0x35340ab42bf89de 0x18bc1a98a43167e) (w 0xafc57f8c6d0532 0x203c1eb820313a6 0x6c2f286430566 0x10f46cc42ed98ae))) (q (q (w 0xcc05c82ec867f 0x38c405805b05ee 0xdac59f42ed8b92 0x203c3f98d6308e7) (w 0xcc071880b05da 0xbb602d82f70172 0x9364ab85e50499 0x201c01982ed1b71)) (q (w 0x12062e8803285db 0x191400d83291312 0x26c130448b85da 0x10a41c681248137) (w 0x7342e48e0900e6 0xe3617680330ba2 0x158c28087170d11 0x285c2c485eb0aca)))) (q (q (q (w 0xb1c32982f70172 0x14c422a468186ca 0x273c3c087ad0d02 0x134450e873b0e82) (w 0x29ec00d82c706ca 0x70c15889210b92 0x1744019805b01c6 0xbb4019838d0fd2)) (q (w 0x14f45d1882c871b 0x273c3d686810a62 0x28743a1873b0f0a 0x29ec00d82c706ca) (w 0xac40e182c10b92 0xf5c101857f015a 0x38c49084c10066 0x1b404d40ad80b6))) (q (q (w 0x1742033c06704da 0x19c2ad888709ae 0x20b402481cd1492 0x2624340849e8137) (w 0x141c3a088f90f02 0xdac29e83e510c2 0x248426080330136 0xacc05687e900b6)) (q (w 0xca4203409b81c6 0xb063328ad484db 0x156c44384d70901 0x1240e680671492) (w 0x38c04d81bd105a 0x12605687e90066 0x1cb41bb8b751761 0xb1c32982f70172))))) (q (q (q (q (w 0x122c024838c80cf 0x26242e8404985da 0x3d420b801b0652 0x12442683ad0366) (w 0x38c019805b0ca6 0x1852024c90705da 0xca43d289891766 0x17941f1801b0e7e)) (q (w 0x12417682b318ae 0x38c0d9805b075a 0xdac346409b8066 0x1e8406c824d025a) (w 0x23d42658d0712ee 0x179400d83291312 0xcc04d884918ae 0x26e02482ed01c6))) (q (q (w 0x30440e28507104d 0x982056c1a10566 0x21ac07d8639162e 0x2b40968127187a) (w 0x38c0198c570036 0x12417689890136 0x30e4617817c815b 0x315c02440fb839a)) (q (w 0xbb405683290036 0x18e45ad40ad81c6 0x2cfc1a98c2d05ea 0xbdc05c850711fa) (w 0x12404d83291312 0x16c01980e305da 0x1240718c570036 0x6841368a108137)))) (q (q (q (w 0x1240568c570036 0x26c176803301c6 0x26e62b880a8093 0x9443086690d05) (w 0x25541638a29144e 0x1cec4ab8b870e72 0x19dc322836507be 0x2b429e8dc6815b)) (q (w 0x289c01280c901e6 0xb1c1b283ad1452 0xe62012c1b30c8a 0x1244938907148e) (w 0xcc0248120815b 0x4861188a3e8193 0x20a20bec6a70479 0x281c33d82318aba))) (q (q (w 0x38c019805b18c2 0x1afc35380ad0092 0x1afc40340c98192 0x32602480c9102a) (w 0x2f54526423d9326 0x171427c821b083e 0x10f430086350b3a 0xafc4e98c6918da)) (q (w 0x191c106867b106e 0x8f440a80930036 0x124071803300b6 0xce06485c9015a) (w 0x12604f83d30335 0x2b64558a431035 0x2b2064c1370092 0x2b6338813b1376)))))) (q (q (q (q (q (w 0x1240b480851155 0x4ee285803281c7 0x2a9a08ac0ef0229 0x8f626d84d516d2) (w 0x244a136c65d096d 0x1cfc3d28b7d08a2 0x2312176c2b307ca 0xbb41c6c8c70a16)) (q (w 0x6741a98be504da 0x1a6c34c80a905e6 0x1194040802b0bf2 0x1564213848903e2) (w 0x43421e8065001a 0x16c17b841b0ef2 0xc9c65680330226 0x18d431c85c90cc2))) (q (q (w 0x94c27984f109de 0x110456884608103 0x4360068e008153 0x18d427980a90101) (w 0x94c20c40818b92 0xcc09d80e68153 0x20ac2f28b0e81cf 0x12dc46389130277)) (q (w 0x5c2a4854b01ce 0x110427c84250152 0x19841938033087a 0x2044b485310b92) (w 0x152c09d84b68153 0x4ee29880330a92 0x19542af86771329 0x4ec00b84490b5a)))) (q (q (q (w 0x198419388c71226 0x7c668e84250b92 0xa64136c353142d 0xc9c46382b30bca) (w 0x12dc32185c90cc2 0xcfc3f342999226 0xa640d681bf1096 0x14c401981f10aba)) (q (w 0x231c489813b002e 0x10942e48661064e 0x3bc48241f19a3a 0x7c607381f08533) (w 0x2fa2176c0e70035 0xafc2ad827f09ae 0x6d40df882b0fce 0xf4e0468a828733))) (q (q (w 0x2414317821b01de 0x12bc15985bf0b8a 0x16c2448013095a 0x4a203c5c90066) (w 0x118c21280471542 0x231c2e4840708ba 0x101c09d8912880f 0xbb4463879b0732)) (q (w 0x2044b480a903e2 0x172433083270066 0x13da040c58d0036 0xa6402d40a989de) (w 0x1804009413b8066 0x171431a84f5084a 0x7c62e480a90b86 0x16fc159862f07a5))))) (q (q (q (q (w 0x11840098d79095a 0x86c02384631396 0xc9c463805b03e2 0x2a409d85c90cc2) (w 0x1e6c31a89688277 0x16c17b813b0ef2 0xafc009413b93ea 0x274c13f84d703e3)) (q (w 0x6d40df882b0fce 0x231c3cd84410276 0xc9c63189f50066 0x20407385c90cc2) (w 0xca040c01b0b1a 0xdfc09040e7950e 0x460088a430722 0x52c047817f0d41))) (q (q (w 0x5c41798bff049e 0x13f421684930022 0x39a008c00713ea 0x13da047c03308a2) (w 0x2312073c08f177a 0x4ee0198121994e 0x2b3c2a981331051 0x1e940f0817b02f2)) (q (w 0x1cfc03d86f10b7a 0x1f9410e87390e7a 0x6b46cf873507c6 0x4544248063075a) (w 0x15dc23c88f51216 0xbdc05c856111e6 0x1ee159803300b6 0x164c099c36709f9)))) (q (q (q (w 0x52c03d89068297 0x23c4fa82610d5a 0x5c6287882680f7 0x13a431a84a90021) (w 0x5c45f388190c62 0x1e7c3a189511516 0x5e607786530f56 0x10bc1d287670a09)) (q (w 0x13a431a80110d3e 0x465f388190c62 0x11dc107850f0b65 0x2c3c39d853710b2) (w 0x440b8836b1516 0x1304250859b0342 0x17942a98d070bf2 0x3bc32982f70172))) (q (q (w 0x23cc0bc8b5908f2 0x4615985610ade 0x440b8c50f11f1 0x5e613d8b228023) (w 0x52e04786ad0295 0x12dc03d86ad0021 0x98402d80330afe 0x31140a5808f13ea)) (q (w 0x46193813b011e 0x13bc27e80c117d5 0x23c073801109ee 0xd3a008c01b0102) (w 0x20a203dc4f71912 0x2dda073c8c506d6 0x20400d808f0022 0x27405281ec8023))))))) (q (q (q (q (q (q (w 0xf52052c599097e 0x12c4302804f032e 0xd24317858f0956 0x162c34e80a50696) (w 0x16c17b844311e6 0x4ee30080330226 0x255c34186430b61 0x68409083df0e76)) (q (w 0x8d425585c713ee 0x1994179835315c2 0x2d6c1d2862f0c66 0x2ef42c5869d09f2) (w 0x12dc019805b05ee 0x4ec2b986010afe 0x15442a685430a62 0x48635682c30a9e))) (q (q (w 0x48409dc0131315 0x32d42a685430586 0x20400d8011011e 0x35242a3813a8023) (w 0x5c09d40818aaa 0x436009810c811f 0x13943488521011d 0x10d2090c66b0d4e)) (q (w 0xcc089805b05ee 0x4ee353801105ba 0x52e2a48559011d 0x8ac35a8cad184d) (w 0xcc089801105ba 0x175c482417b8276 0x4416e822b1862 0x5ec09d80330226)))) (q (q (q (w 0x44c17b832c8277 0xcc02d801105ba 0x32b42e486af0cc2 0x5fe29e882882f7) (w 0x65e38a847b0c29 0x21240d180630235 0x37402d8577022a 0x5ec47a80110066)) (q (w 0xb1c4b787210dd6 0x46e008803300b6 0x14c43f281eb0b2d 0xcb448386dd10fa) (w 0x46c3568b7717a2 0x295416e811305ee 0x1c8c3e6871f0f1a 0x16c00882c712de))) (q (q (w 0x4ec25b89050066 0x1f3451c86848237 0xdc429e87230a2a 0x16c00882c712de) (w 0x240a0d1c17b0066 0x5ec0d1822b8a2a 0x46e08d80330276 0x192099c5510265)) (q (w 0x279409984f709de 0x78c0bd85510b36 0x46e35c811b1052 0x46c09d86950021) (w 0x1454482411b920e 0x5ec01988f50236 0x4ce019850f0237 0x1e8430a8b89190d))))) (q (q (q (q (w 0x166c1a384c10e4e 0x23dc14685510d72 0xd4c1b888270a16 0x4cc62b88e31186) (w 0x16c00881130bca 0x4608d817b0066 0x143c008817b11f1 0x23a008c0330236)) (q (w 0x165c26f805b8ade 0x12da08dc1eb0b36 0x5ec09d80110456 0x1dec04040118066) (w 0x2532019c6ad156a 0x4ce308861508fa 0x27d209dc59f17c1 0x6d468a417b8aa2))) (q (q (w 0x23c5b480be8347 0x8ae1118a1a817f 0x354211ac3a70559 0x1574631427f8852) (w 0x381c0408172851b 0x3714062809f0142 0x28604181c7005a 0x6a14cc3870035)) (q (w 0x11b458f42ad864e 0x442b783308587 0xc9e436801a85db 0x6a161c5490585) (w 0x15ec69c42ef85de 0xcc631884f8865b 0x1b3208fc11f0035 0x294c00d43478c8a)))) (q (q (q (w 0xb5616a801a8693 0x13dc31c807b1881 0xd9e19183968697 0x6a192c3250035) (w 0x85400d437f8722 0xca6194801a842b 0x6a178c2f10035 0xde400d431d863a)) (q (w 0xe161c2801a86f3 0x6a179c2f30035 0xc6c00d42f585ea 0xb46168801a8637) (w 0xe72169c2d30035 0xbac00d438785ba 0xe461c9801a85d7 0x6a1c9c98f0035))) (q (q (w 0x290c00d4399947a 0xf4e377801a873b 0x6a16dc2dd05b5 0xd3400d43d594f6) (w 0x101e566801a869b 0x6a20cc5f70035 0x29fc00d441b94a2 0xe061c0801a884f)) (q (w 0x6a21acae70035 0xb741d0444195ea 0x110e435801a8743 0x6a228cbb50035) (w 0x2e7400d4455972e 0xe001801a88c3 0x6a232c9870035 0x2a9400d446d9856)))))) (q (q (q (q (q (w 0x43e087801a88f3 0x6a23ecb410035 0x1f7c00d4481980e 0x124e365801a8917) (w 0x6a24fc7770035 0x2ba400d44a19182 0x12ae67e801a8953 0x6a258c9370035)) (q (w 0x320c00d44cb9382 0x13a6560801a89b7 0x6a27ac8ab0035 0x34fc00d45479a0a) (w 0x15564a7801a8a93 0x6a2accc2d0035 0x326400d458d92ea 0x806100801a8b1f))) (q (q (w 0x6a0aec15d0035 0x23bc00d459399ba 0x16c616e8dc28b3b 0x9e22dfc66f0035) (w 0x120c00d427985ba 0x120e5fc801a85bb 0x6a2e1cc290035 0x2fec00d40938126)) (q (w 0xd3e1a7801a8b8b 0x6a06cc0d90035 0x108400d415f82be 0xdee1bd801a8843) (w 0x6a2e4c5f30035 0xe2400d411d823a 0x7560ea801a8713 0x6a064c0c90035)))) (q (q (q (w 0x38c00d40ad815a 0x1ee03d801a81c7 0x6a2f9cc790035 0x124400d434b8696) (w 0x124610282f28037 0x48a2fbc2b516bd 0x1c42091c4091bf2 0x1b9c07c83b10766)) (q (w 0xb82002c0050d8e 0x156c04740f9840e 0x107431d454b8a96 0xa6c0ca82db0a56) (w 0xfcc1c78b1106fa 0x297422b8bd309ca 0xce442480e50972 0xc844398bc705fe))) (q (q (w 0x88c32882ad058e 0x4448483d70602 0x241a0cac66b0d6a 0xc0415681950502) (w 0x656008890907ae 0x654488846f120d 0x2424156871f0f1a 0x37c6cd429b8022)) (q (w 0xb6e1a2890681bf 0x3b4667870d0bfa 0x24243d688d91216 0x191447480df0022) (w 0xb1c14d81951222 0x37e1eb8301055a 0x242406f8293120d 0xf5c18082ad0022))))) (q (q (q (q (w 0x22b206fc2ad17a2 0x3b62b983bf0d62 0x23c2a6811b1629 0xc7c35880ed16ca) (w 0x46e1eb89db120a 0x656009800d1b41 0x285a149c5b91015 0x31743fe429b86d6)) (q (w 0x1ffc2ab8301855a 0x15440d087f30536 0x37ac2f285990a62 0x2bfc40a857309aa) (w 0x20341dc8c450cbe 0x1ab440582ed0022 0x2ddc68983008673 0x1ab44058011101a))) (q (q (w 0xce619c88128603 0x1cdc2b983db0241 0x4448482b317da 0x317c49c4345875a) (w 0x93450a43db8686 0x6d41b5892508af 0xf6c41a833911a2 0x14ae126873a89cb)) (q (w 0x21d43f781bf08ad 0x23441dc8d4f0aa2 0x1804557892c88af 0x171c2e545b98bf2) (w 0x12fc021804d017e 0xbcc21f82050b72 0x18e431a823d0026 0x27d427b84ed057e)))) (q (q (q (w 0xadc22b835306ca 0x13942a888750fde 0x353c19c825311a2 0x24942f286430772) (w 0x2a444a404387b6 0x1fa054c3b912f2 0x5141d987211366 0x1fe1b880dd1442)) (q (w 0x24b43198491171d 0x21f211ec58b0d42 0xfbc13d8205060e 0xcec15a823d128e) (w 0x190c476893100fe 0x126c35889250bca 0x1fe0f587ef14c6 0x1a1c1a9837108c1))) (q (q (w 0x24b45db878d0f92 0xefc67a858b0cca 0x10a4048807f1176 0x14c441a85e5083e) (w 0x13542cc81eb1bd6 0x249432180a9121e 0x1ac41dc8d4f0682 0x18042e5845c80ff)) (q (w 0x1fc198869d096a 0x135433b85a104a6 0x1ac421b88550152 0xce402183b91a9e) (w 0x154130404387b6 0x51c214845901aa 0x19cc19884b5097a 0x313c35186310c66)))))))) (q (q (q (q (q (q (q (w 0x4453183ed046e 0x13542cc865b0cbe 0x23c2b98deb0aa2 0x15635683b905da) (w 0x1fe33982d30c75 0x29404e86070ed5 0x1fc0a3849304c2 0x10a4279845308b2)) (q (w 0x16646f5855103da 0x98203fc57309aa 0x12d4434845f00d2 0x27627c8d1d12b6) (w 0x15463e81ed00fe 0x196c32f80110216 0x37ac2a884d50b32 0xee4176808f0ae6))) (q (q (w 0x179414d40558d5a 0x2963f487dd00ff 0xad45878bdd1195 0x306c46440a98bca) (w 0x294054891f1612 0x2c3c45440a98342 0x2a605480d59446 0x207c41782b31835)) (q (w 0x15c0d080a906da 0x17e425a83a508be 0x13e4198895b0d42 0x14c426a85990022) (w 0x23c2b98deb0aa2 0x2a635683b905da 0x20b4464872b0fd1 0x29543c4873f1706)))) (q (q (q (w 0x42e11182450dfe 0x247c417807f1195 0x29605287d280ff 0x17c08580d5103d) (w 0x107c052807f0ada 0x5d40eb84030152 0x14c4008841d00aa 0x16640d08deb0aa2)) (q (w 0xbb4047857309aa 0x5e202ac3b90d5a 0x10a430380910432 0x2aa41e883310d46) (w 0x166412981ed00f2 0x15cc6f5855109aa 0x26a41dc82ed011e 0x1cea03fc6ad0b1e))) (q (q (w 0x2af2048ca05068e 0x24446485e5041a 0x296270837101ba 0x1a82054cca319ed) (w 0x13cc0528665060a 0x274298841d083e 0x26a42c7838700fe 0x16642a881a100aa)) (q (w 0x23c2b984d51bd6 0x44356865f05da 0xce41dc85a10086 0x2912021c3db0cee) (w 0x14c4628405589aa 0x11da03fc47d05ea 0x1fe2f2807f06a6 0x2761ce8a9b09e9))))) (q (q (q (q (w 0x30a052c3ad07c5 0xe740f0828b052a 0x42e321892481ab 0xe8c35d80430b9d) (w 0x35920a3c3d70d3a 0x1e84383807f10fa 0x51c2fc8b7d0f56 0x22ec5c7892d1376)) (q (w 0xbbc319863705a2 0xdac41a86770566 0xd9422a82051026 0x179432183d706a6) (w 0x26bc4214147924a 0x6c411f82150436 0x1eac49687070c06 0x22242fc8b7d155e))) (q (q (w 0xb4449285e50c86 0x2d0c37f4179840a 0x24040b98cd90a62 0x1a8c35d80430396) (w 0x1154102802f02f2 0xacc1eb862f0c62 0x20d41b283530cee 0x24942f2881306d6)) (q (w 0x81422a417987a2 0x1eac480870719b2 0x17e435d8b7d0086 0xf440bc85bb0d42) (w 0xd4c33b82b307ae 0x5e6492881306ca 0xf5c0bc8333028d 0x5e61ac8578828f)))) (q (q (q (w 0x12607180490739 0x127a071c1bd08e5 0x18a460141b183d2 0x1cb40e5c9eb05f6) (w 0x2dca0f0c7bd0f66 0x7820f6c54d0a86 0x16d20f0c2230ca2 0x7844f583a51a3e)) (q (w 0xc940ea41e18f66 0x8662db817283ab 0xbfa0f7c6ab03dd 0x1d92079c22101e6) (w 0x193432b42379576 0xd8c4ff423d8c82 0x8c4488427b858e 0x201a118c36506c6))) (q (q (w 0x1a5206fc0df0656 0x2c84500428b8d66 0xd32118c2310aba 0x130c48843058eca) (w 0xd4c1b183651052 0x31742d785e31b9a 0xcae1b18828860f 0xc1c45889df0d29)) (q (w 0x241c00889090516 0x243c2f9890f07ae 0x231406f8a968517 0x2122145c90f0516) (w 0x7cc4874307875a 0x22c41d6899883e7 0x23146308d7b120e 0x19ac008890903e6)))))) (q (q (q (q (q (w 0x7ce48789110d4e 0x243c199c0df1801 0xd0634a89068673 0x7cc1a3c6770672) (w 0x1b6439382fa86db 0x107c3288223075a 0xb4427c82c51162 0x241c321811f0c72)) (q (w 0x2424462834b0a62 0xce41b6890f0022 0x9420b434b83e6 0xca44588651075a) (w 0x2424089834b0646 0x23140d0890f0022 0xa2c48281f30672 0x7ce1b28724804b))) (q (q (w 0x241a19cc991120d 0x20a446c890b01c6 0x21240e788c5038a 0x38e1458905004a) (w 0x22c416382b10671 0x241448783230652 0x1f940e288290516 0x21240e788c5039a)) (q (w 0x1d644884025804a 0x96487802501c6 0x2422071c415121d 0x38c458801105b6) (w 0x241a16dc2b3121e 0x17e452e83a51332 0x22c4008890905b6 0x243c353866b01c6)))) (q (q (q (w 0x38c1eb834081c7 0x22c40d98c1881c7 0x2aec072876512ce 0x4448488f5024e) (w 0x243c0718329004a 0x96159828b120a 0x112407183290255 0x964878011004a)) (q (w 0x243c01283331189 0x1fc0bf8b42804b 0x334448887b50bca 0x250c20589070d56) (w 0x11e42c98905040a 0xeec012864d10e6 0x1cb4658896280ff 0x38e012864d0f7a))) (q (q (w 0xe94071823d0049 0x2f441ad407f80fe 0x1c8c38080f3043a 0x242c11e87bd0e5a) (w 0x21241d2864d11b2 0x20a401282c7078a 0xf0c03f833b0716 0x241203fc7a710e6)) (q (w 0x1ac414f84231892 0x188c20284010e92 0x169c1a98b990e22 0x21742f2833511d2) (w 0x1eb4483820d11c6 0x1eec39187890f4a 0x242c6c787bd0f6a 0x94320807f0c9a))))) (q (q (q (q (w 0x39409140e3858e 0x2b5c4848223134e 0x1aac3968707080a 0x38c32b89110f7a) (w 0x1fc32688730c82 0x17144b940e3804a 0x81423b89068247 0x1ed403f81d50246)) (q (w 0xd4c012864d0cae 0x4ae1ba891110e6 0x241429e8a2b0d09 0x20a4488812b0d62) (w 0x4ae1a9829906ea 0xa7c1028a7d16bd 0x193403f84010b26 0x1ed44ab812b004a))) (q (q (w 0x38c012864d0cae 0x1fc31f890680ff 0xb543e1407f804a 0x2eec103800481c7) (w 0xb1c32084e705c6 0x4ae6688906800b 0x82c314821f10c5 0x5fe17082e5040e)) (q (w 0x2db2103c5350a75 0x454458421f89ae 0x13bc086423d907e 0x144029410d89e2) (w 0x1284116848280a7 0x1a410f428b85a2 0x353c3588598843f 0x1a0c3058ab285b7)))) (q (q (q (w 0xc742c642e38d0a 0xe7410a84548673 0x34631880d08683 0x308a1a5c21505e5) (w 0x3d413d436d8ab6 0x19944d2427b875a 0x28dc2f682af0796 0xfcc4a542af84be)) (q (w 0x151402a854f13e2 0xee444a438796ee 0x27c4588854514c6 0x139a1c3c3871112) (w 0x312c23283531642 0x14441c5c54f13e2 0xcda1c3c113070e 0x15fc013880713b6))) (q (q (w 0xc0219bc6b707ae 0xcdc409876f0bc6 0x7a44f48d188603 0x11242bf83370602) (w 0x18c44f14301870e 0x1adc2a7846b161a 0xe1e013838a866f 0x1adc2a7848f1c15)) (q (w 0x243c06f8b3c8717 0x2cf41f986268747 0xe2c58383bb8d6e 0x204c1c383a30602) (w 0xe2e1c3838b0776 0xe1c1d183011109 0x1adc1c5808f05da 0x173432d4301866e))))))) (q (q (q (q (q (q (w 0x1adc6f48300866f 0x243c0088880870f 0xf8a1c5c4490d7e 0xc1e0d081d1060e) (w 0xacc18386a90c4d 0x9c09587bd0e86 0xe1c1c5866d0c9a 0xe8e22481308257)) (q (w 0xe2c09588070caa 0x9ea095c38b0a1a 0x144a13dc653034e 0x169c01085e70d92) (w 0x7941f340218b52 0xeee03986be8717 0xf0e3478b610d21 0x1edc2d3861f0cad))) (q (q (w 0xf6e39d873d0f12 0x55c00d85511011 0xacc1ed83e30342 0xe7422a8205005e) (w 0x202c32a87ff0ff2 0x278430e8bee87cf 0xfb631e836b034e 0xf3c31e8c5707cd)) (q (w 0x202c2f283ed0fe6 0xefc3ff83d10fea 0x297c34143e7874a 0x5fc5a5843287db) (w 0x18a416482cb0416 0x5fe17282e10c42 0xb261c380eb1161 0x944838231140d)))) (q (q (q (w 0x1a9c19988c50caa 0x195401288070382 0x1d6418e8333118a 0x8c462289048463) (w 0x8f40d683448463 0x5f42bb89071092 0x1954012880710e6 0x8c44588333118a)) (q (w 0x282c526417d8a9e 0x201c483867d0f72 0x1a9c3358655004a 0x231400889090446) (w 0x241411888b10666 0x133c467417d82fa 0x8f6516814a8463 0x3cc0f0857b1091))) (q (q (w 0x36c002803f0296 0x88c1f882ff01ba 0x8f445882c70286 0x1cb435588d91216) (w 0xd4c3de87230e0e 0x2b5c215838f1052 0x178c226400590e6 0xfac32b800512c2)) (q (w 0x1aac320887315ae 0x3cc42440058592 0x9bc19a835b1a4a 0x236448585f517a2) (w 0x125462588290d56 0x1cb445882c7172a 0x287c32b87bd0e46 0x144bd814b145a))))) (q (q (q (q (w 0x201a002c6410caa 0xb2448280050a2e 0x1a942bd8bd2800b 0xfac668403f94b2) (w 0x7864018a788287 0x8f604e86bb1a35 0x73c20c807f1161 0x2eb467a42cb864a)) (q (w 0x15544b5855f07f6 0x16742288a7903c2 0x9443982d1060a 0x30ca0f0c1db03d2) (w 0x244415a85e50d9e 0xc94483863f0712 0x1f940f08a1f004a 0xb2c32a89db03ca))) (q (q (w 0x29e20f0c025118a 0x22c408d8305093e 0x2314192802500fe 0x7861eb807f83c2) (w 0xb2e2f28b471b1d 0x19d2170c2d306a1 0x27fc39d861b0c4a 0x1ccc200430587be)) (q (w 0x164c0e78325078a 0xcd4203812c866b 0xbba19ac1cf064a 0xc9460043458c66) (w 0x24c2f28cd286a3 0xe2449284d1056a 0x76c0f288350fde 0x159c16987610342)))) (q (q (q (w 0x246c0f0833510aa 0x7f4255832506a2 0x7942e1435b8b26 0x1df422d87ef0196) (w 0x7842b3853d1686 0xe3e49285e51236 0x76c0b48d0d0961 0x814017838f106a)) (q (w 0x265c19a88550b26 0xb4c16a835106b6 0x164c0fe84ab07ae 0x244a169c32505de) (w 0x150427d43358a12 0xb2c3da85310f12 0x192c10283350cae 0x78425586390c7a))) (q (q (w 0xb4c2aa83890126 0xb4e192859303fa 0x30f4096802b04c1 0x6c40018260866b) (w 0xe19281e9187a 0x30f4088801503a9 0x3ec0f48325024e 0x30f403a4111864a)) (q (w 0x7a419286f701b2 0xe35880030222 0x13f427b8c3f069d 0x366126891280eb) (w 0x1424088cd8f0f6a 0x24c1a98a1f0363 0xc169832706ea 0x179449241d583c2)))))) (q (q (q (q (q (w 0xd6e3be89570d0a 0x14f42b3838988b6 0x246c41a88550fde 0x10240f2832703aa) (w 0xd4c0f083251372 0xc1ba80930532 0xb4c1008385128e 0x1f9c53e85f683ab)) (q (w 0xc940f0863d0a12 0xb4c00183750126 0x1fbc29e838883cb 0x287c0f2891b106a) (w 0x24c14c8353064e 0x48c102800306ea 0xc941bc8b5107ee 0x75414886a30ac2))) (q (q (w 0xe1410089470676 0xd4c0d8412385a6 0x246c0f088b30ca6 0x24c00181230d5e) (w 0x14240d8c2d306ea 0x170c06541d583c2 0xd6c0f0845b0fde 0x215441a85670a7a)) (q (w 0xd4c0f086af03aa 0xc1ba80930532 0x6c4169812307f6 0x7564fe86848363) (w 0x6460938abb0321 0xc19281e10196 0x6c4169812307f6 0x782001c1230d5e)))) (q (q (q (w 0x14c408f41238a12 0x245406580751226 0xef41c281e10246 0xb4419282010676) (w 0x24c31e86550006 0x782049c2d306ea 0x157c22341238a0e 0x30fc29184430516)) (q (w 0xa641ba890100ea 0xef41c283b702be 0xc9416982010676 0xd44049800305a2) (w 0x24c1a8891b0246 0xef435884e880eb 0x1d40f482010676 0xc94169800305a2))) (q (q (w 0x1d616881848007 0x24e3578775189d 0x48e322895707d9 0x6c64598d811225) (w 0x7861b8853d0d09 0x320f2c3711b01 0x77c06285270912 0xfd41fe817302d2)) (q (w 0x2dc434840c58106 0x4448441df876a 0x80617b8651143e 0x2114041806d0175) (w 0xc3c08180fd052a 0xe745c684411572 0xc6c20c82d106fe 0x1f5418d82d105de))))) (q (q (q (q (w 0x80c17b85470832 0x20c0158c428517 0xf4c20d878309ea 0x43c1a4830f020a) (w 0xb4e1e882d1063a 0x6c14b86bb0d3d 0x9c068c55b01a2 0xcb457f8087100e)) (q (w 0x80c16883170946 0x192192c81307a2 0xcee1128b9f0c0e 0x60e2bd8cab0305) (w 0x31ac179802b0179 0x19411e86bb02c6 0x8940c18049030e 0x201c3c18083004e))) (q (q (w 0x204c1928107020a 0x1f446b183d105a6 0x6cc0e1828b02ae 0x684168857f037a) (w 0x379a032c3d70406 0x25b440981879342 0x201c08281070f06 0x1ed4126880a847b)) (q (w 0xa3c409863d0cae 0x193c11e87f306d6 0x129c210880d100e 0xc5a11ec0651012) (w 0x15dc1e8823d1022 0x19440481a105a2 0x4bc24680d4847b 0x914102805708aa)))) (q (q (q (w 0x94433882b3047e 0x35610d83d70406 0x2bfc134c4df04d1 0x1c1c06a856f0ae6) (w 0x192431e86570f7a 0x204c1258297052a 0xc5c5048c530472 0x35640682d105ee)) (q (w 0x8e4409831d0625 0xb4406a83cf07ce 0x9ac58140d58fe6 0x2144098399063a) (w 0xb441e483e706fe 0x5bc29686a484d7 0x204304801311e6 0x21405e84d909be))) (q (q (w 0x4a040c04d008e 0xaf409780c309b2 0x28c412e82e1027e 0x134116839d0102) (w 0x3541358317008e 0x1fcc1eb820305a2 0x30c26c81f08103 0x14b412840c3825e)) (q (w 0x2574479824b0522 0x2dc26f801b02d6 0x4a007c551001e 0xa4425f82510ce2) (w 0x21404388f3057a 0x3e061800f017a 0x4e0258051008a 0x2043f983d70406))))))))) (q (q (q (q (q (q (q (q (w 0x69c48681af0fa2 0x194404823d0fea 0x33bc10c40b78342 0x30e127837f010a) (w 0x2bfc338856f04a1 0x2f414884d909be 0x80c05d82bd0176 0x4be0bd878281ab)) (q (w 0x20405b8a991012 0x19448688090342 0x6bc3e881a70fe6 0x8e2040c23d0fea) (w 0x2de25484cb1556 0x30bc422413f8636 0x1f5409f810301fa 0x10640d081b9034e))) (q (q (w 0x21520b5c0810636 0x2aec14789230a1a 0x40c07e8849108a 0x106417b884b027e) (w 0x235c173413f8636 0x6607e81030032 0x47618d812d023a 0x6840b583d70406)) (q (w 0x29dc23a416f8102 0x1b41e48ab9061e 0x1f9c3cd80830186 0x40c07e816f1056) (w 0x10641eb820305a2 0x5ac09f81af0636 0x2dc0d080650102 0x1960d080810636)))) (q (q (q (w 0xf440ce809f19cd 0x68c40b88530aee 0x6b40d082d105ee 0x2b72036c065036a) (w 0x2a3c122884700ae 0x195c3de82b30e0e 0x20630688570c7a 0x15bc2b982690329)) (q (w 0xd2442a86490102 0x314c1e78295052e 0x20cc427821b0472 0x15440b9408185a2) (w 0x2de1e4837f010a 0x6840408103862e 0x1b4419883b178a 0x20603281ad05a2))) (q (q (w 0xb44419883b016d 0x11c026800e816f 0x20405b831700a6 0xb444198bc51076) (w 0x1940d681a107ae 0x21c068400f80da 0xcb448d8be9088a 0xf4442184a30692)) (q (w 0x20ac43b87e71096 0x6841eb82d1001e 0x6d40d681c1037e 0x110c05d400f80ca) (w 0xc346298239013e 0x34b4041810705a2 0xcec14880aa809b 0xf44168830f063a))))) (q (q (q (q (w 0x13d41ce834a80a7 0x11140c1805300db 0x134187831d1236 0x20c1e8887705a2) (w 0x20ac3f3884b1a5a 0x14e580800c809b 0x3244029860700d9 0x1e2029c00b0aee)) (q (w 0x1204053829d18e2 0xbcc10a802b09ea 0x58c56f406d8016 0x29c14e8a9500f2) (w 0x2c34b806d073a 0x35341a084f480db 0x14c1eb800b00da 0x68408985770752))) (q (q (w 0x121c03b80348017 0xd60458cb709be 0xbac01a80551b4d 0x341b0808b02e6) (w 0xb4418e830d0016 0x41c08282610752 0x6d4007804d0aee 0x44c0df81c1035a)) (q (w 0xf441eb81a100ca 0x2ee40b184fa8017 0x18c42e283450336 0x56c23a85bb052a) (w 0x41c082800b061e 0x134168857707a2 0x7040d681b5001e 0xf5c0d08065037e)))) (q (q (q (w 0x6542b982848017 0x334067840d18ce 0x20ec0098a99108a 0x2c5e283d70aa2) (w 0x6b40da800f009a 0x19408981bf0382 0x3812005c3d70342 0x15342a18d290292)) (q (w 0x144441a400d849e 0x1340058829051e 0x7040d681b5001e 0x6841eb8065037e) (w 0x3463f88268017 0xa1c12e8631151e 0x17fc53285bb04fa 0x27542a98d4b0bf2))) (q (q (w 0x1c1c4ab87a5055e 0xacc3de87b50f76 0x18f43258d8f0bca 0x20d441688371052) (w 0x6840da81a31062 0x9d413082530b5a 0x44253857705a2 0x154a006c00b07a2)) (q (w 0x8241ee89d50492 0x11dc3a189570f4a 0xacc3de87b50f76 0x192c6c785e506d6) (w 0x108440387f30c7a 0x34409880b101e 0x44253817505ee 0x61c403400d8016)))))) (q (q (q (q (q (w 0xd0412e400f9026 0x17e42ff8a6504fa 0x17942a989d51a96 0x4e15782b307ae) (w 0x2e9c2e7822f04e1 0x2842a889a10036 0x1fa405680831716 0x255c3d28b4f0026)) (q (w 0x192c6c787b50f76 0x441eb82530b5a 0xb441e882750aee 0x6e4dd809c8027) (w 0x23ac34286650a62 0x17e45eb40358bca 0x1c1c3d2855315c6 0x18c01a87cd0f92))) (q (q (w 0x10c2f289010b9e 0x4c3f78147124a 0x15dc00882530566 0x2cb4085401387a2) (w 0x4e25380110026 0x2e2c0508b7f0035 0x1fc400dc551044a 0x129c00982530aee)) (q (w 0x6c3f2401387ae 0x3400781bf0026 0x9d4082825304c2 0xb44080857707a2) (w 0x2c00881a107ae 0x21542888848801f 0x3c0058011035a 0x21c47982508027)))) (q (q (q (w 0x13c061815501aa 0x348c02280510096 0x1eec3d285530bf2 0x24343fa864b1b1e) (w 0x4c409880b100e 0x440d083d70212 0x534007857f0016 0xcd42a4401384a6)) (q (w 0x94c009831b0a52 0x4e00581a105a2 0xf241ce894505e9 0xbd200dc30b079e) (w 0x14a41ce8cef005e 0x5a017c01505a2 0x17042e7843d04b2 0x1a945eb867102aa))) (q (q (w 0x1fd201ac0150022 0x5c2068be51a46 0x180c01a856f0ae6 0xc34240837f073a) (w 0x3f4066801b005e 0xf5c1688013002a 0x4e007800b0342 0x6e0da81a70fe9)) (q (w 0x6e00d81770fe5 0x6c0d081a70239 0x1f52017c00f0026 0x151c42281b9185e) (w 0xba01ac01b0342 0x61407e803504a6 0xbdc009801b0636 0x3e007800b05a2))))) (q (q (q (q (w 0x55c42581ad1011 0x246c28889048027 0x2c00780110382 0x201c2848918805f) (w 0x4c0ba802f1026 0x3c005801105ee 0x94c294846c805f 0x2c168802f0636)) (q (w 0x6f40d98816805f 0x24640d3882a806b 0xbdc0898419006a 0x2022022c02f001e) (w 0x114025cd631aee 0x13ea007c00f005e 0x50406980170a9a 0x2b64149841f001a))) (q (q (w 0x204c21087d106d6 0xf440cc81b50372 0x129c2bb81a1001e 0x2c008801b0096) (w 0x20d42888828801b 0x343f9800b0022 0x4dc1a58260801b 0x7fc0cc83c7073a)) (q (w 0x9d41e688430aee 0x211200bc2d107a2 0x21412e8ab7027a 0xe742a8816d02e6) (w 0x40c41d8233045e 0x5c41d8bc505a2 0x2c0d681a1001e 0x154455b812e8037)))) (q (q (q (w 0xc5c119822f073a 0x24340d783e70fa2 0x6c10188130fea 0xf5c168857f002e) (w 0x2c00780110342 0x2bfa00bc00d029a 0x1f44196809d0ab6 0x68425188090386)) (q (w 0xdb45f4401b8026 0x6fc0e087e7065a 0x128c0ff839d0036 0x4c1e883cd1086) (w 0x684168800d002e 0x3c1bd800b001e 0x3650885908017 0x3e3e881c10fcd))) (q (q (w 0x5e0df81c31011 0x22c200dc66b16dd 0x194c100402f804e 0x13635682ec808b) (w 0x3a027c31b00e9 0x176413c400f802e 0x1463248116802f 0x104a029c3230da1)) (q (w 0x17542ff406583fa 0x1d60d680a480db 0x156203bc011177d 0x1944011407986ca) (w 0x20620785b28047 0x112a045c1c90169 0x54064409d8baa 0x27e31f83da802b))))))) (q (q (q (q (q (q (w 0x122004c0090061 0x19540214031838e 0x610580008093 0x65a050c1c703a5) (w 0xb1c34440a58bce 0x2ae321811e814f 0x2b6168831b05dd 0xf2c0c4837f0111)) (q (w 0x2cd446540898302 0x2c205ac011101a 0x24e205bc1bb02a6 0x2ee298855d181e) (w 0x2fdc49c89970fc5 0x217405b88350176 0xd4c4e786e30f56 0x330437f87050e0e))) (q (q (w 0x18416382b51976 0x51205bc20d099a 0x31b46a840bb86ca 0x1e003827e8187) (w 0x982064c05713cd 0x62066c12d07f2 0xb9c2ef812d005a 0x2052067c31f03d2)) (q (w 0x32ac63140d1804e 0x195c66487b481a7 0x3fc0c940d58c7e 0xd9428e8c8081ff) (w 0x35448941038c7e 0x111448e89050c96 0x1940b38334820b 0xb441bd839701fa)))) (q (q (q (w 0x1960af831b015a 0x81420f8c7b05e5 0xd4c2f28b430db2 0x12442d54107849a) (w 0x13f427b841f0c72 0x9341a981070a62 0x179432b87b50f12 0x1114325891d020a)) (q (w 0x41e489863f120a 0x3212084c011066d 0x42e1d68a731356 0x244c3ac8c571239) (w 0x4c0748c16822f 0x3002009c8091096 0x1a9c24c411d855a 0x22ca097c4b7023f))) (q (q (w 0x315c62e88c703f6 0x4f62f28011122a 0xd4c179413f9226 0x125c62b8a17040a) (w 0xc2410f84c1001e 0x13f429885e50c86 0x3c13682f28283 0x30c037802b18ae)) (q (w 0x13c4298814104c2 0x179427c84fd0c72 0x88c67884628057 0xacc68388b30982) (w 0x4f40088915063a 0x1e843c78707087e 0xac20f8bb70f12 0x10743308c9b118e))))) (q (q (q (q (w 0x4448a82bf17d2 0x274c48986430bca 0x143c47b891b025e 0x30e08389051012) (w 0x4ec33f82d51609 0x13b4130853109e6 0x2edc3c687c90186 0x231c015841f0852)) (q (w 0xafc5f489151936 0x17943218011083a 0x23dc09789d31226 0x246c48288090a1e) (w 0x7545db402b820e 0x34742e4841f06a6 0x4a061c5e50c86 0x256c34f833d074a))) (q (q (w 0x30c130896912d6 0x2e3c3ca82050bf2 0x196418e88b30446 0x190c00889150b3e) (w 0x246c159813d0bca 0x18e416a85948027 0xab400988c68187 0x30c055891b027a)) (q (w 0x4448a84ed0a62 0x246c4e98913027a 0x30e08c82448027 0x17941268a170dfe) (w 0x1e2430c41198566 0x13e41678727083e 0xb1431c86c705fe 0xd4c1ac82f30e22)))) (q (q (q (w 0x30c502413b8c86 0x4ec126873b0dfe 0x1e5410282090bfa 0x3bc1118b8f0d86) (w 0xc7446388b30566 0x193c48b88dd055a 0x190c00889150b3e 0x14c408c40c38bca)) (q (w 0x17f41a7813b09ee 0x2e3c3ca82050412 0x1b0c32780ef0446 0x190c2cf85e50566) (w 0x43c1e7846c8233 0x231c08c88b305a2 0x4c01b80c31802 0x4bc489802b027a))) (q (q (w 0x2374404850f11ee 0x2414327891710ee 0x41c48d8011122a 0x5e41268d948027) (w 0x1e5410485fd046a 0x1dc43b982231512 0x245c032851b1166 0x112408989050c9e)) (q (w 0x190c00889150b3e 0x2cd446382b30bca 0xae083891b0026 0xac59a8c57118d) (w 0x244c083891b0026 0x15744e989e28057 0xac25b866b0d4e 0x6c2015c1071236)))))) (q (q (q (q (q (w 0x2614191832906a6 0x245425b8db50aba 0x442e640378022 0x41c48d802b00cb) (w 0x1c5c07880a68057 0x1a1433385eb0ebe 0x29e1b286450d06 0x296a061c3a70001)) (q (w 0x3c611183ad15d6 0xf5453583650361 0x2cd446380370056 0x246c00889150026) (w 0x36c3604013820e 0x13c41b382608057 0xc8c08b40378c72 0x246c59a88c71166))) (q (q (w 0xa84061822a820f 0x255452a82fb117e 0xb1c32887190e3e 0x1efc48941178446) (w 0xd8c08382c70446 0x4459a8915118e 0x4c41581051236 0x1cac06c873a820b)) (q (w 0x3c442580fb0fce 0x36600188c706d6 0x41e2138ae11985 0x22cc16880ad06ce) (w 0x1a9c6da890501b2 0x441938329122a 0x41a06cc0031056 0xc6c16880ad072e)))) (q (q (q (w 0xdac08841078006 0x2414222864b123a 0xc46380d91236 0x366009882b020a) (w 0x231c0fd8df71165 0x245448289130cc6 0x28ec50341058022 0xacc60b83a50972)) (q (w 0xab407788c7036a 0xce43ac86a71166 0x4448a890510ee 0x199c10481328223) (w 0x23ac23b8b0f1172 0x255c15986430bca 0x281439f87a50e76 0x2374489836b036a))) (q (q (w 0x20ac0828111123a 0x246c00889150026 0x36440489050a22 0x246c082811d118e) (w 0x4c41589050a22 0x982009c0d91012 0x67409b81390146 0xa1c4fc40a38332)) (q (w 0x2e8206cc2a316fa 0xd745a6410585b2 0x4660368ce48223 0x295a082c0fd0209) (w 0x4ce1548ba91a12 0xc6c16880791409 0x82c6e741378016 0x304047405d80ba))))) (q (q (q (q (w 0x7a408280ed019a 0x3060c583bf063e 0x3b62b88575011d 0x4ee2cb854300a9) (w 0x166209ec573011d 0x15cc02d413b8276 0xb7202dc5a30276 0xadc6af414181fa)) (q (w 0x311c196808e828f 0x1bec1284149839a 0x17720a9c24b079e 0x23120aac1f51ade) (w 0x69c41c4005800a 0x31603780c482af 0x35aa0adcaf705e5 0x1ffc3f986490016))) (q (q (w 0x58e40687fd102a 0x33820b5c4a50ead 0x5be080819d0476 0x26fc1b4800b1409) (w 0xf8a0bac7bd0e86 0x10ea0bbcc850016 0x134a0b5c49d02d6 0x46458941818fee)) (q (w 0x1d4c0b585050ad6 0x88c11081790e22 0x296c312862b043a 0x1ef439680f50daa) (w 0x1eec3d287b312a2 0xc3fe411986b2 0x8d4109416b9152 0x61616387ac8307)))) (q (q (q (w 0xbea0c3c0031015 0x61c46441898c2e 0x4ce099888a830f 0xdda0c5c18d02d1) (w 0x1994091418d86ca 0x64e28b80128247 0x23220cac8e311f1 0x332441641979992)) (q (w 0x188430f8c5a8333 0x21020cdc20d0206 0xd601a88210352 0x20c04283cb0145) (w 0x1e846b3408584a6 0x1c540ec87890fde 0x22d2051c5e30ea2 0x67600885cd14d6))) (q (q (w 0x23a0bfcc9f02fd 0x42a0d1c4d909be 0x24e2085c6510446 0xdbc07c41ad9252) (w 0x6be153861281f3 0xc543198d6f0d3d 0x3ac45d41b18622 0x238c49241bf870e)) (q (w 0x72600888228383 0x74e1ae836f0e19 0x28c20eac4c50b11 0x94c1ce41f184a6) (w 0x7f6129838083eb 0x2c9a0ffc2530869 0x94c5a8420184a6 0x84e12988248407)))))))) (q (q (q (q (q (q (w 0x2e1210ac25308d9 0x94c1c1421984a6 0x8b61298da8843f 0x2bea117c25307d1) (w 0x94c3d8423384a6 0x8ee1298338846b 0x256211ec2530795 0x94c050424984a6)) (q (w 0x22e129808a8143 0x2cba018c2530061 0x94c00c424b84a6 0x24e12980928033) (w 0x222067c253019d 0x94c0a9408984a6 0x17e02f81aa82a7 0x5fa0d5c0111bb1))) (q (q (w 0x1ce439d89eb139e 0x25bc38e81e082ff 0x234c19088bc83c3 0x1bf41aa803c849f) (w 0x9461b28090807b 0x243a098c1311025 0x4c2129c8130a16 0x4c6129891b0086)) (q (w 0x94e37f87a101b1 0xf9212cc0550599 0x73c096425d8da6 0xeec56d8cc084d3) (w 0x2494098890f00ae 0x265c6db822c84d7 0x303417e892d074a 0x1146e6871912aa)))) (q (q (q (w 0x24e449288d1058e 0xb0c0e7857c845b 0x265c16f8b79145a 0x15fc098822d1176) (w 0x8b60e0893911a2 0x9a40388d35024d 0x9ac0924071839e 0x3d442a81cf01ca)) (q (w 0x22ec49c890f045a 0x49e09888d1063e 0x9a615d83fd0cf1 0x2d72093c1c1024d) (w 0x1014492837d016e 0x73c4cb83c51372 0x4c448780f510aa 0x2404093822d11a2))) (q (q (w 0x8d40aa40b79272 0x2dc45d81ef145a 0x39446881311272 0x2de0e08127045a) (w 0x7bc51682350361 0x215407a88bb077e 0x243c49c899700e2 0x4c40e080e511a2)) (q (w 0x1c605b8127045a 0x2de487857f0195 0x100404580b30141 0x9da045c1db078a) (w 0x24e44cb8b950036 0x33243d0401b91a2 0x134415a892517ee 0x2ce2059c7ef0143))))) (q (q (q (q (w 0x73c0a4808504d2 0x80a042c073078a 0x20c5bd81690272 0x22c0428d35018a) (w 0x20d40598083839e 0x73c1e2801b06e2 0x243c2b0856710aa 0x1c41a988d10262)) (q (w 0xf1400d4085816e 0x23440e7807106a6 0x22e050801b8262 0x21c26e818b0179) (w 0x1fbc03980831a76 0x6c1b888350116 0xd4c4688131039e 0x1fba00dc0b700e2))) (q (q (w 0x116c25684bb0716 0x53c49687851ad2 0x28b413788bb18ba 0x77c1e185310bc6) (w 0x1aac4bd8b95106a 0x24e44928c4b0cd6 0xd4c46881311262 0x21448780b700e2)) (q (w 0x5b44af81648107 0x17e424d854b112a 0x1412043c60f0506 0x21c5aa849d09d6) (w 0x1c4c1d287530f3a 0x1e8412980f312ca 0x27b466487270ed2 0x23b44e989250bca)))) (q (q (q (w 0x2dc22483531262 0x76c1b7835d010a 0x1c40418371106a 0x114163813111a2) (w 0x243c00d885501ea 0xefc55d80cc8037 0x22ec042c31f020a 0xdc441a81db0036)) (q (w 0x1c446881310106 0x35c4092401b816e 0xf944bf80a680e3 0xe40d2408386ca) (w 0x1e940528a4d048e 0x1cf439f87890b7a 0x6f41b18a050e76 0x24fa043c20d0566))) (q (q (w 0x107c1ca83530146 0x157442a84fd0366 0x19ac0438835045e 0x24941598c571272) (w 0x2dc224801b0262 0x22e358805a8037 0x27942978d3709c5 0x20a050c54f0b36)) (q (w 0xe94514886101c2 0x31ac32281b9056e 0x14c449c87ef0936 0x27cc0508d37112a) (w 0x23b42b88b010b2e 0x7441b182c71262 0x243c13d88550aee 0x28e098801b1236)))))) (q (q (q (w 0x165c2cd84871a9d 0x2de26f8c0a8167 0x2f615a8cc11249 0xb9a05bc54d016d) (w 0x2ce41a85510166 0xdc43f780610179 0x6c48d81bf1272 0xe7c0d140bd9202)) (q (w 0x7a405b82db1a9e 0x2dc05e80b2816f 0x246c358813103d2 0x6b2059c8bb0036) (w 0x287c45d80a30d52 0x6c48d80b311a2 0x28c12588348147 0xcbc00d891b0262))) (q (q (w 0x129c0d640a38166 0x246c09880c111a2 0x1a0a059c0a30036 0x19144e188670056) (w 0x178c242876f1272 0x25404b80990416 0x2bc43c82310162 0x24c44768061099e)) (q (w 0x273c15981310226 0x1cf42de873b12ae 0x281439f87a50dc2 0xd8c00d891b034e) (w 0x57 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6287809446716622978699781021671442),(1,12953264180),(2,1139477231950102581),(3,1044961570877145221),(4,544759511011577729990475849861),(5,100609676443681),(6,1008893187613794337),(7,1008889889078911009),(8,2040039),(9,1835104),(10,67101286662874168533590068),(11,1711473419906539573),(12,8301859076023881072668),(13,136347495702581),(14,138555177050236),(16,59152998822036289212844369990027124742),(17,13909308940825219350550),(18,10268639318),(19,16979533911),(21,614054529953654453101719166993),(23,139100435718198),(24,8191070527389791559732),(25,1121520015763570845),(26,864778000343506977),(27,1121512317974159492),(30,735367516901906030395233050668),(31,9224444005729028005974),(32,37783285587324972227100694),(33,123708548251768),(34,974903),(36,136904298799256),(37,1008892088639037473),(38,16711950555),(39,1040432129505288244),(40,544994935452770372),(41,1121496923066540177),(42,123709689569481),(45,140752589496480),(46,2213848006015353782277),(47,10330316306611169296401),(50,16712016072),(51,589388335463155139199893072134126442790916),(54,4095636594410358423596),(56,74960817127884703157862520),(58,11806208971389683359769),(59,76171551048213166906933438),(60,828760196360183869),(61,120958628175924),(62,1032474635974962230622274428945),(63,84118411411508),(64,32039854985043498058162180),(65,93546884545817836064144158863208193892616652227608580),(66,905329640255783065),(67,3726679191639965474845),(68,7047372394819597934644),(69,123708548587680),(70,137454927200319),(71,14631420108),(72,37782326356633688952012820),(73,9187478453940257226912),(77,684615867199561752),(78,274853519207739438184538759212),(79,1445722008087994404),(80,633901773822803816379938242680),(81,1117002670965456949),(82,13578406975248078905392),(83,284361177856530381169525344900797505773239267867590660),(84,13171538247721515458585),(85,55617155306169767685750836),(86,103366375186484),(89,1117002669421953077),(90,136896043286552),(91,9150598476589236887672),(92,1491011),(93,11363757335096324431892),(95,70125999554378543873982599),(96,123708011634841),(97,51509734987504691356849847958090588178),(100,1013396238090027017),(103,8301904128513232019484),(104,684615321202122776),(105,113263187828869),(106,563016481794465845),(108,13578136772466186821679),(111,136902151184470),(113,716158662482223156),(115,864776898751414333),(117,139103321989303),(118,9445746398264686805151),(120,3800421128089903751199),(124,1387177408263987220),(125,101165741318289),(127,87421443301508),(129,4612231018860264300597),(131,9298194941679693406260),(132,17181909192),(133,4612149924926826389535),(134,14161658060),(135,1121500773101920308),(136,11363757363134139375636),(138,86865109786647),(139,93393430738892324908490805),(140,34438026286816861316893347205152116238216159658015),(141,869295343664889942),(142,16711688244),(143,16980582557),(144,1139547609889358012),(145,15385715076437346058293),(149,139103321006135),(151,136899734765664),(152,16644243576),(153,67132504925769911695794829504406667296),(155,11806740450026950500404),(157,1153045214564786336),(158,123710025187532),(159,1121519460906958901),(160,828762947018973236),(161,206723622051941),(162,11363757332347545362452),(163,1657385142521962513),(165,16980353230),(167,130870131137938629398536221),(169,9224371937139404169366),(171,36574359767707044047740957),(172,1139548160517578940),(173,66497856856305024539598900),(174,16979828788),(175,100616321048628),(177,41875347296849818681573624103618117656),(181,819690320177823768),(183,69521425837994449839579289),(184,109957874376729),(186,1697957673221759021),(187,11806740434629761155120),(188,15089999660526313381934),(189,15100780691),(190,16980582486),(191,53337626352858193855912039229916880916),(192,63145551169535893015914955467708235792),(193,2150183025642303247210969714434052),(194,1387177408398270509),(195,54979876782104),(196,7708083209995277477868291561545766),(198,1072093857306956329914869407797),(199,990905181209624640),(200,905324690909946009),(201,15033376793),(202,900788649783164981),(203,1878106606118895669),(204,1878086814909505564),(205,309521584107487937308054224949),(206,1121506268646506550),(207,39715351877986009869311789911239737490),(209,123709689569425),(213,16980582600),(214,1135043453592805429),(215,1657385141380964369),(223,1139547060267655288),(228,1153058407227859127),(229,1022632168554639751471857852454),(233,14610384314609596538926),(234,106389051217826614836723729),(240,37782916796555387241472025),(242,4612149944718035689501),(246,1013431426019229760),(248,16845750444),(249,309520675531379683284700413984),(250,103915527053364),(251,990901881802064029),(252,11400619292548458135574),(253,16711688375),(254,139100905914420),(255,9445872480361213517876),(256,70125113953008977955586180),(259,2150175606465101724096830399414301),(264,11363649248705133297709),(265,139103322054790),(266,828760199649271860),(267,11544076420),(268,1153060608801169580),(271,139103321833629),(274,14698143901),(275,1612345298024587311),(276,3456759802611396243640586916833859183545827332),(277,1333122118913024036),(279,1139521217314922649),(281,990902429678821529),(283,60755311661700944151896150),(284,126455515504774),(285,139104932519988),(286,12819202207),(288,9187383872848443678865),(292,950370032562618505),(293,123707407442073),(294,229256563826748),(295,9298280511169976860726),(296,4612100385330790924308),(298,4612140932571649646624),(299,4464643543924417667101),(300,1013429776415973533),(301,20771337609745775615891122542405337132),(302,3984857043629607616544),(304,9798992004),(305,13909367505765404090406),(306,1441220604597608473),(307,262474420603564631530274086916),(317,3210026233041367851037),(320,1400676115739500597),(326,139101711081605),(327,136904298651700),(332,106115556941876),(333,4612172457769041133597),(336,11437445232199360462895),(338,122113314174702019078783005),(351,1794205),(352,75864707389313344678264880),(356,139103321989206),(357,4612231018860264521764),(360,12282388532),(362,12013690932),(366,101167351906356),(369,63145591211942288674074855209918054460),(371,15101100189),(372,8486033757492134617136),(375,103366442500148),(376,101167016476724),(377,103366039732276),(378,103366442385460),(380,1396149973036613654),(384,1139534413736116279),(386,2535593386949125638319018499899414),(387,792349633160537388587342553136),(388,1044949476249731207),(396,106115288719412),(397,101717107744820),(398,136901614297140),(403,140754199715892),(404,136901614051380),(405,702608825232367669),(407,1116998273120780341),(408,2056388),(409,16711688278),(415,1040445326866243729),(417,16711950460),(419,68727530504245),(422,106115154231348),(423,116010826104884),(427,11806208975238309601309),(438,923341288442667153),(454,123158187737113),(456,139100905906228),(457,1139534415548227636),(461,905311496300576914),(464,1135011021691519029),(465,16643596313),(471,15100780613),(474,1139547059999326328),(476,15101173961),(480,1612345298226176079),(490,136904768167988),(492,548888),(496,309515538592784015738666352672),(504,1396172513494884405),(511,1333122118241878024),(520,262474421489161483201370275844),(524,100615985504308),(525,101167016550452),(526,1884387),(528,138546787024920),(533,139103656943718),(534,112163609419908),(539,1117016415599321208),(540,12027664488512367419398),(546,139103254290528),(557,12986944728738600034321),(563,2821383208459921340043965777265016786945097760),(564,15053020595190753755202),(567,1603350193733673013),(568,16979533924),(571,1878069770868719652),(581,828760198239928372),(587,35062833729470459655233572),(595,139103321907359),(601,905311496300576901),(603,138555176222816),(611,14765047940),(621,869296436532379672),(624,864776898751143964),(630,14765596806),(654,1878069770868719669),(655,129661795582611912733114394),(657,1135030265091489948),(658,11363716799950899028004),(660,1040432681274720431),(661,176480005693500),(665,14020088505353087230043),(674,16980386011),(677,14832746653),(681,1657393389731881025),(683,1121498024322269208),(694,12886081585),(706,14020088513050138124341),(721,1153045213423935648),(722,139104931913789),(728,47152719137428306854846496),(730,1612349146650951735),(733,1126030763625996447),(734,3449129),(735,1139534964633034804),(744,109957874458711),(747,139103321989305),(749,206716307021879),(752,1441205211435089937),(761,136904298405940),(763,4464643554367831678984),(772,131407076245678),(779,1711436585126035507),(790,1135017065582633047),(817,454899300049330201),(822,139101106806848),(829,3726679187791003688989),(830,53332085735449),(837,109961364119639),(867,1823994134176776196),(874,11437373174605322534943),(875,21761550277852453192908804),(877,3350793),(886,3547417),(889,1040455772629557383),(892,16979828883),(897,1121496924475875481),(899,3547433),(904,1819512527466643500),(905,1842030525603495980),(907,14942340130748496445506),(909,137454121574547),(913,3547445),(917,1441220604597608465),(918,3547447),(919,3252549),(920,69822882498108619330920513),(929,3547457),(933,3318087),(935,3318097),(938,68725248630837),(940,16980582584),(945,1843419),(946,824242854582845526),(950,1135030266031128732),(951,16980476129),(960,3514721),(964,3416421),(970,35667370448773167937093670),(978,3481969),(982,1387177408264028205),(983,68726255165469),(988,762648444787428043440544735285),(991,3726535069854014521382),(994,36574359997397222918848544),(999,26296534901074886576562205),(1008,1878056574514593845),(1024,1603338098971279413),(1068,15385147566807593812028),(1071,1134992872366907445),(1072,4612208486566060204064),(1079,202317388062737),(1080,1387164214594281522),(1086,162730137034769),(1088,1139547610359275720),(1105,1010196854899879905402200621122),(1116,14020088509751603200059),(1119,1396163716931960851),(1133,9150409303414520447096),(1135,900825485100638272),(1137,68726255222837),(1138,3456759802610970310560007358970267057571020804),(1139,12214804599),(1151,11363649248705133125652),(1172,1116961435118215221),(1173,14905446623357811671084),(1181,702640713217089569),(1182,123157517115446),(1188,905310946544763025),(1190,33551491928950896100589612),(1192,3383639),(1194,3383607),(1195,3416445),(1197,140753462083795),(1199,2056412),(1204,14094508165),(1205,16845971589),(1207,11363757328498918924313),(1216,141303955292224),(1217,869283245211238424),(1227,141295566651456),(1230,2892097),(1231,68010268698597895616839708),(1232,123708548292741),(1236,136904298733751),(1242,262470492037476332793191841836),(1245,1126026915335233695),(1246,11806208974138932191257),(1251,16980263069),(1254,62569327638966539927036037),(1255,3416373),(1257,13758963869),(1258,14020088509751603241019),(1259,287221736372624968617094840352),(1262,725163659088871452),(1267,1013396238090027144),(1269,3383655),(1270,563006585048588341),(1271,71939277553794800009076881),(1272,16980385980),(1273,1153045213624918169),(1281,136352864329753),(1282,175926223011872),(1283,17181941980),(1291,4612172457769041362976),(1292,1121498015665127448),(1295,16644489335),(1297,100063947628598),(1298,83566440783896),(1301,8389501014),(1308,109959552278600),(1317,262463237744594294381683556356),(1318,1333121019401379878),(1322,3481897),(1334,162730271252497),(1338,1711436586065633372),(1340,13422764129),(1345,19647332212727234408218646),(1356,86871620378757),(1358,139104932970718),(1359,103915728519312),(1371,8117414157133615865989),(1373,905324690909896837),(1380,1396180210076278806),(1383,1333121019401314312),(1392,1135012671898640540),(1400,3991994021428528500292411056726106324471005188),(1404,13208413748962578186278),(1406,83572547788824),(1408,1153045214564819104),(1420,1121496923267915929),(1421,9297978754048064987190),(1422,9298059818841827450941),(1424,702645110525304853),(1430,16912425077),(1434,16711688345),(1438,139104932864184),(1441,15385147566807594008612),(1442,3726679187790869446685),(1447,24696938561),(1449,1878060425019826196),(1451,1878069772278341692),(1455,4464643554368637141000),(1457,1396163717401862163),(1459,1441187618913247249),(1461,13208400238163696074807),(1466,1396163716932059143),(1467,16711950520),(1470,1657393389731881008),(1472,30830486416546749686530052),(1473,1603350193733673028),(1478,12819292332),(1479,35062833729470457977372708),(1480,14020088509750529450013),(1484,13134604257418381795333),(1485,2804229396311583113222),(1500,108312969494662),(1504,1333121018260299781),(1511,13134604253569890156549),(1516,1612349146651205687),(1517,37782916774043986040168465),(1521,1612345298226110519),(1531,1657393389127729200),(1536,16711688376),(1537,1612345298024710199),(1538,1459208065542299657),(1540,9187491968584946090036),(1542,11437512807084491972630),(1547,31132238211059700178616342),(1550,1333122118241878052),(1552,13208400242012120834086),(1559,828750302635237509),(1561,1657384043010195473),(1565,653661659850430338636724617220),(1566,101165808427143),(1573,16980123805),(1578,13134604257418516668452),(1579,68726255263797),(1582,486445391383289909),(1583,2072801),(1585,14765596805),(1598,864792845495762997),(1602,1441220604597878837),(1607,15906414764),(1609,1787970838340345860),(1610,11806353092075787255839),(1614,175926223028284),(1619,900825484429361177),(1625,15101214877),(1630,37782953658532082238308398),(1631,1126036812013772990),(1636,229256563826741),(1637,869295344135118998),(1640,206716307161189),(1645,14610298723676822274079),(1649,1441220604597878829),(1652,725163654659670032),(1660,76167972019532010070442038),(1661,1044949476248707141),(1664,76169115758204124943908988),(1667,202317387923521),(1676,9335169481973605072968),(1680,1603350193599184932),(1687,1013398437112872990),(1688,1711436584051908637),(1693,1117015316825890936),(1701,202317387915312),(1702,137452846440607),(1709,126456051982423),(1725,140754199961753),(1726,62569327476838052316414088),(1731,1153060609606779089),(1735,206716575621238),(1745,900819986871140377),(1747,1013431975908999325),(1759,123160269267102),(1764,1878121997671039029),(1766,1387164214594297909),(1773,711652309847171095),(1775,5756068777312087449624),(1776,13208332683068834390071),(1785,292184982837694851586690695190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6b435485450141 0xac3f781e700c3 0x240441a80b310aa 0x246c09880c111a2) (w 0x182015c0a30036 0x304468802b03ba 0x28c00d891b0262 0x6fc197824a8057)) (q (w 0x6c48d81311272 0x1be446d839a80c3 0xac49c8061051a 0x6b446840618262) (w 0x11240e884371a32 0x6c48d81310056 0x23440f4808a812b 0x4c448788bb0f9e))) (q (q (w 0x25e015801b1236 0x6b404ccc5f1235 0xe8454f40a18036 0x1ac418f8409080a) (w 0x28446881e9077e 0x25442a80970132 0x246c09887ef056a 0x234204ac8350036)) (q (w 0x24e405b80979252 0x4c404a81e71a32 0xac224801b1236 0x25c0ee808a812b) (w 0xac04a81dd00c2 0x6e00d891b0262 0x1a2c47a8515100d 0x1860d5801a8057)))) (q (q (q (w 0x25628380250055 0xb640a9819f0b75 0xf44080863305ae 0x255411440978e06) (w 0x7cc39c80db01c2 0x21841118a0504a2 0xac59a88c3037a 0x193c47e88d5058e)) (q (w 0x23d400d801111f6 0x209c29e83710c8a 0x26604a80611206 0x15842b38097108d) (w 0xb8a04bc3230022 0x1a0c2c486670822 0x1d044f589570f02 0x3842f587390e76))) (q (q (w 0x94414d8a0501b6 0x2cd446181bd012e 0x14f404c88af0056 0x209c327864506e2) (w 0x23f447d88f51206 0x18400d8011012a 0x28ac0f040618026 0x9440388b1058e)) (q (w 0x25600d817d1222 0x6c0be80911221 0x25c0fd88c4812f 0x6dc1b8853d012a) (w 0x2c840be88071222 0x233204ac01b004a 0x234a04bc80f166a 0x22a204cc815166a))))) (q (q (q (q (w 0x2322050c7fd166a 0x90a051c80b166a 0x2dd43c78a550042 0xa040a7871f117e) (w 0x191c2cf87b9041a 0x26433582230146 0x112405a8981012e 0x22fc0614021858e)) (q (w 0x88c15083f10456 0xb1c0088b4f123e 0x1cfc4aa85bd0f4a 0x19ec50287390e7a) (w 0x6c01083630036 0x22d404388a8812f 0x142c04b87fd166a 0x25e05c84490036))) (q (q (w 0x6dc0de80210141 0x18400d80b9012e 0x93c6004021812a 0x1d6404c409791a6) (w 0x35ec40540a18aae 0x28404389270d4e 0x21e224801b0a16 0xd43ff82410fb9)) (q (w 0x1840438020806b 0x238c0514021812a 0xdc400d850b010f 0x10446018a228143) (w 0x17ac2e98011123e 0x255c34186230cce 0x38439c873b13d6 0x16c462b8a0501b6)))) (q (q (q (w 0x2841b886450122 0x6c04a80210a7a 0x6f4043801a815f 0x841b880af036e) (w 0x188c3338af0810f 0x27ac4ab86831722 0x247c39c873b0c9e 0x36c07085d30bd6)) (q (w 0x16c462b8a0510c2 0xdc432280110122 0x142c05083d90a7a 0x8601080950036) (w 0xae430481f1197d 0x1fd4204857b0576 0x1abc1df80931bbe 0x6a42ab8035166a))) (q (q (w 0x6840db81bd0376 0x6c00880870042 0x16943df402180c2 0x20dc416822318ba) (w 0x2cd44108011105e 0x1384163801b0fe6 0xd600d87f3166a 0x13841918759106d)) (q (w 0x1fcc59a8035103e 0x84414801b0a16 0x75c20440218026 0x9141d28115053e) (w 0x18c11183f1181a 0x1c6438f895514aa 0x242406e8045028a 0x5f448883710022)))))) (q (q (q (q (q (w 0xd600d86b901be 0x231401a89a91161 0x31f201ac01b11ea 0x12dc59e81130bae) (w 0x18600d80210afe 0x2554606850f11f5 0x368c07781450e32 0x4401a8d5b01ba)) (q (w 0x8403083710036 0x329c35c81c880c3 0x84030801b006a 0x1861a1801a806b) (w 0x28a012c025100d 0x21e05a806393da 0x6c59a87fd0036 0x246010803500c2))) (q (q (w 0x22a400d8035010d 0x24601080610122 0x24400d855716ed 0x281201ac021006a) (w 0x23d425b864502fe 0x2364485817d1212 0xd8c2bf801b0022 0x5c2048c1b501ba)) (q (w 0x3082048c0910cc6 0x82049c267129a 0x1cea048c0350122 0x1cac4ad869d0246) (w 0x68c04787eb095e 0x1342bb89f31602 0x9ec42781d10d5a 0xd8c008880d116e)))) (q (q (q (w 0x32f41d381f2809b 0x1a0c2c2853702a2 0x16d431185fb0bfa 0x19c3cc87cd1806) (w 0x1eb417280db01c2 0xd8c1638223022e 0x13421888b50c8a 0xacc1748c5707b2)) (q (w 0x6c03080111ab6 0x24401280350042 0x1340ca8060809b 0x13601a83630042) (w 0x15fc0088881096d 0x67404d40678036 0x19c62b801b05ee 0x24401a8021009a))) (q (q (w 0x1360308020806b 0x242445889ed120d 0x247a030c01b0022 0x7e2033c0110f5e) (w 0xb1c111814501de 0x834054846e8123 0x3740338091116a 0x19e0088d5b06e2)) (q (w 0x18e05a80630ff9 0x2cd446481e51151 0x18403380b500c6 0x1ebc46440618036) (w 0x84030801b1352 0x31f45bb4061809a 0x16a031c3d70226 0x202c08586ad1a5e))))) (q (q (q (q (w 0x315c031891f116a 0xd4010801b0022 0x247a031c061009a 0x24a033cc570022) (w 0x14fc4b7811101f2 0x9444f589cf0a6e 0x37402e87390e76 0x2484470880b140a)) (q (w 0x1ab402d8d7b0342 0xd43aa80670c9e 0x841b886450036 0x18462b82b300c6) (w 0x1cbc6024035809a 0xc04075881e80b7 0x207c4f6882c80bb 0x20dc008882f1352))) (q (q (w 0x17600d8b3500ba 0xd402e84e10099 0x5f448840218042 0x44625892e806b) (w 0x262026c01b0042 0x312c010405d9896 0x3bc6f9892680c3 0x18404b82c70446)) (q (w 0x6c01a804d0c9e 0x13600d802100ba 0x234c2ae8981140d 0x136010801b009a) (w 0x17600d850b0069 0x8402e812f0035 0x1860e28b1880bb 0x18e00d811f0041)))) (q (q (q (w 0xde27b8c63006d 0x91c400805b19b5 0x1d0c38387890bc2 0x159c2c487850efa) (w 0xdc298806110ae 0x134424b85e70bd2 0xd402987f10386 0x4449789350566)) (q (w 0x83432389030036 0x21c4108803c80b7 0x22f416381170456 0x141c493820d00b6) (w 0x18c4978935102a 0x84008805d0026 0xd0c026801b006a 0x142c1a380358036))) (q (q (w 0xf600d8035027e 0x237a026c02b0025 0x4c012804d166a 0x2392026c01b007a) (w 0x29c3e6872d16ea 0xeac29c825a80b7 0x1760f98083074e 0x82c02e858700b5)) (q (w 0x45c0c280bb0a4a 0xd9432282c70446 0x174202dc64f0566 0xd4012804d18ae) (w 0x1ff2026c03d0026 0x30ca02ec7ff03f6 0x15b42988b430f42 0xdc2f2820d0fba))))))) (q (q (q (q (q (q (w 0x2cd445488c900a6 0x8400d808700ba 0x13401e8013006a 0xf401a809b00bb) (w 0x22d4030884c80c7 0x315c00d802100c6 0x4c2b3803500ba 0x285a031c03d004a)) (q (w 0x16042c1805b0ba6 0x4c1ec856500c6 0x315c48f8365004a 0x4401e803500ba) (w 0x126c02d40638036 0x274c15f8921011e 0x247c00983d90042 0x13401a805d18ae))) (q (q (w 0xf4012801b0022 0x2d9c4ce858880b7 0x14c4426800d09a2 0x14c01b80610fd2) (w 0x18c02d88b50136 0x13402e836518ae 0x4c01a80210036 0x26a43fe400d807a)) (q (w 0x1ab4084403d966a 0x14e006801b009b 0x3402981130085 0x22a401b87fe80b7) (w 0x2d405189ed007a 0x342a8801b006a 0xde02d80530042 0x238c40581dd0065)))) (q (q (q (w 0x14c02d803706ca 0x84006801b006a 0x6e2858012801b 0x20a2010c42b125d) (w 0x12019c837004e 0xb244624035804e 0x146400640379222 0xf42868806807b)) (q (w 0xbc45e403d801a 0x14e33688d2805f 0x6ba02dc0371209 0x89412c405d89a2) (w 0x145c62f801280c3 0x37344934063801a 0x18c288891080cf 0x9c02d4063801a))) (q (q (w 0x21e01388f48107 0x24609d85a301d9 0x242049c5391145 0x2414358809183ae) (w 0x2314424809591ea 0x2134030882c812f 0x26e3d789068133 0x231404581e31052)) (q (w 0xf447a80630eaa 0x28623f8c9280c7 0x144400680630325 0x1744da4063801a) (w 0x18c403405d929a 0x2d4c5cc80a08147 0x348406c82cb03a6 0x203c01e88e30bca))))) (q (q (q (q (w 0x1ef4383806301a2 0x1eec3d287b50f12 0x1904051864b0cae 0x18c512880b001a) (w 0x18e284800c807b 0x286482812b1221 0x215a051c0d5120d 0x29e0068849004e)) (q (w 0x32054c2b31929 0x92c222405380a6 0xd5c48880330152 0x1d0c01e83ad0daa) (w 0x190432b87bd0e5a 0x3732054c2c7001a 0x2444483822f0656 0x2aec68040af807a))) (q (q (w 0x9c033885f038a 0x1c8c006803d015e 0x29c53c80678f7a 0xbc19780530152) (w 0x190432a8a1f0cae 0x18b448840af801a 0x34320865700ce 0x21a058c0a9014e)) (q (w 0x2bc05880270142 0x14c05480a700ce 0x195450f8657065e 0x14e006802f0c82) (w 0x3401a80631221 0x18b201ac05307ae 0x3401e81e90116 0xd4009805b0106)))) (q (q (q (w 0xd6006805307ae 0x23141b28dcd120d 0x195c28487bd0e46 0x195450f80350c82) (w 0x342bf893d001a 0x2314081890680a7 0xb9c4164067801a 0x30f40968261005a)) (q (w 0x406380db13ba 0x40c1d583a70a4a 0x63436a83650176 0x195c3de87230e5a) (w 0xf4009800d0c82 0xcbc0338197058e 0x195c3da8957002e 0xd43208655143e))) (q (q (w 0x22d2000c053001a 0x287c00088a90206 0x601a800d0caa 0x18c00bc0a30019) (w 0x7a404588f8805b 0x332400b850d007a 0x4c32086570f6a 0x195450f8001005a)) (q (w 0x2002000c035001a 0x50c01087b50f12 0x43420f84710de6 0x274c27684fd0c6a) (w 0x15740068a79138e 0x244400980010066 0x2d142384017801a 0x1400b82570c42)))))) (q (q (q (q (q (w 0x16488800d0026 0x11c18b83cf043d 0x18e43b2826113ce 0x5ec4e382bf0012) (w 0xf400081dd05ce 0x2600289110a9e 0x18844eb820d08e1 0x129c0538157034e)) (q (w 0xacc004882906c6 0x343208005006e 0x35f2002c9110002 0x2734069400982c2) (w 0x8dc66540178852 0x12016c1db063e 0xb453c40358eaa 0x40068035118a))) (q (q (w 0xb601e80131052 0xd9400686410335 0x14173841f120e 0x15fc08d88c51052) (w 0x26c01e8001005a 0x5c67c4005800a 0xbdc039812501fa 0x1424009401783b2)) (q (w 0xd60068005005b 0x83400c80c90bed 0xf432089271342 0x14013864b0002) (w 0x9c316800d0066 0x10b201bc00d000a 0x37241a9836d156e 0xdc3f88017124e)))) (q (q (q (w 0xd40ee82e70aa2 0x1ed4000803d0066 0x9c320864b0cae 0x23e200bc00d000a) (w 0xd945b380990a1a 0x195c3de87430206 0x3432080050c96 0x279a01bc035002e)) (q (w 0xf44d080730032 0x14286800c8033 0x1fa400c88f9008f 0xd40818001006e) (w 0x5c00680050c96 0x5e1eb801709c2 0x234c32580d51191 0xd4000803d019e))) (q (q (w 0x340028027002e 0x5c0cc8032802f 0x1432586570f6a 0x2e6a00bc00d0c82) (w 0x2945af803901b6 0xacc52688ff0fc2 0x1ef4391870706c6 0x1eec3d287b50f12)) (q (w 0x1904002864b0cae 0x21200cc20d001a 0x240c00c88d303d2 0x9c000803d124e) (w 0xd400b800d000a 0x5bc39888f88033 0x55c0d0884d0aee 0x32141598a05074a))))) (q (q (q (q (w 0xd428e87430002 0x641b887bd007a 0x192c32b87b5002e 0xde0068641000a) (w 0x147401b80c11191 0x1ed4000801906e2 0x1904002864b0cae 0xf401a8017001a)) (q (w 0x160718001808e 0xeb467181191939 0x1ef43a182f70172 0x5e4aa81ca801b) (w 0x1cac01180f70dad 0x18422f87f3085e 0xffc3fa8057003e 0x203c159800d0456))) (q (q (w 0x1c1c3a188050c7a 0x363c3de872d117e 0x6640382230c9a 0xbe417e821d1255) (w 0xec41d987128047 0x2e423487170046 0x184482403585ee 0x8a01bc8491052)) (q (w 0x1fc403402384be 0x30bc13040398002 0x98201ec1d9187a 0xbc2023c06900de) (w 0x418c40538002 0x19e00082f280c7 0xb52034c00105e9 0x4168406f8002)))) (q (q (q (w 0x20e000839080ff 0x2862042c0010725 0x40fa409b8002 0x28e00083d48143) (w 0x1062052c0010699 0x420d40a78002 0x2be00081fc8153 0x19f2058c00103fd)) (q (w 0x410a40b38002 0x2de000810e816b 0x122a05dc00105dd 0x426d40bd8002) (w 0x30e000823a8183 0x16fa062c00102b9 0x414740c78002 0x32e00082dc8193))) (q (q (w 0x2aa066c0011811 0x41a740ab8002 0x34e000815e819f 0xc9a06ac0010841) (w 0x418d40d98002 0x376000831c81b7 0xca206fc0010be5 0x401840e18002)) (q (w 0x1ee000807a8063 0x52071c0010531 0x400140158002 0x13e000804e8007) (w 0x472005c0010015 0x405640eb8002 0x3b60008136815b 0x41a077c0010281)))))))) (q (q (q (q (q (q (q (w 0x404440f38002 0x3de00081868113 0x5aa07cc00102c5 0x40ad40fd8002) (w 0x600081828203 0x5e1118651002d 0x2402081c2c500cd 0x1c42066c805019a)) (q (w 0x8e2082c2ab0546 0x7140c8410795c2 0x2aec0b3807a8213 0x42e054821680f7) (w 0x318c27b8639019e 0x3460688812819f 0x249a017c02f1175 0x2082087c92508e2))) (q (q (w 0x2332088c7f30006 0x85a08ac80f0006 0x5cc080806704e6 0x14e08580528203) (w 0x42e46880031025 0x2dc18781070175 0x2de06e807f0022 0x32ca05dc12b11e9)) (q (w 0x15440f181010c72 0x109408640e381c6 0x4061da84f709fa 0x26f41a989f10325) (w 0x144448888b11092 0x20623d8080820f 0x4362f883690609 0xcc427e8d4d0a95)))) (q (q (q (w 0xd4c1028068822f 0x17943c4824d18aa 0x29d428f87ca80d3 0x13ac33381350ad2) (w 0x4761af88b88237 0x1f5208dc5370235 0x1ac0398261000a 0x53467484b3024a)) (q (w 0x16602c86c680d7 0x21540e2800500e1 0x8f2002c0e501ea 0x752011c3a50046) (w 0x1a0c33389b50aca 0x255c3c085ef1722 0xac439d874117b6 0x9541b586430e56))) (q (q (w 0x305a038c53d037a 0x14a08fc3ad01ea 0x3ce05680f300f6 0xee402a813d1b4d) (w 0x2a62091c1dd0ec6 0x14c0658429022e 0x63a05ac07f016a 0x2a6402940cb83da)) (q (w 0xbea092c0a5022f 0x26ec05041278452 0x15dc2a881f712be 0x1b6c61d81328143) (w 0xec21c87530e96 0xffc5b58be3003e 0x242c1118c1d04c6 0x1c1c39687430c7e))))) (q (q (q (q (w 0x176c3d989eb0f7a 0x56401f403b920e 0x21bc0a385e30bf2 0x52c119403f8cd6) (w 0xfc3f2833f039a 0x1f141f18353074a 0x3541178033037a 0x241c31f88070566)) (q (w 0x1f9419f808e807f 0x39c437822513a6 0x242401f824d0bca 0x1e9464a88490076) (w 0x1ef43da87bb0e86 0x23d445889070bb6 0xee47382b307ae 0x1da01fc00701fd))) (q (q (w 0x3fc2bd896b0112 0xea035c06b0a96 0x198201dc0130a12 0x201448080e100ca) (w 0x2260d9811e80cb 0x8ac122801f00b1 0x1cb438382a5117e 0x16611182b30e86)) (q (w 0x116c60b83a7040d 0x21bc27f85030bd2 0x1e643d58b6b044e 0x167c15980590f0a) (w 0xfc4a440ff837a 0x3fc3f7403f80e6 0x21541178835007e 0xacc49685cb0112)))) (q (q (q (w 0x126c4928931008a 0x107c5e740738202 0x18d428284f91702 0x2d8c2e386290c56) (w 0x86c1108ac90daa 0x2a0c4aa89510f12 0x32541d687390e76 0x16b40d980f50ace)) (q (w 0x158c38b802281ff 0x1a4c298845b0a02 0x1e0443785e30bce 0x1cfc3a089550f4a) (w 0x2bc1d285e10e72 0x35343f786a5106a 0x215419f857b045e 0x1cc21e860101fe))) (q (q (w 0xacc33581010936 0x8e4928931008a 0x1cb403382c505fd 0x20d43d58353000a) (w 0x70c038886f04ba 0x81401f87ef09a2 0x1e545c788550bfa 0x172c2cf82230112)) (q (w 0x24c402282b3125a 0x1649285e50c86 0x8742a98d4b00d9 0x1cfc0868a830f4a) (w 0x3d464a83ad0082 0x19e2f282b30366 0x1ac34e84d10581 0x34ec11986010a62)))))) (q (q (q (q (q (w 0xafc4e981c5011e 0x190c1eb86bb0566 0x1ae42a89250bca 0x20d429e81bd0535) (w 0x142d6806700d6 0x249401180d50bca 0x1602280250026 0x82410788bf024d)) (q (w 0x1a45c782c50e4e 0x213432185e50156 0xacc111808910a2 0x213c033891e8047) (w 0x10402e40238046 0x116c28085630aca 0x17ac2f687850f56 0x20b43f4829b00b2))) (q (q (w 0x1f4a020c93b1242 0x1a414d87a110de 0x24ec02086430bca 0x20bc2f28bda8083) (w 0x424020891f0fd6 0x354298802301f6 0x36407086a7019e 0x9415980050022)) (q (w 0x8a2002c0450026 0x24c1f188bf0c2e 0x5e43a1872d12ae 0x21bc12e87ab0f42) (w 0x8e11182b309a2 0x10fc023800909d9 0x71c4f78031002a 0xafc4e9808f0af6)))) (q (q (q (w 0x1f4400780228013 0x2e3c1078209101e 0x202c15986430bca 0x1fcc29e829a801f) (w 0x17f400780090096 0x17943ca85f90bf6 0x1fd4405859f0446 0x482004c2b30112)) (q (w 0x1a7c2bd823d0106 0x3e353866b153a 0x12c00785f908cd 0x1fd400480d5018a) (w 0x203411180890b3e 0x1440588130022 0x4c01282b3008a 0x68458d8a16800b))) (q (q (w 0x9843ed8c3d007a 0x1bc3d0896910de 0x179405580690c72 0x22dc06a85310c86) (w 0x26c0088759019e 0x1445a87fd1176 0xec03280130172 0x2600d80b2800b)) (q (w 0x36c05e80070401 0x1c6c403800f8492 0x19ac0138087018e 0x19542e5841d00fe) (w 0x14cc0148080802b 0x17945c18c5517ee 0x2d3c40588070782 0x255c4f587a5015a))))) (q (q (q (q (w 0x1ecc3dd83530f12 0x2cb46c787c50f6a 0x16b4324801501aa 0x2ba00ac00b0566) (w 0x201c06d80ad0a52 0x1fc06a8021004e 0x36c03c852a8043 0x201c483802381da)) (q (w 0xa24036402980fe 0x142401440319a96 0x1400980150042 0x172c38d800e802b) (w 0x30c33580c71026 0x3ca007c41d00fe 0xf82010c07f01b6 0x1fcc1d2853d06d6))) (q (q (w 0x204c06e80b5016e 0x354010880b1012 0x2c15983d7001e 0x148c6df8076801f) (w 0x1ec4b58b8d015e 0x14c05485291772 0x29c07780ad009e 0x4440980d301b6)) (q (w 0x1fc00a8065001e 0xc22002c3d7000a 0x19ac0428d87191e 0x1aa42a7876f0426) (w 0x48c073824c801f 0x200ac807120e 0x5c29880991a62 0x2fc21784c715f2)))) (q (q (q (w 0x15c00f800708c6 0x88c1ff822b001a 0x19542d685cb0566 0x1ed44ab87bd0e0e) (w 0x1e945a787b313d6 0xee43248d8f0f76 0x932000c76300aa 0x48c00088b51636)) (q (w 0x16b42e5800f165a 0x19246c787b50caa 0x107c26080188003 0x1ff42f28b831a0e) (w 0x1e9400a80011016 0x363c3da87bb0f12 0x19241eb800f01aa 0x632a85ad0b96))) (q (q (w 0x2c74003c3af00a1 0x3543da824d1472 0x1447c808719a2 0x179400340178c92) (w 0x8417b880b01f2 0x3c00080d5165a 0xf5c2d685cb002e 0x1fa2000c0050caa)) (q (w 0x1804395884d13de 0x247c416800d087a 0x1e3de8743116a 0x267c10e85310311) (w 0xdac006809d00da 0x154c58d836906b2 0x15cc003824d0bca 0x48c02a808f0936))))))) (q (q (q (q (q (q (w 0x1ef439687630772 0x1eec3d287b512ae 0xf74104809c800f 0x1843f9836b08ee) (w 0x344ea8d4b0fea 0x202c3fe85e50aa6 0x543d28b4f000e 0x1ed43dd874312ae)) (q (w 0xf5c4738d8f0f7a 0x317c59680d50566 0x17940188552800f 0x1e9405681771016) (w 0x5d41a983590e86 0x363c3e287bd0f76 0x1c00580290c96 0xacc62f80d5165a))) (q (q (w 0x211a003c001000a 0x22bc08c89dd0142 0x3b41b4836b163a 0x1ef43da8743049a) (w 0x18fc32580d51b1e 0x201447a808711f6 0x400388f911fa 0x6002857f07b2)) (q (w 0x1fba003cc5f01a9 0x215439d803f0e56 0x22ec1b580f1049a 0x8449288350b96) (w 0x16b433b80df0246 0x33401280070086 0x2152006c0050002 0x1cac0d387ef067e)))) (q (q (q (w 0xdac126873b140a 0x249441a892d011e 0x1d8c06f83b90246 0x204c008880c802b) (w 0x334003800d002a 0x24000c0050002 0x27c448840058026 0x1f141a98511000f)) (q (w 0x41c0308033036a 0x18fc66887bd0e86 0xacc0218a1f021e 0x2ea004c3430226) (w 0x240c4578901004e 0x862004c009009a 0x20c05785cb0c06 0x244400386a9001e))) (q (q (w 0x1400080090a22 0x400281130086 0x7406e8b3c800f 0x240c0438900801b) (w 0x4004800d000e 0x1d401b4007800a 0x14442bf82b31162 0x363c3de874304ca)) (q (w 0x40898a1f0086 0x122004c005000e 0x1400080090226 0x1bcc02889088013) (w 0x13b431a808f083e 0x32cc15f89d309fa 0x2d5a006c9070aa2 0x9943e2873b0c3a))))) (q (q (q (q (w 0x1794006882901ce 0xf5c48789070c7a 0x10a005c00b0566 0x4089800b0a22) (w 0x3240048007000a 0x23d2003c0050012 0x1c02689010a22 0x243a000c001000a)) (q (w 0x1124009850714f2 0x2cc48240058002 0x1c2878000800f 0x28c01588088013) (w 0x112400280110b9a 0xba002c0090002 0x7da004c0d50256 0xc1c1a980e70aa2))) (q (q (w 0x1ef43da8743049a 0x201c45888e70cae 0x243c32182b307ae 0x140048449120e) (w 0x1434492400b8002 0x2b3a006c00b0002 0x352c1d3809d089e 0xf746f085530c2a)) (q (w 0x1cec37f87930f42 0x107c1a98859001f 0x154417381dd03ee 0x4e2f284490566) (w 0x20d41b5824d001d 0x22ec2f282b30026 0x2c006850d1026 0xe8c00280010012)))) (q (q (q (w 0x34440340098002 0x1aa44f880b101b6 0x81404f400b81aa 0x179440380d301da) (w 0x14004800b120e 0x8c492400d921e 0x2c006850d1026 0x2403f80050002)) (q (w 0x243c00085190013 0x2600080090a1e 0x1400084490099 0xc40240018012) (w 0xb401c40059186 0x1ffa004c0010216 0x33ea005c0e30246 0x16b40288b6b0b96))) (q (q (w 0x18fc32b87b313d6 0x1d3c0c0860e801b 0xa8c15a810500da 0x814081400f8bca) (w 0x874144823f05f6 0x340078b7d00da 0x1541a983730936 0xc3b1824d0196)) (q (w 0x1c1c396857f022a 0x1eec3d287890f7a 0x140058111023a 0x2432b87b512ae) (w 0x3dc2f2863f0c96 0x42c01c802701aa 0xdcc03e40038002 0x185426480350412)))))) (q (q (q (q (w 0x46c57e87d11a96 0x2444c181eb1bb6 0xc3ff808b0d62 0x454002800b0222) (w 0x15fc01380d50bca 0x1e943de872d0f6a 0x192c00486570f76 0x3dc085863f0072)) (q (w 0x42c01c850d0002 0xd4c12640038002 0x75c08b400b815a 0x1ffc04580c1014a) (w 0x3f403f80f70016 0x1434002400b8002 0x195c3da80030016 0x192c01380d50012))) (q (q (w 0x3dc085863f0072 0x6c00340038002 0x144402d40058006 0x142bf80030002) (w 0x82406b8a4a800f 0x21f402f8a6d1782 0x3a40f587e5056a 0xc47a80970116)) (q (w 0x20a448589070afe 0x1400088c501c6 0x1c1c4ab811d0a32 0x363c3de87b50dda) (w 0x38c2f2864d1052 0x446289071162 0x18f405c80050006 0x1e0018511000e)))) (q (q (q (w 0x231404a80630249 0x1fc00181130002 0x1444002857f000e 0x1e00185190006) (w 0xc08980430009 0x1c4878a03000e 0x446240038006 0xc0a002c0030666)) (q (w 0x1db40728521011a 0x1f7422c803d0252 0x2f6443784f90bf2 0xb14319863900de) (w 0x2ac39387930f42 0x190c2f2853100d2 0x1d642e68997019e 0x195407080a301b2))) (q (q (w 0x14463864f1192 0xc00888cb0446 0x6c3ff40078002 0x1400088a9000e) (w 0x28c01085cc800b 0x1e00180c30022 0x14003838d0ffd 0x12402640018002)) (w 0x3ac001800101be 0x6 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h20 h28 h42 h44 h52 h56 h63 h64 h74 h106 h107 h108 h114 h122 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3926,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R u65 Z873 65) 85),Z1653,(R u127 Z2849 127)⟩,⟨⟨(R Z270 u5 5),Z4005,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1131 21),(R u37 Z1911 37),(R Z3180 u64 64)⟩,⟨⟨Z544,Z4111,Z544,Z544⟩,(R Z1366 u28 28),(R u44 Z2177 44),Z3510⟩,⟨Z756,Z1533,(R u44 Z2436 44),Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3946,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u20 Z944 20),Z1724,(R u57 Z2922 57)⟩,⟨⟨Z335,Z4044,Z335,Z335⟩,(R u20 Z1187 20),(R u37 Z1961 37),(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z599,(R Z4142 u114 114),Z599,Z599⟩,Z1427,(R u101 Z2304 101),Z3569⟩,⟨Z777,Z1551,(R Z2537 u114 114),Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3966,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u20 Z1012 20) u52 52),Z1801,(R u57 Z2950 57)⟩,⟨⟨Z403,Z4066,Z403,Z403⟩,(R (R Z1233 u84 84) u120 120),Z2011,Z3321⟩,⟨Z657,(R u85 Z1475 85),(R Z2351 u42 42),Z3618⟩,⟨Z796,Z1587,(R Z2642 u123 123),Z3868⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3987,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u21 Z1078 21),(R Z1868 u108 108),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z476,(R Z4087 u114 114),Z476,Z476⟩,(R Z1309 u28 28),Z2055,Z3395⟩,⟨Z706,Z1511,Z2382,Z3668⟩,⟨Z818,(R Z1630 u64 64),(R u101 (R u85 Z2746 85) 101),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z896 20),Z1657,(R Z2855 u120 120)⟩,⟨⟨Z290,Z4012,Z290,Z290⟩,(R u21 Z1144 21),(R u101 Z1933 101),(R Z3184 u64 64)⟩,⟨⟨(R Z560 u107 107),(R Z4126 u107 107),(R Z560 u107 107),(R Z560 u107 107)⟩,Z1372,(R u44 Z2229 44),Z3517⟩,⟨Z762,Z1539,(R Z2459 u64 64),Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3951 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,Z956,(R u106 Z1753 106),(R u57 Z2927 57)⟩,⟨⟨(R Z349 u69 69),Z4050,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u20 Z1193 20),(R u37 Z1974 37),(R u127 Z3293 127)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4148,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1436,(R u101 Z2317 101),Z3577⟩,⟨Z781,Z1556,(R Z2565 u52 52),Z3831⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3971 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1818,(R u57 Z3001 57)⟩,⟨⟨(R u1 Z408 1),(R Z4071 u114 114),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R u56 Z2027 56),Z3327⟩,⟨(R Z669 u69 69),(R u85 Z1487 85),(R u106 Z2361 106),Z3635⟩,⟨Z806,(R u127 Z1592 127),Z2681,Z3877⟩⟩,⟨⟨⟨Z174,Z3991,Z174,Z174⟩,Z1102,(R u37 (R Z1888 u5 5) 37),(R u57 Z3112 57)⟩,⟨⟨Z518,Z4092,Z518,Z518⟩,(R Z1314 u28 28),Z2064,Z3433⟩,⟨(R Z718 u74 74),Z1515,Z2395,Z3718⟩,⟨Z822,Z1634,(R u56 Z2766 56),(R Z3910 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3935,(R u65 Z26 65),(R u65 Z26 65)⟩,Z901,(R u37 (R u1 Z1672 1) 37),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R Z295 u69 69),Z4035,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1159 85),(R u101 Z1937 101),(R Z3207 u122 122)⟩,⟨⟨(R Z564 u107 107),(R Z4131 u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,(R Z1390 u123 123),(R u44 Z2233 44),Z3524⟩,⟨Z768,Z1543,Z2477,Z3784⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3955,(R u65 Z68 65),(R u65 Z68 65)⟩,Z981,Z1773,(R u121 Z2940 121)⟩,⟨⟨Z379,(R Z4055 u107 107),Z379,Z379⟩,(R u20 Z1199 20),(R u101 Z1988 101),(R u127 Z3300 127)⟩,⟨⟨Z619,Z4156,Z619,Z619⟩,(R Z1444 u84 84),Z2329,Z3598⟩,⟨Z786,Z1565,(R Z2616 u52 52),Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1064 85),(R Z1841 u52 52),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z449 65),Z4076,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1265 121),(R u56 Z2031 56),Z3337⟩,⟨Z684,Z1496,(R u106 Z2368 106),Z3649⟩,⟨Z810,(R u127 Z1598 127),Z2700,Z3895⟩⟩,⟨⟨⟨Z182,(R Z3997 u107 107),Z182,Z182⟩,(R u85 Z1107 85),(R u101 Z1895 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z528,Z4099,Z528,Z528⟩,(R (R Z1338 u74 74) u122 122),(R u121 (R u106 Z2100 106) 121),Z3460⟩,⟨(R Z722 u74 74),Z1519,Z2412,Z3725⟩,⟨Z829,Z1641,Z2771,Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3941,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z933 u84 84) u114 114),(R u101 (R u65 Z1698 65) 101),(R u57 Z2915 57)⟩,⟨⟨Z309,(R Z4040 u107 107),Z309,Z309⟩,(R u85 Z1170 85),Z1957,(R u127 Z3245 127)⟩,⟨⟨(R u44 Z583 44),Z4136,(R u44 Z583 44),(R u44 Z583 44)⟩,Z1421,(R u44 Z2243 44),Z3563⟩,⟨Z773,Z1547,(R Z2486 u108 108),Z3792⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3961,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z985 u84 84),Z1787,(R u121 Z2944 121)⟩,⟨⟨Z396,Z4060,Z396,Z396⟩,Z1216,(R u101 Z1998 101),Z3309⟩,⟨⟨Z647,Z4165,Z647,Z647⟩,(R u21 Z1449 21),Z2343,Z3614⟩,⟨Z791,Z1582,Z2630,Z3861⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3983,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u85 Z1069 85),Z1860,Z3096⟩,⟨⟨Z462,(R Z4083 u107 107),Z462,Z462⟩,(R u121 Z1277 121),Z2046,Z3352⟩,⟨Z697,Z1504,(R u106 Z2372 106),Z3660⟩,⟨Z814,Z1608,(R u37 (R u21 Z2720 21) 37),Z3901⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z4001 u114 114),(R Z193 u84 84),(R Z193 u84 84)⟩,(R u85 Z1112 85),Z1905,Z3167⟩,⟨⟨Z534,(R Z4106 u114 114),Z534,Z534⟩,(R Z1362 u28 28),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3500⟩,⟨Z747,Z1527,(R u127 Z2424 127),Z3756⟩,⟨(R u21 (R u1 Z847 1) 21),Z1647,Z2806,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3927,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 (R u65 Z875 65) 85),Z1654,(R u127 Z2850 127)⟩,⟨⟨Z284,Z4006,Z284,Z284⟩,(R u21 Z1133 21),(R u37 Z1912 37),(R Z3181 u64 64)⟩,⟨⟨Z546,Z4112,Z546,Z546⟩,Z1367,(R u44 Z2179 44),Z3512⟩,⟨Z757,Z1536,(R u44 Z2442 44),Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3947,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u20 Z945 20),(R Z1734 u42 42),(R u57 Z2923 57)⟩,⟨⟨Z343,Z4045,Z343,Z343⟩,(R u56 (R u20 Z1189 20) 56),(R u37 Z1969 37),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R Z612 u74 74),(R Z4143 u114 114),(R Z612 u74 74),(R Z612 u74 74)⟩,Z1430,(R u101 Z2307 101),Z3570⟩,⟨Z778,Z1552,Z2560,Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3967,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),Z1810,(R u57 Z2951 57)⟩,⟨⟨Z404,Z4067,Z404,Z404⟩,(R (R Z1234 u84 84) u120 120),(R u56 Z2019 56),Z3322⟩,⟨(R Z665 u69 69),(R u85 Z1478 85),(R u106 Z2356 106),Z3619⟩,⟨Z797,(R u127 Z1588 127),(R Z2644 u123 123),Z3874⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3988,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u21 Z1080 21),(R Z1869 u108 108),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R Z481 u42 42),(R Z4088 u114 114),(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1310 u28 28),(R Z2060 u120 120),Z3397⟩,⟨Z707,Z1512,Z2383,Z3670⟩,⟨Z819,(R (R Z1631 u28 28) u64 64),Z2753,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3932 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z897 20),Z1658,(R u56 Z2862 56)⟩,⟨⟨Z291,Z4013,Z291,Z291⟩,(R u85 Z1156 85),(R u101 Z1934 101),Z3200⟩,⟨⟨(R Z561 u107 107),(R Z4127 u107 107),(R Z561 u107 107),(R Z561 u107 107)⟩,Z1373,(R u44 Z2230 44),Z3519⟩,⟨Z763,Z1540,Z2463,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3952,(R u65 Z64 65),(R u65 Z64 65)⟩,Z962,(R u106 Z1756 106),(R u57 Z2928 57)⟩,⟨⟨(R Z352 u69 69),Z4051,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u56 (R u20 Z1195 20) 56),(R u101 Z1985 101),(R u127 Z3294 127)⟩,⟨⟨(R Z616 u108 108),Z4149,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1439,(R u101 Z2320 101),Z3578⟩,⟨Z782,Z1558,(R Z2567 u52 52),Z3832⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3972,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1060 85),(R u44 Z1820 44),(R u57 Z3002 57)⟩,⟨⟨(R u1 Z414 1),Z4072,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),(R u56 Z2028 56),Z3328⟩,⟨(R Z670 u69 69),(R u85 Z1488 85),(R u106 Z2362 106),Z3639⟩,⟨Z807,(R u127 Z1595 127),(R (R (R Z2695 u84 84) u114 114) u120 120),Z3878⟩⟩,⟨⟨⟨Z176,Z3992,Z176,Z176⟩,(R u85 Z1103 85),(R u101 Z1889 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z519,Z4094,Z519,Z519⟩,Z1325,(R u57 Z2076 57),Z3437⟩,⟨(R Z719 u74 74),Z1516,Z2400,Z3721⟩,⟨Z823,Z1637,(R u56 Z2767 56),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3937,(R u65 Z27 65),(R u65 Z27 65)⟩,Z908,(R u37 (R u1 Z1677 1) 37),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,(R u85 Z1166 85),(R u101 Z1938 101),(R Z3209 u122 122)⟩,⟨⟨Z565,(R Z4133 u114 114),Z565,Z565⟩,(R Z1391 u123 123),(R u44 Z2240 44),Z3525⟩,⟨Z769,Z1544,(R Z2482 u108 108),Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3956,(R u65 Z71 65),(R u65 Z71 65)⟩,Z982,Z1775,(R u121 Z2941 121)⟩,⟨⟨Z382,Z4056,Z382,Z382⟩,(R u56 (R u20 Z1200 20) 56),(R u101 Z1995 101),Z3302⟩,⟨⟨Z621,Z4157,Z621,Z621⟩,(R Z1445 u84 84),Z2332,Z3602⟩,⟨Z787,Z1570,(R Z2618 u52 52),Z3858⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1065 85),Z1847,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z450 65),Z4077,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),Z2033,Z3339⟩,⟨Z688,Z1500,Z2369,Z3651⟩,⟨Z811,(R u127 Z1599 127),(R u37 (R u21 Z2710 21) 37),Z3896⟩⟩,⟨⟨⟨Z185,(R Z3998 u107 107),Z185,Z185⟩,(R u85 Z1108 85),(R u101 Z1896 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z529,Z4100,Z529,Z529⟩,(R (R Z1339 u74 74) u122 122),(R u106 Z2148 106),Z3465⟩,⟨(R Z723 u74 74),Z1520,(R u127 Z2416 127),Z3732⟩,⟨Z830,Z1644,Z2799,Z3918⟩⟩⟩,⟨⟨⟨⟨Z35,Z3942,Z35,Z35⟩,Z936,(R u101 (R u65 Z1703 65) 101),(R u57 Z2918 57)⟩,⟨⟨Z331,Z4041,Z331,Z331⟩,(R u85 Z1171 85),Z1958,(R u127 Z3246 127)⟩,⟨⟨(R Z586 u28 28),Z4138,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1423,(R u44 (R Z2249 u42 42) 44),Z3564⟩,⟨Z774,Z1548,(R Z2487 u108 108),Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3962,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u20 Z990 20),Z1788,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z400,Z4062,Z400,Z400⟩,Z1222,(R u101 Z1999 101),(R Z3316 u120 120)⟩,⟨Z648,(R u21 Z1452 21),Z2344,Z3615⟩,⟨Z792,(R u127 Z1583 127),Z2636,Z3862⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3984,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 Z1073 85),Z1863,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z465,(R Z4084 u107 107),Z465,Z465⟩,Z1282,Z2048,Z3359⟩,⟨Z700,Z1506,(R u106 Z2373 106),Z3661⟩,⟨Z815,(R Z1627 u28 28),(R u101 (R u85 Z2736 85) 101),Z3902⟩⟩,⟨⟨⟨Z247,(R Z4002 u114 114),Z247,Z247⟩,Z1128,(R u37 Z1906 37),Z3168⟩,⟨⟨Z539,Z4107,Z539,Z539⟩,(R Z1363 u28 28),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3501⟩,⟨Z749,Z1529,(R u127 Z2428 127),Z3757⟩,⟨(R u21 (R u1 Z849 1) 21),Z1648,(R u56 Z2812 56),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3928,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z883,Z1655,Z2851⟩,⟨⟨Z287,Z4008,Z287,Z287⟩,(R u21 Z1140 21),(R u37 Z1915 37),(R Z3182 u64 64)⟩,⟨⟨Z550,(R Z4124 u107 107),Z550,Z550⟩,Z1368,Z2196,Z3514⟩,⟨Z758,Z1537,(R u44 Z2446 44),Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u20 Z946 20),(R u106 Z1749 106),(R u57 Z2925 57)⟩,⟨⟨Z344,Z4047,Z344,Z344⟩,(R u56 Z1191 56),(R u37 Z1970 37),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4145 u114 114),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1432,(R u101 Z2310 101),Z3572⟩,⟨Z779,Z1553,(R Z2562 u52 52),Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3968,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R Z1813 u107 107),(R u57 Z2953 57)⟩,⟨⟨Z405,(R Z4069 u107 107),Z405,Z405⟩,Z1235,Z2020,Z3323⟩,⟨(R Z666 u69 69),(R u85 Z1481 85),Z2358,Z3620⟩,⟨Z804,(R u127 Z1589 127),(R Z2645 u123 123),Z3875⟩⟩,⟨⟨⟨Z163,Z3989,Z163,Z163⟩,(R u21 Z1081 21),(R Z1870 u108 108),Z3105⟩,⟨⟨Z512,Z4089,Z512,Z512⟩,(R Z1311 u28 28),(R Z2062 u120 120),Z3412⟩,⟨Z712,Z1513,Z2387,Z3694⟩,⟨Z820,(R (R Z1632 u28 28) u64 64),(R u56 Z2764 56),(R Z3908 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3933,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z898 20),Z1659,(R u56 Z2863 56)⟩,⟨⟨Z292,Z4014,Z292,Z292⟩,(R u85 Z1157 85),(R u101 Z1935 101),(R Z3205 u122 122)⟩,⟨⟨(R Z562 u107 107),(R Z4128 u107 107),(R Z562 u107 107),(R Z562 u107 107)⟩,Z1375,(R u44 Z2231 44),Z3521⟩,⟨Z765,Z1541,Z2465,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3953 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,Z979,(R Z1761 u114 114),(R u57 Z2929 57)⟩,⟨⟨Z353,Z4052,Z353,Z353⟩,Z1196,(R u101 Z1986 101),(R u127 Z3296 127)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4151,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R Z1441 u84 84),(R u101 Z2322 101),Z3579⟩,⟨Z783,Z1559,Z2594,Z3833⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3973 u114 114),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1061 85),Z1822,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z443 65),Z4073,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1248 57),Z2029,Z3331⟩,⟨Z671,(R u85 Z1490 85),(R u106 Z2366 106),Z3641⟩,⟨Z808,Z1596,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3879⟩⟩,⟨⟨⟨Z178,Z3993,Z178,Z178⟩,(R u85 Z1104 85),(R u101 Z1891 101),(R u121 Z3137 121)⟩,⟨⟨Z520,Z4097,Z520,Z520⟩,(R Z1336 u122 122),(R u57 Z2080 57),Z3439⟩,⟨(R Z720 u74 74),Z1517,(R Z2408 u63 63),Z3722⟩,⟨Z824,Z1638,(R u56 Z2768 56),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u37 (R u1 Z1678 1) 37),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z305,Z4037,Z305,Z305⟩,(R u85 Z1167 85),(R u101 Z1939 101),(R Z3210 u122 122)⟩,⟨⟨(R u44 Z574 44),Z4134,(R u44 Z574 44),(R u44 Z574 44)⟩,(R Z1392 u123 123),(R u44 Z2241 44),Z3528⟩,⟨Z771,Z1545,(R Z2483 u108 108),Z3787⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3958,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z983 u84 84),Z1782,(R u121 Z2942 121)⟩,⟨⟨Z392,(R Z4057 u114 114),Z392,Z392⟩,(R u56 (R u20 Z1201 20) 56),(R u101 Z1996 101),Z3303⟩,⟨⟨Z622,Z4158,Z622,Z622⟩,(R Z1446 u84 84),Z2333,Z3610⟩,⟨Z789,(R Z1579 u63 63),(R Z2619 u52 52),Z3859⟩⟩,⟨⟨⟨Z139,Z3978,Z139,Z139⟩,(R u85 Z1066 85),Z1848,Z3052⟩,⟨⟨(R Z455 u74 74),Z4079,(R Z455 u74 74),(R Z455 u74 74)⟩,(R u121 Z1271 121),Z2042,Z3341⟩,⟨Z694,Z1501,Z2370,Z3652⟩,⟨Z812,Z1600,(R u37 (R u21 Z2716 21) 37),Z3897⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3999,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u85 Z1109 85),(R u101 Z1901 101),(R u121 Z3150 121)⟩,⟨⟨Z531,(R Z4104 u107 107),Z531,Z531⟩,(R (R Z1340 u74 74) u122 122),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3467⟩,⟨Z724,Z1521,Z2417,Z3739⟩,⟨(R u21 (R u1 Z836 1) 21),Z1645,(R (R Z2800 u114 114) u120 120),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3944,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u20 Z941 20),(R u101 (R u65 Z1704 65) 101),(R u57 Z2919 57)⟩,⟨⟨Z333,(R Z4042 u114 114),Z333,Z333⟩,Z1180,(R u37 Z1959 37),(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨Z596,Z4139,Z596,Z596⟩,Z1424,Z2276,Z3566⟩,⟨Z775,Z1549,Z2488,Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3964,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u20 Z1010 20) u28 28),Z1797,(R u57 Z2947 57)⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,(R (R Z1230 u84 84) u120 120),(R u101 Z2000 101),Z3317⟩,⟨Z650,(R u21 Z1462 21),Z2345,Z3616⟩,⟨Z793,Z1584,Z2639,Z3864⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3985,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1865 u108 108),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z471,Z4085,Z471,Z471⟩,Z1288,Z2050,Z3372⟩,⟨Z701,Z1507,(R u106 Z2374 106),Z3663⟩,⟨Z816,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3903⟩⟩,⟨⟨⟨Z261,Z4003,Z261,Z261⟩,Z1129,(R u37 Z1907 37),Z3178⟩,⟨⟨Z541,Z4108,Z541,Z541⟩,(R Z1364 u28 28),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3508⟩,⟨Z753,Z1530,(R Z2430 u107 107),Z3759⟩,⟨(R u85 (R u65 Z862 65) 85),Z1650,(R u56 Z2813 56),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3930 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z894 20),Z1656,(R u127 Z2852 127)⟩,⟨⟨Z288,Z4011,Z288,Z288⟩,(R u21 Z1142 21),(R u101 Z1932 101),Z3183⟩,⟨⟨Z555,(R (R Z4125 u107 107) u114 114),Z555,Z555⟩,Z1369,(R u44 Z2228 44),Z3515⟩,⟨Z761,Z1538,(R u44 Z2448 44),Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,Z954,Z1751,(R u57 Z2926 57)⟩,⟨⟨Z346,Z4048,Z346,Z346⟩,(R u56 Z1192 56),(R u37 Z1972 37),(R u127 Z3291 127)⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4146 u114 114),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1433,(R u101 Z2311 101),Z3574⟩,⟨Z780,Z1554,(R Z2563 u52 52),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3969,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R Z1817 u107 107),(R u57 Z2955 57)⟩,⟨⟨Z406,Z4070,Z406,Z406⟩,(R u57 Z1239 57),(R u56 Z2025 56),Z3325⟩,⟨(R Z668 u69 69),(R u85 Z1482 85),Z2359,Z3632⟩,⟨Z805,Z1591,(R Z2646 u123 123),Z3876⟩⟩,⟨⟨⟨Z172,Z3990,Z172,Z172⟩,(R u21 Z1085 21),(R u37 Z1873 37),(R u57 Z3111 57)⟩,⟨⟨Z515,Z4090,Z515,Z515⟩,(R Z1312 u28 28),(R Z2063 u120 120),Z3427⟩,⟨Z713,Z1514,Z2389,Z3716⟩,⟨Z821,Z1633,(R u56 Z2765 56),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3934,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z899 20),(R u37 (R u1 Z1666 1) 37),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z293,Z4034,Z293,Z293⟩,(R u85 Z1158 85),(R u101 Z1936 101),(R Z3206 u122 122)⟩,⟨⟨(R Z563 u107 107),(R Z4130 u107 107),(R Z563 u107 107),(R Z563 u107 107)⟩,(R Z1389 u123 123),(R u44 Z2232 44),Z3522⟩,⟨Z767,Z1542,Z2476,Z3783⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3954,(R u65 Z67 65),(R u65 Z67 65)⟩,Z980,Z1765,(R u121 Z2939 121)⟩,⟨⟨Z378,Z4053,Z378,Z378⟩,(R u56 Z1197 56),(R u101 Z1987 101),(R u127 Z3297 127)⟩,⟨⟨Z618,Z4152,Z618,Z618⟩,(R Z1442 u84 84),Z2325,Z3591⟩,⟨Z785,Z1561,(R Z2615 u52 52),Z3835⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u44 Z1836 44),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z447 65),Z4074,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u57 Z1251 57),(R u56 Z2030 56),Z3335⟩,⟨Z678,(R u85 Z1493 85),(R u106 Z2367 106),Z3645⟩,⟨Z809,(R u127 Z1597 127),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3881⟩⟩,⟨⟨⟨Z180,Z3994,Z180,Z180⟩,(R u85 Z1106 85),(R u101 Z1892 101),(R u121 Z3138 121)⟩,⟨⟨Z522,Z4098,Z522,Z522⟩,(R (R Z1337 u74 74) u122 122),(R u121 (R u106 Z2096 106) 121),Z3456⟩,⟨Z721,Z1518,(R u127 Z2411 127),Z3724⟩,⟨Z827,Z1640,Z2770,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3940,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z932 u84 84) u114 114),(R u101 (R u65 Z1692 65) 101),(R u57 Z2914 57)⟩,⟨⟨Z308,Z4038,Z308,Z308⟩,(R u85 Z1168 85),(R u101 Z1941 101),(R u127 Z3239 127)⟩,⟨⟨Z576,Z4135,Z576,Z576⟩,(R Z1393 u123 123),(R u44 Z2242 44),Z3534⟩,⟨Z772,Z1546,(R Z2484 u108 108),Z3789⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R Z984 u84 84),Z1785,(R u121 Z2943 121)⟩,⟨⟨Z395,Z4058,Z395,Z395⟩,(R u56 Z1202 56),(R u101 Z1997 101),Z3306⟩,⟨⟨Z645,Z4159,Z645,Z645⟩,Z1447,Z2339,Z3613⟩,⟨Z790,Z1580,Z2627,Z3860⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,(R u85 Z1068 85),Z1854,(R (R (R Z3074 u28 28) u52 52) u64 64)⟩,⟨⟨Z460,Z4080,Z460,Z460⟩,(R u121 Z1274 121),Z2044,Z3351⟩,⟨Z695,Z1503,Z2371,Z3653⟩,⟨Z813,Z1606,(R u37 (R u21 Z2719 21) 37),Z3899⟩⟩,⟨⟨⟨(R Z192 u84 84),Z4000,(R Z192 u84 84),(R Z192 u84 84)⟩,(R u85 Z1111 85),(R u101 (R Z1904 u69 69) 101),Z3158⟩,⟨⟨Z532,Z4105,Z532,Z532⟩,Z1341,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3488⟩,⟨Z745,Z1525,(R u127 Z2418 127),Z3742⟩,⟨(R u21 (R u1 Z842 1) 21),Z1646,(R (R Z2802 u114 114) u120 120),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3945,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u20 Z943 20),Z1712,(R u57 Z2920 57)⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,Z1182,(R u37 Z1960 37),(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨Z597,(R Z4141 u114 114),Z597,Z597⟩,Z1426,Z2299,Z3568⟩,⟨Z776,Z1550,(R u57 Z2490 57),Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3965,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),Z1798,(R u57 Z2948 57)⟩,⟨⟨Z402,Z4065,Z402,Z402⟩,(R (R Z1231 u84 84) u120 120),Z2009,Z3318⟩,⟨Z654,Z1470,Z2349,Z3617⟩,⟨Z794,(R u127 Z1586 127),(R Z2641 u123 123),Z3866⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3986,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1076,(R Z1866 u108 108),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z473,Z4086,Z473,Z473⟩,Z1305,Z2052,Z3394⟩,⟨Z705,Z1510,Z2379,Z3665⟩,⟨Z817,(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3904⟩⟩,⟨⟨⟨Z262,Z4004,Z262,Z262⟩,(R u21 Z1130 21),(R u37 Z1910 37),(R Z3179 u64 64)⟩,⟨⟨Z543,Z4109,Z543,Z543⟩,(R Z1365 u28 28),(R u44 Z2175 44),Z3509⟩,⟨Z754,Z1532,Z2435,Z3761⟩,⟨(R u85 (R u65 Z868 65) 85),Z1652,(R Z2832 u63 63),Z3925⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
